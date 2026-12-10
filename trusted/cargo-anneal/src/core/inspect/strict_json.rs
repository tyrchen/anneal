// Copyright 2026 The Fuchsia Authors
//
// Licensed under a BSD-style license <LICENSE-BSD>, Apache License, Version 2.0
// <LICENSE-APACHE or https://www.apache.org/licenses/LICENSE-2.0>, or the MIT
// license <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your option.
// This file may not be copied, modified, or distributed except according to
// those terms.

//! Strict RFC 8259 JSON parser rejecting duplicate object keys at every depth,
//! excessive nesting, and trailing tokens, plus an RFC 6901 pointer tracker for
//! forward-compatible unrecognized field reporting.

use std::{
    collections::{BTreeMap, BTreeSet},
    fmt,
};

use serde::de::{self, DeserializeSeed, Deserializer, MapAccess, SeqAccess, Visitor};
use serde_json::{Map, Number, Value};

/// Default maximum permitted raw receipt JSON size (64 MiB).
pub const DEFAULT_MAX_RECEIPT_JSON_BYTES: usize = 64 * 1024 * 1024;

/// Maximum permitted raw receipt JSON size under default settings (64 MiB).
pub const MAX_RECEIPT_JSON_BYTES: usize = DEFAULT_MAX_RECEIPT_JSON_BYTES;

/// Hard upper ceiling for configurable receipt JSON size limits (1 GiB).
pub const MAX_CONFIGURABLE_RECEIPT_JSON_BYTES: usize = 1024 * 1024 * 1024;

/// Maximum permitted recursive nesting depth when parsing receipt JSON.
pub const MAX_JSON_DEPTH: usize = 64;

/// Hard upper ceiling for configurable strict JSON nesting depth.
pub const MAX_CONFIGURABLE_JSON_DEPTH: usize = 4096;

/// Validate a caller-supplied maximum receipt JSON size in bytes.
///
/// Rejects `0` and values exceeding [`MAX_CONFIGURABLE_RECEIPT_JSON_BYTES`]
/// (`1 GiB`) so untrusted inputs cannot trigger unbounded allocations.
pub fn validate_max_receipt_json_bytes(max_bytes: u64) -> Result<usize, String> {
    if max_bytes == 0 {
        return Err("max receipt byte cap must be at least 1".to_owned());
    }
    if max_bytes > MAX_CONFIGURABLE_RECEIPT_JSON_BYTES as u64 {
        return Err(format!(
            "max receipt byte cap ({max_bytes} bytes) exceeds hard ceiling of \
             {MAX_CONFIGURABLE_RECEIPT_JSON_BYTES} bytes (1 GiB)"
        ));
    }
    usize::try_from(max_bytes).map_err(|_| {
        format!("max receipt byte cap ({max_bytes} bytes) exceeds platform addressable limit")
    })
}

/// Parses untrusted JSON bytes strictly according to RFC 8259 uniqueness and
/// bounding rules.
pub struct StrictJsonDom;

impl StrictJsonDom {
    /// Parse `bytes` into a [`serde_json::Value`], rejecting non-UTF-8 input,
    /// inputs larger than [`DEFAULT_MAX_RECEIPT_JSON_BYTES`], nesting deeper
    /// than [`MAX_JSON_DEPTH`], duplicate object keys at any nesting level, and
    /// trailing non-whitespace tokens.
    pub fn parse(bytes: &[u8]) -> Result<Value, String> {
        Self::parse_with_max_bytes(bytes, DEFAULT_MAX_RECEIPT_JSON_BYTES)
    }

    /// Parse `bytes` into a [`serde_json::Value`] enforcing an explicit
    /// `max_bytes` upper bound (`1..=`[`MAX_CONFIGURABLE_RECEIPT_JSON_BYTES`]).
    pub fn parse_with_max_bytes(bytes: &[u8], max_bytes: usize) -> Result<Value, String> {
        let max_bytes = validate_max_receipt_json_bytes(max_bytes as u64)?;
        if bytes.len() > max_bytes {
            return Err(format!(
                "receipt JSON exceeds {max_bytes}-byte cap ({} bytes)",
                bytes.len()
            ));
        }
        let text = std::str::from_utf8(bytes)
            .map_err(|e| format!("receipt input is not valid UTF-8: {e}"))?;
        let mut de = serde_json::Deserializer::from_str(text);
        let value = StrictSeed { depth: 0 }
            .deserialize(&mut de)
            .map_err(|e| format!("invalid strict receipt JSON: {e}"))?;
        de.end().map_err(|e| format!("trailing tokens after receipt JSON: {e}"))?;
        Ok(value)
    }

    /// Parse `bytes` into a [`serde_json::Value`] enforcing explicit
    /// `max_bytes` (`1..=`[`MAX_CONFIGURABLE_RECEIPT_JSON_BYTES`]) and
    /// `max_depth` (`1..=`[`MAX_CONFIGURABLE_JSON_DEPTH`]) bounds.
    ///
    /// Uses an explicit heap stack so deep capture or FFI type manifests
    /// (`> 128` JSON containers, exceeding `serde_json`'s default 128-frame
    /// recursion limit) parse without call-stack recursion while still
    /// rejecting duplicate object keys at every depth, invalid UTF-8, and
    /// trailing tokens.
    pub fn parse_with_limits(
        bytes: &[u8],
        max_bytes: usize,
        max_depth: usize,
    ) -> Result<Value, String> {
        let max_bytes = validate_max_receipt_json_bytes(max_bytes as u64)?;
        if max_depth == 0 {
            return Err("max JSON depth must be at least 1".to_owned());
        }
        if max_depth > MAX_CONFIGURABLE_JSON_DEPTH {
            return Err(format!(
                "max JSON depth ({max_depth}) exceeds hard ceiling of \
                 {MAX_CONFIGURABLE_JSON_DEPTH}"
            ));
        }
        if bytes.len() > max_bytes {
            return Err(format!(
                "receipt JSON exceeds {max_bytes}-byte cap ({} bytes)",
                bytes.len()
            ));
        }
        let text = std::str::from_utf8(bytes)
            .map_err(|e| format!("receipt input is not valid UTF-8: {e}"))?;
        parse_strict_iterative(text, max_depth)
    }
}

enum IterFrame {
    Array(Vec<Value>),
    Object { map: Map<String, Value>, pending_key: Option<String> },
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum IterExpect {
    Value,
    ObjectKey,
    AfterValue,
}

fn skip_json_ws(bytes: &[u8], mut pos: usize) -> usize {
    while pos < bytes.len() && matches!(bytes[pos], b' ' | b'\t' | b'\n' | b'\r') {
        pos += 1;
    }
    pos
}

fn parse_json_string_token(text: &str, pos: usize) -> Result<(String, usize), String> {
    let bytes = text.as_bytes();
    if bytes.get(pos) != Some(&b'"') {
        return Err(format!("invalid strict receipt JSON: expected string at byte {pos}"));
    }
    let mut i = pos + 1;
    while i < bytes.len() {
        match bytes[i] {
            b'\\' => {
                i += 2;
                if i > bytes.len() {
                    return Err(
                        "invalid strict receipt JSON: EOF while parsing string escape".to_owned()
                    );
                }
            }
            b'"' => {
                let end = i + 1;
                let decoded: String = serde_json::from_str(&text[pos..end])
                    .map_err(|e| format!("invalid strict receipt JSON: {e}"))?;
                return Ok((decoded, end));
            }
            _ => i += 1,
        }
    }
    Err("invalid strict receipt JSON: EOF while parsing a string".to_owned())
}

fn parse_json_primitive_token(text: &str, pos: usize) -> Result<(Value, usize), String> {
    let bytes = text.as_bytes();
    let mut i = pos;
    while i < bytes.len()
        && !matches!(
            bytes[i],
            b' ' | b'\t' | b'\n' | b'\r' | b',' | b']' | b'}' | b':' | b'[' | b'{' | b'"'
        )
    {
        i += 1;
    }
    if i == pos {
        return Err(format!("invalid strict receipt JSON: expected value at byte {pos}"));
    }
    let val: Value = serde_json::from_str(&text[pos..i])
        .map_err(|e| format!("invalid strict receipt JSON: {e}"))?;
    Ok((val, i))
}

fn deliver_iter_value(
    stack: &mut [IterFrame],
    root: &mut Option<Value>,
    val: Value,
) -> Result<(), String> {
    if let Some(top) = stack.last_mut() {
        match top {
            IterFrame::Array(items) => items.push(val),
            IterFrame::Object { map, pending_key } => {
                let key = pending_key.take().ok_or_else(|| {
                    "invalid strict receipt JSON: internal missing object key".to_owned()
                })?;
                if map.contains_key(&key) {
                    return Err(format!(
                        "invalid strict receipt JSON: duplicate JSON object key `{key}`"
                    ));
                }
                map.insert(key, val);
            }
        }
    } else {
        *root = Some(val);
    }
    Ok(())
}

fn parse_strict_iterative(text: &str, max_depth: usize) -> Result<Value, String> {
    let bytes = text.as_bytes();
    let mut pos = 0usize;
    let mut stack: Vec<IterFrame> = Vec::new();
    let mut root: Option<Value> = None;
    let mut expect = IterExpect::Value;

    loop {
        pos = skip_json_ws(bytes, pos);
        match expect {
            IterExpect::Value => {
                let Some(&b) = bytes.get(pos) else {
                    return Err("invalid strict receipt JSON: EOF while parsing a value".to_owned());
                };
                match b {
                    b'{' => {
                        if stack.len() >= max_depth {
                            return Err(format!(
                                "invalid strict receipt JSON: JSON nesting depth exceeds \
                                 {max_depth}"
                            ));
                        }
                        pos = skip_json_ws(bytes, pos + 1);
                        if bytes.get(pos) == Some(&b'}') {
                            pos += 1;
                            deliver_iter_value(&mut stack, &mut root, Value::Object(Map::new()))?;
                            expect = IterExpect::AfterValue;
                        } else {
                            stack.push(IterFrame::Object { map: Map::new(), pending_key: None });
                            expect = IterExpect::ObjectKey;
                        }
                    }
                    b'[' => {
                        if stack.len() >= max_depth {
                            return Err(format!(
                                "invalid strict receipt JSON: JSON nesting depth exceeds \
                                 {max_depth}"
                            ));
                        }
                        pos = skip_json_ws(bytes, pos + 1);
                        if bytes.get(pos) == Some(&b']') {
                            pos += 1;
                            deliver_iter_value(&mut stack, &mut root, Value::Array(Vec::new()))?;
                            expect = IterExpect::AfterValue;
                        } else {
                            stack.push(IterFrame::Array(Vec::new()));
                            expect = IterExpect::Value;
                        }
                    }
                    b'"' => {
                        let (s, next) = parse_json_string_token(text, pos)?;
                        pos = next;
                        deliver_iter_value(&mut stack, &mut root, Value::String(s))?;
                        expect = IterExpect::AfterValue;
                    }
                    _ => {
                        let (val, next) = parse_json_primitive_token(text, pos)?;
                        pos = next;
                        deliver_iter_value(&mut stack, &mut root, val)?;
                        expect = IterExpect::AfterValue;
                    }
                }
            }
            IterExpect::ObjectKey => {
                let (key, next) = parse_json_string_token(text, pos)?;
                pos = skip_json_ws(bytes, next);
                if bytes.get(pos) != Some(&b':') {
                    return Err(format!(
                        "invalid strict receipt JSON: expected `:` after key at byte {pos}"
                    ));
                }
                pos += 1;
                match stack.last_mut() {
                    Some(IterFrame::Object { pending_key, .. }) => *pending_key = Some(key),
                    _ => {
                        return Err(
                            "invalid strict receipt JSON: internal object frame mismatch"
                                .to_owned(),
                        );
                    }
                }
                expect = IterExpect::Value;
            }
            IterExpect::AfterValue => {
                let Some(top) = stack.last() else {
                    break;
                };
                match top {
                    IterFrame::Array(_) => match bytes.get(pos) {
                        Some(&b',') => {
                            pos += 1;
                            expect = IterExpect::Value;
                        }
                        Some(&b']') => {
                            pos += 1;
                            let Some(IterFrame::Array(items)) = stack.pop() else {
                                unreachable!("matched Array frame");
                            };
                            deliver_iter_value(&mut stack, &mut root, Value::Array(items))?;
                        }
                        _ => {
                            return Err(format!(
                                "invalid strict receipt JSON: expected `,` or `]` at byte {pos}"
                            ));
                        }
                    },
                    IterFrame::Object { .. } => match bytes.get(pos) {
                        Some(&b',') => {
                            pos += 1;
                            expect = IterExpect::ObjectKey;
                        }
                        Some(&b'}') => {
                            pos += 1;
                            let Some(IterFrame::Object { map, .. }) = stack.pop() else {
                                unreachable!("matched Object frame");
                            };
                            deliver_iter_value(&mut stack, &mut root, Value::Object(map))?;
                        }
                        _ => {
                            return Err(format!(
                                "invalid strict receipt JSON: expected `,` or `}}` at byte {pos}"
                            ));
                        }
                    },
                }
            }
        }
    }

    pos = skip_json_ws(bytes, pos);
    if pos != bytes.len() {
        return Err(format!("trailing tokens after receipt JSON at byte {pos}"));
    }
    root.ok_or_else(|| "invalid strict receipt JSON: missing root value".to_owned())
}

#[derive(Clone, Copy)]
struct StrictSeed {
    depth: usize,
}

impl StrictSeed {
    fn next(self) -> Result<Self, String> {
        let next_depth = self.depth.saturating_add(1);
        if next_depth > MAX_JSON_DEPTH {
            return Err(format!("JSON nesting depth exceeds {MAX_JSON_DEPTH}"));
        }
        Ok(Self { depth: next_depth })
    }
}

impl<'de> DeserializeSeed<'de> for StrictSeed {
    type Value = Value;

    fn deserialize<D: Deserializer<'de>>(self, deserializer: D) -> Result<Self::Value, D::Error> {
        deserializer.deserialize_any(StrictVisitor { seed: self })
    }
}

struct StrictVisitor {
    seed: StrictSeed,
}

impl<'de> Visitor<'de> for StrictVisitor {
    type Value = Value;

    fn expecting(&self, formatter: &mut fmt::Formatter<'_>) -> fmt::Result {
        formatter.write_str("any valid strict JSON value")
    }

    fn visit_bool<E: de::Error>(self, v: bool) -> Result<Self::Value, E> {
        Ok(Value::Bool(v))
    }

    fn visit_i64<E: de::Error>(self, v: i64) -> Result<Self::Value, E> {
        Ok(Value::Number(v.into()))
    }

    fn visit_u64<E: de::Error>(self, v: u64) -> Result<Self::Value, E> {
        Ok(Value::Number(v.into()))
    }

    fn visit_f64<E: de::Error>(self, v: f64) -> Result<Self::Value, E> {
        Number::from_f64(v)
            .map(Value::Number)
            .ok_or_else(|| de::Error::custom("non-finite JSON number"))
    }

    fn visit_str<E: de::Error>(self, v: &str) -> Result<Self::Value, E> {
        Ok(Value::String(v.to_owned()))
    }

    fn visit_string<E: de::Error>(self, v: String) -> Result<Self::Value, E> {
        Ok(Value::String(v))
    }

    fn visit_none<E: de::Error>(self) -> Result<Self::Value, E> {
        Ok(Value::Null)
    }

    fn visit_unit<E: de::Error>(self) -> Result<Self::Value, E> {
        Ok(Value::Null)
    }

    fn visit_seq<A: SeqAccess<'de>>(self, mut seq: A) -> Result<Self::Value, A::Error> {
        let child = self.seed.next().map_err(de::Error::custom)?;
        let mut items = Vec::new();
        while let Some(elem) = seq.next_element_seed(child)? {
            items.push(elem);
        }
        Ok(Value::Array(items))
    }

    fn visit_map<A: MapAccess<'de>>(self, mut map: A) -> Result<Self::Value, A::Error> {
        let child = self.seed.next().map_err(de::Error::custom)?;
        let mut seen: BTreeMap<String, Value> = BTreeMap::new();
        while let Some((key, val)) =
            map.next_entry_seed(std::marker::PhantomData::<String>, child)?
        {
            if seen.insert(key.clone(), val).is_some() {
                return Err(de::Error::custom(format!("duplicate JSON object key `{key}`")));
            }
        }
        let mut out = Map::with_capacity(seen.len());
        for (k, v) in seen {
            out.insert(k, v);
        }
        Ok(Value::Object(out))
    }
}

/// Escape an RFC 6901 JSON Pointer reference token (`~` -> `~0`, `/` -> `~1`).
pub fn escape_json_pointer_token(token: &str) -> String {
    let mut out = String::with_capacity(token.len());
    for ch in token.chars() {
        match ch {
            '~' => out.push_str("~0"),
            '/' => out.push_str("~1"),
            other => out.push(other),
        }
    }
    out
}

/// Typed field reader over a JSON object that tracks visited keys and reports
/// any unvisited keys as RFC 6901 pointers.
pub struct ObjectCursor<'a> {
    prefix: String,
    obj: &'a Map<String, Value>,
    visited: BTreeSet<&'a str>,
}

impl<'a> ObjectCursor<'a> {
    /// Wrap a root JSON object.
    pub fn root(obj: &'a Map<String, Value>) -> Self {
        Self { prefix: String::new(), obj, visited: BTreeSet::new() }
    }

    /// Wrap a nested JSON object under `prefix`.
    pub fn nested(prefix: impl Into<String>, obj: &'a Map<String, Value>) -> Self {
        Self { prefix: prefix.into(), obj, visited: BTreeSet::new() }
    }

    /// Return the RFC 6901 path prefix for `key` under this object.
    pub fn child_pointer(&self, key: &str) -> String {
        format!("{}/{}", self.prefix, escape_json_pointer_token(key))
    }

    /// Borrow a field while marking `key` as visited.
    pub fn get(&mut self, key: &'static str) -> Option<&'a Value> {
        self.visited.insert(key);
        self.obj.get(key)
    }

    /// Mark an entire subtree key as intentionally opaque / dynamically typed.
    pub fn mark_visited(&mut self, key: &'static str) {
        self.visited.insert(key);
    }

    /// Read a required non-null field or return a descriptive error.
    pub fn req(&mut self, key: &'static str) -> Result<&'a Value, String> {
        self.get(key).ok_or_else(|| format!("missing required field `{}`", self.child_pointer(key)))
    }

    /// Read a required string field.
    pub fn req_str(&mut self, key: &'static str) -> Result<&'a str, String> {
        let ptr = self.child_pointer(key);
        self.req(key)?.as_str().ok_or_else(|| format!("field `{ptr}` must be a string"))
    }

    /// Read an optional string field (rejecting non-null non-strings).
    pub fn opt_str(&mut self, key: &'static str) -> Result<Option<&'a str>, String> {
        let ptr = self.child_pointer(key);
        match self.get(key) {
            None | Some(Value::Null) => Ok(None),
            Some(Value::String(s)) => Ok(Some(s.as_str())),
            Some(_) => Err(format!("field `{ptr}` must be a string or null")),
        }
    }

    /// Read a required boolean field.
    pub fn req_bool(&mut self, key: &'static str) -> Result<bool, String> {
        let ptr = self.child_pointer(key);
        self.req(key)?.as_bool().ok_or_else(|| format!("field `{ptr}` must be a boolean"))
    }

    /// Read a required unsigned integer field.
    pub fn req_u64(&mut self, key: &'static str) -> Result<u64, String> {
        let ptr = self.child_pointer(key);
        self.req(key)?
            .as_u64()
            .ok_or_else(|| format!("field `{ptr}` must be a non-negative integer"))
    }

    /// Read an optional unsigned integer field.
    pub fn opt_u64(&mut self, key: &'static str) -> Result<Option<u64>, String> {
        let ptr = self.child_pointer(key);
        match self.get(key) {
            None | Some(Value::Null) => Ok(None),
            Some(v) => v
                .as_u64()
                .map(Some)
                .ok_or_else(|| format!("field `{ptr}` must be a non-negative integer")),
        }
    }

    /// Read a required JSON array field.
    pub fn req_array(&mut self, key: &'static str) -> Result<&'a Vec<Value>, String> {
        let ptr = self.child_pointer(key);
        self.req(key)?.as_array().ok_or_else(|| format!("field `{ptr}` must be an array"))
    }

    /// Read an optional JSON array field.
    pub fn opt_array(&mut self, key: &'static str) -> Result<Option<&'a Vec<Value>>, String> {
        let ptr = self.child_pointer(key);
        match self.get(key) {
            None | Some(Value::Null) => Ok(None),
            Some(Value::Array(arr)) => Ok(Some(arr)),
            Some(_) => Err(format!("field `{ptr}` must be an array")),
        }
    }

    /// Read a required array of strings.
    pub fn req_str_array(&mut self, key: &'static str) -> Result<Vec<String>, String> {
        let ptr = self.child_pointer(key);
        let arr = self.req_array(key)?;
        arr.iter()
            .enumerate()
            .map(|(i, v)| {
                v.as_str()
                    .map(str::to_owned)
                    .ok_or_else(|| format!("element `{ptr}/{i}` must be a string"))
            })
            .collect()
    }

    /// Read a required nested JSON object cursor.
    pub fn req_obj(&mut self, key: &'static str) -> Result<&'a Map<String, Value>, String> {
        let ptr = self.child_pointer(key);
        self.req(key)?.as_object().ok_or_else(|| format!("field `{ptr}` must be an object"))
    }

    /// Read an optional nested JSON object.
    pub fn opt_obj(&mut self, key: &'static str) -> Result<Option<&'a Map<String, Value>>, String> {
        let ptr = self.child_pointer(key);
        match self.get(key) {
            None | Some(Value::Null) => Ok(None),
            Some(Value::Object(map)) => Ok(Some(map)),
            Some(_) => Err(format!("field `{ptr}` must be an object")),
        }
    }

    /// Push sorted RFC 6901 pointers for every key in `self.obj` that was never
    /// visited.
    pub fn collect_unrecognized(&self, out: &mut Vec<String>) {
        for key in self.obj.keys() {
            if !self.visited.contains(key.as_str()) {
                out.push(self.child_pointer(key));
            }
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn rejects_duplicate_keys_at_root_nested_and_array_depths() {
        assert!(StrictJsonDom::parse(br#"{"a":1,"a":2}"#).unwrap_err().contains("duplicate"));
        assert!(
            StrictJsonDom::parse(br#"{"outer":{"x":1,"x":2}}"#).unwrap_err().contains("duplicate")
        );
        assert!(
            StrictJsonDom::parse(br#"{"arr":[{"k":true,"k":false}]}"#)
                .unwrap_err()
                .contains("duplicate")
        );
    }

    #[test]
    fn rejects_trailing_tokens_depth_overflow_and_oversized_payloads() {
        assert!(StrictJsonDom::parse(br#"{"a":1} trailing"#).unwrap_err().contains("trailing"));
        let deep = format!("{}{}", "[".repeat(66), "]".repeat(66));
        assert!(StrictJsonDom::parse(deep.as_bytes()).unwrap_err().contains("depth"));

        // Default 64 MiB cap still rejects 64 MiB + 1 payloads.
        let over_default = vec![b' '; DEFAULT_MAX_RECEIPT_JSON_BYTES + 1];
        let err = StrictJsonDom::parse(&over_default).unwrap_err();
        assert!(
            err.contains(&format!("{DEFAULT_MAX_RECEIPT_JSON_BYTES}-byte cap")),
            "unexpected error: {err}"
        );

        // Raising the cap admits valid JSON payloads larger than 64 MiB.
        let mut over_64_mib_valid = vec![b' '; DEFAULT_MAX_RECEIPT_JSON_BYTES];
        over_64_mib_valid.extend_from_slice(br#"{"ok":true}"#);
        assert!(StrictJsonDom::parse(&over_64_mib_valid).unwrap_err().contains("cap"));
        let parsed =
            StrictJsonDom::parse_with_max_bytes(&over_64_mib_valid, 256 * 1024 * 1024).unwrap();
        assert_eq!(parsed["ok"], Value::Bool(true));

        // Zero and above-ceiling bounds fail closed even on valid small JSON.
        assert!(
            StrictJsonDom::parse_with_max_bytes(br#"{}"#, 0).unwrap_err().contains("at least 1")
        );
        assert!(
            StrictJsonDom::parse_with_max_bytes(br#"{}"#, MAX_CONFIGURABLE_RECEIPT_JSON_BYTES + 1)
                .unwrap_err()
                .contains("hard ceiling")
        );
    }

    #[test]
    fn validates_receipt_byte_cap_bounds() {
        assert!(validate_max_receipt_json_bytes(0).unwrap_err().contains("at least 1"));
        assert!(
            validate_max_receipt_json_bytes(MAX_CONFIGURABLE_RECEIPT_JSON_BYTES as u64 + 1)
                .unwrap_err()
                .contains("hard ceiling")
        );
        assert!(validate_max_receipt_json_bytes(u64::MAX).unwrap_err().contains("hard ceiling"));
        assert_eq!(validate_max_receipt_json_bytes(1).unwrap(), 1);
        assert_eq!(
            validate_max_receipt_json_bytes(DEFAULT_MAX_RECEIPT_JSON_BYTES as u64).unwrap(),
            DEFAULT_MAX_RECEIPT_JSON_BYTES
        );
        assert_eq!(validate_max_receipt_json_bytes(256 * 1024 * 1024).unwrap(), 256 * 1024 * 1024);
        assert_eq!(
            validate_max_receipt_json_bytes(MAX_CONFIGURABLE_RECEIPT_JSON_BYTES as u64).unwrap(),
            MAX_CONFIGURABLE_RECEIPT_JSON_BYTES
        );
    }

    #[test]
    fn cursor_collects_escaped_rfc6901_pointers() {
        let val = StrictJsonDom::parse(br#"{"a/b~c":1,"ok":2}"#).unwrap();
        let mut cursor = ObjectCursor::root(val.as_object().unwrap());
        assert_eq!(cursor.req_u64("ok").unwrap(), 2);
        let mut unknown = Vec::new();
        cursor.collect_unrecognized(&mut unknown);
        assert_eq!(unknown, vec!["/a~1b~0c"]);
    }

    #[test]
    fn parse_with_limits_supports_deep_containers_and_enforces_strictness() {
        // Depth 140 exceeds serde_json's default 128 recursion limit, yet
        // parses cleanly under `max_depth = 256` with zero call-stack
        // recursion.
        let mut deep = String::new();
        for _ in 0..140 {
            deep.push_str(r#"{"a":["ok","#);
        }
        deep.push_str("1");
        for _ in 0..140 {
            deep.push_str("]}");
        }
        // 140 nested object+array pairs = 280 containers: rejected at 256,
        // accepted at 280.
        assert!(
            StrictJsonDom::parse_with_limits(deep.as_bytes(), DEFAULT_MAX_RECEIPT_JSON_BYTES, 256)
                .unwrap_err()
                .contains("nesting depth exceeds 256")
        );
        let parsed =
            StrictJsonDom::parse_with_limits(deep.as_bytes(), DEFAULT_MAX_RECEIPT_JSON_BYTES, 280)
                .unwrap();
        assert!(parsed.is_object());

        // Duplicate keys at depth > 128 are still rejected.
        let mut dup = String::new();
        for _ in 0..70 {
            dup.push_str(r#"{"n":["#);
        }
        dup.push_str(r#"{"k":1,"k":2}"#);
        for _ in 0..70 {
            dup.push_str("]}");
        }
        assert!(
            StrictJsonDom::parse_with_limits(dup.as_bytes(), DEFAULT_MAX_RECEIPT_JSON_BYTES, 256)
                .unwrap_err()
                .contains("duplicate JSON object key `k`")
        );

        // Trailing tokens, trailing commas, and invalid depth bounds fail.
        assert!(
            StrictJsonDom::parse_with_limits(br#"{"a":1} true"#, 1024, 256)
                .unwrap_err()
                .contains("trailing tokens")
        );
        assert!(StrictJsonDom::parse_with_limits(br#"[1,]"#, 1024, 256).is_err());
        assert!(StrictJsonDom::parse_with_limits(br#"{"a":1,}"#, 1024, 256).is_err());
        assert!(StrictJsonDom::parse_with_limits(br#"{}"#, 1024, 0).is_err());
        assert!(
            StrictJsonDom::parse_with_limits(br#"{}"#, 1024, MAX_CONFIGURABLE_JSON_DEPTH + 1)
                .is_err()
        );
    }
}
