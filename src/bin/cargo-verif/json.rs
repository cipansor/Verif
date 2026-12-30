//! The JSON Cargo writes, and the JSON this tool does.

use std::fmt::Write;

/// A JSON value. A number is kept as it is written: nothing here computes with one.
#[derive(Clone, Debug, PartialEq)]
pub enum Json {
    Null,
    Bool(bool),
    Number(String),
    Text(String),
    List(Vec<Json>),
    Object(Vec<(String, Json)>),
}

impl Json {
    /// Read a whole text, or say at which byte it stops being JSON.
    pub fn read(text: &str) -> Result<Json, String> {
        let mut r = Reader { text, at: 0 };
        let v = r.value()?;
        r.space();
        if r.at < text.len() { Err(r.error()) } else { Ok(v) }
    }

    /// A field of an object, or `Null`.
    pub fn get(&self, key: &str) -> &Json {
        let Json::Object(fields) = self else { return &Json::Null };
        fields.iter().find(|(k, _)| k == key).map_or(&Json::Null, |(_, v)| v)
    }

    pub fn text(&self) -> &str {
        if let Json::Text(s) = self { s } else { "" }
    }

    pub fn list(&self) -> &[Json] {
        if let Json::List(v) = self { v } else { &[] }
    }
}

/// Everything here that is printed is made of these.
impl From<&str> for Json {
    fn from(s: &str) -> Json {
        Json::Text(s.to_string())
    }
}

impl From<String> for Json {
    fn from(s: String) -> Json {
        Json::Text(s)
    }
}

impl From<usize> for Json {
    fn from(n: usize) -> Json {
        Json::Number(n.to_string())
    }
}

impl From<bool> for Json {
    fn from(b: bool) -> Json {
        Json::Bool(b)
    }
}

impl From<Vec<Json>> for Json {
    fn from(v: Vec<Json>) -> Json {
        Json::List(v)
    }
}

/// An object from its fields.
pub fn object<const N: usize>(fields: [(&str, Json); N]) -> Json {
    Json::Object(fields.into_iter().map(|(k, v)| (k.to_string(), v)).collect())
}

impl std::fmt::Display for Json {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        let quoted = |f: &mut std::fmt::Formatter<'_>, s: &str| {
            f.write_char('"')?;
            for c in s.chars() {
                match c {
                    '"' | '\\' => write!(f, "\\{c}")?,
                    c if c < ' ' => write!(f, "\\u{:04x}", u32::from(c))?,
                    c => f.write_char(c)?,
                }
            }
            f.write_char('"')
        };
        match self {
            Json::Null => f.write_str("null"),
            Json::Bool(b) => write!(f, "{b}"),
            Json::Number(n) => f.write_str(n),
            Json::Text(s) => quoted(f, s),
            Json::List(v) => {
                for (i, v) in v.iter().enumerate() {
                    write!(f, "{}{v}", if i == 0 { "[" } else { "," })?;
                }
                f.write_str(if v.is_empty() { "[]" } else { "]" })
            }
            Json::Object(fields) => {
                for (i, (k, v)) in fields.iter().enumerate() {
                    f.write_str(if i == 0 { "{" } else { "," })?;
                    quoted(f, k)?;
                    write!(f, ":{v}")?;
                }
                f.write_str(if fields.is_empty() { "{}" } else { "}" })
            }
        }
    }
}

struct Reader<'a> {
    text: &'a str,
    at: usize,
}

impl Reader<'_> {
    fn error(&self) -> String {
        format!("this is not JSON at byte {}", self.at)
    }

    fn rest(&self) -> &str {
        &self.text[self.at..]
    }

    fn space(&mut self) {
        self.at += self.rest().len() - self.rest().trim_start().len();
    }

    fn eat(&mut self, token: &str) -> bool {
        self.space();
        let here = self.rest().starts_with(token);
        self.at += if here { token.len() } else { 0 };
        here
    }

    fn expect(&mut self, token: &str) -> Result<(), String> {
        if self.eat(token) { Ok(()) } else { Err(self.error()) }
    }

    /// What is between two brackets, separated by commas.
    fn items<T>(
        &mut self,
        close: &str,
        one: impl Fn(&mut Self) -> Result<T, String>,
    ) -> Result<Vec<T>, String> {
        let mut out = Vec::new();
        if self.eat(close) {
            return Ok(out);
        }
        loop {
            out.push(one(self)?);
            if !self.eat(",") {
                return self.expect(close).map(|()| out);
            }
        }
    }

    fn value(&mut self) -> Result<Json, String> {
        for (word, v) in
            [("null", Json::Null), ("true", Json::Bool(true)), ("false", Json::Bool(false))]
        {
            if self.eat(word) {
                return Ok(v);
            }
        }
        if self.eat("[") {
            return self.items("]", Self::value).map(Json::List);
        }
        if self.eat("{") {
            let field = |r: &mut Self| {
                let key = r.string()?;
                r.expect(":")?;
                Ok((key, r.value()?))
            };
            return self.items("}", field).map(Json::Object);
        }
        if self.rest().starts_with('"') {
            return self.string().map(Json::Text);
        }
        let in_number = |c: char| c.is_ascii_digit() || matches!(c, '-' | '+' | '.' | 'e' | 'E');
        let len = self.rest().find(|c| !in_number(c)).unwrap_or(self.rest().len());
        let number = self.rest()[..len].to_string();
        number.parse::<f64>().map_err(|_| self.error())?;
        self.at += len;
        Ok(Json::Number(number))
    }

    fn string(&mut self) -> Result<String, String> {
        self.expect("\"")?;
        let mut out = String::new();
        loop {
            let c = self.rest().chars().next().ok_or_else(|| self.error())?;
            self.at += c.len_utf8();
            match c {
                '"' => return Ok(out),
                '\\' => out.push(self.escape()?),
                c => out.push(c),
            }
        }
    }

    /// The character an escape stands for, after its backslash.
    fn escape(&mut self) -> Result<char, String> {
        let c = self.rest().chars().next().ok_or_else(|| self.error())?;
        self.at += c.len_utf8();
        Ok(match c {
            'b' => '\u{8}',
            'f' => '\u{c}',
            'n' => '\n',
            'r' => '\r',
            't' => '\t',
            'u' => {
                let high = self.unit()?;
                // Past the first 65536 characters, one is written as two units.
                let c = match high {
                    0xd800..0xdc00 => {
                        self.expect("\\u")?;
                        let low = self.unit()?.checked_sub(0xdc00).filter(|low| *low < 0x400);
                        low.map(|low| 0x10000 + ((high - 0xd800) << 10) + low)
                    }
                    c => Some(c),
                };
                c.and_then(char::from_u32).ok_or_else(|| self.error())?
            }
            '"' | '\\' | '/' => c,
            _ => return Err(self.error()),
        })
    }

    fn unit(&mut self) -> Result<u32, String> {
        let digits = self.rest().get(..4).filter(|d| d.bytes().all(|b| b.is_ascii_hexdigit()));
        let n = digits.and_then(|d| u32::from_str_radix(d, 16).ok()).ok_or_else(|| self.error())?;
        self.at += 4;
        Ok(n)
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn what_is_written_is_read_back() {
        let v = object([
            ("text", "a \"b\"\\ \n\u{1}é𝄞".into()),
            ("list", vec![1usize.into(), true.into(), Json::Null, vec![].into()].into()),
            ("empty", object([])),
        ]);
        assert_eq!(Json::read(&v.to_string()), Ok(v));
    }

    #[test]
    fn escapes_and_spaces_are_read() {
        let v = Json::read(" { \"a\\/\\u0041\\ud834\\udd1e\" : [ -1.5e3 , \"\\t\" ] } ").unwrap();
        assert_eq!(v.get("a/A𝄞").list(), [Json::Number("-1.5e3".into()), "\t".into()]);
        assert_eq!(v.get("b"), &Json::Null);
    }

    #[test]
    fn what_is_not_json_is_refused() {
        for text in ["", "{", "[1,]", "{\"a\" 1}", "\"\\x\"", "\"\\ud834\"", "1 2", "nul", "\"é"] {
            assert!(Json::read(text).is_err(), "{text}");
        }
    }
}
