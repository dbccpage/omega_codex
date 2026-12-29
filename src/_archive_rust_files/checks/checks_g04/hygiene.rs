//! Text helpers of the paper and audit generators: the forbidden-phrase search (the
//! word-boundary, case-insensitive alternation the Python scripts wrote as a regular
//! expression), `{name}` template filling, and UUID version 5.

use std::collections::BTreeMap;

fn is_word(c: char) -> bool {
    c.is_alphanumeric() || c == '_'
}

/// Case folding for comparison with a lower-case ASCII phrase.
fn fold(c: char) -> char {
    match c {
        '\u{17f}' => 's',
        '\u{131}' => 'i',
        _ => c.to_lowercase().next().unwrap_or(c),
    }
}

/// Leftmost match of `\b(?:alt1|alt2|...)\b`, ignoring case; at one position the
/// alternatives are tried in order. Returns the character range of the match. Word
/// characters are Unicode letters, digits and the underscore (the Python `\w` differs only
/// on some combining marks).
pub fn search_chars(text: &[char], alts: &[&str]) -> Option<(usize, usize)> {
    search_chars_from(text, alts, 0)
}

/// As `search_chars`, for matches starting at or after `from` (boundaries are judged in the
/// whole text).
pub fn search_chars_from(text: &[char], alts: &[&str], from: usize) -> Option<(usize, usize)> {
    let boundary = |i: usize| {
        let before = i > 0 && is_word(text[i - 1]);
        let after = i < text.len() && is_word(text[i]);
        before != after
    };
    for start in from..text.len() {
        if !boundary(start) {
            continue;
        }
        for alt in alts {
            let pat: Vec<char> = alt.chars().collect();
            let end = start + pat.len();
            if end <= text.len() && text[start..end].iter().zip(&pat).all(|(c, p)| fold(*c) == *p) && boundary(end) {
                return Some((start, end));
            }
        }
    }
    None
}

/// The first forbidden phrase found, as written in the text.
pub fn search(text: &str, alts: &[&str]) -> Option<String> {
    let chars: Vec<char> = text.chars().collect();
    search_chars(&chars, alts).map(|(a, b)| chars[a..b].iter().collect())
}

/// Replace every non-overlapping match, left to right, by `replace(matched text)`.
pub fn substitute(text: &str, alts: &[&str], replace: impl Fn(&str) -> String) -> String {
    let chars: Vec<char> = text.chars().collect();
    let mut out = String::new();
    let mut pos = 0;
    while let Some((a, b)) = search_chars_from(&chars, alts, pos) {
        out.extend(&chars[pos..a]);
        out.push_str(&replace(&chars[a..b].iter().collect::<String>()));
        pos = b;
    }
    out.extend(&chars[pos..]);
    out
}

/// Python `str.capitalize`: first character upper case, the rest lower case.
pub fn capitalize(text: &str) -> String {
    let mut it = text.chars();
    match it.next() {
        None => String::new(),
        Some(c) => c.to_uppercase().chain(it.flat_map(char::to_lowercase)).collect(),
    }
}

/// Fill `{name}` placeholders from `values`; `{{` and `}}` are literal braces. An unknown
/// name is an error.
pub fn fill(template: &str, values: &BTreeMap<&str, String>) -> Result<String, String> {
    let mut out = String::with_capacity(template.len() * 2);
    let mut rest = template;
    loop {
        let Some(i) = rest.find(['{', '}']) else {
            out.push_str(rest);
            return Ok(out);
        };
        out.push_str(&rest[..i]);
        let tail = &rest[i..];
        if tail.starts_with("{{") || tail.starts_with("}}") {
            out.push_str(&tail[..1]);
            rest = &tail[2..];
        } else if tail.starts_with('{') {
            let end = tail.find('}').ok_or("unclosed placeholder")?;
            let name = &tail[1..end];
            out.push_str(values.get(name).ok_or_else(|| format!("no value for placeholder {{{name}}}"))?);
            rest = &tail[end + 1..];
        } else {
            return Err("single '}' in template".into());
        }
    }
}

/// A template file as text with LF line ends (whatever the checkout wrote).
pub fn lf(text: &str) -> String {
    text.replace("\r\n", "\n")
}

// ---------------------------------------------------------------- SHA-1 and UUID v5

pub fn sha1(data: &[u8]) -> [u8; 20] {
    let mut h: [u32; 5] = [0x67452301, 0xEFCDAB89, 0x98BADCFE, 0x10325476, 0xC3D2E1F0];
    let mut msg = data.to_vec();
    msg.push(0x80);
    while msg.len() % 64 != 56 {
        msg.push(0);
    }
    msg.extend_from_slice(&((data.len() as u64) * 8).to_be_bytes());
    for block in msg.chunks(64) {
        let mut w = [0u32; 80];
        for (i, word) in block.chunks(4).enumerate() {
            w[i] = u32::from_be_bytes([word[0], word[1], word[2], word[3]]);
        }
        for i in 16..80 {
            w[i] = (w[i - 3] ^ w[i - 8] ^ w[i - 14] ^ w[i - 16]).rotate_left(1);
        }
        let [mut a, mut b, mut c, mut d, mut e] = h;
        for (i, wi) in w.iter().enumerate() {
            let (f, k) = match i {
                0..=19 => ((b & c) | (!b & d), 0x5A827999),
                20..=39 => (b ^ c ^ d, 0x6ED9EBA1),
                40..=59 => ((b & c) | (b & d) | (c & d), 0x8F1BBCDC),
                _ => (b ^ c ^ d, 0xCA62C1D6u32),
            };
            let t = a.rotate_left(5).wrapping_add(f).wrapping_add(e).wrapping_add(k).wrapping_add(*wi);
            e = d;
            d = c;
            c = b.rotate_left(30);
            b = a;
            a = t;
        }
        for (x, y) in h.iter_mut().zip([a, b, c, d, e]) {
            *x = x.wrapping_add(y);
        }
    }
    let mut out = [0u8; 20];
    for (i, x) in h.iter().enumerate() {
        out[4 * i..4 * i + 4].copy_from_slice(&x.to_be_bytes());
    }
    out
}

/// `str(uuid.uuid5(uuid.NAMESPACE_DNS, name))`.
pub fn uuid5_dns(name: &str) -> String {
    const NAMESPACE_DNS: [u8; 16] = [0x6b, 0xa7, 0xb8, 0x10, 0x9d, 0xad, 0x11, 0xd1, 0x80, 0xb4, 0x00, 0xc0, 0x4f, 0xd4, 0x30, 0xc8];
    let mut data = NAMESPACE_DNS.to_vec();
    data.extend_from_slice(name.as_bytes());
    let mut b = [0u8; 16];
    b.copy_from_slice(&sha1(&data)[..16]);
    b[6] = (b[6] & 0x0f) | 0x50;
    b[8] = (b[8] & 0x3f) | 0x80;
    let hex: String = b.iter().map(|x| format!("{x:02x}")).collect();
    format!("{}-{}-{}-{}-{}", &hex[..8], &hex[8..12], &hex[12..16], &hex[16..20], &hex[20..])
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn sha1_and_uuid5_known_vectors() {
        let hex: String = sha1(b"abc").iter().map(|x| format!("{x:02x}")).collect();
        assert_eq!(hex, "a9993e364706816aba3e25717850c26c9cd0d89d");
        // uuid.uuid5(uuid.NAMESPACE_DNS, "python.org")
        assert_eq!(uuid5_dns("python.org"), "886313e1-3b8a-5372-9b90-0c9aee199e5d");
    }

    #[test]
    fn search_respects_word_boundaries_order_and_case() {
        let alts = ["proves", "prove", "proved"];
        assert_eq!(search("It Proved nothing", &alts).as_deref(), Some("Proved"));
        assert_eq!(search("improves approved", &alts), None);
        assert_eq!(search("a universal_claim", &["universal"]), None);
        assert_eq!(search("true  intelligence", &["true intelligence"]), None);
        assert_eq!(substitute("Clearly it proves; clearly.", &["proves", "clearly"], |w| format!("<{}>", w.to_lowercase())), "<clearly> it <proves>; <clearly>.");
    }

    #[test]
    fn fill_substitutes_and_unescapes() {
        let mut m = BTreeMap::new();
        m.insert("a", "X".to_string());
        assert_eq!(fill("{a}-{{b}}-{a}", &m).unwrap(), "X-{b}-X");
        assert!(fill("{c}", &m).is_err());
    }
}
