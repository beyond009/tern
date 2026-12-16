//! Lexer: turns source text into a flat list of tokens.

use crate::error::{Error, Result, Span};
use crate::u256::{self, U256};

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum Tok {
    Ident(String),
    Int(U256),

    // Keywords
    Contract,
    Storage,
    Pub,
    Fn,
    Init,
    Let,
    If,
    Else,
    While,
    Break,
    Continue,
    Return,
    True,
    False,
    U256,
    Bool,
    Address,
    Mapping,
    Event,
    Emit,
    Indexed,
    Payable,
    View,

    // Punctuation
    LBrace,
    RBrace,
    LParen,
    RParen,
    LBracket,
    RBracket,
    FatArrow,
    Comma,
    Semi,
    Colon,
    Arrow,

    // Assignment
    Eq,
    PlusEq,
    MinusEq,
    StarEq,

    // Operators
    Plus,
    Minus,
    Star,
    Slash,
    Percent,
    EqEq,
    NotEq,
    Lt,
    Gt,
    Le,
    Ge,
    AndAnd,
    OrOr,
    Bang,
    Tilde,
    Amp,
    Pipe,
    Caret,
    Shl,
    Shr,

    Eof,
}

impl Tok {
    /// How the token is shown in "expected X, found Y" messages.
    pub fn describe(&self) -> String {
        let s = match self {
            Tok::Ident(name) => return format!("identifier `{name}`"),
            Tok::Int(_) => return "integer literal".into(),
            Tok::Eof => return "end of file".into(),
            Tok::Contract => "contract",
            Tok::Storage => "storage",
            Tok::Pub => "pub",
            Tok::Fn => "fn",
            Tok::Init => "init",
            Tok::Let => "let",
            Tok::If => "if",
            Tok::Else => "else",
            Tok::While => "while",
            Tok::Break => "break",
            Tok::Continue => "continue",
            Tok::Return => "return",
            Tok::True => "true",
            Tok::False => "false",
            Tok::U256 => "u256",
            Tok::Bool => "bool",
            Tok::Address => "address",
            Tok::Mapping => "mapping",
            Tok::Event => "event",
            Tok::Emit => "emit",
            Tok::Indexed => "indexed",
            Tok::Payable => "payable",
            Tok::View => "view",
            Tok::LBracket => "[",
            Tok::RBracket => "]",
            Tok::FatArrow => "=>",
            Tok::LBrace => "{",
            Tok::RBrace => "}",
            Tok::LParen => "(",
            Tok::RParen => ")",
            Tok::Comma => ",",
            Tok::Semi => ";",
            Tok::Colon => ":",
            Tok::Arrow => "->",
            Tok::Eq => "=",
            Tok::PlusEq => "+=",
            Tok::MinusEq => "-=",
            Tok::StarEq => "*=",
            Tok::Plus => "+",
            Tok::Minus => "-",
            Tok::Star => "*",
            Tok::Slash => "/",
            Tok::Percent => "%",
            Tok::EqEq => "==",
            Tok::NotEq => "!=",
            Tok::Lt => "<",
            Tok::Gt => ">",
            Tok::Le => "<=",
            Tok::Ge => ">=",
            Tok::AndAnd => "&&",
            Tok::OrOr => "||",
            Tok::Bang => "!",
            Tok::Tilde => "~",
            Tok::Amp => "&",
            Tok::Pipe => "|",
            Tok::Caret => "^",
            Tok::Shl => "<<",
            Tok::Shr => ">>",
        };
        format!("`{s}`")
    }
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Token {
    pub tok: Tok,
    pub span: Span,
}

fn keyword(word: &str) -> Option<Tok> {
    Some(match word {
        "contract" => Tok::Contract,
        "storage" => Tok::Storage,
        "pub" => Tok::Pub,
        "fn" => Tok::Fn,
        "init" => Tok::Init,
        "let" => Tok::Let,
        "if" => Tok::If,
        "else" => Tok::Else,
        "while" => Tok::While,
        "break" => Tok::Break,
        "continue" => Tok::Continue,
        "return" => Tok::Return,
        "true" => Tok::True,
        "false" => Tok::False,
        "u256" => Tok::U256,
        "bool" => Tok::Bool,
        "address" => Tok::Address,
        "mapping" => Tok::Mapping,
        "event" => Tok::Event,
        "emit" => Tok::Emit,
        "indexed" => Tok::Indexed,
        "payable" => Tok::Payable,
        "view" => Tok::View,
        _ => return None,
    })
}

pub fn lex(src: &str) -> Result<Vec<Token>> {
    let bytes = src.as_bytes();
    let mut tokens = Vec::new();
    let mut i = 0;

    while i < bytes.len() {
        let c = bytes[i];
        let start = i;

        // Whitespace and comments.
        if c.is_ascii_whitespace() {
            i += 1;
            continue;
        }
        if src[i..].starts_with("//") {
            i = src[i..].find('\n').map_or(bytes.len(), |n| i + n);
            continue;
        }
        if src[i..].starts_with("/*") {
            match src[i + 2..].find("*/") {
                Some(n) => i += 2 + n + 2,
                None => return Err(Error::new(Span::new(i, i + 2), "unterminated block comment")),
            }
            continue;
        }

        // Identifiers and keywords.
        if c.is_ascii_alphabetic() || c == b'_' {
            while i < bytes.len() && (bytes[i].is_ascii_alphanumeric() || bytes[i] == b'_') {
                i += 1;
            }
            let word = &src[start..i];
            let tok = keyword(word).unwrap_or_else(|| Tok::Ident(word.to_string()));
            tokens.push(Token { tok, span: Span::new(start, i) });
            continue;
        }

        // Integer literals: decimal or 0x-hex, `_` allowed as a separator.
        if c.is_ascii_digit() {
            while i < bytes.len() && (bytes[i].is_ascii_alphanumeric() || bytes[i] == b'_') {
                i += 1;
            }
            let span = Span::new(start, i);
            let text = &src[start..i];
            let value = u256::parse(text).ok_or_else(|| {
                Error::new(span, format!("invalid integer literal `{text}` (must fit in u256)"))
            })?;
            tokens.push(Token { tok: Tok::Int(value), span });
            continue;
        }

        // Operators and punctuation: longest match first.
        let two = src.get(i..i + 2).unwrap_or("");
        let (tok, len) = match two {
            "->" => (Tok::Arrow, 2),
            "=>" => (Tok::FatArrow, 2),
            "+=" => (Tok::PlusEq, 2),
            "-=" => (Tok::MinusEq, 2),
            "*=" => (Tok::StarEq, 2),
            "==" => (Tok::EqEq, 2),
            "!=" => (Tok::NotEq, 2),
            "<=" => (Tok::Le, 2),
            ">=" => (Tok::Ge, 2),
            "&&" => (Tok::AndAnd, 2),
            "||" => (Tok::OrOr, 2),
            "<<" => (Tok::Shl, 2),
            ">>" => (Tok::Shr, 2),
            _ => {
                let tok = match c {
                    b'{' => Tok::LBrace,
                    b'}' => Tok::RBrace,
                    b'(' => Tok::LParen,
                    b')' => Tok::RParen,
                    b'[' => Tok::LBracket,
                    b']' => Tok::RBracket,
                    b',' => Tok::Comma,
                    b';' => Tok::Semi,
                    b':' => Tok::Colon,
                    b'=' => Tok::Eq,
                    b'+' => Tok::Plus,
                    b'-' => Tok::Minus,
                    b'*' => Tok::Star,
                    b'/' => Tok::Slash,
                    b'%' => Tok::Percent,
                    b'<' => Tok::Lt,
                    b'>' => Tok::Gt,
                    b'!' => Tok::Bang,
                    b'~' => Tok::Tilde,
                    b'&' => Tok::Amp,
                    b'|' => Tok::Pipe,
                    b'^' => Tok::Caret,
                    _ => {
                        let ch = src[i..].chars().next().unwrap();
                        let span = Span::new(i, i + ch.len_utf8());
                        return Err(Error::new(span, format!("unexpected character `{ch}`")));
                    }
                };
                (tok, 1)
            }
        };
        i += len;
        tokens.push(Token { tok, span: Span::new(start, i) });
    }

    tokens.push(Token { tok: Tok::Eof, span: Span::new(src.len(), src.len()) });
    Ok(tokens)
}

#[cfg(test)]
mod tests {
    use super::*;

    fn toks(src: &str) -> Vec<Tok> {
        lex(src).unwrap().into_iter().map(|t| t.tok).collect()
    }

    #[test]
    fn keywords_operators_comments() {
        assert_eq!(
            toks("pub fn f() -> u256 { x <<= 1; } // hi\n/* block */ a>=b"),
            vec![
                Tok::Pub,
                Tok::Fn,
                Tok::Ident("f".into()),
                Tok::LParen,
                Tok::RParen,
                Tok::Arrow,
                Tok::U256,
                Tok::LBrace,
                Tok::Ident("x".into()),
                Tok::Shl,
                Tok::Eq,
                Tok::Int(u256::from_u64(1)),
                Tok::Semi,
                Tok::RBrace,
                Tok::Ident("a".into()),
                Tok::Ge,
                Tok::Ident("b".into()),
                Tok::Eof,
            ]
        );
    }

    #[test]
    fn rejects_bad_input() {
        assert!(lex("let x = 1 @ 2;").is_err());
        assert!(lex("/* never closed").is_err());
        assert!(lex("0xzz").is_err());
    }
}
