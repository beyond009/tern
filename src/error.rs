//! Source spans and compiler diagnostics.

use std::fmt;

/// A byte range in the source text.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Default)]
pub struct Span {
    pub start: usize,
    pub end: usize,
}

impl Span {
    pub fn new(start: usize, end: usize) -> Self {
        Self { start, end }
    }

    /// The smallest span covering both `self` and `other`.
    pub fn to(self, other: Span) -> Span {
        Span::new(self.start.min(other.start), self.end.max(other.end))
    }
}

/// A compile error pointing at a piece of source code.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Error {
    pub span: Span,
    pub msg: String,
}

impl Error {
    pub fn new(span: Span, msg: impl Into<String>) -> Self {
        Self { span, msg: msg.into() }
    }

    /// Render the error rustc-style, with the offending line and a caret underline.
    pub fn render(&self, file: &str, src: &str) -> String {
        let start = self.span.start.min(src.len());
        let line_start = src[..start].rfind('\n').map_or(0, |i| i + 1);
        let line_end = src[start..].find('\n').map_or(src.len(), |i| start + i);
        let line_no = src[..start].matches('\n').count() + 1;
        let col = src[line_start..start].chars().count() + 1;
        let text = &src[line_start..line_end];
        let underline_len = src[start..self.span.end.clamp(start, line_end)].chars().count().max(1);
        let gutter = " ".repeat(line_no.to_string().len());
        format!(
            "error: {msg}\n{gutter}--> {file}:{line_no}:{col}\n{gutter} |\n{line_no} | {text}\n{gutter} | {pad}{carets}\n",
            msg = self.msg,
            pad = " ".repeat(col - 1),
            carets = "^".repeat(underline_len),
        )
    }
}

impl fmt::Display for Error {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "{} (at byte {})", self.msg, self.span.start)
    }
}

impl std::error::Error for Error {}

pub type Result<T> = std::result::Result<T, Error>;
