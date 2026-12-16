//! The abstract syntax tree produced by the parser.

use crate::error::Span;
use crate::u256::U256;

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Type {
    U256,
    Bool,
    Address,
}

impl Type {
    /// The Solidity ABI name, used to build function signatures and selectors.
    pub fn abi_name(self) -> &'static str {
        match self {
            Type::U256 => "uint256",
            Type::Bool => "bool",
            Type::Address => "address",
        }
    }

    pub fn name(self) -> &'static str {
        match self {
            Type::U256 => "u256",
            Type::Bool => "bool",
            Type::Address => "address",
        }
    }
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Ident {
    pub name: String,
    pub span: Span,
}

#[derive(Debug, Clone)]
pub struct Contract {
    pub name: Ident,
    pub storage: Vec<StorageDecl>,
    pub events: Vec<EventDecl>,
    pub init: Option<FnDecl>,
    pub fns: Vec<FnDecl>,
}

/// `storage name: ty;` gets the next storage slot, in declaration order.
#[derive(Debug, Clone)]
pub struct StorageDecl {
    pub name: Ident,
    pub ty: StorageTy,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum StorageTy {
    Value(Type),
    /// `mapping(K1 => mapping(K2 => V))` is stored flattened as `keys: [K1, K2]`.
    Mapping {
        keys: Vec<Type>,
        value: Type,
    },
}

/// `event Name(indexed a: address, b: u256);`
#[derive(Debug, Clone)]
pub struct EventDecl {
    pub name: Ident,
    pub params: Vec<EventParam>,
}

#[derive(Debug, Clone)]
pub struct EventParam {
    pub name: Ident,
    pub ty: Type,
    /// Indexed parameters become log topics; the rest are ABI-encoded into the log data.
    pub indexed: bool,
}

impl EventDecl {
    /// The canonical signature whose hash is topic 0, e.g. `Transfer(address,address,uint256)`.
    pub fn signature(&self) -> String {
        let params: Vec<_> = self.params.iter().map(|p| p.ty.abi_name()).collect();
        format!("{}({})", self.name.name, params.join(","))
    }
}

#[derive(Debug, Clone)]
pub struct Param {
    pub name: Ident,
    pub ty: Type,
}

#[derive(Debug, Clone)]
pub struct FnDecl {
    pub name: Ident,
    /// `pub` functions are reachable from outside through the ABI dispatcher.
    pub public: bool,
    /// May receive ETH. Only `pub` functions and `init` can be payable.
    pub payable: bool,
    /// Must not modify state: no storage writes, events or ETH transfers.
    pub view: bool,
    pub params: Vec<Param>,
    pub ret: Option<Type>,
    pub body: Block,
}

impl FnDecl {
    /// The canonical ABI signature, e.g. `transfer(address,uint256)`.
    pub fn abi_signature(&self) -> String {
        let params: Vec<_> = self.params.iter().map(|p| p.ty.abi_name()).collect();
        format!("{}({})", self.name.name, params.join(","))
    }
}

#[derive(Debug, Clone)]
pub struct Block {
    pub stmts: Vec<Stmt>,
    pub span: Span,
}

#[derive(Debug, Clone)]
pub struct Stmt {
    pub kind: StmtKind,
    pub span: Span,
}

#[derive(Debug, Clone)]
pub enum StmtKind {
    Let {
        name: Ident,
        ty: Option<Type>,
        value: Expr,
    },
    /// `target = value`, or `target op= value` when `op` is set.
    Assign {
        target: Place,
        op: Option<BinOp>,
        value: Expr,
    },
    If {
        cond: Expr,
        then: Block,
        els: Option<Block>,
    },
    While {
        cond: Expr,
        body: Block,
    },
    Break,
    Continue,
    Return(Option<Expr>),
    Emit {
        event: Ident,
        args: Vec<Expr>,
    },
    Expr(Expr),
}

/// Something that can be assigned to: a variable, or a fully indexed mapping entry.
#[derive(Debug, Clone)]
pub struct Place {
    pub name: Ident,
    /// Empty for plain variables; one key per mapping level for `m[a][b]`.
    pub keys: Vec<Expr>,
    pub span: Span,
}

#[derive(Debug, Clone)]
pub struct Expr {
    pub kind: ExprKind,
    pub span: Span,
}

#[derive(Debug, Clone)]
pub enum ExprKind {
    Int(U256),
    Bool(bool),
    Var(String),
    /// `m[k1][k2]`: a read from a storage mapping.
    Index {
        name: Ident,
        keys: Vec<Expr>,
    },
    /// `address(e)` or `u256(e)`.
    Cast {
        ty: Type,
        expr: Box<Expr>,
    },
    Call {
        name: Ident,
        args: Vec<Expr>,
    },
    Unary {
        op: UnOp,
        expr: Box<Expr>,
    },
    Binary {
        op: BinOp,
        lhs: Box<Expr>,
        rhs: Box<Expr>,
    },
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum UnOp {
    /// Logical not on `bool`.
    Not,
    /// Bitwise not on `u256`.
    BitNot,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum BinOp {
    Add,
    Sub,
    Mul,
    Div,
    Mod,
    Shl,
    Shr,
    BitAnd,
    BitOr,
    BitXor,
    Eq,
    Ne,
    Lt,
    Gt,
    Le,
    Ge,
    And,
    Or,
}

impl BinOp {
    pub fn symbol(self) -> &'static str {
        match self {
            BinOp::Add => "+",
            BinOp::Sub => "-",
            BinOp::Mul => "*",
            BinOp::Div => "/",
            BinOp::Mod => "%",
            BinOp::Shl => "<<",
            BinOp::Shr => ">>",
            BinOp::BitAnd => "&",
            BinOp::BitOr => "|",
            BinOp::BitXor => "^",
            BinOp::Eq => "==",
            BinOp::Ne => "!=",
            BinOp::Lt => "<",
            BinOp::Gt => ">",
            BinOp::Le => "<=",
            BinOp::Ge => ">=",
            BinOp::And => "&&",
            BinOp::Or => "||",
        }
    }
}
