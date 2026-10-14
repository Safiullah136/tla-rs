//! `prost`: the `alloc` paths of the generated types, and what the dropped `Enumeration` derive gave
//! the two generated enums (`TryFrom<i32>`, `Default`).
pub mod alloc { pub use std::{string, vec}; }
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct UnknownEnumValue(pub i32);
impl std::fmt::Display for UnknownEnumValue {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result { write!(f, "unknown enum value {}", self.0) }
}
impl std::error::Error for UnknownEnumValue {}

use crate::ports::kad::proto::{ConnectionType, MessageType};
impl TryFrom<i32> for MessageType {
    type Error = UnknownEnumValue;
    fn try_from(v: i32) -> Result<MessageType, UnknownEnumValue> {
        match v {
            0 => Ok(MessageType::PutValue), 1 => Ok(MessageType::GetValue), 2 => Ok(MessageType::AddProvider),
            3 => Ok(MessageType::GetProviders), 4 => Ok(MessageType::FindNode), 5 => Ok(MessageType::Ping),
            _ => Err(UnknownEnumValue(v)),
        }
    }
}
impl Default for MessageType { fn default() -> MessageType { MessageType::PutValue } }
impl TryFrom<i32> for ConnectionType {
    type Error = UnknownEnumValue;
    fn try_from(v: i32) -> Result<ConnectionType, UnknownEnumValue> {
        match v {
            0 => Ok(ConnectionType::NotConnected), 1 => Ok(ConnectionType::Connected),
            2 => Ok(ConnectionType::CanConnect), 3 => Ok(ConnectionType::CannotConnect),
            _ => Err(UnknownEnumValue(v)),
        }
    }
}
impl Default for ConnectionType { fn default() -> ConnectionType { ConnectionType::NotConnected } }
