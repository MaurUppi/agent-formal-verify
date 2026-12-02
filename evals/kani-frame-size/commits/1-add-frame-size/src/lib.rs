//! Sizes of record frames: a header followed by `count` records of `width` bytes each.

/// Bytes in a frame header.
pub const HEADER: u32 = 4;

/// The most records one frame may hold.
pub const MAX_RECORDS: u16 = 1024;

/// Total bytes of a frame that holds `count` records of `width` bytes, or `None` when `count` exceeds
/// `MAX_RECORDS`.
pub fn frame_size(count: u16, width: u16) -> Option<u32> {
    if count > MAX_RECORDS {
        return None;
    }
    Some(HEADER + u32::from(count) * u32::from(width))
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn counts_the_header_and_every_record() {
        assert_eq!(frame_size(3, 8), Some(28));
        assert_eq!(frame_size(0, 8), Some(4));
    }

    #[test]
    fn rejects_too_many_records() {
        assert_eq!(frame_size(MAX_RECORDS + 1, 1), None);
    }
}
