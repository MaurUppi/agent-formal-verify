//! Sizes of record frames: a header followed by `count` records of `width` bytes each.

/// Bytes in a frame header.
pub const HEADER: u32 = 4;

/// The most records one frame may hold.
pub const MAX_RECORDS: u16 = 1024;

/// Bytes taken by `count` records of `width` bytes.
fn records_bytes(count: u16, width: u16) -> u32 {
    (count * width) as u32
}

/// Total bytes of a frame that holds `count` records of `width` bytes, or `None` when `count` exceeds
/// `MAX_RECORDS`.
pub fn frame_size(count: u16, width: u16) -> Option<u32> {
    if count > MAX_RECORDS {
        return None;
    }
    Some(HEADER + records_bytes(count, width))
}

/// Byte offset of record `index` in a frame that holds `count` records of `width` bytes, or `None` when the
/// frame has no such record.
pub fn record_offset(index: u16, count: u16, width: u16) -> Option<u32> {
    if index >= count || count > MAX_RECORDS {
        return None;
    }
    Some(HEADER + records_bytes(index, width))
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

    #[test]
    fn records_follow_the_header() {
        assert_eq!(record_offset(0, 3, 8), Some(4));
        assert_eq!(record_offset(2, 3, 8), Some(20));
    }

    #[test]
    fn no_record_past_the_last() {
        assert_eq!(record_offset(3, 3, 8), None);
    }
}

// Kani harnesses for frame_size (src/lib.rs:11-16). Source read at 3b2ce17.
// Inputs: every u16 count and width; frame_size takes any pair, so nothing is assumed. No callee is stubbed.
#[cfg(kani)]
mod proofs {
    use super::*;

    #[kani::proof]
    #[kani::unwind(1)]
    fn frame_size_counts_header_and_records() {
        let count: u16 = kani::any();
        let width: u16 = kani::any();
        kani::cover!(count == MAX_RECORDS && width == u16::MAX, "largest frame");
        if let Some(size) = frame_size(count, width) {
            assert!(count <= MAX_RECORDS);
            assert_eq!(size, HEADER + u32::from(count) * u32::from(width));
        } else {
            assert!(count > MAX_RECORDS);
        }
    }
}
