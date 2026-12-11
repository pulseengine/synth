// Planted fixture for the `lever-docs` checker (ci.yml job `lever-docs`).
// It is under tests/, so the live scan of the real tree never reads it.
pub fn documented() -> bool {
    std::env::var("SYNTH_PLANTED_DOCUMENTED").is_ok()
}

pub fn undocumented() -> bool {
    // Read in non-test code, absent from docs/levers.md: must be refused.
    std::env::var("SYNTH_PLANTED_UNDOCUMENTED").is_ok()
}

#[cfg(test)]
mod tests {
    #[test]
    fn test_only() {
        let _ = std::env::var("SYNTH_PLANTED_TEST_ONLY");
    }
}
