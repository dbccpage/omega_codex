
pub fn verify() -> Result<usize, &'static str> {
    let phi_3 = totient(3)?;
    let phi_4 = totient(4)?;
    let phi_12 = totient(12)?;
    let product = phi_3.checked_mul(phi_4).ok_or("totient overflow")?;
    if product != phi_12 {
        return Err("φ(3)φ(4) is not φ(12)");
    }
    Ok(phi_12)
}

fn totient(n: usize) -> Result<usize, &'static str> {
    if n == 0 {
        return Err("conductor 0");
    }
    Ok(engine_number_theory::polynomial::euler_phi(n))
}

#[cfg(test)]
mod math_ownership {
    use super::*;

    #[test]
    fn public_campaign_keeps_its_exact_result() {
        assert_eq!(verify(), Ok(4));
        assert_eq!((totient(3), totient(4), totient(12)), (Ok(2), Ok(2), Ok(4)));
    }

    #[test]
    fn zero_unit_and_native_word_boundaries_keep_their_policy() {
        assert_eq!(totient(0), Err("conductor 0"));
        assert_eq!(totient(1), Ok(1));
        let high_power = 1usize << (usize::BITS - 1);
        assert_eq!(totient(high_power), Ok(high_power / 2));
    }
}
