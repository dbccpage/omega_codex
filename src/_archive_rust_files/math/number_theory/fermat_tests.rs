use super::{fermat::*, lean_nat::NatLimitError};
use num_bigint::BigUint;

#[test]
fn generated_functions_match_lean_evaluation() {
    let mut count = 0;
    for row in include_str!("fermat_values.tsv").lines() {
        let values: Vec<_> = row.split('\t').collect();
        let [index, number, product] = values.as_slice() else {
            panic!("a reference row must contain an index, number, and product");
        };
        let index: u32 = index.parse().unwrap();
        assert_eq!(index, count);
        let number: BigUint = number.parse().unwrap();
        let product: BigUint = product.parse().unwrap();
        assert_eq!(fermat_num(index, 2049), Ok(number));
        assert_eq!(fermat_product(index, 2049), Ok(product));
        count += 1;
    }
    assert_eq!(count, 12);
}

#[test]
fn exact_bounds_and_recurrence() {
    assert_eq!(fermat_product(0, 1), Ok(1u32.into()));
    assert_eq!(fermat_product(0, 0), Err(NatLimitError::Bits));
    assert_eq!(fermat_num(11, 2048), Err(NatLimitError::Bits));
    assert_eq!(fermat_num(u32::MAX, 4096), Err(NatLimitError::Bits));
    for index in 0..11 {
        let current = fermat_product(index, 2049).unwrap();
        let next = fermat_product(index + 1, 2049).unwrap();
        assert_eq!(current * fermat_num(index, 2049).unwrap(), next);
    }
}

#[test]
fn exact_bit_limits_and_large_rejected_indices() {
    assert_eq!(fermat_num(0, 2), Ok(3u32.into()));
    assert_eq!(fermat_num(0, 1), Err(NatLimitError::Bits));
    assert_eq!(fermat_num(11, 2049).unwrap().bits(), 2049);
    assert_eq!(fermat_product(11, 2048).unwrap().bits(), 2048);
    assert_eq!(fermat_product(11, 2047), Err(NatLimitError::Bits));
    assert_eq!(fermat_product(u32::MAX, 16), Err(NatLimitError::Bits));
}

#[test]
fn threshold_results_agree_with_independent_bit_shifts() {
    let one = BigUint::from(1u32);
    for index in 0..=14 {
        let exponent = 1u32 << index;
        let center = &one << exponent;
        let product_bits = u64::from(exponent);
        assert_eq!(fermat_product(index, product_bits), Ok(&center - &one));
        assert_eq!(
            fermat_product(index, product_bits - 1),
            Err(NatLimitError::Bits)
        );
        assert_eq!(fermat_num(index, product_bits + 1), Ok(&center + &one));
        assert_eq!(fermat_num(index, product_bits), Err(NatLimitError::Bits));
    }
}
