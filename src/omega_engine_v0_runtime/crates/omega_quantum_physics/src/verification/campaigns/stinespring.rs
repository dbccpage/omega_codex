use linear_algebra::exact_field::matrix;
use num_bigint::BigInt;
use num_rational::BigRational;

pub fn verify() -> Result<BigRational, &'static str> {
    let (v0, v1, by_squares) = stinespring_columns_and_squares()?;
    verify_columns(&v0, &v1, &by_squares)
}

fn stinespring_columns_and_squares(
) -> Result<([BigRational; 4], [BigRational; 4], BigRational), &'static str> {
    let zero = ratio(0, 1)?;
    let one = ratio(1, 1)?;
    let three = ratio(3, 5)?;
    let four = ratio(4, 5)?;
    let by_squares = &three * &three + &four * &four;
    let v0 = [one, zero.clone(), zero.clone(), zero.clone()];
    let v1 = [zero.clone(), zero, three, four];
    Ok((v0, v1, by_squares))
}

fn verify_columns(
    v0: &[BigRational; 4],
    v1: &[BigRational; 4],
    amplitude_squares: &BigRational,
) -> Result<BigRational, &'static str> {
    let zero = ratio(0, 1)?;
    let one = ratio(1, 1)?;
    let g00 = dot(v0, v0)?;
    let g11 = dot(v1, v1)?;
    let g01 = dot(v0, v1)?;
    if g00 != one || g11 != one || g01 != zero {
        return Err("Stinespring Gram matrix is not I");
    }
    if amplitude_squares != &g11 {
        return Err("amplitude squares disagree with the Gram entry");
    }
    Ok(g11)
}

fn dot(left: &[BigRational; 4], right: &[BigRational; 4]) -> Result<BigRational, &'static str> {
    matrix::dot(left, right).map_err(|_| "Stinespring columns must have equal length")
}

fn ratio(numer: i64, denom: i64) -> Result<BigRational, &'static str> {
    if denom == 0 {
        return Err("zero denominator");
    }
    Ok(BigRational::new(BigInt::from(numer), BigInt::from(denom)))
}

#[cfg(test)]
mod tests {
    use super::*;

    fn prior_dot(left: &[BigRational; 4], right: &[BigRational; 4]) -> BigRational {
        &left[0] * &right[0] + &left[1] * &right[1] + &left[2] * &right[2] + &left[3] * &right[3]
    }

    #[test]
    fn signed_products_and_exact_cancellation_match_prior_dot() -> Result<(), &'static str> {
        let left = [ratio(1, 2)?, ratio(-2, 3)?, ratio(3, 4)?, ratio(-4, 5)?];
        let signed = [ratio(2, 3)?, ratio(3, 4)?, ratio(-4, 5)?, ratio(5, 6)?];
        let cancelling = [ratio(2, 1)?, ratio(3, 1)?, ratio(4, 1)?, ratio(5, 2)?];
        for (right, expected) in [(signed, ratio(-43, 30)?), (cancelling, ratio(0, 1)?)] {
            assert_eq!(prior_dot(&left, &right), expected);
            assert_eq!(dot(&left, &right)?, expected);
        }
        Ok(())
    }

    #[test]
    fn fixture_gram_matches_prior_dot_and_amplitude_squares() -> Result<(), &'static str> {
        let (v0, v1, by_squares) = stinespring_columns_and_squares()?;
        for (left, right, expected) in [
            (&v0, &v0, ratio(1, 1)?),
            (&v1, &v1, ratio(1, 1)?),
            (&v0, &v1, ratio(0, 1)?),
        ] {
            assert_eq!(prior_dot(left, right), expected);
            assert_eq!(dot(left, right)?, expected);
        }
        assert_eq!(verify_columns(&v0, &v1, &by_squares)?, by_squares);
        assert_eq!(verify()?, ratio(1, 1)?);
        Ok(())
    }

    #[test]
    fn rejects_either_nonunit_column_and_nonorthogonal_unit_columns() -> Result<(), &'static str> {
        let (v0, v1, by_squares) = stinespring_columns_and_squares()?;
        let mut scaled = v1.clone();
        scaled[2] = ratio(6, 5)?;
        for (left, right) in [(&scaled, &v0), (&v0, &scaled), (&v1, &v1)] {
            assert_eq!(
                verify_columns(left, right, &by_squares),
                Err("Stinespring Gram matrix is not I")
            );
        }
        Ok(())
    }

    #[test]
    fn rejects_disagreeing_squares_after_checking_the_gram() -> Result<(), &'static str> {
        let (v0, v1, _) = stinespring_columns_and_squares()?;
        let wrong_squares = ratio(0, 1)?;
        assert_eq!(
            verify_columns(&v0, &v1, &wrong_squares),
            Err("amplitude squares disagree with the Gram entry")
        );
        assert_eq!(
            verify_columns(&v0, &v0, &wrong_squares),
            Err("Stinespring Gram matrix is not I")
        );
        Ok(())
    }

    #[test]
    fn rejects_zero_denominator() {
        assert_eq!(ratio(1, 0), Err("zero denominator"));
    }
}
