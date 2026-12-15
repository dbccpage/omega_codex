//! The island, the water, and the one bridge.

use super::Refusal;

pub const WAGON_WIDTH: f64 = 1.0;
pub const BRIDGE_SPAN: f64 = 1.0;
pub const BRIDGE_RISE: f64 = 1.0;
pub const SURROUNDED_BY_WATER: bool = true;

#[derive(Clone, Copy, Debug)]
pub struct Load {
    pub width_wagons: f64,
    pub is_slip: bool,
}

impl Load {
    pub fn slip() -> Self {
        Self {
            width_wagons: WAGON_WIDTH,
            is_slip: true,
        }
    }

    pub fn person() -> Self {
        Self {
            width_wagons: 2.0,
            is_slip: false,
        }
    }
}

#[derive(Clone, Debug)]
pub struct Crossing {
    pub span: f64,
    pub rise: f64,
    pub width_wagons: f64,
    pub material: &'static str,
    pub heights: [f64; 5],
}

pub struct Bridge;

impl Bridge {
    /// Deck height of the arch `y = 4 h t (1 - t)` on `t` in `[0, 1]`.
    pub fn height(x: f64) -> f64 {
        let t = x / BRIDGE_SPAN;
        4.0 * BRIDGE_RISE * t * (1.0 - t)
    }

    pub fn cross(load: Load) -> Result<Crossing, Refusal> {
        if !load.is_slip || load.width_wagons > WAGON_WIDTH {
            return Err(Refusal::PersonNotAdmitted);
        }
        let heights = sample_deck();
        if !arch_is_parabola(&heights) {
            return Err(Refusal::BridgeUnsound);
        }
        Ok(Crossing {
            span: BRIDGE_SPAN,
            rise: BRIDGE_RISE,
            width_wagons: WAGON_WIDTH,
            material: "wood",
            heights,
        })
    }
}

fn sample_deck() -> [f64; 5] {
    let mut heights = [0.0; 5];
    for i in 0..5 {
        let x = BRIDGE_SPAN * (i as f64) / 4.0;
        heights[i] = Bridge::height(x);
    }
    heights
}

fn arch_is_parabola(heights: &[f64; 5]) -> bool {
    if heights[0].abs() > 1e-12 || heights[4].abs() > 1e-12 {
        return false;
    }
    if (heights[2] - BRIDGE_RISE).abs() > 1e-12 {
        return false;
    }
    let d0 = heights[2] - 2.0 * heights[1] + heights[0];
    if d0 >= -1e-9 {
        return false;
    }
    for i in 1..3 {
        let d = heights[i + 2] - 2.0 * heights[i + 1] + heights[i];
        if (d - d0).abs() > 1e-9 {
            return false;
        }
    }
    true
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn the_deck_is_one_wagon_and_a_parabola() {
        let crossing = Bridge::cross(Load::slip()).unwrap();
        assert_eq!(crossing.material, "wood");
        assert!((crossing.width_wagons - 1.0).abs() < 1e-12);
        assert!((crossing.heights[0]).abs() < 1e-12);
        assert!((crossing.heights[2] - 1.0).abs() < 1e-12);
        assert!((crossing.heights[4]).abs() < 1e-12);
        assert!(SURROUNDED_BY_WATER);
    }

    #[test]
    fn a_person_does_not_fit() {
        assert!(matches!(
            Bridge::cross(Load::person()),
            Err(super::Refusal::PersonNotAdmitted)
        ));
    }
}
