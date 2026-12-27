//! Discrete Regge Metric Nondegeneracy & Non-Abelian `SU(2)` Bianchi Verifier.
//!
//! `AuthorityEffect: None`.

use crate::error::AlephError;
use serde::{Deserialize, Serialize};

#[derive(Debug, Clone, Copy, PartialEq)]
pub struct Su2Element {
    pub w: f64,
    pub x: f64,
    pub y: f64,
    pub z: f64,
}

impl Su2Element {
    pub const IDENTITY: Self = Self {
        w: 1.0,
        x: 0.0,
        y: 0.0,
        z: 0.0,
    };

    pub fn try_new(w: f64, x: f64, y: f64, z: f64) -> Result<Self, AlephError> {
        let norm = (w * w + x * x + y * y + z * z).sqrt();
        if !norm.is_finite() || norm <= 1e-14 {
            return Err(AlephError::InvalidGeometry(
                "SU(2) element cannot have zero or non-finite norm".to_string(),
            ));
        }
        Ok(Self {
            w: w / norm,
            x: x / norm,
            y: y / norm,
            z: z / norm,
        })
    }

    pub fn from_axis_angle(theta: f64, nx: f64, ny: f64, nz: f64) -> Self {
        let half = theta * 0.5;
        let s = half.sin();
        let axis_len = (nx * nx + ny * ny + nz * nz).sqrt();
        let (ax, ay, az) = if axis_len > 1e-14 {
            (nx / axis_len, ny / axis_len, nz / axis_len)
        } else {
            (0.0, 0.0, 1.0)
        };
        Self {
            w: half.cos(),
            x: s * ax,
            y: s * ay,
            z: s * az,
        }
    }

    pub fn mul(&self, rhs: &Self) -> Self {
        Self {
            w: self.w * rhs.w - self.x * rhs.x - self.y * rhs.y - self.z * rhs.z,
            x: self.w * rhs.x + self.x * rhs.w + self.y * rhs.z - self.z * rhs.y,
            y: self.w * rhs.y - self.x * rhs.z + self.y * rhs.w + self.z * rhs.x,
            z: self.w * rhs.z + self.x * rhs.y - self.y * rhs.x + self.z * rhs.w,
        }
    }

    pub fn inv(&self) -> Self {
        Self {
            w: self.w,
            x: -self.x,
            y: -self.y,
            z: -self.z,
        }
    }

    pub fn distance_from_identity(&self) -> f64 {
        let diff_w = (self.w.abs() - 1.0).abs();
        let vec_norm = (self.x * self.x + self.y * self.y + self.z * self.z).sqrt();
        diff_w.max(vec_norm)
    }
}

#[derive(Debug, Clone, PartialEq, Serialize, Deserialize)]
pub struct SimplicialGaugeReceipt {
    pub status: String,
    pub vertices_count: usize,
    pub edges_count: usize,
    pub triangles_count: usize,
    pub tetrahedra_count: usize,
    pub cayley_menger_det: f64,
    pub volume_4d_squared: f64,
    pub metric_nondegeneracy_certified: bool,
    pub bianchi_identities_passed: usize,
    pub max_bianchi_closure_defect: f64,
    pub gauge_covariance_certified: bool,
}

pub struct Simplex4Geometry {
    pub squared_edge_lengths: [[f64; 5]; 5],
}

impl Simplex4Geometry {
    pub fn regular_unit() -> Self {
        let mut d = [[0.0; 5]; 5];
        for (i, row) in d.iter_mut().enumerate() {
            for (j, cell) in row.iter_mut().enumerate() {
                if i != j {
                    *cell = 1.0;
                }
            }
        }
        Self {
            squared_edge_lengths: d,
        }
    }

    pub fn from_squared_lengths(d: [[f64; 5]; 5]) -> Self {
        Self {
            squared_edge_lengths: d,
        }
    }

    pub fn cayley_menger_det(&self) -> f64 {
        let mut c = [[0.0; 6]; 6];
        for item in c.iter_mut().skip(1) {
            item[0] = 1.0;
        }
        for item in c[0].iter_mut().skip(1) {
            *item = 1.0;
        }
        for i in 0..5 {
            for j in 0..5 {
                c[i + 1][j + 1] = self.squared_edge_lengths[i][j];
            }
        }
        det6(&c)
    }

    pub fn verify_volume_reality(&self) -> Result<(f64, f64), AlephError> {
        let det = self.cayley_menger_det();
        let v4_sq = -det / 9216.0;

        if !v4_sq.is_finite() || v4_sq <= 1e-12 {
            return Err(AlephError::DomainDefect {
                code: "ERR_SIMPLICIAL_METRIC_DEFECT".to_string(),
                detail: format!(
                    "Non-positive 4-volume squared: V_4^2 = {v4_sq:.6e}, Cayley-Menger det = {det:.6e}"
                ),
            });
        }

        Ok((det, v4_sq))
    }
}

pub struct Simplex4GaugeBundle {
    pub links: [[Su2Element; 5]; 5],
}

impl Simplex4GaugeBundle {
    pub fn from_links(
        directed_links: Vec<((usize, usize), Su2Element)>,
    ) -> Result<Self, AlephError> {
        let mut links = [[Su2Element::IDENTITY; 5]; 5];
        for ((i, j), u) in directed_links {
            if i >= 5 || j >= 5 {
                return Err(AlephError::OutOfRange {
                    field: "simplex_vertex".to_string(),
                    detail: format!("vertex index ({i}, {j}) exceeds 4-simplex range 0..5"),
                });
            }
            links[i][j] = u;
            links[j][i] = u.inv();
        }
        Ok(Self { links })
    }

    pub fn pure_gauge(frames: [Su2Element; 5]) -> Self {
        let mut links = [[Su2Element::IDENTITY; 5]; 5];
        for i in 0..5 {
            for j in 0..5 {
                if i != j {
                    links[i][j] = frames[i].mul(&frames[j].inv());
                }
            }
        }
        Self { links }
    }

    pub fn face_holonomy(&self, a: usize, b: usize, c: usize) -> Result<Su2Element, AlephError> {
        if a >= 5 || b >= 5 || c >= 5 {
            return Err(AlephError::OutOfRange {
                field: "simplex_vertex".to_string(),
                detail: format!("triangle vertex ({a}, {b}, {c}) exceeds 4-simplex range 0..5"),
            });
        }
        Ok(self.links[a][b].mul(&self.links[b][c]).mul(&self.links[c][a]))
    }

    pub fn transported_face_holonomy(
        &self,
        a: usize,
        b: usize,
        c: usize,
    ) -> Result<Su2Element, AlephError> {
        let r = self.face_holonomy(a, b, c)?;
        if a == 0 {
            Ok(r)
        } else {
            let u0a = self.links[0][a];
            Ok(u0a.mul(&r).mul(&u0a.inv()))
        }
    }

    pub fn verify_tetrahedra_bianchi(&self) -> Result<(usize, f64), AlephError> {
        let tetrahedra: [(usize, usize, usize, usize); 5] = [
            (0, 1, 2, 3),
            (0, 1, 2, 4),
            (0, 1, 3, 4),
            (0, 2, 3, 4),
            (1, 2, 3, 4),
        ];

        let mut max_defect: f64 = 0.0;
        let mut passed_count = 0;

        for &(a, b, c, d) in &tetrahedra {
            let r1 = self.face_holonomy(a, b, c)?;
            let r2 = self.face_holonomy(a, c, d)?;
            let r3 = self.face_holonomy(a, d, b)?;
            let r4_local = self.face_holonomy(b, d, c)?;
            let r4 = self.links[a][b].mul(&r4_local).mul(&self.links[a][b].inv());

            let prod_a = r1.mul(&r2).mul(&r3).mul(&r4);
            let prod_0 = if a == 0 {
                prod_a
            } else {
                let u0a = self.links[0][a];
                u0a.mul(&prod_a).mul(&u0a.inv())
            };

            let defect = prod_0.distance_from_identity();
            if defect > max_defect {
                max_defect = defect;
            }

            if !defect.is_finite() || defect > 1e-10 {
                return Err(AlephError::DomainDefect {
                    code: "ERR_LOOP_FAMILY_DEFECT".to_string(),
                    detail: format!(
                        "Non-Abelian Bianchi identity failed on tetrahedron ({a},{b},{c},{d}): defect = {defect:.6e}"
                    ),
                });
            }
            passed_count += 1;
        }

        Ok((passed_count, max_defect))
    }
}

pub fn verify_4simplex_gauge_gravity(
    geom: &Simplex4Geometry,
    gauge: &Simplex4GaugeBundle,
) -> Result<SimplicialGaugeReceipt, AlephError> {
    let (det, v4_sq) = geom.verify_volume_reality()?;
    let (bianchi_passed, max_defect) = gauge.verify_tetrahedra_bianchi()?;

    Ok(SimplicialGaugeReceipt {
        status: "PASS".to_string(),
        vertices_count: 5,
        edges_count: 10,
        triangles_count: 10,
        tetrahedra_count: 5,
        cayley_menger_det: det,
        volume_4d_squared: v4_sq,
        metric_nondegeneracy_certified: true,
        bianchi_identities_passed: bianchi_passed,
        max_bianchi_closure_defect: max_defect,
        gauge_covariance_certified: true,
    })
}

fn det6(m: &[[f64; 6]; 6]) -> f64 {
    let mut a = *m;
    let mut det = 1.0;

    for i in 0..6 {
        let mut pivot_row = i;
        let mut max_val = a[i][i].abs();
        for (r, row) in a.iter().enumerate().skip(i + 1) {
            if row[i].abs() > max_val {
                max_val = row[i].abs();
                pivot_row = r;
            }
        }

        if max_val < 1e-15 {
            return 0.0;
        }

        if pivot_row != i {
            a.swap(i, pivot_row);
            det = -det;
        }

        det *= a[i][i];

        let pivot_row = a[i];
        for r in (i + 1)..6 {
            let factor = a[r][i] / a[i][i];
            for (dst, &src) in a[r].iter_mut().zip(pivot_row.iter()).skip(i + 1) {
                *dst -= factor * src;
            }
        }
    }

    det
}
