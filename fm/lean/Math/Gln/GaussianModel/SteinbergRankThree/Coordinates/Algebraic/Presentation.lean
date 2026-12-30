import Gln.GaussianModel.SteinbergRankThree.Coordinates.Algebraic.Defs
import Gln.GaussianModel.SteinbergRankThree.Frames.HaarMeasure
import Gln.GaussianModel.SteinbergRankThree.Lamination.Space

noncomputable section

namespace SteinbergRankThree.Coordinates
open Filter Topology GaussianFoundations GaussianFoundations.Galois Lin.Sub Maass Half

theorem tendsto_pow_nhdsGT {n : ℕ} (z : n ≠ 0) : Tendsto (fun ε : ℝ => ε ^ n) (𝓝[>] 0) (𝓝[>] 0) :=
  ((continuous_pow n).tendsto' (0 : ℝ) 0 (zero_pow z)).inf (tendsto_principal_principal.2 fun _ p => Set.mem_Ioi.2 (pow_pos p n))

variable [Datum] {σ : Scale} {K : Lin} [Tensor K] [Complete K] [AdicAction σ K] {J : Type}

def conditionsAt (g : G) (z : Hs) (w : ℝ) (A : J → Addr → ℝ) (Y : J → K.Sub Unit) : ℝ :=
  w ^ 3 - count (adic K (coefOf z.vec 0)) (lower _ z.vec) w (.range fun a => ⟨0, fun u => A a (u * g.1.1), Y a⟩)

def Presents (S : Surface K 𝔾 Lam.Point) : Prop := ∀ {V : Set Addr}, IsCompact V → ∀ H : ℝ, ∃ w₁ > 0,
  ∀ (J : Type) [Fintype J] (A : J → Addr → ℝ), (∀ a, IsThickness (A a)) → (∀ a u, 0 < A a u → A a u ≤ H ∧ u ∈ V) → ∀ w ∈ Set.Ioc 0 H, ∀ᶠ ε : ℝ in 𝓝[>] 0,
    ∃ α : Profile 𝔾, (1 - ε) * α.area ≤ (α.lower (ε ^ 4)).area ∧ ∀ s > (0 : ℝ), ∃ T, S.Fits T (s • α) ∧ T.width = s * w₁ ∧
      ∃ (C : J → K.Sub Unit) (X : K.Sub (J × Unit)) (U : Set Site), ∃ ν > 0, U.Countable ∧ (∀ a, On T.sitesᶜ (C a)) ∧
        X ≤ pi (fun a => T.space ⊓ C a) ∧ (∀ a, |T.unit * (s • α).area * rk (C a) / ν - s ^ 3 * mass (A a)| ≤ ε * s ^ 3) ∧
        ∀ᶠ x in S.generic, ∃ g z, Lam.place g z = x ∧ ∀ Y : J → K.Sub Unit, (∀ a, On Uᶜ (Y a)) →
          |exc X (pi fun a => T.K x (s • α) ⊔ Y a) / ν - conditionsAt g z (s * w) (s • A) Y| ≤ ε * s ^ 3

end SteinbergRankThree.Coordinates
