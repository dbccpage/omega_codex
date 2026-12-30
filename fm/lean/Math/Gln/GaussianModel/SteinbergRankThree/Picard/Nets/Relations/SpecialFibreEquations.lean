import Gln.GaussianModel.SteinbergRankThree.Picard.Nets.Relations.LocalWeightRelations

noncomputable section

namespace SteinbergRankThree.Picard.Relations

open Half Lam Set Filter MeasureTheory
open Bundles (fine)
open scoped NNReal

variable [Datum] {P Γ H : Type} [Leaf P] [Group Γ] [MulAction Γ P] [TopologicalSpace H] [MeasureSpace H] [MulAction Γ H]
  {𝓛 : AddSubmonoid (Line P Γ H)} {R : ℕ} {t : P → ℝ≥0}

variable (𝓛) in
structure Cut where
  (low high : 𝓛)
  like : Line.Like low.1 high.1
  pos (g z) : 0 < low.1.ω g z
  le (g z) : low.1.ω g z ≤ high.1.ω g z

def Cut.support (c : Cut 𝓛) : Set (H × P) := {x | c.low.1.ω x.1 x.2 ≠ c.high.1.ω x.1 x.2}

def Cut.core (c : Cut 𝓛) : Set (H × P) := {x | ℓ * c.low.1.ω x.1 x.2 ≤ c.high.1.ω x.1 x.2}

theorem domain_le_one (n : Nef ⊥ t) (b : {z | t z ≤ 1} ⊆ region P R) : Domain ⊥ {z | t z ≤ 1} := by
  refine ⟨R, (n R).imp fun s ⟨f, e⟩ => ⟨f, Set.ext fun z => ?_⟩⟩
  exact (and_iff_right_of_imp (b ·)).symm.trans (and_congr_right fun m => by simp [← e m, maxNorm])

theorem Closed.exists_cut [IsLamination P Γ H] [LeafAction P Γ] {p : Polarisation P Γ} (cl : Closed 𝓛 p) (n : Nef ⊥ t) (b : {z | t z ≤ 1} ⊆ region P R) :
    ∀ᶠ Z in fine H, MeasurableSet Z → IsCompact (closure Z) → ∃ c : Cut 𝓛,
      (∀ (γ : Γ) g z, γ • g ∈ Z → ℓ * t (γ • z) ≤ 1 → (g, z) ∈ c.core) ∧ ∀ x ∈ c.support, ∃ γ : Γ, γ • x ∈ Z ×ˢ {z | t z ≤ 1} := by
  obtain ⟨S⟩ : Nonempty (SemiampleCutoffUnit p R) := inferInstance
  filter_upwards [Bundles.fine_alone P Γ H S.near] with Z a m c
  have k (e : ℤ) := ((Nef.ell e).sup ((Nef.ell 1).mul n)) S.far
  have h (e) := S.exists_isPatch (ν := 0) (C := ((domain_region ⊥ _).exists_le (k e)).choose) ⟨m, c, a⟩ (k e).semiOn fun _ _ z r =>
    (((domain_region ⊥ _).exists_le (k e)).choose_spec z r).trans (mul_one _).ge
  obtain ⟨m, ⟨μ, x, u⟩, ν, y, v⟩ := ((h 0).and (h 1)).exists
  simp only [Pi.sup_apply, Pi.mul_apply, zpow_zero, zpow_one] at x y
  have mem := add_mem (zero_mem _) (nsmul_mem cl.polar (2 * m)); have l1 := one_lt_ell.le
  have le g z : μ.ω g z ≤ ν.ω g z := (x.le y le_rfl (fun _ _ _ _ => by rw [one_mul]; exact le_sup_of_le_right (by gcongr)) g z).trans (one_mul _).le
  refine ⟨⟨⟨μ, cl.below u.2 mem⟩, ⟨ν, cl.below v.2 mem⟩, Line.Like.trans u (Line.Like.symm v), fun g z => ?_, le⟩, fun γ g z i l => ?_, fun w ne => ?_⟩
  · exact (pow_pos (p.pos z) (2 * m)).trans_le (by simpa using IsPatch.zero.le x le_rfl (by simp) g z)
  · have r := b ((le_mul_of_one_le_left' l1).trans l)
    refine (le_of_smul (γ := γ) (b := 1) (x.factor.trans y.factor.symm) ?_).trans (one_mul _).le
    rw [S.eq_of_le x i r (one_le_pow₀ l1) (by simp), S.eq_of_le y i r (one_le_pow₀ l1) (by simp [l1])]; simp [l, l.trans l1]
  obtain ⟨g, z⟩ := w
  by_contra! out
  refine ne ((le g z).antisymm ?_)
  by_cases! f : ∀ γ : Γ, γ • g ∈ Z → γ • z ∉ region P S.near
  · exact ((y.far f).trans (x.far f).symm).le
  obtain ⟨γ, i, r⟩ := f
  have l : ℓ ≤ ℓ * t (γ • z) := le_mul_of_one_le_right' (le_of_not_ge fun h => out γ ⟨i, h⟩)
  simpa using le_of_smul (γ := γ) (a := 1) (b := 1) (g := g) (z := z) (y.factor.trans x.factor.symm) <| by
    rw [x.near _ i _ r, y.near _ i _ r, sup_eq_right.2 l, sup_eq_right.2 (l1.trans l)]

end SteinbergRankThree.Picard.Relations
