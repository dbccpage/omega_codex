import Gln.GaussianModel.SteinbergForms.Lifting.Rounding.MapsToTwists

noncomputable section

namespace SteinbergForms.Lifting
open CategoryTheory Limits RamanujanBound Slicing Preadditive Real

variable {D : Type*} [Category* D] [Preadditive D] [HasZeroObject D] [HasShift D ℤ] [∀ n : ℤ, (shiftFunctor D n).Additive] [Pretriangulated D]
  {r : ℕ} {σ : Stability D} {a b s t θ δ : ℝ} {A F P K T Y Z : D}

scoped notation "mid" => (π / 2 - 9 / 100 : ℝ)

variable (σ) in
structure IsQuot (φ : Y ⟶ Z) : Prop where
  between : σ.Between (-(9 / 100)) (1 / 10) Z
  fibre : ∃ (F : D) (j : F ⟶ Y), IsTri j φ ∧ σ.below (1 / 10) F

section
variable [IsTriangulated D]

theorem mass_lo_ext (c : IsExt A Y Z) (a b : ℝ) (l : b + 1 / 50 ≤ a := by angles) :
    σ.mass (σ.lo b Y) ≤ 10 ^ 5 * (σ.mass (σ.lo a A) + σ.mass (σ.lo a Z)) := by
  have := σ.mass_lo_ext c (w := 1 / 50) ⟨by norm_num, by angles⟩ l
  have k := (abs_le.1 (cos_bound (x := 1 / 50) (by norm_num))).2
  norm_num at k
  nlinarith [σ.mass_nonneg (σ.lo b Y)]

theorem abs_proj_le_mass (σ : Stability D) (θ Z) : -σ.mass Z ≤ σ.proj θ Z ∧ σ.proj θ Z ≤ σ.mass Z :=
  abs_le.1 ((σ.abs_proj_le θ Z).trans (σ.norm_Z_le Z))

theorem IsQuot.kill {φ : Y ⟶ Z} (h : IsQuot σ φ) {ρ : A ⟶ Z} {q : Z ⟶ K} (c : IsTri ρ q) (l : σ.below (1 / 10) A) :
    ∃ (T : D) (u : Z ⟶ T), IsQuot σ (φ ≫ u) ∧ ρ ≫ u = 0 ∧ σ.proj mid T = σ.rk mid K := by
  obtain ⟨I, _, _, -, -, t, _, t'⟩ := exists_image c l.mono h.1.1
  have b := (c.isExt.below₃ l h.1.2).between_hi (-(9 / 100))
  obtain ⟨F, _, d, f⟩ := h.2
  obtain ⟨F', _, d'⟩ := IsTri.cocone (φ ≫ q ≫ σ.hiπ (-(9 / 100)) K)
  obtain ⟨_, _, o, -⟩ := d.octahedral_cocone t d'
  exact ⟨_, _, ⟨b, _, _, d', o.isExt.below₂ f (t'.isExt.below₂ l (σ.below_lo ..).mono)⟩, by simp [c.zero_assoc],
    (σ.rk_eq_proj b.mono).symm.trans (σ.rk_hi K)⟩

theorem mass_lo_cone {C C' : D} {u : P ⟶ K} {w : K ⟶ T} {q : K ⟶ C} {q' : T ⟶ C'} (c : IsTri u q) (c' : IsTri (u ≫ w) q') (k : σ.above s K)
    (t : σ.above (-(9 / 100)) T) (top : σ.below (1 / 10) C') (low : σ.mass (σ.lo (-(1 / 25)) P) ≤ δ) (inj : σ.rk mid C' ≤ σ.proj mid T - σ.proj mid P + δ)
    (l : s ≤ -(1 / 10) := by angles) : σ.mass (σ.lo (s - 1 / 50) C) ≤ 10 ^ 13 * δ := by
  have pos := (σ.mass_nonneg _).trans low
  have m : σ.mass (σ.lo (-π - 3 / 50) C') ≤ 10 ^ 5 * δ := by
    grw [mass_lo_ext c'.isExt.rot (-π - 1 / 25) (-π - 3 / 50), σ.mass_lo_eq_zero.2 t.mono,
      σ.mass_iso ((σ.cuts (-(1 / 25)) P).shift (θ := -π - 1 / 25) 1 (by push_cast; ring)).loIso, σ.isNorm.shift, low, zero_add]
  have m' : σ.mass (σ.lo (-(1 / 10)) C') ≤ 10 ^ 8 * δ := by
    have c₁ := σ.cuts_lo (a := -π - 3 / 50) (b := -(1 / 10)) (by angles) C'
    have c₂ := σ.cuts_lo (a := -(1 / 10)) (b := -(9 / 100)) (by angles) C'
    have p₁ := σ.mass_mul_cos_le' (θ := mid - π) (w := π / 2 - 1 / 100) (σ.between_slice (-π - 3 / 50) (-(1 / 10)) C').mono (by angles) (by angles)
    have p₂ := σ.proj_nonneg (θ := mid - π) (σ.between_slice (-(1 / 10)) (-(9 / 100)) C').mono
    rw [σ.proj_sub_pi] at p₁ p₂
    rw [← σ.rk_hi (a := -(9 / 100)) C', σ.rk_eq_proj (top.between_hi _).mono] at inj
    grw [cos_pi_div_two_sub, ← (sin_gt_sub_cube (x := 1 / 100) (by norm_num)).le] at p₁
    · linarith [σ.mass_cuts c₁, σ.proj_additive mid c₁.1, σ.proj_additive mid c₂.1, σ.proj_additive mid (σ.isExt (-(9 / 100)) C'),
        σ.proj_additive mid c'.isExt, (abs_proj_le_mass σ mid (σ.lo (-π - 3 / 50) C')).2]
    · simp
  obtain ⟨W, _, d⟩ := IsTri.cone w
  obtain ⟨_, _, o, -⟩ := c.exists_octahedron d c'
  grw [mass_lo_ext o.isExt.inv s (s - 1 / 50), σ.mass_lo_eq_zero.2 (d.isExt.inv.above₁ k t), zero_add]
  linarith [σ.monotone_mass_lo C' l]

end

namespace Sector

variable (S : Sector D r)

def HasSmallObstruction (t δ : ℝ) (H : ∀ T, (Z ⟶ T) → Prop) : Prop :=
  ∃ (A : D) (ρ : A ⟶ Z), S.σ.below t A ∧ S.σ.mass A ≤ δ ∧ ∀ T u, ρ ≫ u = 0 → H T u

variable {S} {C : Type*} [Category* C] [Abelian C] [SemiLength C] {M : ℝ}

theorem HasSmallObstruction.untwist (L : S.Line C M) {H : ∀ T, (S.τ.obj Z ⟶ T) → Prop} :
    S.HasSmallObstruction t δ H → S.HasSmallObstruction (t + 1 / 100) (M * δ) fun _ u => H _ (S.τ.map u) := fun ⟨_, ρ, b, m, h⟩ =>
  have ⟨A, e, ρ, b, i⟩ := S.exists_untwist b ρ
  ⟨A, ρ, b, by have := L.pos; grw [L.untwist, S.σ.mass_iso e, m], fun _ u z => h _ _ ((i u).1 z)⟩

theorem HasSmallObstruction.kill [IsTriangulated D] {H} (h : S.HasSmallObstruction t δ H) {φ : Y ⟶ Z} (q : IsQuot S.σ φ) (l : t ≤ 1 / 10 := by norm_num) :
    ∃ T u, IsQuot S.σ (φ ≫ u) ∧ H T u ∧ S.σ.proj mid Z ≤ S.σ.proj mid T + δ := by
  obtain ⟨A, ρ, b, m, h⟩ := h
  obtain ⟨K, _, c⟩ := IsTri.cone ρ
  obtain ⟨T, u, k, z, e⟩ := q.kill c b.mono
  exact ⟨T, u, k, h T u z, by grw [← S.σ.rk_eq_proj q.1.mono, S.σ.rk_le₂ c.isExt, S.σ.rk_le_mass _ A, m, e, add_comm]⟩

namespace Line

variable {L : S.Line C M} {U V W : C}

theorem desc_coker {f : U ⟶ V} {χ : _ ⟶ Z} (z : S.σ.above θ Z) (e : L.O.map f ≫ χ = 0) (l : -3 ≤ θ := by angles) :
    ∃ ψ, L.O.map (cokernel.π f) ≫ ψ = χ :=
  (L.isTri _).desc χ (L.cancel (Abelian.factorThruImage f) z (by simp [← Functor.map_comp_assoc, e]))

theorem obstructs {f : U ⟶ V} {g : V ⟶ W} [Epi g] (w : f ≫ g = 0) {χ : _ ⟶ Z} (z : S.σ.above θ Z) (e : L.O.map f ≫ χ = 0)
    (small : len V ≤ rank f + len W + δ) (l : -3 ≤ θ := by angles) : S.HasSmallObstruction (1 / 100) (M * δ) fun _ u => ∃ ψ, L.O.map g ≫ ψ = χ ≫ u := by
  obtain ⟨ρ, k⟩ := L.desc_coker (f := kernel.lift g f w) (χ := L.O.map (kernel.ι g) ≫ χ) z (by simp [← Functor.map_comp_assoc, e])
  refine ⟨_, ρ, (L.between _).2, (L.mass_le _).trans (mul_le_mul_of_nonneg_left ?_ L.pos),
    fun T u h => (L.isTri g).desc _ (by simp [← reassoc_of% k, h])⟩
  have := rank_comp_le_left (kernel.lift g f w) (kernel.ι g)
  rw [kernel.lift_ι] at this
  linarith [len_cokernel (kernel.lift g f w), len_kernel g, rank_of_epi g]

end Line
end Sector
end SteinbergForms.Lifting
