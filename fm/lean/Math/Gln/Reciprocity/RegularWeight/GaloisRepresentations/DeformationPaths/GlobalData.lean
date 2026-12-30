import Gln.Reciprocity.RegularWeight.GaloisRepresentations.PolarisedLifting.GaloisLayerDefs
import Gln.Functoriality.SmallRank.GaloisRepresentations.LocalLiftingRings.Statement
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.LinearPaths.DiagonalBlocks
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.DeformationPaths.GlobalDataStatements
section

open scoped Matrix Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing

noncomputable section
namespace FramedDeformation
namespace CiD1

section
variable {m : ℕ} {R : Type} [CommRing R]

theorem toBlocks11_mul₃ (M N : BlockMatrix₃ m R) (hM : M.toBlocks₁₂ = 0) (hN : N.toBlocks₂₁ = 0) :
    (M * N).toBlocks₁₁ = M.toBlocks₁₁ * N.toBlocks₁₁ := by
  conv_lhs => rw [← Matrix.fromBlocks_toBlocks M, ← Matrix.fromBlocks_toBlocks N]
  rw [Matrix.fromBlocks_multiply, Matrix.toBlocks_fromBlocks₁₁, hM, hN]; simp

theorem toBlocks22_mul₅ (M N : BlockMatrix₃ m R) (hM : M.toBlocks₂₁ = 0) (hN : N.toBlocks₁₂ = 0) :
    (M * N).toBlocks₂₂ = M.toBlocks₂₂ * N.toBlocks₂₂ := by
  conv_lhs => rw [← Matrix.fromBlocks_toBlocks M, ← Matrix.fromBlocks_toBlocks N]
  rw [Matrix.fromBlocks_multiply, Matrix.toBlocks_fromBlocks₂₂, hM, hN]; simp

theorem toBlocks11_one : (1 : BlockMatrix₃ m R).toBlocks₁₁ = 1 := by
  ext i j; simp [Matrix.toBlocks₁₁, Matrix.one_apply]

theorem toBlocks22_one₃ : (1 : BlockMatrix₃ m R).toBlocks₂₂ = 1 := by
  ext i j; simp [Matrix.toBlocks₂₂, Matrix.one_apply]

theorem toBlocks11_sub_one_apply (M : BlockMatrix₃ m R) (i j : Fin m) :
    (M.toBlocks₁₁ - 1) i j = (M - 1) (Sum.inl i) (Sum.inl j) := by
  simp [Matrix.toBlocks₁₁, Matrix.one_apply]

theorem toBlocks22_sub_one_apply (M : BlockMatrix₃ m R) (i j : Fin m) :
    (M.toBlocks₂₂ - 1) i j = (M - 1) (Sum.inr i) (Sum.inr j) := by
  simp [Matrix.toBlocks₂₂, Matrix.one_apply]

theorem diag_eq (M : BlockMatrix₃ m R) (h1 : M.toBlocks₁₂ = 0) (h2 : M.toBlocks₂₁ = 0) :
    Matrix.fromBlocks M.toBlocks₁₁ 0 0 M.toBlocks₂₂ = M := by
  conv_rhs => rw [← Matrix.fromBlocks_toBlocks M]
  rw [h1, h2]

theorem orth_iff (A D : Matrix (Fin m) (Fin m) R) (c : R) :
    Matrix.fromBlocks A 0 0 D * SplitSymmetricForm m R * (Matrix.fromBlocks A 0 0 D)ᵀ = c • SplitSymmetricForm m R ↔
      A * Dᵀ = c • 1 ∧ D * Aᵀ = c • 1 := by
  simp [SplitSymmetricForm, Matrix.fromBlocks_transpose, Matrix.fromBlocks_multiply, Matrix.fromBlocks_smul,
    Matrix.fromBlocks_inj]

theorem one_mod_diag (H : Subgroup G) (I : Ideal R) (s1 s2 : G → Matrix (Fin m) (Fin m) R)
    (h1 : OneMod H I s1) (h2 : OneMod H I s2) :
    OneMod H I (fun g => Matrix.fromBlocks (s1 g) 0 0 (s2 g)) := by
  intro g hg i j
  rcases i with i | i <;> rcases j with j | j
  · simpa [Matrix.sub_apply, Matrix.one_apply] using h1 g hg i j
  · simp [Matrix.one_apply]
  · simp [Matrix.one_apply]
  · simpa [Matrix.sub_apply, Matrix.one_apply] using h2 g hg i j

theorem smul_tr_mod (I : Ideal R) (c : R) (M : Matrix (Fin m) (Fin m) R) (hc : c - 1 ∈ I)
    (hM : ∀ i j, (M - 1) i j ∈ I) (i j : Fin m) : (c • Mᵀ - 1) i j ∈ I := by
  have h1 : (1 : Matrix (Fin m) (Fin m) R) i j = (1 : Matrix (Fin m) (Fin m) R) j i := by
    simp only [Matrix.one_apply, eq_comm]
  have : (c • Mᵀ - 1) i j = (c - 1) * M j i + (M - 1) j i := by
    rw [Matrix.sub_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.transpose_apply, smul_eq_mul, h1]
    ring
  rw [this]; exact I.add_mem (I.mul_mem_right _ hc) (hM j i)

theorem multiplier_sub_one_mem (I : Ideal R) (i0 : Fin m) (M : BlockMatrix₃ m R) (c : R)
    (hor : M * SplitSymmetricForm m R * Mᵀ = c • SplitSymmetricForm m R) (hM : ∀ i j, (M - 1) i j ∈ I) : c - 1 ∈ I := by
  have h0 : M.map (Ideal.Quotient.mk I) = 1 := by
    ext i j
    have e : (1 : BlockMatrix₃ m (R ⧸ I)) i j = Ideal.Quotient.mk I ((1 : BlockMatrix₃ m R) i j) := by
      rw [Matrix.one_apply, Matrix.one_apply]; split_ifs <;> simp
    rw [Matrix.map_apply, e, Ideal.Quotient.eq, ← Matrix.sub_apply]; exact hM i j
  have h2 := congrArg (fun X => X.map (Ideal.Quotient.mk I)) hor
  simp only [Matrix.map_mul, Matrix.transpose_map, h0, Matrix.one_mul, Matrix.transpose_one,
    Matrix.mul_one] at h2
  have h3 := congrFun (congrFun h2 (Sum.inl i0)) (Sum.inr i0)
  simp [SplitSymmetricForm] at h3
  rw [← Ideal.Quotient.eq]; simpa using h3.symm

theorem multiplier_mul (i0 : Fin m) (M N P : BlockMatrix₃ m R) (c d e : R) (hP : P = M * N)
    (hM : M * SplitSymmetricForm m R * Mᵀ = c • SplitSymmetricForm m R) (hN : N * SplitSymmetricForm m R * Nᵀ = d • SplitSymmetricForm m R)
    (hPo : P * SplitSymmetricForm m R * Pᵀ = e • SplitSymmetricForm m R) : e = c * d := by
  have : e • SplitSymmetricForm m R = (d * c) • SplitSymmetricForm m R := by
    rw [← hPo, hP, Matrix.transpose_mul, mul_smul]
    calc M * N * SplitSymmetricForm m R * (Nᵀ * Mᵀ) = M * (N * SplitSymmetricForm m R * Nᵀ) * Mᵀ := by
          simp only [Matrix.mul_assoc]
      _ = _ := by rw [hN, Matrix.mul_smul, Matrix.smul_mul, hM]
  have h3 := congrFun (congrFun this (Sum.inl i0)) (Sum.inr i0)
  simp [SplitSymmetricForm] at h3
  rw [h3, mul_comm]

end

end CiD1
end FramedDeformation
end
end
section

open scoped Matrix Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing

noncomputable section
namespace FramedDeformation
namespace CiD2
open CiD1

variable {l : ℕ} [Fact l.Prime] {E : Cf l} {m : ℕ}

def LinearPathHypotheses (H : Subgroup G) (z x : OE E) (r : G → Matrix (Fin m) (Fin m) (OE E)) : Prop :=
  IsHom H r ∧ r 1 = 1 ∧ OneMod H (Ideal.span {z * x}) r ∧ ∀ ε > (0 : ℝ), ∃ N : Fld,
    FiniteDimensional ℚ N ∧ ∀ g ∈ H, g ∈ Gal N → ∀ i j, ‖((r g - 1) i j : Ql l)‖ ≤ ε

def Out (H : Subgroup G) (B : CompleteNoetherianLocalAlgebra E) (s : B.R) (x z : OE E) (ρ ρ' : G → Matrix (Fin m) (Fin m) (OE E))
    (σ : G → Matrix (Fin m) (Fin m) B.R) : Prop :=
  IsHom H σ ∧ σ 1 = 1 ∧ OneMod H (Ideal.span {algebraMap _ B.R z} ⊓ maximalIdeal B.R) σ ∧
    (∀ K : ℕ, ∃ N : Fld, FiniteDimensional ℚ N ∧ OneMod (H ⊓ Gal N) (maximalIdeal B.R ^ K) σ) ∧
    ∀ b : OPt B, (b s = 0 → ∀ g ∈ H, (σ g).map b = ρ' g) ∧ (b s = x → ∀ g ∈ H, (σ g).map b = ρ g)

theorem linearPathInput_toBlocks11 {pol : Prop} {L : Fld} {a : G → OE E} {R' ρ : G → BlockMatrix₃ m (OE E)} {H : Subgroup G}
    {z x : OE E} (hL : H ≤ Gal L) (hρ : IsIntegralLift pol L a R' H ρ) (hz : OneMod H (Ideal.span {z * x}) ρ) :
    LinearPathHypotheses H z x fun g => (ρ g).toBlocks₁₁ := by
  refine ⟨fun g hg h hh => ?_, ?_, fun g hg i j => ?_, fun ε hε => ?_⟩
  · show (ρ (g * h)).toBlocks₁₁ = _
    rw [hρ.gh.hom g hg h hh, toBlocks11_mul₃ _ _ (hρ.gh.ev g hg (hL hg)).1 (hρ.gh.ev h hh (hL hh)).2]
  · show (ρ 1).toBlocks₁₁ = 1
    rw [hρ.gh.one, toBlocks11_one]
  · rw [toBlocks11_sub_one_apply]; exact hz g hg _ _
  · obtain ⟨N, hN, h⟩ := hρ.cont ε hε
    exact ⟨N, hN, fun g hg hgN i j => by rw [toBlocks11_sub_one_apply]; exact h g hg hgN _ _⟩

theorem linearPathInput_toBlocks22 {pol : Prop} {L : Fld} {a : G → OE E} {R' ρ : G → BlockMatrix₃ m (OE E)} {H : Subgroup G}
    {z x : OE E} (hL : H ≤ Gal L) (hρ : IsIntegralLift pol L a R' H ρ) (hz : OneMod H (Ideal.span {z * x}) ρ) :
    LinearPathHypotheses H z x fun g => (ρ g).toBlocks₂₂ := by
  refine ⟨fun g hg h hh => ?_, ?_, fun g hg i j => ?_, fun ε hε => ?_⟩
  · show (ρ (g * h)).toBlocks₂₂ = _
    rw [hρ.gh.hom g hg h hh, toBlocks22_mul₅ _ _ (hρ.gh.ev g hg (hL hg)).2 (hρ.gh.ev h hh (hL hh)).1]
  · show (ρ 1).toBlocks₂₂ = 1
    rw [hρ.gh.one, toBlocks22_one₃]
  · rw [toBlocks22_sub_one_apply]; exact hz g hg _ _
  · obtain ⟨N, hN, h⟩ := hρ.cont ε hε
    exact ⟨N, hN, fun g hg hgN i j => by rw [toBlocks22_sub_one_apply]; exact h g hg hgN _ _⟩

theorem algebraMap_mem_maximalIdeal_pow (B : CompleteNoetherianLocalAlgebra E) (K : ℕ) (o : OE E) (h : o ∈ Ideal.span {(l : OE E) ^ K}) :
    algebraMap _ B.R o ∈ maximalIdeal B.R ^ K := by
  obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton'.1 h
  rw [map_mul, map_pow]
  exact Ideal.mul_mem_left _ _ (Ideal.pow_mem_pow (B.lam _ norm_natCast_coefficientRing_lt_one) K)

theorem small_mem (K : ℕ) (o : OE E) (h : ‖(o : Ql l)‖ ≤ ‖(l : Ql l)‖ ^ K) :
    o ∈ Ideal.span {(l : OE E) ^ K} := by
  refine Ideal.mem_span_singleton.2 (dvd_of_norm ?_ ?_)
  · push_cast; exact pow_ne_zero _ l_ne
  · push_cast; rwa [norm_pow]

theorem gal_sup_le_inf (N₁ N₂ : Fld) : Gal (N₁ ⊔ N₂) ≤ Gal N₁ ⊓ Gal N₂ :=
  le_inf (IntermediateField.fixingSubgroup_antitone le_sup_left)
    (IntermediateField.fixingSubgroup_antitone le_sup_right)

theorem norm_lt_one_of_mem_span_mul {z x o : OE E} (hx : ‖(x : Ql l)‖ < 1) (h : o ∈ Ideal.span {z * x}) :
    ‖(o : Ql l)‖ < 1 := by
  obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton'.1 h
  push_cast
  rw [norm_mul, norm_mul]
  calc ‖(c : Ql l)‖ * (‖(z : Ql l)‖ * ‖(x : Ql l)‖) ≤ 1 * (1 * ‖(x : Ql l)‖) := by
        gcongr
        · exact nle c
        · exact nle z
    _ < 1 := by simpa using hx

theorem algebraMap_mem_span_inf_maximalIdeal (B : CompleteNoetherianLocalAlgebra E) {z x o : OE E} (hx : ‖(x : Ql l)‖ < 1) (h : o ∈ Ideal.span {z * x}) :
    algebraMap _ B.R o ∈ Ideal.span {algebraMap _ B.R z} ⊓ maximalIdeal B.R := by
  obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton'.1 h
  rw [map_mul, map_mul]
  refine ⟨Ideal.mem_span_singleton'.2 ⟨algebraMap _ B.R c * algebraMap _ B.R x, by ring⟩, ?_⟩
  exact Ideal.mul_mem_left _ _ (Ideal.mul_mem_left _ _ (B.lam _ hx))

end CiD2
end FramedDeformation
end
end
section

open scoped Matrix Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing

noncomputable section
namespace FramedDeformation
namespace CiD3
open CiD1 CiD2

variable {l : ℕ} [Fact l.Prime] {E : Cf l} {m : ℕ}

theorem r22 {R : Type} [CommRing R] {H : Subgroup G} {r1 r2 : G → Matrix (Fin m) (Fin m) R} (c : R)
    (h1 : IsHom H r1) (h1o : r1 1 = 1) {g : G} (hg : g ∈ H) (hor : r1 g * (r2 g)ᵀ = c • 1) :
    r2 g = c • (r1 g⁻¹)ᵀ := by
  have e1 : r1 g⁻¹ * r1 g = 1 := by rw [← h1 _ (inv_mem hg) _ hg, inv_mul_cancel, h1o]
  have e2 : (r2 g)ᵀ = c • r1 g⁻¹ := by
    calc (r2 g)ᵀ = r1 g⁻¹ * r1 g * (r2 g)ᵀ := by rw [e1, Matrix.one_mul]
      _ = _ := by rw [Matrix.mul_assoc, hor, Matrix.mul_smul, Matrix.mul_one]
  rw [← Matrix.transpose_transpose (r2 g), e2, Matrix.transpose_smul]

section
variable {pol : Prop} {L : Fld} {a : G → OE E} {R' ρ : G → BlockMatrix₃ m (OE E)} {H : Subgroup G}

theorem a_mul (hρ : IsIntegralLift pol L a R' H ρ) (hp : pol) (i0 : Fin m) {g h : G} (hg : g ∈ H) (hh : h ∈ H) :
    a (g * h) = a g * a h :=
  multiplier_mul i0 (ρ g) (ρ h) (ρ (g * h)) (a g) (a h) (a (g * h)) (hρ.gh.hom g hg h hh)
    (hρ.gh.orth hp g hg) (hρ.gh.orth hp h hh) (hρ.gh.orth hp _ (mul_mem hg hh))

theorem a_one (hρ : IsIntegralLift pol L a R' H ρ) (hp : pol) (i0 : Fin m) : a 1 = 1 := by
  have := multiplier_sub_one_mem ⊥ i0 (ρ 1) (a 1) (hρ.gh.orth hp 1 (one_mem H)) (fun i j => by rw [hρ.gh.one, sub_self, Matrix.zero_apply]; exact zero_mem _)
  rwa [Ideal.mem_bot, sub_eq_zero] at this

theorem multiplier_sub_one_mem_span {z x : OE E} (hρ : IsIntegralLift pol L a R' H ρ) (hp : pol) (i0 : Fin m)
    (hz : OneMod H (Ideal.span {z * x}) ρ) {g : G} (hg : g ∈ H) : a g - 1 ∈ Ideal.span {z * x} :=
  multiplier_sub_one_mem _ i0 (ρ g) (a g) (hρ.gh.orth hp g hg) (hz g hg)

theorem a_cont (hρ : IsIntegralLift pol L a R' H ρ) (hp : pol) (i0 : Fin m) (K : ℕ) : ∃ N : Fld,
    FiniteDimensional ℚ N ∧ ∀ g ∈ H, g ∈ Gal N → a g - 1 ∈ Ideal.span {(l : OE E) ^ K} := by
  obtain ⟨N, hN, h⟩ := hρ.cont (‖(l : Ql l)‖ ^ K) (pow_pos (norm_pos_iff.2 l_ne) K)
  exact ⟨N, hN, fun g hg hgN => multiplier_sub_one_mem _ i0 (ρ g) (a g) (hρ.gh.orth hp g hg)
    fun i j => small_mem K _ (h g hg hgN i j)⟩

theorem integralLift_toBlocks22_eq_smul_transpose {z x : OE E} (hL : H ≤ Gal L) (hρ : IsIntegralLift pol L a R' H ρ) (hp : pol)
    (hz : OneMod H (Ideal.span {z * x}) ρ) {g : G} (hg : g ∈ H) :
    (ρ g).toBlocks₂₂ = a g • ((ρ g⁻¹).toBlocks₁₁)ᵀ := by
  have ho := hρ.gh.orth hp g hg
  rw [← diag_eq (ρ g) (hρ.gh.ev g hg (hL hg)).1 (hρ.gh.ev g hg (hL hg)).2] at ho
  have hi := linearPathInput_toBlocks11 hL hρ hz
  exact r22 (r1 := fun g => (ρ g).toBlocks₁₁) (r2 := fun g => (ρ g).toBlocks₂₂) (a g) hi.1 hi.2.1 hg
    ((orth_iff _ _ _).1 ho).1
end

end CiD3
end FramedDeformation
end
end
section

open scoped Matrix Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing

noncomputable section
namespace FramedDeformation
namespace CiD4
open CiD1 CiD2 CiD3

variable {l : ℕ} [Fact l.Prime] {E : Cf l} {m : ℕ}

theorem pol_out {pol : Prop} {L : Fld} {a : G → OE E} {R' ρ ρ' : G → BlockMatrix₃ m (OE E)} {H : Subgroup G}
    {z x : OE E} {B : CompleteNoetherianLocalAlgebra E} {s : B.R} (hL : H ≤ Gal L) (hρ : IsIntegralLift pol L a R' H ρ)
    (hρ' : IsIntegralLift pol L a R' H ρ') (hp : pol) (i0 : Fin m) (hz : OneMod H (Ideal.span {z * x}) ρ)
    (hz' : OneMod H (Ideal.span {z * x}) ρ') (hx : ‖(x : Ql l)‖ < 1)
    {σ1 : G → Matrix (Fin m) (Fin m) B.R}
    (h1 : Out H B s x z (fun g => (ρ g).toBlocks₁₁) (fun g => (ρ' g).toBlocks₁₁) σ1) :
    Out H B s x z (fun g => (ρ g).toBlocks₂₂) (fun g => (ρ' g).toBlocks₂₂)
        (fun g => algebraMap _ B.R (a g) • (σ1 g⁻¹)ᵀ) ∧
      ∀ g ∈ H, σ1 g * (algebraMap _ B.R (a g) • (σ1 g⁻¹)ᵀ)ᵀ = algebraMap _ B.R (a g) • 1 ∧
        (algebraMap _ B.R (a g) • (σ1 g⁻¹)ᵀ) * (σ1 g)ᵀ = algebraMap _ B.R (a g) • 1 := by
  obtain ⟨hh, h1o, hm, hc, hpt⟩ := h1
  have am : ∀ g, algebraMap (OE E) B.R (a g) - 1 = algebraMap (OE E) B.R (a g - 1) := fun g => by
    rw [map_sub, map_one]
  refine ⟨⟨fun g hg h hh' => ?_, ?_, fun g hg => ?_, fun K => ?_, fun b => ⟨?_, ?_⟩⟩, fun g hg => ?_⟩
  · show algebraMap _ B.R (a (g * h)) • (σ1 (g * h)⁻¹)ᵀ =
      algebraMap _ B.R (a g) • (σ1 g⁻¹)ᵀ * (algebraMap _ B.R (a h) • (σ1 h⁻¹)ᵀ)
    rw [mul_inv_rev, hh _ (inv_mem hh') _ (inv_mem hg), Matrix.transpose_mul, a_mul hρ hp i0 hg hh',
      map_mul, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
  · show algebraMap _ B.R (a 1) • (σ1 1⁻¹)ᵀ = 1
    rw [inv_one, h1o, Matrix.transpose_one, a_one hρ hp i0, map_one, one_smul]
  · exact smul_tr_mod _ _ _ (by rw [am]; exact algebraMap_mem_span_inf_maximalIdeal B hx (multiplier_sub_one_mem_span hρ hp i0 hz hg)) (hm _ (inv_mem hg))
  · obtain ⟨N1, hN1, hc1⟩ := hc K
    obtain ⟨N2, hN2, hc2⟩ := a_cont hρ hp i0 K
    refine ⟨N1 ⊔ N2, ?_, fun g hg => ?_⟩
    · haveI := hN1; haveI := hN2; infer_instance
    have hg' := Subgroup.mem_inf.1 hg
    have hs := gal_sup_le_inf N1 N2 hg'.2
    exact smul_tr_mod _ _ _ (by rw [am]; exact algebraMap_mem_maximalIdeal_pow B K _ (hc2 g hg'.1 hs.2))
      (hc1 _ (Subgroup.mem_inf.2 ⟨inv_mem hg'.1, inv_mem hs.1⟩))
  · intro hb g hg
    have e : (σ1 g⁻¹).map b = (ρ' g⁻¹).toBlocks₁₁ := (hpt b).1 hb g⁻¹ (inv_mem hg)
    show (algebraMap _ B.R (a g) • (σ1 g⁻¹)ᵀ).map b = (ρ' g).toBlocks₂₂
    rw [integralLift_toBlocks22_eq_smul_transpose hL hρ' hp hz' hg, ← e]
    ext i j; simp [Matrix.map_apply, Matrix.smul_apply, Matrix.transpose_apply]
  · intro hb g hg
    have e : (σ1 g⁻¹).map b = (ρ g⁻¹).toBlocks₁₁ := (hpt b).2 hb g⁻¹ (inv_mem hg)
    show (algebraMap _ B.R (a g) • (σ1 g⁻¹)ᵀ).map b = (ρ g).toBlocks₂₂
    rw [integralLift_toBlocks22_eq_smul_transpose hL hρ hp hz hg, ← e]
    ext i j; simp [Matrix.map_apply, Matrix.smul_apply, Matrix.transpose_apply]
  · have e : σ1 g * σ1 g⁻¹ = 1 := by rw [← hh _ hg _ (inv_mem hg), mul_inv_cancel, h1o]
    constructor
    · rw [Matrix.transpose_smul, Matrix.transpose_transpose, Matrix.mul_smul, e]
    · rw [Matrix.smul_mul, ← Matrix.transpose_mul, e, Matrix.transpose_one]

end CiD4
end FramedDeformation
end
end
section

open scoped Matrix Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing

noncomputable section
namespace FramedDeformation
namespace CiD5
open CiD1 CiD2

variable {l : ℕ} [Fact l.Prime] {E : Cf l} {m : ℕ}

theorem alg_one (B : CompleteNoetherianLocalAlgebra E) (i j : Fin m ⊕ Fin m) :
    algebraMap (OE E) B.R ((1 : BlockMatrix₃ m (OE E)) i j) = (1 : BlockMatrix₃ m B.R) i j := by
  rw [Matrix.one_apply, Matrix.one_apply]; split_ifs <;> simp

theorem asm {pol : Prop} {L : Fld} {a : G → OE E} {R' ρ ρ' : G → BlockMatrix₃ m (OE E)} {H : Subgroup G}
    {z x : OE E} {B : CompleteNoetherianLocalAlgebra E} {s : B.R} (hL : H ≤ Gal L) (hρ : IsIntegralLift pol L a R' H ρ)
    (hρ' : IsIntegralLift pol L a R' H ρ') (hz : OneMod H (Ideal.span {z * x}) ρ) (hx : ‖(x : Ql l)‖ < 1)
    {σ1 σ2 : G → Matrix (Fin m) (Fin m) B.R}
    (h1 : Out H B s x z (fun g => (ρ g).toBlocks₁₁) (fun g => (ρ' g).toBlocks₁₁) σ1)
    (h2 : Out H B s x z (fun g => (ρ g).toBlocks₂₂) (fun g => (ρ' g).toBlocks₂₂) σ2)
    (ho : pol → ∀ g ∈ H, σ1 g * (σ2 g)ᵀ = algebraMap _ B.R (a g) • 1 ∧
      σ2 g * (σ1 g)ᵀ = algebraMap _ B.R (a g) • 1) :
    ∃ σ : G → BlockMatrix₃ m B.R, IsContinuousLift pol L a R' H B σ ∧
      OneMod H (Ideal.span {algebraMap (OE E) B.R z}) σ ∧ ∀ b : OPt B,
        (b s = 0 → ∀ g ∈ H, (σ g).map b = ρ' g) ∧ (b s = x → ∀ g ∈ H, (σ g).map b = ρ g) := by
  obtain ⟨hh1, h1o, hm1, hc1, hp1⟩ := h1
  obtain ⟨hh2, h2o, hm2, hc2, hp2⟩ := h2
  have hmB := one_mod_diag H (maximalIdeal B.R) σ1 σ2 (fun g hg i j => (hm1 g hg i j).2)
    (fun g hg i j => (hm2 g hg i j).2)
  refine ⟨fun g => Matrix.fromBlocks (σ1 g) 0 0 (σ2 g), ⟨⟨fun g hg h hh => ?_, ?_, fun g hg _ => ?_,
    fun g hg hn => absurd (hL hg) hn, fun hp g hg => (orth_iff _ _ _).2 (ho hp g hg)⟩, fun K => ?_,
    fun g hg i j => ?_⟩, one_mod_diag H _ σ1 σ2 (fun g hg i j => (hm1 g hg i j).1)
      (fun g hg i j => (hm2 g hg i j).1), fun b => ⟨fun hb g hg => ?_, fun hb g hg => ?_⟩⟩
  · show Matrix.fromBlocks (σ1 (g * h)) 0 0 (σ2 (g * h)) = _
    rw [hh1 g hg h hh, hh2 g hg h hh, Matrix.fromBlocks_multiply]; simp
  · show Matrix.fromBlocks (σ1 1) 0 0 (σ2 1) = 1
    rw [h1o, h2o, Matrix.fromBlocks_one]
  · exact ⟨Matrix.toBlocks_fromBlocks₁₂ _ _ _ _, Matrix.toBlocks_fromBlocks₂₁ _ _ _ _⟩
  · obtain ⟨N1, hN1, hk1⟩ := hc1 K
    obtain ⟨N2, hN2, hk2⟩ := hc2 K
    have hN : FiniteDimensional ℚ ↥(N1 ⊔ N2) := by haveI := hN1; haveI := hN2; infer_instance
    refine ⟨N1 ⊔ N2, hN, fun g hg hgN i j => ?_⟩
    exact one_mod_diag (H ⊓ Gal (N1 ⊔ N2)) _ σ1 σ2
      (fun g hg => hk1 g (Subgroup.mem_inf.2 ⟨(Subgroup.mem_inf.1 hg).1,
        (gal_sup_le_inf N1 N2 (Subgroup.mem_inf.1 hg).2).1⟩))
      (fun g hg => hk2 g (Subgroup.mem_inf.2 ⟨(Subgroup.mem_inf.1 hg).1,
        (gal_sup_le_inf N1 N2 (Subgroup.mem_inf.1 hg).2).2⟩)) g (Subgroup.mem_inf.2 ⟨hg, hgN⟩) i j
  · have eR : (R' g - 1) i j = -(ρ g i j - R' g i j) + (ρ g - 1) i j := by
      rw [Matrix.sub_apply, Matrix.sub_apply]; ring
    have nR : ‖(((R' g - 1) i j : OE E) : Ql l)‖ < 1 := by
      rw [eR, Subring.coe_add, Subring.coe_neg]
      exact norm_add_lt_of_lt_of_lt₂ (by rw [norm_neg]; exact hρ.red g hg i j) (norm_lt_one_of_mem_span_mul hx (hz g hg i j))
    have e : Matrix.fromBlocks (σ1 g) 0 0 (σ2 g) i j - algebraMap _ B.R (R' g i j) =
        (Matrix.fromBlocks (σ1 g) 0 0 (σ2 g) - 1) i j - algebraMap _ B.R ((R' g - 1) i j) := by
      rw [Matrix.sub_apply, Matrix.sub_apply, map_sub, alg_one]; ring
    rw [e]; exact sub_mem (hmB g hg i j) (B.lam _ nR)
  · have ev := hρ'.gh.ev g hg (hL hg)
    refine Eq.trans ?_ (diag_eq (ρ' g) ev.1 ev.2)
    have e1 : (σ1 g).map b = (ρ' g).toBlocks₁₁ := (hp1 b).1 hb g hg
    have e2 : (σ2 g).map b = (ρ' g).toBlocks₂₂ := (hp2 b).1 hb g hg
    show (Matrix.fromBlocks (σ1 g) 0 0 (σ2 g)).map b = _
    rw [Matrix.fromBlocks_map, e1, e2]; simp
  · have ev := hρ.gh.ev g hg (hL hg)
    refine Eq.trans ?_ (diag_eq (ρ g) ev.1 ev.2)
    have e1 : (σ1 g).map b = (ρ g).toBlocks₁₁ := (hp1 b).2 hb g hg
    have e2 : (σ2 g).map b = (ρ g).toBlocks₂₂ := (hp2 b).2 hb g hg
    show (Matrix.fromBlocks (σ1 g) 0 0 (σ2 g)).map b = _
    rw [Matrix.fromBlocks_map, e1, e2]; simp

end CiD5
end FramedDeformation
end
end
section

open scoped Matrix Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing

noncomputable section
namespace FramedDeformation
namespace CiDMain
open CiD1 CiD2 CiD3 CiD4 CiD5

theorem blockMatrix_size_zero_eq {R : Type} (M N : BlockMatrix₃ 0 R) : M = N := by
  ext i; rcases i with i | i <;> exact i.elim0

theorem sq_zero {R : Type} (M N : Matrix (Fin 0) (Fin 0) R) : M = N := by
  ext i; exact i.elim0

theorem off_lin : ChainStatements.OffLin := by
  intro l _ E m pol L k P a R' ρ ρ' B s x z hLP hE hk hP hL hx hx0 hs hρ hρ' hz hz' hine
  rcases Nat.eq_zero_or_pos m with hm | hm
  · subst hm
    refine ⟨fun _ => 1, ⟨⟨fun _ _ _ _ => blockMatrix_size_zero_eq _ _, rfl, fun _ _ _ => ⟨sq_zero _ _, sq_zero _ _⟩,
      fun _ _ _ => ⟨sq_zero _ _, sq_zero _ _⟩, fun _ _ _ => blockMatrix_size_zero_eq _ _⟩,
      fun _ => ⟨k, hk, fun _ _ _ i => by rcases i with i | i <;> exact i.elim0⟩,
      fun _ _ i => by rcases i with i | i <;> exact i.elim0⟩,
      fun _ _ i => by rcases i with i | i <;> exact i.elim0, fun _ => ⟨fun _ _ _ => blockMatrix_size_zero_eq _ _,
      fun _ _ _ => blockMatrix_size_zero_eq _ _⟩⟩
  have i0 : Fin m := ⟨0, hm⟩
  obtain ⟨σ1, h1⟩ := hLP l m E k P B s x z (fun g => (ρ g).toBlocks₁₁) (fun g => (ρ' g).toBlocks₁₁)
    hE hk hP hx hx0 hs (by
      rintro r (rfl | rfl)
      · exact linearPathInput_toBlocks11 hL hρ hz
      · exact linearPathInput_toBlocks11 hL hρ' hz')
    (fun g hg => by show (ρ g).toBlocks₁₁ = (ρ' g).toBlocks₁₁; rw [hine g hg])
  obtain ⟨σ2, h2, ho⟩ : ∃ σ2 : G → Matrix (Fin m) (Fin m) B.R,
      Out (AutomorphyLiftingStatement.loc k P) B s x z (fun g => (ρ g).toBlocks₂₂) (fun g => (ρ' g).toBlocks₂₂) σ2 ∧
      (pol → ∀ g ∈ AutomorphyLiftingStatement.loc k P, σ1 g * (σ2 g)ᵀ = algebraMap _ B.R (a g) • 1 ∧
        σ2 g * (σ1 g)ᵀ = algebraMap _ B.R (a g) • 1) := by
    by_cases hp : pol
    · have := pol_out hL hρ hρ' hp i0 hz hz' hx h1
      exact ⟨_, this.1, fun _ => this.2⟩
    · obtain ⟨σ2, h2⟩ := hLP l m E k P B s x z (fun g => (ρ g).toBlocks₂₂)
        (fun g => (ρ' g).toBlocks₂₂) hE hk hP hx hx0 hs (by
          rintro r (rfl | rfl)
          · exact linearPathInput_toBlocks22 hL hρ hz
          · exact linearPathInput_toBlocks22 hL hρ' hz')
        (fun g hg => by show (ρ g).toBlocks₂₂ = (ρ' g).toBlocks₂₂; rw [hine g hg])
      exact ⟨σ2, h2, fun h => absurd h hp⟩
  exact asm hL hρ hρ' hz hx h1 h2 ho

end CiDMain

namespace ChainStatements
theorem offLin_holds (_h : T.LinPath) : OffLin := CiDMain.off_lin
end ChainStatements
end FramedDeformation

end
end
section

open scoped Matrix Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing PolarisedDeformation IsLocalRing NumberField Filter

noncomputable section
namespace FramedDeformation
namespace IntegralLiftCongruence
variable {l : ℕ} [Fact l.Prime] {E : Cf l} {m : ℕ}

theorem isIntegralLift_of_le {pol : Prop} {L : Fld} {a : G → OE E} {r₀ r : G → BlockMatrix₃ m (OE E)} {H H' : Subgroup G}
    (h : IsIntegralLift pol L a r₀ H r) (hH : H' ≤ H) : IsIntegralLift pol L a r₀ H' r :=
  ⟨GlobalDataDescent.gHom_of_le h.gh hH, fun ε hε => by
    obtain ⟨N, hN, h2⟩ := h.cont ε hε
    exact ⟨N, hN, fun g hg => h2 g (hH hg)⟩, fun g hg => h.red g (hH hg)⟩

theorem mem_pow_of_norm (hE : FiniteDimensional ℚ_[l] E) (K : ℕ) : ∃ ε > (0 : ℝ), ∀ o : OE E,
    ‖(o : Ql l)‖ ≤ ε → o ∈ maximalIdeal (OE E) ^ K := by
  obtain ⟨ϖ, h0, h1, -⟩ := LocalLiftingRing.unif hE
  refine ⟨‖(ϖ : Ql l)‖ ^ K, pow_pos (norm_pos_iff.2 h0) K, fun o ho => ?_⟩
  have hd : ϖ ^ K ∣ o := LocalLiftingRing.dvd_of_norm (by simpa using pow_ne_zero K h0) (by simpa using ho)
  obtain ⟨c, rfl⟩ := hd
  exact Ideal.mul_mem_right c _ (Ideal.pow_mem_pow (LocalLiftingRing.mem_lam.2 h1) K)

theorem isContinuousLift_of_isIntegralLift (hE : FiniteDimensional ℚ_[l] E) {pol : Prop} {L : Fld} {a : G → OE E}
    {r₀ r : G → BlockMatrix₃ m (OE E)} {H : Subgroup G} (h : IsIntegralLift pol L a r₀ H r) :
    IsContinuousLift pol L a r₀ H (integersCompleteLocal E hE) r := by
  refine ⟨h.gh, fun K => ?_, fun g hg i j => ?_⟩
  · obtain ⟨ε, hε, hK⟩ := mem_pow_of_norm hE K
    obtain ⟨N, hN, h2⟩ := h.cont ε hε
    exact ⟨N, hN, fun g hg hgN i j => hK _ (h2 g hg hgN i j)⟩
  · exact LocalLiftingRing.mem_lam.2 (h.red g hg i j)

theorem coe_entry {H : Subgroup G} {r : G → BlockMatrix₃ m (OE E)} {R : G → BlockMatrix₃ m (Ql l)} (hr : AgreesOn₂ H r R) {g : G}
    (hg : g ∈ H) (i j) : ((r g i j : OE E) : Ql l) = R g i j := by
  have := congrFun (congrFun (hr g hg) i) j
  simpa using this

theorem coe_sub_one {H : Subgroup G} {r : G → BlockMatrix₃ m (OE E)} {R : G → BlockMatrix₃ m (Ql l)} (hr : AgreesOn₂ H r R) {g : G}
    (hg : g ∈ H) (i j) : (((r g - 1) i j : OE E) : Ql l) = (R g - 1) i j := by
  rw [Matrix.sub_apply, Matrix.sub_apply, ← coe_entry hr hg, Matrix.one_apply, Matrix.one_apply]
  split_ifs <;> simp

theorem eq_one_of {H : Subgroup G} {r : G → BlockMatrix₃ m (OE E)} {R : G → BlockMatrix₃ m (Ql l)} (hr : AgreesOn₂ H r R) {g : G}
    (hg : g ∈ H) (h1 : R g = 1) : r g = 1 := by
  apply Matrix.map_injective (f := ((↑) : OE E → Ql l)) Subtype.val_injective
  show (r g).map _ = (1 : BlockMatrix₃ m (OE E)).map _
  rw [hr g hg, h1]; ext i j; simp [Matrix.one_apply]; split_ifs <;> simp

theorem isIntegralLift_pair_of_agr {pol : Prop} {L L' : Fld} {B : Finset ℕ} {a : G → Ql l} {R R' : G → BlockMatrix₃ m (Ql l)}
    {a' : G → OE E} {r r' : G → BlockMatrix₃ m (OE E)} (hP : Pair pol L B a R R')
    (hiff : ∀ g ∈ Gal (kp L'), g ∈ Gal L' ↔ g ∈ Gal L) (hG : Gal (kp L') ≤ Gal (kp L))
    (ha : ∀ g ∈ Gal (kp L'), (a' g : Ql l) = a g) (hr : AgreesOn₂ (Gal (kp L')) r R)
    (hr' : AgreesOn₂ (Gal (kp L')) r' R') :
    IsIntegralLift pol L' a' r' (Gal (kp L')) r' ∧ IsIntegralLift pol L' a' r' (Gal (kp L')) r := by
  refine ⟨⟨GlobalDataDescent.gHom_of_map_eq₂ (OE E).subtype Subtype.val_injective (GlobalDataDescent.gHom_of_mem_gal_iff (GlobalDataDescent.gHom_of_le hP.gh' hG) hiff)
      hr' ha, fun ε hε => ?_, fun g hg i j => by simp⟩,
    ⟨GlobalDataDescent.gHom_of_map_eq₂ (OE E).subtype Subtype.val_injective (GlobalDataDescent.gHom_of_mem_gal_iff (GlobalDataDescent.gHom_of_le hP.gh hG) hiff)
      hr ha, fun ε hε => ?_, fun g hg i j => ?_⟩⟩
  · obtain ⟨N, hN, h2⟩ := hP.cont ε hε
    exact ⟨N, hN, fun g hg hgN i j => by rw [coe_sub_one hr' hg]; exact (h2 g (hG hg) hgN i j).2⟩
  · obtain ⟨N, hN, h2⟩ := hP.cont ε hε
    exact ⟨N, hN, fun g hg hgN i j => by rw [coe_sub_one hr hg]; exact (h2 g (hG hg) hgN i j).1⟩
  · have := hP.cong g (hG hg) i j
    rw [← coe_entry hr hg, ← coe_entry hr' hg] at this
    simpa using this

theorem plusSubfield_le_self₃ (K : Fld) : kp K ≤ K := inf_le_left

theorem loc_eq {L' : Fld} {P : Ideal Zb} (hs : AutomorphyLiftingStatement.loc (kp L') P ≤ Gal L') : AutomorphyLiftingStatement.loc L' P = AutomorphyLiftingStatement.loc (kp L') P :=
  le_antisymm (inf_le_inf_left _ (Gal_anti (plusSubfield_le_self₃ L')))
    (fun _ hx => ⟨(Subgroup.mem_inf.1 hx).1, hs hx⟩)

theorem same_l {k : Fld} {P P' : Ideal Zb} (h : Same k P P') (hl : (l : Zb) ∈ P') : (l : Zb) ∈ P := by
  obtain ⟨g, -, rfl⟩ := h
  rw [Ideal.mem_pointwise_smul_iff_inv_smul_mem] at hl
  have e : g⁻¹ • (l : Zb) = l := by
    have := map_natCast (MulSemiringAction.toRingHom G Zb g⁻¹) l
    rwa [MulSemiringAction.toRingHom_apply] at this
  rwa [e] at hl

theorem gzero_one (pol : Prop) : IsIdentityComponentMultiplierOne pol (1 : BlockMatrix₃ m (Ql l)) := by
  refine ⟨?_, ?_, fun _ => by simp⟩ <;> ext i j <;> simp [Matrix.toBlocks₁₂, Matrix.toBlocks₂₁]

theorem localCondition_congr {C : BlockLocalCondition l m} {pol : Prop} (hI : C.Inv pol) (k : Fld) (P : Ideal Zb)
    {σ σ' : G → BlockMatrix₃ m (Ql l)} (α : BlockMatrix₃ m (Ql l)) (hα : IsIdentityComponentMultiplierOne pol α ∧ IsUnit α)
    (h : ∀ g ∈ AutomorphyLiftingStatement.loc k P, σ' g * α = α * σ g) (hb : ∀ g ∈ AutomorphyLiftingStatement.loc k P, ∀ i j, ‖σ' g i j‖ ≤ 1) :
    C k P σ → C k P σ' :=
  hI k P σ σ' α hα.1 hα.2 h hb

theorem pt_le (hE : FiniteDimensional ℚ_[l] E) {A : CompleteNoetherianLocalAlgebra E} (y : Pt A) (s : A.R) : ‖y s‖ ≤ 1 :=
  (LocalLiftingRing.ptInt l E A y hE).1 s

end IntegralLiftCongruence
end FramedDeformation
end
end
section

open scoped Matrix Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing PolarisedDeformation IsLocalRing NumberField Filter

noncomputable section
namespace FramedDeformation
namespace GlobalDataConstruction

theorem goodGroupChoice_holds : CoeffFieldChoiceStatements.GlobalRingsAndPointsExist := by
  intro l _ m pol L B a R R' C tp Y Z L' M u h δ x a₀ s c₁ N₀ E₀ σ₀ Np No Eo T cc E a' r r' hLo hGd hP hI hF hM hu hE ha'
    hr hr' heig hAt
  have hLL' := GlobalDataDescent.le_of_tower₁₁ hF.twr
  have hG : Gal (kp L') ≤ Gal (kp L) := Gal_anti (GlobalDataDescent.plusSubfield_mono₂ hLL')
  have hNF : NumberField (kp L') := @NumberField.mk _ _ inferInstance hF.tr.1
  obtain ⟨v₀⟩ : Nonempty (InfinitePlace (kp L')) := inferInstance
  have hiff : ∀ g ∈ Gal (kp L'), g ∈ Gal L' ↔ g ∈ Gal L := fun g hg =>
    GlobalDataDescent.gal_iff hP.fd.1 hF.cm hLL' (GlobalDataDescent.conj_of (hF.conj v₀)) hg
  obtain ⟨hl', hl⟩ := IntegralLiftCongruence.isIntegralLift_pair_of_agr hP hiff hG ha' hr hr'
  have hdg : ∀ v, dgp (kp L') T cc v ≤ Gal (kp L') := by
    rintro (P | v)
    · show AutomorphyLiftingStatement.loc (kp L') P.1 ≤ _; exact inf_le_right
    · show Subgroup.zpowers (cc v : G) ≤ _; exact (Subgroup.zpowers_le).2 (cc v).2
  obtain ⟨R₀, ρ, hR₀⟩ := hLo l E m pol L' a' r' (FramedPlace (kp L') T) (dgp (kp L') T cc) hE
    (fun v => ⟨hGd l (kp L') T cc v hF.tr.1 hF.tr hF.max hF.conj, IntegralLiftCongruence.isIntegralLift_of_le hl' (hdg v)⟩)
  obtain ⟨y₀, hy₀, -⟩ := hR₀.2 (integersCompleteLocal E hE) (fun _ => r')
    (fun v => IntegralLiftCongruence.isContinuousLift_of_isIntegralLift hE (IntegralLiftCongruence.isIntegralLift_of_le hl' (hdg v)))
  obtain ⟨y₁, hy₁, -⟩ := hR₀.2 (integersCompleteLocal E hE) (fun _ => r)
    (fun v => IntegralLiftCongruence.isContinuousLift_of_isIntegralLift hE (IntegralLiftCongruence.isIntegralLift_of_le hl (hdg v)))
  have hloc : ∀ P : T, AutomorphyLiftingStatement.loc L' P.1 = AutomorphyLiftingStatement.loc (kp L') P.1 := fun P => IntegralLiftCongruence.loc_eq (hF.split P.1 P.2)
  obtain ⟨Rp, ρp, hRp⟩ := hLo l E m pol L' a' r' {P : T // (l : Zb) ∈ P.1} (fun P => AutomorphyLiftingStatement.loc L' P.1.1) hE
    (fun P => ⟨by rw [hloc]; exact hGd l (kp L') T cc (Sum.inl P.1) hF.tr.1 hF.tr hF.max hF.conj,
      IntegralLiftCongruence.isIntegralLift_of_le hl' (by rw [hloc]; exact inf_le_right)⟩)
  obtain ⟨f, hf, -⟩ := hRp.2 R₀ (fun P => ρ (Sum.inl P.1)) (fun P => by
    show IsContinuousLift pol L' a' r' (AutomorphyLiftingStatement.loc L' P.1.1) R₀ (ρ (Sum.inl P.1)); rw [hloc]; exact hR₀.1 (Sum.inl P.1))
  have hnot : ∀ P : Ideal Zb, (l : Zb) ∈ P → ¬ Off B P := fun P hlP hoff => hoff l hP.ell Fact.out hlP
  have hmap : ∀ (i : {P : T // (l : Zb) ∈ P.1}) (y : Pt R₀), ∀ g ∈ AutomorphyLiftingStatement.loc L' i.1.1,
      (ρp i g).map (y.comp f) = (ρ (Sum.inl i.1) g).map y := fun i y g hg => by
    rw [← hf i g hg, Matrix.map_map]; rfl
  have hin : ∀ (i : {P : T // (l : Zb) ∈ P.1}), ∀ g ∈ AutomorphyLiftingStatement.loc L' i.1.1, g ∈ dgp (kp L') T cc (Sum.inl i.1) :=
    fun i g hg => by show g ∈ AutomorphyLiftingStatement.loc (kp L') i.1.1; rw [← hloc]; exact hg
  have hmapO : ∀ (i : {P : T // (l : Zb) ∈ P.1}) (y : R₀.R →ₐ[OE E] (integersCompleteLocal E hE).R), ∀ g ∈ AutomorphyLiftingStatement.loc L' i.1.1,
      (ρp i g).map (y.comp f) = (ρ (Sum.inl i.1) g).map y := fun i y g hg => by
    rw [← hf i g hg, Matrix.map_map]; rfl
  obtain ⟨Jp, hV, hTan, B', φ, b, b', hdom, hJφ, hφl, hb, hb'⟩ := hAt {P : T // (l : Zb) ∈ P.1} (fun i => i.1.1)
    a' r r' Rp ρp (y₀.comp f) (y₁.comp f)
    (fun i => ⟨hF.max _ i.1.2, i.2, by
      have := hF.locZ _ (hF.max _ i.1.2) (hnot _ i.2)
      exact le_inf (this.trans (inf_le_left.trans (inf_le_left.trans inf_le_left)))
        (this.trans (inf_le_left.trans inf_le_right))⟩)
    (fun i j hs => Subtype.ext (Subtype.ext (hF.reps.2 _ i.1.2 _ j.1.2 hs)))
    (fun P' hmax hlP' => by
      have h1 : ¬ GreenbergWilesCohomology.Out (kp L') T P' := fun ho => hnot P' hlP' ((hF.out P' hmax).1 ho)
      simp only [GreenbergWilesCohomology.Out, not_forall, not_not] at h1
      obtain ⟨P, hPT, hs⟩ := h1
      exact ⟨⟨⟨P, hPT⟩, IntegralLiftCongruence.same_l hs hlP'⟩, hs⟩)
    ha' hr hr' hRp
    (fun i g hg => ⟨(hmapO i y₀ g hg).trans (hy₀ _ g (hin i g hg)),
      (hmapO i y₁ g hg).trans (hy₁ _ g (hin i g hg))⟩)
  have hin' : ∀ P : T, ∀ g ∈ AutomorphyLiftingStatement.loc L' P.1, g ∈ dgp (kp L') T cc (Sum.inl P) :=
    fun P g hg => by show g ∈ AutomorphyLiftingStatement.loc (kp L') P.1; rw [← hloc]; exact hg
  have hVJ : ∀ y : Pt R₀, y ∈ V R₀ (Jp.map f) ↔
      ∀ P : T, (l : Zb) ∈ P.1 → C L' P.1 fun g => (ρ (Sum.inl P) g).map y := by
    intro y
    have e1 : y ∈ V R₀ (Jp.map f) ↔ y.comp f ∈ V Rp Jp := by
      show Jp.map f ≤ RingHom.ker y ↔ Jp ≤ RingHom.ker (y.comp f)
      rw [Ideal.map_le_iff_le_comap]; rfl
    rw [e1, hV]
    constructor
    · intro H P hlP
      exact IntegralLiftCongruence.localCondition_congr hI L' P.1 1 ⟨IntegralLiftCongruence.gzero_one pol, isUnit_one⟩
        (fun g hg => by rw [mul_one, one_mul, hmap ⟨P, hlP⟩ y g hg])
        (fun g _ i j => IntegralLiftCongruence.pt_le hE y _) (H ⟨P, hlP⟩)
    · intro H i
      exact IntegralLiftCongruence.localCondition_congr hI L' i.1.1 1 ⟨IntegralLiftCongruence.gzero_one pol, isUnit_one⟩
        (fun g hg => by rw [mul_one, one_mul, hmap i y g hg])
        (fun g _ i' j => IntegralLiftCongruence.pt_le hE (y.comp f) _) (H i.1 i.2)
  have hinf : ∀ {g : G}, g ∈ CyclotomicTowerGroup l L' → g ∈ Gal L' := fun hg => (Subgroup.mem_inf.1 hg).1
  have hunr : ∀ (q : G → BlockMatrix₃ m (OE E)) (Q : G → BlockMatrix₃ m (Ql l)), AgreesOn₂ (Gal (kp L')) q Q →
      (∀ P : Ideal Zb, P.IsMaximal → Off B P → ∀ g ∈ Ine P ⊓ Gal (kp L), Q g = 1) →
      UnrO (kp L') T (Fin.elim0 : Fin 0 → Ideal Zb) q := fun q Q hq hQ P hmax hout _ g hg =>
    IntegralLiftCongruence.eq_one_of hq (Subgroup.mem_inf.1 hg).2 (hQ P hmax ((hF.out P hmax).1 hout) g
      (Subgroup.mem_inf.2 ⟨(Subgroup.mem_inf.1 hg).1, hG (Subgroup.mem_inf.1 hg).2⟩))
  refine ⟨⟨pol, kp L', L', T, cc, a', r', R₀, ρ, Jp.map f⟩, y₀, y₁, Rp, ρp, f, Jp, rfl, rfl, rfl, rfl, rfl, rfl,
    ⟨hE, hP.pos, hF.cm, hF.reps, hF.ne, fun P hmax hout => (hF.out P hmax).1 hout l hP.ell Fact.out, hF.split,
      hF.conj, hl', hunr r' R' hr' (fun P hm ho g hg => (hP.unr P hm ho g hg).2), ?_, hR₀, ?_, ?_, ?_⟩,
    hl, hunr r R hr (fun P hm ho g hg => (hP.unr P hm ho g hg).1), hF.out, hVJ,
    fun v g hg => ⟨hy₀ v g hg, hy₁ v g hg⟩, ⟨hRp, hf⟩, rfl, ?_, B', φ, b, b', hdom, hJφ, hφl, hb, hb'⟩
  · intro hp v
    apply Subtype.val_injective
    show ((a' (cc v) : OE E) : Ql l) = ((1 : OE E) : Ql l)
    rw [ha' _ (cc v).2]; simpa using hP.sym hp _ (GlobalDataDescent.conj_of (hF.conj v))
  · intro y y' α hα hcomm hy
    exact (hVJ y').2 fun P hlP => IntegralLiftCongruence.localCondition_congr hI L' P.1 (α (Sum.inl P)) (hα _)
      (fun g hg => hcomm (Sum.inl P) g (hin' P g hg)) (fun g _ i j => IntegralLiftCongruence.pt_le hE y' _) ((hVJ y).1 hy P hlP)
  · refine eq_top_iff.2 (hF.spanR' ▸ Submodule.span_mono ?_)
    rintro _ ⟨g, hg, rfl⟩
    refine ⟨g, hinf hg, ?_⟩
    ext i j
    simp [Matrix.toBlocks₁₁, IntegralLiftCongruence.coe_entry hr' (Gal_anti (IntegralLiftCongruence.plusSubfield_le_self₃ L') (hinf hg))]
  · exact ⟨h ⟨0, hu⟩, hinf (hF.hinf _), heig ⟨0, hu⟩⟩
  · show TanLe Jp (Nat.card (Omg m pol) * Nat.card {P : T // (l : Zb) ∈ P.1} + tp L') (y₀.comp f)
    have e : Nat.card {P : T // (l : Zb) ∈ P.1} = Fintype.card {P : T // (l : Zb) ∈ P.1} :=
      Nat.card_eq_fintype_card
    rw [e]; exact hTan

end GlobalDataConstruction
end FramedDeformation
end
end
section

theorem FramedDeformation.GtSt.globalDataConstruction_of_goodDecompositionGroups (hL : FramedDeformation.T.LocEx) (hC : FramedDeformation.T.ChainEx) (hG : FramedDeformation.GtSt.GoodDecompositionGroups) : FramedDeformation.GtSt.GlobalDataConstruction₂ := by
  intro l _ m pol L B a R R' C tp Y Z L' M u h δ x a₀ s c₁ N₀ E₀ σ₀ Np No Eo T cc hP _ hI hF E₁ hE₁
  exact FramedDeformation.CoeffFieldChoiceStatements.asm FramedDeformation.SeparableRootField.eX_holds FramedDeformation.GlobalDataConstruction.goodGroupChoice_holds FramedDeformation.LiftMonotoneNilpotent.placeChoice_holds FramedDeformation.GlobalDataFieldLemmas.integersChoice_holds FramedDeformation.CoeffFieldArithmetic.localChoice_holds FramedDeformation.CoeffFieldArithmetic.aX_holds
    FramedDeformation.CoeffFieldArithmetic.degreeChoice_holds hC hL hG hP hI hF ⟨hF.locM, hF.inertiaMem⟩ hF.upos E₁ hE₁

end
section

open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing PolarisedDeformation

namespace FramedDeformation

theorem globalSetup_holds (hGP : T.GaloisPointLifting) (hP : T.PathEx) (hTW : T.ExistsTaylorWilesPrimes) (hLo : T.LocEx) (hO : T.OffFam)
    (hC : T.ChainEx) (hF : PolarisedDeformation.K.Fl) (hT : LinearPaths.Tower) (hG : GtSt.GoodDecompositionGroups) : T.GTop :=
  GtSt.globalSetup_of_parts (GtSt.auxiliaryFieldChoice_of_tower hP hO hT hF) (GtSt.globalDataConstruction_of_goodDecompositionGroups hLo hC hG) (GlobalSetupConclusion.taylorWilesPatchingConclusion_holds hTW hGP)

end FramedDeformation

end
