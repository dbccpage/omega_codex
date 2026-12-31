import Gln.GaussianModel.Ramanujan.GramIntersectionMatrix.Frames.BlockDiagonal
import Gln.GaussianModel.Ramanujan.GramIntersectionMatrix.ComponentFrames
import Gln.GaussianModel.Ramanujan.Automorphic.Lattice.LatticePairOrbits

noncomputable section
namespace RamanujanBound
open Tube Gram Sum Finset

namespace Lat
structure Window {F : Local} {n : ℕ} (A B : Lat F.O F.K n) : Prop where
  le : A ≤ B
  scale : B.scale 1 ≤ A
  low : A.level ≤ 0
  high : 1 ≤ B.level

variable {O K κ : Type} [CommRing O] [Field K] [Algebra O K] [IsDomain O] [IsDiscreteValuationRing O] [IsFractionRing O K] [Field κ] [Algebra O κ]
  [RingHomSurjective (algebraMap O κ)] {n : ℕ} {μ : Fin n → ℤ} {U : Submodule κ (Fin n → κ)}

theorem diag_sup (μ ν : Fin n → ℤ) : diag O K μ ⊔ diag O K ν = diag O K (μ ⊓ ν) :=
  eq_of_level_le (by simp [diag_le_diag]) <| by
    have := level_sup_add_inf (diag O K μ) (diag O K ν)
    have e := congr(∑ i, $(inf_add_sup μ ν) i)
    simp only [diag_inf_diag, level_diag, Pi.add_apply, sum_add_distrib] at this e ⊢
    omega

theorem ofSub_cols (J : Finset (Fin n)) : ofSub O 1 (cols (1 : GL _ κ) J) = diag O K fun i => if i ∈ J then 0 else 1 := by
  have one (x : K) : (unifUnit O K).1⁻¹ * x ∈ (algebraMap O K).range ↔ ∃ y, algebraMap O κ y = 0 ∧ algebraMap O K y = x := by
    simp only [RingHom.mem_range, eq_inv_mul_iff_mul_eq₀ (Units.ne_zero _), residue_eq_zero, Dvd.dvd]
    simp [unifUnit]
  ext x
  simp only [mem_ofSub_one, mem_cols, mem_diag, funext_iff, ← forall_and, inv_one, Units.val_one, Matrix.one_mulVec, Function.comp_apply]
  refine (Classical.skolem (p := fun i y => (i ∉ J → algebraMap O κ y = 0) ∧ algebraMap O K y = x i)).symm.trans (forall_congr' fun i => ?_)
  by_cases m : i ∈ J
  · simp [m]
  · simpa [m] using (one _).symm

theorem ofSub_le_diag (h : ∀ i, μ i ≤ 1) : ofSub O 1 U ≤ diag O K μ ↔ U ≤ cols 1 {i | μ i ≤ 0} := by
  rw [← ofSub_le_ofSub (O := O) (K := K) (g := 1), ofSub_cols, show (fun i => if i ∈ ({i | μ i ≤ 0} : Finset _) then 0 else 1) = μ ⊔ 0 by
    ext i; have := h i; simp; omega, ← diag_inf_diag, le_inf_iff, iff_self_and]
  exact fun _ => by simpa using ofSub_le (O := O) (K := K) (g := 1)

theorem diag_le_ofSub (h : ∀ i, 0 ≤ μ i) : diag O K μ ≤ ofSub O 1 U ↔ ∀ i, μ i = 0 → Pi.single i 1 ∈ U := by
  trans cols 1 {i | μ i = 0} ≤ U
  · rw [← ofSub_le_ofSub (O := O) (K := K) (g := 1), ofSub_cols, show (fun i => if i ∈ ({i | μ i = 0} : Finset _) then 0 else 1) = μ ⊓ 1 by
      ext i; have := h i; simp; omega, ← diag_sup, sup_le_iff, iff_self_and]
    exact fun _ => le_trans (by rw [one_smul, ← diag_zero, scale_diag]; rfl) le_ofSub
  have e (i : Fin n) : Matrix.col (1 : Matrix _ _ κ) i = Pi.single i 1 := by ext; simp [Matrix.one_apply, Pi.single_apply]
  simp [cols, Submodule.span_le, Set.subset_def, e]
end Lat

namespace Tube.Setup
open RamanujanBound.Lat
variable (𝔖 : Setup) (A B : Lat 𝔖.F.O 𝔖.F.K (𝔖.m + 1))

structure Cross where
  d : ℕ
  T : Type
  [fintype : Fintype T]
  [dec : DecidableEq T]
  e : Fin (d + 1) ⊕ T ≃ 𝔖.N
  I₀ : Finset (Fin (d + 1))
  I : Finset 𝔖.N
  I' : Finset 𝔖.N
  P : 𝔖.Part I
  P' : 𝔖.Part I'
  fits : Gram.Fits e I₀ I 𝔖.F.p 𝔖.r'
  fits' : Gram.Fits e I₀ I' 𝔖.F.p 𝔖.r'
  opposite (t) : e (inr t) ∈ I' ↔ e (inr t) ∉ I
  basis : P'.g = P.g * torus fun j => unifUnit 𝔖.F.O 𝔖.F.K ^ ((if j ∈ I' then 1 else 0) - if j ∈ I then 1 else 0 : ℤ)
  left : P.g • Lat.std 𝔖.F.O 𝔖.F.K (𝔖.m + 1) = A
  right : P'.g • Lat.std 𝔖.F.O 𝔖.F.K (𝔖.m + 1) = B
  low : ((A ⊔ B).scale 1).level = -#I₀
  high : (A ⊓ B).level = d + 1 - #I₀
attribute [instance] Cross.fintype Cross.dec

variable {𝔖 A B}
theorem nonempty_cross (h : ((A ⊔ B).scale 1).Window (A ⊓ B)) : Nonempty (𝔖.Cross A B) := by
  have facts {g : GL (Fin (𝔖.m + 1)) 𝔖.F.K} {μ : Fin (𝔖.m + 1) → ℤ} (a : g • Lat.std 𝔖.F.O 𝔖.F.K (𝔖.m + 1) = A) (b : g • diag 𝔖.F.O 𝔖.F.K μ = B) : (∀ i, -1 ≤ μ i ∧ μ i ≤ 1) ∧
      ((A ⊔ B).scale 1).level = A.level - ∑ i, (1 + min 0 (μ i)) ∧ (A ⊓ B).level = A.level - ∑ i, max 0 (μ i) := by
    let f : Lat 𝔖.F.O 𝔖.F.K (𝔖.m + 1) ≃o Lat 𝔖.F.O 𝔖.F.K (𝔖.m + 1) := ⟨MulAction.toPerm g, Lat.smul_le_smul⟩
    have hi : A ⊓ B = g • diag 𝔖.F.O 𝔖.F.K (0 ⊔ μ) := by rw [← diag_inf_diag, diag_zero, ← a, ← b]; exact (f.map_inf ..).symm
    have lo : A ⊔ B = g • diag 𝔖.F.O 𝔖.F.K (0 ⊓ μ) := by rw [← diag_sup, diag_zero, ← a, ← b]; exact (f.map_sup ..).symm
    have le := h.le
    rw [lo, hi, ← smul_scale, scale_diag] at le ⊢
    refine ⟨fun i => ?_, by simp [level_smul g (diag ..), a, sub_eq_add_neg]⟩
    have := diag_le_diag.1 (smul_le_smul.1 le) i
    simp at this; omega
  obtain ⟨g, μ, a, b, zero⟩ : ∃ (g : GL _ 𝔖.F.K) (μ : _), g • Lat.std 𝔖.F.O 𝔖.F.K (𝔖.m + 1) = A ∧ g • diag 𝔖.F.O 𝔖.F.K μ = B ∧ μ 0 = 0 := by
    obtain ⟨g, μ, a, b⟩ := exists_adapted A B
    obtain ⟨-, lo, hi⟩ := facts a b
    obtain ⟨i, -, z⟩ := exists_lt_of_sum_lt (show ∑ i, max 0 (μ i) < ∑ i, (1 + min 0 (μ i)) by have := h.low; have := h.high; omega)
    obtain ⟨s, e⟩ := exists_perm (O := 𝔖.F.O) (K := 𝔖.F.K) (.swap 0 i)
    exact ⟨g * s, μ ∘ Equiv.swap 0 i, by simpa [mul_smul, ← a] using e 0, by rw [mul_smul, e, b], by simp; omega⟩
  obtain ⟨bound, lo, hi⟩ := facts a b
  obtain ⟨d, e₀, z⟩ : ∃ (d : ℕ) (e : Fin (d + 1) ≃ {i // μ i = 0}), e 0 = ⟨0, zero⟩ := by
    obtain ⟨_ | d, ⟨e⟩⟩ := Finite.exists_equiv_fin {i // μ i = 0}
    exacts [(e ⟨0, zero⟩).elim0, ⟨d, (Equiv.swap 0 (e ⟨0, zero⟩)).trans e.symm, by simp⟩]
  obtain ⟨e, z, hl, hr⟩ : ∃ e : Fin (d + 1) ⊕ {i // ¬μ i = 0} ≃ Fin (𝔖.m + 1), e (inl 0) = 0 ∧ (∀ i, μ (e (inl i)) = 0) ∧ ∀ t, e (inr t) = t :=
    ⟨(e₀.sumCongr (.refl _)).trans (.sumCompl _), by simp [z], fun i => (e₀ i).2, fun _ => rfl⟩
  have count (J : Finset (Fin (d + 1))) (p : ℤ → Prop) [DecidablePred p] (n : ¬p 0) : ∃ I, Gram.Fits e J I 𝔖.F.p 𝔖.r' ∧
      (∀ t, e (inr t) ∈ I ↔ p (μ t)) ∧ (#I : ℤ) = #J + ∑ i, if p (μ i) then 1 else 0 := by
    refine ⟨(J.disjSum {t | p (μ t.1)}).map e.toEmbedding, ⟨z, by simp, 𝔖.F.prime.out.ne_zero, pow_ne_zero _ 𝔖.F.prime.out.ne_zero⟩, by simp, ?_⟩
    rw [← e.sum_comp, Fintype.sum_sum_type]; simp [hl, hr, n]
  have size : ∑ i, (1 + min 0 (μ i)) = ∑ i, max 0 (μ i) + (d + 1) := by
    simp only [← e.sum_comp, Fintype.sum_sum_type, hl, hr]
    rw [sum_congr rfl fun (t : {i // ¬μ i = 0}) _ => show 1 + min 0 (μ t) = max 0 (μ t) by have := t.2; have := bound t; omega]
    simp [add_comm]
  have := h.low
  have := h.high
  obtain ⟨I₀, sub, card⟩ := exists_subset_card_eq (s := univ.erase (0 : Fin (d + 1))) (n := (-((A ⊔ B).scale 1).level).toNat)
    (by rw [card_erase_of_mem (mem_univ _), card_fin]; omega)
  obtain ⟨I, fits, mem, c⟩ := count I₀ (· < 0) (by simp)
  obtain ⟨I', fits', mem', c'⟩ := count I₀ (0 < ·) (by simp)
  have out {I} (f : Gram.Fits e I₀ I 𝔖.F.p 𝔖.r') : 0 ∉ I := z ▸ mt (f.mem 0).1 (subset_erase.1 sub).2
  have s₁ : ∑ i, (1 + min 0 (μ i) + if μ i < 0 then 1 else 0) = ∑ _ : Fin (𝔖.m + 1), 1 := sum_congr rfl fun i _ => by have := bound i; omega
  have s₂ : ∑ i, (1 + min 0 (μ i) + if 0 < μ i then 1 else 0) = ∑ i, (1 + μ i) := sum_congr rfl fun i _ => by have := bound i; omega
  have b' : (g * torus fun j => unifUnit 𝔖.F.O 𝔖.F.K ^ μ j) • Lat.std 𝔖.F.O 𝔖.F.K (𝔖.m + 1) = B := (mul_smul ..).trans b
  have lb : B.level = A.level - ∑ i, μ i := by rw [← b, level_smul, a, level_diag]; rfl
  simp only [sum_add_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_one] at s₁ s₂ size lo
  refine ⟨⟨d, _, e, I₀, I, I', ⟨g, out fits, by rw [a]; omega⟩, ⟨_, out fits', (congrArg (level · + _) b').trans (by omega)⟩, fits, fits',
    fun t => by rw [mem, mem']; have := t.2; omega, ?_, a, b', by omega, by omega⟩⟩
  dsimp only
  congr! 4 with j
  obtain ⟨i | t, rfl⟩ := e.surjective j
  · simp [fits.mem, fits'.mem, hl]
  · simp only [mem, mem']; rw [hr]; have := bound t; omega

namespace Cross
variable (c : 𝔖.Cross A B)

theorem zero : 0 ∉ c.I₀ := mt (c.fits.mem 0).2 (c.fits.zero ▸ c.P.zero)

theorem on_iff {w : 𝔖.Frames c.I 𝔖.k} : (c.P.pair w).LiesOnComponent₂ B ↔ (∀ t, c.e (inr t) ∈ c.I → Pi.single (c.e (inr t)) 1 ∈ cols w.A c.I) ∧
    ∀ t, c.e (inr t) ∉ c.I → ∀ j ∈ insert 0 c.I, w.A.1 (c.e (inr t)) j = 0 := by
  have b : c.P.g • diag 𝔖.F.O 𝔖.F.K (fun j => (if j ∈ c.I' then 1 else 0) - if j ∈ c.I then 1 else 0) = B := (mul_smul ..).symm.trans (c.basis ▸ c.right)
  rw [← congrArg (c.P.pair w).LiesOnComponent₂ b, Pair.LiesOnComponent₂, Pair.Between, ← smul_scale, scale_diag, extend_smul, extend_smul, c.P.pair_lower, c.P.pair_upper,
    ofSub_eq_smul, ofSub_eq_smul (g := 𝔖.F.extendGL 𝔖.k c.P.g), Lat.smul_le_smul, Lat.smul_le_smul, extend, extend, map_diag, map_diag,
    diag_le_ofSub (by omega), ofSub_le_diag (by omega), Submodule.span_le, Set.subset_def, Set.forall_mem_image]
  refine and_congr (c.e.surjective.forall.trans ?_) ?_
  · simp only [Sum.forall, c.fits.mem, c.fits'.mem, c.opposite, cols]; grind
  · have := 𝔖.p_mul_r' ▸ mul_ne_zero c.fits.pos c.fits.pos'
    simp only [SetLike.mem_coe, mem_cols]
    rw [forall₂_comm, c.e.surjective.forall]
    simp [c.fits.mem, c.fits'.mem, c.opposite, this]; grind

theorem range_pair {z} : (∃ w, c.P.pair (c.fits.frame w) = z) ↔ z.LiesOnComponent₂ A ∧ z.LiesOnComponent₂ B := by
  rw [← congrArg z.LiesOnComponent₂ c.left, ← c.P.range_pair]
  constructor
  · rintro ⟨w, rfl⟩
    have s := c.fits.splits (w := w)
    refine ⟨⟨_, rfl⟩, c.on_iff.2 ⟨fun t m => Submodule.subset_span ⟨_, m, funext (c.e.surjective.forall.2 ?_)⟩, fun t n j m => (s t j ?_).1.2⟩⟩
    · rintro (i | i) <;> simp [Gram.Fits.frame, Matrix.one_apply, Pi.single_apply]
    · rintro rfl; simp [← c.fits.zero, n] at m
  · rintro ⟨⟨w, rfl⟩, h⟩
    rw [c.on_iff] at h
    exact (c.fits.exists_same c.zero isPower_p isPower_r' h.1 h.2).imp fun _ s => (c.P.pair_eq_iff.2 s).symm
end Cross
end Tube.Setup
end RamanujanBound
