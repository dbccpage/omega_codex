import Mathlib.Data.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
import Mathlib.LinearAlgebra.LinearIndependent.Lemmas
import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
import Mathlib.LinearAlgebra.Dual.Lemmas
import Gln.Functoriality.SmallRank.Statements.SymmetricPowerDeduction.LocalParameters
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.LocalGlobal.MonodromyRanks
import Mathlib
import Gln.Functoriality.SmallRank.GaloisRepresentations.WeilDeligne.PrimitiveTraces
import Gln.Functoriality.SmallRank.GaloisRepresentations.WeilDeligne.Defs
import Gln.Functoriality.SmallRank.ClassFieldTheory.ArtinMap.ReciprocityStatements
import Gln.Functoriality.SmallRank.LocalFields.WeilGroup.ChangeOfField
import Gln.Functoriality.SmallRank.GaloisRepresentations.WeilDeligne.LFactorSpecial
import Gln.Functoriality.SmallRank.LocalFields.WeilGroup.RegularNilpotent
import Mathlib.LinearAlgebra.Eigenspace.Triangularizable
import Mathlib.Data.Real.Basic
import Gln.Functoriality.SmallRank.GaloisRepresentations.WeilDeligne.Statement
import Mathlib.LinearAlgebra.Eigenspace.Charpoly
import Mathlib.RingTheory.Nilpotent.Exp
import Mathlib.Algebra.Polynomial.Inductions
import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.Algebra.Polynomial.Eval.Coeff
import Mathlib.Data.Matrix.Basic
import Mathlib.Algebra.Algebra.Rat
import Gln.Functoriality.SmallRank.GaloisRepresentations.LocalLiftingRings.AnalyticCurves
import Gln.Functoriality.SmallRank.Assembly.GaloisComparison.Consistency
import Gln.Reciprocity.RegularWeight.LinearAlgebra.Matrices.SignLemmas
section

open scoped Matrix

namespace PhiModuleTheory.X
namespace ComponentEigenvectors

section
variable {R : Type} [CommRing R] {ι : Type} [Fintype ι] [DecidableEq ι]

theorem inv_row (φ : R →+* R) (V : Matrix ι ι R) (M : GL ι R) (e : ι → R)
    (hE : V * M.val.map φ * Matrix.diagonal e = M.val) (i0 j : ι) :
    φ ((M⁻¹ : GL ι R).val i0 j) = e i0 * ((fun k => (M⁻¹ : GL ι R).val i0 k) ᵥ* V) j := by
  set Mi := (M⁻¹ : GL ι R).val
  have h1 : Mi * M.val = 1 := by simp [Mi]
  have h2 : Mi.map φ * M.val.map φ = 1 := by
    rw [← Matrix.map_mul, h1, Matrix.map_one _ (map_zero φ) (map_one φ)]
  have h3 : (Mi * V) * (M.val.map φ * Matrix.diagonal e) = 1 := by
    calc _ = Mi * (V * M.val.map φ * Matrix.diagonal e) := by simp only [Matrix.mul_assoc]
      _ = 1 := by rw [hE, h1]
  have h4 : (M.val.map φ * Matrix.diagonal e) * (Mi * V) = 1 := mul_eq_one_comm.1 h3
  have h5 : Mi.map φ = Matrix.diagonal e * (Mi * V) := by
    calc Mi.map φ = Mi.map φ * ((M.val.map φ * Matrix.diagonal e) * (Mi * V)) := by rw [h4, Matrix.mul_one]
      _ = (Mi.map φ * M.val.map φ) * Matrix.diagonal e * (Mi * V) := by simp only [Matrix.mul_assoc]
      _ = _ := by rw [h2, Matrix.one_mul]
  have := congrFun (congrFun h5 i0) j
  rw [Matrix.map_apply] at this
  rw [this, Matrix.diagonal_mul, Matrix.mul_apply]
  rfl

variable {s : ℕ} (φ : R →+* R) (V : Matrix ι ι R) (M : GL ι R) (e : ι → R) (t c0 c : R) (m : ℕ) (i0 : ι)
  (Y : Matrix ι (Fin s) R) (Z : Fin s → ι → R)

def eigenvectorLeftPart : ι → R := fun j => t ^ m * (M⁻¹ : GL ι R).val i0 j
def eigenvectorRightPart : Fin s → R := fun l => eigenvectorLeftPart M t m i0 ⬝ᵥ Z l

theorem map_eigenvectorLeftPart (hE : V * M.val.map φ * Matrix.diagonal e = M.val) (ht : φ t = c0 * t) (hc : c0 ^ m * e i0 = c)
    (j : ι) : φ (eigenvectorLeftPart M t m i0 j) = c * (eigenvectorLeftPart M t m i0 ᵥ* V) j := by
  simp only [eigenvectorLeftPart, map_mul, map_pow, ht, inv_row φ V M e hE, ← hc, Matrix.vecMul, dotProduct, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => by ring

theorem map_eigenvectorRightPart (hE : V * M.val.map φ * Matrix.diagonal e = M.val) (ht : φ t = c0 * t) (hc : c0 ^ m * e i0 = c)
    (hZ : ∀ l i, Y i l = (V *ᵥ (fun k => φ (Z l k))) i - Z l i) (l : Fin s) :
    φ (eigenvectorRightPart M t m i0 Z l) = c * ((eigenvectorLeftPart M t m i0 ᵥ* Y) l + eigenvectorRightPart M t m i0 Z l) := by
  have ha := map_eigenvectorLeftPart φ V M e t c0 c m i0 hE ht hc
  have e1 : (eigenvectorLeftPart M t m i0 ᵥ* Y) l + eigenvectorRightPart M t m i0 Z l = eigenvectorLeftPart M t m i0 ⬝ᵥ (V *ᵥ fun k => φ (Z l k)) := by
    simp only [eigenvectorRightPart, Matrix.vecMul, dotProduct, hZ, mul_sub, Finset.sum_sub_distrib]
    ring
  rw [e1, Matrix.dotProduct_mulVec, eigenvectorRightPart, dotProduct, map_sum, dotProduct, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [map_mul, ha]; ring

theorem v_eq (hE : V * M.val.map φ * Matrix.diagonal e = M.val) (ht : φ t = c0 * t) (hc : c0 ^ m * e i0 = c)
    (hZ : ∀ l i, Y i l = (V *ᵥ (fun k => φ (Z l k))) i - Z l i) :
    (fun j => φ (Sum.elim (eigenvectorLeftPart M t m i0) (eigenvectorRightPart M t m i0 Z) j)) =
      c • (Sum.elim (eigenvectorLeftPart M t m i0) (eigenvectorRightPart M t m i0 Z) ᵥ* Matrix.fromBlocks V Y 0 1) := by
  rw [Matrix.vecMul_fromBlocks]
  funext j
  rcases j with j | l
  · simp [map_eigenvectorLeftPart φ V M e t c0 c m i0 hE ht hc j]
  · simp [map_eigenvectorRightPart φ V M e t c0 c m i0 Y Z hE ht hc hZ l]

theorem dvd_row (d : R) (u : ι → R) (h : ∀ j, d ∣ (u ᵥ* (M⁻¹ : GL ι R).val) j) (i : ι) : d ∣ u i := by
  have e : u = (u ᵥ* (M⁻¹ : GL ι R).val) ᵥ* M.val := by
    rw [Matrix.vecMul_vecMul]; simp
  rw [e, Matrix.vecMul, dotProduct]
  exact Finset.dvd_sum fun k _ => dvd_mul_of_dvd_left (h k) _
end

end ComponentEigenvectors
end PhiModuleTheory.X
end
section

namespace PhiModuleTheory.X
namespace CharacterSpanExtraction

theorem extract {F M : Type} [Field F] [AddCommGroup M] [Module F M] (S : Submodule F M) (T : Set M) {n : ℕ}
    (x : Fin n → M) (hx : LinearIndependent F (S.mkQ ∘ x)) (hT : ∀ k, x k ∈ Submodule.span F T) :
    ∃ y : Fin n → M, (∀ k, y k ∈ T) ∧ LinearIndependent F (S.mkQ ∘ y) := by
  obtain ⟨b, hbs, hspan, hli⟩ := exists_linearIndependent F (S.mkQ '' T)
  have hxb : ∀ k, S.mkQ (x k) ∈ Submodule.span F b := fun k => by
    rw [hspan, ← Submodule.map_span]; exact Submodule.mem_map_of_mem (hT k)
  have h1 : LinearIndependent F (fun k => (⟨S.mkQ (x k), hxb k⟩ : Submodule.span F b)) :=
    LinearIndependent.of_comp (Submodule.span F b).subtype hx
  have h2 := h1.cardinal_le_rank
  rw [rank_span_set hli] at h2
  obtain ⟨e⟩ := (Cardinal.le_def _ _).1 h2
  choose y hyT hyx using fun k => hbs (e k).2
  refine ⟨y, hyT, ?_⟩
  have : S.mkQ ∘ y = (fun z : b => (z : M ⧸ S)) ∘ e := funext fun k => hyx k
  rw [this]; exact hli.comp e e.injective

theorem span_chars {G Ω Q : Type} [Monoid G] [Field Ω] [Fintype Q] [DecidableEq Q] (χ : Q → G →* Ω)
    (hχ : Function.Injective χ) : Submodule.span Ω (Set.range fun a : G => fun q => χ q a) = ⊤ := by
  by_contra hne
  obtain ⟨f, hf0, hf⟩ := Submodule.exists_dual_map_eq_bot_of_lt_top (lt_top_iff_ne_top.2 hne) inferInstance
  have hli : LinearIndependent Ω (fun q => (χ q : G → Ω)) :=
    (linearIndependent_monoidHom G Ω).comp χ hχ
  have hz : ∀ a : G, ∑ q, f (fun j => if q = j then 1 else 0) * χ q a = 0 := fun a => by
    have : f (fun q => χ q a) = 0 := by
      have hm : f (fun q => χ q a) ∈ (Submodule.span Ω (Set.range fun a : G => fun q => χ q a)).map f :=
        Submodule.mem_map_of_mem (Submodule.subset_span ⟨a, rfl⟩)
      rw [hf] at hm; exact hm
    rw [LinearMap.pi_apply_eq_sum_univ] at this
    simpa only [smul_eq_mul, mul_comm] using this
  have hc := Fintype.linearIndependent_iff.1 hli (fun q => f (fun j => if q = j then 1 else 0)) (funext fun a => by
    simpa [Finset.sum_apply] using hz a)
  apply hf0
  refine LinearMap.ext fun x => ?_
  rw [LinearMap.pi_apply_eq_sum_univ]
  simp [hc]

theorem not_dvd {R : Type} [CommRing R] {t u : R} (ht : Prime t) (hn : ∀ x, t * x = 0 → x = 0) (hu : IsUnit u)
    {m h : ℕ} (hmh : m < h) : ¬ t ^ h ∣ u * t ^ m := by
  rintro ⟨c, hc⟩
  have hn' : ∀ (k : ℕ) x, t ^ k * x = 0 → x = 0 := fun k => by
    induction k with
    | zero => intro x hx; simpa using hx
    | succ k ih => intro x hx; exact hn x (ih _ (by rw [← mul_assoc, ← pow_succ]; exact hx))
  have e : t ^ m * (u - t ^ (h - m) * c) = 0 := by
    rw [mul_sub, ← mul_assoc, ← pow_add, Nat.add_sub_cancel' hmh.le, ← hc]; ring
  have e2 := sub_eq_zero.1 (hn' m _ e)
  obtain ⟨k, hk⟩ : ∃ k, h - m = k + 1 := ⟨h - m - 1, by omega⟩
  rw [hk, pow_succ, mul_assoc] at e2
  have hu' : IsUnit (t * (t ^ k * c)) := by
    rw [show t * (t ^ k * c) = u by rw [e2]; ring]; exact hu
  exact ht.not_isUnit (isUnit_of_mul_isUnit_left hu')

end CharacterSpanExtraction
end PhiModuleTheory.X
end
section

namespace PhiModuleTheory.N.SegmentWindowCover
open SymmetricPowerDeduction SymmetricPowerDeduction.Loc

variable {l : SymmetricPowerDeduction.Loc}

noncomputable def segmentTopExponent (l : SymmetricPowerDeduction.Loc) (a : l.Irr × ℝ) : ℝ := a.2 + ((l.len a.1 : ℝ) - 1) / 2

def SegmentCoversWindow (l : SymmetricPowerDeduction.Loc) (a : l.Irr × ℝ) (c : l.Irr) (x : ℝ) (k : ℕ) : Prop :=
  l.cu a.1 = c ∧ ∃ i : ℕ, i + k < l.len a.1 ∧ x = segmentTopExponent l a - i

theorem cov_mono {a : l.Irr × ℝ} {c : l.Irr} {x : ℝ} {k j : ℕ} (hj : j ≤ k)
    (h : SegmentCoversWindow l a c x k) : SegmentCoversWindow l a c (x - j) 0 := by
  obtain ⟨hc, i, hi, hx⟩ := h
  refine ⟨hc, i + j, by omega, ?_⟩
  rw [hx]; push_cast; ring

theorem cov_of_ends {a : l.Irr × ℝ} {c : l.Irr} {x : ℝ} {k : ℕ} (h0 : SegmentCoversWindow l a c x 0)
    (hk : SegmentCoversWindow l a c (x - k) 0) : SegmentCoversWindow l a c x k := by
  obtain ⟨hc, i, hi, hx⟩ := h0
  obtain ⟨-, i', hi', hx'⟩ := hk
  have e : (i' : ℝ) = i + k := by linarith
  have e' : i' = i + k := by exact_mod_cast e
  exact ⟨hc, i, by omega, hx⟩

theorem prec_of {a b : l.Irr × ℝ} {c : l.Irr} {x : ℝ} {m : ℕ} (ha0 : SegmentCoversWindow l a c x 0)
    (ham : SegmentCoversWindow l a c (x - m) 0) (ha1 : ¬ SegmentCoversWindow l a c (x - (m + 1 : ℕ)) 0)
    (hb1 : SegmentCoversWindow l b c (x - (m + 1 : ℕ)) 0) (hb0 : ¬ SegmentCoversWindow l b c x 0) : ZelevinskySegmentPrecedes b a := by
  obtain ⟨hca, ia, hia, hxa⟩ := ha0
  obtain ⟨-, i', hi', hx'⟩ := ham
  have e : (i' : ℝ) = ia + m := by linarith
  have e' : i' = ia + m := by exact_mod_cast e
  have hla : l.len a.1 = ia + m + 1 := by
    by_contra hne
    exact ha1 ⟨hca, ia + m + 1, by omega, by rw [hxa]; push_cast; ring⟩
  obtain ⟨hcb, ib, hib, hxb⟩ := hb1
  have hibm : ib ≤ m := by
    by_contra hlt
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le (show m + 1 ≤ ib by omega)
    exact hb0 ⟨hcb, d, by omega, by push_cast at hxb; linarith⟩
  refine ⟨hcb.trans hca.symm, l.len b.1 - ib, by omega, by omega, ?_, by omega⟩
  unfold segmentTopExponent at hxa hxb
  rw [Nat.cast_sub (show ib ≤ l.len b.1 by omega)]
  have hl : (l.len a.1 : ℝ) = ia + m + 1 := by exact_mod_cast hla
  push_cast at hxb
  linarith

theorem exists_pt (ψ : l.Par) (hψ : Unlinked ψ) (c : l.Irr) (x : ℝ) (k : ℕ) :
    ∃ j ≤ k, ∀ b ∈ ψ, SegmentCoversWindow l b c (x - j) 0 → SegmentCoversWindow l b c x k := by
  have key : ∀ m ≤ k, (∃ j ≤ k, ∀ b ∈ ψ, SegmentCoversWindow l b c (x - j) 0 → SegmentCoversWindow l b c x k) ∨
      (∃ a ∈ ψ, SegmentCoversWindow l a c x 0 ∧ SegmentCoversWindow l a c (x - m) 0 ∧ ¬ SegmentCoversWindow l a c x k) := by
    intro m
    induction m with
    | zero =>
      intro _
      by_cases h : ∀ b ∈ ψ, SegmentCoversWindow l b c x 0 → SegmentCoversWindow l b c x k
      · left; exact ⟨0, Nat.zero_le _, by simpa using h⟩
      · right; push Not at h
        obtain ⟨a, ha, h1, h2⟩ := h
        exact ⟨a, ha, h1, by simpa using h1, h2⟩
    | succ m ih =>
      intro hm
      rcases ih (by omega) with h | ⟨a, ha, h0, hm', hk⟩
      · exact Or.inl h
      by_cases h : ∀ b ∈ ψ, SegmentCoversWindow l b c (x - (m + 1 : ℕ)) 0 → SegmentCoversWindow l b c x k
      · exact Or.inl ⟨m + 1, hm, h⟩
      push Not at h
      obtain ⟨b, hb, hb1, hbk⟩ := h
      by_cases ha1 : SegmentCoversWindow l a c (x - (m + 1 : ℕ)) 0
      · exact Or.inr ⟨a, ha, h0, ha1, hk⟩
      by_cases hb0 : SegmentCoversWindow l b c x 0
      · exact Or.inr ⟨b, hb, hb0, hb1, hbk⟩
      exact absurd (prec_of h0 hm' ha1 hb1 hb0) (hψ b hb a ha)
  rcases key k le_rfl with h | ⟨a, -, h0, hk, hn⟩
  · exact h
  · exact absurd (cov_of_ends h0 hk) hn

end PhiModuleTheory.N.SegmentWindowCover
end
section

namespace PhiModuleTheory.N.SegmentWindowCount
open SymmetricPowerDeduction SymmetricPowerDeduction.Loc PhiModuleTheory.N.SegmentWindowCover
open Classical

variable {l : SymmetricPowerDeduction.Loc}

noncomputable def windowCoverCount (φ : l.Par) (c : l.Irr) (x : ℝ) (k : ℕ) : ℕ :=
  (φ.map fun a => if SegmentCoversWindow l a c x k then 1 else 0).sum

theorem mem_sup {φ : l.Par} {a : l.Irr × ℝ} (ha : a ∈ φ) {i : ℕ} (hi : i < l.len a.1) :
    (l.cu a.1, segmentTopExponent l a - i) ∈ sup φ := by
  unfold sup
  refine Multiset.mem_bind.2 ⟨a, ha, Multiset.mem_map.2 ⟨i, Multiset.mem_range.2 hi, ?_⟩⟩
  unfold segmentTopExponent; congr 1; ring

theorem count_pts (a : l.Irr × ℝ) (c : l.Irr) (y : ℝ) :
    ((Multiset.range (l.len a.1)).map fun j : ℕ =>
      (l.cu a.1, a.2 + (((l.len a.1 : ℝ) - 1) / 2 - j))).count (c, y) =
      if SegmentCoversWindow l a c y 0 then 1 else 0 := by
  have hnd : ((Multiset.range (l.len a.1)).map fun j : ℕ =>
      (l.cu a.1, a.2 + (((l.len a.1 : ℝ) - 1) / 2 - j))).Nodup := by
    refine (Multiset.nodup_range _).map ?_
    intro i j hij
    simp only [Prod.mk.injEq] at hij
    have : (i : ℝ) = j := by linarith [hij.2]
    exact_mod_cast this
  have hmem : (c, y) ∈ ((Multiset.range (l.len a.1)).map fun j : ℕ =>
      (l.cu a.1, a.2 + (((l.len a.1 : ℝ) - 1) / 2 - j))) ↔ SegmentCoversWindow l a c y 0 := by
    constructor
    · intro h
      obtain ⟨i, hi, hp⟩ := Multiset.mem_map.1 h
      simp only [Prod.mk.injEq] at hp
      obtain ⟨h1, h2⟩ := hp
      exact ⟨h1, i, by simpa using Multiset.mem_range.1 hi, by rw [← h2]; unfold segmentTopExponent; ring⟩
    · rintro ⟨h1, i, hi, h2⟩
      refine Multiset.mem_map.2 ⟨i, Multiset.mem_range.2 (by omega), ?_⟩
      rw [h1, h2]; simp only [segmentTopExponent]; congr 1; ring
  rw [Multiset.count_eq_of_nodup hnd]
  by_cases h : SegmentCoversWindow l a c y 0 <;> simp [hmem, h]

theorem count_sup (φ : l.Par) (c : l.Irr) (y : ℝ) : (sup φ).count (c, y) = windowCoverCount φ c y 0 := by
  unfold sup windowCoverCount
  rw [Multiset.count_bind]
  congr 1
  exact Multiset.map_congr rfl fun a _ => count_pts a c y

theorem seg_sum (a : l.Irr × ℝ) (k : ℕ) (T : Finset (l.Irr × ℝ))
    (hT : ∀ i < l.len a.1, (l.cu a.1, segmentTopExponent l a - i) ∈ T) :
    ∑ p ∈ T, l.dim p.1 * (if SegmentCoversWindow l a p.1 p.2 k then 1 else 0) =
      l.dim (l.cu a.1) * (l.len a.1 - k) := by
  have hST : (Finset.range (l.len a.1 - k)).image (fun i : ℕ => (l.cu a.1, segmentTopExponent l a - i)) ⊆ T := by
    intro p hp
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hp
    exact hT i (by have := Finset.mem_range.1 hi; omega)
  rw [← Finset.sum_subset hST]
  · rw [Finset.sum_image]
    · rw [Finset.sum_congr rfl (g := fun _ => l.dim (l.cu a.1))]
      · rw [Finset.sum_const, Finset.card_range, smul_eq_mul, mul_comm]
      · intro i hi
        have hi' := Finset.mem_range.1 hi
        show l.dim (l.cu a.1) * (if SegmentCoversWindow l a (l.cu a.1) (segmentTopExponent l a - i) k then 1 else 0) = _
        rw [if_pos (show SegmentCoversWindow l a (l.cu a.1) (segmentTopExponent l a - i) k from ⟨rfl, i, by omega, rfl⟩), mul_one]
    · intro i _ j _ hij
      simp only [Prod.mk.injEq] at hij
      have : (i : ℝ) = j := by linarith [hij.2]
      exact_mod_cast this
  · intro p _ hpS
    rw [if_neg, mul_zero]
    rintro ⟨h1, i, hi, h2⟩
    exact hpS (Finset.mem_image.2 ⟨i, Finset.mem_range.2 (by omega), by rw [h1, ← h2]⟩)

theorem rk_eq (k : ℕ) (φ : l.Par) (T : Finset (l.Irr × ℝ))
    (hT : ∀ a ∈ φ, ∀ i < l.len a.1, (l.cu a.1, segmentTopExponent l a - i) ∈ T) :
    rkP l k φ = ∑ p ∈ T, l.dim p.1 * windowCoverCount φ p.1 p.2 k := by
  induction φ using Multiset.induction_on with
  | empty => simp [rkP, windowCoverCount]
  | cons a s ih =>
    have h1 := ih fun b hb => hT b (Multiset.mem_cons_of_mem hb)
    have h2 := seg_sum a k T (hT a (Multiset.mem_cons.2 (Or.inl rfl)))
    simp only [rkP, windowCoverCount, Multiset.map_cons, Multiset.sum_cons, mul_add,
      Finset.sum_add_distrib] at h1 h2 ⊢
    rw [h1, h2]

theorem windowCoverCount_le_point (φ : l.Par) (c : l.Irr) (x : ℝ) {k j : ℕ} (hj : j ≤ k) :
    windowCoverCount φ c x k ≤ windowCoverCount φ c (x - j) 0 := by
  unfold windowCoverCount
  refine Multiset.sum_map_le_sum_map _ _ fun a _ => ?_
  by_cases h : SegmentCoversWindow l a c x k
  · rw [if_pos h, if_pos (cov_mono hj h)]
  · rw [if_neg h]; exact Nat.zero_le _

theorem windowCoverCount_eq_point_of (ψ : l.Par) (c : l.Irr) (x : ℝ) {k j : ℕ} (hj : j ≤ k)
    (h : ∀ b ∈ ψ, SegmentCoversWindow l b c (x - j) 0 → SegmentCoversWindow l b c x k) :
    windowCoverCount ψ c x k = windowCoverCount ψ c (x - j) 0 := by
  unfold windowCoverCount
  congr 1
  refine Multiset.map_congr rfl fun b hb => ?_
  by_cases h1 : SegmentCoversWindow l b c x k
  · rw [if_pos h1, if_pos (cov_mono hj h1)]
  · rw [if_neg h1, if_neg (fun h2 => h1 (h b hb h2))]

theorem windowCoverCount_le_of_unlinked (φ ψ : l.Par) (hs : sup φ = sup ψ) (hψ : Unlinked ψ) (c : l.Irr) (x : ℝ)
    (k : ℕ) : windowCoverCount φ c x k ≤ windowCoverCount ψ c x k := by
  obtain ⟨j, hj, h⟩ := exists_pt ψ hψ c x k
  rw [windowCoverCount_eq_point_of ψ c x hj h, ← count_sup, ← hs, count_sup]
  exact windowCoverCount_le_point φ c x hj

end PhiModuleTheory.N.SegmentWindowCount
end
section

namespace PhiModuleTheory.N.SegmentCountInjectivity
open SymmetricPowerDeduction SymmetricPowerDeduction.Loc PhiModuleTheory.N.SegmentWindowCover PhiModuleTheory.N.SegmentWindowCount
open Classical

variable {l : SymmetricPowerDeduction.Loc}

noncomputable def topCount (φ : l.Par) (c : l.Irr) (x : ℝ) (k : ℕ) : ℕ :=
  (φ.map fun a => if l.cu a.1 = c ∧ segmentTopExponent l a = x ∧ k < l.len a.1 then 1 else 0).sum

noncomputable def segCount (φ : l.Par) (c : l.Irr) (x : ℝ) (n : ℕ) : ℕ :=
  (φ.map fun a => if l.cu a.1 = c ∧ segmentTopExponent l a = x ∧ l.len a.1 = n then 1 else 0).sum

noncomputable def keyS (l : SymmetricPowerDeduction.Loc) (a : l.Irr × ℝ) : l.Irr × ℝ × ℕ :=
  (l.cu a.1, segmentTopExponent l a, l.len a.1)

theorem ite_split {P Q R : Prop} [Decidable P] [Decidable Q] [Decidable R] (h : Q ↔ P ∨ R) (hPR : ¬ (P ∧ R)) :
    (if Q then 1 else 0 : ℕ) = (if P then 1 else 0) + (if R then 1 else 0) := by
  by_cases hp : P
  · have hq : Q := h.2 (Or.inl hp)
    have hr : ¬ R := fun hr => hPR ⟨hp, hr⟩
    rw [if_pos hq, if_pos hp, if_neg hr]
  · by_cases hr : R
    · rw [if_pos (h.2 (Or.inr hr)), if_neg hp, if_pos hr]
    · rw [if_neg (fun hq => (h.1 hq).elim hp hr), if_neg hp, if_neg hr]

theorem cov_iff (a : l.Irr × ℝ) (c : l.Irr) (x : ℝ) (k : ℕ) :
    SegmentCoversWindow l a c x k ↔ (l.cu a.1 = c ∧ segmentTopExponent l a = x ∧ k < l.len a.1) ∨ SegmentCoversWindow l a c (x + 1) (k + 1) := by
  constructor
  · rintro ⟨hc, i, hi, hx⟩
    cases i with
    | zero => exact Or.inl ⟨hc, by rw [hx]; simp, by omega⟩
    | succ i => exact Or.inr ⟨hc, i, by omega, by rw [hx]; push_cast; ring⟩
  · rintro (⟨hc, ht, hk⟩ | ⟨hc, i, hi, hx⟩)
    · exact ⟨hc, 0, by omega, by simp [ht]⟩
    · exact ⟨hc, i + 1, by omega, by push_cast; linarith⟩

theorem cov_disj (a : l.Irr × ℝ) (c : l.Irr) (x : ℝ) (k : ℕ) :
    ¬ ((l.cu a.1 = c ∧ segmentTopExponent l a = x ∧ k < l.len a.1) ∧ SegmentCoversWindow l a c (x + 1) (k + 1)) := by
  rintro ⟨⟨-, ht, -⟩, -, i, -, hx⟩
  have : (0 : ℝ) ≤ i := Nat.cast_nonneg i
  linarith

theorem windowCoverCount_eq_topCount_add (φ : l.Par) (c : l.Irr) (x : ℝ) (k : ℕ) :
    windowCoverCount φ c x k = topCount φ c x k + windowCoverCount φ c (x + 1) (k + 1) := by
  unfold windowCoverCount topCount
  rw [← Multiset.sum_map_add]
  congr 1
  exact Multiset.map_congr rfl fun a _ => ite_split (cov_iff a c x k) (cov_disj a c x k)

theorem top_split (φ : l.Par) (c : l.Irr) (x : ℝ) (k : ℕ) :
    topCount φ c x k = segCount φ c x (k + 1) + topCount φ c x (k + 1) := by
  unfold segCount topCount
  rw [← Multiset.sum_map_add]
  congr 1
  refine Multiset.map_congr rfl fun a _ => ite_split ?_ ?_
  · constructor
    · rintro ⟨h1, h2, h3⟩
      by_cases h : l.len a.1 = k + 1
      · exact Or.inl ⟨h1, h2, h⟩
      · exact Or.inr ⟨h1, h2, by omega⟩
    · rintro (⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩)
      · exact ⟨h1, h2, by omega⟩
      · exact ⟨h1, h2, by omega⟩
  · rintro ⟨⟨-, -, h1⟩, -, -, h2⟩
    omega

theorem seg_zero (hL : l.Laws) (φ : l.Par) (c : l.Irr) (x : ℝ) : segCount φ c x 0 = 0 := by
  unfold segCount
  refine Multiset.sum_eq_zero fun n hn => ?_
  obtain ⟨a, -, rfl⟩ := Multiset.mem_map.1 hn
  rw [if_neg]
  rintro ⟨-, -, h⟩
  have := hL.len_pos a.1
  omega

theorem count_key (φ : l.Par) (c : l.Irr) (x : ℝ) (n : ℕ) :
    (φ.map (keyS l)).count (c, x, n) = segCount φ c x n := by
  induction φ using Multiset.induction_on with
  | empty => simp [segCount]
  | cons a s ih =>
    rw [Multiset.map_cons, Multiset.count_cons, ih]
    simp only [segCount, Multiset.map_cons, Multiset.sum_cons]
    rw [add_comm]
    congr 1
    by_cases h : l.cu a.1 = c ∧ segmentTopExponent l a = x ∧ l.len a.1 = n
    · obtain ⟨h1, h2, h3⟩ := h
      subst h1 h2 h3
      simp [keyS]
    · rw [if_neg h, if_neg]
      intro he
      apply h
      simp only [keyS, Prod.mk.injEq] at he
      exact ⟨he.1.symm, he.2.1.symm, he.2.2.symm⟩

theorem key_inj (hS : SegInj l) : Function.Injective (keyS l) := by
  intro a b h
  simp only [keyS, Prod.mk.injEq] at h
  obtain ⟨h1, h2, h3⟩ := h
  have e1 : a.1 = b.1 := hS a.1 b.1 h1 h3
  unfold segmentTopExponent at h2
  have e3 : (l.len a.1 : ℝ) = l.len b.1 := by exact_mod_cast h3
  exact Prod.ext e1 (by linarith)

end PhiModuleTheory.N.SegmentCountInjectivity
end
section

namespace PhiModuleTheory.N.MultisegmentWindowDetermination
open SymmetricPowerDeduction SymmetricPowerDeduction.Loc PhiModuleTheory.N.SegmentWindowCover PhiModuleTheory.N.SegmentWindowCount PhiModuleTheory.N.SegmentCountInjectivity
open Classical

variable {l : SymmetricPowerDeduction.Loc}

theorem exists_cu_eq_of_mem_sup {φ : l.Par} {p : l.Irr × ℝ} (hp : p ∈ sup φ) : ∃ a ∈ φ, l.cu a.1 = p.1 := by
  unfold sup at hp
  obtain ⟨a, ha, hm⟩ := Multiset.mem_bind.1 hp
  obtain ⟨j, -, rfl⟩ := Multiset.mem_map.1 hm
  exact ⟨a, ha, rfl⟩

theorem mem_sup_of_cov {χ : l.Par} {a : l.Irr × ℝ} (ha : a ∈ χ) {c : l.Irr} {x : ℝ} {k : ℕ}
    (h : SegmentCoversWindow l a c x k) : (c, x) ∈ sup χ := by
  obtain ⟨hc, i, hi, hx⟩ := h
  have := mem_sup ha (i := i) (by omega)
  rwa [hc, ← hx] at this

theorem windowCoverCount_eq_zero {χ : l.Par} {c : l.Irr} {x : ℝ} (k : ℕ) (hp : (c, x) ∉ sup χ) :
    windowCoverCount χ c x k = 0 := by
  unfold windowCoverCount
  refine Multiset.sum_eq_zero fun n hn => ?_
  obtain ⟨a, ha, rfl⟩ := Multiset.mem_map.1 hn
  rw [if_neg]
  exact fun h => hp (mem_sup_of_cov ha h)

theorem eq_of_windowCoverCount_eq (hL : l.Laws) (hS : SegInj l) (φ ψ : l.Par)
    (hW : ∀ c x k, windowCoverCount φ c x k = windowCoverCount ψ c x k) : φ = ψ := by
  have hT : ∀ c x k, topCount φ c x k = topCount ψ c x k := by
    intro c x k
    have h1 := windowCoverCount_eq_topCount_add φ c x k
    have h2 := windowCoverCount_eq_topCount_add ψ c x k
    rw [hW, hW c (x + 1)] at h1
    omega
  have hE : ∀ c x n, segCount φ c x n = segCount ψ c x n := by
    intro c x n
    cases n with
    | zero => rw [seg_zero hL, seg_zero hL]
    | succ n =>
      have h1 := top_split φ c x n
      have h2 := top_split ψ c x n
      rw [hT, hT c x (n + 1)] at h1
      omega
  apply Multiset.map_injective (key_inj hS)
  ext ⟨c, x, n⟩
  rw [count_key, count_key, hE]

theorem componentEigenvectors_holds : PhiModuleTheory.N.MonodromyRankComparison := by
  intro l φ ψ hL hS hd hs hψ
  have hTφ : ∀ a ∈ φ, ∀ i < l.len a.1, (l.cu a.1, segmentTopExponent l a - i) ∈ (sup ψ).toFinset :=
    fun a ha i hi => Multiset.mem_toFinset.2 (hs ▸ mem_sup ha hi)
  have hTψ : ∀ a ∈ ψ, ∀ i < l.len a.1, (l.cu a.1, segmentTopExponent l a - i) ∈ (sup ψ).toFinset :=
    fun a ha i hi => Multiset.mem_toFinset.2 (mem_sup ha hi)
  have hle : ∀ k, ∀ p ∈ (sup ψ).toFinset,
      l.dim p.1 * windowCoverCount φ p.1 p.2 k ≤ l.dim p.1 * windowCoverCount ψ p.1 p.2 k :=
    fun k p _ => Nat.mul_le_mul_left _ (windowCoverCount_le_of_unlinked φ ψ hs hψ p.1 p.2 k)
  refine ⟨fun k => ?_, fun hk => ?_⟩
  · rw [rk_eq k φ _ hTφ, rk_eq k ψ _ hTψ]
    exact Finset.sum_le_sum (hle k)
  · apply eq_of_windowCoverCount_eq hL hS
    intro c x k
    by_cases hp : (c, x) ∈ sup ψ
    · have hsum := hk k
      rw [rk_eq k φ _ hTφ, rk_eq k ψ _ hTψ] at hsum
      have h := (Finset.sum_eq_sum_iff_of_le (hle k)).1 hsum (c, x) (Multiset.mem_toFinset.2 hp)
      obtain ⟨a, -, hc⟩ := exists_cu_eq_of_mem_sup hp
      have hpos : 0 < l.dim c := by
        have := hd a.1
        rwa [hc] at this
      exact Nat.eq_of_mul_eq_mul_left hpos h
    · rw [windowCoverCount_eq_zero k hp, windowCoverCount_eq_zero k (hs ▸ hp)]

end PhiModuleTheory.N.MultisegmentWindowDetermination

namespace PhiModuleTheory.N

theorem l10 : PhiModuleTheory.N.MonodromyRankComparison := PhiModuleTheory.N.MultisegmentWindowDetermination.componentEigenvectors_holds

end PhiModuleTheory.N
end
section

open Module LinearMap Matrix

namespace PhiModuleTheory.N.BaseChangeFinrank
section
variable {E E' : Type} [Field E] [Field E'] {n : ℕ} (ι : E ≃+* E')

def vmap : (Fin n → E) ≃+ (Fin n → E') := AddEquiv.piCongrRight fun _ => ι.toAddEquiv

theorem vmap_eq_comp (v : Fin n → E) : vmap ι v = fun i => ι (v i) := rfl

theorem vectorMap_mulVec (A : Matrix (Fin n) (Fin n) E) (v : Fin n → E) :
    vmap ι (A *ᵥ v) = A.map ι *ᵥ vmap ι v := by
  funext i
  simp [vmap_eq_comp, Matrix.mulVec, dotProduct, map_sum, map_mul]

theorem mem_iff (A : Matrix (Fin n) (Fin n) E) (v : Fin n → E) :
    v ∈ range A.mulVecLin ↔ vmap ι v ∈ range (A.map ι).mulVecLin := by
  constructor
  · rintro ⟨u, rfl⟩
    exact ⟨vmap ι u, by simp [vectorMap_mulVec]⟩
  · rintro ⟨w, hw⟩
    refine ⟨(vmap ι).symm w, (vmap ι).injective ?_⟩
    simp only [Matrix.mulVecLin_apply] at hw ⊢
    rw [vectorMap_mulVec, AddEquiv.apply_symm_apply, hw]

def rmap (A : Matrix (Fin n) (Fin n) E) : range A.mulVecLin ≃+ range (A.map ι).mulVecLin :=
  { Equiv.subtypeEquiv (vmap ι).toEquiv (mem_iff ι A) with
    map_add' := fun a b => Subtype.ext (by simp) }

theorem finrank_map (A : Matrix (Fin n) (Fin n) E) :
    finrank E' (range (A.map ι).mulVecLin) = finrank E (range A.mulVecLin) := by
  have := rank_eq_of_equiv_equiv ι (rmap ι A) ι.bijective fun c m => Subtype.ext (by
    funext i; simp [rmap, vmap_eq_comp])
  simp only [Module.finrank, this]
end
end PhiModuleTheory.N.BaseChangeFinrank
end
section

open Module LinearMap Finset
set_option linter.unusedSectionVars false

namespace PhiModuleTheory.N.NilpotentPowerRank
section
variable {E V : Type} [Field E] [AddCommGroup V] [Module E V] [FiniteDimensional E V] (f : V →ₗ[E] V)

def kk (j : ℕ) : Submodule E V := ker f ⊓ range (f ^ j)

theorem map_range_pow (j : ℕ) : (range (f ^ j)).map f = range (f ^ (j + 1)) := by
  rw [← LinearMap.range_comp, pow_succ', Module.End.mul_eq_comp]

theorem dim_step (j : ℕ) :
    finrank E (kk f j) + finrank E (range (f ^ (j + 1))) = finrank E (range (f ^ j)) := by
  have h := (f.domRestrict (range (f ^ j))).finrank_range_add_finrank_ker
  rw [LinearMap.range_domRestrict, map_range_pow, LinearMap.ker_domRestrict] at h
  have e1 : finrank E ((ker f).comap (range (f ^ j)).subtype) = finrank E (kk f j) := by
    rw [LinearEquiv.finrank_eq (Submodule.equivMapOfInjective _ (range (f ^ j)).injective_subtype _),
      Submodule.map_comap_subtype, kk, inf_comm]
  omega
end
end PhiModuleTheory.N.NilpotentPowerRank

namespace PhiModuleTheory.N.NilpotentPowerRank
theorem telescoping_sum_difference_mul (r d : ℕ → ℕ) (h : ∀ j, d j + r (j + 1) = r j) (k M : ℕ) :
    (∑ j ∈ range M, ((d j : ℤ) - d (j + 1)) * ((j + 1 - k : ℕ) : ℤ)) =
      r k - r (max k M) - d M * ((M - k : ℕ) : ℤ) := by
  induction M with
  | zero => simp
  | succ M ih =>
    rw [sum_range_succ, ih]
    by_cases hk : k ≤ M
    · obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le hk
      rw [max_eq_right (by omega), max_eq_right (by omega), show k + t + 1 - k = t + 1 by omega,
        show k + t - k = t by omega]
      have := h (k + t)
      have e : (r (k + t) : ℤ) = d (k + t) + r (k + t + 1) := by exact_mod_cast this.symm
      push_cast
      rw [e]; ring
    · rw [max_eq_left (by omega), max_eq_left (by omega), show M + 1 - k = 0 by omega,
        show M - k = 0 by omega]
      simp

theorem eq_sum_telescoping_nat (r d : ℕ → ℕ) (h : ∀ j, d j + r (j + 1) = r j) (hd : ∀ j, d (j + 1) ≤ d j) (M : ℕ)
    (hM : ∀ j, M ≤ j → r j = 0) (hdM : d M = 0) (k : ℕ) :
    r k = ∑ j ∈ range M, (d j - d (j + 1)) * (j + 1 - k) := by
  have t := telescoping_sum_difference_mul r d h k M
  rw [hdM] at t
  zify [hd]
  rw [t]
  rcases le_total k M with hk | hk
  · rw [max_eq_right hk, hM M le_rfl]; simp
  · rw [max_eq_left hk, hM k hk]; simp

section
variable {E V : Type} [Field E] [AddCommGroup V] [Module E V] [FiniteDimensional E V] (f : V →ₗ[E] V)

theorem kk_succ_le (j : ℕ) : kk f (j + 1) ≤ kk f j := by
  refine inf_le_inf_left _ ?_
  rw [pow_succ, Module.End.mul_eq_comp, LinearMap.range_comp]
  exact LinearMap.map_le_range

theorem rank_pow {M : ℕ} (hM : f ^ M = 0) (k : ℕ) :
    finrank E (range (f ^ k)) =
      ∑ j ∈ range M, (finrank E (kk f j) - finrank E (kk f (j + 1))) * (j + 1 - k) := by
  have hz : ∀ j, M ≤ j → f ^ j = 0 := fun j hj => pow_eq_zero_of_le hj hM
  refine eq_sum_telescoping_nat (fun j => finrank E (range (f ^ j))) (fun j => finrank E (kk f j)) (dim_step f)
    (fun j => Submodule.finrank_mono (kk_succ_le f j)) M (fun j hj => by simp [hz j hj]) ?_ k
  have : kk f M = ⊥ := by simp [kk, hM]
  simp [this]
end
end PhiModuleTheory.N.NilpotentPowerRank
end
section

open scoped Classical
open Module LinearMap Finset CharactersWithLocalConditions WeilDeligneTheory WeilDeligneTheory.P

namespace PhiModuleTheory.N.WeilDeligneParameterRank
noncomputable section
variable {x : Pt} {n : ℕ}

def constituentDimensionSum (θ : G → ℂ) : ℕ := ((dec x.k x.P θ).map fun c => ⌊(c.1.1 1).re⌋₊).sum

theorem constituentDimensionSum_eq {m : ℕ} {θ : G → ℂ} {b : Prop} (h : IsSmoothCharacterBounded b x.k x.P m θ) (j : ℕ) :
    constituentDimensionSum (x := x) θ = m := by
  have h1 := Z_dec weil x h j 0 1 1
  have h2 := Z_dim weil x ((dec x.k x.P θ).map fun c => ((c.1, j), c.2 + 0))
  replace h1 := h2.trans h1
  rw [h.one] at h1
  simp only [Complex.ofReal_zero, nrm_zero, Pi.one_apply, mul_one, symPowTrace_one] at h1
  have h3 : SymmetricPowerDeduction.Loc.parameterDim (l := locOf x) ((dec x.k x.P θ).map fun c => ((c.1, j), c.2 + 0)) =
      constituentDimensionSum (x := x) θ * (j + 1) := by
    rw [SymmetricPowerDeduction.Loc.parameterDim, Multiset.map_map, constituentDimensionSum, ← Multiset.sum_map_mul_right]
    rfl
  rw [h3] at h1
  have h4 : ((constituentDimensionSum (x := x) θ * (j + 1) : ℕ) : ℂ) = ((m * (j + 1) : ℕ) : ℂ) := by
    push_cast at h1 ⊢; exact h1
  have h5 := Nat.cast_injective h4
  exact Nat.eq_of_mul_eq_mul_right (Nat.succ_pos j) h5
end
end PhiModuleTheory.N.WeilDeligneParameterRank

namespace PhiModuleTheory.N.WeilDeligneParameterRank
noncomputable section
variable {x : Pt} {n : ℕ}

theorem sum_map_finset_sum_multiset {α : Type} (h : α → ℕ) (s : Finset ℕ) (M : ℕ → Multiset α) :
    ((∑ j ∈ s, M j).map h).sum = ∑ j ∈ s, ((M j).map h).sum := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, Multiset.map_add, Multiset.sum_add, ih]

theorem prim_one (V : WeilDeligneRep₂ x.k x.P ℂ n) (j : ℕ) :
    V.prim j 1 = (finrank ℂ (NilpotentPowerRank.kk (L V.N) j) : ℂ) - finrank ℂ (NilpotentPowerRank.kk (L V.N) (j + 1)) := by
  have := prim_eq V j 1
  simp only [OneMemClass.coe_one] at this
  rw [this, pr, map_one, show L (1 : Mat n ℂ) = 1 from Matrix.mulVecLin_one, EquivariantJordanDecomposition.traceOn_one, EquivariantJordanDecomposition.traceOn_one]
  rfl

theorem dsum_prim_weilDeligne (V : WeilDeligneRep₂ x.k x.P ℂ n) (j : ℕ) :
    constituentDimensionSum (x := x) (V.prim j) = finrank ℂ (NilpotentPowerRank.kk (L V.N) j) - finrank ℂ (NilpotentPowerRank.kk (L V.N) (j + 1)) := by
  obtain ⟨m, hm⟩ := isSmoothCharacterBounded_prim V j
  rw [constituentDimensionSum_eq hm j]
  have h1 := hm.one
  rw [prim_one] at h1
  have h2 := Submodule.finrank_mono (NilpotentPowerRank.kk_succ_le (L V.N) j)
  have h3 : ((finrank ℂ (NilpotentPowerRank.kk (L V.N) j) - finrank ℂ (NilpotentPowerRank.kk (L V.N) (j + 1)) : ℕ) : ℂ) = m := by
    push_cast [h2]; exact h1
  exact_mod_cast h3.symm

theorem rk_par (V : WeilDeligneRep₂ x.k x.P ℂ n) (k : ℕ) :
    rkP (locOf x) k V.par = finrank ℂ (range (V.N ^ k).mulVecLin) := by
  have e : finrank ℂ (range (V.N ^ k).mulVecLin) = finrank ℂ (range (L V.N ^ k)) := by rw [← L_pow]
  rw [e, NilpotentPowerRank.rank_pow (L V.N) (N_pow V) k]
  unfold rkP WeilDeligneRep₂.par
  refine (sum_map_finset_sum_multiset _ _ _).trans ?_
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← dsum_prim_weilDeligne, constituentDimensionSum, ← Multiset.sum_map_mul_right]
  refine congrArg Multiset.sum ((Multiset.map_map
    (fun a : (locOf x).Irr × ℝ => (locOf x).dim ((locOf x).cu a.1) * ((locOf x).len a.1 - k))
    (fun c : BoundedIrreducibleWeilCharacter x.k x.P × ℝ => (((c.1, j) : (locOf x).Irr), c.2 - (j : ℝ) / 2)) _).trans
    (Multiset.map_congr rfl fun c _ => ?_))
  show ⌊(c.1.1 1).re⌋₊ * (0 + 1) * (j + 1 - k) = _
  rw [zero_add, mul_one]
end
end PhiModuleTheory.N.WeilDeligneParameterRank
end
section

open Module LinearMap CharactersWithLocalConditions AutomorphyLiftingStatement WeilDeligneTheory

namespace PhiModuleTheory.N.WeilDeligneRankBaseChange
noncomputable section

theorem rank_map {E : Type} [Field E] {x : Pt} {n : ℕ} (ι : E ≃+* ℂ) (V : WeilDeligneRep₂ x.k x.P E n) (k : ℕ) :
    finrank ℂ (range ((V.map ι.toRingHom).N ^ k).mulVecLin) = finrank E (range (V.N ^ k).mulVecLin) := by
  have e : (V.map ι.toRingHom).N ^ k = (V.N ^ k).map ι := by
    show (RingHom.mapMatrix ι.toRingHom V.N) ^ k = RingHom.mapMatrix ι.toRingHom (V.N ^ k)
    rw [map_pow]
  rw [e, BaseChangeFinrank.finrank_map]

theorem rank_wd {l n : ℕ} [Fact l.Prime] (x : Pt) (ι : Ql l ≃+* ℂ) (r : G → Mat n (Ql l)) (k : ℕ) :
    finrank (Ql l) (range ((wd x.k x.P r).N ^ k).mulVecLin) = rkP (locOf x) k (wdPar x ι r) := by
  rw [wdPar, WeilDeligneParameterRank.rk_par, rank_map]
end
end PhiModuleTheory.N.WeilDeligneRankBaseChange

namespace PhiModuleTheory.N
theorem rk (l n : ℕ) [Fact l.Prime] : MonodromyRankFromParameter l n := fun x ι r k _ => WeilDeligneRankBaseChange.rank_wd x ι r k
end PhiModuleTheory.N
end
section

open Module LinearMap Finset Matrix

namespace PhiModuleTheory.N.NilpotentExponentialRank₂
section ring
variable {A : Type} [Ring A] [Module ℚ A]

noncomputable def exponentialTailSum (a : A) (J : ℕ) : A := ∑ i ∈ range J, ((i + 2).factorial : ℚ)⁻¹ • a ^ i

theorem exp_sub_one {a : A} {J : ℕ} (h : a ^ J = 0) :
    IsNilpotent.exp a - 1 = a * (1 + a * exponentialTailSum a J) := by
  have h2 : a ^ (J + 2) = 0 := by rw [pow_add, h, zero_mul]
  rw [IsNilpotent.exp_eq_sum h2, Finset.sum_range_succ', Finset.sum_range_succ', exponentialTailSum,
    Finset.mul_sum, mul_add, mul_one, Finset.mul_sum]
  simp only [pow_zero, Nat.factorial_zero, Nat.cast_one, inv_one, one_smul, zero_add, pow_one,
    Nat.factorial_one]
  have e : ∀ i ∈ range J, ((i + 1 + 1).factorial : ℚ)⁻¹ • a ^ (i + 1 + 1) =
      a * (a * (((i + 2).factorial : ℚ)⁻¹ • a ^ i)) := fun i _ => by
    rw [mul_smul_comm, mul_smul_comm, ← mul_assoc, ← pow_two, ← pow_add, add_comm 2 i]
  rw [Finset.sum_congr rfl e]
  abel

theorem tail_comm (a : A) (J : ℕ) : Commute a (exponentialTailSum a J) :=
  Commute.sum_right _ _ _ fun i _ => (Commute.pow_right (Commute.refl a) i).smul_right _

theorem tail_unit {a : A} {J : ℕ} (h : a ^ J = 0) : IsUnit (1 + a * exponentialTailSum a J) := by
  refine IsNilpotent.isUnit_one_add ⟨J, ?_⟩
  rw [(tail_comm a J).mul_pow, h, zero_mul]
end ring

section mat
variable {E : Type} [Field E] {n : ℕ}

theorem rank_mul_unit (B U : Matrix (Fin n) (Fin n) E) (hU : IsUnit U) (hc : Commute B U) (k : ℕ) :
    finrank E (range ((B * U) ^ k).mulVecLin) = finrank E (range (B ^ k).mulVecLin) := by
  rw [hc.mul_pow, Matrix.mulVecLin_mul, LinearMap.range_comp_of_range_eq_top]
  rw [LinearMap.range_eq_top]
  intro v
  obtain ⟨u, hu⟩ := hU.pow k
  refine ⟨(u⁻¹ : (Matrix (Fin n) (Fin n) E)ˣ).val *ᵥ v, ?_⟩
  rw [Matrix.mulVecLin_apply, Matrix.mulVec_mulVec, ← hu, Units.mul_inv, Matrix.one_mulVec]

theorem rank_smul (B : Matrix (Fin n) (Fin n) E) {c : E} (hc : c ≠ 0) (k : ℕ) :
    finrank E (range ((c • B) ^ k).mulVecLin) = finrank E (range (B ^ k).mulVecLin) := by
  have e : (c ^ k • B ^ k).mulVecLin = c ^ k • (B ^ k).mulVecLin :=
    LinearMap.ext fun v => by simp
  rw [smul_pow, e, LinearMap.range_smul _ _ (pow_ne_zero k hc)]

theorem rank_conj (B : Matrix (Fin n) (Fin n) E) (X : GL (Fin n) E) (k : ℕ) :
    finrank E (range ((X.val * B * X⁻¹.val) ^ k).mulVecLin) = finrank E (range (B ^ k).mulVecLin) := by
  have e : (X.val * B * X⁻¹.val) ^ k = X.val * B ^ k * X⁻¹.val := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ, ih, pow_succ]
      simp only [mul_assoc, Units.inv_mul_cancel_left]
  have hsurj : LinearMap.range (X⁻¹.val).mulVecLin = ⊤ := by
    rw [LinearMap.range_eq_top]
    intro v
    exact ⟨X.val *ᵥ v, by rw [Matrix.mulVecLin_apply, Matrix.mulVec_mulVec, Units.inv_mul, Matrix.one_mulVec]⟩
  have hinj : Function.Injective (X.val).mulVecLin := fun v w h => by
    have := congrArg (fun u => X⁻¹.val *ᵥ u) h
    simpa [Matrix.mulVec_mulVec] using this
  rw [e, Matrix.mulVecLin_mul, LinearMap.range_comp_of_range_eq_top _ hsurj, Matrix.mulVecLin_mul,
    LinearMap.range_comp]
  exact (LinearEquiv.finrank_eq (Submodule.equivMapOfInjective _ hinj _)).symm
end mat
end PhiModuleTheory.N.NilpotentExponentialRank₂

namespace PhiModuleTheory.N.NilpotentExponentialRank₂
section exp
variable {E : Type} [Field E] [CharZero E] {n : ℕ}

theorem rank_exp (N : Matrix (Fin n) (Fin n) E) (hN : IsNilpotent N) {c : E} (hc : c ≠ 0) (k : ℕ) :
    finrank E (range ((IsNilpotent.exp (c • N) - 1) ^ k).mulVecLin) =
      finrank E (range (N ^ k).mulVecLin) := by
  obtain ⟨J, hJ⟩ := hN
  have h : (c • N) ^ J = 0 := by rw [smul_pow, hJ, smul_zero]
  rw [exp_sub_one h, rank_mul_unit _ _ (tail_unit h) ((Commute.one_right _).add_right
    ((Commute.refl _).mul_right (tail_comm _ _))), rank_smul _ hc]
end exp
end PhiModuleTheory.N.NilpotentExponentialRank₂
end
section

open CharactersWithLocalConditions AutomorphyLiftingStatement WeilDeligneTheory

namespace PhiModuleTheory.N.TameCharacterNonvanishing
variable {l : ℕ} [Fact l.Prime] {k : Fld} {P : Ideal Zb}

theorem t_pow {t : G → Ql l} (ht : IsTameInertiaHom k P t) {a : G} (ha : a ∈ LocalInertiaGroup k P) (m : ℕ) :
    t (a ^ m) = (m : Ql l) * t a := by
  induction m with
  | zero =>
    have h := ht.1 1 (LocalInertiaGroup k P).one_mem 1 (LocalInertiaGroup k P).one_mem
    rw [mul_one] at h
    simp only [pow_zero, Nat.cast_zero, zero_mul]
    have : t 1 + t 1 - t 1 = t 1 - t 1 := by rw [← h]
    simpa using this
  | succ m ih =>
    rw [pow_succ, ht.1 _ ((LocalInertiaGroup k P).pow_mem ha m) _ ha, ih]
    push_cast; ring

theorem exists_ne {t : G → Ql l} (ht : IsTameInertiaHom k P t) (H : Subgroup G) (hH : H.FiniteIndex) :
    ∃ σ ∈ LocalInertiaGroup k P, σ ∈ H ∧ t σ ≠ 0 := by
  obtain ⟨a, ha, hta⟩ := ht.2.2
  obtain ⟨m, hm, -, hmH⟩ := H.exists_pow_mem_of_index_ne_zero hH.index_ne_zero a
  refine ⟨a ^ m, (LocalInertiaGroup k P).pow_mem ha m, hmH, ?_⟩
  rw [t_pow ht ha]
  exact mul_ne_zero (Nat.cast_ne_zero.2 hm.ne') hta

theorem exists_mem_inertia_both_ne_zero {t t' : G → Ql l} (ht : IsTameInertiaHom k P t) (ht' : IsTameInertiaHom k P t') (H : Subgroup G)
    (hH : H.FiniteIndex) : ∃ σ ∈ LocalInertiaGroup k P, σ ∈ H ∧ t σ ≠ 0 ∧ t' σ ≠ 0 := by
  obtain ⟨a, ha, haH, h1⟩ := exists_ne ht H hH
  obtain ⟨b, hb, hbH, h2⟩ := exists_ne ht' H hH
  by_cases e1 : t' a = 0
  · by_cases e2 : t b = 0
    · refine ⟨a * b, (LocalInertiaGroup k P).mul_mem ha hb, H.mul_mem haH hbH, ?_, ?_⟩
      · rw [ht.1 a ha b hb, e2, add_zero]; exact h1
      · rw [ht'.1 a ha b hb, e1, zero_add]; exact h2
    · exact ⟨b, hb, hbH, e2, h2⟩
  · exact ⟨a, ha, haH, h1, e1⟩
end PhiModuleTheory.N.TameCharacterNonvanishing
end
section

open Module LinearMap CharactersWithLocalConditions AutomorphyLiftingStatement WeilDeligneTheory

namespace PhiModuleTheory.N.MonodromyExponentialRank
variable {l n : ℕ} [Fact l.Prime]

theorem exists_exp (x : Pt) (r : G → Mat n (Ql l)) (h : ∃ V, IsAttachedWeilDeligne x.k x.P r V) :
    ∃ (t : G → Ql l) (N : Fld), IsTameInertiaHom x.k x.P t ∧ FiniteDimensional ℚ N ∧ ∀ σ ∈ LocalInertiaGroup x.k x.P, σ ∈ Gal N →
      r σ = IsNilpotent.exp (t σ • (wd x.k x.P r).N) := by
  have := x.max
  obtain ⟨F, t, -, ht, hrep⟩ := Classical.epsilon_spec h
  obtain ⟨N, hN, hρ⟩ := (wd x.k x.P r).smooth
  refine ⟨t, N, ht, hN, fun σ hσ hσN => ?_⟩
  have hw : r σ = (wd x.k x.P r).ρ ⟨σ, localInertiaGroup_le_weilGroup hσ⟩ * IsNilpotent.exp (t σ • (wd x.k x.P r).N) :=
    hrep 0 σ hσ ⟨σ, localInertiaGroup_le_weilGroup hσ⟩ (by simp)
  rw [hρ ⟨σ, localInertiaGroup_le_weilGroup hσ⟩ hσ hσN, one_mul] at hw
  exact hw

theorem rank_eq (x : Pt) (r r' : G → Mat n (Ql l)) (U : Subgroup G) (X : GL (Fin n) (Ql l))
    (h : ∃ V, IsAttachedWeilDeligne x.k x.P r V) (h' : ∃ V, IsAttachedWeilDeligne x.k x.P r' V) (hU : IsOpen (U : Set G))
    (hrr : ∀ g ∈ U, g ∈ LocalInertiaGroup x.k x.P → r' g = X.val * r g * X⁻¹.val) (k : ℕ) :
    finrank (Ql l) (range ((wd x.k x.P r).N ^ k).mulVecLin) =
      finrank (Ql l) (range ((wd x.k x.P r').N ^ k).mulVecLin) := by
  obtain ⟨t, N, ht, hN, he⟩ := exists_exp x r h
  obtain ⟨t', N', ht', hN', he'⟩ := exists_exp x r' h'
  have := hN
  have := hN'
  have : U.FiniteIndex := by
    have := Subgroup.quotient_finite_of_isOpen U hU
    exact Subgroup.finiteIndex_of_finite_quotient
  have := finiteIndex_gal_of_finiteDimensional N
  have := finiteIndex_gal_of_finiteDimensional N'
  obtain ⟨σ, hσ, hσH, h1, h2⟩ := TameCharacterNonvanishing.exists_mem_inertia_both_ne_zero ht ht' (U ⊓ Gal N ⊓ Gal N') inferInstance
  have hc := hrr σ hσH.1.1 hσ
  rw [he σ hσ hσH.1.2, he' σ hσ hσH.2] at hc
  rw [← NilpotentExponentialRank₂.rank_exp _ (wd x.k x.P r).nil h1, ← NilpotentExponentialRank₂.rank_exp _ (wd x.k x.P r').nil h2, hc,
    show X.val * IsNilpotent.exp (t σ • (wd x.k x.P r).N) * X⁻¹.val - 1 =
      X.val * (IsNilpotent.exp (t σ • (wd x.k x.P r).N) - 1) * X⁻¹.val by
        rw [mul_sub, sub_mul, mul_one, Units.mul_inv], NilpotentExponentialRank₂.rank_conj]
end PhiModuleTheory.N.MonodromyExponentialRank

namespace PhiModuleTheory.N
theorem monEq (l n : ℕ) [Fact l.Prime] : MonEq l n := by
  intro x ι r r' U X h h' hU hrr k
  rw [← WeilDeligneRankBaseChange.rank_wd x ι r k, ← WeilDeligneRankBaseChange.rank_wd x ι r' k]
  exact MonodromyExponentialRank.rank_eq x r r' U X h h' hU hrr k
end PhiModuleTheory.N
end
section

open scoped Classical
open CharactersWithLocalConditions WeilDeligneTheory

namespace PhiModuleTheory.N.WeilDeligneIsoInvariance
noncomputable section
variable {x : Pt} {E : Type} [Field E] {n : ℕ}

def Good (V : WeilDeligneRep₂ x.k x.P E n) : Prop := ∃ T : Mat n E, T ≠ 0 ∧ T * V.N = V.N * T ∧
  ∀ w, T * V.ρ w = (GaloisComparison.qq x.k x.P : E) ^ deg x.k x.P w • (V.ρ w * T)

theorem kill_left {X T : Mat n E} (hX : IsNilpotent X) (hT : T ≠ 0) :
    ∃ p : ℕ, X ^ p * T ≠ 0 ∧ X ^ (p + 1) * T = 0 := by
  have ex : ∃ m, X ^ m * T = 0 := by obtain ⟨m, hm⟩ := hX; exact ⟨m, by simp [hm]⟩
  have h0 : Nat.find ex ≠ 0 := fun h => hT (by simpa [h] using Nat.find_spec ex)
  refine ⟨Nat.find ex - 1, Nat.find_min ex (by omega), ?_⟩
  rw [Nat.sub_add_cancel (Nat.pos_of_ne_zero h0)]; exact Nat.find_spec ex

theorem kill_right {X T : Mat n E} (hX : IsNilpotent X) (hT : T ≠ 0) :
    ∃ p : ℕ, T * X ^ p ≠ 0 ∧ T * X ^ (p + 1) = 0 := by
  have ex : ∃ m, T * X ^ m = 0 := by obtain ⟨m, hm⟩ := hX; exact ⟨m, by simp [hm]⟩
  have h0 : Nat.find ex ≠ 0 := fun h => hT (by simpa [h] using Nat.find_spec ex)
  refine ⟨Nat.find ex - 1, Nat.find_min ex (by omega), ?_⟩
  rw [Nat.sub_add_cancel (Nat.pos_of_ne_zero h0)]; exact Nat.find_spec ex

theorem sol_left {H : Type} {ρ : H → Mat n E} {N T Y : Mat n E} {c : H → E} (hY : Commute Y N)
    (hYρ : ∀ w, Commute Y (ρ w)) (h1 : T * N = N * T) (h2 : ∀ w, T * ρ w = c w • (ρ w * T)) :
    (Y * T) * N = N * (Y * T) ∧ ∀ w, (Y * T) * ρ w = c w • (ρ w * (Y * T)) := by
  refine ⟨by rw [mul_assoc, h1, ← mul_assoc, hY.eq, mul_assoc], fun w => ?_⟩
  rw [mul_assoc, h2, mul_smul_comm, ← mul_assoc, (hYρ w).eq, mul_assoc]

theorem sol_right {H : Type} {ρ : H → Mat n E} {N T Y : Mat n E} {c : H → E} (hY : Commute Y N)
    (hYρ : ∀ w, Commute Y (ρ w)) (h1 : T * N = N * T) (h2 : ∀ w, T * ρ w = c w • (ρ w * T)) :
    (T * Y) * N = N * (T * Y) ∧ ∀ w, (T * Y) * ρ w = c w • (ρ w * (T * Y)) := by
  refine ⟨by rw [mul_assoc, hY.eq, ← mul_assoc, h1, mul_assoc], fun w => ?_⟩
  rw [mul_assoc, (hYρ w).eq, ← mul_assoc, h2, smul_mul_assoc, mul_assoc]

theorem fix_left {u : GL (Fin n) E} {S : Mat n E} (h : u.val * S = S) (d : ℤ) : (u ^ d).val * S = S := by
  have hp : ∀ m : ℕ, (u ^ m).val * S = S := fun m => by
    induction m with
    | zero => simp
    | succ m ih => rw [pow_succ', Units.val_mul, mul_assoc, ih, h]
  rcases d with m | m
  · simpa using hp m
  · rw [zpow_negSucc]
    calc ((u ^ (m + 1))⁻¹).val * S = ((u ^ (m + 1))⁻¹).val * ((u ^ (m + 1)).val * S) := by rw [hp]
      _ = S := by rw [← mul_assoc, Units.inv_mul, one_mul]

theorem fix_right {u : GL (Fin n) E} {S : Mat n E} (h : S * u.val = S) (d : ℤ) : S * (u ^ d).val = S := by
  have hp : ∀ m : ℕ, S * (u ^ m).val = S := fun m => by
    induction m with
    | zero => simp
    | succ m ih => rw [pow_succ, Units.val_mul, ← mul_assoc, ih, h]
  rcases d with m | m
  · simpa using hp m
  · rw [zpow_negSucc]
    calc S * ((u ^ (m + 1))⁻¹).val = (S * (u ^ (m + 1)).val) * ((u ^ (m + 1))⁻¹).val := by rw [hp]
      _ = S := by rw [mul_assoc, Units.mul_inv, mul_one]

theorem good_tr {H : Type} (ρ ρ' : H → Mat n E) (N : Mat n E) (c : H → E) (d : H → ℤ) (u : GL (Fin n) E)
    (hu : IsNilpotent (u.val - 1)) (hρ : ∀ w, Commute u.val (ρ w)) (hN : Commute u.val N)
    (h' : ∀ w, ρ' w = ρ w * (u ^ d w).val)
    (h : ∃ T : Mat n E, T ≠ 0 ∧ T * N = N * T ∧ ∀ w, T * ρ w = c w • (ρ w * T)) :
    ∃ T : Mat n E, T ≠ 0 ∧ T * N = N * T ∧ ∀ w, T * ρ' w = c w • (ρ' w * T) := by
  obtain ⟨T, h0, h1, h2⟩ := h
  have cX : ∀ w, Commute (u.val - 1) (ρ w) := fun w => (hρ w).sub_left (Commute.one_left _)
  have cN : Commute (u.val - 1) N := hN.sub_left (Commute.one_left _)
  obtain ⟨p, p1, p2⟩ := kill_left hu h0
  obtain ⟨p', p3, p4⟩ := kill_right hu p1
  obtain ⟨a1, a2⟩ := sol_left (cN.pow_left p) (fun w => (cX w).pow_left p) h1 h2
  obtain ⟨b1, b2⟩ := sol_right (cN.pow_left p') (fun w => (cX w).pow_left p') a1 a2
  set S := (u.val - 1) ^ p * T * (u.val - 1) ^ p'
  have l1 : u.val * S = S := by
    have : (u.val - 1) * S = 0 := by
      simp only [S, ← mul_assoc, ← pow_succ']; rw [p2, zero_mul]
    rw [sub_mul, one_mul, sub_eq_zero] at this; exact this
  have r1 : S * u.val = S := by
    have : S * (u.val - 1) = 0 := by
      simp only [S, mul_assoc, ← pow_succ]; rw [← mul_assoc, p4]
    rw [mul_sub, mul_one, sub_eq_zero] at this; exact this
  refine ⟨S, p3, b1, fun w => ?_⟩
  rw [h', ← mul_assoc, b2, smul_mul_assoc, mul_assoc, fix_right r1, mul_assoc, fix_left l1]

theorem comm_N {V V' : WeilDeligneRep₂ x.k x.P E n} {F : x.W} {u : GL (Fin n) E} (hF : deg x.k x.P F = -1)
    (hN : V'.N = V.N) (h5 : ∀ w, V'.ρ w = V.ρ w * (u ^ deg x.k x.P w).val) : Commute u.val V.N := by
  have key : V.ρ F * ((u ^ (-1 : ℤ)).val * V.N) = V.ρ F * (V.N * (u ^ (-1 : ℤ)).val) := by
    have a := V'.rel F
    rw [h5, hN, hF] at a
    have b := V.rel F
    rw [hF] at b
    rw [← mul_assoc, a, ← mul_assoc (V.ρ F) V.N, b, smul_mul_assoc]
    simp only [mul_assoc]
  have := ((Group.isUnit F).map V.ρ).mul_left_cancel key
  rw [zpow_neg_one] at this
  exact Commute.units_inv_left_iff.1 this

theorem good_iff_of_isFrobeniusSemisimplification [CharZero E] {V V' : WeilDeligneRep₂ x.k x.P E n} (h : V.IsFrobeniusSemisimplification V') : Good V ↔ Good V' := by
  obtain ⟨hN, F, u, h1, h2, h3, -, h5⟩ := h
  have hF : deg x.k x.P F = -1 := P.deg_F h1
  have hc : ∀ w, Commute u.val (V.ρ w) := P.isFrobeniusSemisimplification_comm hF h3 h5
  have cN : Commute u.val V.N := comm_N hF hN h5
  have cN' : Commute (u⁻¹).val V.N := Commute.units_inv_left cN
  have hu' : IsNilpotent ((u⁻¹).val - 1) := by
    have := P.nil_zpow h2 (-1); rwa [zpow_neg_one] at this
  have hc' : ∀ w, Commute (u⁻¹).val (V'.ρ w) := fun w => by
    rw [h5]; exact Commute.units_inv_left ((hc w).mul_right ((Commute.refl u).zpow_right (deg x.k x.P w)).units_val)
  have e' : ∀ w, V.ρ w = V'.ρ w * ((u⁻¹) ^ deg x.k x.P w).val := fun w => by
    rw [h5, mul_assoc, ← Units.val_mul, inv_zpow, mul_inv_cancel, Units.val_one, mul_one]
  constructor
  · rintro ⟨T, t0, t1, t2⟩
    obtain ⟨S, s0, s1, s2⟩ := good_tr (fun w : x.W => V.ρ w) (fun w : x.W => V'.ρ w) V.N
      (fun w : x.W => (GaloisComparison.qq x.k x.P : E) ^ deg x.k x.P w) (fun w : x.W => deg x.k x.P w) u h2 hc cN h5
      ⟨T, t0, t1, t2⟩
    exact ⟨S, s0, hN ▸ s1, s2⟩
  · rintro ⟨T, t0, t1, t2⟩
    obtain ⟨S, s0, s1, s2⟩ := good_tr (fun w : x.W => V'.ρ w) (fun w : x.W => V.ρ w) V.N
      (fun w : x.W => (GaloisComparison.qq x.k x.P : E) ^ deg x.k x.P w) (fun w : x.W => deg x.k x.P w) u⁻¹ hu' hc' cN' e'
      ⟨T, t0, hN ▸ t1, t2⟩
    exact ⟨S, s0, s1, s2⟩

theorem conj_rel {T X Xi A A' : Mat n E} (c : E) (hX : Xi * X = 1) (hX' : X * Xi = 1)
    (h : X * A = A' * X) (hT : T * A = c • (A * T)) : (X * T * Xi) * A' = c • (A' * (X * T * Xi)) := by
  have e : Xi * A' = A * Xi := by
    calc Xi * A' = Xi * A' * (X * Xi) := by rw [hX', mul_one]
      _ = Xi * (A' * X) * Xi := by simp only [mul_assoc]
      _ = Xi * X * A * Xi := by rw [← h]; simp only [mul_assoc]
      _ = A * Xi := by rw [hX, one_mul]
  calc X * T * Xi * A' = X * (T * A) * Xi := by rw [mul_assoc, e]; simp only [mul_assoc]
    _ = c • (X * A * T * Xi) := by rw [hT]; simp only [mul_smul_comm, smul_mul_assoc, mul_assoc]
    _ = c • (A' * (X * T * Xi)) := by rw [h]; simp only [mul_assoc]

theorem good_iso {V V' : WeilDeligneRep₂ x.k x.P E n} (h : V.Iso V') (g : Good V) : Good V' := by
  obtain ⟨X, h1, h2⟩ := h
  obtain ⟨T, t0, t1, t2⟩ := g
  refine ⟨X.val * T * X⁻¹.val, fun e => t0 ?_, ?_, fun w => conj_rel _ X.inv_mul X.mul_inv (h2 w) (t2 w)⟩
  · calc T = X⁻¹.val * (X.val * T * X⁻¹.val) * X.val := by
          simp [mul_assoc]
      _ = 0 := by rw [e]; simp
  · have := conj_rel (T := T) 1 X.inv_mul X.mul_inv h1 (by rw [one_smul]; exact t1)
    rwa [one_smul] at this

theorem good_par {m : ℕ} (S : WeilDeligneRep₂ x.k x.P ℂ m) (V : WeilDeligneRep₂ x.k x.P ℂ n) (hS : Good S) (e : S.par = V.par) :
    Good V := by
  have hm : m = n := (P.par_dim S).symm.trans (e ▸ P.par_dim V)
  subst hm
  obtain ⟨S', hS'⟩ := P.exists_isFrobeniusSemisimplification S
  obtain ⟨V', hV'⟩ := P.exists_isFrobeniusSemisimplification V
  have a := P.isFrobeniusSemisimplification_spec hS'
  have b := P.isFrobeniusSemisimplification_spec hV'
  have i : S'.Iso V' := P.iso_of_prim a.1 b.1 fun j => by
    rw [a.2 j, b.2 j]; exact P.prim_of_par e j
  exact (good_iff_of_isFrobeniusSemisimplification hV').2 (good_iso i ((good_iff_of_isFrobeniusSemisimplification hS').1 hS))

end
end PhiModuleTheory.N.WeilDeligneIsoInvariance
end
section

open scoped Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement WeilDeligneTheory

namespace PhiModuleTheory.N.WeilDeligneCoefficientChange
noncomputable section
variable {l n : ℕ} [Fact l.Prime] {x : Pt}

theorem good_map (ι : Ql l ≃+* ℂ) (V : WeilDeligneRep₂ x.k x.P (Ql l) n) (g : WeilDeligneIsoInvariance.Good (V.map ι.toRingHom)) :
    WeilDeligneIsoInvariance.Good V := by
  obtain ⟨T, t0, t1, t2⟩ := g
  have hb : ∀ A : Mat n (Ql l), (A.map ι.toRingHom).map ι.symm.toRingHom = A := fun A => by ext; simp
  have hs : ∀ (c : ℂ) (A : Mat n ℂ), (c • A).map ι.symm.toRingHom = ι.symm c • A.map ι.symm.toRingHom :=
    fun c A => by ext; simp
  refine ⟨T.map ι.symm.toRingHom, fun e => t0 ?_, ?_, fun w => ?_⟩
  · ext i j
    have := congrFun (congrFun e i) j
    simpa using this
  · have := congrArg (fun M => M.map ι.symm.toRingHom) t1
    simp only [Matrix.map_mul] at this
    rwa [show (V.map ι.toRingHom).N = V.N.map ι.toRingHom from rfl, hb] at this
  · have := congrArg (fun M => M.map ι.symm.toRingHom) (t2 w)
    simp only [Matrix.map_mul, hs] at this
    rw [show (V.map ι.toRingHom).ρ w = (V.ρ w).map ι.toRingHom from rfl, hb] at this
    rw [this, map_zpow₀, map_natCast]

theorem rel_D (r : G → Mat n (Ql l)) (hl : (l : Zb) ∉ x.P) (hc : ContinuousOn r x.D)
    (hV : ∃ V, IsAttachedWeilDeligne x.k x.P r V) (T : Mat n (Ql l)) (t1 : T * (wd x.k x.P r).N = (wd x.k x.P r).N * T)
    (t2 : ∀ w, T * (wd x.k x.P r).ρ w = (GaloisComparison.qq x.k x.P : Ql l) ^ deg x.k x.P w • ((wd x.k x.P r).ρ w * T)) :
    ∀ g ∈ x.D, T * r g = eps l g • (r g * T) := by
  have := x.fd; have := x.max
  obtain ⟨F, t, hF, -, e⟩ := Classical.epsilon_spec hV
  have hW : ∀ g ∈ x.W, T * r g = eps l g • (r g * T) := fun g hg => by
    have a : r g = (wd x.k x.P r).ρ ⟨g, hg⟩ *
        IsNilpotent.exp (t ((F⁻¹ ^ deg x.k x.P g)⁻¹ * g) • (wd x.k x.P r).N) :=
      e (-deg x.k x.P g) _ (frob_dec hF hg) ⟨g, hg⟩ (by simp)
    have cm : Commute T (IsNilpotent.exp (t ((F⁻¹ ^ deg x.k x.P g)⁻¹ * g) • (wd x.k x.P r).N)) :=
      TensorProductLifting.ST.commute_exp ((show Commute T (wd x.k x.P r).N from t1).smul_right _)
    rw [a, eps_W hl hg, ← mul_assoc, t2, smul_mul_assoc, mul_assoc, cm.eq, ← mul_assoc]
  exact Set.EqOn.of_subset_closure (f := fun g => T * r g) (g := fun g => eps l g • (r g * T)) hW
    (continuousOn_const.mul hc) ((eps_cont (l := l)).continuousOn.smul (hc.mul continuousOn_const)) weilGroup_le_loc W_closure

theorem not_hasNoCyclotomicTwistIntertwiner (ι : Ql l ≃+* ℂ) (r : G → Mat n (Ql l)) (hl : (l : Zb) ∉ x.P) (hc : ContinuousOn r x.D)
    (hV : ∃ V, IsAttachedWeilDeligne x.k x.P r V) (g : WeilDeligneIsoInvariance.Good ((wd x.k x.P r).map ι.toRingHom)) : ¬ HasNoCyclotomicTwistIntertwiner x r := by
  intro hG
  obtain ⟨T, t0, t1, t2⟩ := good_map ι _ g
  exact t0 (hG T (rel_D r hl hc hV T t1 t2))

end
end PhiModuleTheory.N.WeilDeligneCoefficientChange
end
section

open scoped Classical
open CharactersWithLocalConditions WeilDeligneTheory Finset

namespace PhiModuleTheory.N.WeilDeligneDirectSum
noncomputable section
variable {x : Pt} {E : Type} [Field E] {n n' : ℕ}

def blk (A : Mat n E) (B : Mat n' E) : Mat (n + n') E :=
  Matrix.reindex finSumFinEquiv finSumFinEquiv (Matrix.fromBlocks A 0 0 B)
def off (A : Matrix (Fin n) (Fin n') E) : Mat (n + n') E :=
  Matrix.reindex finSumFinEquiv finSumFinEquiv (Matrix.fromBlocks 0 A 0 0)

theorem blk_mul (A A' : Mat n E) (B B' : Mat n' E) : blk A B * blk A' B' = blk (A * A') (B * B') := by
  simp [blk, Matrix.fromBlocks_multiply]
theorem blk_one : blk (1 : Mat n E) (1 : Mat n' E) = 1 := by simp [blk, Matrix.fromBlocks_one]
theorem blk_smul (c : E) (A : Mat n E) (B : Mat n' E) : c • blk A B = blk (c • A) (c • B) := by
  ext i j
  simp only [blk, Matrix.reindex_apply, Matrix.smul_apply, Matrix.submatrix_apply]
  generalize finSumFinEquiv.symm i = a
  generalize finSumFinEquiv.symm j = b
  rcases a with a | a <;> rcases b with b | b <;> simp
theorem blk_pow (A : Mat n E) (B : Mat n' E) (m : ℕ) : blk A B ^ m = blk (A ^ m) (B ^ m) := by
  induction m with
  | zero => simp [blk_one]
  | succ m ih => rw [pow_succ, ih, blk_mul, ← pow_succ, ← pow_succ]
theorem off_mul (A : Matrix (Fin n) (Fin n') E) (X : Mat n E) (Y : Mat n' E) :
    off A * blk X Y = off (A * Y) := by
  simp [blk, off, Matrix.fromBlocks_multiply]
theorem mul_off (A : Matrix (Fin n) (Fin n') E) (X : Mat n E) (Y : Mat n' E) :
    blk X Y * off A = off (X * A) := by
  simp [blk, off, Matrix.fromBlocks_multiply]
theorem off_smul (c : E) (A : Matrix (Fin n) (Fin n') E) : c • off A = off (c • A) := by
  ext i j
  simp only [off, Matrix.reindex_apply, Matrix.smul_apply, Matrix.submatrix_apply]
  generalize finSumFinEquiv.symm i = a
  generalize finSumFinEquiv.symm j = b
  rcases a with a | a <;> rcases b with b | b <;> simp
theorem off_ne {A : Matrix (Fin n) (Fin n') E} (h : A ≠ 0) : off A ≠ 0 := fun e => h (by
  ext i j
  have := congrFun (congrFun e (finSumFinEquiv (Sum.inl i))) (finSumFinEquiv (Sum.inr j))
  simpa [off] using this)
theorem blk_ne {A : Mat n E} (h : A ≠ 0) (B : Mat n' E) : blk A B ≠ 0 := fun e => h (by
  ext i j
  have := congrFun (congrFun e (finSumFinEquiv (Sum.inl i))) (finSumFinEquiv (Sum.inl j))
  simpa [blk] using this)

def weilDeligneDirectSum₃ (V : WeilDeligneRep₂ x.k x.P E n) (V' : WeilDeligneRep₂ x.k x.P E n') : WeilDeligneRep₂ x.k x.P E (n + n') where
  ρ := { toFun := fun w => blk (V.ρ w) (V'.ρ w)
         map_one' := by simp [blk_one]
         map_mul' := fun a b => by simp [blk_mul] }
  N := blk V.N V'.N
  smooth := by
    obtain ⟨N₁, a1, a2⟩ := V.smooth
    obtain ⟨N₂, b1, b2⟩ := V'.smooth
    obtain ⟨N, c1, -, c2, c3⟩ := exists_normal_gal_le_gal a1 b1
    exact ⟨N, c1, fun g a b => by
      show blk _ _ = 1
      rw [a2 g a (c2 b), b2 g a (c3 b), blk_one]⟩
  nil := by
    obtain ⟨k, hk⟩ := V.nil
    obtain ⟨k', hk'⟩ := V'.nil
    refine ⟨k + k', ?_⟩
    rw [blk_pow, pow_add V.N, hk, zero_mul, add_comm k k', pow_add V'.N, hk', zero_mul]; simp [blk]
  rel := fun w => by
    show blk _ _ * blk _ _ = _ • (blk _ _ * blk _ _)
    rw [blk_mul, blk_mul, blk_smul, V.rel, V'.rel]

theorem good_off (V : WeilDeligneRep₂ x.k x.P E n) (V' : WeilDeligneRep₂ x.k x.P E n') (A : Matrix (Fin n) (Fin n') E) (h0 : A ≠ 0)
    (h1 : A * V'.N = V.N * A) (h2 : ∀ w, A * V'.ρ w = (GaloisComparison.qq x.k x.P : E) ^ deg x.k x.P w • (V.ρ w * A)) :
    WeilDeligneIsoInvariance.Good (weilDeligneDirectSum₃ V V') := by
  refine ⟨off A, off_ne h0, ?_, fun w => ?_⟩
  · show off A * blk _ _ = blk _ _ * off A
    rw [off_mul, mul_off, h1]
  · show off A * blk _ _ = _ • (blk _ _ * off A)
    rw [off_mul, mul_off, off_smul, h2]

theorem good_left (V : WeilDeligneRep₂ x.k x.P E n) (V' : WeilDeligneRep₂ x.k x.P E n') (g : WeilDeligneIsoInvariance.Good V) :
    WeilDeligneIsoInvariance.Good (weilDeligneDirectSum₃ V V') := by
  obtain ⟨T, t0, t1, t2⟩ := g
  refine ⟨blk T 0, blk_ne t0 0, ?_, fun w => ?_⟩
  · show blk T 0 * blk _ _ = blk _ _ * blk T 0
    rw [blk_mul, blk_mul, t1]; simp
  · show blk T 0 * blk _ _ = _ • (blk _ _ * blk T 0)
    rw [blk_mul, blk_mul, blk_smul, t2]; simp

def eS (E : Type) [Field E] (n n' : ℕ) : ((Fin n → E) × (Fin n' → E)) ≃ₗ[E] (Fin (n + n') → E) :=
  (LinearEquiv.sumArrowLequivProdArrow (Fin n) (Fin n') E E).symm.trans
    (LinearEquiv.funCongrLeft E E finSumFinEquiv.symm)

theorem blk_L (A : Mat n E) (B : Mat n' E) (v : (Fin n → E) × (Fin n' → E)) :
    eS E n n' ((P.L A).prodMap (P.L B) v) = P.L (blk A B) (eS E n n' v) := by
  obtain ⟨v1, v2⟩ := v
  ext i
  obtain ⟨a, rfl⟩ := finSumFinEquiv.surjective i
  rcases a with a | a <;>
    simp [eS, blk, P.L, Matrix.submatrix_mulVec_equiv, Matrix.fromBlocks_mulVec, Function.comp_def,
      LinearEquiv.sumArrowLequivProdArrow_symm_apply_inl, LinearEquiv.sumArrowLequivProdArrow_symm_apply_inr]

theorem par_sum (V : WeilDeligneRep₂ x.k x.P ℂ n) (V' : WeilDeligneRep₂ x.k x.P ℂ n') : (weilDeligneDirectSum₃ V V').par = V.par + V'.par := by
  refine Z_inj weil x ?_
  funext t g
  rw [map_add, Pi.add_apply, Pi.add_apply, P.Z_par _ le_rfl, P.Z_par V (M := n + n') (by omega),
    P.Z_par V' (M := n + n') (by omega), ← sum_add_distrib]
  refine sum_congr rfl fun j _ => ?_
  rw [← add_mul, ← add_mul]
  congr 2
  by_cases hg : g ∈ x.W
  · lift g to x.W using hg
    rw [P.prim_eq, P.prim_eq, P.prim_eq, ← P.primitiveTrace_prodMap (P.nu_ne ℂ x _) (P.rel V g) (P.rel V' g)]
    refine (P.primitiveTrace_eq_of_equiv (eS ℂ n n') (ν := _) ?_ (P.nu_ne ℂ x (deg x.k x.P g)) (blk_L (V.ρ g) (V'.ρ g))
      (blk_L V.N V'.N) j).symm
    change (P.L (V.ρ g) * P.L V.N).prodMap (P.L (V'.ρ g) * P.L V'.N) = _
    rw [P.rel, P.rel]; rfl
  · simp [WeilDeligneRep₂.prim, subgroupExtendByZero_of_not_mem _ hg]

end
end PhiModuleTheory.N.WeilDeligneDirectSum
end
section

open scoped Classical Matrix Kronecker
open CharactersWithLocalConditions WeilDeligneTheory WeilDeligneTheory.P Finset GaloisComparison

namespace PhiModuleTheory.N.SpecialWeilDeligneModel
noncomputable section
variable {x : Pt} {n n' : ℕ}

def spW (x : Pt) (j : ℕ) : WeilDeligneRep₂ x.k x.P ℂ (j + 1) where
  ρ := { toFun := fun w => Matrix.diagonal fun i => weilNormHom weil x (j / 2 - i.val) w
         map_one' := by simp
         map_mul' := fun a b => by simp [Matrix.diagonal_mul_diagonal] }
  N := JordanBlock₄ (j + 1) ℂ
  smooth := ⟨⊥, inferInstance, fun g a _ => by simp [weilNormHom, nrm_I weil x _ a]⟩
  nil := ⟨_, jordanBlock_pow_eq_zero⟩
  rel := fun w => by
    have k : ∀ (w : G) (z : ℂ), nrm x.k x.P z w = (qq x.k x.P : ℂ) ^ deg x.k x.P w * nrm x.k x.P (z - 1) w :=
      fun w z => by
        have := congrFun (nrm_add weil x 1 (z - 1)) w
        rw [add_sub_cancel] at this
        rw [this]; simp [nrm]
    ext a b
    simp only [MonoidHom.coe_mk, OneHom.coe_mk, Matrix.diagonal_mul, Matrix.smul_apply, Matrix.mul_diagonal,
      Matrix.of_apply, weilNormHom, smul_eq_mul]
    split_ifs with h
    · rw [h, k w (j / 2 - a.val)]; simp [sub_sub]
    · simp

theorem parameter_special_weilDeligne (x : Pt) (j : ℕ) : (spW x j).par = {((trivialIrreducibleWeilCharacter x.k x.P, j), 0)} := by
  set U := spW x j
  obtain ⟨a, z, -, h⟩ := (isSp_iff_par_eq_singleton U).1 ⟨U, isFrobeniusSemisimplification_and_isSp_of_pow_ne_zero j.succ_pos U (fun σ hσ => by
    simp [U, spW, weilNormHom, nrm_I weil x _ hσ]) fun h => by
      have := congrFun (congrFun h 0) (Fin.last j)
      rw [show U.N = JordanBlock₄ (j + 1) ℂ from rfl, jordanBlock_pow_apply] at this; simp at this⟩
  have e := character_par U
  rw [h] at e
  have : ((range (j + 1)).val.map fun i : ℕ => (a, z + j / 2 - i)) =
      (range (j + 1)).val.map fun i : ℕ => (trivialIrreducibleWeilCharacter x.k x.P, (j : ℝ) / 2 - i) := (dec' weil).inj x (by
    funext g
    have e : ({a.1 * seg x j z} : Multiset (G → ℂ)).sum g = _ := congrFun e g
    simp only [Multiset.map_map, multiset_map_sum_apply₃]
    change ∑ i ∈ range (j + 1), _ = ∑ i ∈ range (j + 1), _
    by_cases hg : g ∈ x.W
    · lift g to x.W using hg
      simp only [ch, subgroupExtendByZero_coe, U, spW, MonoidHom.coe_mk, OneHom.coe_mk, Matrix.trace_diagonal, weilNormHom,
        Fin.sum_univ_eq_sum_range (fun i => nrm x.k x.P (j / 2 - i) g)] at e
      simpa [seg, Finset.sum_apply, mul_sum, trivialIrreducibleWeilCharacter_apply g.2] using e
    · simp [BoundedIrreducibleWeilCharacter.not_mem _ hg])
  have h1 : (a, z + j / 2 - (0 : ℕ)) ∈ (range (j + 1)).val.map fun i : ℕ => (trivialIrreducibleWeilCharacter x.k x.P, (j : ℝ) / 2 - i) :=
    this ▸ Multiset.mem_map_of_mem _ (mem_range.2 j.succ_pos)
  obtain ⟨i, -, hi⟩ := Multiset.mem_map.1 h1
  have h2 := congrArg (fun M => (M.map Prod.snd).sum) this
  simp only [Multiset.map_map] at h2
  change ∑ i ∈ range (j + 1), _ = ∑ i ∈ range (j + 1), _ at h2
  simp only [Function.comp_apply, add_sub_assoc, sum_add_distrib, add_eq_right, sum_const, card_range,
    smul_eq_zero, Nat.add_one_ne_zero, false_or] at h2
  rw [h, h2, show a = trivialIrreducibleWeilCharacter x.k x.P from (Prod.ext_iff.1 hi).1.symm]

def weilDeligneTensor (V : WeilDeligneRep₂ x.k x.P ℂ n) (V' : WeilDeligneRep₂ x.k x.P ℂ n') : WeilDeligneRep₂ x.k x.P ℂ (n * n') where
  ρ := (Matrix.reindexAlgEquiv ℂ ℂ (finProdFinEquiv (m := n) (n := n'))).toAlgHom.toMonoidHom.comp
    (kron V.ρ V'.ρ)
  N := Matrix.reindexAlgEquiv ℂ ℂ (finProdFinEquiv (m := n) (n := n')) (V.N ⊗ₖ 1 + 1 ⊗ₖ V'.N)
  smooth := by
    obtain ⟨N₁, a1, a2⟩ := V.smooth
    obtain ⟨N₂, b1, b2⟩ := V'.smooth
    obtain ⟨N, c1, -, c2, c3⟩ := exists_normal_gal_le_gal a1 b1
    refine ⟨N, c1, fun g a b => ?_⟩
    change Matrix.reindexAlgEquiv ℂ ℂ _ (V.ρ g ⊗ₖ V'.ρ g) = 1
    rw [a2 g a (c2 b), b2 g a (c3 b)]; simp
  nil := by
    have pw : ∀ (A : Mat n ℂ) (B : Mat n' ℂ) k, (A ⊗ₖ B) ^ k = (A ^ k) ⊗ₖ (B ^ k) := fun A B k => by
      induction k with
      | zero => simp
      | succ k ih => rw [pow_succ, ih, ← Matrix.mul_kronecker_mul, pow_succ, pow_succ]
    exact IsNilpotent.map (Commute.isNilpotent_add (by simp [Commute, SemiconjBy, ← Matrix.mul_kronecker_mul])
      (V.nil.imp fun k hk => by rw [pw, hk]; simp) (V'.nil.imp fun k hk => by rw [pw, hk]; simp)) _
  rel := fun w => by
    change Matrix.reindexAlgEquiv ℂ ℂ _ (V.ρ w ⊗ₖ V'.ρ w) * _ = _ • (_ * Matrix.reindexAlgEquiv ℂ ℂ _ (V.ρ w ⊗ₖ V'.ρ w))
    rw [← map_mul, ← map_mul, ← map_smul]
    simp [mul_add, add_mul, ← Matrix.mul_kronecker_mul, V.rel, V'.rel, Matrix.smul_kronecker, Matrix.kronecker_smul]

theorem par_weilDeligneTensor (V : WeilDeligneRep₂ x.k x.P ℂ n) (V' : WeilDeligneRep₂ x.k x.P ℂ n') :
    (weilDeligneTensor V V').par = SymmetricPowerDeduction.Loc.tenP (l := locOf x) V.par V'.par :=
  parTen x n n' V V' _ (fun _ => rfl) rfl

def twistTensorSpecial {m : ℕ} (ρ : x.W →* Mat m ℂ) (h1 : Smooth ρ) (z : ℝ) (i : ℕ) : WeilDeligneRep₂ x.k x.P ℂ (m * (i + 1)) :=
  weilDeligneTensor (ofRep (twR (weilNormHom weil x z) ρ) (h1.tw weil z)) (spW x i)

theorem par_mdl_eq_singleton (a : IrrF x × ℝ) {m : ℕ} (ρ : x.W →* Mat m ℂ) (h1 : Smooth ρ) (h2 : a.1.1.1 = ch ρ) :
    (twistTensorSpecial ρ h1 a.2 a.1.2).par = {a} := by
  refine (par_weilDeligneTensor _ _).trans (Z_inj weil x ?_)
  funext t g
  refine (z_tenP weil x _ _ t g).trans ?_
  rw [par_N0 _ rfl, parameter_special_weilDeligne]
  refine (congrArg (· * _) (invariant_parameterOfCharacter weil x (b := False) ⟨_, h1.tw weil a.2, False.elim, rfl⟩ t g)).trans ?_
  refine Eq.trans ?_ ((Z_apply x {a} t g).trans (Multiset.sum_singleton _)).symm
  by_cases hg : g ∈ x.W
  · simp [Z_apply, TwistedIrreducibleInvariant, character_twist_weilNormHom, ← h2, trivialIrreducibleWeilCharacter_apply hg]
  · simp [Z_apply, TwistedIrreducibleInvariant, character_twist_weilNormHom, ← h2, BoundedIrreducibleWeilCharacter.not_mem _ hg]

end
end PhiModuleTheory.N.SpecialWeilDeligneModel
end
section

open scoped Classical Matrix Kronecker
open CharactersWithLocalConditions WeilDeligneTheory WeilDeligneTheory.P Finset GaloisComparison

namespace PhiModuleTheory.N.ShiftedModelHom
noncomputable section
variable {x : Pt}

theorem sum_single {N : ℕ} (f : Fin N → ℂ) (r0 : ℕ) :
    ∑ r : Fin N, (if r.val = r0 then (1 : ℂ) else 0) * f r = if h : r0 < N then f ⟨r0, h⟩ else 0 := by
  split_ifs with h
  · rw [Finset.sum_eq_single ⟨r0, h⟩ (fun r _ hr => by rw [if_neg fun e => hr (Fin.ext e), zero_mul])
      (by simp)]
    simp
  · exact Finset.sum_eq_zero fun r _ => by rw [if_neg (by omega), zero_mul]

def shB (i j c : ℕ) : Matrix (Fin (i + 1)) (Fin (j + 1)) ℂ := Matrix.of fun p q => if q.val = p.val + c then 1 else 0

theorem shift_mul_jordanBlock {i j c : ℕ} (hc : j < i + c + 1) : shB i j c * JordanBlock₄ (j + 1) ℂ = JordanBlock₄ (i + 1) ℂ * shB i j c := by
  ext p q
  have hp := p.2
  have hq := q.2
  rw [Matrix.mul_apply, Matrix.mul_apply]
  simp only [shB, JordanBlock₄, Matrix.of_apply]
  rw [sum_single (fun r : Fin (j + 1) => if q.val = r.val + 1 then (1 : ℂ) else 0),
    sum_single (fun r : Fin (i + 1) => if q.val = r.val + c then (1 : ℂ) else 0)]
  split_ifs <;> first | rfl | (exfalso; simp_all; omega)

theorem rmul {α β γ : Type} [Fintype β] [DecidableEq α] [DecidableEq β] [DecidableEq γ] {a b c : ℕ}
    (M : Matrix α β ℂ) (N : Matrix β γ ℂ) (ea : α ≃ Fin a) (eb : β ≃ Fin b) (ec : γ ≃ Fin c) :
    Matrix.reindex ea eb M * Matrix.reindex eb ec N = Matrix.reindex ea ec (M * N) := by
  simp [Matrix.submatrix_mul_equiv]

theorem rsmul {α β : Type} {a b : ℕ} (r : ℂ) (M : Matrix α β ℂ) (ea : α ≃ Fin a) (eb : β ≃ Fin b) :
    r • Matrix.reindex ea eb M = Matrix.reindex ea eb (r • M) := by
  ext; simp

theorem nrm_shift (z : ℂ) (w : G) : (GaloisComparison.qq x.k x.P : ℂ) ^ deg x.k x.P w * nrm x.k x.P z w =
    nrm x.k x.P (z + 1) w := by
  have := congrFun (nrm_add weil x 1 z) w
  rw [add_comm] at this
  rw [this]; simp [nrm]

theorem hom_specialWeilDeligneModel {m : ℕ} (ρ : x.W →* Mat m ℂ) (h1 : Smooth ρ) (hm : 0 < m) (za zb : ℝ) (i j k : ℕ)
    (hk1 : 1 ≤ k) (hk2 : k ≤ i + 1) (hk3 : i + 1 < k + (j + 1))
    (hz : zb - (j : ℝ) / 2 = za - (i : ℝ) / 2 + k) :
    ∃ A : Matrix (Fin (m * (i + 1))) (Fin (m * (j + 1))) ℂ, A ≠ 0 ∧
      A * (SpecialWeilDeligneModel.twistTensorSpecial ρ h1 zb j).N = (SpecialWeilDeligneModel.twistTensorSpecial ρ h1 za i).N * A ∧
      ∀ w, A * (SpecialWeilDeligneModel.twistTensorSpecial ρ h1 zb j).ρ w =
        (GaloisComparison.qq x.k x.P : ℂ) ^ deg x.k x.P w • ((SpecialWeilDeligneModel.twistTensorSpecial ρ h1 za i).ρ w * A) := by
  set c := k + j - (i + 1) with hc
  have hc1 : j < i + c + 1 := by omega
  have eN : ∀ (z : ℝ) (i' : ℕ), (SpecialWeilDeligneModel.twistTensorSpecial ρ h1 z i').N =
      Matrix.reindex finProdFinEquiv finProdFinEquiv ((0 : Mat m ℂ) ⊗ₖ 1 + 1 ⊗ₖ JordanBlock₄ (i' + 1) ℂ) :=
    fun _ _ => rfl
  have eρ : ∀ (z : ℝ) (i' : ℕ) (w : x.W), (SpecialWeilDeligneModel.twistTensorSpecial ρ h1 z i').ρ w =
      Matrix.reindex finProdFinEquiv finProdFinEquiv ((nrm x.k x.P z w • ρ w) ⊗ₖ
        Matrix.diagonal fun q : Fin (i' + 1) => nrm x.k x.P ((i' : ℂ) / 2 - q.val) w) :=
    fun _ _ _ => rfl
  refine ⟨Matrix.reindex finProdFinEquiv finProdFinEquiv ((1 : Mat m ℂ) ⊗ₖ shB i j c), fun e => ?_, ?_,
    fun w => ?_⟩
  · have := congrFun (congrFun e (finProdFinEquiv (⟨0, hm⟩, ⟨0, by omega⟩)))
      (finProdFinEquiv (⟨0, hm⟩, ⟨c, by omega⟩))
    simp [shB] at this
  · rw [eN, eN, rmul, rmul]
    congr 1
    simp [← Matrix.mul_kronecker_mul, shift_mul_jordanBlock hc1]
  · rw [eρ, eρ, rmul, rmul, rsmul]
    congr 1
    rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, one_mul, mul_one, Matrix.smul_kronecker,
      Matrix.smul_kronecker, smul_smul, ← Matrix.kronecker_smul, ← Matrix.kronecker_smul]
    congr 1
    ext p q
    simp [shB, Matrix.mul_diagonal, Matrix.diagonal_mul]
    split_ifs with h
    · rw [mul_assoc, ← Pi.mul_apply (nrm x.k x.P (za : ℂ)), ← nrm_add weil x, nrm_shift,
        ← Pi.mul_apply (nrm x.k x.P (zb : ℂ)), ← nrm_add weil x]
      congr 1
      have h' : (q.val : ℝ) + i + 1 = p.val + k + j := by
        exact_mod_cast (by omega : q.val + i + 1 = p.val + k + j)
      have key : zb + ((j : ℝ) / 2 - q.val) = za + ((i : ℝ) / 2 - p.val) + 1 := by linarith
      have := congrArg (fun r : ℝ => (r : ℂ)) key
      push_cast at this
      exact this
    · rfl

end
end PhiModuleTheory.N.ShiftedModelHom
end
section

open scoped Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement WeilDeligneTheory

namespace PhiModuleTheory.N
namespace PrecedingSegmentsIntertwiner
noncomputable section
variable {x : Pt} {n : ℕ}

theorem good_of_prec (V : WeilDeligneRep₂ x.k x.P ℂ n) {a b : IrrF x × ℝ} (ha : a ∈ V.par) (hb : b ∈ V.par)
    (hp : SymmetricPowerDeduction.Loc.ZelevinskySegmentPrecedes (l := locOf x) a b) : WeilDeligneIsoInvariance.Good V := by
  obtain ⟨⟨α, i⟩, za⟩ := a
  obtain ⟨⟨β, j⟩, zb⟩ := b
  obtain ⟨hcu, k, hk1, hk2, hz, hk3⟩ := hp
  simp only [locOf, Prod.mk.injEq, and_true] at hcu hk2 hz hk3
  subst hcu
  have hz' : zb - (j : ℝ) / 2 = za - (i : ℝ) / 2 + k := by push_cast at hz; linarith
  have hne : ((α, i), za) ≠ ((α, j), zb) := fun e => by
    simp only [Prod.mk.injEq, true_and] at e
    obtain ⟨rfl, rfl⟩ := e
    have : (k : ℝ) = 0 := by linarith
    norm_cast at this; omega
  have hb' := Multiset.mem_erase_of_ne hne.symm |>.2 hb
  have e1 : V.par = ((α, i), za) ::ₘ ((α, j), zb) ::ₘ ((V.par.erase ((α, i), za)).erase ((α, j), zb)) := by
    rw [Multiset.cons_erase hb', Multiset.cons_erase ha]
  obtain ⟨m, ρ, h1, hirr, -, h2⟩ := α.2
  obtain ⟨R, -, hR⟩ := P.par_surj x ((V.par.erase ((α, i), za)).erase ((α, j), zb))
  obtain ⟨A, a0, a1, a2⟩ := ShiftedModelHom.hom_specialWeilDeligneModel ρ h1 hirr.1 za zb i j k hk1 hk2 hk3 hz'
  refine WeilDeligneIsoInvariance.good_par (WeilDeligneDirectSum.weilDeligneDirectSum₃ (WeilDeligneDirectSum.weilDeligneDirectSum₃ (SpecialWeilDeligneModel.twistTensorSpecial ρ h1 za i) (SpecialWeilDeligneModel.twistTensorSpecial ρ h1 zb j)) R) V
    (WeilDeligneDirectSum.good_left _ _ (WeilDeligneDirectSum.good_off _ _ A a0 a1 a2)) ?_
  rw [WeilDeligneDirectSum.par_sum, WeilDeligneDirectSum.par_sum, SpecialWeilDeligneModel.par_mdl_eq_singleton ((α, i), za) ρ h1 h2,
    SpecialWeilDeligneModel.par_mdl_eq_singleton ((α, j), zb) ρ h1 h2, hR]
  conv_rhs => rw [e1]
  rw [← Multiset.singleton_add, ← Multiset.singleton_add, add_assoc]

end
end PrecedingSegmentsIntertwiner

theorem gu : ∀ l n [Fact l.Prime], GenericImpliesUnlinked₂ l n := by
  intro l n _ x ι r hl hc hV _ hG a ha b hb hp
  exact WeilDeligneCoefficientChange.not_hasNoCyclotomicTwistIntertwiner ι r hl hc hV (PrecedingSegmentsIntertwiner.good_of_prec _ ha hb hp) hG

end PhiModuleTheory.N
end
section

open Module Module.End

namespace PhiModuleTheory.N.ComponentEigenvectors₂
variable {K V : Type} [Field K] [AddCommGroup V] [Module K V]

def KerInfRangePow (N : End K V) (j : ℕ) : Submodule K V := LinearMap.ker N ⊓ LinearMap.range (N ^ j)
def Gih (N : End K V) (i h : ℕ) : Submodule K V := LinearMap.range (N ^ i) ⊓ LinearMap.ker (N ^ h)

theorem pow_inter {X Y Z : End K V} {c : K} (h : X * Y = c • (Z * X)) (k : ℕ) :
    X * Y ^ k = c ^ k • (Z ^ k * X) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, ← mul_assoc, ih, smul_mul_assoc, mul_assoc, h, mul_smul_comm, smul_smul, ← mul_assoc,
      ← pow_succ, ← pow_succ]

theorem pow_inter' {X A : End K V} {c : K} (h : X * A = c • (A * X)) (k : ℕ) :
    X ^ k * A = c ^ k • (A * X ^ k) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, mul_assoc, h, mul_smul_comm, ← mul_assoc, ih, smul_mul_assoc, smul_smul, mul_assoc,
      ← pow_succ, ← pow_succ']

theorem ge_map {A X : End K V} {c μ : K} (hc : c ≠ 0) (h : X * A = c • (A * X)) {v : V}
    (hv : v ∈ A.maxGenEigenspace μ) : X v ∈ A.maxGenEigenspace (c⁻¹ * μ) := by
  rw [mem_maxGenEigenspace] at hv ⊢
  obtain ⟨k, hk⟩ := hv
  refine ⟨k, ?_⟩
  have e : X * (A - μ • 1) = c • ((A - (c⁻¹ * μ) • 1) * X) := by
    rw [mul_sub, sub_mul, h, smul_sub, mul_smul_comm, mul_one, smul_mul_assoc, one_mul, smul_smul,
      ← mul_assoc, mul_inv_cancel₀ hc, one_mul]
  have e2 := congrArg (fun Y : End K V => Y v) (pow_inter e k)
  simp only [Module.End.mul_apply, hk, map_zero, LinearMap.smul_apply] at e2
  exact (smul_eq_zero.1 e2.symm).resolve_left (pow_ne_zero _ hc)


structure Hyp (A N T : End K V) (q : K) (wt : K → ℝ) (lo : ℝ) (n : ℕ) : Prop where
  hq : q ≠ 0
  MulEqSmulMul : N * A = q • (A * N)
  TA : T * A = q⁻¹ • (A * T)
  OperatorsCommute : Commute T N
  inj : ∀ v, A v = 0 → v = 0
  wq : ∀ μ, μ ≠ 0 → wt (q⁻¹ * μ) = wt μ + 1
  nil : N ^ n = 0
  pf : ∀ (j : ℕ) μ v, v ∈ KerInfRangePow N j → v ∉ KerInfRangePow N (j + 1) → v ∈ A.maxGenEigenspace μ →
    lo + j / 2 < wt μ ∧ wt μ < lo + 1 + j / 2

section core
variable {A N T : End K V} {q : K} {wt : K → ℝ} {lo : ℝ} {n : ℕ}

theorem pow_inj (H : Hyp A N T q wt lo n) : ∀ (k : ℕ) (v : V), (A ^ k) v = 0 → v = 0 := by
  intro k
  induction k with
  | zero => simp
  | succ k ih => exact fun v hv => H.inj _ (ih _ (by rwa [pow_succ, Module.End.mul_apply] at hv))

theorem ev_ne (H : Hyp A N T q wt lo n) {μ : K} {v : V} (hv : v ∈ A.maxGenEigenspace μ) (h0 : v ≠ 0) :
    μ ≠ 0 := by
  rintro rfl
  obtain ⟨k, hk⟩ := (mem_maxGenEigenspace _ _ _).1 hv
  simp only [zero_smul, sub_zero] at hk
  exact h0 (pow_inj H k v hk)

theorem npow_ge (H : Hyp A N T q wt lo n) (h : ℕ) {μ : K} {v : V} (hv : v ∈ A.maxGenEigenspace μ) :
    (N ^ h) v ∈ A.maxGenEigenspace (q⁻¹ ^ h * μ) := by
  induction h with
  | zero => simpa using hv
  | succ h ih =>
    have := ge_map H.hq H.MulEqSmulMul ih
    rwa [← Module.End.mul_apply, ← pow_succ', ← mul_assoc, ← pow_succ'] at this

theorem wt_pow (H : Hyp A N T q wt lo n) (h : ℕ) {μ : K} (hμ : μ ≠ 0) :
    wt (q⁻¹ ^ h * μ) = wt μ + h := by
  induction h with
  | zero => simp
  | succ h ih =>
    rw [pow_succ', mul_assoc, H.wq _ (mul_ne_zero (pow_ne_zero _ (inv_ne_zero H.hq)) hμ), ih]
    push_cast; ring

theorem wt_q (H : Hyp A N T q wt lo n) {μ : K} (hμ : μ ≠ 0) : wt (q * μ) = wt μ - 1 := by
  have := H.wq (q * μ) (mul_ne_zero H.hq hμ)
  rw [← mul_assoc, inv_mul_cancel₀ H.hq, one_mul] at this
  linarith

theorem kerInfRangePow_eq_bot (H : Hyp A N T q wt lo n) {j : ℕ} (hj : n ≤ j) : KerInfRangePow N j = ⊥ := by
  rw [KerInfRangePow, pow_eq_zero_of_le hj H.nil, LinearMap.range_zero, inf_bot_eq]

theorem w1K (H : Hyp A N T q wt lo n) : ∀ (d j : ℕ), n ≤ j + d → ∀ μ (v : V), v ∈ KerInfRangePow N j →
    v ∈ A.maxGenEigenspace μ → v ≠ 0 → lo + j / 2 < wt μ := by
  intro d
  induction d with
  | zero =>
    intro j hj μ v hv _ h0
    rw [kerInfRangePow_eq_bot H (by omega), Submodule.mem_bot] at hv
    exact (h0 hv).elim
  | succ d ih =>
    intro j hj μ v hv he h0
    by_cases h1 : v ∈ KerInfRangePow N (j + 1)
    · have := ih (j + 1) (by omega) μ v h1 he h0
      push_cast at this; linarith
    · exact (H.pf j μ v hv h1 he).1

theorem w2K (H : Hyp A N T q wt lo n) {j : ℕ} {μ : K} {v : V} (hv : v ∈ KerInfRangePow N j)
    (he : v ∈ A.maxGenEigenspace μ) (hw : lo + 1 + j / 2 ≤ wt μ) : v ∈ KerInfRangePow N (j + 1) := by
  by_contra h1
  have := (H.pf j μ v hv h1 he).2
  linarith

theorem pow_apply_mem_kerInfRangePow {i h : ℕ} {v : V} (hv : v ∈ Gih N i (h + 1)) : (N ^ h) v ∈ KerInfRangePow N (i + h) := by
  obtain ⟨⟨u, rfl⟩, h2⟩ := hv
  have h2' : (N ^ (h + 1)) ((N ^ i) u) = 0 := h2
  refine ⟨?_, ⟨u, ?_⟩⟩
  · show N ((N ^ h) ((N ^ i) u)) = 0
    rw [← Module.End.mul_apply, ← pow_succ']; exact h2'
  · rw [← Module.End.mul_apply, ← pow_add, add_comm]

theorem w1F (H : Hyp A N T q wt lo n) : ∀ (h i : ℕ) μ (v : V), v ∈ Gih N i (h + 1) →
    v ∈ A.maxGenEigenspace μ → v ≠ 0 → lo + ((i : ℝ) - h) / 2 < wt μ := by
  intro h
  induction h with
  | zero =>
    intro i μ v hv he h0
    have := w1K H n i (by omega) μ v (by simpa using pow_apply_mem_kerInfRangePow (h := 0) hv) he h0
    simp only [CharP.cast_eq_zero, sub_zero]; exact this
  | succ h ih =>
    intro i μ v hv he h0
    by_cases hz : (N ^ (h + 1)) v = 0
    · have := ih i μ v ⟨hv.1, hz⟩ he h0
      push_cast; linarith
    · have hμ := ev_ne H he h0
      have := w1K H n (i + (h + 1)) (by omega) _ _ (pow_apply_mem_kerInfRangePow hv) (npow_ge H _ he) hz
      rw [wt_pow H _ hμ] at this
      push_cast at this ⊢; linarith

theorem w2F (H : Hyp A N T q wt lo n) {i h : ℕ} {μ : K} {v : V} (hv : v ∈ Gih N i (h + 1))
    (he : v ∈ A.maxGenEigenspace μ) (hw : lo + 1 + ((i : ℝ) - h) / 2 ≤ wt μ) :
    v ∈ Gih N (i + 1) (h + 1) ⊔ Gih N i h := by
  by_cases h0 : v = 0
  · rw [h0]; exact Submodule.zero_mem _
  have hμ := ev_ne H he h0
  have k := w2K H (pow_apply_mem_kerInfRangePow hv) (npow_ge H h he) (by rw [wt_pow H _ hμ]; push_cast at hw ⊢; linarith)
  obtain ⟨u, hu⟩ := k.2
  have e1 : (N ^ h) v = (N ^ h) ((N ^ (i + 1)) u) := by
    rw [← hu, ← Module.End.mul_apply, ← pow_add]; congr 2; omega
  refine Submodule.mem_sup.2 ⟨(N ^ (i + 1)) u, ⟨⟨u, rfl⟩, ?_⟩, v - (N ^ (i + 1)) u, ⟨?_, ?_⟩, by abel⟩
  · have h2 : (N ^ (h + 1)) v = 0 := hv.2
    show (N ^ (h + 1)) ((N ^ (i + 1)) u) = 0
    rw [pow_succ', Module.End.mul_apply, ← e1, ← Module.End.mul_apply, ← pow_succ']; exact h2
  · obtain ⟨w, hw⟩ := hv.1
    refine ⟨w - N u, ?_⟩
    rw [map_sub, hw, ← Module.End.mul_apply, ← pow_succ]
  · show (N ^ h) (v - (N ^ (i + 1)) u) = 0
    rw [map_sub, e1, sub_self]

theorem Gih_stable_A (H : Hyp A N T q wt lo n) (i h : ℕ) : ∀ x ∈ Gih N i h, A x ∈ Gih N i h := by
  rintro x ⟨⟨u, rfl⟩, h2⟩
  have h2' : (N ^ h) ((N ^ i) u) = 0 := h2
  have ei := congrArg (fun Y : End K V => Y u) (pow_inter' H.MulEqSmulMul i)
  have eh := congrArg (fun Y : End K V => Y ((N ^ i) u)) (pow_inter' H.MulEqSmulMul h)
  simp only [Module.End.mul_apply, LinearMap.smul_apply] at ei eh
  refine ⟨⟨(q ^ i)⁻¹ • A u, ?_⟩, ?_⟩
  · rw [map_smul, ei, smul_smul, inv_mul_cancel₀ (pow_ne_zero _ H.hq), one_smul]
  · show (N ^ h) (A ((N ^ i) u)) = 0
    rw [eh, h2', map_zero, smul_zero]

theorem Gih_stable_T (H : Hyp A N T q wt lo n) (i h : ℕ) : ∀ x ∈ Gih N i h, T x ∈ Gih N i h := by
  rintro x ⟨⟨u, rfl⟩, h2⟩
  have h2' : (N ^ h) ((N ^ i) u) = 0 := h2
  refine ⟨⟨T u, ?_⟩, ?_⟩
  · rw [← Module.End.mul_apply, ← Module.End.mul_apply, (H.OperatorsCommute.pow_right i).eq]
  · show (N ^ h) (T ((N ^ i) u)) = 0
    rw [← Module.End.mul_apply, ← (H.OperatorsCommute.pow_right h).eq, Module.End.mul_apply, h2', map_zero]

theorem T_ge (H : Hyp A N T q wt lo n) {μ : K} {v : V} (hv : v ∈ A.maxGenEigenspace μ) :
    T v ∈ A.maxGenEigenspace (q * μ) := by
  simpa using ge_map (inv_ne_zero H.hq) H.TA hv

theorem kill (H : Hyp A N T q wt lo n) [IsAlgClosed K] [FiniteDimensional K V] :
    ∀ (h i : ℕ), ∀ v ∈ Gih N i h, T v = 0 := by
  intro h
  induction h with
  | zero =>
    rintro i v ⟨-, h2⟩
    have : v = 0 := by simpa using h2
    rw [this, map_zero]
  | succ h ih =>
    suffices ∀ (d i : ℕ), n ≤ i + d → ∀ v ∈ Gih N i (h + 1), T v = 0 from fun i => this n i (by omega)
    intro d
    induction d with
    | zero =>
      rintro i hi v ⟨⟨u, rfl⟩, -⟩
      rw [pow_eq_zero_of_le (by omega) H.nil, LinearMap.zero_apply, map_zero]
    | succ d ihd =>
      intro i hi v hv
      have hv' : v ∈ ⨆ μ, Gih N i (h + 1) ⊓ A.genEigenspace μ ⊤ := by
        rw [← Submodule.inf_iSup_genEigenspace (Gih_stable_A H i (h + 1)) ⊤,
          show (⨆ μ, A.genEigenspace μ ⊤) = ⊤ from iSup_maxGenEigenspace_eq_top A, inf_top_eq]
        exact hv
      refine Submodule.iSup_induction _ (motive := fun x => T x = 0) hv' (fun μ x hx => ?_) (map_zero T)
        (fun x y hx hy => by simp only [map_add, hx, hy, add_zero])
      by_cases hw : lo + 1 + ((i : ℝ) - h) / 2 ≤ wt μ
      · obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.1 (w2F H hx.1 hx.2 (by linarith))
        rw [map_add, ihd (i + 1) (by omega) a ha, ih i b hb, add_zero]
      · by_contra hT
        have h0 : x ≠ 0 := fun e => hT (by rw [e, map_zero])
        have hμ := ev_ne H hx.2 h0
        have := w1F H h i (q * μ) (T x) (Gih_stable_T H i (h + 1) x hx.1) (T_ge H hx.2) hT
        rw [wt_q H hμ] at this
        exact hw (by linarith)

theorem core (H : Hyp A N T q wt lo n) [IsAlgClosed K] [FiniteDimensional K V] : T = 0 := by
  ext v
  refine kill H n 0 v ⟨?_, ?_⟩
  · rw [pow_zero]; exact ⟨v, rfl⟩
  · show (N ^ n) v = 0
    rw [H.nil, LinearMap.zero_apply]

end core

end PhiModuleTheory.N.ComponentEigenvectors₂
end
section

open Module Module.End
open scoped Matrix

namespace PhiModuleTheory.N.PowerSumEigenvalueNorm

noncomputable def psH (m : ℕ) : (ℂ →₀ ℂ) →+ ℂ where
  toFun f := f.sum fun z a => a * z ^ m
  map_zero' := Finsupp.sum_zero_index
  map_add' f g := Finsupp.sum_add_index' (by simp) (by intros; ring)

theorem powerSum_single (m : ℕ) (z a : ℂ) : psH m (Finsupp.single z a) = a * z ^ m := by
  show (Finsupp.single z a).sum (fun z a => a * z ^ m) = _
  rw [Finsupp.sum_single_index (by simp)]

theorem ps_inj {f g : ℂ →₀ ℂ} (h : ∀ m, psH m f = psH m g) : f = g := by
  have li := (linearIndependent_monoidHom (Multiplicative ℕ) ℂ).comp (powersHom ℂ) (powersHom ℂ).injective
  rw [linearIndependent_iff] at li
  refine sub_eq_zero.1 (li (f - g) ?_)
  funext m
  have e := h m.toAdd
  rw [← sub_eq_zero, ← map_sub] at e
  rw [Pi.zero_apply, ← e, Finsupp.linearCombination_apply]
  show _ = (f - g).sum (fun z a => a * z ^ m.toAdd)
  rw [Finsupp.sum, Finsupp.sum, Finset.sum_apply]
  simp

section tr
variable {K V : Type} [Field K] [AddCommGroup V] [Module K V] [FiniteDimensional K V]

omit [FiniteDimensional K V] in
theorem coe_pow_restrict {g : End K V} {Y : Submodule K V} (h : ∀ v ∈ Y, g v ∈ Y) (c : K) :
    ∀ (j : ℕ) (x : Y), (((g.restrict h - c • 1) ^ j) x : V) = ((g - c • 1) ^ j) (x : V) := by
  intro j
  induction j with
  | zero => intro x; simp
  | succ j ih =>
    intro x
    rw [pow_succ', Module.End.mul_apply, pow_succ', Module.End.mul_apply, ← ih]
    simp [LinearMap.restrict_apply]

theorem tr_gen {f : End K V} {μ : K} {Y : Submodule K V} (hY : Y ≤ f.maxGenEigenspace μ) (m : ℕ)
    (h : ∀ v ∈ Y, (f ^ m) v ∈ Y) :
    LinearMap.trace K Y ((f ^ m).restrict h) = (finrank K Y : K) * μ ^ m := by
  set k := f.maxGenEigenspaceIndex μ
  have hk : ∀ x ∈ Y, ((f - μ • 1) ^ k) x = 0 := fun x hx => by
    have := hY hx
    rw [f.maxGenEigenspace_eq μ, Module.End.mem_genEigenspace_nat] at this
    exact this
  have hc : Commute f (μ • 1) := (Commute.one_right f).smul_right μ
  set P := ∑ i ∈ Finset.range m, f ^ i * (μ • (1 : End K V)) ^ (m - 1 - i)
  have e : f ^ m - (μ ^ m) • (1 : End K V) = P * (f - μ • 1) := by
    rw [hc.geom_sum₂_mul, smul_pow, one_pow]
  have cf : Commute (f - μ • 1) f := (Commute.refl f).sub_left hc.symm
  have cs : Commute (f - μ • 1) (μ • (1 : End K V)) := hc.sub_left (Commute.refl _)
  have hPc : Commute P (f - μ • 1) :=
    (Commute.sum_right _ _ _ fun i _ => (cf.pow_right i).mul_right (cs.pow_right _)).symm
  have hX : ((f ^ m).restrict h - (μ ^ m) • 1) ^ k = 0 := by
    ext x
    rw [coe_pow_restrict h, e, hPc.mul_pow, Module.End.mul_apply, hk x x.2, map_zero]
    rfl
  have ht : LinearMap.trace K Y ((f ^ m).restrict h - (μ ^ m) • 1) = 0 :=
    (LinearMap.isNilpotent_trace_of_isNilpotent ⟨k, hX⟩).eq_zero
  rw [map_sub, map_smul, LinearMap.trace_one, smul_eq_mul, sub_eq_zero] at ht
  rw [ht, mul_comm]

omit [FiniteDimensional K V] in
theorem pow_stab {f : End K V} {U : Submodule K V} (hU : ∀ v ∈ U, f v ∈ U) :
    ∀ (m : ℕ), ∀ v ∈ U, (f ^ m) v ∈ U := by
  intro m
  induction m with
  | zero => intro v hv; simpa using hv
  | succ m ih => intro v hv; rw [pow_succ', Module.End.mul_apply]; exact hU _ (ih v hv)

theorem tr_sub [IsAlgClosed K] {f : End K V} (U : Submodule K V) (hU : ∀ v ∈ U, f v ∈ U) (S : Finset K)
    (hS : ∀ μ ∉ S, f.maxGenEigenspace μ = ⊥) (m : ℕ) :
    WeilDeligneTheory.P.tO (f ^ m) U = ∑ μ ∈ S, (finrank K ↥(U ⊓ f.maxGenEigenspace μ) : K) * μ ^ m := by
  have hm := pow_stab hU m
  rw [WeilDeligneTheory.P.tO, dif_pos hm]
  have hmaps : ∀ μ, Set.MapsTo (f ^ m) ↑(U ⊓ f.maxGenEigenspace μ) ↑(U ⊓ f.maxGenEigenspace μ) :=
    fun μ v hv => ⟨hm v hv.1, mapsTo_maxGenEigenspace_of_comm (Commute.self_pow f m) μ hv.2⟩
  have hind : iSupIndep fun μ : S => U ⊓ f.maxGenEigenspace μ :=
    (iSupIndep.comp (f.independent_maxGenEigenspace) Subtype.val_injective).mono fun μ => inf_le_right
  have hp : U = ⨆ μ ∈ S, U ⊓ f.maxGenEigenspace μ := by
    have e1 : U = ⨆ μ, U ⊓ f.genEigenspace μ ⊤ := by
      rw [← Submodule.inf_iSup_genEigenspace hU ⊤,
        show (⨆ μ, f.genEigenspace μ ⊤) = ⊤ from iSup_maxGenEigenspace_eq_top f, inf_top_eq]
    refine e1.trans (le_antisymm (iSup_le fun μ => ?_) (iSup₂_le fun μ _ => le_iSup (fun μ => U ⊓ f.genEigenspace μ ⊤) μ))
    by_cases hμ : μ ∈ S
    · exact le_biSup (fun μ => U ⊓ f.maxGenEigenspace μ) hμ
    · rw [show f.genEigenspace μ ⊤ = ⊥ from hS μ hμ, inf_bot_eq]; exact bot_le
  rw [LinearMap.trace_eq_sum_trace_restrict_of_eq_biSup S hind hmaps U hp]
  exact Finset.sum_congr rfl fun μ _ => tr_gen inf_le_right m _

end tr

section ev
theorem fin_supp {K V : Type} [Field K] [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    (f : End K V) : ∃ S : Finset K, ∀ μ ∉ S, f.maxGenEigenspace μ = ⊥ := by
  classical
  refine ⟨f.charpoly.roots.toFinset, fun μ hμ => ?_⟩
  by_contra h
  have h1 : f.HasEigenvalue μ := (show f.HasUnifEigenvalue μ ⊤ from h).lt zero_lt_one
  rw [hasEigenvalue_iff_isRoot_charpoly] at h1
  exact hμ (Multiset.mem_toFinset.2 ((Polynomial.mem_roots (LinearMap.charpoly_monic f).ne_zero).2 h1))

theorem ev_le {k : ℕ} {B : Matrix (Fin k) (Fin k) ℂ} {C : ℝ} (hb : ∀ m : ℕ, ∀ i j, ‖(B ^ m) i j‖ ≤ C)
    {β : ℂ} {v : Fin k → ℂ} (hv : B *ᵥ v = β • v) (h0 : v ≠ 0) : ‖β‖ ≤ 1 := by
  obtain ⟨i, hi⟩ : ∃ i, v i ≠ 0 := by
    by_contra h; push Not at h; exact h0 (funext h)
  have hp : ∀ m : ℕ, (B ^ m) *ᵥ v = β ^ m • v := by
    intro m
    induction m with
    | zero => simp
    | succ m ih => rw [pow_succ, ← Matrix.mulVec_mulVec, hv, Matrix.mulVec_smul, ih, smul_smul, pow_succ']
  set D := C * ∑ j, ‖v j‖
  have hbd : ∀ m : ℕ, ‖β‖ ^ m * ‖v i‖ ≤ D := by
    intro m
    have e := congrFun (hp m) i
    simp only [Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct] at e
    rw [← norm_pow, ← norm_mul, ← e]
    calc ‖∑ j, (B ^ m) i j * v j‖ ≤ ∑ j, ‖(B ^ m) i j * v j‖ := norm_sum_le _ _
      _ ≤ ∑ j, C * ‖v j‖ := Finset.sum_le_sum fun j _ => by
          rw [norm_mul]; exact mul_le_mul_of_nonneg_right (hb m i j) (norm_nonneg _)
      _ = D := by rw [← Finset.mul_sum]
  by_contra hlt
  push Not at hlt
  obtain ⟨m, hm⟩ := pow_unbounded_of_one_lt (D / ‖v i‖) hlt
  have := hbd m
  rw [div_lt_iff₀ (norm_pos_iff.2 hi)] at hm
  linarith

theorem ev_one {k : ℕ} {B B' : Matrix (Fin k) (Fin k) ℂ} (h1 : B' * B = 1) {C C' : ℝ}
    (hb : ∀ m : ℕ, ∀ i j, ‖(B ^ m) i j‖ ≤ C) (hb' : ∀ m : ℕ, ∀ i j, ‖(B' ^ m) i j‖ ≤ C') {β : ℂ}
    (hβ : Module.End.maxGenEigenspace B.mulVecLin β ≠ ⊥) : ‖β‖ = 1 := by
  have h2 : Module.End.HasEigenvalue B.mulVecLin β :=
    (show Module.End.HasUnifEigenvalue B.mulVecLin β ⊤ from hβ).lt zero_lt_one
  obtain ⟨v, hv⟩ := h2.exists_hasEigenvector
  have e1 : B *ᵥ v = β • v := by
    have := Module.End.mem_eigenspace_iff.1 hv.1
    simpa using this
  have e2 : β • (B' *ᵥ v) = v := by
    rw [← Matrix.mulVec_smul, ← e1, Matrix.mulVec_mulVec, h1, Matrix.one_mulVec]
  have hβ0 : β ≠ 0 := by
    rintro rfl
    rw [zero_smul] at e2
    exact hv.2 e2.symm
  have e3 : B' *ᵥ v = β⁻¹ • v := by
    rw [← e2, smul_smul, inv_mul_cancel₀ hβ0, one_smul, e2]
  have a := ev_le hb e1 hv.2
  have b := ev_le hb' e3 hv.2
  rw [norm_inv] at b
  have hp : 0 < ‖β‖ := norm_pos_iff.2 hβ0
  have : 1 ≤ ‖β‖ := by
    by_contra h; push Not at h
    have := one_lt_inv_iff₀.2 ⟨hp, h⟩
    linarith
  linarith
end ev

end PhiModuleTheory.N.PowerSumEigenvalueNorm
end
section

open scoped Matrix
open Module Module.End CharactersWithLocalConditions WeilDeligneTheory

namespace PhiModuleTheory.N.FrobeniusEigenvalueNorm
variable {x : Pt} {n : ℕ}

theorem powerSum_mapDomain_mul (f : ℂ →₀ ℂ) (z : ℂ) (m : ℕ) :
    PowerSumEigenvalueNorm.psH m (f.mapDomain (· * z)) = PowerSumEigenvalueNorm.psH m f * z ^ m := by
  simp only [PowerSumEigenvalueNorm.psH, AddMonoidHom.coe_mk, ZeroHom.coe_mk]
  rw [Finsupp.sum_mapDomain_index (by simp) (by intros; ring), Finsupp.sum_mul]
  exact Finsupp.sum_congr fun b _ => by ring

theorem deg_pow {F : G} (hF : F ∈ x.W) : ∀ m : ℕ, deg x.k x.P (F ^ m) = m * deg x.k x.P F := by
  intro m
  induction m with
  | zero => simpa using (weil.ker x 1 x.W.one_mem).1.2 (LocalInertiaGroup x.k x.P).one_mem
  | succ m ih =>
    rw [pow_succ, weil.mul x _ (x.W.pow_mem hF m) _ hF, ih]; push_cast; ring

theorem nrm_pow {F : G} (hF : F ∈ x.W) (hd : deg x.k x.P F = -1) (s : ℝ) (m : ℕ) :
    nrm x.k x.P s (F ^ m) = ((x.q : ℂ) ^ (-(s : ℂ))) ^ m := by
  rw [nrm, deg_pow hF, hd, ← Complex.cpow_nat_mul]
  congr 1; push_cast; ring

theorem irr_ps (a : BoundedIrreducibleWeilCharacter x.k x.P) (F : x.W) : ∃ fa : ℂ →₀ ℂ, (∀ z ∈ fa.support, ‖z‖ = 1) ∧
    ∀ m : ℕ, a.1 ((F ^ m : x.W) : G) = PowerSumEigenvalueNorm.psH m fa := by
  classical
  obtain ⟨k, ρ, -, -, ⟨C, hC⟩, he⟩ := a.2
  obtain ⟨S, hS⟩ := PowerSumEigenvalueNorm.fin_supp (WeilDeligneTheory.P.L (ρ F))
  refine ⟨∑ β ∈ S, Finsupp.single β (finrank ℂ ↥(⊤ ⊓ (WeilDeligneTheory.P.L (ρ F)).maxGenEigenspace β) : ℂ), ?_, ?_⟩
  · intro z hz
    obtain ⟨β, -, hβ⟩ := Finset.mem_biUnion.1 (Finsupp.support_finsetSum hz)
    have hz' := Finsupp.support_single_subset hβ
    rw [Finset.mem_singleton] at hz'
    subst hz'
    have hne : (finrank ℂ ↥(⊤ ⊓ (WeilDeligneTheory.P.L (ρ F)).maxGenEigenspace z) : ℂ) ≠ 0 := by
      intro h0; rw [h0, Finsupp.single_zero] at hβ; simp at hβ
    refine PowerSumEigenvalueNorm.ev_one (B := ρ F) (B' := ρ F⁻¹) (by rw [← map_mul, inv_mul_cancel, map_one])
      (C := C) (C' := C) (fun m i j => by rw [← map_pow]; exact hC _ i j)
      (fun m i j => by rw [← map_pow]; exact hC _ i j) fun hb => hne ?_
    rw [hb, inf_bot_eq, finrank_bot, Nat.cast_zero]
  · intro m
    rw [he, ch, WeilDeligneTheory.subgroupExtendByZero_coe, map_pow, ← WeilDeligneTheory.P.L_trace, WeilDeligneTheory.P.L_pow, ← WeilDeligneTheory.P.traceOn_top,
      PowerSumEigenvalueNorm.tr_sub ⊤ (fun _ _ => Submodule.mem_top) S hS, map_sum]
    exact Finset.sum_congr rfl fun β _ => (PowerSumEigenvalueNorm.powerSum_single m β _).symm

theorem pf (V : WeilDeligneRep₂ x.k x.P ℂ n) (F : x.W) (hd : deg x.k x.P F = -1) {j : ℕ} {μ : ℂ} {v : Fin n → ℂ}
    (h1 : v ∈ WeilDeligneTheory.P.KerInfRangePow₂ (WeilDeligneTheory.P.L V.N) j) (h2 : v ∉ WeilDeligneTheory.P.KerInfRangePow₂ (WeilDeligneTheory.P.L V.N) (j + 1))
    (h3 : v ∈ (WeilDeligneTheory.P.L (V.ρ F)).maxGenEigenspace μ) :
    ∃ e ∈ V.par, e.1.2 = j ∧ ‖μ‖ = (x.q : ℝ) ^ (-(e.2 + (j : ℝ) / 2)) := by
  classical
  set f := WeilDeligneTheory.P.L (V.ρ F)
  obtain ⟨S, hS⟩ := PowerSumEigenvalueNorm.fin_supp f
  have hst : ∀ i, ∀ v ∈ WeilDeligneTheory.P.KerInfRangePow₂ (WeilDeligneTheory.P.L V.N) i, f v ∈ WeilDeligneTheory.P.KerInfRangePow₂ (WeilDeligneTheory.P.L V.N) i := fun i =>
    WeilDeligneTheory.P.stable_kerInfRangePow (WeilDeligneTheory.P.rel V F) (WeilDeligneTheory.P.nu_ne ℂ x _) i
  set d : ℂ → ℂ := fun μ => (finrank ℂ ↥(WeilDeligneTheory.P.KerInfRangePow₂ (WeilDeligneTheory.P.L V.N) j ⊓ f.maxGenEigenspace μ) : ℂ) -
    finrank ℂ ↥(WeilDeligneTheory.P.KerInfRangePow₂ (WeilDeligneTheory.P.L V.N) (j + 1) ⊓ f.maxGenEigenspace μ)
  set Lf : ℂ →₀ ℂ := ∑ μ ∈ S, Finsupp.single μ (d μ)
  have hL : ∀ m : ℕ, V.prim j ((F ^ m : x.W) : G) = PowerSumEigenvalueNorm.psH m Lf := by
    intro m
    rw [WeilDeligneTheory.P.prim_eq, map_pow, WeilDeligneTheory.P.L_pow, WeilDeligneTheory.P.pr, PowerSumEigenvalueNorm.tr_sub _ (hst j) S hS,
      PowerSumEigenvalueNorm.tr_sub _ (hst (j + 1)) S hS, map_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun μ _ => by rw [PowerSumEigenvalueNorm.powerSum_single]; ring
  obtain ⟨m0, hB⟩ := WeilDeligneTheory.P.isSmoothCharacterBounded_prim V j
  have hdec := hB.dec weil
  choose fa hfa1 hfa2 using fun a : BoundedIrreducibleWeilCharacter x.k x.P => irr_ps a F
  set z : ℝ → ℂ := fun s => (x.q : ℂ) ^ (-(s : ℂ))
  set D := dec x.k x.P (V.prim j)
  set Rf : ℂ →₀ ℂ := (D.map fun c => (fa c.1).mapDomain (· * z c.2)).sum
  have hR : ∀ m : ℕ, V.prim j ((F ^ m : x.W) : G) = PowerSumEigenvalueNorm.psH m Rf := by
    intro m
    rw [← hdec, WeilDeligneTheory.multiset_map_sum_apply₃, map_multiset_sum, Multiset.map_map]
    congr 1
    refine Multiset.map_congr rfl fun c _ => ?_
    simp only [Function.comp_apply, Pi.mul_apply]
    rw [hfa2, powerSum_mapDomain_mul, SubgroupClass.coe_pow, nrm_pow F.2 hd]
  have hLR := PowerSumEigenvalueNorm.ps_inj fun m => (hL m).symm.trans (hR m)
  have hv0 : v ≠ 0 := fun h => h2 (h ▸ Submodule.zero_mem _)
  have hμS : μ ∈ S := by
    by_contra h
    have := hS μ h
    rw [this, Submodule.mem_bot] at h3
    exact hv0 h3
  have hlt : WeilDeligneTheory.P.KerInfRangePow₂ (WeilDeligneTheory.P.L V.N) (j + 1) ⊓ f.maxGenEigenspace μ <
      WeilDeligneTheory.P.KerInfRangePow₂ (WeilDeligneTheory.P.L V.N) j ⊓ f.maxGenEigenspace μ :=
    lt_of_le_of_ne (inf_le_inf_right _ (WeilDeligneTheory.P.kk_succ_le₂ _ j)) fun e => h2 (by
      have : v ∈ WeilDeligneTheory.P.KerInfRangePow₂ (WeilDeligneTheory.P.L V.N) j ⊓ f.maxGenEigenspace μ := ⟨h1, h3⟩
      rw [← e] at this; exact this.1)
  have hd0 : d μ ≠ 0 := by
    have := Submodule.finrank_lt_finrank_of_lt hlt
    simp only [d, sub_ne_zero]
    exact_mod_cast this.ne'
  have hLμ : Lf μ = d μ := by
    rw [Finsupp.finsetSum_apply, Finset.sum_eq_single μ (fun b _ hb => by simp [hb])
      (fun h => (h hμS).elim), Finsupp.single_eq_same]
  have hRμ : Rf μ ≠ 0 := by rw [← hLR, hLμ]; exact hd0
  obtain ⟨c, hc, hc0⟩ : ∃ c ∈ D, ((fa c.1).mapDomain (· * z c.2)) μ ≠ 0 := by
    by_contra h
    push Not at h
    refine hRμ ?_
    rw [show Rf μ = Finsupp.applyAddHom μ Rf from rfl, map_multiset_sum, Multiset.map_map]
    exact Multiset.sum_eq_zero fun y hy => by
      obtain ⟨c, hc, rfl⟩ := Multiset.mem_map.1 hy; exact h c hc
  obtain ⟨β, hβ, hβμ⟩ := Finset.mem_image.1 (Finsupp.mapDomain_support (Finsupp.mem_support_iff.2 hc0))
  have hjn : j < n := by
    by_contra h
    push Not at h
    obtain ⟨u, hu⟩ := h1.2
    rw [pow_eq_zero_of_le h (WeilDeligneTheory.P.N_pow V), LinearMap.zero_apply] at hu
    exact hv0 hu.symm
  refine ⟨((c.1, j), c.2 - (j : ℝ) / 2), ?_, rfl, ?_⟩
  · exact Multiset.mem_sum.2 ⟨j, Finset.mem_range.2 hjn, Multiset.mem_map.2 ⟨c, hc, rfl⟩⟩
  · have hq : (0 : ℝ) < x.q := by have := (weil.phi x).2.2.1; exact_mod_cast (by omega : 0 < x.q)
    rw [← hβμ, norm_mul, hfa1 _ β hβ, one_mul]
    show ‖((x.q : ℕ) : ℂ) ^ (-(c.2 : ℂ))‖ = _
    rw [← Complex.ofReal_natCast, Complex.norm_cpow_eq_rpow_re_of_pos hq]
    congr 1; simp

end PhiModuleTheory.N.FrobeniusEigenvalueNorm
end
section

open Polynomial

namespace PhiModuleTheory.N.PolynomialExponentialCommute
variable {K A : Type} [Field K] [Ring A] [Algebra K A]

theorem aeval_split (N : A) (p : K[X]) :
    aeval N p = algebraMap K A (p.coeff 0) + N * aeval N p.divX := by
  conv_lhs => rw [← X_mul_divX_add p]
  rw [map_add, map_mul, aeval_X, aeval_C, add_comm]

theorem comm_of_aeval {N T : A} {k : ℕ} (hN : N ^ k = 0) (f : K[X]) (h0 : f.coeff 0 = 0)
    (h1 : f.coeff 1 ≠ 0) (hT : Commute T (aeval N f)) : Commute T N := by
  have hf : f = X * f.divX := by
    have := X_mul_divX_add f
    rw [h0, map_zero, add_zero] at this
    exact this.symm
  have hg : f.divX.coeff 0 = f.coeff 1 := by rw [coeff_divX]
  have key : ∀ d i : ℕ, k ≤ i + d → ∀ p : K[X], Commute T (N ^ i * aeval N p) := by
    intro d
    induction d with
    | zero =>
      intro i hi p
      rw [pow_eq_zero_of_le (by omega) hN, zero_mul]; exact Commute.zero_right T
    | succ d ih =>
      intro i hi p
      have hi1 := ih (i + 1) (by omega)
      have cNi : Commute T (N ^ i) := by
        have e : (aeval N f) ^ i = (f.coeff 1) ^ i • N ^ i + N ^ (i + 1) * aeval N (f.divX ^ i).divX := by
          conv_lhs => rw [← map_pow, hf, mul_pow, map_mul, map_pow, aeval_X, aeval_split N (f.divX ^ i),
            coeff_zero_eq_eval_zero, eval_pow, ← coeff_zero_eq_eval_zero, hg, mul_add,
            Algebra.algebraMap_eq_smul_one, mul_smul_comm, mul_one]
          rw [pow_succ, mul_assoc]
        have c1 : Commute T ((f.coeff 1) ^ i • N ^ i) := by
          have := (hT.pow_right i).sub_right (hi1 (f.divX ^ i).divX)
          rwa [e, add_sub_cancel_right] at this
        have := c1.smul_right ((f.coeff 1) ^ i)⁻¹
        rwa [smul_smul, inv_mul_cancel₀ (pow_ne_zero _ h1), one_smul] at this
      rw [aeval_split N p, mul_add, Algebra.algebraMap_eq_smul_one, mul_smul_comm, mul_one, ← mul_assoc,
        ← pow_succ]
      exact (cNi.smul_right _).add_right (hi1 _)
  simpa using key k 1 (by omega) 1

theorem comm_exp {n : ℕ} [CharZero K] {N T : Matrix (Fin n) (Fin n) K} (hN : IsNilpotent N) {s : K}
    (hs : s ≠ 0) (hT : Commute T (_root_.IsNilpotent.exp (s • N))) : Commute T N := by
  obtain ⟨k, hk⟩ := hN
  have hk2 : N ^ (k + 2) = 0 := by rw [pow_add, hk, zero_mul]
  have hk2' : (s • N) ^ (k + 2) = 0 := by rw [_root_.smul_pow, hk2, smul_zero]
  set f : K[X] := ∑ i ∈ Finset.range (k + 2), monomial i (((i.factorial : K))⁻¹ * s ^ i) - 1
  have hE : aeval N f = _root_.IsNilpotent.exp (s • N) - 1 := by
    rw [IsNilpotent.exp_eq_sum hk2']
    simp only [f, map_sub, _root_.map_sum, aeval_monomial, map_one]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    ext a b
    simp only [_root_.Matrix.mul_apply, Matrix.smul_apply, _root_.smul_pow, Matrix.algebraMap_matrix_apply]
    rw [Finset.sum_eq_single a (fun c _ hc => by simp [_root_.Ne.symm hc]) (by simp)]
    simp only [if_true, smul_eq_mul, Rat.smul_def, Rat.cast_inv, Rat.cast_natCast, Algebra.algebraMap_self,
      RingHom.id_apply]
    ring
  have h0 : f.coeff 0 = 0 := by
    simp [f, coeff_monomial]
  have h1 : f.coeff 1 = s := by
    simp [f, coeff_monomial, coeff_one]
  exact comm_of_aeval hk2 f h0 (h1 ▸ hs) (by rw [hE]; exact hT.sub_right (Commute.one_right T))

end PhiModuleTheory.N.PolynomialExponentialCommute
end
section

open CharactersWithLocalConditions AutomorphyLiftingStatement WeilDeligneTheory

namespace PhiModuleTheory.N.ComponentEigenvectors₃
variable {x : Pt} {l n : ℕ} [Fact l.Prime]

theorem deg_one : deg x.k x.P 1 = 0 := (weil.ker x 1 x.W.one_mem).1.2 (LocalInertiaGroup x.k x.P).one_mem

theorem t_pow {t : G → Ql l} (ht : ∀ a ∈ LocalInertiaGroup x.k x.P, ∀ b ∈ LocalInertiaGroup x.k x.P, t (a * b) = t a + t b)
    {a : G} (ha : a ∈ LocalInertiaGroup x.k x.P) : ∀ j : ℕ, t (a ^ j) = j * t a := by
  intro j
  induction j with
  | zero =>
    have := ht 1 (LocalInertiaGroup x.k x.P).one_mem 1 (LocalInertiaGroup x.k x.P).one_mem
    rw [mul_one] at this
    simp only [pow_zero, CharP.cast_eq_zero, zero_mul]
    linear_combination -this
  | succ j ih =>
    rw [pow_succ, ht _ ((LocalInertiaGroup x.k x.P).pow_mem ha j) _ ha, ih]; push_cast; ring

theorem setup {r : G → Mat n (Ql l)} {V : WeilDeligneRep₂ x.k x.P (Ql l) n} (hl : (l : Zb) ∉ x.P)
    (hV : IsAttachedWeilDeligne x.k x.P r V) {T : Mat n (Ql l)} (hT : ∀ g ∈ x.D, T * r g = eps l g • (r g * T)) :
    ∃ F : x.W, deg x.k x.P (F : G) = -1 ∧ T * V.ρ F = ((x.q : Ql l))⁻¹ • (V.ρ F * T) ∧ Commute T V.N := by
  obtain ⟨F, t, hF, ht, hr⟩ := hV
  have hFW : F ∈ x.W := by
    have : F⁻¹ ∈ x.W := Subgroup.subset_closure hF
    simpa using x.W.inv_mem this
  have hd1 : deg x.k x.P F⁻¹ = 1 := ((weil.ker x F⁻¹ (x.W.inv_mem hFW)).2).2 hF
  have hd : deg x.k x.P F = -1 := by
    have := weil.mul x F hFW F⁻¹ (x.W.inv_mem hFW)
    rw [mul_inv_cancel, deg_one, hd1] at this
    linarith
  have t1 : t 1 = 0 := by simpa using t_pow ht.1 (LocalInertiaGroup x.k x.P).one_mem 0
  have rF : r F = V.ρ ⟨F, hFW⟩ := by
    have := hr 1 1 (LocalInertiaGroup x.k x.P).one_mem ⟨F, hFW⟩ (by simp)
    rwa [t1, zero_smul, IsNilpotent.exp_zero, mul_one] at this
  have epsF : eps l F = ((x.q : Ql l))⁻¹ := by
    have e := GaloisComparison.eps_mul l F F⁻¹
    rw [mul_inv_cancel, GaloisComparison.eps_one, LocalLiftingRing.B.eps_frob x.max hl hF] at e
    exact eq_inv_of_mul_eq_one_left e.symm
  refine ⟨⟨F, hFW⟩, hd, ?_, ?_⟩
  · have := hT F ((weil.le x).2 hFW)
    rwa [rF, epsF] at this
  obtain ⟨a, haI, hta⟩ := ht.2.2
  obtain ⟨Nf, hNf, hρ⟩ := V.smooth
  have : Finite (G ⧸ Gal Nf) := Subgroup.quotient_finite_of_isOpen _ (isOpen_Gal Nf)
  have : (Gal Nf).FiniteIndex := Subgroup.finiteIndex_of_finite_quotient
  set m := (Gal Nf).normalCore.index
  have hm : m ≠ 0 := Subgroup.FiniteIndex.index_ne_zero
  have hσN : a ^ m ∈ Gal Nf := Subgroup.normalCore_le _ ((Gal Nf).normalCore.pow_index_mem a)
  have hσI : a ^ m ∈ LocalInertiaGroup x.k x.P := (LocalInertiaGroup x.k x.P).pow_mem haI m
  have hσW : a ^ m ∈ x.W := (weil.le x).1 hσI
  have htσ : t (a ^ m) ≠ 0 := by
    rw [t_pow ht.1 haI]
    exact mul_ne_zero (Nat.cast_ne_zero.2 hm) hta
  have rσ : r (a ^ m) = IsNilpotent.exp (t (a ^ m) • V.N) := by
    have := hr 0 (a ^ m) hσI ⟨a ^ m, hσW⟩ (by simp)
    rwa [hρ ⟨a ^ m, hσW⟩ hσI hσN, one_mul] at this
  have epsσ : eps l (a ^ m) = 1 := LocalLiftingRing.B.cyclotomicChar_eq_one_of_mem_inertia x.max hl hσI.1
  have := hT (a ^ m) ((weil.le x).2 hσW)
  rw [epsσ, one_smul, rσ] at this
  exact PolynomialExponentialCommute.comm_exp V.nil htσ this

end PhiModuleTheory.N.ComponentEigenvectors₃
end
section

open scoped Matrix
open CharactersWithLocalConditions AutomorphyLiftingStatement WeilDeligneTheory

namespace PhiModuleTheory.N
namespace ComponentEigenvectors₄
variable {x : Pt} {l n : ℕ} [Fact l.Prime]

theorem map_entry (ι : Ql l ≃+* ℂ) {X Y Z : Mat n (Ql l)} {c : Ql l} (h : X * Y = c • (Z * X)) :
    X.map ι * Y.map ι = ι c • (Z.map ι * X.map ι) := by
  ext i j
  have := congrArg (fun M : Mat n (Ql l) => ι (M i j)) h
  simpa [Matrix.mul_apply, map_sum] using this

end ComponentEigenvectors₄
open ComponentEigenvectors₄ in
theorem sgs : ∀ (l n : ℕ) [Fact l.Prime], SGs l n := by
  intro l n _ x ι r c hl _ hWD _ _ hsmall T hT
  have hV : IsAttachedWeilDeligne x.k x.P r (wd x.k x.P r) := Classical.epsilon_spec hWD
  obtain ⟨F, hd, hTA, hTN⟩ := ComponentEigenvectors₃.setup hl hV hT
  set V := wd x.k x.P r
  set V' := V.map ι.toRingHom
  have hq1 : (1 : ℝ) < x.q := by have := (weil.phi x).2.2.1; exact_mod_cast this
  have q0 : (x.q : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (by have := (weil.phi x).2.2.1; omega)
  have eA : V'.ρ F = (V.ρ F).map ι := rfl
  have eN : V'.N = V.N.map ι := rfl
  have H : ComponentEigenvectors₂.Hyp (WeilDeligneTheory.P.L (V'.ρ F)) (WeilDeligneTheory.P.L V'.N) (WeilDeligneTheory.P.L (T.map ι)) (x.q : ℂ)
      (fun μ => -Real.logb x.q ‖μ‖) (-c - 1 / 2) n := by
    refine ⟨q0, ?_, ?_, ?_, ?_, ?_, WeilDeligneTheory.P.N_pow V', ?_⟩
    · have e := WeilDeligneTheory.P.rel V' F
      rw [hd, zpow_neg_one] at e
      rw [e, smul_smul, mul_inv_cancel₀ q0, one_smul]
    · have e := map_entry ι hTA
      rw [map_inv₀, map_natCast] at e
      rw [eA, ← WeilDeligneTheory.P.L_mul, e, WeilDeligneTheory.P.L_smul, WeilDeligneTheory.P.L_mul]
    · have e := map_entry ι (c := 1) (by simpa using hTN.eq)
      rw [map_one, one_smul] at e
      show WeilDeligneTheory.P.L (T.map ι) * WeilDeligneTheory.P.L V'.N = WeilDeligneTheory.P.L V'.N * WeilDeligneTheory.P.L (T.map ι)
      rw [eN, ← WeilDeligneTheory.P.L_mul, e, WeilDeligneTheory.P.L_mul]
    · intro v hv
      have e : V'.ρ F⁻¹ * V'.ρ F = 1 := by rw [← map_mul, inv_mul_cancel, map_one]
      have := congrArg (WeilDeligneTheory.P.L (V'.ρ F⁻¹)) hv
      rw [map_zero, ← Module.End.mul_apply, ← WeilDeligneTheory.P.L_mul, e] at this
      simpa [WeilDeligneTheory.P.L] using this
    · intro μ hμ
      have hq : (0 : ℝ) < x.q := by linarith
      rw [norm_mul, norm_inv, Complex.norm_natCast, Real.logb_mul (inv_ne_zero hq.ne') (norm_ne_zero_iff.2 hμ),
        Real.logb_inv, Real.logb_self_eq_one hq1]
      ring
    · intro j μ v h1 h2 h3
      obtain ⟨e, he, hej, hμ⟩ := FrobeniusEigenvalueNorm.pf V' F hd h1 h2 h3
      have hs := abs_lt.1 (hsmall (e.1, e.2 + c) (Multiset.mem_map.2 ⟨e, he, rfl⟩))
      have hw : -Real.logb x.q ‖μ‖ = e.2 + (j : ℝ) / 2 := by
        rw [hμ, Real.logb_rpow (by linarith) hq1.ne']; ring
      rw [hw]
      simp only at hs
      constructor <;> linarith [hs.1, hs.2]
  have h0 := ComponentEigenvectors₂.core H
  ext i j
  have e : T.map ι = 0 := WeilDeligneTheory.P.L_inj (by rw [h0]; exact (map_zero _).symm)
  have := congrFun (congrFun e i) j
  simpa using this

end PhiModuleTheory.N
end
section

end
