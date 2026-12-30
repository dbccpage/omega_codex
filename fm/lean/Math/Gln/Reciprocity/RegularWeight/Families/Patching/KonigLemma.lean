import Mathlib.CategoryTheory.CofilteredSystem
import Gln.ForMathlib.Compatibility.ShortNames
import Mathlib.CategoryTheory.Functor.OfSequence
import Mathlib.RingTheory.AdicCompletion.Basic
import Mathlib.Data.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.RingTheory.LocalRing.ResidueField.Basic
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
import Gln.Functoriality.SmallRank.PadicHodgeTheory.CrystallineLiftingRings.Statement
import Gln.Functoriality.SmallRank.PadicHodgeTheory.TameInertiaWeights.EmbeddingsKrasner
import Gln.Functoriality.SmallRank.PadicHodgeTheory.AdmissibleRepresentations.DecompositionGroup
import Gln.Reciprocity.RegularWeight.Statements.WeightChange.EulerLengths
import Mathlib
import Gln.Reciprocity.RegularWeight.HeckeAlgebras.IwahoriHecke.RelationsAndIntertwiners
import Mathlib.Algebra.MvPolynomial.Funext
import Gln.Functoriality.SmallRank.GaloisRepresentations.LocalLiftingRings.UniversalProperty
import Mathlib.RingTheory.Localization.Ideal
import Mathlib.RingTheory.KrullDimension.Basic
import Mathlib.RingTheory.Localization.Away.Basic
import Mathlib.RingTheory.Length
import Mathlib.RingTheory.Localization.AtPrime.Basic
import Mathlib.Algebra.Module.LocalizedModule.Basic
import Gln.Reciprocity.RegularWeight.Families.Patching.FiniteSlopeFunctor
import Mathlib.Data.Set.Card
import Mathlib.RingTheory.Noetherian.Basic
section

namespace ChangeOfWeight.KonigSequenceLemma
open CategoryTheory

theorem konigSeq (X : ℕ → Type) [∀ n, Finite (X n)] [∀ n, Nonempty (X n)]
    (f : ∀ n, X (n + 1) → X n) : ∃ x : ∀ n, X n, ∀ n, f n (x (n + 1)) = x n := by
  let F : ℕᵒᵖ ⥤ Type := Functor.ofOpSequence (X := X) (fun n => TypeCat.ofHom (f n))
  have : ∀ j : ℕᵒᵖ, Finite (F.obj j) := fun j => (inferInstance : Finite (X j.unop))
  have : ∀ j : ℕᵒᵖ, Nonempty (F.obj j) := fun j => (inferInstance : Nonempty (X j.unop))
  obtain ⟨s, hs⟩ := nonempty_sections_of_finite_inverse_system F
  refine ⟨fun n => s (Opposite.op n), fun n => ?_⟩
  have := hs (homOfLE (Nat.le_succ n)).op
  rw [Functor.ofOpSequence_map_homOfLE_succ] at this
  exact this

end ChangeOfWeight.KonigSequenceLemma
end
section

namespace ChangeOfWeight.CompatibleFamilyCombination
variable {A : Type} [CommRing A] {B : Type} [CommRing B] (σ : A →+* B) (m : Ideal A)
  {V : ℕ → Type} [∀ l, AddCommGroup (V l)] [∀ l, Module B (V l)]

def Cmp (t : ∀ l, V (l + 1) →ₗ[B] V l) (y : ∀ l, V l) : Prop := ∀ l, t l (y (l + 1)) = y l

def comb {ι : Type} [Fintype ι] (g : ι → ∀ l, V l) (c : ι → A) : ∀ l, V l := fun l => ∑ i, σ (c i) • g i l

theorem comb_cmp (t : ∀ l, V (l + 1) →ₗ[B] V l) {ι : Type} [Fintype ι] (g : ι → ∀ l, V l)
    (hg : ∀ i, Cmp t (g i)) (c : ι → A) : Cmp t (comb σ g c) := by
  intro l
  simp only [comb]
  rw [map_sum]
  exact Finset.sum_congr rfl fun i _ => by rw [LinearMap.map_smul, hg i l]

theorem comb_eq {ι : Type} [Fintype ι] (hkill : ∀ l, ∀ a ∈ m ^ l, ∀ v : V l, σ a • v = 0) (g : ι → ∀ l, V l)
    (l : ℕ) (c c' : ι → A) (h : ∀ i, c i - c' i ∈ m ^ l) : comb σ g c l = comb σ g c' l := by
  simp only [comb]
  refine Finset.sum_congr rfl fun i _ => ?_
  have := hkill l _ (h i) (g i l)
  rwa [map_sub, sub_smul, sub_eq_zero] at this

theorem closeC [IsAdicComplete m A] (hfin : ∀ l, Finite (A ⧸ m ^ l))
    (t : ∀ l, V (l + 1) →ₗ[B] V l) (hkill : ∀ l, ∀ a ∈ m ^ l, ∀ v : V l, σ a • v = 0)
    {ι : Type} [Fintype ι] (g : ι → ∀ l, V l) (hg : ∀ i, Cmp t (g i)) (y : ∀ l, V l) (hy : Cmp t y)
    (J : Set (ι → A)) (k : ℕ) (hJ : ∀ c c', (∀ i, c i - c' i ∈ m ^ k) → c ∈ J → c' ∈ J)
    (h : ∀ l, ∃ c ∈ J, comb σ g c l = y l) : ∃ c ∈ J, ∀ l, comb σ g c l = y l := by
  classical
  let X : ℕ → Type := fun l => {ξ : ι → A ⧸ m ^ l //
    ∃ c ∈ J, (∀ i, Ideal.Quotient.mk _ (c i) = ξ i) ∧ comb σ g c l = y l}
  have hX1 : ∀ l, Finite (X l) := fun l => by have := hfin l; exact Subtype.finite
  have hX2 : ∀ l, Nonempty (X l) := fun l => by
    obtain ⟨c, hc, e⟩ := h l
    exact ⟨⟨fun i => Ideal.Quotient.mk _ (c i), c, hc, fun i => rfl, e⟩⟩
  have hle : ∀ l, m ^ (l + 1) ≤ m ^ l := fun l => Ideal.pow_le_pow_right (Nat.le_succ l)
  let f : ∀ l, X (l + 1) → X l := fun l ξ => ⟨fun i => Ideal.Quotient.factor (hle l) (ξ.1 i), by
    obtain ⟨c, hc, h1, h2⟩ := ξ.2
    refine ⟨c, hc, fun i => ?_, ?_⟩
    · show _ = Ideal.Quotient.factor (hle l) (ξ.1 i)
      rw [← h1 i]; rfl
    · rw [← comb_cmp σ t g hg c l, h2, hy l]⟩
  obtain ⟨ξ, hξ⟩ := KonigSequenceLemma.konigSeq X f
  choose a ha using fun l i => Ideal.Quotient.mk_surjective ((ξ l).1 i)
  have h1 : ∀ l i, a (l + 1) i - a l i ∈ m ^ l := fun l i => by
    rw [← Ideal.Quotient.eq, ha l i, ← hξ l]
    change _ = Ideal.Quotient.factor (hle l) ((ξ (l + 1)).1 i)
    rw [← ha (l + 1) i]; rfl
  have h2 : ∀ l d i, a (l + d) i - a l i ∈ m ^ l := fun l d i => by
    induction d with
    | zero => simp
    | succ d ih =>
      have := Ideal.pow_le_pow_right (Nat.le_add_right l d) (h1 (l + d) i)
      have e : a (l + (d + 1)) i - a l i = (a (l + d + 1) i - a (l + d) i) + (a (l + d) i - a l i) := by
        rw [← add_assoc]; ring
      rw [e]; exact Ideal.add_mem _ this ih
  have e : ∀ l, (m ^ l • ⊤ : Submodule A A) = m ^ l := fun l => by
    rw [Ideal.smul_eq_mul, Ideal.mul_top]
  have hL : ∀ i, ∃ L : A, ∀ l, a l i - L ∈ m ^ l := fun i => by
    obtain ⟨L, hL⟩ := IsPrecomplete.prec (I := m) inferInstance (f := fun l => a l i) (by
      intro l n hln
      rw [SModEq.sub_mem, e]
      obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hln
      have := (Ideal.neg_mem_iff _).2 (h2 l d i)
      rwa [neg_sub] at this)
    exact ⟨L, fun l => by have := hL l; rwa [SModEq.sub_mem, e] at this⟩
  choose L hL using hL
  have hw : ∀ l, ∃ c ∈ J, (∀ i, L i - c i ∈ m ^ l) ∧ comb σ g c l = y l := fun l => by
    obtain ⟨c, hc, h3, h4⟩ := (ξ l).2
    refine ⟨c, hc, fun i => ?_, h4⟩
    have h5 : c i - a l i ∈ m ^ l := by rw [← Ideal.Quotient.eq, h3 i, ha l i]
    have e2 : L i - c i = -((a l i - L i) + (c i - a l i)) := by ring
    rw [e2]; exact (Ideal.neg_mem_iff _).2 (Ideal.add_mem _ (hL i l) h5)
  refine ⟨L, ?_, fun l => ?_⟩
  · obtain ⟨c, hc, h3, -⟩ := hw k
    exact hJ c L (fun i => by have := (Ideal.neg_mem_iff _).2 (h3 i); rwa [neg_sub] at this) hc
  · obtain ⟨c, -, h3, h4⟩ := hw l
    rw [comb_eq σ m hkill g l L c h3, h4]

end ChangeOfWeight.CompatibleFamilyCombination
end
section

open scoped Matrix

noncomputable section
namespace ChangeOfWeight
namespace BlockRestrictionGalois
variable {m : ℕ} {R : Type} [CommRing R]

theorem toBlocks11_mul₂ (X Y : Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) R) :
    (X * Y).toBlocks₁₁ = X.toBlocks₁₁ * Y.toBlocks₁₁ + X.toBlocks₁₂ * Y.toBlocks₂₁ := by
  conv_lhs => rw [← Matrix.fromBlocks_toBlocks X, ← Matrix.fromBlocks_toBlocks Y]
  rw [Matrix.fromBlocks_multiply, Matrix.toBlocks_fromBlocks₁₁]

theorem toBlocks12_mul (X Y : Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) R) :
    (X * Y).toBlocks₁₂ = X.toBlocks₁₁ * Y.toBlocks₁₂ + X.toBlocks₁₂ * Y.toBlocks₂₂ := by
  conv_lhs => rw [← Matrix.fromBlocks_toBlocks X, ← Matrix.fromBlocks_toBlocks Y]
  rw [Matrix.fromBlocks_multiply, Matrix.toBlocks_fromBlocks₁₂]

theorem toBlocks22_mul₃ (X Y : Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) R) :
    (X * Y).toBlocks₂₂ = X.toBlocks₂₁ * Y.toBlocks₁₂ + X.toBlocks₂₂ * Y.toBlocks₂₂ := by
  conv_lhs => rw [← Matrix.fromBlocks_toBlocks X, ← Matrix.fromBlocks_toBlocks Y]
  rw [Matrix.fromBlocks_multiply, Matrix.toBlocks_fromBlocks₂₂]

theorem toBlocks11_one₂ : (1 : Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) R).toBlocks₁₁ = 1 := by
  rw [← Matrix.fromBlocks_one, Matrix.toBlocks_fromBlocks₁₁]

theorem toBlocks22_one : (1 : Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) R).toBlocks₂₂ = 1 := by
  rw [← Matrix.fromBlocks_one, Matrix.toBlocks_fromBlocks₂₂]

theorem detUnit [IsLocalRing R] {n : Type} [Fintype n] [DecidableEq n] (A : Matrix n n R)
    (h : ∀ i j, (A - 1) i j ∈ IsLocalRing.maximalIdeal R) : IsUnit A.det := by
  have hA : A.map (IsLocalRing.residue R) = 1 := by
    ext i j
    have := (IsLocalRing.residue_eq_zero_iff _).2 (h i j)
    rw [Matrix.sub_apply, map_sub, sub_eq_zero] at this
    rw [Matrix.map_apply, this, Matrix.one_apply, Matrix.one_apply]
    split_ifs <;> simp
  have h1 : IsLocalRing.residue R A.det = 1 := by
    rw [RingHom.map_det, RingHom.mapMatrix_apply, hA, Matrix.det_one]
  by_contra hn
  have : A.det ∈ IsLocalRing.maximalIdeal R := hn
  rw [← IsLocalRing.residue_eq_zero_iff, h1] at this
  exact one_ne_zero this

theorem mapMul {S F : Type} [CommRing S] [FunLike F R S] [RingHomClass F R S] (f : F) {n : Type} [Fintype n]
    (M N : Matrix n n R) : (M * N).map f = M.map f * N.map f :=
  Matrix.map_mul (f := (f : R →+* S))

theorem unitsMap {S F : Type} [CommRing S] [FunLike F R S] [RingHomClass F R S] (f : F) {n : Type} [Fintype n]
    [DecidableEq n] (M N : Matrix n n R) (h1 : M * N = 1) (h2 : N * M = 1) :
    ∃ β : Matrix.GeneralLinearGroup n S, β.val = M.map f :=
  ⟨⟨M.map f, N.map f, by rw [← mapMul, h1]; exact Matrix.map_one _ (map_zero f) (map_one f),
    by rw [← mapMul, h2]; exact Matrix.map_one _ (map_zero f) (map_one f)⟩, rfl⟩

end BlockRestrictionGalois
end ChangeOfWeight
end
end
section

open scoped Matrix

noncomputable section
namespace ChangeOfWeight
namespace BlockRestrictionGalois
variable {m : ℕ} {R : Type} [CommRing R]

theorem core11 (X Y α : Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) R) (ai : Matrix (Fin m) (Fin m) R)
    (h1 : α.toBlocks₁₁ * ai = 1) (h2 : ai * α.toBlocks₁₁ = 1) (h12 : α.toBlocks₁₂ = 0) (h21 : α.toBlocks₂₁ = 0)
    (hc : X * α = α * Y) : Y.toBlocks₁₁ * ai = ai * X.toBlocks₁₁ := by
  have e := congrArg Matrix.toBlocks₁₁ hc
  rw [toBlocks11_mul₂, toBlocks11_mul₂, h21, h12, Matrix.mul_zero, Matrix.zero_mul, add_zero, add_zero] at e
  calc Y.toBlocks₁₁ * ai = ai * (α.toBlocks₁₁ * Y.toBlocks₁₁) * ai := by
        rw [← Matrix.mul_assoc ai, h2, Matrix.one_mul]
    _ = ai * X.toBlocks₁₁ := by rw [← e, Matrix.mul_assoc, Matrix.mul_assoc, h1, Matrix.mul_one]

theorem core22 (X Y α : Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) R) (ai : Matrix (Fin m) (Fin m) R)
    (h1 : α.toBlocks₂₂ * ai = 1) (h2 : ai * α.toBlocks₂₂ = 1) (h12 : α.toBlocks₁₂ = 0) (h21 : α.toBlocks₂₁ = 0)
    (hc : X * α = α * Y) : Y.toBlocks₂₂ * ai = ai * X.toBlocks₂₂ := by
  have e := congrArg Matrix.toBlocks₂₂ hc
  rw [toBlocks22_mul₃, toBlocks22_mul₃, h21, h12, Matrix.mul_zero, Matrix.zero_mul, zero_add, zero_add] at e
  calc Y.toBlocks₂₂ * ai = ai * (α.toBlocks₂₂ * Y.toBlocks₂₂) * ai := by
        rw [← Matrix.mul_assoc ai, h2, Matrix.one_mul]
    _ = ai * X.toBlocks₂₂ := by rw [← e, Matrix.mul_assoc, Matrix.mul_assoc, h1, Matrix.mul_one]

theorem toBlocks11_antidiag_conj (C Y : Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) R)
    (c11 : C.toBlocks₁₁ = 0) (y12 : Y.toBlocks₁₂ = 0) :
    (C * Y * C).toBlocks₁₁ = C.toBlocks₁₂ * Y.toBlocks₂₂ * C.toBlocks₂₁ := by
  rw [toBlocks11_mul₂, toBlocks12_mul, c11, y12, Matrix.mul_zero, Matrix.zero_mul, zero_add, zero_add]

theorem antidiag_blocks_mul_eq_one (C : Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) R)
    (c11 : C.toBlocks₁₁ = 0) (c22 : C.toBlocks₂₂ = 0) (hC : C * C = 1) :
    C.toBlocks₁₂ * C.toBlocks₂₁ = 1 ∧ C.toBlocks₂₁ * C.toBlocks₁₂ = 1 := by
  have e1 := congrArg Matrix.toBlocks₁₁ hC
  have e2 := congrArg Matrix.toBlocks₂₂ hC
  rw [toBlocks11_mul₂, c11, Matrix.zero_mul, zero_add, toBlocks11_one₂] at e1
  rw [toBlocks22_mul₃, c22, Matrix.zero_mul, add_zero, toBlocks22_one] at e2
  exact ⟨e1, e2⟩

theorem coreSnd (X Y α C : Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) R) (ai : Matrix (Fin m) (Fin m) R)
    (h1 : α.toBlocks₂₂ * ai = 1) (h2 : ai * α.toBlocks₂₂ = 1) (h12 : α.toBlocks₁₂ = 0) (h21 : α.toBlocks₂₁ = 0)
    (hc : X * α = α * Y) (c11 : C.toBlocks₁₁ = 0) (c22 : C.toBlocks₂₂ = 0) (hC : C * C = 1)
    (y12 : Y.toBlocks₁₂ = 0) :
    (C * Y * C).toBlocks₁₁ * (C.toBlocks₁₂ * ai) = (C.toBlocks₁₂ * ai) * X.toBlocks₂₂ := by
  rw [toBlocks11_antidiag_conj C Y c11 y12]
  have hi := (antidiag_blocks_mul_eq_one C c11 c22 hC).2
  have k := core22 X Y α ai h1 h2 h12 h21 hc
  calc C.toBlocks₁₂ * Y.toBlocks₂₂ * C.toBlocks₂₁ * (C.toBlocks₁₂ * ai)
      = C.toBlocks₁₂ * (Y.toBlocks₂₂ * ai) := by
        rw [Matrix.mul_assoc, ← Matrix.mul_assoc C.toBlocks₂₁, hi, Matrix.one_mul, Matrix.mul_assoc]
    _ = C.toBlocks₁₂ * ai * X.toBlocks₂₂ := by rw [k, Matrix.mul_assoc]

theorem sndInv (C : Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) R) (A ai : Matrix (Fin m) (Fin m) R)
    (h1 : A * ai = 1) (h2 : ai * A = 1) (c11 : C.toBlocks₁₁ = 0) (c22 : C.toBlocks₂₂ = 0) (hC : C * C = 1) :
    (C.toBlocks₁₂ * ai) * (A * C.toBlocks₂₁) = 1 ∧ (A * C.toBlocks₂₁) * (C.toBlocks₁₂ * ai) = 1 := by
  obtain ⟨e1, e2⟩ := antidiag_blocks_mul_eq_one C c11 c22 hC
  constructor
  · rw [Matrix.mul_assoc, ← Matrix.mul_assoc ai, h2, Matrix.one_mul, e1]
  · rw [Matrix.mul_assoc, ← Matrix.mul_assoc C.toBlocks₂₁, e2, Matrix.one_mul, h1]

end BlockRestrictionGalois
end ChangeOfWeight
end
end
section

open CharactersWithLocalConditions AutomorphyLiftingStatement

namespace ChangeOfWeight.OrbitIndexDimension
noncomputable section

theorem orbit_idx {S Y : Type} [Group S] (σ : S → Y) (H : Subgroup S) (h : ∀ r r', σ r = σ r' ↔ r⁻¹ * r' ∈ H) :
    (Set.range σ).ncard = H.index := by
  let f : S ⧸ H → Set.range σ := Quotient.lift (fun r => ⟨σ r, r, rfl⟩)
    (fun r r' e => Subtype.ext ((h r r').2 (QuotientGroup.leftRel_apply.1 e)))
  have hb : Function.Bijective f := by
    constructor
    · rintro ⟨r⟩ ⟨r'⟩ e
      exact Quotient.sound (QuotientGroup.leftRel_apply.2 ((h r r').1 (congrArg Subtype.val e)))
    · rintro ⟨_, r, rfl⟩; exact ⟨Quotient.mk _ r, rfl⟩
  rw [Subgroup.index, ← Nat.card_coe_set_eq]
  exact (Nat.card_eq_of_bijective f hb).symm

variable {l : ℕ} [Fact l.Prime]

theorem index_localSubgroup_eq_deg (k : Fld) {j : Qb →+* Ql l} {P : Ideal Zb} (h : PadicHodge.Ind j P) :
    (PadicHodge.localGaloisComap j k P).index = PerfectRingCohomology.deg l k P := by
  let σ : PadicHodge.Γ l → (k →+* Ql l) := fun γ => ((γ : Ql l →+* Ql l).comp j).comp (algebraMap k Qb)
  have hσ : ∀ r r', σ r = σ r' ↔ r⁻¹ * r' ∈ PadicHodge.localGaloisComap j k P := by
    intro r r'
    rw [LarsenPink.mem_localGaloisSubgroup_iff h, mem_Gal]
    constructor
    · intro e x hx
      apply j.injective
      have e1 := DFunLike.congr_fun e ⟨x, hx⟩
      simp only [σ, RingHom.coe_comp, Function.comp_apply] at e1
      rw [PadicHodge.res_spec]
      change r⁻¹ (r' (j x)) = j x
      have e2 : r' (j x) = r (j x) := e1.symm
      rw [e2]; exact r.symm_apply_apply _
    · intro H
      ext a
      simp only [σ, RingHom.coe_comp, Function.comp_apply]
      have e1 := congrArg j (H (algebraMap k Qb a) a.2)
      rw [PadicHodge.res_spec] at e1
      change r⁻¹ (r' (j _)) = j _ at e1
      exact (congrArg r e1).symm.trans (r.apply_symm_apply _)
  have hr : Set.range σ = PerfectRingCohomology.Emb l k P := by
    ext τ
    constructor
    · rintro ⟨γ, rfl⟩
      exact ⟨(γ : Ql l →+* Ql l).comp j, LarsenPink.Ind.gal h γ, fun a => rfl⟩
    · rintro ⟨j', hj', e⟩
      obtain ⟨γ, hγ⟩ := LarsenPink.exists_gal (PadicHodge.Ind.max h) h hj'
      exact ⟨γ, RingHom.ext fun a => (hγ _).trans (e a)⟩
  rw [PerfectRingCohomology.deg, ← hr]
  exact (orbit_idx σ _ hσ).symm

end
end ChangeOfWeight.OrbitIndexDimension
end
section

noncomputable section
namespace ChangeOfWeight
namespace T

def reversedHomogenization {T : Type} [CommRing T] (S : Subring T) (x π : T) (d : ℕ) (g : Polynomial S) : T :=
  ∑ k ∈ Finset.range (d + 1), (g.coeff k : T) * π ^ k * x ^ (d - k)

def IntertwinerTransfer : Prop := ∀ (T : Type) [CommRing T] (M : ℕ → Type) [∀ j, AddCommGroup (M j)] [∀ j, Module T (M j)]
  (S : Subring T) (τ : ∀ j, M j →+ M j) (x π qq : T) (ξ : Ideal T) [ξ.IsPrime],
  π ∈ S → qq ∈ S → (∀ s ∈ S, ∀ j (v : M j), τ j (s • v) = s • τ j v) →
  (∀ f : T, ∃ g : Polynomial S, ∀ j (v : M j), f • v = Polynomial.aeval x g • v) →
  (∀ j (v : M j), x • τ j (x • v) = π • τ j v) →
  (∀ j (v : M j), (π * x ^ 2) • τ j (τ j v) = ((qq * π - x ^ 2) * (qq * x ^ 2 - π)) • v) →
  (∃ y : T, ∀ j (v : M j), (x * y) • v = v) → (∃ y : T, ∀ j (v : M j), (π * y) • v = v) →
  (∀ f : T, ∃ P : Polynomial S, P.Monic ∧ ∀ j (v : M j), Polynomial.aeval f P • v = 0) →
  (qq * π - x ^ 2) * (qq * x ^ 2 - π) ∉ ξ → (∃ j, lgP ξ (M j) ≠ 0) →
  ∃ (ξ' : Ideal T) (_ : ξ'.IsPrime), (∀ j, lgP ξ' (M j) = lgP ξ (M j)) ∧
    ringKrullDim (T ⧸ ξ') = ringKrullDim (T ⧸ ξ) ∧
    ∀ (g : Polynomial S) (d : ℕ), g.natDegree ≤ d → (Polynomial.aeval x g ∈ ξ' ↔ reversedHomogenization S x π d g ∈ ξ)

end T
end ChangeOfWeight
end
end
section

noncomputable section
namespace ChangeOfWeight
namespace AdjacentRelabelling

section
variable {F : Type} [Field F] {m : ℕ}

theorem cstProd (q : F) (θ : Fin m → F) (w : Equiv.Perm (Fin m)) (e : Fin m → ℕ) :
    (∏ j : Fin m, (q⁻¹) ^ ((j : ℕ) * e j)) * ∏ j, θ (w j) ^ e j = ∏ j : Fin m, ((q⁻¹) ^ (j : ℕ) * θ (w j)) ^ e j := by
  rw [← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun j _ => ?_
  rw [mul_pow, pow_mul]

theorem dNe (q a b P : F) (r : F) (hq : q ≠ 0) (hr : r ≠ 0) (hP : P ≠ 0) (ha : a ≠ 0)
    (h1 : a ≠ q * b) (h2 : b ≠ q * a) :
    (q * (q * P * (P * (r * a) * (r * q⁻¹ * b))) - (P * (r * a)) ^ 2) *
      (q * (P * (r * a)) ^ 2 - q * P * (P * (r * a) * (r * q⁻¹ * b))) ≠ 0 := by
  have e1 : q * (q * P * (P * (r * a) * (r * q⁻¹ * b))) - (P * (r * a)) ^ 2 = P ^ 2 * r ^ 2 * a * (q * b - a) := by
    field_simp
  have e2 : q * (P * (r * a)) ^ 2 - q * P * (P * (r * a) * (r * q⁻¹ * b)) = P ^ 2 * r ^ 2 * a * (q * a - b) := by
    field_simp
  rw [e1, e2]
  have h1' : q * b - a ≠ 0 := sub_ne_zero.mpr (Ne.symm h1)
  have h2' : q * a - b ≠ 0 := sub_ne_zero.mpr (Ne.symm h2)
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (pow_ne_zero _ hP) (pow_ne_zero _ hr)) ha) h1')
    (mul_ne_zero (mul_ne_zero (mul_ne_zero (pow_ne_zero _ hP) (pow_ne_zero _ hr)) ha) h2')

theorem swapProd (q : F) (hq : q ≠ 0) (θ : Fin m → F) (w : Equiv.Perm (Fin m)) (i : Fin m) (hi : (i : ℕ) + 1 < m)
    (e : Fin m → ℕ) (he : e ⟨i + 1, hi⟩ ≤ e i) (ha : θ (w i) ≠ 0) :
    ∏ j : Fin m, ((q⁻¹) ^ (j : ℕ) * θ ((w * Equiv.swap i ⟨i + 1, hi⟩) j)) ^ e j =
      (∏ j : Fin m, ((q⁻¹) ^ (j : ℕ) * θ (w j)) ^ e j) *
        (θ (w ⟨i + 1, hi⟩) / θ (w i)) ^ (e i - e ⟨i + 1, hi⟩) := by
  set i1 : Fin m := ⟨i + 1, hi⟩ with hi1
  have hne : i1 ≠ i := fun h => by
    have := congrArg Fin.val h; simp [hi1] at this
  have hmem : i1 ∈ (Finset.univ : Finset (Fin m)).erase i := Finset.mem_erase.mpr ⟨hne, Finset.mem_univ _⟩
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i), ← Finset.mul_prod_erase _ _ hmem,
    ← Finset.mul_prod_erase _ _ (Finset.mem_univ i), ← Finset.mul_prod_erase _ _ hmem]
  have hrest : ∏ j ∈ ((Finset.univ : Finset (Fin m)).erase i).erase i1,
      ((q⁻¹) ^ (j : ℕ) * θ ((w * Equiv.swap i i1) j)) ^ e j =
      ∏ j ∈ ((Finset.univ : Finset (Fin m)).erase i).erase i1, ((q⁻¹) ^ (j : ℕ) * θ (w j)) ^ e j := by
    refine Finset.prod_congr rfl fun j hj => ?_
    have hj1 := Finset.ne_of_mem_erase hj
    have hj2 := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hj)
    rw [Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne hj2 hj1]
  rw [hrest]
  simp only [Equiv.Perm.mul_apply, Equiv.swap_apply_left, Equiv.swap_apply_right]
  obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le he
  rw [hk, Nat.add_sub_cancel_left]
  have hv : ((i1 : ℕ)) = (i : ℕ) + 1 := rfl
  have hak : θ (w i) ^ k ≠ 0 := pow_ne_zero _ ha
  rw [hv, pow_succ, div_pow]
  field_simp
  ring
end

end AdjacentRelabelling
end ChangeOfWeight
end
end
section

noncomputable section
namespace ChangeOfWeight
namespace LengthDimensionTransfer

theorem length_eq_of_addEquiv_semilinear {R1 R2 P Q : Type} [CommRing R1] [CommRing R2] [AddCommGroup P] [Module R1 P] [AddCommGroup Q]
    [Module R2 Q] (e : P ≃+ Q) (h1 : ∀ a : R1, ∃ b : R2, ∀ p, e (a • p) = b • e p)
    (h2 : ∀ b : R2, ∃ a : R1, ∀ p, e (a • p) = b • e p) : Module.length R1 P = Module.length R2 Q := by
  let F : Submodule R1 P ≃o Submodule R2 Q :=
    { toFun := fun N =>
        { carrier := e.symm ⁻¹' N
          add_mem' := fun {a b} ha hb => by
            show e.symm (a + b) ∈ N
            rw [map_add]; exact N.add_mem ha hb
          zero_mem' := by show e.symm 0 ∈ N; rw [map_zero]; exact N.zero_mem
          smul_mem' := fun b q hq => by
            obtain ⟨a, ha⟩ := h2 b
            show e.symm (b • q) ∈ N
            have : b • q = e (a • e.symm q) := by rw [ha, e.apply_symm_apply]
            rw [this, e.symm_apply_apply]
            exact N.smul_mem a hq }
      invFun := fun N =>
        { carrier := e ⁻¹' N
          add_mem' := fun {a b} ha hb => by
            show e (a + b) ∈ N
            rw [map_add]; exact N.add_mem ha hb
          zero_mem' := by show e 0 ∈ N; rw [map_zero]; exact N.zero_mem
          smul_mem' := fun a p hp => by
            obtain ⟨b, hb⟩ := h1 a
            show e (a • p) ∈ N
            rw [hb]
            exact N.smul_mem b hp }
      left_inv := fun N => by
        ext p
        show e.symm (e p) ∈ N ↔ p ∈ N
        rw [e.symm_apply_apply]
      right_inv := fun N => by
        ext q
        show e (e.symm q) ∈ N ↔ q ∈ N
        rw [e.apply_symm_apply]
      map_rel_iff' := fun {N1 N2} => by
        constructor
        · intro h p hp
          have h3 : e p ∈ (⟨⟨⟨e.symm ⁻¹' N1, fun {a b} ha hb => by
              show e.symm (a + b) ∈ N1
              rw [map_add]; exact N1.add_mem ha hb⟩, by show e.symm 0 ∈ N1; rw [map_zero]; exact N1.zero_mem⟩,
              fun b q hq => by
                obtain ⟨a, ha⟩ := h2 b
                show e.symm (b • q) ∈ N1
                have : b • q = e (a • e.symm q) := by rw [ha, e.apply_symm_apply]
                rw [this, e.symm_apply_apply]
                exact N1.smul_mem a hq⟩ : Submodule R2 Q) := by
            show e.symm (e p) ∈ N1
            rw [e.symm_apply_apply]; exact hp
          have h4 := h h3
          change e.symm (e p) ∈ N2 at h4
          rwa [e.symm_apply_apply] at h4
        · intro h q hq
          exact h hq }
  rw [Module.length, Module.length, WithBot.unbot_inj, Order.krullDim_eq_of_orderIso F]

theorem dimInt {T : Type} [CommRing T] (S : Subring T) (P : Ideal T) [P.IsPrime]
    (hint : ∀ f : T, ∃ p : Polynomial S, p.Monic ∧ Polynomial.aeval f p ∈ P) :
    ringKrullDim (T ⧸ P) = ringKrullDim (S ⧸ P.comap S.subtype) := by
  let φ : S ⧸ P.comap S.subtype →+* T ⧸ P := Ideal.quotientMap P S.subtype le_rfl
  have hinj : Function.Injective φ := Ideal.quotientMap_injective
  let _ := φ.toAlgebra
  have : Algebra.IsIntegral (S ⧸ P.comap S.subtype) (T ⧸ P) := ⟨fun w => by
    obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective w
    obtain ⟨p, hpm, hp⟩ := hint f
    refine ⟨p.map (Ideal.Quotient.mk _), hpm.map _, ?_⟩
    rw [Polynomial.eval₂_map]
    have hc : (algebraMap (S ⧸ P.comap S.subtype) (T ⧸ P)).comp (Ideal.Quotient.mk _) =
        (Ideal.Quotient.mk P).comp S.subtype := by ext; rfl
    rw [hc, ← Polynomial.hom_eval₂]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr hp⟩
  have : FaithfulSMul (S ⧸ P.comap S.subtype) (T ⧸ P) :=
    (faithfulSMul_iff_algebraMap_injective _ _).mpr hinj
  refine le_antisymm ?_ ?_
  · exact Order.krullDim_le_of_strictMono (PrimeSpectrum.comap (algebraMap (S ⧸ P.comap S.subtype) (T ⧸ P)))
      fun _ _ h => Ideal.IsIntegral.comap_lt_comap (R := S ⧸ P.comap S.subtype) h
  · refine iSup_le fun l => ?_
    have hp := l.head.isPrime
    obtain ⟨Q, -, h1, h2⟩ := Ideal.exists_ideal_over_prime_of_isIntegral l.head.asIdeal
      (⊥ : Ideal (T ⧸ P)) fun s hs => by
        have h3 : algebraMap _ (T ⧸ P) s = 0 := by simpa using hs
        rw [hinj (h3.trans (map_zero _).symm)]
        exact Ideal.zero_mem _
    have : Q.LiesOver l.head.asIdeal := ⟨h2.symm⟩
    obtain ⟨L, hL, -⟩ := Ideal.exists_ltSeries_of_hasGoingUp l Q
    rw [← hL]
    exact Order.LTSeries.length_le_krullDim L

end LengthDimensionTransfer
end ChangeOfWeight
end
end
section

noncomputable section
namespace ChangeOfWeight
namespace LengthDimensionTransfer

section
variable {T : Type} [CommRing T] (N : ℕ → Type) [∀ j, AddCommGroup (N j)] [∀ j, Module T (N j)]

def Acts (a b : T) : Prop := ∀ j (w : N j), a • w = b • w

theorem actMul {a b c d : T} (h1 : Acts N a b) (h2 : Acts N c d) : Acts N (a * c) (b * d) := fun j w => by
  rw [mul_smul, mul_smul, h2, h1]

theorem actMem (ξ : Ideal T) [ξ.IsPrime] (hs : ∃ j, lgP ξ (N j) ≠ 0) {a b : T} (h : Acts N a b) :
    a ∈ ξ ↔ b ∈ ξ := by
  obtain ⟨j₀, hj₀⟩ := hs
  have hab : a - b ∈ ξ := by
    by_contra hn
    apply hj₀
    unfold lgP
    rw [Module.length_eq_zero_iff, LocalizedModule.subsingleton_iff]
    intro v
    exact ⟨a - b, hn, by rw [sub_smul, h, sub_self]⟩
  constructor
  · intro ha
    have := ξ.sub_mem ha hab
    rwa [sub_sub_cancel] at this
  · intro hb
    have := ξ.add_mem hab hb
    rwa [sub_add_cancel] at this

variable (τ : ∀ j, N j →+ N j) (σ : T → T)

theorem opEq (hsurj : ∀ j, Function.Surjective (τ j)) {a b : T} (h : ∀ j (w : N j), a • τ j w = b • τ j w) :
    Acts N a b := fun j w => by
  obtain ⟨v, rfl⟩ := hsurj j w
  exact h j v

variable (hsurj : ∀ j, Function.Surjective (τ j)) (hτσ : ∀ f j (w : N j), τ j (f • w) = σ f • τ j w)
include hsurj hτσ

theorem σAdd (f h : T) : Acts N (σ (f + h)) (σ f + σ h) := opEq N τ hsurj fun j w => by
  rw [← hτσ, add_smul, map_add, hτσ, hτσ, add_smul]

theorem σMul (f h : T) : Acts N (σ (f * h)) (σ f * σ h) := opEq N τ hsurj fun j w => by
  rw [← hτσ, mul_smul, hτσ, hτσ, mul_smul]

theorem σOne : Acts N (σ 1) 1 := opEq N τ hsurj fun j w => by rw [← hτσ, one_smul, one_smul]

theorem σZero : Acts N (σ 0) 0 := opEq N τ hsurj fun j w => by rw [← hτσ, zero_smul, map_zero, zero_smul]

def conjugatePrime (ξ : Ideal T) [ξ.IsPrime] (hs : ∃ j, lgP ξ (N j) ≠ 0) : Ideal T where
  carrier := {f | σ f ∈ ξ}
  add_mem' := fun {a b} ha hb => (actMem N ξ hs (σAdd N τ σ hsurj hτσ a b)).mpr (ξ.add_mem ha hb)
  zero_mem' := (actMem N ξ hs (σZero N τ σ hsurj hτσ)).mpr ξ.zero_mem
  smul_mem' := fun c f hf => by
    show σ (c * f) ∈ ξ
    exact (actMem N ξ hs (σMul N τ σ hsurj hτσ c f)).mpr (ξ.mul_mem_left _ hf)

theorem conjugatePrime_isPrime (ξ : Ideal T) [hξ : ξ.IsPrime] (hs : ∃ j, lgP ξ (N j) ≠ 0) :
    (conjugatePrime N τ σ hsurj hτσ ξ hs).IsPrime := by
  refine ⟨fun h => ?_, fun {a b} hab => ?_⟩
  · have h1 : (1 : T) ∈ conjugatePrime N τ σ hsurj hτσ ξ hs := h ▸ Submodule.mem_top
    have h2 : σ 1 ∈ ξ := h1
    exact hξ.ne_top ((Ideal.eq_top_iff_one _).mpr ((actMem N ξ hs (σOne N τ σ hsurj hτσ)).mp h2))
  · have h1 : σ (a * b) ∈ ξ := hab
    exact hξ.mem_or_mem ((actMem N ξ hs (σMul N τ σ hsurj hτσ a b)).mp h1)
end

end LengthDimensionTransfer
end ChangeOfWeight
end
end
section

noncomputable section
namespace ChangeOfWeight
namespace LengthDimensionTransfer

section
variable {T : Type} [CommRing T] (M : ℕ → Type) [∀ j, AddCommGroup (M j)] [∀ j, Module T (M j)]

theorem actRefl (a : T) : Acts M a a := fun _ _ => rfl
theorem actSymm {a b : T} (h : Acts M a b) : Acts M b a := fun j w => (h j w).symm
theorem actTrans {a b c : T} (h1 : Acts M a b) (h2 : Acts M b c) : Acts M a c := fun j w => (h1 j w).trans (h2 j w)
theorem actPow {a b : T} (h : Acts M a b) (k : ℕ) : Acts M (a ^ k) (b ^ k) := by
  induction k with
  | zero => rw [pow_zero, pow_zero]; exact actRefl M (1 : T)
  | succ k ih => rw [pow_succ, pow_succ]; exact actMul M ih h
theorem actAdd {a b c d : T} (h1 : Acts M a b) (h2 : Acts M c d) : Acts M (a + c) (b + d) := fun j w => by
  rw [add_smul, add_smul, h1, h2]
theorem actSub {a b c d : T} (h1 : Acts M a b) (h2 : Acts M c d) : Acts M (a - c) (b - d) := fun j w => by
  rw [sub_smul, sub_smul, h1, h2]
theorem actEq {a b : T} (h : a = b) : Acts M a b := by subst h; exact actRefl M a

variable (S : Subring T) (τ : ∀ j, M j →+ M j) (x π y1 y2 : T)
  (hSc : ∀ s ∈ S, ∀ j (v : M j), τ j (s • v) = s • τ j v)
  (hx : ∀ j (v : M j), x • τ j (x • v) = π • τ j v) (hy1 : ∀ j (v : M j), (x * y1) • v = v)

include hx hy1 in
theorem tau_x_smul (j : ℕ) (v : M j) : τ j (x • v) = (π * y1) • τ j v := by
  rw [mul_comm, mul_smul, ← hx, ← mul_smul, mul_comm, hy1]

include hx hy1 in
theorem tauXPow (k : ℕ) (j : ℕ) (v : M j) : τ j (x ^ k • v) = (π * y1) ^ k • τ j v := by
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ', mul_smul, tau_x_smul M τ x π y1 hx hy1, ih, ← mul_smul, ← pow_succ']

include hSc hx hy1 in
theorem tauPoly (g : Polynomial S) (j : ℕ) (v : M j) :
    τ j (Polynomial.aeval x g • v) = Polynomial.aeval (π * y1) g • τ j v := by
  induction g using Polynomial.induction_on with
  | C a =>
    rw [Polynomial.aeval_C, Polynomial.aeval_C]
    exact hSc _ a.2 j v
  | add p q hp hq => rw [map_add, map_add, add_smul, add_smul, map_add, hp, hq]
  | monomial n a _ =>
    rw [map_mul, map_mul, map_pow, map_pow, Polynomial.aeval_C, Polynomial.aeval_C, Polynomial.aeval_X,
      Polynomial.aeval_X, mul_smul, mul_smul]
    have ha : algebraMap S T a = (a : T) := rfl
    rw [ha, hSc _ a.2, tauXPow M τ x π y1 hx hy1]
end

end LengthDimensionTransfer
end ChangeOfWeight
end
end
section

noncomputable section
namespace ChangeOfWeight
namespace LengthDimensionTransfer

section
variable {T : Type} [CommRing T] (M : ℕ → Type) [∀ j, AddCommGroup (M j)] [∀ j, Module T (M j)]
  (S : Subring T) (τ : ∀ j, M j →+ M j) (x π qq y1 y2 : T)

def powDivisorSubmonoid (D : T) : Submonoid T where
  carrier := {t | ∃ u : T, ∃ k : ℕ, Acts M (t * u) (D ^ k)}
  mul_mem' := fun {a b} ⟨u, k, hu⟩ ⟨u', k', hu'⟩ => ⟨u * u', k + k', by
    have := actMul M hu hu'
    rw [← pow_add] at this
    exact actTrans M (actEq M (by ring)) this⟩
  one_mem' := ⟨1, 0, by rw [mul_one, pow_zero]; exact actRefl M 1⟩

variable (hSc : ∀ s ∈ S, ∀ j (v : M j), τ j (s • v) = s • τ j v)
  (hx : ∀ j (v : M j), x • τ j (x • v) = π • τ j v) (hy1 : ∀ j (v : M j), (x * y1) • v = v)
  (hy2 : ∀ j (v : M j), (π * y2) • v = v) (hπS : π ∈ S) (hqS : qq ∈ S)
  (hτ2 : ∀ j (v : M j), (π * x ^ 2) • τ j (τ j v) = ((qq * π - x ^ 2) * (qq * x ^ 2 - π)) • v)

include hSc hx hy1 hπS hqS in
theorem tau_divisor_smul (j : ℕ) (v : M j) : τ j (((qq * π - x ^ 2) * (qq * x ^ 2 - π)) • v) =
    ((qq * π - (π * y1) ^ 2) * (qq * (π * y1) ^ 2 - π)) • τ j v := by
  let g : Polynomial S := (Polynomial.C ⟨qq, hqS⟩ * Polynomial.C ⟨π, hπS⟩ - Polynomial.X ^ 2) *
    (Polynomial.C ⟨qq, hqS⟩ * Polynomial.X ^ 2 - Polynomial.C ⟨π, hπS⟩)
  have h1 : Polynomial.aeval x g = (qq * π - x ^ 2) * (qq * x ^ 2 - π) := by simp [g]; rfl
  have h2 : Polynomial.aeval (π * y1) g = (qq * π - (π * y1) ^ 2) * (qq * (π * y1) ^ 2 - π) := by simp [g]; rfl
  rw [← h1, ← h2]
  exact tauPoly M S τ x π y1 hSc hx hy1 g j v

include hSc hx hy1 hπS hqS in
theorem tauDPow (k j : ℕ) (v : M j) : τ j (((qq * π - x ^ 2) * (qq * x ^ 2 - π)) ^ k • v) =
    ((qq * π - (π * y1) ^ 2) * (qq * (π * y1) ^ 2 - π)) ^ k • τ j v := by
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ', mul_smul, tau_divisor_smul M S τ x π qq y1 hSc hx hy1 hπS hqS, ih, ← mul_smul, ← pow_succ']

include hy1 hy2 hτ2 in
theorem tauTau (j : ℕ) (v : M j) : τ j (τ j v) = (y2 * y1 ^ 2 * ((qq * π - x ^ 2) * (qq * x ^ 2 - π))) • v := by
  rw [mul_smul, ← hτ2, ← mul_smul]
  have : y2 * y1 ^ 2 * (π * x ^ 2) = (π * y2) * (x * y1) * (x * y1) := by ring
  rw [this, mul_smul, mul_smul, hy1, hy1, hy2]

include hy1 in
theorem acts_conj_divisor_eq_mul_divisor : Acts M ((qq * π - (π * y1) ^ 2) * (qq * (π * y1) ^ 2 - π))
    (π ^ 2 * y1 ^ 4 * ((qq * π - x ^ 2) * (qq * x ^ 2 - π))) := by
  have hz : Acts M (x * y1) 1 := fun j v => by rw [hy1, one_smul]
  have e1 : (qq * π - (π * y1) ^ 2) * (qq * (π * y1) ^ 2 - π) = -qq * π ^ 4 * y1 ^ 4 +
      (qq ^ 2 * π ^ 3 * y1 ^ 2 + π ^ 3 * y1 ^ 2) * 1 ^ 2 + -qq * π ^ 2 * 1 ^ 4 := by ring
  have e2 : π ^ 2 * y1 ^ 4 * ((qq * π - x ^ 2) * (qq * x ^ 2 - π)) = -qq * π ^ 4 * y1 ^ 4 +
      (qq ^ 2 * π ^ 3 * y1 ^ 2 + π ^ 3 * y1 ^ 2) * (x * y1) ^ 2 + -qq * π ^ 2 * (x * y1) ^ 4 := by ring
  rw [e1, e2]
  exact actAdd M (actAdd M (actRefl M _) (actMul M (actRefl M _) (actPow M (actSymm M hz) 2)))
    (actMul M (actRefl M _) (actPow M (actSymm M hz) 4))
end

end LengthDimensionTransfer
end ChangeOfWeight
end
end
section

noncomputable section
namespace ChangeOfWeight
namespace LengthDimensionTransfer

section
variable {T : Type} [CommRing T] (M : ℕ → Type) [∀ j, AddCommGroup (M j)] [∀ j, Module T (M j)]
  (S : Subring T) (τ : ∀ j, M j →+ M j) (x π qq y1 y2 : T) (σ : T → T)
  (hSc : ∀ s ∈ S, ∀ j (v : M j), τ j (s • v) = s • τ j v)
  (hx : ∀ j (v : M j), x • τ j (x • v) = π • τ j v) (hy1 : ∀ j (v : M j), (x * y1) • v = v)
  (hy2 : ∀ j (v : M j), (π * y2) • v = v) (hπS : π ∈ S) (hqS : qq ∈ S)
  (hτ2 : ∀ j (v : M j), (π * x ^ 2) • τ j (τ j v) = ((qq * π - x ^ 2) * (qq * x ^ 2 - π)) • v)
  (hτσ : ∀ f j (v : M j), τ j (f • v) = σ f • τ j v)

include hSc hx hy1 hy2 hπS hqS hτ2 hτσ in
theorem map_mem_powDivisorSubmonoid (t : T) (ht : t ∈ powDivisorSubmonoid M ((qq * π - x ^ 2) * (qq * x ^ 2 - π))) :
    σ t ∈ powDivisorSubmonoid M ((qq * π - x ^ 2) * (qq * x ^ 2 - π)) := by
  obtain ⟨u, k, h⟩ := ht
  have hz : Acts M (x * y1) 1 := fun j v => by rw [hy1, one_smul]
  have hp : Acts M (π * y2) 1 := fun j v => by rw [hy2, one_smul]
  refine ⟨σ u * (y2 * y1 ^ 2 * ((qq * π - x ^ 2) * (qq * x ^ 2 - π))) * ((π * x ^ 2) * (y2 ^ 2 * x ^ 4) ^ k),
    k + 1, ?_⟩
  have key : Acts M (((qq * π - (π * y1) ^ 2) * (qq * (π * y1) ^ 2 - π)) ^ k *
      (y2 * y1 ^ 2 * ((qq * π - x ^ 2) * (qq * x ^ 2 - π))) * ((π * x ^ 2) * (y2 ^ 2 * x ^ 4) ^ k))
      (((qq * π - x ^ 2) * (qq * x ^ 2 - π)) ^ (k + 1)) := by
    have h1 := actMul M (actMul M (actPow M (acts_conj_divisor_eq_mul_divisor M x π qq y1 hy1) k)
      (actRefl M (y2 * y1 ^ 2 * ((qq * π - x ^ 2) * (qq * x ^ 2 - π)))))
      (actRefl M ((π * x ^ 2) * (y2 ^ 2 * x ^ 4) ^ k))
    refine actTrans M h1 (actTrans M (actEq M (?_ : _ = ((qq * π - x ^ 2) * (qq * x ^ 2 - π)) ^ (k + 1) *
      (((π * y2) ^ 2 * (x * y1) ^ 4) ^ k * ((π * y2) * (x * y1) ^ 2)))) ?_)
    · simp only [mul_pow, pow_succ]
      ring
    · have := actMul M (actRefl M (((qq * π - x ^ 2) * (qq * x ^ 2 - π)) ^ (k + 1)))
        (actMul M (actPow M (actMul M (actPow M hp 2) (actPow M hz 4)) k) (actMul M hp (actPow M hz 2)))
      simp only [one_pow, mul_one] at this
      exact this
  intro j v
  have e2 : (σ t * (σ u * (y2 * y1 ^ 2 * ((qq * π - x ^ 2) * (qq * x ^ 2 - π))) *
      ((π * x ^ 2) * (y2 ^ 2 * x ^ 4) ^ k))) • v =
      σ t • σ u • τ j (τ j (((π * x ^ 2) * (y2 ^ 2 * x ^ 4) ^ k) • v)) := by
    rw [tauTau M τ x π qq y1 y2 hy1 hy2 hτ2]
    simp only [smul_smul]
    congr 1
    ring
  rw [e2, ← hτσ, ← hτσ, ← mul_smul, h, tauDPow M S τ x π qq y1 hSc hx hy1 hπS hqS,
    tauTau M τ x π qq y1 y2 hy1 hy2 hτ2]
  simp only [smul_smul]
  rw [← key j v]
  congr 1
  ring
end

end LengthDimensionTransfer
end ChangeOfWeight
end
end
section

noncomputable section
namespace ChangeOfWeight
namespace LengthDimensionTransfer

section
variable {T : Type} [CommRing T] (M : ℕ → Type) [∀ j, AddCommGroup (M j)] [∀ j, Module T (M j)]
  (S : Subring T) (τ : ∀ j, M j →+ M j) (x π qq y1 y2 : T) (σ : T → T)
  (hSc : ∀ s ∈ S, ∀ j (v : M j), τ j (s • v) = s • τ j v)
  (hx : ∀ j (v : M j), x • τ j (x • v) = π • τ j v) (hy1 : ∀ j (v : M j), (x * y1) • v = v)
  (hy2 : ∀ j (v : M j), (π * y2) • v = v) (hπS : π ∈ S) (hqS : qq ∈ S)
  (hτ2 : ∀ j (v : M j), (π * x ^ 2) • τ j (τ j v) = ((qq * π - x ^ 2) * (qq * x ^ 2 - π)) • v)
  (hτσ : ∀ f j (v : M j), τ j (f • v) = σ f • τ j v)

def powDivisorSubmonoidMap (s : powDivisorSubmonoid M ((qq * π - x ^ 2) * (qq * x ^ 2 - π))) : powDivisorSubmonoid M ((qq * π - x ^ 2) * (qq * x ^ 2 - π)) :=
  ⟨σ s, map_mem_powDivisorSubmonoid M S τ x π qq y1 y2 σ hSc hx hy1 hy2 hπS hqS hτ2 hτσ s s.2⟩

theorem tauWd (j : ℕ) (p p' : M j × powDivisorSubmonoid M ((qq * π - x ^ 2) * (qq * x ^ 2 - π))) (h : p ≈ p') :
    LocalizedModule.mk (τ j p.1) (powDivisorSubmonoidMap M S τ x π qq y1 y2 σ hSc hx hy1 hy2 hπS hqS hτ2 hτσ p.2) =
    LocalizedModule.mk (τ j p'.1) (powDivisorSubmonoidMap M S τ x π qq y1 y2 σ hSc hx hy1 hy2 hπS hqS hτ2 hτσ p'.2) := by
  obtain ⟨m, s⟩ := p
  obtain ⟨m', s'⟩ := p'
  obtain ⟨u, hu⟩ := h
  refine LocalizedModule.mk_eq.mpr ⟨powDivisorSubmonoidMap M S τ x π qq y1 y2 σ hSc hx hy1 hy2 hπS hqS hτ2 hτσ u, ?_⟩
  simp only [Submonoid.smul_def] at hu ⊢
  have := congrArg (τ j) hu
  rw [hτσ, hτσ, hτσ, hτσ] at this
  exact this

def localizedTau (j : ℕ) : LocalizedModule (powDivisorSubmonoid M ((qq * π - x ^ 2) * (qq * x ^ 2 - π))) (M j) →+
    LocalizedModule (powDivisorSubmonoid M ((qq * π - x ^ 2) * (qq * x ^ 2 - π))) (M j) where
  toFun w := LocalizedModule.liftOn w (fun p => LocalizedModule.mk (τ j p.1)
    (powDivisorSubmonoidMap M S τ x π qq y1 y2 σ hSc hx hy1 hy2 hπS hqS hτ2 hτσ p.2))
    (tauWd M S τ x π qq y1 y2 σ hSc hx hy1 hy2 hπS hqS hτ2 hτσ j)
  map_zero' := by
    rw [← LocalizedModule.zero_mk 1, LocalizedModule.liftOn_mk, map_zero]
    simp only [LocalizedModule.zero_mk]
  map_add' w1 w2 := by
    induction w1 using LocalizedModule.induction_on with
    | h m s =>
    induction w2 using LocalizedModule.induction_on with
    | h m' s' =>
    rw [LocalizedModule.mk_add_mk, LocalizedModule.liftOn_mk, LocalizedModule.liftOn_mk,
      LocalizedModule.liftOn_mk, LocalizedModule.mk_add_mk]
    refine LocalizedModule.mk_eq.mpr ⟨1, ?_⟩
    simp only [one_smul, Submonoid.smul_def, powDivisorSubmonoidMap, Submonoid.coe_mul]
    rw [← hτσ, ← hτσ, ← map_add, ← hτσ, mul_smul (s : T) (s' : T), hτσ, hτσ, smul_smul]

theorem localizedTau_mk (j : ℕ) (m : M j) (s : powDivisorSubmonoid M ((qq * π - x ^ 2) * (qq * x ^ 2 - π))) :
    localizedTau M S τ x π qq y1 y2 σ hSc hx hy1 hy2 hπS hqS hτ2 hτσ j (LocalizedModule.mk m s) =
    LocalizedModule.mk (τ j m) (powDivisorSubmonoidMap M S τ x π qq y1 y2 σ hSc hx hy1 hy2 hπS hqS hτ2 hτσ s) :=
  LocalizedModule.liftOn_mk (tauWd M S τ x π qq y1 y2 σ hSc hx hy1 hy2 hπS hqS hτ2 hτσ j) m s
end

end LengthDimensionTransfer
end ChangeOfWeight
end
end
section

noncomputable section
namespace ChangeOfWeight
namespace LengthDimensionTransfer

section
variable {T : Type} [CommRing T] (M : ℕ → Type) [∀ j, AddCommGroup (M j)] [∀ j, Module T (M j)]
  (S : Subring T) (τ : ∀ j, M j →+ M j) (x π qq y1 y2 : T) (σ : T → T)
  (hSc : ∀ s ∈ S, ∀ j (v : M j), τ j (s • v) = s • τ j v)
  (hx : ∀ j (v : M j), x • τ j (x • v) = π • τ j v) (hy1 : ∀ j (v : M j), (x * y1) • v = v)
  (hy2 : ∀ j (v : M j), (π * y2) • v = v) (hπS : π ∈ S) (hqS : qq ∈ S)
  (hτ2 : ∀ j (v : M j), (π * x ^ 2) • τ j (τ j v) = ((qq * π - x ^ 2) * (qq * x ^ 2 - π)) • v)
  (hτσ : ∀ f j (v : M j), τ j (f • v) = σ f • τ j v)
include hSc hx hy1 hy2 hπS hqS hτ2 hτσ

theorem localizedTau_smul (f : T) (j : ℕ) (w : LocalizedModule (powDivisorSubmonoid M ((qq * π - x ^ 2) * (qq * x ^ 2 - π))) (M j)) :
    localizedTau M S τ x π qq y1 y2 σ hSc hx hy1 hy2 hπS hqS hτ2 hτσ j (f • w) =
    σ f • localizedTau M S τ x π qq y1 y2 σ hSc hx hy1 hy2 hπS hqS hτ2 hτσ j w := by
  induction w using LocalizedModule.induction_on with
  | h m s =>
  rw [LocalizedModule.smul'_mk, localizedTau_mk, localizedTau_mk, hτσ, LocalizedModule.smul'_mk]

theorem localizedTau_smul_of_mem_subring (s : T) (hs : s ∈ S) (j : ℕ)
    (w : LocalizedModule (powDivisorSubmonoid M ((qq * π - x ^ 2) * (qq * x ^ 2 - π))) (M j)) :
    localizedTau M S τ x π qq y1 y2 σ hSc hx hy1 hy2 hπS hqS hτ2 hτσ j (s • w) =
    s • localizedTau M S τ x π qq y1 y2 σ hSc hx hy1 hy2 hπS hqS hτ2 hτσ j w := by
  induction w using LocalizedModule.induction_on with
  | h m t =>
  rw [LocalizedModule.smul'_mk, localizedTau_mk, localizedTau_mk, hSc s hs, LocalizedModule.smul'_mk]

theorem localizedTau_aeval_smul (g : Polynomial S) (j : ℕ)
    (w : LocalizedModule (powDivisorSubmonoid M ((qq * π - x ^ 2) * (qq * x ^ 2 - π))) (M j)) :
    localizedTau M S τ x π qq y1 y2 σ hSc hx hy1 hy2 hπS hqS hτ2 hτσ j (Polynomial.aeval x g • w) =
    Polynomial.aeval (π * y1) g • localizedTau M S τ x π qq y1 y2 σ hSc hx hy1 hy2 hπS hqS hτ2 hτσ j w := by
  induction w using LocalizedModule.induction_on with
  | h m t =>
  rw [LocalizedModule.smul'_mk, localizedTau_mk, localizedTau_mk, tauPoly M S τ x π y1 hSc hx hy1, LocalizedModule.smul'_mk]

theorem localized_intertwiner_sq (j : ℕ) (w : LocalizedModule (powDivisorSubmonoid M ((qq * π - x ^ 2) * (qq * x ^ 2 - π))) (M j)) :
    localizedTau M S τ x π qq y1 y2 σ hSc hx hy1 hy2 hπS hqS hτ2 hτσ j
      (localizedTau M S τ x π qq y1 y2 σ hSc hx hy1 hy2 hπS hqS hτ2 hτσ j w) =
    (y2 * y1 ^ 2 * ((qq * π - x ^ 2) * (qq * x ^ 2 - π))) • w := by
  induction w using LocalizedModule.induction_on with
  | h m s =>
  rw [localizedTau_mk, localizedTau_mk, LocalizedModule.smul'_mk]
  refine LocalizedModule.mk_eq.mpr ⟨1, ?_⟩
  simp only [one_smul, Submonoid.smul_def, powDivisorSubmonoidMap]
  rw [← tauTau M τ x π qq y1 y2 hy1 hy2 hτ2, ← hτσ, ← hτσ]
  rw [tauTau M τ x π qq y1 y2 hy1 hy2 hτ2, tauTau M τ x π qq y1 y2 hy1 hy2 hτ2, smul_comm]

theorem eq_zero_of_smul_localized_eq_zero (t : T) (ht : t ∈ powDivisorSubmonoid M ((qq * π - x ^ 2) * (qq * x ^ 2 - π))) (j : ℕ)
    (w : LocalizedModule (powDivisorSubmonoid M ((qq * π - x ^ 2) * (qq * x ^ 2 - π))) (M j)) (h : t • w = 0) : w = 0 := by
  induction w using LocalizedModule.induction_on with
  | h m s =>
  rw [LocalizedModule.smul'_mk, ← LocalizedModule.zero_mk 1, LocalizedModule.mk_eq] at h
  obtain ⟨u, hu⟩ := h
  simp only [one_smul, smul_zero, Submonoid.smul_def] at hu
  rw [← LocalizedModule.zero_mk 1, LocalizedModule.mk_eq]
  refine ⟨u * ⟨t, ht⟩, ?_⟩
  simp only [one_smul, smul_zero, Submonoid.smul_def, Submonoid.coe_mul, mul_smul]
  exact hu
end

end LengthDimensionTransfer
end ChangeOfWeight
end
end
section

noncomputable section
namespace ChangeOfWeight
namespace LengthDimensionTransfer

section
variable {T : Type} [CommRing T] (M : ℕ → Type) [∀ j, AddCommGroup (M j)] [∀ j, Module T (M j)]
  (S : Subring T) (τ : ∀ j, M j →+ M j) (x π qq y1 y2 : T) (σ : T → T)
  (hSc : ∀ s ∈ S, ∀ j (v : M j), τ j (s • v) = s • τ j v)
  (hx : ∀ j (v : M j), x • τ j (x • v) = π • τ j v) (hy1 : ∀ j (v : M j), (x * y1) • v = v)
  (hy2 : ∀ j (v : M j), (π * y2) • v = v) (hπS : π ∈ S) (hqS : qq ∈ S)
  (hτ2 : ∀ j (v : M j), (π * x ^ 2) • τ j (τ j v) = ((qq * π - x ^ 2) * (qq * x ^ 2 - π)) • v)
  (hτσ : ∀ f j (v : M j), τ j (f • v) = σ f • τ j v)

include hy1 hy2 in
theorem cMem : y2 * y1 ^ 2 * ((qq * π - x ^ 2) * (qq * x ^ 2 - π)) ∈
    powDivisorSubmonoid M ((qq * π - x ^ 2) * (qq * x ^ 2 - π)) := by
  refine ⟨π * x ^ 2, 1, ?_⟩
  have hz : Acts M (x * y1) 1 := fun j v => by rw [hy1, one_smul]
  have hp : Acts M (π * y2) 1 := fun j v => by rw [hy2, one_smul]
  refine actTrans M (actEq M (?_ : _ = ((qq * π - x ^ 2) * (qq * x ^ 2 - π)) ^ 1 * ((π * y2) * (x * y1) ^ 2))) ?_
  · ring
  · have := actMul M (actRefl M (((qq * π - x ^ 2) * (qq * x ^ 2 - π)) ^ 1)) (actMul M hp (actPow M hz 2))
    simp only [one_pow, mul_one] at this
    exact this

theorem dMem : (qq * π - x ^ 2) * (qq * x ^ 2 - π) ∈ powDivisorSubmonoid M ((qq * π - x ^ 2) * (qq * x ^ 2 - π)) :=
  ⟨1, 1, actEq M (by ring)⟩

include hy1 hy2 in
theorem cSurj (j : ℕ) (w : LocalizedModule (powDivisorSubmonoid M ((qq * π - x ^ 2) * (qq * x ^ 2 - π))) (M j)) :
    ∃ w', (y2 * y1 ^ 2 * ((qq * π - x ^ 2) * (qq * x ^ 2 - π))) • w' = w := by
  induction w using LocalizedModule.induction_on with
  | h m s =>
  refine ⟨LocalizedModule.mk ((π * x ^ 2) • m) (⟨_, dMem M x π qq⟩ * s), ?_⟩
  rw [LocalizedModule.smul'_mk, smul_smul]
  obtain ⟨u, k, hk⟩ := cMem M x π qq y1 y2 hy1 hy2
  have h1 : (y2 * y1 ^ 2 * ((qq * π - x ^ 2) * (qq * x ^ 2 - π)) * (π * x ^ 2)) • m =
      ((qq * π - x ^ 2) * (qq * x ^ 2 - π)) • m := by
    have hz : Acts M (x * y1) 1 := fun j v => by rw [hy1, one_smul]
    have hp : Acts M (π * y2) 1 := fun j v => by rw [hy2, one_smul]
    have e : y2 * y1 ^ 2 * ((qq * π - x ^ 2) * (qq * x ^ 2 - π)) * (π * x ^ 2) =
      ((qq * π - x ^ 2) * (qq * x ^ 2 - π)) * ((π * y2) * (x * y1) ^ 2) := by ring
    rw [e, mul_smul]
    congr 1
    rw [mul_smul (π * y2), pow_two, mul_smul (x * y1), hy1, hy1, hy2]
  rw [h1]
  have := LocalizedModule.mk_cancel_common_left
    (⟨_, dMem M x π qq⟩ : powDivisorSubmonoid M ((qq * π - x ^ 2) * (qq * x ^ 2 - π))) s m
  simpa only [Submonoid.smul_def] using this

include hSc hx hy1 hy2 hπS hqS hτ2 hτσ in
theorem localizedTau_bijective (j : ℕ) : Function.Bijective (localizedTau M S τ x π qq y1 y2 σ hSc hx hy1 hy2 hπS hqS hτ2 hτσ j) := by
  constructor
  · intro w1 w2 h
    have h2 := congrArg (localizedTau M S τ x π qq y1 y2 σ hSc hx hy1 hy2 hπS hqS hτ2 hτσ j) h
    rw [localized_intertwiner_sq, localized_intertwiner_sq] at h2
    have h3 : (y2 * y1 ^ 2 * ((qq * π - x ^ 2) * (qq * x ^ 2 - π))) • (w1 - w2) = 0 := by
      rw [smul_sub, h2, sub_self]
    exact sub_eq_zero.mp (eq_zero_of_smul_localized_eq_zero M S τ x π qq y1 y2 σ hSc hx hy1 hy2 hπS hqS hτ2 hτσ _
      (cMem M x π qq y1 y2 hy1 hy2) j _ h3)
  · intro w
    obtain ⟨w', rfl⟩ := cSurj M x π qq y1 y2 hy1 hy2 j w
    exact ⟨localizedTau M S τ x π qq y1 y2 σ hSc hx hy1 hy2 hπS hqS hτ2 hτσ j w', localized_intertwiner_sq M S τ x π qq y1 y2 σ hSc hx hy1 hy2
      hπS hqS hτ2 hτσ j w'⟩

include hSc hx hy1 hy2 hπS hqS hτ2 hτσ in
theorem sigSig (f : T) :
    Acts (fun j => LocalizedModule (powDivisorSubmonoid M ((qq * π - x ^ 2) * (qq * x ^ 2 - π))) (M j)) (σ (σ f)) f := by
  intro j w
  have h1 : (y2 * y1 ^ 2 * ((qq * π - x ^ 2) * (qq * x ^ 2 - π))) • (σ (σ f) • w - f • w) = 0 := by
    rw [smul_sub, smul_comm _ (σ (σ f)), ← localized_intertwiner_sq M S τ x π qq y1 y2 σ hSc hx hy1 hy2 hπS hqS hτ2 hτσ,
      ← localizedTau_smul, ← localizedTau_smul, localized_intertwiner_sq M S τ x π qq y1 y2 σ hSc hx hy1 hy2 hπS hqS hτ2 hτσ, smul_comm, sub_self]
  exact sub_eq_zero.mp (eq_zero_of_smul_localized_eq_zero M S τ x π qq y1 y2 σ hSc hx hy1 hy2 hπS hqS hτ2 hτσ _
    (cMem M x π qq y1 y2 hy1 hy2) j _ h1)
end

end LengthDimensionTransfer
end ChangeOfWeight
end
end
section

noncomputable section
namespace ChangeOfWeight
namespace LengthDimensionTransfer

section
variable {T : Type} [CommRing T] (N : ℕ → Type) [∀ j, AddCommGroup (N j)] [∀ j, Module T (N j)]
  (τ : ∀ j, N j →+ N j) (σ : T → T) (hbij : ∀ j, Function.Bijective (τ j))
  (hτσ : ∀ f j (w : N j), τ j (f • w) = σ f • τ j w) (hσσ : ∀ f, Acts N (σ (σ f)) f)
  (ξ : Ideal T) [ξ.IsPrime] (hs : ∃ j, lgP ξ (N j) ≠ 0)

include hbij hτσ hσσ hs in
theorem conjLen (j : ℕ) :
    haveI := conjugatePrime_isPrime N τ σ (fun j => (hbij j).2) hτσ ξ hs
    lgP (conjugatePrime N τ σ (fun j => (hbij j).2) hτσ ξ hs) (N j) = lgP ξ (N j) := by
  have hsurj : ∀ j, Function.Surjective (τ j) := fun j => (hbij j).2
  set ξ' := conjugatePrime N τ σ hsurj hτσ ξ hs with hξ'd
  have := conjugatePrime_isPrime N τ σ hsurj hτσ ξ hs
  have hmem : ∀ f, f ∈ ξ' ↔ σ f ∈ ξ := fun f => Iff.rfl
  let cs : ξ'.primeCompl → ξ.primeCompl := fun s => ⟨σ s, fun h => s.2 ((hmem s).mpr h)⟩
  have hcs : ∀ s, ((cs s : ξ.primeCompl) : T) = σ s := fun s => rfl
  let Φf : N j × ξ'.primeCompl → LocalizedModule ξ.primeCompl (N j) :=
    fun p => LocalizedModule.mk (τ j p.1) (cs p.2)
  have wd : ∀ p p' : N j × ξ'.primeCompl, p ≈ p' → Φf p = Φf p' := by
    rintro ⟨m, s⟩ ⟨m', s'⟩ h
    obtain ⟨u, hu⟩ := h
    refine LocalizedModule.mk_eq.mpr ⟨cs u, ?_⟩
    simp only [Submonoid.smul_def] at hu ⊢
    have := congrArg (τ j) hu
    rw [hτσ, hτσ, hτσ, hτσ] at this
    exact this
  have hΦmk : ∀ m s, LocalizedModule.liftOn (LocalizedModule.mk m s) Φf wd =
      LocalizedModule.mk (τ j m) (cs s) := fun m s => LocalizedModule.liftOn_mk wd m s
  let Φ : LocalizedModule ξ'.primeCompl (N j) →+ LocalizedModule ξ.primeCompl (N j) :=
    { toFun := fun w => LocalizedModule.liftOn w Φf wd
      map_zero' := by
        show LocalizedModule.liftOn 0 Φf wd = 0
        rw [← LocalizedModule.zero_mk 1, hΦmk, map_zero, LocalizedModule.zero_mk]
      map_add' := fun w1 w2 => by
        induction w1 using LocalizedModule.induction_on with
        | h m s =>
        induction w2 using LocalizedModule.induction_on with
        | h m' s' =>
        show LocalizedModule.liftOn _ Φf wd = LocalizedModule.liftOn _ Φf wd + LocalizedModule.liftOn _ Φf wd
        rw [LocalizedModule.mk_add_mk, hΦmk, hΦmk, hΦmk, LocalizedModule.mk_add_mk]
        refine LocalizedModule.mk_eq.mpr ⟨1, ?_⟩
        simp only [one_smul, Submonoid.smul_def, map_add, hτσ, Submonoid.coe_mul, hcs]
        exact (σMul N τ σ hsurj hτσ s s' j _).symm }
  have hΦ : ∀ m s, Φ (LocalizedModule.mk m s) = LocalizedModule.mk (τ j m) (cs s) := hΦmk
  have hσσc : ∀ u : T, u ∉ ξ → σ u ∉ ξ' := fun u hu h => hu ((actMem N ξ hs (hσσ u)).mp ((hmem _).mp h))
  have hinj : Function.Injective Φ := by
    rw [injective_iff_map_eq_zero]
    intro w hw
    induction w using LocalizedModule.induction_on with
    | h m s =>
    rw [hΦ, ← LocalizedModule.zero_mk 1, LocalizedModule.mk_eq] at hw
    obtain ⟨u, hu⟩ := hw
    simp only [one_smul, smul_zero, Submonoid.smul_def] at hu
    have h1 : τ j (σ u • m) = τ j 0 := by rw [hτσ, hσσ, hu, map_zero]
    have h2 := (hbij j).1 h1
    rw [← LocalizedModule.zero_mk 1, LocalizedModule.mk_eq]
    refine ⟨⟨σ u, hσσc u u.2⟩, ?_⟩
    simp only [one_smul, smul_zero, Submonoid.smul_def]
    exact h2
  have hsur : Function.Surjective Φ := by
    intro w
    induction w using LocalizedModule.induction_on with
    | h n u =>
    obtain ⟨m, rfl⟩ := hsurj j n
    refine ⟨LocalizedModule.mk m ⟨σ u, hσσc u u.2⟩, ?_⟩
    rw [hΦ]
    refine LocalizedModule.mk_eq.mpr ⟨1, ?_⟩
    simp only [one_smul, Submonoid.smul_def, hcs]
    exact (hσσ u j _).symm
  let e := AddEquiv.ofBijective Φ ⟨hinj, hsur⟩
  have he : ∀ w, e w = Φ w := fun w => rfl
  have h1 : ∀ a : Localization.AtPrime ξ', ∃ b : Localization.AtPrime ξ, ∀ w, e (a • w) = b • e w := by
    intro a
    induction a using Localization.induction_on with
    | H p =>
    obtain ⟨f, s⟩ := p
    refine ⟨Localization.mk (σ f) (cs s), fun w => ?_⟩
    induction w using LocalizedModule.induction_on with
    | h m t =>
    rw [he, he, LocalizedModule.mk_smul_mk, hΦ, hΦ, LocalizedModule.mk_smul_mk]
    refine LocalizedModule.mk_eq.mpr ⟨1, ?_⟩
    simp only [one_smul, Submonoid.smul_def, hτσ, Submonoid.coe_mul, hcs]
    exact (σMul N τ σ hsurj hτσ s t j _).symm
  have h2 : ∀ b : Localization.AtPrime ξ, ∃ a : Localization.AtPrime ξ', ∀ w, e (a • w) = b • e w := by
    intro b
    induction b using Localization.induction_on with
    | H p =>
    obtain ⟨g, u⟩ := p
    refine ⟨Localization.mk (σ g) ⟨σ u, hσσc u u.2⟩, fun w => ?_⟩
    induction w using LocalizedModule.induction_on with
    | h m t =>
    rw [he, he, LocalizedModule.mk_smul_mk, hΦ, hΦ, LocalizedModule.mk_smul_mk]
    refine LocalizedModule.mk_eq.mpr ⟨1, ?_⟩
    simp only [one_smul, Submonoid.smul_def, hτσ, Submonoid.coe_mul, hcs]
    rw [hσσ g, σMul N τ σ hsurj hτσ (σ (u : T)) (t : T)]
    have h3 := hσσ (u : T) j (σ (t : T) • g • τ j m)
    simp only [smul_smul] at h3 ⊢
    simpa only [mul_assoc] using h3.symm
  exact length_eq_of_addEquiv_semilinear e h1 h2
end

end LengthDimensionTransfer
end ChangeOfWeight
end
end
section

noncomputable section
namespace ChangeOfWeight
namespace LengthDimensionTransfer

theorem locTrans {T : Type} [CommRing T] (M : Type) [AddCommGroup M] [Module T M] (Sg : Submonoid T)
    (P : Ideal T) [P.IsPrime] (hSg : Sg ≤ P.primeCompl) :
    lgP P (LocalizedModule Sg M) = lgP P M := by
  let g : M →ₗ[T] LocalizedModule P.primeCompl (LocalizedModule Sg M) :=
    (LocalizedModule.mkLinearMap P.primeCompl (LocalizedModule Sg M)).comp (LocalizedModule.mkLinearMap Sg M)
  have hg : ∀ m, g m = LocalizedModule.mk (LocalizedModule.mk m 1) 1 := fun m => rfl
  have hloc : IsLocalizedModule P.primeCompl g := by
    refine ⟨fun x => IsLocalizedModule.map_units
      (LocalizedModule.mkLinearMap P.primeCompl (LocalizedModule Sg M)) x, fun y => ?_, fun {x₁ x₂} h => ?_⟩
    · induction y using LocalizedModule.induction_on with
      | h w t =>
      induction w using LocalizedModule.induction_on with
      | h m s =>
      refine ⟨(m, ⟨s, hSg s.2⟩ * t), ?_⟩
      show ((s : T) * t) • LocalizedModule.mk (LocalizedModule.mk m s) t = g m
      have e1 : ((s : T) • LocalizedModule.mk m s : LocalizedModule Sg M) = LocalizedModule.mk m 1 := by
        rw [LocalizedModule.smul'_mk]; exact LocalizedModule.mk_cancel s m
      have e2 : ∀ w : LocalizedModule Sg M, ((t : T) • LocalizedModule.mk w t :
          LocalizedModule P.primeCompl (LocalizedModule Sg M)) = LocalizedModule.mk w 1 := fun w => by
        rw [LocalizedModule.smul'_mk]; exact LocalizedModule.mk_cancel t w
      rw [hg, mul_comm, mul_smul, LocalizedModule.smul'_mk, e1, e2]
    · rw [hg, hg, LocalizedModule.mk_eq] at h
      obtain ⟨u, hu⟩ := h
      simp only [one_smul, Submonoid.smul_def, LocalizedModule.smul'_mk] at hu
      rw [LocalizedModule.mk_eq] at hu
      obtain ⟨v, hv⟩ := hu
      simp only [one_smul, Submonoid.smul_def] at hv
      refine ⟨⟨v, hSg v.2⟩ * u, ?_⟩
      simp only [Submonoid.smul_def, Submonoid.coe_mul, mul_smul]
      exact hv
  let e := (IsLocalizedModule.iso P.primeCompl g).extendScalarsOfIsLocalization P.primeCompl
    (Localization.AtPrime P)
  unfold lgP
  exact e.length_eq.symm

end LengthDimensionTransfer
end ChangeOfWeight
end
end
section

noncomputable section
namespace ChangeOfWeight
namespace LengthDimensionTransfer

theorem actSum {T : Type} [CommRing T] (M : ℕ → Type) [∀ j, AddCommGroup (M j)] [∀ j, Module T (M j)]
    {ι : Type} (s : Finset ι) (a b : ι → T) (h : ∀ i ∈ s, Acts M (a i) (b i)) :
    Acts M (∑ i ∈ s, a i) (∑ i ∈ s, b i) := fun j w => by
  rw [Finset.sum_smul, Finset.sum_smul]
  exact Finset.sum_congr rfl fun i hi => h i hi j w

theorem intertwinerTransfer_holds : ChangeOfWeight.T.IntertwinerTransfer := by
  intro T _ M _ _ S τ x π qq ξ _ hπS hqS hSc hgen hx hτ2 hy1e hy2e hint hD hsM
  obtain ⟨y1, hy1⟩ := hy1e
  obtain ⟨y2, hy2⟩ := hy2e
  classical
  let G : T → Polynomial S := fun f => Classical.choose (hgen f)
  have hG : ∀ f j (v : M j), f • v = Polynomial.aeval x (G f) • v := fun f => Classical.choose_spec (hgen f)
  let σ : T → T := fun f => Polynomial.aeval (π * y1) (G f)
  have hτσ : ∀ f j (v : M j), τ j (f • v) = σ f • τ j v := by
    intro f j v
    rw [hG, tauPoly M S τ x π y1 hSc hx hy1]
  have hbij := localizedTau_bijective M S τ x π qq y1 y2 σ hSc hx hy1 hy2 hπS hqS hτ2 hτσ
  have hτσN := localizedTau_smul M S τ x π qq y1 y2 σ hSc hx hy1 hy2 hπS hqS hτ2 hτσ
  have hσσN := sigSig M S τ x π qq y1 y2 σ hSc hx hy1 hy2 hπS hqS hτ2 hτσ
  have hSgξ : powDivisorSubmonoid M ((qq * π - x ^ 2) * (qq * x ^ 2 - π)) ≤ ξ.primeCompl := by
    rintro t ⟨u, k, h⟩ ht
    apply hD
    have h1 : t * u ∈ ξ := ξ.mul_mem_right u ht
    exact Ideal.IsPrime.mem_of_pow_mem inferInstance k ((actMem M ξ hsM h).mp h1)
  have hlenN : ∀ j, lgP ξ (LocalizedModule (powDivisorSubmonoid M ((qq * π - x ^ 2) * (qq * x ^ 2 - π))) (M j)) =
      lgP ξ (M j) := fun j => locTrans (M j) _ ξ hSgξ
  have hsN : ∃ j, lgP ξ (LocalizedModule (powDivisorSubmonoid M ((qq * π - x ^ 2) * (qq * x ^ 2 - π))) (M j)) ≠ 0 := by
    obtain ⟨j₀, hj₀⟩ := hsM
    exact ⟨j₀, by rw [hlenN]; exact hj₀⟩
  have hsurjN := fun j => (hbij j).2
  set ξ' := conjugatePrime (fun j => LocalizedModule (powDivisorSubmonoid M ((qq * π - x ^ 2) * (qq * x ^ 2 - π))) (M j))
    (localizedTau M S τ x π qq y1 y2 σ hSc hx hy1 hy2 hπS hqS hτ2 hτσ) σ hsurjN hτσN ξ hsN with hξ'd
  have hξ' : ξ'.IsPrime := conjugatePrime_isPrime _ _ σ hsurjN hτσN ξ hsN
  have hmem' : ∀ f, f ∈ ξ' ↔ σ f ∈ ξ := fun f => Iff.rfl
  have hSgξ' : powDivisorSubmonoid M ((qq * π - x ^ 2) * (qq * x ^ 2 - π)) ≤ ξ'.primeCompl := fun t ht h =>
    hSgξ (map_mem_powDivisorSubmonoid M S τ x π qq y1 y2 σ hSc hx hy1 hy2 hπS hqS hτ2 hτσ t ht) ((hmem' t).mp h)
  have hkillN : ∀ h : T, (∀ j (v : M j), h • v = 0) →
      Acts (fun j => LocalizedModule (powDivisorSubmonoid M ((qq * π - x ^ 2) * (qq * x ^ 2 - π))) (M j)) h 0 := by
    intro h hk j w
    induction w using LocalizedModule.induction_on with
    | h m s => rw [LocalizedModule.smul'_mk, hk, LocalizedModule.zero_mk, zero_smul]
  have hσkill : ∀ h : T, (∀ j (v : M j), h • v = 0) → h ∈ ξ' := by
    intro h hk
    have h1 : Acts (fun j => LocalizedModule (powDivisorSubmonoid M ((qq * π - x ^ 2) * (qq * x ^ 2 - π))) (M j)) (σ h) 0 :=
      opEq _ _ hsurjN fun j w => by rw [← hτσN, hkillN h hk j w, zero_smul, map_zero, zero_smul]
    exact (hmem' h).mpr ((actMem _ ξ hsN h1).mpr ξ.zero_mem)
  have hkillξ : ∀ h : T, (∀ j (v : M j), h • v = 0) → h ∈ ξ := fun h hk =>
    (actMem M ξ hsM (fun j v => by rw [hk, zero_smul])).mpr ξ.zero_mem
  have hSmem : ∀ s ∈ S, (s ∈ ξ' ↔ s ∈ ξ) := by
    intro s hs
    have h1 : Acts (fun j => LocalizedModule (powDivisorSubmonoid M ((qq * π - x ^ 2) * (qq * x ^ 2 - π))) (M j)) (σ s) s :=
      opEq _ _ hsurjN fun j w => by
        rw [← hτσN, localizedTau_smul_of_mem_subring M S τ x π qq y1 y2 σ hSc hx hy1 hy2 hπS hqS hτ2 hτσ s hs]
    rw [hmem']
    exact actMem _ ξ hsN h1
  refine ⟨ξ', hξ', ?_, ?_, ?_⟩
  · intro j
    rw [← locTrans (M j) _ ξ' hSgξ', ← hlenN j]
    exact conjLen _ _ σ hbij hτσN hσσN ξ hsN j
  · have hc : ξ'.comap S.subtype = ξ.comap S.subtype := by
      ext s
      exact hSmem s s.2
    rw [LengthDimensionTransfer.dimInt S ξ' (fun f => by
        obtain ⟨P, hPm, hP⟩ := hint f
        exact ⟨P, hPm, hσkill _ hP⟩),
      LengthDimensionTransfer.dimInt S ξ (fun f => by
        obtain ⟨P, hPm, hP⟩ := hint f
        exact ⟨P, hPm, hkillξ _ hP⟩), hc]
  · intro g d hd
    have hz : Acts M (x * y1) 1 := fun j v => by rw [hy1, one_smul]
    have hxξ : x ∉ ξ := fun h => by
      have h1 : x * y1 ∈ ξ := ξ.mul_mem_right y1 h
      have h2 : (1 : T) ∈ ξ := (actMem M ξ hsM hz).mp h1
      exact (inferInstance : ξ.IsPrime).ne_top ((Ideal.eq_top_iff_one _).mpr h2)
    have h1 : Acts (fun j => LocalizedModule (powDivisorSubmonoid M ((qq * π - x ^ 2) * (qq * x ^ 2 - π))) (M j))
        (σ (Polynomial.aeval x g)) (Polynomial.aeval (π * y1) g) :=
      opEq _ _ hsurjN fun j w => by
        rw [← hτσN, localizedTau_aeval_smul M S τ x π qq y1 y2 σ hSc hx hy1 hy2 hπS hqS hτ2 hτσ]
    have h2 : Acts M (ChangeOfWeight.T.reversedHomogenization S x π d g) (x ^ d * Polynomial.aeval (π * y1) g) := by
      unfold ChangeOfWeight.T.reversedHomogenization
      rw [Polynomial.aeval_eq_sum_range' (Nat.lt_succ_of_le hd), Finset.mul_sum]
      apply actSum
      intro k hk
      have hk' : k ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      have e : x ^ d * (g.coeff k • (π * y1) ^ k) = (g.coeff k : T) * π ^ k * x ^ (d - k) * (x * y1) ^ k := by
        rw [Algebra.smul_def, show algebraMap S T (g.coeff k) = (g.coeff k : T) from rfl,
          show x ^ d = x ^ (d - k) * x ^ k by rw [← pow_add, Nat.sub_add_cancel hk']]
        ring
      rw [e]
      have := actMul M (actRefl M ((g.coeff k : T) * π ^ k * x ^ (d - k))) (actPow M hz k)
      rw [one_pow, mul_one] at this
      exact actSymm M this
    rw [hmem', actMem _ ξ hsN h1, actMem M ξ hsM h2]
    constructor
    · intro h
      exact ξ.mul_mem_left _ h
    · intro h
      exact ((inferInstance : ξ.IsPrime).mem_or_mem h).resolve_left
        (fun hx' => hxξ (Ideal.IsPrime.mem_of_pow_mem inferInstance d hx'))

end LengthDimensionTransfer
end ChangeOfWeight
end
end
section

noncomputable section
namespace ChangeOfWeight
namespace IndicatorCocharacter
set_option linter.unusedSectionVars false
open EichlerShimuraIwahori.BernsteinThetaCommutation EichlerShimuraIwahori.IwahoriHeckeStatements

section
variable {R : Type} [Ring R]

theorem commute_nsmul_one (n : ℕ) (x : R) : Commute x (n • (1 : R)) := (Commute.one_right x).smul_right n

theorem commute_of_commute_nsmul {n : ℕ} (hn : IsUnit (n • (1 : R))) {t X : R} (h : Commute t (n • X)) : Commute t X := by
  obtain ⟨u, hu⟩ := hn
  have hX : X = ((u⁻¹ : Rˣ) : R) * (n • X) := by
    rw [show n • X = (u : R) * X by rw [hu, smul_mul_assoc, one_mul], ← mul_assoc, Units.inv_mul, one_mul]
  rw [hX]
  refine Commute.mul_right ?_ h
  have : Commute t (u : R) := by rw [hu]; exact commute_nsmul_one n t
  exact this.units_inv_right

theorem nsmul_cancel_of_isUnit {n : ℕ} (hn : IsUnit (n • (1 : R))) {X Y : R} (h : n • X = n • Y) : X = Y := by
  obtain ⟨u, hu⟩ := hn
  have e : ∀ Z : R, Z = ((u⁻¹ : Rˣ) : R) * (n • Z) := fun Z => by
    rw [show n • Z = (u : R) * Z by rw [hu, smul_mul_assoc, one_mul], ← mul_assoc, Units.inv_mul, one_mul]
  rw [e X, e Y, h]

variable {q : ℕ} {U : ℕ → R}

theorem ratio_mul_eq_pow_smul_succ (hUu : ∀ j, IsUnit (U j)) (j : ℕ) : thR q U j * U j = q ^ j • U (j + 1) := by
  unfold thR
  rw [smul_mul_assoc, mul_assoc, Ring.inverse_mul_cancel _ (hUu j), mul_one]

theorem adjacentSwapIndex_of_ne (i j : ℕ) (h1 : j ≠ i) (h2 : j ≠ i + 1) : adjacentSwapIndex i j = j := by
  unfold adjacentSwapIndex; rw [if_neg h1, if_neg h2]

theorem adjacentSwapIndex_self (i : ℕ) : adjacentSwapIndex i i = i + 1 := by unfold adjacentSwapIndex; simp

theorem pow_unit (hq : IsUnit (q • (1 : R))) (j : ℕ) : IsUnit ((q ^ j) • (1 : R)) := by
  have : (q ^ j) • (1 : R) = (q • (1 : R)) ^ j := by
    rw [smul_pow, one_pow]
  rw [this]; exact hq.pow j

variable (hq : IsUnit (q • (1 : R))) (hUu : ∀ j, IsUnit (U j)) (hUc : ∀ j k, U j * U k = U k * U j)
  (hU0 : U 0 = 1) {m i : ℕ} (hi : i + 1 < m) {τ : R}
  (hθ : ∀ j, j < m → τ * thR q U j = thR q U (adjacentSwapIndex i j) * τ)
include hq hUu hUc hU0 hi hθ

theorem tau_low : ∀ k, k ≤ i → Commute τ (U k) := by
  intro k
  induction k with
  | zero => intro _; rw [hU0]; exact Commute.one_right τ
  | succ k ih =>
    intro hk
    have h1 := ih (by omega)
    have h2 : Commute τ (thR q U k) := by
      have := hθ k (by omega)
      rw [adjacentSwapIndex_of_ne i k (by omega) (by omega)] at this
      exact this
    have h3 : Commute τ (q ^ k • U (k + 1)) := by rw [← ratio_mul_eq_pow_smul_succ hUu]; exact h2.mul_right h1
    exact commute_of_commute_nsmul (pow_unit hq k) h3

theorem commute_ratio_succ_mul_ratio : Commute τ (thR q U (i + 1) * thR q U i) := by
  have a1 := hθ i (by omega)
  have a2 := hθ (i + 1) hi
  rw [adjacentSwapIndex_self] at a1
  have a3 : adjacentSwapIndex i (i + 1) = i := by unfold adjacentSwapIndex; simp
  rw [a3] at a2
  have hc := (commute_bernsteinTheta (q := q) hUu hUc i (i + 1)).eq
  show τ * (thR q U (i + 1) * thR q U i) = thR q U (i + 1) * thR q U i * τ
  rw [← mul_assoc, a2, mul_assoc, a1, ← mul_assoc, hc]

theorem tau_high : ∀ k, i + 2 ≤ k → k ≤ m → Commute τ (U k) := by
  intro k hk
  induction k with
  | zero => omega
  | succ k ih =>
    intro hkm
    by_cases hb : k = i + 1
    · subst hb
      have e : (q ^ i * q ^ (i + 1)) • U (i + 2) = (thR q U (i + 1) * thR q U i) * U i := by
        rw [mul_assoc, ratio_mul_eq_pow_smul_succ hUu, mul_smul_comm, ratio_mul_eq_pow_smul_succ hUu, smul_smul]
      have h3 : Commute τ ((q ^ i * q ^ (i + 1)) • U (i + 2)) := by
        rw [e]; exact (commute_ratio_succ_mul_ratio hq hUu hUc hU0 hi hθ).mul_right (tau_low hq hUu hUc hU0 hi hθ i le_rfl)
      refine commute_of_commute_nsmul ?_ h3
      rw [← pow_add]; exact pow_unit hq _
    · have h1 := ih (by omega) (by omega)
      have h2 : Commute τ (thR q U k) := by
        have := hθ k (by omega)
        rw [adjacentSwapIndex_of_ne i k (by omega) (by omega)] at this
        exact this
      have h3 : Commute τ (q ^ k • U (k + 1)) := by rw [← ratio_mul_eq_pow_smul_succ hUu]; exact h2.mul_right h1
      exact commute_of_commute_nsmul (pow_unit hq k) h3

theorem tau_x : U (i + 1) * τ * U (i + 1) = q • (U i * U (i + 2) * τ) := by
  have a1 := hθ i (by omega)
  rw [adjacentSwapIndex_self] at a1
  have hl := tau_low hq hUu hUc hU0 hi hθ i le_rfl
  refine nsmul_cancel_of_isUnit (pow_unit hq i) ?_
  have e1 : q ^ i • (U (i + 1) * τ * U (i + 1)) = U (i + 1) * thR q U (i + 1) * U i * τ := by
    calc q ^ i • (U (i + 1) * τ * U (i + 1)) = U (i + 1) * τ * (q ^ i • U (i + 1)) := by
          rw [mul_smul_comm]
      _ = U (i + 1) * (τ * thR q U i) * U i := by rw [← ratio_mul_eq_pow_smul_succ hUu]; simp only [mul_assoc]
      _ = U (i + 1) * thR q U (i + 1) * (τ * U i) := by rw [a1]; simp only [mul_assoc]
      _ = U (i + 1) * thR q U (i + 1) * U i * τ := by rw [hl.eq]; simp only [mul_assoc]
  have e2 : U (i + 1) * thR q U (i + 1) = q ^ (i + 1) • U (i + 2) := by
    unfold thR
    rw [mul_smul_comm, ← mul_assoc, hUc (i + 1) (i + 2), mul_assoc, Ring.mul_inverse_cancel _ (hUu _), mul_one]
  rw [e1, e2, smul_mul_assoc, smul_mul_assoc, smul_smul, ← pow_succ, hUc (i + 2) i]
end
end IndicatorCocharacter
end ChangeOfWeight
end
end
section

noncomputable section
namespace ChangeOfWeight
namespace IndicatorCocharacter
set_option linter.unusedSectionVars false
open EichlerShimuraIwahori.BernsteinThetaCommutation EichlerShimuraIwahori.IwahoriHeckeStatements

theorem commute_of_forall_mul_comm {R : Type} [Ring R] {U : ℕ → R} (hUc : ∀ j k, U j * U k = U k * U j) (j k : ℕ) :
    Commute (U j) (U k) := hUc j k

section
variable {R : Type} [Ring R] {q : ℕ} {U : ℕ → R}
  (hq : IsUnit (q • (1 : R))) (hUu : ∀ j, IsUnit (U j)) (hUc : ∀ j k, U j * U k = U k * U j) (i : ℕ)
include hq hUu hUc


theorem smul_mul_mul_ratio_eq_ratio_succ_mul_sq : q • (U i * U (i + 2)) * thR q U i = thR q U (i + 1) * (U (i + 1) * U (i + 1)) := by
  unfold thR
  have h1 : U i * U (i + 2) * (U (i + 1) * Ring.inverse (U i)) = U (i + 2) * U (i + 1) := by
    have c1 := (commute_hecke_ringInverse hUu hUc (i + 2) i).eq
    have c2 := (commute_hecke_ringInverse hUu hUc (i + 1) i).eq
    calc U i * U (i + 2) * (U (i + 1) * Ring.inverse (U i))
        = U i * (U (i + 2) * U (i + 1) * Ring.inverse (U i)) := by simp only [mul_assoc]
      _ = U i * (Ring.inverse (U i) * (U (i + 2) * U (i + 1))) := by
          rw [mul_assoc (U (i + 2)), c2, ← mul_assoc (U (i + 2)), c1, mul_assoc (Ring.inverse (U i))]
      _ = U (i + 2) * U (i + 1) := by rw [← mul_assoc, Ring.mul_inverse_cancel _ (hUu i), one_mul]
  have h2 : U (i + 2) * Ring.inverse (U (i + 1)) * (U (i + 1) * U (i + 1)) = U (i + 2) * U (i + 1) := by
    rw [← mul_assoc, mul_assoc (U (i + 2)), Ring.inverse_mul_cancel _ (hUu _), mul_one]
  rw [smul_mul_assoc, mul_smul_comm, h1, smul_smul, smul_mul_assoc, h2, ← pow_succ']

theorem smul_mul_mul_ratio_mul_inverse_eq_sq : q • (U i * U (i + 2)) * (thR q U i * Ring.inverse (thR q U (i + 1))) = U (i + 1) * U (i + 1) := by
  have cU := commute_of_forall_mul_comm hUc
  have u1 := unitTh hq hUu (i + 1)
  have cb : Commute (U (i + 1) * U (i + 1)) (Ring.inverse (thR q U (i + 1))) := by
    refine commute_ringInverse_of_isUnit u1 ?_
    have := commute_bernsteinTheta_of_commute (q := q) hUu (x := U (i + 1) * U (i + 1)) (i + 1)
      (Commute.mul_left (cU _ _) (cU _ _)) (Commute.mul_left (cU _ _) (cU _ _))
    exact this
  rw [← mul_assoc, smul_mul_mul_ratio_eq_ratio_succ_mul_sq hq hUu hUc, mul_assoc, cb.eq, ← mul_assoc, Ring.mul_inverse_cancel _ u1, one_mul]

theorem sq_mul_ratio_succ_mul_inverse_eq_smul : U (i + 1) * U (i + 1) * (thR q U (i + 1) * Ring.inverse (thR q U i)) = q • (U i * U (i + 2)) := by
  have cU := commute_of_forall_mul_comm hUc
  have u0 := unitTh hq hUu i
  have cb : Commute (U (i + 1) * U (i + 1)) (thR q U (i + 1)) :=
    commute_bernsteinTheta_of_commute (q := q) hUu (i + 1) (Commute.mul_left (cU _ _) (cU _ _)) (Commute.mul_left (cU _ _) (cU _ _))
  rw [← mul_assoc, cb.eq, ← smul_mul_mul_ratio_eq_ratio_succ_mul_sq hq hUu hUc, mul_assoc, Ring.mul_inverse_cancel _ u0, mul_one]

theorem tau_sq {τ : R} (h : τ * τ = (q • (1 : R) - thR q U i * Ring.inverse (thR q U (i + 1))) *
      (q • (1 : R) - thR q U (i + 1) * Ring.inverse (thR q U i))) :
    (q • (U i * U (i + 2)) * (U (i + 1) * U (i + 1))) * (τ * τ) =
      (q • (q • (U i * U (i + 2))) - U (i + 1) * U (i + 1)) * (q • (U (i + 1) * U (i + 1)) - q • (U i * U (i + 2))) := by
  have cU := commute_of_forall_mul_comm hUc
  have cX : Commute (U (i + 1) * U (i + 1)) (q • (1 : R) - thR q U i * Ring.inverse (thR q U (i + 1))) := by
    refine Commute.sub_right (commute_nsmul_one q _) (Commute.mul_right ?_ ?_)
    · exact commute_bernsteinTheta_of_commute (q := q) hUu i (Commute.mul_left (cU _ _) (cU _ _)) (Commute.mul_left (cU _ _) (cU _ _))
    · refine commute_ringInverse_of_isUnit (unitTh hq hUu (i + 1)) ?_
      exact commute_bernsteinTheta_of_commute (q := q) hUu (i + 1) (Commute.mul_left (cU _ _) (cU _ _)) (Commute.mul_left (cU _ _) (cU _ _))
  rw [h]
  have e1 : q • (U i * U (i + 2)) * (q • (1 : R) - thR q U i * Ring.inverse (thR q U (i + 1))) =
      q • (q • (U i * U (i + 2))) - U (i + 1) * U (i + 1) := by
    rw [mul_sub, smul_mul_mul_ratio_mul_inverse_eq_sq hq hUu hUc, mul_smul_comm, mul_one]
  have e2 : U (i + 1) * U (i + 1) * (q • (1 : R) - thR q U (i + 1) * Ring.inverse (thR q U i)) =
      q • (U (i + 1) * U (i + 1)) - q • (U i * U (i + 2)) := by
    rw [mul_sub, sq_mul_ratio_succ_mul_inverse_eq_smul hq hUu hUc, mul_smul_comm, mul_one]
  calc q • (U i * U (i + 2)) * (U (i + 1) * U (i + 1)) * ((q • (1 : R) - thR q U i * Ring.inverse (thR q U (i + 1))) *
        (q • (1 : R) - thR q U (i + 1) * Ring.inverse (thR q U i)))
      = q • (U i * U (i + 2)) * ((U (i + 1) * U (i + 1)) * (q • (1 : R) - thR q U i * Ring.inverse (thR q U (i + 1)))) *
        (q • (1 : R) - thR q U (i + 1) * Ring.inverse (thR q U i)) := by simp only [mul_assoc]
    _ = q • (U i * U (i + 2)) * (q • (1 : R) - thR q U i * Ring.inverse (thR q U (i + 1))) *
        ((U (i + 1) * U (i + 1)) * (q • (1 : R) - thR q U (i + 1) * Ring.inverse (thR q U i))) := by
          rw [cX.eq]; simp only [mul_assoc]
    _ = _ := by rw [e1, e2]
end
end IndicatorCocharacter
end ChangeOfWeight
end
end
section

noncomputable section
namespace ChangeOfWeight
namespace IndicatorCocharacter
set_option linter.unusedSectionVars false

section
variable {T : Type} [CommRing T] {M : ℕ → Type} [∀ j, AddCommGroup (M j)] [∀ j, Module T (M j)]

def commutingSubring (τ : ∀ j, M j →+ M j) : Subring T where
  carrier := {s | ∀ j v, τ j (s • v) = s • τ j v}
  mul_mem' {a b} ha hb j v := by rw [mul_smul, ha, hb, ← mul_smul]
  one_mem' j v := by simp
  add_mem' {a b} ha hb j v := by rw [add_smul, map_add, ha, hb, add_smul]
  zero_mem' j v := by simp
  neg_mem' {a} ha j v := by rw [neg_smul, map_neg, ha, neg_smul]

theorem mem_comS_iff_map_smul {τ : ∀ j, M j →+ M j} {s : T} : s ∈ commutingSubring τ ↔ ∀ j v, τ j (s • v) = s • τ j v := Iff.rfl

theorem mem_comS_of_mul_eq_one {τ : ∀ j, M j →+ M j} {s s' : T} (hs : s ∈ commutingSubring τ) (h : s * s' = 1) : s' ∈ commutingSubring τ := by
  intro j v
  have e1 : s • τ j (s' • v) = τ j v := by rw [← hs, smul_smul, h, one_smul]
  calc τ j (s' • v) = (s' * s) • τ j (s' • v) := by rw [mul_comm, h, one_smul]
    _ = s' • τ j v := by rw [mul_smul, e1]

def polynomialActingSubring (S : Subring T) (x : T) : Subring T where
  carrier := {f | ∃ g : Polynomial S, ∀ j (v : M j), f • v = Polynomial.aeval x g • v}
  mul_mem' {a b} ha hb := by
    obtain ⟨g, hg⟩ := ha
    obtain ⟨g', hg'⟩ := hb
    exact ⟨g * g', fun j v => by rw [map_mul, mul_smul, mul_smul, hg', ← hg, ← mul_smul, mul_comm, mul_smul, hg]⟩
  one_mem' := ⟨1, fun j v => by simp⟩
  add_mem' {a b} ha hb := by
    obtain ⟨g, hg⟩ := ha
    obtain ⟨g', hg'⟩ := hb
    exact ⟨g + g', fun j v => by rw [map_add, add_smul, add_smul, hg, hg']⟩
  zero_mem' := ⟨0, fun j v => by simp⟩
  neg_mem' {a} ha := by
    obtain ⟨g, hg⟩ := ha
    exact ⟨-g, fun j v => by rw [map_neg, neg_smul, neg_smul, hg]⟩

theorem mem_polynomialActingSubring {S : Subring T} {x : T} {f : T} :
    f ∈ polynomialActingSubring (M := M) S x ↔ ∃ g : Polynomial S, ∀ j (v : M j), f • v = Polynomial.aeval x g • v := Iff.rfl

theorem le_polynomialActingSubring (S : Subring T) (x : T) : S ≤ polynomialActingSubring (M := M) S x := fun s hs =>
  ⟨Polynomial.C ⟨s, hs⟩, fun j v => by rw [Polynomial.aeval_C]; rfl⟩

theorem self_mem_polynomialActingSubring (S : Subring T) (x : T) : x ∈ polynomialActingSubring (M := M) S x :=
  ⟨Polynomial.X, fun j v => by simp⟩

theorem aeval_congr {S : Subring T} {f f' : T} (h : ∀ j (v : M j), f • v = f' • v) (P : Polynomial S) :
    ∀ j (v : M j), Polynomial.aeval f P • v = Polynomial.aeval f' P • v := by
  intro j v
  have hd : f - f' ∣ Polynomial.aeval f P - Polynomial.aeval f' P := by
    have := Polynomial.sub_dvd_eval_sub f f' (P.map (algebraMap S T))
    simpa [Polynomial.eval_map_algebraMap] using this
  obtain ⟨w, hw⟩ := hd
  have : (Polynomial.aeval f P - Polynomial.aeval f' P) • v = 0 := by
    rw [hw, mul_comm, mul_smul, sub_smul, h, sub_self, smul_zero]
  rwa [sub_smul, sub_eq_zero] at this

end
end IndicatorCocharacter
end ChangeOfWeight
end
end
section

noncomputable section
namespace ChangeOfWeight
namespace IndicatorCocharacter
set_option linter.unusedSectionVars false
open Polynomial

section
variable {T : Type} [CommRing T] {M : ℕ → Type} [∀ j, AddCommGroup (M j)] [∀ j, Module T (M j)]

theorem integ (S : Subring T) (x : T) (σ π : S)
    (hq : ∀ j (v : M j), (x * x - (σ : T) * x + (π : T)) • v = 0) (f : T) (hf : f ∈ polynomialActingSubring (M := M) S x) :
    ∃ P : Polynomial S, P.Monic ∧ ∀ j (v : M j), aeval f P • v = 0 := by
  rcases subsingleton_or_nontrivial S with hS | hS
  · exact ⟨0, by unfold Polynomial.Monic; exact Subsingleton.elim _ _, fun j v => by simp⟩
  obtain ⟨g, hg⟩ := hf
  set Q : Polynomial S := X * X - C σ * X + C π with hQd
  have hQm : Q.Monic := by
    have : Q = X ^ 2 + (C π - C σ * X) := by rw [hQd]; ring
    rw [this]
    refine Polynomial.Monic.add_of_left (monic_X_pow 2) ?_
    refine lt_of_le_of_lt (degree_sub_le _ _) (max_lt ?_ ?_)
    · exact lt_of_le_of_lt degree_C_le (by rw [degree_X_pow]; norm_num)
    · refine lt_of_le_of_lt (degree_C_mul_X_le _) (by rw [degree_X_pow]; norm_num)
  have hQ0 : ∀ j (v : M j), aeval x Q • v = 0 := fun j v => by
    rw [← hq j v, hQd]; simp only [map_add, map_sub, map_mul, aeval_X, aeval_C]; rfl
  set r := g %ₘ Q
  have hr : ∀ j (v : M j), f • v = aeval x r • v := by
    intro j v
    have e := modByMonic_add_div g Q
    rw [hg, ← e, map_add, add_smul, map_mul, mul_smul, hQ0, add_zero]
  have hdeg : r.degree < 2 := by
    have := degree_modByMonic_lt g hQm
    have h2 : Q.degree = 2 := by
      have hn : Q.natDegree = 2 := by
        rw [hQd]
        have : (X * X - C σ * X + C π : Polynomial S) = X ^ 2 + (C π - C σ * X) := by ring
        rw [this]
        rw [natDegree_add_eq_left_of_degree_lt]
        · simp
        · refine lt_of_le_of_lt (degree_sub_le _ _) (max_lt ?_ ?_)
          · exact lt_of_le_of_lt degree_C_le (by rw [degree_X_pow]; norm_num)
          · refine lt_of_le_of_lt (degree_C_mul_X_le _) (by rw [degree_X_pow]; norm_num)
      rw [degree_eq_natDegree hQm.ne_zero, hn]; rfl
    rwa [h2] at this
  have hr2 : r = C (r.coeff 0) + C (r.coeff 1) * X := by
    ext n
    rcases n with _ | _ | n
    · simp
    · simp
    · rw [coeff_eq_zero_of_degree_lt (lt_of_lt_of_le hdeg (by exact_mod_cast (by omega : 2 ≤ n + 2)))]
      simp [coeff_X, coeff_C]
  set a : S := r.coeff 0
  set b : S := r.coeff 1
  have hq' : ∀ j (v : M j), (x * x - algebraMap S T σ * x + algebraMap S T π) • v = 0 := fun j v => hq j v
  have hf2 : ∀ j (v : M j), f • v = (algebraMap S T a + algebraMap S T b * x) • v := by
    intro j v; rw [hr, hr2]; simp only [map_add, map_mul, aeval_C, aeval_X]
  refine ⟨(X - C a) * (X - C (a + σ * b)) + C (π * b * b), ?_, ?_⟩
  · have hm := (monic_X_sub_C a).mul (monic_X_sub_C (a + σ * b))
    refine Monic.add_of_left hm (lt_of_le_of_lt degree_C_le ?_)
    rw [(monic_X_sub_C (a + σ * b)).degree_mul, degree_X_sub_C, degree_X_sub_C]
    norm_num
  · intro j v
    rw [aeval_congr (S := S) hf2 _ j v]
    have : aeval (algebraMap S T a + algebraMap S T b * x) ((X - C a) * (X - C (a + σ * b)) + C (π * b * b)) =
        (algebraMap S T b * algebraMap S T b) * (x * x - algebraMap S T σ * x + algebraMap S T π) := by
      simp only [map_add, map_mul, map_sub, aeval_X, aeval_C]
      ring
    rw [this, mul_smul, hq', smul_zero]

theorem exists_inverse_action_of_surjective_nakayama (D : ℕ) (top : ∀ j, D < j → Subsingleton (M j)) (hfin : ∀ j, Module.Finite T (M j)) (x : T)
    (hs : ∀ j (w : M j), ∃ v, x • v = w) : ∃ y : T, ∀ j (v : M j), (x * y) • v = v := by
  have hj : ∀ j, ∃ r : T, r - 1 ∈ Ideal.span {x} ∧ ∀ v : M j, r • v = 0 := by
    intro j
    obtain ⟨r, hr, hk⟩ := Submodule.exists_sub_one_mem_and_smul_eq_zero_of_fg_of_le_smul (Ideal.span {x})
      (⊤ : Submodule T (M j)) (Module.finite_def.mp (hfin j)) (by
        intro w _
        obtain ⟨v, rfl⟩ := hs j w
        exact Submodule.smul_mem_smul (Ideal.mem_span_singleton_self x) Submodule.mem_top)
    exact ⟨r, hr, fun v => hk v Submodule.mem_top⟩
  choose r hr hk using hj
  set R := ∏ j ∈ Finset.range (D + 1), r j
  have hR1 : R - 1 ∈ Ideal.span {x} := by
    have : ∀ s : Finset ℕ, (∏ j ∈ s, r j) - 1 ∈ Ideal.span {x} := by
      intro s
      induction s using Finset.induction_on with
      | empty => simp
      | insert a s ha ih =>
        rw [Finset.prod_insert ha]
        have : r a * ∏ j ∈ s, r j - 1 = r a * ((∏ j ∈ s, r j) - 1) + (r a - 1) := by ring
        rw [this]
        exact Ideal.add_mem _ (Ideal.mul_mem_left _ _ ih) (hr a)
    exact this _
  obtain ⟨z, hz⟩ := Ideal.mem_span_singleton'.mp hR1
  refine ⟨-z, fun j v => ?_⟩
  by_cases hjD : j ≤ D
  · have h0 : R • v = 0 := by
      have hmem : j ∈ Finset.range (D + 1) := Finset.mem_range.mpr (by omega)
      show (∏ j ∈ Finset.range (D + 1), r j) • v = 0
      rw [← Finset.mul_prod_erase _ _ hmem, mul_comm, mul_smul, hk, smul_zero]
    have : R = 1 + x * z := by rw [mul_comm x]; linear_combination hz.symm
    rw [this, add_smul, one_smul] at h0
    rw [mul_neg, neg_smul]
    exact (eq_neg_of_add_eq_zero_left h0).symm
  · have := top j (by omega)
    exact Subsingleton.elim _ _
end
end IndicatorCocharacter
end ChangeOfWeight
end
end
section

noncomputable section
namespace ChangeOfWeight
namespace IndicatorCocharacter
set_option linter.unusedSectionVars false
open EichlerShimuraIwahori.BernsteinThetaCommutation EichlerShimuraIwahori.IwahoriHeckeStatements

section
variable {K : Type} [Field K] (L : DiscretelyValuedFieldData K) {m : ℕ} {T Ap : Type} [CommRing T] [CommRing Ap] (φ : Ap →+* T)
  {M N : Type} [AddCommGroup M] [Module T M] [Module Ap M] [AddCommGroup N] [Module T N]
  (hφ : ∀ (a : Ap) (x : M), a • x = φ a • x)

def smulE (s : T) : Module.End Ap M where
  toFun x := s • x
  map_add' x y := smul_add s x y
  map_smul' a x := by
    simp only [RingHom.id_apply]
    rw [hφ, hφ, smul_comm]

include hφ
theorem smulE_apply (s : T) (x : M) : smulE φ hφ s x = s • x := rfl

theorem comm_tau (R : HeckeRingModule (iwahoriSubgroup L m) Ap M) (U : ℕ → Module.End Ap M) (hU : U = iwahoriOperatorU₂ L R)
    (hUu : ∀ j, IsUnit (U j)) (hq : IsUnit (L.q • (1 : Module.End Ap M))) (i : ℕ) (s : T)
    (hs : ∀ f, GoodK (iwahoriSubgroup L m) f → ∀ x, R.rho f (s • x) = s • R.rho f x) :
    Commute (smulE φ hφ s) (bernsteinIntertwiner L.q U (simpleReflectionHeckeOperator L R) i) := by
  have cR : ∀ f, GoodK (iwahoriSubgroup L m) f → Commute (smulE φ hφ s) (R.rho f) := fun f hf =>
    LinearMap.ext fun x => by
      show s • R.rho f x = R.rho f (s • x)
      rw [hs f hf]
  have gI : ∀ g, GoodK (iwahoriSubgroup L m) (doubleCosetIndicator₃ (A := Ap) (iwahoriSubgroup L m) g) := fun g => EichlerShimuraIwahori.IwahoriKernelFiniteness.goodInd _ g
  have cU : ∀ k, Commute (smulE φ hφ s) (U k) := fun k => by rw [hU]; exact cR _ (gI _)
  have cT : Commute (smulE φ hφ s) (simpleReflectionHeckeOperator L R i) := cR _ (gI _)
  have cth : ∀ k, Commute (smulE φ hφ s) (thR L.q U k) := fun k => commute_bernsteinTheta_of_commute hUu k (cU k) (cU (k + 1))
  unfold bernsteinIntertwiner
  refine Commute.sub_right (Commute.mul_right cT (Commute.sub_right (Commute.one_right _)
    (Commute.mul_right (cth _) (commute_ringInverse_of_isUnit (unitTh hq hUu i) (cth i))))) ?_
  exact Commute.sub_right (commute_nsmul_one _ _) (Commute.one_right _)

end
end IndicatorCocharacter
end ChangeOfWeight
end
end
section

noncomputable section
namespace ChangeOfWeight
namespace IndicatorCocharacter
set_option linter.unusedSectionVars false
open EichlerShimuraIwahori.BernsteinThetaCommutation EichlerShimuraIwahori.IwahoriHeckeStatements

section
variable {K : Type} [Field K] (L : DiscretelyValuedFieldData K) {m : ℕ} {T Ap : Type} [CommRing T] [CommRing Ap] (φ : Ap →+* T)
  {M N : Type} [AddCommGroup M] [Module T M] [Module Ap M] [AddCommGroup N] [Module T N]
  (hφ : ∀ (a : Ap) (x : M), a • x = φ a • x)
include hφ

theorem transfer (h2 : IwahoriHeckeIntertwinerRelations) (R : HeckeRingModule (iwahoriSubgroup L m) Ap M) (hq : IsUnit ((L.q : Ap))) (e : N ≃ₗ[T] M) (i : ℕ)
    (hi : i + 1 < m) (u : ℕ → T) (hu : ∀ k ≤ m, ∀ x, iwahoriOperatorU₂ L R k x = u k • x) :
    ∃ τ : N →+ N,
      (∀ k ≤ m, k ≠ i + 1 → ∀ v, τ (u k • v) = u k • τ v) ∧
      (∀ v, u (i + 1) • τ (u (i + 1) • v) = ((L.q : T) * u i * u (i + 2)) • τ v) ∧
      (∀ v, ((L.q : T) * u i * u (i + 2) * u (i + 1) ^ 2) • τ (τ v) =
        (((L.q : T) * ((L.q : T) * u i * u (i + 2)) - u (i + 1) ^ 2) *
          ((L.q : T) * u (i + 1) ^ 2 - (L.q : T) * u i * u (i + 2))) • v) ∧
      (∀ s : T, (∀ f, GoodK (iwahoriSubgroup L m) f → ∀ x, R.rho f (s • x) = s • R.rho f x) → ∀ v, τ (s • v) = s • τ v) ∧
      (∀ k ≤ m, ∀ w : N, ∃ v, u k • v = w) := by
  have hqE : IsUnit (L.q • (1 : Module.End Ap M)) := by
    have : L.q • (1 : Module.End Ap M) = algebraMap Ap (Module.End Ap M) (L.q : Ap) := by
      rw [Algebra.algebraMap_eq_smul_one, EichlerShimuraIwahori.IwahoriHeckeIntertwiners.natCast_smul_end_eq_nsmul]
    rw [this]; exact hq.map _
  obtain ⟨hUu, hUc, hrest⟩ := h2 K L m Ap M R hq
  obtain ⟨-, hθ0, hτ0⟩ := hrest i hi
  set U := iwahoriOperatorU₂ L R with hUd
  have hθ : ∀ j, j < m → bernsteinIntertwiner L.q U (simpleReflectionHeckeOperator L R) i * thR L.q U j = thR L.q U (adjacentSwapIndex i j) * bernsteinIntertwiner L.q U (simpleReflectionHeckeOperator L R) i := by
    intro j hj
    have := hθ0 j hj
    rwa [EichlerShimuraIwahori.IwahoriHeckeIntertwiners.iwahoriHeckeIntertwiner_eq_bernsteinIntertwiner, EichlerShimuraIwahori.IwahoriHeckeIntertwiners.theta_eq_bernsteinTheta, EichlerShimuraIwahori.IwahoriHeckeIntertwiners.theta_eq_bernsteinTheta] at this
  have hτ : bernsteinIntertwiner L.q U (simpleReflectionHeckeOperator L R) i * bernsteinIntertwiner L.q U (simpleReflectionHeckeOperator L R) i =
      (L.q • (1 : Module.End Ap M) - thR L.q U i * Ring.inverse (thR L.q U (i + 1))) *
      (L.q • (1 : Module.End Ap M) - thR L.q U (i + 1) * Ring.inverse (thR L.q U i)) := by
    have := hτ0
    rw [EichlerShimuraIwahori.IwahoriHeckeIntertwiners.iwahoriHeckeIntertwiner_eq_bernsteinIntertwiner, EichlerShimuraIwahori.IwahoriHeckeIntertwiners.theta_eq_bernsteinTheta, EichlerShimuraIwahori.IwahoriHeckeIntertwiners.theta_eq_bernsteinTheta, EichlerShimuraIwahori.IwahoriHeckeIntertwiners.natCast_smul_end_eq_nsmul] at this
    exact this
  have hU0 : U 0 = 1 := by rw [hUd]; unfold iwahoriOperatorU₂; rw [EichlerShimuraIwahori.IwahoriKernelFiniteness.lam_zero]; exact R.one
  have hUc' : ∀ j k, U j * U k = U k * U j := fun j k => (hUc j k).eq
  set τM := bernsteinIntertwiner L.q U (simpleReflectionHeckeOperator L R) i with hτM
  have h0 : ∀ x, U i x = u i • x := hu i (by omega)
  have h1 : ∀ x, U (i + 1) x = u (i + 1) • x := hu (i + 1) (by omega)
  have h2' : ∀ x, U (i + 2) x = u (i + 2) • x := hu (i + 2) (by omega)
  have ns : ∀ (n : ℕ) (x : M), n • x = (n : T) • x := fun n x => (Nat.cast_smul_eq_nsmul T n x).symm
  refine ⟨e.symm.toLinearMap.toAddMonoidHom.comp (τM.toAddMonoidHom.comp e.toLinearMap.toAddMonoidHom),
    ?_, ?_, ?_, ?_, ?_⟩
  · intro k hk hk1 v
    have hc : Commute τM (U k) := by
      rcases le_or_gt k i with hki | hki
      · exact tau_low hqE hUu hUc' hU0 hi hθ k hki
      · exact tau_high hqE hUu hUc' hU0 hi hθ k (by omega) hk
    have := congrArg (fun F => F (e v)) hc.eq
    simp only [Module.End.mul_apply] at this
    simp only [AddMonoidHom.comp_apply, LinearMap.toAddMonoidHom_coe, LinearEquiv.coe_coe, map_smul]
    rw [← hu k hk, this, hu k hk, map_smul]
  · intro v
    have hx := congrArg (fun F => F (e v)) (tau_x hqE hUu hUc' hU0 hi hθ)
    simp only [Module.End.mul_apply, LinearMap.smul_apply] at hx
    rw [h1, h1, h2', h0, ns, smul_smul, smul_smul] at hx
    simp only [AddMonoidHom.comp_apply, LinearMap.toAddMonoidHom_coe, LinearEquiv.coe_coe, map_smul]
    rw [← e.symm.map_smul, hx, e.symm.map_smul, mul_assoc]
  · intro v
    have hs := congrArg (fun F => F (e v)) (tau_sq hqE hUu hUc' i hτ)
    simp only [Module.End.mul_apply, LinearMap.smul_apply, LinearMap.sub_apply, h0, h1, h2', map_smul,
      map_sub, ns, smul_smul] at hs
    simp only [AddMonoidHom.comp_apply, LinearMap.toAddMonoidHom_coe, LinearEquiv.coe_coe, map_smul,
      LinearEquiv.apply_symm_apply]
    rw [← map_smul]
    apply e.injective
    rw [LinearEquiv.apply_symm_apply, map_smul]
    have lhs : ((L.q : T) * u i * u (i + 2) * u (i + 1) ^ 2) • τM (τM (e v)) =
        ((L.q : T) * (u i * (u (i + 2) * (u (i + 1) * u (i + 1))))) • τM (τM (e v)) := by
      congr 1; ring
    rw [lhs, hs, ← sub_smul, ← sub_smul, ← sub_smul]
    congr 1; push_cast; ring
  · intro s hs v
    have hc := comm_tau L φ hφ R U hUd hUu hqE i s hs
    have := congrArg (fun F => F (e v)) hc.eq
    simp only [Module.End.mul_apply, smulE_apply] at this
    simp only [AddMonoidHom.comp_apply, LinearMap.toAddMonoidHom_coe, LinearEquiv.coe_coe, map_smul]
    rw [← this, e.symm.map_smul]
  · intro k hk w
    obtain ⟨w0, hw0⟩ := hUu k
    refine ⟨e.symm (((w0⁻¹ : (Module.End Ap M)ˣ) : Module.End Ap M) (e w)), ?_⟩
    rw [← map_smul, ← hu k hk, ← hw0, ← Module.End.mul_apply, Units.mul_inv, Module.End.one_apply,
      LinearEquiv.symm_apply_apply]
end
end IndicatorCocharacter
end ChangeOfWeight
end
end
section

noncomputable section
open MvPolynomial

namespace ChangeOfWeight.PolynomialRepresentationEntries
variable {F : Type*} [Field F]

def IsPolynomialFunction {ι : Type*} (f : (ι → F) → F) : Prop := ∃ P : MvPolynomial ι F, ∀ x, f x = eval x P

variable {ι : Type*}

theorem isPolynomialFunction_const (c : F) : IsPolynomialFunction (ι := ι) (fun _ => c) := ⟨C c, fun x => by simp⟩

theorem isPolynomialFunction_var (i : ι) : IsPolynomialFunction (fun x : ι → F => x i) := ⟨X i, fun x => by simp⟩

theorem IsPolynomialFunction.add {f g : (ι → F) → F} (hf : IsPolynomialFunction f) (hg : IsPolynomialFunction g) : IsPolynomialFunction (fun x => f x + g x) := by
  obtain ⟨P, hP⟩ := hf; obtain ⟨Q, hQ⟩ := hg
  exact ⟨P + Q, fun x => by simp only [hP, hQ, map_add]⟩

theorem IsPolynomialFunction.mul {f g : (ι → F) → F} (hf : IsPolynomialFunction f) (hg : IsPolynomialFunction g) : IsPolynomialFunction (fun x => f x * g x) := by
  obtain ⟨P, hP⟩ := hf; obtain ⟨Q, hQ⟩ := hg
  exact ⟨P * Q, fun x => by simp only [hP, hQ, map_mul]⟩

theorem IsPolynomialFunction.neg {f : (ι → F) → F} (hf : IsPolynomialFunction f) : IsPolynomialFunction (fun x => - f x) := by
  obtain ⟨P, hP⟩ := hf
  exact ⟨-P, fun x => by simp only [hP, map_neg]⟩

theorem isPolynomialFunction_sum {κ : Type*} (s : Finset κ) (f : κ → (ι → F) → F) (h : ∀ k ∈ s, IsPolynomialFunction (f k)) :
    IsPolynomialFunction (fun x => ∑ k ∈ s, f k x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using isPolynomialFunction_const (ι := ι) (0 : F)
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (h a (Finset.mem_insert_self _ _)).add (ih fun k hk => h k (Finset.mem_insert_of_mem hk))

theorem isPolynomialFunction_prod {κ : Type*} (s : Finset κ) (f : κ → (ι → F) → F) (h : ∀ k ∈ s, IsPolynomialFunction (f k)) :
    IsPolynomialFunction (fun x => ∏ k ∈ s, f k x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using isPolynomialFunction_const (ι := ι) (1 : F)
  | insert a s ha ih =>
    simp only [Finset.prod_insert ha]
    exact (h a (Finset.mem_insert_self _ _)).mul (ih fun k hk => h k (Finset.mem_insert_of_mem hk))

theorem IsPolynomialFunction.pow {f : (ι → F) → F} (hf : IsPolynomialFunction f) (N : ℕ) : IsPolynomialFunction (fun x => f x ^ N) := by
  simpa using isPolynomialFunction_prod (Finset.range N) (fun _ => f) (fun _ _ => hf)

theorem isPolynomialFunction_det {k : ℕ} (A : (ι → F) → Matrix (Fin k) (Fin k) F) (h : ∀ a b, IsPolynomialFunction (fun x => A x a b)) :
    IsPolynomialFunction (fun x => (A x).det) := by
  simp only [Matrix.det_apply']
  exact isPolynomialFunction_sum _ _ fun σ _ => (isPolynomialFunction_const _).mul (isPolynomialFunction_prod _ _ fun i _ => h _ _)

theorem isPolynomialFunction_ite (p : Prop) [Decidable p] {f g : (ι → F) → F} (hf : IsPolynomialFunction f) (hg : IsPolynomialFunction g) :
    IsPolynomialFunction (fun x => if p then f x else g x) := by
  by_cases h : p
  · simpa [h] using hf
  · simpa [h] using hg

theorem IsPolynomialFunction.comp {κ : Type*} {f : (ι → F) → F} (hf : IsPolynomialFunction f) (g : ι → (κ → F) → F)
    (hg : ∀ i, IsPolynomialFunction (g i)) : IsPolynomialFunction (fun y => f (fun i => g i y)) := by
  obtain ⟨P, hP⟩ := hf
  suffices H : ∀ P : MvPolynomial ι F, IsPolynomialFunction (fun y => eval (fun i => g i y) P) by
    simpa only [hP] using H P
  intro P
  induction P using MvPolynomial.induction_on with
  | C a => simpa using isPolynomialFunction_const (ι := κ) a
  | add p q hp hq => simpa [map_add] using hp.add hq
  | mul_X p i hp => simpa [map_mul] using hp.mul (hg i)

theorem IsPolynomialFunction.eq_zero_set {f : (ι → F) → F} (hf : IsPolynomialFunction f) (s : ι → Set F) (hs : ∀ i, (s i).Infinite)
    (h : ∀ x, (∀ i, x i ∈ s i) → f x = 0) : ∀ x, f x = 0 := by
  obtain ⟨P, hP⟩ := hf
  have hP0 : P = 0 := MvPolynomial.funext_set s hs fun x hx => by
    rw [← hP, map_zero]; exact h x fun i => hx i (Set.mem_univ _)
  intro x; rw [hP, hP0, map_zero]

theorem IsPolynomialFunction.eq_zero_mul [Infinite F] {f q : (ι → F) → F} (hf : IsPolynomialFunction f) (hq : IsPolynomialFunction q)
    (h : ∀ x, f x * q x = 0) (x₀ : ι → F) (h1 : q x₀ ≠ 0) : ∀ x, f x = 0 := by
  obtain ⟨P, hP⟩ := hf
  obtain ⟨Q, hQ⟩ := hq
  have hPQ : P * Q = 0 := MvPolynomial.funext fun x => by
    have e := h x
    rw [hP, hQ] at e
    simpa using e
  have hQ0 : Q ≠ 0 := fun e => h1 (by rw [hQ, e, map_zero])
  have hP0 : P = 0 := (mul_eq_zero.1 hPQ).resolve_right hQ0
  intro x
  rw [hP, hP0, map_zero]

end ChangeOfWeight.PolynomialRepresentationEntries
end
end
section

open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing LocalLiftingRing.A IsLocalRing MvPowerSeries

namespace ChangeOfWeight.PowerSeriesActions
variable {l : ℕ} [Fact l.Prime] {E : Cf l} {σ : Type} [Finite σ]

theorem psUniq (fd : FiniteDimensional ℚ_[l] E) (A : CompleteNoetherianLocalAlgebra E) (f f' : (mvPowerSeriesCompleteLocal fd σ).R →ₐ[OE E] A.R)
    (h : ∀ i, f (X i) = f' (X i)) : f = f' := by
  refine AlgHom.ext fun (r : MvPowerSeries σ (OE E)) => haus_eq (I := maximalIdeal A.R) fun N => ?_
  have h1 := Ideal.pow_right_mono variableIdeal_le_maximalIdeal N (tail r N)
  let ι := IsScalarTower.toAlgHom (OE E) (MvPolynomial σ (OE E)) (MvPowerSeries σ (OE E))
  have h2 : AlgHom.comp f ι = AlgHom.comp f' ι := MvPolynomial.algHom_ext fun i => by
    have : ι (MvPolynomial.X i) = X i := MvPolynomial.coe_X i
    exact (congrArg f this).trans ((h i).trans (congrArg f' this).symm)
  have h3 := Ideal.le_comap_pow f N
    (Ideal.pow_right_mono (J := (maximalIdeal A.R).comap f) (fun _ => map_max f) N h1)
  have h4 := Ideal.le_comap_pow f' N
    (Ideal.pow_right_mono (J := (maximalIdeal A.R).comap f') (fun _ => map_max f') N h1)
  have h5 := sub_mem (Ideal.mem_comap.1 h3) (Ideal.mem_comap.1 h4)
  have h6 : f (algebraMap (MvPolynomial σ (OE E)) (MvPowerSeries σ (OE E)) (truncTotal N r)) =
    f' (algebraMap (MvPolynomial σ (OE E)) (MvPowerSeries σ (OE E)) (truncTotal N r)) :=
    AlgHom.congr_fun h2 _
  erw [map_sub f, map_sub f', h6] at h5
  simpa using h5

theorem psEx (fd : FiniteDimensional ℚ_[l] E) (A : CompleteNoetherianLocalAlgebra E) (a : σ → A.R)
    (ha : ∀ i, a i ∈ maximalIdeal A.R) : ∃ f : (mvPowerSeriesCompleteLocal fd σ).R →ₐ[OE E] A.R, ∀ i, f (X i) = a i := by
  have := A.complete
  have hle : ∀ N, MvPolynomial.idealOfVars σ (OE E) ^ N ≤
      (maximalIdeal A.R ^ N).comap (MvPolynomial.aeval (R := OE E) a) := fun N =>
    le_trans (Ideal.pow_right_mono
      (Ideal.span_le.2 (Set.range_subset_iff.2 fun i => by simpa using ha i)) N)
      (Ideal.le_comap_pow _ N)
  let F : ∀ N, MvPowerSeries σ (OE E) →ₐ[OE E] A.R ⧸ maximalIdeal A.R ^ N := fun N =>
    (Ideal.quotientMapₐ _ _ (hle N)).comp ((truncTotalAlgHom σ (OE E) N).restrictScalars _)
  have hF : ∀ {m N : ℕ} (h : m ≤ N),
      (Ideal.Quotient.factorₐ (OE E) (Ideal.pow_le_pow_right h)).comp (F N) = F m :=
    fun {m N} h => AlgHom.ext fun p => Ideal.Quotient.eq.2 (by
      have := hle m (truncTotal_sub_truncTotal_mem_pow_idealOfVars h le_rfl p)
      simpa using this)
  refine ⟨IsAdicComplete.liftAlgHom _ F hF, fun i => haus_eq (I := maximalIdeal A.R) fun N => ?_⟩
  refine Ideal.Quotient.eq.1 ((IsAdicComplete.mk_liftAlgHom _ F hF N (X i)).trans ?_)
  have := (truncTotalAlgHom σ (OE E) N).commutes (MvPolynomial.X i)
  rw [alg_eq, MvPolynomial.coe_X] at this
  change Ideal.quotientMapₐ _ _ (hle N) (truncTotalAlgHom σ (OE E) N (X i)) = _
  rw [this]
  exact congrArg (Ideal.Quotient.mk _) (MvPolynomial.aeval_X a i)

end ChangeOfWeight.PowerSeriesActions
end
section

open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing LocalLiftingRing.A IsLocalRing MvPowerSeries

namespace ChangeOfWeight.PowerSeriesActions
variable {l : ℕ} [Fact l.Prime] {E : Cf l} {σ : Type} [Finite σ]

theorem endoUniq (fd : FiniteDimensional ℚ_[l] E) (f f' : MvPowerSeries σ (OE E) →ₐ[OE E] MvPowerSeries σ (OE E))
    (h : ∀ i, f (X i) = f' (X i)) : f = f' :=
  psUniq fd (mvPowerSeriesCompleteLocal fd σ) f f' h

theorem endoEx (fd : FiniteDimensional ℚ_[l] E) (u : σ → MvPowerSeries σ (OE E))
    (h : ∀ i, u i ∈ maximalIdeal (MvPowerSeries σ (OE E))) :
    ∃ f : MvPowerSeries σ (OE E) →ₐ[OE E] MvPowerSeries σ (OE E), ∀ i, f (X i) = u i :=
  psEx fd (mvPowerSeriesCompleteLocal fd σ) u h

theorem quotEq (fd : FiniteDimensional ℚ_[l] E) (J : Ideal (MvPowerSeries σ (OE E)))
    (hJ : J ≤ maximalIdeal (MvPowerSeries σ (OE E)))
    (g : MvPowerSeries σ (OE E) →ₐ[OE E] MvPowerSeries σ (OE E)) (hg : ∀ i, X i - g (X i) ∈ J)
    (f : MvPowerSeries σ (OE E)) : f - g f ∈ J := by
  let Q := quotientCompleteLocal (mvPowerSeriesCompleteLocal fd σ) J hJ
  let J' : Ideal (mvPowerSeriesCompleteLocal fd σ).R := J
  let π : (mvPowerSeriesCompleteLocal fd σ).R →ₐ[OE E] Q.R := Ideal.Quotient.mkₐ (OE E) J'
  have e := psUniq fd Q π (π.comp g) fun i => Ideal.Quotient.eq.2 (hg i)
  exact Ideal.Quotient.eq.1 (AlgHom.congr_fun e f)

omit [Finite σ] in
theorem X_max (i : σ) : (X i : MvPowerSeries σ (OE E)) ∈ maximalIdeal (MvPowerSeries σ (OE E)) :=
  mem_max.2 (by simp)

theorem c_max (fd : FiniteDimensional ℚ_[l] E) {t : OE E} (ht : ‖(t : Ql l)‖ < 1) :
    algebraMap (OE E) (MvPowerSeries σ (OE E)) t ∈ maximalIdeal (MvPowerSeries σ (OE E)) :=
  (alg_mem (mvPowerSeriesCompleteLocal fd σ)).2 ht

open Classical in
noncomputable def psSub (fd : FiniteDimensional ℚ_[l] E) (u : σ → MvPowerSeries σ (OE E)) :
    MvPowerSeries σ (OE E) →ₐ[OE E] MvPowerSeries σ (OE E) :=
  if h : ∀ i, u i ∈ maximalIdeal (MvPowerSeries σ (OE E)) then (endoEx fd u h).choose else AlgHom.id _ _

theorem psSub_X (fd : FiniteDimensional ℚ_[l] E) {u : σ → MvPowerSeries σ (OE E)}
    (h : ∀ i, u i ∈ maximalIdeal (MvPowerSeries σ (OE E))) (i : σ) : psSub fd u (X i) = u i := by
  rw [psSub, dif_pos h]
  exact (endoEx fd u h).choose_spec i

variable [DecidableEq σ]

noncomputable def evOne (fd : FiniteDimensional ℚ_[l] E) (i : σ) (t : OE E) :
    MvPowerSeries σ (OE E) →ₐ[OE E] MvPowerSeries σ (OE E) :=
  psSub fd (Function.update (fun j => (X j : MvPowerSeries σ (OE E))) i (algebraMap (OE E) _ t))

theorem update_X_mem_maximalIdeal (fd : FiniteDimensional ℚ_[l] E) (i : σ) {t : OE E} (ht : ‖(t : Ql l)‖ < 1) :
    ∀ j, Function.update (fun j => (X j : MvPowerSeries σ (OE E))) i (algebraMap (OE E) _ t) j ∈
      maximalIdeal (MvPowerSeries σ (OE E)) := fun j => by
  rcases eq_or_ne j i with rfl | hj
  · rw [Function.update_self]; exact c_max fd ht
  · rw [Function.update_of_ne hj]; exact X_max j

theorem evOne_X (fd : FiniteDimensional ℚ_[l] E) (i : σ) {t : OE E} (ht : ‖(t : Ql l)‖ < 1) :
    evOne fd i t (X i) = algebraMap (OE E) _ t := by
  rw [evOne, psSub_X fd (update_X_mem_maximalIdeal fd i ht), Function.update_self]

theorem evOne_X' (fd : FiniteDimensional ℚ_[l] E) (i : σ) {t : OE E} (ht : ‖(t : Ql l)‖ < 1) {j : σ}
    (hj : j ≠ i) : evOne fd i t (X j) = X j := by
  rw [evOne, psSub_X fd (update_X_mem_maximalIdeal fd i ht), Function.update_of_ne hj]

theorem evOne_sub (fd : FiniteDimensional ℚ_[l] E) (i : σ) {t : OE E} (ht : ‖(t : Ql l)‖ < 1)
    (f : MvPowerSeries σ (OE E)) :
    f - evOne fd i t f ∈ Ideal.span {(X i : MvPowerSeries σ (OE E)) - algebraMap (OE E) _ t} := by
  refine quotEq fd _ ?_ _ (fun j => ?_) f
  · rw [Ideal.span_le, Set.singleton_subset_iff]
    exact sub_mem (X_max i) (c_max fd ht)
  · rcases eq_or_ne j i with rfl | hj
    · rw [evOne_X fd j ht]; exact Ideal.subset_span rfl
    · rw [evOne_X' fd i ht hj, sub_self]; exact zero_mem _

end ChangeOfWeight.PowerSeriesActions
end
section

open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing LocalLiftingRing.A IsLocalRing MvPowerSeries

namespace ChangeOfWeight.PowerSeriesActions
variable {l : ℕ} [Fact l.Prime] {E : Cf l} {σ : Type} [Finite σ] [DecidableEq σ]

omit [Finite σ] [DecidableEq σ] in
theorem c_ne {a b : OE E} (h : a ≠ b) :
    algebraMap (OE E) (MvPowerSeries σ (OE E)) a - algebraMap (OE E) _ b ≠ 0 := fun e => h (by
  have := congrArg (constantCoeff (σ := σ) (R := OE E)) e
  simpa [MvPowerSeries.algebraMap_apply, sub_eq_zero] using this)

theorem mem_maximalIdeal_pow_of_vanishing (fd : FiniteDimensional ℚ_[l] E) (i : σ) : ∀ (N : ℕ) (S : Set (OE E)), S.Infinite →
    (∀ t ∈ S, ‖(t : Ql l)‖ < 1) → ∀ h : MvPowerSeries σ (OE E), (∀ t ∈ S, evOne fd i t h = 0) →
    h ∈ maximalIdeal (MvPowerSeries σ (OE E)) ^ N
  | 0, _, _, _, _, _ => by simp
  | N + 1, S, hS, hs, h, h0 => by
    obtain ⟨t, ht⟩ := hS.nonempty
    have h1 := evOne_sub fd i (hs t ht) h
    rw [h0 t ht, sub_zero] at h1
    obtain ⟨q, hq⟩ := Ideal.mem_span_singleton'.1 h1
    have h2 := mem_maximalIdeal_pow_of_vanishing fd i N (S \ {t}) (hS.sdiff (Set.finite_singleton t))
      (fun t' ht' => hs t' ht'.1) q fun t' ht' => by
        have := h0 t' ht'.1
        rw [← hq, map_mul, map_sub, evOne_X fd i (hs t' ht'.1), AlgHom.commutes] at this
        exact (mul_eq_zero.1 this).resolve_right (c_ne ht'.2)
    rw [← hq, pow_succ]
    exact Ideal.mul_mem_mul h2 (sub_mem (X_max i) (c_max fd (hs t ht)))

theorem eq_zero_of_evalOne_zero_on_infinite (fd : FiniteDimensional ℚ_[l] E) (i : σ) (S : Set (OE E)) (hS : S.Infinite)
    (hs : ∀ t ∈ S, ‖(t : Ql l)‖ < 1) (h : MvPowerSeries σ (OE E)) (h0 : ∀ t ∈ S, evOne fd i t h = 0) :
    h = 0 := by
  have : IsNoetherianRing (MvPowerSeries σ (OE E)) := (mvPowerSeriesCompleteLocal fd σ).noeth
  have : h ∈ ⨅ N : ℕ, maximalIdeal (MvPowerSeries σ (OE E)) ^ N :=
    Submodule.mem_iInf _ |>.2 fun N => mem_maximalIdeal_pow_of_vanishing fd i N S hS hs h h0
  rwa [Ideal.iInf_pow_eq_bot_of_isLocalRing _ (maximalIdeal.isMaximal _).ne_top] at this

end ChangeOfWeight.PowerSeriesActions
end
section

open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing LocalLiftingRing.A IsLocalRing MvPowerSeries

namespace ChangeOfWeight.PowerSeriesActions
variable {l : ℕ} [Fact l.Prime] {E : Cf l} {σ : Type} [Finite σ] [DecidableEq σ]

noncomputable def evSet (fd : FiniteDimensional ℚ_[l] E) (T : Finset σ) (b : σ → OE E) :
    MvPowerSeries σ (OE E) →ₐ[OE E] MvPowerSeries σ (OE E) :=
  psSub fd fun j => if j ∈ T then algebraMap (OE E) _ (b j) else X j

theorem evSet_max (fd : FiniteDimensional ℚ_[l] E) {T : Finset σ} {b : σ → OE E}
    (hb : ∀ j, ‖(b j : Ql l)‖ < 1) : ∀ j, (if j ∈ T then algebraMap (OE E) _ (b j) else X j) ∈
      maximalIdeal (MvPowerSeries σ (OE E)) := fun j => by
  split_ifs
  · exact c_max fd (hb j)
  · exact X_max j

theorem evSet_X (fd : FiniteDimensional ℚ_[l] E) {T : Finset σ} {b : σ → OE E}
    (hb : ∀ j, ‖(b j : Ql l)‖ < 1) (j : σ) :
    evSet fd T b (X j) = if j ∈ T then algebraMap (OE E) _ (b j) else X j :=
  psSub_X fd (evSet_max fd hb) j

theorem evSet_empty (fd : FiniteDimensional ℚ_[l] E) {b : σ → OE E} (hb : ∀ j, ‖(b j : Ql l)‖ < 1) :
    evSet fd ∅ b = AlgHom.id _ _ :=
  endoUniq fd _ _ fun j => by rw [evSet_X fd hb]; simp

theorem evSet_insert (fd : FiniteDimensional ℚ_[l] E) {T : Finset σ} {i : σ} (hi : i ∉ T) {b : σ → OE E}
    (hb : ∀ j, ‖(b j : Ql l)‖ < 1) : evSet fd (insert i T) b = (evOne fd i (b i)).comp (evSet fd T b) :=
  endoUniq fd _ _ fun j => by
    rw [AlgHom.comp_apply, evSet_X fd hb, evSet_X fd hb]
    by_cases hj : j ∈ T
    · have : j ∈ insert i T := Finset.mem_insert_of_mem hj
      rw [if_pos this, if_pos hj, AlgHom.commutes]
    · rw [if_neg hj]
      rcases eq_or_ne j i with rfl | hji
      · rw [if_pos (Finset.mem_insert_self _ _), evOne_X fd j (hb j)]
      · rw [if_neg (by simp [hji, hj]), evOne_X' fd i (hb i) hji]

theorem evSet_congr (fd : FiniteDimensional ℚ_[l] E) {T : Finset σ} {b b' : σ → OE E}
    (h : ∀ j ∈ T, b j = b' j) : evSet fd T b = evSet fd T b' := by
  unfold evSet
  congr 1
  funext j
  split_ifs with hj
  · rw [h j hj]
  · rfl

theorem exists_evalSet_ne_zero (fd : FiniteDimensional ℚ_[l] E) (S : σ → Set (OE E)) (hS : ∀ i, (S i).Infinite)
    (hs : ∀ i, ∀ t ∈ S i, ‖(t : Ql l)‖ < 1) {f : MvPowerSeries σ (OE E)} (hf : f ≠ 0) (T : Finset σ) :
    ∃ b : σ → OE E, (∀ j, b j ∈ S j) ∧ evSet fd T b f ≠ 0 := by
  induction T using Finset.induction_on with
  | empty =>
    refine ⟨fun j => (hS j).nonempty.some, fun j => (hS j).nonempty.some_mem, ?_⟩
    rw [evSet_empty fd fun j => hs j _ (hS j).nonempty.some_mem]
    exact hf
  | insert i T hi ih =>
    obtain ⟨b, hbS, hb⟩ := ih
    obtain ⟨t, htS, ht⟩ : ∃ t ∈ S i, evOne fd i t (evSet fd T b f) ≠ 0 := by
      by_contra hc
      simp only [not_exists, not_and, not_not] at hc
      exact hb (eq_zero_of_evalOne_zero_on_infinite fd i (S i) (hS i) (hs i) _ hc)
    have hb' : ∀ j, Function.update b i t j ∈ S j := fun j => by
      rcases eq_or_ne j i with rfl | hj
      · rw [Function.update_self]; exact htS
      · rw [Function.update_of_ne hj]; exact hbS j
    refine ⟨Function.update b i t, hb', ?_⟩
    rw [evSet_insert fd hi fun j => hs j _ (hb' j), AlgHom.comp_apply, Function.update_self,
      evSet_congr fd (b' := b) fun j hj => Function.update_of_ne (ne_of_mem_of_not_mem hj hi) _ _]
    exact ht

end ChangeOfWeight.PowerSeriesActions
end
section

open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing LocalLiftingRing.A IsLocalRing MvPowerSeries

namespace ChangeOfWeight.PowerSeriesActions
variable {l : ℕ} [Fact l.Prime] {E : Cf l} {σ : Type} [Fintype σ] [DecidableEq σ]

noncomputable def ccAlg (σ : Type) (E : Cf l) : MvPowerSeries σ (OE E) →ₐ[OE E] OE E :=
  { (constantCoeff : MvPowerSeries σ (OE E) →+* OE E) with
    commutes' := fun r => by simp [MvPowerSeries.algebraMap_apply] }

omit [Fintype σ] [DecidableEq σ] in
theorem ccAlg_apply (f : MvPowerSeries σ (OE E)) : ccAlg σ E f = constantCoeff f := rfl

theorem goodPt (fd : FiniteDimensional ℚ_[l] E) (S : σ → Set (OE E)) (hS : ∀ i, (S i).Infinite)
    (hs : ∀ i, ∀ t ∈ S i, ‖(t : Ql l)‖ < 1) {f : MvPowerSeries σ (OE E)} (hf : f ≠ 0) :
    ∃ p : MvPowerSeries σ (OE E) →ₐ[OE E] Ql l, (∀ j, ∃ t ∈ S j, p (X j) = t) ∧ p f ≠ 0 := by
  obtain ⟨b, hbS, hb⟩ := exists_evalSet_ne_zero fd S hS hs hf Finset.univ
  have hb' : ∀ j, ‖(b j : Ql l)‖ < 1 := fun j => hs j _ (hbS j)
  set g := evSet fd Finset.univ b
  have e : g = (Algebra.ofId (OE E) (MvPowerSeries σ (OE E))).comp ((ccAlg σ E).comp g) :=
    endoUniq fd _ _ fun j => by
      simp only [AlgHom.comp_apply, g, evSet_X fd hb', if_pos (Finset.mem_univ j), AlgHom.commutes]
  refine ⟨(Algebra.ofId (OE E) (Ql l)).comp ((ccAlg σ E).comp g), fun j => ⟨b j, hbS j, ?_⟩, fun h0 => hb ?_⟩
  · simp only [AlgHom.comp_apply, g, evSet_X fd hb', if_pos (Finset.mem_univ j), AlgHom.commutes]
    rfl
  · have h1 : (ccAlg σ E) (g f) = 0 := Subtype.val_injective (by simpa [Algebra.ofId_apply] using h0)
    rw [e, AlgHom.comp_apply, AlgHom.comp_apply, h1, map_zero]

end ChangeOfWeight.PowerSeriesActions
end
section

open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing LocalLiftingRing.A IsLocalRing MvPowerSeries

namespace ChangeOfWeight.IteratedDivisionRestriction
variable {l : ℕ} [Fact l.Prime] {E : Cf l}

theorem skInfR {r : ℝ} (hr : 0 < r) (sk : ℕ → OE E) (hne : ∀ k, sk k ≠ 0)
    (hlim : Filter.Tendsto (fun k => ((sk k : OE E) : Ql l)) Filter.atTop (nhds 0)) :
    {t : OE E | ∃ k, sk k = t ∧ ‖(t : Ql l)‖ < r}.Infinite := by
  have hU : IsOpen {z : Ql l | ‖z‖ < r} := isOpen_lt continuous_norm continuous_const
  have h0 : (0 : Ql l) ∈ {z : Ql l | ‖z‖ < r} := by simpa using hr
  obtain ⟨K, hK⟩ := Filter.eventually_atTop.1 (hlim.eventually (hU.mem_nhds h0))
  intro hfin
  have hF : IsClosed ((fun t : OE E => (t : Ql l)) ''
      {t : OE E | ∃ k, sk k = t ∧ ‖(t : Ql l)‖ < r}) := (hfin.image _).isClosed
  have hmem := hF.mem_of_tendsto hlim (Filter.eventually_atTop.2 ⟨K, fun k hk =>
    ⟨sk k, ⟨k, rfl, hK k hk⟩, rfl⟩⟩)
  obtain ⟨t, ⟨k, rfl, -⟩, e⟩ := hmem
  exact hne k (Subtype.ext e)

theorem exists_eq_pow_mul_of_norm_lt {ϖ o : OE E} {M : ℕ} (hϖ : (ϖ : Ql l) ≠ 0) (h : ‖(o : Ql l)‖ < ‖(ϖ : Ql l)‖ ^ M) :
    ∃ t : OE E, o = ϖ ^ M * t ∧ ‖(t : Ql l)‖ < 1 := by
  have ha : ((ϖ ^ M : OE E) : Ql l) ≠ 0 := by push_cast; exact pow_ne_zero _ hϖ
  have hn : ‖((ϖ ^ M : OE E) : Ql l)‖ = ‖(ϖ : Ql l)‖ ^ M := by push_cast; exact norm_pow _ _
  obtain ⟨t, rfl⟩ := LocalLiftingRing.dvd_of_norm (b := o) ha (by rw [hn]; exact h.le)
  refine ⟨t, rfl, ?_⟩
  have e : ‖((ϖ ^ M * t : OE E) : Ql l)‖ = ‖(ϖ : Ql l)‖ ^ M * ‖(t : Ql l)‖ := by
    push_cast; rw [norm_mul, norm_pow]
  rw [e] at h
  have hp : 0 < ‖(ϖ : Ql l)‖ ^ M := pow_pos (norm_pos_iff.2 hϖ) M
  exact (mul_lt_iff_lt_one_right hp).1 h

theorem ptEv {σ : Type} [Fintype σ] [DecidableEq σ] (fd : FiniteDimensional ℚ_[l] E) (b : σ → OE E)
    (hb : ∀ j, ‖(b j : Ql l)‖ < 1) (f : MvPowerSeries σ (OE E))
    (hf : PowerSeriesActions.evSet fd Finset.univ b f ≠ 0) :
    ∃ y : MvPowerSeries σ (OE E) →ₐ[OE E] OE E, (∀ j, y (X j) = b j) ∧ y f ≠ 0 := by
  set g := PowerSeriesActions.evSet fd Finset.univ b
  have e : g = (Algebra.ofId (OE E) (MvPowerSeries σ (OE E))).comp ((PowerSeriesActions.ccAlg σ E).comp g) :=
    PowerSeriesActions.endoUniq fd _ _ fun j => by
      simp only [AlgHom.comp_apply, g, PowerSeriesActions.evSet_X fd hb, if_pos (Finset.mem_univ j), AlgHom.commutes]
  refine ⟨(PowerSeriesActions.ccAlg σ E).comp g, fun j => ?_, fun h0 => hf ?_⟩
  · simp only [AlgHom.comp_apply, g, PowerSeriesActions.evSet_X fd hb, if_pos (Finset.mem_univ j), AlgHom.commutes]
    rfl
  · rw [e, AlgHom.comp_apply, h0, map_zero]

end ChangeOfWeight.IteratedDivisionRestriction
end
section

open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing LocalLiftingRing.A IsLocalRing MvPowerSeries

namespace ChangeOfWeight.IteratedDivisionRestriction
variable {l : ℕ} [Fact l.Prime] {E : Cf l}

theorem filt_succ {d i : ℕ} (hi : i < d) :
    Finset.univ.filter (fun j : Fin d => j.val < i + 1) =
      insert (⟨i, hi⟩ : Fin d) (Finset.univ.filter (fun j : Fin d => j.val < i)) := by
  ext j
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]
  omega

theorem iterStep (fd : FiniteDimensional ℚ_[l] E) {d : ℕ} (ϖ : OE E) (hϖ : (ϖ : Ql l) ≠ 0) (M : ℕ)
    (sq : (Fin d → ℕ) → Fin d → OE E)
    (htri : ∀ i n n', (∀ j, j ≤ i → n j = n' j) → sq n i = sq n' i) (hne : ∀ n i, sq n i ≠ 0)
    (hlim : ∀ i n, Filter.Tendsto (fun k' => ((sq (Function.update n i k') i : OE E) : Ql l))
      Filter.atTop (nhds 0))
    (f : MvPowerSeries (Fin d) (OE E)) (hf : f ≠ 0) : ∀ i : ℕ, i ≤ d →
    ∃ (n : Fin d → ℕ) (b : Fin d → OE E), (∀ j, ‖(b j : Ql l)‖ < 1) ∧
      (∀ j : Fin d, j.val < i → sq n j = ϖ ^ M * b j) ∧
      PowerSeriesActions.evSet fd (Finset.univ.filter (fun j : Fin d => j.val < i)) b f ≠ 0
  | 0, _ => by
    refine ⟨fun _ => 0, fun _ => 0, fun _ => by simp, fun j hj => absurd hj (Nat.not_lt_zero _), ?_⟩
    have : Finset.univ.filter (fun j : Fin d => j.val < 0) = ∅ := by simp
    rw [this, PowerSeriesActions.evSet_empty fd fun _ => by simp]
    exact hf
  | i + 1, hi => by
    obtain ⟨n, b, hb, hsq, hev⟩ := iterStep fd ϖ hϖ M sq htri hne hlim f hf i (by omega)
    set ii : Fin d := ⟨i, by omega⟩
    set T := Finset.univ.filter (fun j : Fin d => j.val < i)
    have hiT : ii ∉ T := by simp [T, ii]
    set S : Set (OE E) := {t | ‖(t : Ql l)‖ < 1 ∧ ∃ k, sq (Function.update n ii k) ii = ϖ ^ M * t}
    have hV := skInfR (pow_pos (norm_pos_iff.2 hϖ) M) (fun k => sq (Function.update n ii k) ii)
      (fun k => hne _ _) (hlim ii n)
    have hSi : S.Infinite := by
      refine Set.Infinite.of_image (fun t => ϖ ^ M * t) (hV.mono ?_)
      rintro v ⟨k, rfl, hk⟩
      obtain ⟨t, ht, ht1⟩ := exists_eq_pow_mul_of_norm_lt hϖ hk
      exact ⟨t, ⟨ht1, k, ht⟩, ht.symm⟩
    obtain ⟨t, ⟨ht1, k, hk⟩, ht⟩ : ∃ t ∈ S, PowerSeriesActions.evOne fd ii t (PowerSeriesActions.evSet fd T b f) ≠ 0 := by
      by_contra hc
      simp only [not_exists, not_and, not_not] at hc
      exact hev (PowerSeriesActions.eq_zero_of_evalOne_zero_on_infinite fd ii S hSi (fun t ht => ht.1) _ hc)
    have hb' : ∀ j, ‖((Function.update b ii t j : OE E) : Ql l)‖ < 1 := fun j => by
      rcases eq_or_ne j ii with rfl | hj
      · rw [Function.update_self]; exact ht1
      · rw [Function.update_of_ne hj]; exact hb j
    refine ⟨Function.update n ii k, Function.update b ii t, hb', fun j hj => ?_, ?_⟩
    · rcases eq_or_ne j ii with rfl | hj'
      · rw [Function.update_self]; exact hk
      · have hjl : j.val < i := by
          have : j.val ≠ i := fun e => hj' (Fin.ext e)
          omega
        rw [Function.update_of_ne hj', htri j _ n fun j' hj'' => Function.update_of_ne
          (fun e => by rw [e] at hj''; exact absurd (Fin.le_def.1 hj'') (by simp [ii]; omega)) _ _]
        exact hsq j hjl
    · rw [filt_succ (by omega : i < d), PowerSeriesActions.evSet_insert fd hiT hb', AlgHom.comp_apply,
        Function.update_self, PowerSeriesActions.evSet_congr fd (b' := b) fun j hj =>
          Function.update_of_ne (ne_of_mem_of_not_mem hj hiT) _ _]
      exact ht

end ChangeOfWeight.IteratedDivisionRestriction
end
section

open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing LocalLiftingRing.A IsLocalRing MvPowerSeries

namespace ChangeOfWeight.IteratedDivisionRestriction
variable {l : ℕ} [Fact l.Prime] {E : Cf l}

theorem restr (fd : FiniteDimensional ℚ_[l] E) {k d : ℕ} (b : Fin (k + d) → OE E)
    (hb : ∀ j, ‖(b j : Ql l)‖ < 1) (a : MvPowerSeries (Fin (k + d)) (OE E))
    (ha : PowerSeriesActions.evSet fd (Finset.univ.image (Fin.natAdd k : Fin d → Fin (k + d))) b a ≠ 0) :
    ∃ ρ : MvPowerSeries (Fin (k + d)) (OE E) →ₐ[OE E] MvPowerSeries (Fin k) (OE E),
      (∀ i, ρ (X (Fin.castAdd d i)) = X i) ∧ ρ a ≠ 0 := by
  let u : Fin (k + d) → MvPowerSeries (Fin k) (OE E) :=
    Fin.addCases (fun i => X i) (fun j => algebraMap (OE E) _ (b (Fin.natAdd k j)))
  have hu : ∀ m, u m ∈ maximalIdeal (MvPowerSeries (Fin k) (OE E)) := fun m => by
    refine Fin.addCases (fun i => ?_) (fun j => ?_) m
    · simp only [u, Fin.addCases_left]; exact PowerSeriesActions.X_max i
    · simp only [u, Fin.addCases_right]; exact PowerSeriesActions.c_max fd (hb _)
  obtain ⟨ρ, hρ⟩ : ∃ ρ : MvPowerSeries (Fin (k + d)) (OE E) →ₐ[OE E] MvPowerSeries (Fin k) (OE E),
      ∀ m, ρ (X m) = u m := PowerSeriesActions.psEx fd (mvPowerSeriesCompleteLocal fd (Fin k)) u hu
  obtain ⟨ι, hι⟩ : ∃ ι : MvPowerSeries (Fin k) (OE E) →ₐ[OE E] MvPowerSeries (Fin (k + d)) (OE E),
      ∀ i, ι (X i) = X (Fin.castAdd d i) := PowerSeriesActions.psEx fd (mvPowerSeriesCompleteLocal fd (Fin (k + d))) (fun i : Fin k => (X (Fin.castAdd d i) :
    MvPowerSeries (Fin (k + d)) (OE E))) fun i => PowerSeriesActions.X_max _
  have e : (ι.comp ρ : MvPowerSeries (Fin (k + d)) (OE E) →ₐ[OE E] MvPowerSeries (Fin (k + d)) (OE E)) =
      PowerSeriesActions.evSet fd (Finset.univ.image (Fin.natAdd k : Fin d → Fin (k + d))) b :=
    PowerSeriesActions.endoUniq fd _ _ fun m => by
      rw [AlgHom.comp_apply, hρ, PowerSeriesActions.evSet_X fd hb]
      refine Fin.addCases (fun i => ?_) (fun j => ?_) m
      · have : Fin.castAdd d i ∉ Finset.univ.image (Fin.natAdd k : Fin d → Fin (k + d)) := by
          simp [Fin.ext_iff]; omega
        simp only [u, Fin.addCases_left, if_neg this]
        exact hι i
      · simp only [u, Fin.addCases_right, Finset.mem_image, Finset.mem_univ, true_and,
          exists_apply_eq_apply, if_true, AlgHom.commutes]
  refine ⟨ρ, fun i => by rw [hρ]; simp [u], fun h0 => ha ?_⟩
  rw [← e, AlgHom.comp_apply, h0, map_zero]

end ChangeOfWeight.IteratedDivisionRestriction
end
section

open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing

namespace ChangeOfWeight.PowerSeriesActions
variable {l : ℕ} [Fact l.Prime] {E : Cf l}

theorem liftPt {P B : Type} [CommRing P] [CommRing B] [IsDomain B] [Algebra (OE E) P] [Algebra (OE E) B]
    (φ : P →ₐ[OE E] B) (hinj : Function.Injective φ) (hfin : (φ : P →+* B).Finite)
    (p : P →ₐ[OE E] Ql l) : ∃ y : B →ₐ[OE E] Ql l, ∀ a, y (φ a) = p a := by
  let _ : Algebra P B := (φ : P →+* B).toAlgebra
  have : Module.Finite P B := hfin
  have : Algebra.IsIntegral P B := inferInstance
  have hker : RingHom.ker (algebraMap P B) ≤ RingHom.ker p := fun a ha => by
    have : φ a = φ 0 := by rw [map_zero]; exact ha
    rw [hinj this]; exact zero_mem _
  have : (RingHom.ker p).IsPrime := RingHom.ker_isPrime (p : P →+* Ql l)
  obtain ⟨Q, -, hQ, hc⟩ := CompatibilityTheory.Ideal.exists_ideal_over_prime_of_isIntegral (RingHom.ker p) ⊥ hker
  let q : P ⧸ Q.comap (algebraMap P B) →+* Ql l :=
    Ideal.Quotient.lift _ (p : P →+* Ql l) fun a ha => by rw [hc] at ha; exact ha
  have hq : Function.Injective q := by
    rw [injective_iff_map_eq_zero]
    intro x hx
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
    rw [Ideal.Quotient.eq_zero_iff_mem, hc]
    exact hx
  let _ : Algebra (P ⧸ Q.comap (algebraMap P B)) (Ql l) := q.toAlgebra
  have : FaithfulSMul (P ⧸ Q.comap (algebraMap P B)) (Ql l) :=
    (faithfulSMul_iff_algebraMap_injective _ _).2 hq
  have : FaithfulSMul (P ⧸ Q.comap (algebraMap P B)) (B ⧸ Q) :=
    (faithfulSMul_iff_algebraMap_injective _ _).2 (Ideal.quotientMap_injective' le_rfl)
  have : Algebra.IsIntegral (P ⧸ Q.comap (algebraMap P B)) (B ⧸ Q) := inferInstance
  have : Algebra.IsAlgebraic (P ⧸ Q.comap (algebraMap P B)) (B ⧸ Q) := inferInstance
  let y₀ := IsAlgClosed.lift (M := Ql l) (R := P ⧸ Q.comap (algebraMap P B)) (S := B ⧸ Q)
  have key : ∀ a, y₀ (Ideal.Quotient.mk Q (φ a)) = p a := fun a => by
    have h1 : Ideal.Quotient.mk Q (φ a) =
        algebraMap (P ⧸ Q.comap (algebraMap P B)) (B ⧸ Q) (Ideal.Quotient.mk _ a) := rfl
    rw [h1, AlgHom.commutes]
    rfl
  refine ⟨{ (y₀ : B ⧸ Q →+* Ql l).comp (Ideal.Quotient.mk Q) with
    commutes' := fun o => by
      have := key (algebraMap (OE E) P o)
      rw [AlgHom.commutes, AlgHom.commutes] at this
      exact this }, key⟩

end ChangeOfWeight.PowerSeriesActions
end
section

namespace ChangeOfWeight
namespace DimensionCancellation

theorem cancelFr (a : WithBot ℕ∞) (d f : ℕ)
    (h : a + (f : WithBot ℕ∞) ≤ ((d + f : ℕ) : WithBot ℕ∞)) : a ≤ (d : WithBot ℕ∞) := by
  induction a using WithBot.recBotCoe with
  | bot => exact bot_le
  | coe b =>
    induction b using ENat.recTopCoe with
    | top =>
      exfalso
      have h1 : ((⊤ : ℕ∞) : WithBot ℕ∞) + (f : WithBot ℕ∞) = ((⊤ : ℕ∞) : WithBot ℕ∞) := by
        rw [← WithBot.coe_natCast, ← WithBot.coe_add, top_add]
      rw [h1, ← WithBot.coe_natCast, WithBot.coe_le_coe] at h
      exact (ENat.natCast_ne_top _) (top_le_iff.mp h)
    | coe n =>
      have h2 : (((n : ℕ∞) : WithBot ℕ∞) + (f : WithBot ℕ∞)) = ((n + f : ℕ) : WithBot ℕ∞) := by
        push_cast; rfl
      rw [h2] at h
      have h3 : n + f ≤ d + f := by exact_mod_cast h
      have h4 : n ≤ d := by omega
      exact_mod_cast h4

theorem dimUp (a b : WithBot ℕ∞) (d f : ℕ) (h1 : ((d + 1 : ℕ) : WithBot ℕ∞) ≤ a)
    (h2 : a + (f : WithBot ℕ∞) ≤ b) : ((d + f + 1 : ℕ) : WithBot ℕ∞) ≤ b := by
  have h3 : ((d + f + 1 : ℕ) : WithBot ℕ∞) = ((d + 1 : ℕ) : WithBot ℕ∞) + (f : WithBot ℕ∞) := by
    rw [← Nat.cast_add]; congr 1; omega
  rw [h3]
  exact le_trans (add_le_add h1 le_rfl) h2

end DimensionCancellation
end ChangeOfWeight
end
section

noncomputable section
namespace ChangeOfWeight
namespace GaloisRingLocalization

theorem fin_quot_ann (R S M : Type) [CommRing R] [CommRing S] [Algebra R S] [IsNoetherianRing R]
    [AddCommGroup M] [Module S M] [Module R M] [IsScalarTower R S M] [Module.Finite R M] :
    Module.Finite R (S ⧸ Module.annihilator S M) := by
  obtain ⟨n, g, hg⟩ := Module.Finite.exists_fin (R := R) (M := M)
  let Φ : S →ₗ[R] (Fin n → M) :=
    { toFun := fun s i => s • g i
      map_add' := fun a b => by funext i; simp [add_smul]
      map_smul' := fun r s => by funext i; simp [smul_assoc] }
  have hker : (Module.annihilator S M).restrictScalars R = LinearMap.ker Φ := by
    ext s
    simp only [Submodule.restrictScalars_mem, LinearMap.mem_ker, Module.mem_annihilator]
    constructor
    · intro h; funext i; exact h _
    · intro h m
      have hm : m ∈ Submodule.span R (Set.range g) := by rw [hg]; trivial
      induction hm using Submodule.span_induction with
      | mem x hx => obtain ⟨i, rfl⟩ := hx; exact congrFun h i
      | zero => exact smul_zero s
      | add x y _ _ hx hy => rw [smul_add, hx, hy, add_zero]
      | smul r x _ hx => rw [smul_comm, hx, smul_zero]
  let e1 := (Submodule.Quotient.restrictScalarsEquiv R (Module.annihilator S M)).symm
  let e2 : (S ⧸ (Module.annihilator S M).restrictScalars R) ≃ₗ[R] (S ⧸ LinearMap.ker Φ) :=
    Submodule.quotEquivOfEq _ _ hker
  let f : (S ⧸ Module.annihilator S M) →ₗ[R] (Fin n → M) :=
    ((LinearMap.ker Φ).liftQ Φ le_rfl) ∘ₗ (e2.toLinearMap ∘ₗ e1.toLinearMap)
  have hf : Function.Injective f := by
    intro a b hab
    have hinj : Function.Injective ((LinearMap.ker Φ).liftQ Φ le_rfl) :=
      LinearMap.ker_eq_bot.mp (Submodule.ker_liftQ_eq_bot (LinearMap.ker Φ) Φ le_rfl le_rfl)
    exact e1.injective (e2.injective (hinj hab))
  exact Module.Finite.of_injective f hf

end GaloisRingLocalization
end ChangeOfWeight
end
end
section

noncomputable section
namespace ChangeOfWeight.PrimeTransferLocalization

theorem dimQuot {R : Type} [CommRing R] (x : R) (P : Ideal (Localization.Away x)) :
    ringKrullDim (Localization.Away x ⧸ P) =
      ringKrullDim (Localization.Away (Ideal.Quotient.mk (P.comap (algebraMap R (Localization.Away x))) x)) := by
  set I := P.comap (algebraMap R (Localization.Away x))
  have hI : I.map (algebraMap R (Localization.Away x)) = P :=
    IsLocalization.map_under (Submonoid.powers x) (Localization.Away x) P
  have hloc : IsLocalization (Algebra.algebraMapSubmonoid (R ⧸ I) (Submonoid.powers x))
      (Localization.Away x ⧸ I.map (algebraMap R (Localization.Away x))) := inferInstance
  have hM : Algebra.algebraMapSubmonoid (R ⧸ I) (Submonoid.powers x) =
      Submonoid.powers (Ideal.Quotient.mk I x) := by
    simp [Algebra.algebraMapSubmonoid, Submonoid.map_powers]
  rw [hM] at hloc
  have e := Localization.algEquiv (Submonoid.powers (Ideal.Quotient.mk I x))
    (Localization.Away x ⧸ I.map (algebraMap R (Localization.Away x)))
  have h2 := ringKrullDim_eq_of_ringEquiv e.toRingEquiv
  rw [hI] at h2
  exact h2.symm

theorem notMem {R : Type} [CommRing R] (x : R) (P : Ideal (Localization.Away x)) (hP : P.IsPrime) :
    x ∉ P.comap (algebraMap R (Localization.Away x)) := fun h =>
  hP.ne_top (Ideal.eq_top_of_isUnit_mem _ h (IsLocalization.Away.algebraMap_isUnit x))

theorem withBot_le_of_add_one_le (a : ℕ) (x : WithBot ℕ∞) (h : x + 1 ≤ ((a + 1 : ℕ) : WithBot ℕ∞)) : x ≤ (a : WithBot ℕ∞) := by
  induction x using WithBot.recBotCoe with
  | bot => exact bot_le
  | coe k =>
    induction k using ENat.recTopCoe with
    | top =>
      exfalso
      have h' : ((⊤ + 1 : ℕ∞) : WithBot ℕ∞) ≤ (((a + 1 : ℕ) : ℕ∞) : WithBot ℕ∞) := by exact_mod_cast h
      rw [WithBot.coe_le_coe] at h'
      simp at h'
    | coe k =>
      have : k + 1 ≤ a + 1 := by exact_mod_cast h
      exact_mod_cast (show k ≤ a by omega)

theorem withBot_add_one_le_of_le (a : ℕ) (x : WithBot ℕ∞) (h : (a : WithBot ℕ∞) ≤ x) : ((a + 1 : ℕ) : WithBot ℕ∞) ≤ x + 1 := by
  rw [Nat.cast_add, Nat.cast_one]
  exact add_le_add h le_rfl

end ChangeOfWeight.PrimeTransferLocalization
end
end
section

namespace ChangeOfWeight.SemilinearLengthEquality

theorem lenEqOfSemi {R R' N N' : Type*} [CommRing R] [CommRing R'] [AddCommGroup N] [Module R N]
    [AddCommGroup N'] [Module R' N'] (g : R' →+* R) (e : N' ≃+ N)
    (he : ∀ (r : R') (x : N'), e (r • x) = g r • e x)
    (hs : ∀ a : R, ∃ r : R', ∀ y : N, a • y = g r • y) :
    Module.length R' N' = Module.length R N := by
  have hsymm : ∀ (r : R') (y : N), e.symm (g r • y) = r • e.symm y := by
    intro r y
    apply e.injective
    rw [he, AddEquiv.apply_symm_apply, AddEquiv.apply_symm_apply]
  let φ : Submodule R' N' ≃o Submodule R N :=
    { toFun := fun p =>
        { carrier := e.symm ⁻¹' (p : Set N')
          add_mem' := by
            intro a b ha hb
            simp only [Set.mem_preimage, map_add, SetLike.mem_coe] at *
            exact p.add_mem ha hb
          zero_mem' := by simp
          smul_mem' := by
            intro a y hy
            obtain ⟨r, hr⟩ := hs a
            simp only [Set.mem_preimage, SetLike.mem_coe] at *
            rw [hr, hsymm]
            exact p.smul_mem r hy }
      invFun := fun q =>
        { carrier := e ⁻¹' (q : Set N)
          add_mem' := by
            intro a b ha hb
            simp only [Set.mem_preimage, map_add, SetLike.mem_coe] at *
            exact q.add_mem ha hb
          zero_mem' := by simp
          smul_mem' := by
            intro r x hx
            simp only [Set.mem_preimage, SetLike.mem_coe] at *
            rw [he]
            exact q.smul_mem _ hx }
      left_inv := fun p => by
        ext x
        simp [Submodule.mem_mk]
      right_inv := fun q => by
        ext y
        simp [Submodule.mem_mk]
      map_rel_iff' := by
        intro p q
        constructor
        · intro h x hx
          have h2 := @h (e x) (by simpa [Submodule.mem_mk] using hx)
          simpa [Submodule.mem_mk] using h2
        · intro h y hy
          exact h hy }
  rw [Module.length, Module.length, WithBot.unbot_inj, Order.krullDim_eq_of_orderIso φ]

end ChangeOfWeight.SemilinearLengthEquality
end
section

namespace ChangeOfWeight.SemilinearLengthEquality
open LocalizedModule

section
variable {T T' M : Type*} [CommRing T] [CommRing T'] [AddCommGroup M] [Module T M] [Module T' M]
  (f : T' →+* T) (P : Ideal T) [P.IsPrime]

def fSub (s : (P.comap f).primeCompl) : P.primeCompl := ⟨f s, s.2⟩

theorem fSub_coe (s : (P.comap f).primeCompl) : ((fSub f P s : P.primeCompl) : T) = f s := rfl

theorem fSub_mul (s u : (P.comap f).primeCompl) : fSub f P (s * u) = fSub f P s * fSub f P u := by
  apply Subtype.ext
  simp [fSub_coe]

variable (hfm : ∀ (t : T') (m : M), t • m = f t • m)
include hfm

def emap (x : LocalizedModule (P.comap f).primeCompl M) : LocalizedModule P.primeCompl M :=
  liftOn x (fun p => mk p.1 (fSub f P p.2)) (by
    rintro ⟨m, s⟩ ⟨m', s'⟩ ⟨u, hu⟩
    refine mk_eq.mpr ⟨fSub f P u, ?_⟩
    simp only [Submonoid.smul_def, hfm, fSub_coe] at hu ⊢
    exact hu)

theorem emap_mk_eq_mk (m : M) (s : (P.comap f).primeCompl) : emap f P hfm (mk m s) = mk m (fSub f P s) := by
  unfold emap
  rw [liftOn_mk]

theorem localizedModuleMap_add (x y : LocalizedModule (P.comap f).primeCompl M) :
    emap f P hfm (x + y) = emap f P hfm x + emap f P hfm y := by
  induction x using LocalizedModule.induction_on with
  | h m s =>
  induction y using LocalizedModule.induction_on with
  | h m' s' =>
  rw [mk_add_mk, emap_mk_eq_mk, emap_mk_eq_mk, emap_mk_eq_mk, mk_add_mk, fSub_mul]
  simp only [Submonoid.smul_def, hfm, fSub_coe]

end
end ChangeOfWeight.SemilinearLengthEquality
end
section

namespace ChangeOfWeight.SemilinearLengthEquality
open LocalizedModule

section
variable {T T' M : Type*} [CommRing T] [CommRing T'] [AddCommGroup M] [Module T M] [Module T' M]
  (f : T' →+* T) (P : Ideal T) [P.IsPrime] (I : Ideal T)
  (hsurj : Function.Surjective ((Ideal.Quotient.mk I).comp f)) (hI : ∀ a ∈ I, ∀ v : M, a • v = 0)
  (hIP : I ≤ P)

include hsurj in
theorem exists_map_sub_mem_ideal (t : T) : ∃ t' : T', f t' - t ∈ I := by
  obtain ⟨t', ht'⟩ := hsurj (Ideal.Quotient.mk I t)
  exact ⟨t', Ideal.Quotient.eq.mp ht'⟩

omit [Module T' M] in
include hI in
theorem agree {t : T} {t' : T'} (h : f t' - t ∈ I) (m : M) : f t' • m = t • m := by
  have := hI _ h m
  rwa [sub_smul, sub_eq_zero] at this

include hsurj hIP in
theorem exists_primeCompl_map_sub_mem_ideal (s : P.primeCompl) : ∃ s' : (P.comap f).primeCompl, f s' - s ∈ I := by
  obtain ⟨t', ht'⟩ := exists_map_sub_mem_ideal f I hsurj s
  refine ⟨⟨t', ?_⟩, ht'⟩
  intro h
  apply s.2
  have e1 : (s : T) = f t' - (f t' - s) := by ring
  rw [e1]
  exact P.sub_mem h (hIP ht')

variable (hfm : ∀ (t : T') (m : M), t • m = f t • m)

include hsurj hI hIP in
theorem emap_injective : Function.Injective (emap f P hfm) := by
  intro x y hxy
  induction x using LocalizedModule.induction_on with
  | h m s =>
  induction y using LocalizedModule.induction_on with
  | h m' s' =>
  rw [emap_mk_eq_mk, emap_mk_eq_mk, mk_eq] at hxy
  obtain ⟨v, hv⟩ := hxy
  obtain ⟨v', hv'⟩ := exists_primeCompl_map_sub_mem_ideal f P I hsurj hIP v
  refine mk_eq.mpr ⟨v', ?_⟩
  simp only [Submonoid.smul_def, hfm, fSub_coe] at hv ⊢
  rw [agree f I hI hv', agree f I hI hv']
  exact hv

include hsurj hI hIP in
theorem emap_surjective : Function.Surjective (emap f P hfm) := by
  intro y
  induction y using LocalizedModule.induction_on with
  | h m s =>
  obtain ⟨s', hs'⟩ := exists_primeCompl_map_sub_mem_ideal f P I hsurj hIP s
  refine ⟨mk m s', ?_⟩
  rw [emap_mk_eq_mk]
  refine mk_eq.mpr ⟨1, ?_⟩
  simp only [Submonoid.smul_def, fSub_coe, one_smul]
  rw [agree f I hI hs']

end
end ChangeOfWeight.SemilinearLengthEquality
end
section

namespace ChangeOfWeight.SemilinearLengthEquality
open LocalizedModule

section
variable {T T' M : Type*} [CommRing T] [CommRing T'] [AddCommGroup M] [Module T M] [Module T' M]
  (f : T' →+* T) (P : Ideal T) [P.IsPrime]
  (hfm : ∀ (t : T') (m : M), t • m = f t • m)

theorem emap_smul_eq_localRingHom_smul (a : Localization.AtPrime (P.comap f)) (x : LocalizedModule (P.comap f).primeCompl M) :
    emap f P hfm (a • x) = Localization.localRingHom (P.comap f) P f rfl a • emap f P hfm x := by
  induction a using Localization.induction_on with
  | H y =>
  induction x using LocalizedModule.induction_on with
  | h m u =>
  rw [Localization.localRingHom_mk, mk_smul_mk, emap_mk_eq_mk, emap_mk_eq_mk, mk_smul_mk, fSub_mul, hfm]
  rfl

variable (I : Ideal T) (hsurj : Function.Surjective ((Ideal.Quotient.mk I).comp f))
  (hI : ∀ a ∈ I, ∀ v : M, a • v = 0) (hIP : I ≤ P)

omit [Module T' M] in
include hsurj hI hIP in
theorem actLift (a : Localization.AtPrime P) : ∃ a' : Localization.AtPrime (P.comap f),
    ∀ y : LocalizedModule P.primeCompl M, a • y = Localization.localRingHom (P.comap f) P f rfl a' • y := by
  induction a using Localization.induction_on with
  | H p =>
  obtain ⟨t', ht'⟩ := exists_map_sub_mem_ideal f I hsurj p.1
  obtain ⟨s', hs'⟩ := exists_primeCompl_map_sub_mem_ideal f P I hsurj hIP p.2
  refine ⟨Localization.mk t' s', fun y => ?_⟩
  induction y using LocalizedModule.induction_on with
  | h m u =>
  rw [Localization.localRingHom_mk, mk_smul_mk, mk_smul_mk, agree f I hI ht']
  refine mk_eq.mpr ⟨1, ?_⟩
  simp only [Submonoid.smul_def, one_smul, mul_smul]
  rw [agree f I hI hs']

end
end ChangeOfWeight.SemilinearLengthEquality

namespace ChangeOfWeight

theorem dResLenHolds : ChangeOfWeight.T.DResLen := by
  intro T T' _ _ f I M _ _ hsurj hI P _ hIP
  let _ : Module T' M := Module.compHom M f
  have hfm : ∀ (t : T') (m : M), t • m = f t • m := fun _ _ => rfl
  let e : LocalizedModule (P.comap f).primeCompl M ≃+ LocalizedModule P.primeCompl M :=
    AddEquiv.ofBijective (AddMonoidHom.mk' (SemilinearLengthEquality.emap f P hfm) (SemilinearLengthEquality.localizedModuleMap_add f P hfm))
      ⟨SemilinearLengthEquality.emap_injective f P I hsurj hI hIP hfm, SemilinearLengthEquality.emap_surjective f P I hsurj hI hIP hfm⟩
  exact SemilinearLengthEquality.lenEqOfSemi (Localization.localRingHom (P.comap f) P f rfl) e
    (SemilinearLengthEquality.emap_smul_eq_localRingHom_smul f P hfm) (SemilinearLengthEquality.actLift f P I hsurj hI hIP)

end ChangeOfWeight

end
section

namespace ChangeOfWeight.StableImageGeneration
open CompatibleFamilyCombination
variable {A : Type} [CommRing A] {B : Type} [CommRing B] (σ : A →+* B)
  {V : ℕ → Type} [∀ l, AddCommGroup (V l)] [∀ l, Module B (V l)] (t : ∀ l, V (l + 1) →ₗ[B] V l)

def imS : ℕ → ∀ l, Set (V l)
  | 0, _ => Set.univ
  | d + 1, l => t l '' imS d (l + 1)

theorem iteratedImage_succ_subset : ∀ d l, imS t (d + 1) l ⊆ imS t d l
  | 0, _ => Set.subset_univ _
  | d + 1, l => Set.image_mono (iteratedImage_succ_subset d (l + 1))

theorem iteratedImage_antitone (l : ℕ) : Antitone fun d => imS t d l :=
  antitone_nat_of_succ_le fun d => iteratedImage_succ_subset t d l

def GenBy (r : ℕ) {W : Type} [AddCommGroup W] [Module B W] (S : Set W) (g : Fin r → W) : Prop :=
  (∀ i, g i ∈ S) ∧ ∀ x ∈ S, ∃ c : Fin r → A, x = ∑ i, σ (c i) • g i

theorem exists_generators_iteratedImage (r : ℕ) (hgen : ∀ l, ∃ g : Fin r → V l, ∀ v, ∃ c : Fin r → A, v = ∑ i, σ (c i) • g i) :
    ∀ d l, ∃ g : Fin r → V l, GenBy σ r (imS t d l) g
  | 0, l => by
    obtain ⟨g, hg⟩ := hgen l
    exact ⟨g, fun _ => Set.mem_univ _, fun x _ => hg x⟩
  | d + 1, l => by
    obtain ⟨g, hg1, hg2⟩ := exists_generators_iteratedImage r hgen d (l + 1)
    refine ⟨fun i => t l (g i), fun i => ⟨g i, hg1 i, rfl⟩, ?_⟩
    rintro _ ⟨z, hz, rfl⟩
    obtain ⟨c, rfl⟩ := hg2 z hz
    exact ⟨c, by rw [map_sum]; exact Finset.sum_congr rfl fun i _ => LinearMap.map_smul _ _ _⟩

theorem iteratedImage_eventually_const (hfin : ∀ l, Finite (V l)) (l : ℕ) : ∃ D, ∀ d, D ≤ d → imS t d l = imS t D l := by
  classical
  have := hfin l
  let f : ℕ → ℕ := fun d => Set.ncard (imS t d l)
  obtain ⟨D, hD⟩ : ∃ D, ∀ d, f D ≤ f d := ⟨Function.argmin f, fun d => Function.argmin_le f d⟩
  refine ⟨D, fun d hd => Set.eq_of_subset_of_ncard_le (iteratedImage_antitone t l hd) (hD d) (Set.toFinite _)⟩

def stI (l : ℕ) : Set (V l) := ⋂ d, imS t d l

theorem stableImage_eq_iteratedImage (hfin : ∀ l, Finite (V l)) (l : ℕ) : ∃ D, ∀ d, D ≤ d → stI t l = imS t d l := by
  obtain ⟨D, hD⟩ := iteratedImage_eventually_const t hfin l
  refine ⟨D, fun d hd => ?_⟩
  rw [hD d hd]
  refine le_antisymm (Set.iInter_subset _ D) (Set.subset_iInter fun e => ?_)
  rcases le_total D e with h | h
  · rw [hD e h]
  · exact iteratedImage_antitone t l h

theorem stableImage_subset_image (hfin : ∀ l, Finite (V l)) (l : ℕ) : stI t l ⊆ t l '' stI t (l + 1) := by
  obtain ⟨D1, h1⟩ := stableImage_eq_iteratedImage t hfin l
  obtain ⟨D2, h2⟩ := stableImage_eq_iteratedImage t hfin (l + 1)
  rw [h1 (max D1 D2 + 1) (by omega), h2 (max D1 D2) (le_max_right _ _)]
  exact le_rfl

theorem image_stableImage_subset (l : ℕ) : t l '' stI t (l + 1) ⊆ stI t l :=
  Set.subset_iInter fun d => (Set.image_mono (Set.iInter_subset _ d)).trans (iteratedImage_succ_subset t d l)

theorem cmp_mem (y : ∀ l, V l) (hy : Cmp t y) : ∀ d l, y l ∈ imS t d l
  | 0, _ => Set.mem_univ _
  | d + 1, l => ⟨y (l + 1), cmp_mem y hy d (l + 1), hy l⟩

theorem genLim (m : Ideal A) [IsAdicComplete m A] (hfinA : ∀ l, Finite (A ⧸ m ^ l))
    (hkill : ∀ l, ∀ a ∈ m ^ l, ∀ v : V l, σ a • v = 0) (hfin : ∀ l, Finite (V l)) (r : ℕ)
    (hgen : ∀ l, ∃ g : Fin r → V l, ∀ v, ∃ c : Fin r → A, v = ∑ i, σ (c i) • g i) :
    ∃ g : Fin r → ∀ l, V l, (∀ i, Cmp t (g i)) ∧
      ∀ y, Cmp t y → ∃ c : Fin r → A, ∀ l, comb σ g c l = y l := by
  classical
  let S : ℕ → Type := fun l => {g : Fin r → V l // GenBy σ r (stI t l) g}
  have h1 : ∀ l, Finite (S l) := fun l => by have := hfin l; exact Subtype.finite
  have h2 : ∀ l, Nonempty (S l) := fun l => by
    obtain ⟨D, hD⟩ := stableImage_eq_iteratedImage t hfin l
    obtain ⟨g, hg⟩ := exists_generators_iteratedImage σ t r hgen D l
    rw [← hD D le_rfl] at hg
    exact ⟨⟨g, hg⟩⟩
  let f : ∀ l, S (l + 1) → S l := fun l g => ⟨fun i => t l (g.1 i),
    fun i => image_stableImage_subset t l ⟨g.1 i, g.2.1 i, rfl⟩, fun x hx => by
      obtain ⟨z, hz, rfl⟩ := stableImage_subset_image t hfin l hx
      obtain ⟨c, rfl⟩ := g.2.2 z hz
      exact ⟨c, by rw [map_sum]; exact Finset.sum_congr rfl fun i _ => LinearMap.map_smul _ _ _⟩⟩
  obtain ⟨G, hG⟩ := KonigSequenceLemma.konigSeq S f
  have hGc : ∀ i, Cmp t (fun l => (G l).1 i) := fun i l => congrArg (fun s => s.1 i) (hG l)
  refine ⟨fun i l => (G l).1 i, hGc, fun y hy => ?_⟩
  obtain ⟨c, -, hc⟩ := closeC σ m hfinA t hkill (fun i l => (G l).1 i) hGc y hy Set.univ 0
    (fun _ _ _ _ => trivial) fun l => by
      have hyl : y l ∈ stI t l := Set.mem_iInter.2 fun d => cmp_mem t y hy d l
      obtain ⟨c, hc⟩ := (G l).2.2 _ hyl
      exact ⟨c, trivial, hc.symm⟩
  exact ⟨c, hc⟩

end ChangeOfWeight.StableImageGeneration
end
section

namespace ChangeOfWeight.AnnihilatorRelations
open CompatibleFamilyCombination
variable {A : Type} [CommRing A] {B : Type} [CommRing B] (σ : A →+* B)
  {J : Type} [Fintype J] {V : J → ℕ → Type} [∀ j l, AddCommGroup (V j l)] [∀ j l, Module B (V j l)]
  (t : ∀ j l, V j (l + 1) →ₗ[B] V j l)

def KillsCompatibleFamilies (f : B) : Prop := ∀ j (y : ∀ l, V j l), Cmp (t j) y → ∀ l, f • y l = 0

theorem comb_sum {ι : Type} [Fintype ι] {W : ℕ → Type} [∀ l, AddCommGroup (W l)] [∀ l, Module B (W l)]
    {q : ℕ} (g : ι → ∀ l, W l) (a : Fin q → A) (s : Fin q → ι → A) (l : ℕ) :
    comb σ g (∑ e, a e • s e) l = ∑ e, σ (a e) • comb σ g (s e) l := by
  simp only [comb, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, map_sum, map_mul, Finset.sum_smul,
    mul_smul, Finset.smul_sum]
  exact Finset.sum_comm

theorem smul_comb {ι : Type} [Fintype ι] {W : ℕ → Type} [∀ l, AddCommGroup (W l)] [∀ l, Module B (W l)]
    (g : ι → ∀ l, W l) (f : B) (c : ι → A) (l : ℕ) :
    f • comb σ g c l = ∑ i, σ (c i) • (f • g i l) := by
  simp only [comb, Finset.smul_sum]
  exact Finset.sum_congr rfl fun i _ => smul_comm _ _ _

theorem sum_smul' {W : Type} [AddCommGroup W] [Module B W] {q : ℕ} (F : Fin q → B) (a : Fin q → A)
    (x : W) : (∑ e, σ (a e) * F e) • x = ∑ e, σ (a e) • (F e • x) := by
  simp only [Finset.sum_smul, mul_smul]

theorem cmp_smul {W : ℕ → Type} [∀ l, AddCommGroup (W l)] [∀ l, Module B (W l)]
    (t : ∀ l, W (l + 1) →ₗ[B] W l) (y : ∀ l, W l) (hy : Cmp t y) (f : B) : Cmp t fun l => f • y l :=
  fun l => by rw [LinearMap.map_smul, hy l]

def actionCoeffSubmodule (r : J → ℕ) (g : ∀ j, Fin (r j) → ∀ l, V j l) :
    Submodule A (∀ j, Fin (r j) → Fin (r j) → A) where
  carrier := {c | ∃ f : B, ∀ j i l, f • g j i l = comb σ (g j) (c j i) l}
  zero_mem' := ⟨0, fun j i l => by simp [comb]⟩
  add_mem' := by
    rintro c c' ⟨f, hf⟩ ⟨f', hf'⟩
    refine ⟨f + f', fun j i l => ?_⟩
    rw [add_smul, hf, hf']
    simp only [comb, Pi.add_apply, map_add, add_smul, Finset.sum_add_distrib]
  smul_mem' := by
    rintro a c ⟨f, hf⟩
    refine ⟨σ a * f, fun j i l => ?_⟩
    rw [mul_smul, hf]
    simp only [comb, Pi.smul_apply, smul_eq_mul, map_mul, mul_smul, Finset.smul_sum]

end ChangeOfWeight.AnnihilatorRelations
end
section

namespace ChangeOfWeight.FamilyNakayama
open CompatibleFamilyCombination AnnihilatorRelations
variable {A : Type} [CommRing A] {B : Type} [CommRing B] (σ : A →+* B)
  {V : ℕ → Type} [∀ l, AddCommGroup (V l)] [∀ l, Module B (V l)] (t : ∀ l, V (l + 1) →ₗ[B] V l)

def CompatibleFamiliesFG : Prop := ∃ (r : ℕ) (g : Fin r → ∀ l, V l), (∀ i, Cmp t (g i)) ∧
  ∀ y, Cmp t y → ∃ c : Fin r → A, ∀ l, comb σ g c l = y l

theorem comb_zero {ι : Type} [Fintype ι] (g : ι → ∀ l, V l) (l : ℕ) : comb σ g 0 l = 0 := by
  simp [comb]

theorem comb_add {ι : Type} [Fintype ι] (g : ι → ∀ l, V l) (c c' : ι → A) (l : ℕ) :
    comb σ g (c + c') l = comb σ g c l + comb σ g c' l := by
  simp only [comb, Pi.add_apply, map_add, add_smul, Finset.sum_add_distrib]

theorem comb_smul {ι : Type} [Fintype ι] (g : ι → ∀ l, V l) (a : A) (c : ι → A) (l : ℕ) :
    comb σ g (a • c) l = σ a • comb σ g c l := by
  simp only [comb, Pi.smul_apply, smul_eq_mul, map_mul, mul_smul, Finset.smul_sum]

theorem comb_single {ι : Type} [Fintype ι] [DecidableEq ι] (g : ι → ∀ l, V l) (i : ι) (l : ℕ) :
    comb σ g (Pi.single i 1) l = g i l := by
  simp only [comb]
  rw [Finset.sum_eq_single i (fun k _ hk => by rw [Pi.single_eq_of_ne hk, map_zero, zero_smul])
    (fun h => absurd (Finset.mem_univ i) h)]
  rw [Pi.single_eq_same, map_one, one_smul]

theorem fg_of_finite (hfin : {y : ∀ l, V l | Cmp t y}.Finite) : CompatibleFamiliesFG σ t := by
  classical
  obtain ⟨r, f, hf⟩ := hfin.fin_embedding
  refine ⟨r, fun i => f i, fun i => ?_, fun y hy => ?_⟩
  · have : f i ∈ Set.range f := ⟨i, rfl⟩
    rw [hf] at this; exact this
  · have : y ∈ Set.range f := by rw [hf]; exact hy
    obtain ⟨i, rfl⟩ := this
    exact ⟨Pi.single i 1, fun l => comb_single σ (fun i => f i) i l⟩

theorem finite_of_inj (hinj : ∀ l, 1 ≤ l → Function.Injective (t l)) (h1 : Finite (V 1)) :
    {y : ∀ l, V l | Cmp t y}.Finite := by
  refine Set.Finite.of_finite_image (f := fun y => y 1) (Set.toFinite _) fun y hy y' hy' e => ?_
  have hs : ∀ l, y (l + 1) = y' (l + 1) := fun l => by
    induction l with
    | zero => exact e
    | succ l ih => exact hinj (l + 1) (by omega) (by rw [hy (l + 1), hy' (l + 1), ih])
  funext l
  cases l with
  | zero => rw [← hy 0, ← hy' 0, hs 0]
  | succ l => exact hs l

theorem nakayama (m : Ideal A) [IsAdicComplete m A] (hfinA : ∀ l, Finite (A ⧸ m ^ l))
    (hkill : ∀ l, ∀ a ∈ m ^ l, ∀ v : V l, σ a • v = 0) (x : A) (hx : x ∈ m) {r : ℕ}
    (g : Fin r → ∀ l, V l) (hg : ∀ i, Cmp t (g i))
    (hy : ∀ y, Cmp t y → ∃ (c : Fin r → A) (w : ∀ l, V l), Cmp t w ∧ ∀ l, y l = comb σ g c l + σ x • w l) :
    CompatibleFamiliesFG σ t := by
  refine ⟨r, g, hg, fun y hy0 => ?_⟩
  have key : ∀ e, ∀ y, Cmp t y → ∃ (c : Fin r → A) (w : ∀ l, V l), Cmp t w ∧
      ∀ l, y l = comb σ g c l + σ (x ^ e) • w l := by
    intro e
    induction e with
    | zero => exact fun y hy => ⟨0, y, hy, fun l => by rw [comb_zero, zero_add, pow_zero, map_one, one_smul]⟩
    | succ e ih =>
      intro y hy1
      obtain ⟨c, w, hw, hyw⟩ := ih y hy1
      obtain ⟨c', w', hw', hww⟩ := hy w hw
      refine ⟨c + x ^ e • c', w', hw', fun l => ?_⟩
      rw [hyw l, hww l, comb_add, comb_smul, smul_add, add_assoc, pow_succ, map_mul, mul_smul]
  obtain ⟨c, -, hc⟩ := closeC σ m hfinA t hkill g hg y hy0 Set.univ 0 (fun _ _ _ _ => trivial) fun l => by
    obtain ⟨c, w, -, hcw⟩ := key l y hy0
    refine ⟨c, trivial, ?_⟩
    rw [hcw l, hkill l _ (Ideal.pow_mem_pow hx l) (w l), add_zero]
  exact ⟨c, hc⟩

end ChangeOfWeight.FamilyNakayama
end
section

namespace ChangeOfWeight.FiniteGenerationSubExt
open CompatibleFamilyCombination AnnihilatorRelations FamilyNakayama
variable {A : Type} [CommRing A] {B : Type} [CommRing B] (σ : A →+* B)
  {V : ℕ → Type} [∀ l, AddCommGroup (V l)] [∀ l, Module B (V l)] (t : ∀ l, V (l + 1) →ₗ[B] V l)

theorem fg_sub [IsNoetherianRing A] (hfg : CompatibleFamiliesFG σ t) (L' : Set (∀ l, V l)) (hL : ∀ y ∈ L', Cmp t y)
    (h0 : 0 ∈ L') (hadd : ∀ y ∈ L', ∀ y' ∈ L', y + y' ∈ L') (hsm : ∀ a : A, ∀ y ∈ L', σ a • y ∈ L') :
    ∃ (r : ℕ) (g : Fin r → ∀ l, V l), (∀ i, g i ∈ L') ∧
      ∀ y ∈ L', ∃ c : Fin r → A, ∀ l, comb σ g c l = y l := by
  obtain ⟨r, g, hg, hgy⟩ := hfg
  let Q : Submodule A (Fin r → A) :=
    { carrier := {c | (fun l => comb σ g c l) ∈ L'}
      zero_mem' := by
        change (fun l => comb σ g 0 l) ∈ L'
        convert h0 using 1; funext l; exact comb_zero σ g l
      add_mem' := by
        intro c c' hc hc'
        change (fun l => comb σ g (c + c') l) ∈ L'
        convert hadd _ hc _ hc' using 1; funext l; exact comb_add σ g c c' l
      smul_mem' := by
        intro a c hc
        change (fun l => comb σ g (a • c) l) ∈ L'
        convert hsm a _ hc using 1; funext l; exact comb_smul σ g a c l }
  obtain ⟨q, s, hs⟩ := Submodule.fg_iff_exists_fin_generating_family.1 (IsNoetherian.noetherian Q)
  refine ⟨q, fun e l => comb σ g (s e) l, fun e => ?_, fun y hy => ?_⟩
  · have : s e ∈ Q := by rw [← hs]; exact Submodule.subset_span ⟨e, rfl⟩
    exact this
  · obtain ⟨c, hc⟩ := hgy y (hL y hy)
    have hcQ : c ∈ Q := by
      change (fun l => comb σ g c l) ∈ L'
      convert hy using 1; funext l; exact hc l
    rw [← hs, Submodule.mem_span_range_iff_exists_fun] at hcQ
    obtain ⟨a, ha⟩ := hcQ
    exact ⟨a, fun l => by rw [← hc l, ← ha, comb_sum]; rfl⟩

theorem fg_ext [IsNoetherianRing A] {V1 V2 : ℕ → Type} [∀ l, AddCommGroup (V1 l)] [∀ l, Module B (V1 l)]
    [∀ l, AddCommGroup (V2 l)] [∀ l, Module B (V2 l)] (t1 : ∀ l, V1 (l + 1) →ₗ[B] V1 l)
    (t2 : ∀ l, V2 (l + 1) →ₗ[B] V2 l) (ι : ∀ l, V1 l →ₗ[B] V l) (π : ∀ l, V l →ₗ[B] V2 l)
    (hι : ∀ l x, t l (ι (l + 1) x) = ι l (t1 l x)) (hπ : ∀ l x, t2 l (π (l + 1) x) = π l (t l x))
    (hex : ∀ y, Cmp t y → (∀ l, π l (y l) = 0) → ∃ z, Cmp t1 z ∧ ∀ l, ι l (z l) = y l)
    (h1 : CompatibleFamiliesFG σ t1) (h2 : CompatibleFamiliesFG σ t2) : CompatibleFamiliesFG σ t := by
  classical
  let L' : Set (∀ l, V2 l) := {w | ∃ y, Cmp t y ∧ w = fun l => π l (y l)}
  obtain ⟨r2, g2, hg2, hgy2⟩ := fg_sub σ t2 h2 L'
    (by rintro _ ⟨y, hy, rfl⟩ l; rw [hπ, hy l])
    ⟨0, fun l => by simp, by funext l; simp⟩
    (by rintro _ ⟨y, hy, rfl⟩ _ ⟨y', hy', rfl⟩
        exact ⟨y + y', fun l => by simp [hy l, hy' l], by funext l; simp⟩)
    (by rintro a _ ⟨y, hy, rfl⟩
        exact ⟨σ a • y, fun l => by simp [hy l], by funext l; simp⟩)
  choose Y hY hYe using hg2
  obtain ⟨r1, g1, hg1, hgy1⟩ := h1
  let G : Fin (r2 + r1) → ∀ l, V l := Fin.append Y fun i l => ι l (g1 i l)
  refine ⟨r2 + r1, G, fun i => ?_, fun y hy => ?_⟩
  · refine Fin.addCases (fun e => ?_) (fun i => ?_) i
    · simp only [G, Fin.append_left]; exact hY e
    · simp only [G, Fin.append_right]; intro l; rw [hι, hg1 i l]
  · obtain ⟨c2, hc2⟩ := hgy2 _ ⟨y, hy, rfl⟩
    let u : ∀ l, V l := fun l => y l - comb σ Y c2 l
    have hu : Cmp t u := fun l => by
      simp only [u, map_sub]; rw [hy l, comb_cmp σ t Y hY c2 l]
    have hpu : ∀ l, π l (u l) = 0 := fun l => by
      simp only [u, map_sub, sub_eq_zero]
      rw [← hc2 l]
      simp only [comb, map_sum, LinearMap.map_smul]
      exact Finset.sum_congr rfl fun e _ => by rw [hYe e]
    obtain ⟨z, hz, hzu⟩ := hex u hu hpu
    obtain ⟨c1, hc1⟩ := hgy1 z hz
    refine ⟨Fin.append c2 c1, fun l => ?_⟩
    have e1 : y l = comb σ Y c2 l + ι l (z l) := by rw [hzu l]; simp [u]
    rw [e1, ← hc1 l]
    simp only [comb, G, Fin.sum_univ_add, Fin.append_left, Fin.append_right, map_sum,
      LinearMap.map_smul]

end ChangeOfWeight.FiniteGenerationSubExt
end
section

namespace ChangeOfWeight.AnnihilatorFinitenessBase
open CompatibleFamilyCombination AnnihilatorRelations
variable {A : Type} [CommRing A] {B : Type} [CommRing B] (σ : A →+* B)
  {J : Type} [Fintype J] {V : J → ℕ → Type} [∀ j l, AddCommGroup (V j l)] [∀ j l, Module B (V j l)]
  (t : ∀ j l, V j (l + 1) →ₗ[B] V j l)

theorem annFin1 [IsNoetherianRing A] (r : J → ℕ) (g : ∀ j, Fin (r j) → ∀ l, V j l)
    (hg : ∀ j i, Cmp (t j) (g j i))
    (hgy : ∀ j y, Cmp (t j) y → ∃ c : Fin (r j) → A, ∀ l, comb σ (g j) c l = y l) :
    ∃ (q : ℕ) (F : Fin q → B), (∀ f, KillsCompatibleFamilies t f ↔ ∀ j i l, f • g j i l = 0) ∧
      ∀ f : B, ∃ a : Fin q → A, KillsCompatibleFamilies t (f - ∑ e, σ (a e) * F e) := by
  have key : ∀ f, KillsCompatibleFamilies t f ↔ ∀ j i l, f • g j i l = 0 := fun f =>
    ⟨fun h j i l => h j _ (hg j i) l, fun h j y hy l => by
      obtain ⟨c, hc⟩ := hgy j y hy
      rw [← hc l, smul_comb]
      exact Finset.sum_eq_zero fun i _ => by rw [h j i l, smul_zero]⟩
  have hQ : ∀ f : B, ∃ c ∈ actionCoeffSubmodule σ r g, ∀ j i l, f • g j i l = comb σ (g j) (c j i) l := by
    intro f
    choose c hc using fun j i => hgy j _ (cmp_smul (t j) (g j i) (hg j i) f)
    exact ⟨c, ⟨f, fun j i l => (hc j i l).symm⟩, fun j i l => (hc j i l).symm⟩
  obtain ⟨q, s, hs⟩ := Submodule.fg_iff_exists_fin_generating_family.1
    (IsNoetherian.noetherian (actionCoeffSubmodule σ r g))
  have hsQ : ∀ e, s e ∈ actionCoeffSubmodule σ r g := fun e => by rw [← hs]; exact Submodule.subset_span ⟨e, rfl⟩
  choose F hF using hsQ
  refine ⟨q, F, key, fun f => ?_⟩
  obtain ⟨c, hc, hfc⟩ := hQ f
  rw [← hs, Submodule.mem_span_range_iff_exists_fun] at hc
  obtain ⟨a, ha⟩ := hc
  refine ⟨a, (key _).2 fun j i l => ?_⟩
  rw [sub_smul, sum_smul', hfc, ← ha]
  simp only [hF]
  have : (∑ e, a e • s e) j i = ∑ e, a e • s e j i := by simp [Finset.sum_apply]
  rw [this, comb_sum, sub_self]

end ChangeOfWeight.AnnihilatorFinitenessBase
end
section

namespace ChangeOfWeight.AnnihilatorFinitenessDescent
open CompatibleFamilyCombination AnnihilatorRelations
variable {A : Type} [CommRing A] {B : Type} [CommRing B] (σ : A →+* B)
  {J : Type} [Fintype J] {V : J → ℕ → Type} [∀ j l, AddCommGroup (V j l)] [∀ j l, Module B (V j l)]
  (t : ∀ j l, V j (l + 1) →ₗ[B] V j l)

def tW (r : J → ℕ) (l : ℕ) : (∀ j, Fin (r j) → V j (l + 1)) →ₗ[B] (∀ j, Fin (r j) → V j l) where
  toFun w j i := t j l (w j i)
  map_add' x y := by funext j i; simp
  map_smul' c x := by funext j i; simp

theorem down {W : ℕ → Type} [∀ l, AddCommGroup (W l)] [∀ l, Module B (W l)]
    (s : ∀ l, W (l + 1) →ₗ[B] W l) (y : ∀ l, W l) (hy : Cmp s y) (l : ℕ) :
    ∀ d, y (l + d) = 0 → y l = 0
  | 0, h => h
  | d + 1, h => down s y hy l d (by rw [← hy (l + d)]; exact (congrArg (s (l + d)) h).trans (map_zero _))

theorem annFin2 (m : Ideal A) [IsAdicComplete m A] (hfinA : ∀ l, Finite (A ⧸ m ^ l))
    (hkill : ∀ j l, ∀ a ∈ m ^ l, ∀ v : V j l, σ a • v = 0) (r : J → ℕ) (g : ∀ j, Fin (r j) → ∀ l, V j l)
    (hg : ∀ j i, Cmp (t j) (g j i)) (key : ∀ f, KillsCompatibleFamilies t f ↔ ∀ j i l, f • g j i l = 0) (q : ℕ)
    (F : Fin q → B) (hF1 : ∀ f : B, ∃ a : Fin q → A, KillsCompatibleFamilies t (f - ∑ e, σ (a e) * F e)) (k : ℕ) :
    ∃ l0, ∀ f : B, (∀ j (v : V j l0), f • v = 0) →
      ∃ a : Fin q → A, (∀ e, a e ∈ m ^ k) ∧ KillsCompatibleFamilies t (f - ∑ e, σ (a e) * F e) := by
  classical
  let ψ : Fin q → ∀ l, (∀ j, Fin (r j) → V j l) := fun e l j i => F e • g j i l
  have hψ : ∀ e, Cmp (tW t r) (ψ e) := fun e l => by
    funext j i
    change t j l (F e • g j i (l + 1)) = F e • g j i l
    rw [LinearMap.map_smul, hg j i l]
  have hkW : ∀ l, ∀ a ∈ m ^ l, ∀ w : (∀ j, Fin (r j) → V j l), σ a • w = 0 := fun l a ha w => by
    funext j i; exact hkill j l a ha (w j i)
  have combψ : ∀ a l j i, comb σ ψ a l j i = (∑ e, σ (a e) * F e) • g j i l := fun a l j i => by
    rw [sum_smul']; simp only [comb, Finset.sum_apply, Pi.smul_apply, ψ]
  let Jξ : (Fin q → A ⧸ m ^ k) → Set (Fin q → A) := fun ξ => {a | ∀ e, Ideal.Quotient.mk _ (a e) = ξ e}
  have hJ : ∀ ξ c c', (∀ e, c e - c' e ∈ m ^ k) → c ∈ Jξ ξ → c' ∈ Jξ ξ := fun ξ c c' h hc e => by
    rw [← hc e]; exact (Ideal.Quotient.eq.2 (h e)).symm
  have hbad : ∀ ξ, (∃ a ∈ Jξ ξ, ∀ l, comb σ ψ a l = 0) ∨ ∃ l, ∀ a ∈ Jξ ξ, comb σ ψ a l ≠ 0 := by
    intro ξ
    by_contra hc
    push Not at hc
    obtain ⟨h1, h2⟩ := hc
    obtain ⟨a, ha, h⟩ := closeC σ m hfinA (tW t r) hkW ψ hψ 0 (fun l => map_zero _) (Jξ ξ) k (hJ ξ) h2
    obtain ⟨l', hl'⟩ := h1 a ha
    exact hl' (h l')
  let L : (Fin q → A ⧸ m ^ k) → ℕ := fun ξ =>
    if h : ∃ l, ∀ a ∈ Jξ ξ, comb σ ψ a l ≠ 0 then Classical.choose h else 0
  have := hfinA k
  obtain ⟨N, hN⟩ := (Set.finite_range L).bddAbove
  refine ⟨N, fun f hf => ?_⟩
  obtain ⟨a0, ha0⟩ := hF1 f
  have e0 : ∀ l j i, comb σ ψ a0 l j i = f • g j i l := fun l j i => by
    rw [combψ]
    have := (key _).1 ha0 j i l
    rwa [sub_smul, sub_eq_zero, eq_comm] at this
  have hN0 : comb σ ψ a0 N = 0 := by funext j i; rw [e0]; exact hf j _
  let ξ : Fin q → A ⧸ m ^ k := fun e => Ideal.Quotient.mk _ (a0 e)
  rcases hbad ξ with ⟨a1, ha1, h1⟩ | hb
  · refine ⟨fun e => a0 e - a1 e, fun e => Ideal.Quotient.eq.1 (ha1 e).symm, (key _).2 fun j i l => ?_⟩
    have e1 : ∑ e, σ (a0 e - a1 e) * F e = ∑ e, σ (a0 e) * F e - ∑ e, σ (a1 e) * F e := by
      simp only [map_sub, sub_mul, Finset.sum_sub_distrib]
    have e2 := (key _).1 ha0 j i l
    have e3 := congrFun (congrFun (h1 l) j) i
    rw [combψ] at e3
    rw [e1, sub_sub_eq_add_sub, add_sub_right_comm, add_smul, e2, zero_add]
    exact e3
  · have hL : L ξ = Classical.choose hb := dif_pos hb
    have hs := Classical.choose_spec hb a0 (fun e => rfl)
    rw [← hL] at hs
    obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le (hN ⟨ξ, rfl⟩)
    exact absurd (down (tW t r) _ (comb_cmp σ (tW t r) ψ hψ a0) (L ξ) d (hd ▸ hN0)) hs

end ChangeOfWeight.AnnihilatorFinitenessDescent
end
