import Mathlib.Algebra.BigOperators.Group.Multiset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Multiset
import Mathlib.Order.Monotone.Basic
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.RingTheory.Nilpotent.Exp
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Gln.Reciprocity.RegularWeight.LinearAlgebra.JordanTypes.NilpotentConjugacy
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.RankTwoBlocks.Statements
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.SymmetricPowerProducts.SeparableCharacteristicPolynomial
import Gln.Functoriality.SmallRank.PadicHodgeTheory.AdmissibleRepresentations.HodgeTateWeights
import Gln.Functoriality.SmallRank.PadicHodgeTheory.PotentialDiagonalisability.DworkArgument
import Gln.Functoriality.SmallRank.PadicHodgeTheory.AdmissibleRepresentations.UnramifiedCrystalline
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.SymmetricPowerProducts.ProductMatrix
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.RankTwoBlocks.WeightMultisets
import Gln.Reciprocity.RegularWeight.LinearAlgebra.Matrices.RankTwoIdentities
section

namespace DeRhamReciprocity.F.JordanTypeCounts

def fty (β : Multiset ℕ) (i : ℕ) : ℕ := (β.map fun b => b - i).sum

theorem fty_eq_succ_add_countP (β : Multiset ℕ) (i : ℕ) :
    fty β i = fty β (i + 1) + β.countP (fun b => i < b) := by
  unfold fty
  induction β using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    rw [Multiset.map_cons, Multiset.map_cons, Multiset.sum_cons, Multiset.sum_cons,
      Multiset.countP_cons, ih]
    split_ifs with h <;> omega

theorem countP_succ (β : Multiset ℕ) (k : ℕ) :
    β.countP (fun b => k < b) = β.countP (fun b => k + 1 < b) + β.count (k + 1) := by
  induction β using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    rw [Multiset.countP_cons, Multiset.countP_cons, Multiset.count_cons, ih]
    split_ifs <;> omega

theorem countP_eq (β β' : Multiset ℕ) (h : ∀ i, fty β i = fty β' i) (i : ℕ) :
    β.countP (fun b => i < b) = β'.countP (fun b => i < b) := by
  have h1 := fty_eq_succ_add_countP β i
  have h2 := fty_eq_succ_add_countP β' i
  rw [h i, h (i + 1)] at h1
  omega

theorem eq_of_fty_eq (β β' : Multiset ℕ) (h0 : 0 ∉ β) (h0' : 0 ∉ β') (h : ∀ i, fty β i = fty β' i) :
    β = β' := by
  refine Multiset.ext.mpr fun a => ?_
  rcases a with _ | k
  · rw [Multiset.count_eq_zero.mpr h0, Multiset.count_eq_zero.mpr h0']
  · have h1 := countP_succ β k
    have h2 := countP_succ β' k
    rw [countP_eq β β' h k, countP_eq β β' h (k + 1)] at h1
    omega

end DeRhamReciprocity.F.JordanTypeCounts
end
section

namespace DeRhamReciprocity.F.JordanTypeConstruction
open DeRhamReciprocity.F.JordanTypeCounts

def jordanTypeOfBlockCounts (d : ℕ → ℕ) : ℕ → Multiset ℕ
  | 0 => 0
  | n + 1 => jordanTypeOfBlockCounts d n + Multiset.replicate (d n - d (n + 1)) (n + 1)

theorem countP_rep (j a : ℕ) : ∀ c : ℕ,
    (Multiset.replicate c a).countP (fun b => j < b) = if j < a then c else 0 := by
  intro c
  induction c with
  | zero => simp
  | succ c ih =>
    rw [Multiset.replicate_succ, Multiset.countP_cons, ih]
    split_ifs <;> omega

theorem mem_jordanTypeOfBlockCounts (d : ℕ → ℕ) (n : ℕ) : ∀ b ∈ jordanTypeOfBlockCounts d n, 1 ≤ b ∧ b ≤ n := by
  induction n with
  | zero => simp [jordanTypeOfBlockCounts]
  | succ n ih =>
    intro b hb
    rw [jordanTypeOfBlockCounts, Multiset.mem_add] at hb
    rcases hb with hb | hb
    · have := ih b hb; omega
    · rw [(Multiset.eq_of_mem_replicate hb)]; omega

theorem countP_jordanTypeOfBlockCounts (d : ℕ → ℕ) (hd : Antitone d) (j : ℕ) :
    ∀ n, (jordanTypeOfBlockCounts d n).countP (fun b => j < b) = d (min j n) - d n := by
  intro n
  induction n with
  | zero => simp [jordanTypeOfBlockCounts]
  | succ n ih =>
    rw [jordanTypeOfBlockCounts, Multiset.countP_add, ih, countP_rep]
    have e1 : d (n + 1) ≤ d n := hd (Nat.le_succ n)
    by_cases hj : j ≤ n
    · have e2 : d n ≤ d j := hd hj
      rw [min_eq_left hj, min_eq_left (Nat.le_succ_of_le hj), if_pos (by omega)]
      omega
    · rw [min_eq_right (by omega), min_eq_right (by omega), if_neg (by omega)]
      omega

theorem of_ranks (r : ℕ → ℕ) (n : ℕ) (h1 : ∀ i, r (i + 1) ≤ r i)
    (h2 : ∀ i, r (i + 1) - r (i + 2) ≤ r i - r (i + 1)) (h3 : r n = 0) :
    ∃ β : Multiset ℕ, 0 ∉ β ∧ ∀ i, fty β i = r i := by
  let d : ℕ → ℕ := fun i => r i - r (i + 1)
  have hd : Antitone d := antitone_nat_of_succ_le fun i => h2 i
  have hr : ∀ t, r (n + t) = 0 := by
    intro t
    induction t with
    | zero => exact h3
    | succ t ih => have := h1 (n + t); rw [← add_assoc]; omega
  have hdn : d n = 0 := by
    show r n - r (n + 1) = 0
    rw [h3]; omega
  refine ⟨jordanTypeOfBlockCounts d n, fun h => by have := mem_jordanTypeOfBlockCounts d n 0 h; omega, ?_⟩
  have norms_le_uniformBound : ∀ i, n ≤ i → fty (jordanTypeOfBlockCounts d n) i = 0 := by
    intro i hi
    unfold fty
    refine Multiset.sum_eq_zero fun x hx => ?_
    obtain ⟨b, hb, rfl⟩ := Multiset.mem_map.mp hx
    have := mem_jordanTypeOfBlockCounts d n b hb
    omega
  have hdown : ∀ t, fty (jordanTypeOfBlockCounts d n) (n - t) = r (n - t) := by
    intro t
    induction t with
    | zero => rw [Nat.sub_zero, norms_le_uniformBound n le_rfl, h3]
    | succ t ih =>
      by_cases ht : n ≤ t
      · rwa [show n - (t + 1) = n - t by omega]
      · have e := fty_eq_succ_add_countP (jordanTypeOfBlockCounts d n) (n - (t + 1))
        rw [countP_jordanTypeOfBlockCounts d hd, show n - (t + 1) + 1 = n - t by omega, ih,
          min_eq_left (by omega), hdn] at e
        have := h1 (n - (t + 1))
        rw [show n - (t + 1) + 1 = n - t by omega] at this
        show fty (jordanTypeOfBlockCounts d n) (n - (t + 1)) = r (n - (t + 1))
        rw [e]
        show r (n - t) + (r (n - (t + 1)) - r (n - (t + 1) + 1) - 0) = r (n - (t + 1))
        rw [show n - (t + 1) + 1 = n - t by omega]
        omega
  intro i
  by_cases hi : n ≤ i
  · rw [norms_le_uniformBound i hi]
    obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le hi
    exact (hr t).symm
  · have := hdown (n - i)
    rwa [show n - (n - i) = i by omega] at this

end DeRhamReciprocity.F.JordanTypeConstruction
end
section

namespace DeRhamReciprocity.F.NilpotentRankConvexity
open Module LinearMap DeRhamReciprocity.F.JordanTypeCounts DeRhamReciprocity.F.JordanTypeConstruction

variable {K V : Type} [Field K] [AddCommGroup V] [Module K V] [FiniteDimensional K V]

def kerOn (f : V →ₗ[K] V) (W : Submodule K V) : Submodule K V :=
  (ker (f.domRestrict W)).map W.subtype

theorem finrank_split (f : V →ₗ[K] V) (W : Submodule K V) :
    finrank K W = finrank K (W.map f) + finrank K (kerOn f W) := by
  have h := finrank_range_add_finrank_ker (f.domRestrict W)
  have hr : range (f.domRestrict W) = W.map f := by
    rw [LinearMap.domRestrict, LinearMap.range_comp, Submodule.range_subtype]
  rw [hr] at h
  rw [kerOn, Submodule.finrank_map_subtype_eq]
  omega

omit [FiniteDimensional K V] in
theorem kerOn_mono (f : V →ₗ[K] V) {W W' : Submodule K V} (h : W' ≤ W) : kerOn f W' ≤ kerOn f W := by
  intro x hx
  obtain ⟨y, hy, rfl⟩ := Submodule.mem_map.mp hx
  refine Submodule.mem_map.mpr ⟨⟨y.1, h y.2⟩, ?_, rfl⟩
  rw [LinearMap.mem_ker] at hy ⊢
  simpa using hy

variable {m : ℕ} (X : Matrix (Fin m) (Fin m) K)

theorem range_succ (i : ℕ) :
    range (X ^ (i + 1)).mulVecLin = (range (X ^ i).mulVecLin).map X.mulVecLin := by
  rw [pow_succ', Matrix.mulVecLin_mul, LinearMap.range_comp]

theorem rank_succ_le (i : ℕ) : (X ^ (i + 1)).rank ≤ (X ^ i).rank := by
  rw [pow_succ']; exact Matrix.rank_mul_le_right _ _

theorem rank_concave_add (i : ℕ) :
    (X ^ (i + 1)).rank + (X ^ (i + 1)).rank ≤ (X ^ i).rank + (X ^ (i + 1 + 1)).rank := by
  have h1 := finrank_split X.mulVecLin (range (X ^ i).mulVecLin)
  have h2 := finrank_split X.mulVecLin (range (X ^ (i + 1)).mulVecLin)
  rw [← range_succ] at h1 h2
  have hle : range (X ^ (i + 1)).mulVecLin ≤ range (X ^ i).mulVecLin := by
    rw [pow_succ, Matrix.mulVecLin_mul]
    exact LinearMap.range_comp_le_range _ _
  have h3 := Submodule.finrank_mono (kerOn_mono X.mulVecLin hle)
  unfold Matrix.rank
  omega

theorem rank_concave (i : ℕ) :
    (X ^ (i + 1)).rank - (X ^ (i + 2)).rank ≤ (X ^ i).rank - (X ^ (i + 1)).rank := by
  have h1 := rank_concave_add X i
  have h2 := rank_succ_le X i
  have h3 := rank_succ_le X (i + 1)
  generalize (X ^ (i + 1)).rank = b at *
  generalize (X ^ i).rank = a at *
  generalize (X ^ (i + 1 + 1)).rank = c at *
  omega

theorem nil_type (hX : IsNilpotent X) :
    ∃ β : Multiset ℕ, 0 ∉ β ∧ β.sum = m ∧ ∀ i : ℕ, (X ^ i).rank = (β.map fun b => b - i).sum := by
  obtain ⟨n, hn⟩ := hX
  obtain ⟨β, h0, hβ⟩ := of_ranks (fun i => (X ^ i).rank) n (rank_succ_le X) (rank_concave X)
    (by simp only [hn, Matrix.rank_zero])
  refine ⟨β, h0, ?_, fun i => (hβ i).symm⟩
  have := hβ 0
  simp only [fty, Nat.sub_zero, Multiset.map_id', pow_zero, Matrix.rank_one, Fintype.card_fin] at this
  exact this

end DeRhamReciprocity.F.NilpotentRankConvexity
end
section

namespace DeRhamReciprocity.F.NilpotentExponentialRank
open Finset

variable {A : Type} [Ring A] [Algebra ℚ A]

theorem comm_sum (a : A) (c : ℕ → ℚ) (n : ℕ) : Commute a (∑ i ∈ range n, c i • a ^ i) :=
  Commute.sum_right _ _ _ fun i _ => ((Commute.refl a).pow_right i).smul_right (c i)

theorem peel (a : A) (c : ℕ → ℚ) (n : ℕ) :
    ∑ i ∈ range (n + 1), c i • a ^ i = c 0 • (1 : A) + a * ∑ i ∈ range n, c (i + 1) • a ^ i := by
  rw [sum_range_succ', add_comm, pow_zero, mul_sum]
  congr 1
  refine sum_congr rfl fun i _ => ?_
  rw [mul_smul_comm, pow_succ']

theorem exp_sub_one {a : A} (ha : IsNilpotent a) :
    ∃ u : A, IsUnit u ∧ Commute a u ∧ IsNilpotent.exp a - 1 = a * u := by
  obtain ⟨k, hk⟩ := ha
  have hk2 : a ^ (k + 2) = 0 := pow_eq_zero_of_le (by omega) hk
  let c : ℕ → ℚ := fun i => ((i.factorial : ℚ))⁻¹
  let v : A := ∑ i ∈ range (k + 1), c (i + 1) • a ^ i
  let w : A := ∑ i ∈ range k, c (i + 1 + 1) • a ^ i
  refine ⟨v, ?_, comm_sum a _ _, ?_⟩
  · have hv : v = c 1 • (1 : A) + a * w := peel a (fun i => c (i + 1)) k
    have h1 : c 1 = 1 := by simp [c]
    rw [hv, h1, one_smul]
    exact (Commute.isNilpotent_mul_right (comm_sum a _ _) ⟨k, hk⟩).isUnit_one_add
  · rw [IsNilpotent.exp_eq_sum hk2, show k + 2 = (k + 1) + 1 from rfl, peel a c (k + 1)]
    have h0 : c 0 = 1 := by simp [c]
    rw [h0, one_smul, add_sub_cancel_left]

variable {F : Type} [Field F] [Algebra ℚ F] {m : ℕ}

theorem rank_exp (X : Matrix (Fin m) (Fin m) F) (c : F) (hX : IsNilpotent X) (hc : c ≠ 0) :
    IsNilpotent (c • X) ∧ ∀ i : ℕ, ((IsNilpotent.exp (c • X) - 1) ^ i).rank = (X ^ i).rank := by
  have hb : IsNilpotent (c • X) := by
    obtain ⟨k, hk⟩ := hX
    exact ⟨k, by rw [smul_pow, hk, smul_zero]⟩
  refine ⟨hb, fun i => ?_⟩
  obtain ⟨u, hu, hcu, he⟩ := exp_sub_one hb
  rw [he, hcu.mul_pow, smul_pow]
  have hdet : IsUnit (u ^ i).det := (Matrix.isUnit_iff_isUnit_det _).mp (hu.pow i)
  rw [Matrix.rank_mul_eq_left_of_isUnit_det _ _ hdet]
  exact Matrix.rank_smul_of_mem_nonZeroDivisors _ (mem_nonZeroDivisors_of_ne_zero (pow_ne_zero i hc))

end DeRhamReciprocity.F.NilpotentExponentialRank
end
section

namespace DeRhamReciprocity.F.JordanTypeRanks

theorem nilpotentHasJordanType_holds : NilpotentHasJordanType := fun _F _ _m X hX => DeRhamReciprocity.F.NilpotentRankConvexity.nil_type X hX

theorem expRk_holds : ExpRk := fun _p _ _m X c hX hc => DeRhamReciprocity.F.NilpotentExponentialRank.rank_exp X c hX hc

theorem jordanTypeUnique_holds : JordanTypeUnique := fun β β' h0 h0' h => DeRhamReciprocity.F.JordanTypeCounts.eq_of_fty_eq β β' h0 h0' h

end DeRhamReciprocity.F.JordanTypeRanks

end
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial

noncomputable section
namespace DeRhamReciprocity.F
open PolarisedDeformation hiding IsAttachedIntegerExponent hp hf Rg Known Out Res HasCongruentHeckePolynomials

namespace GaloisConjugateRep

theorem memGal {K : Fld} {g : G} : g ∈ Gal K ↔ ∀ x ∈ K, g x = x := by
  unfold CharactersWithLocalConditions.Gal; exact IntermediateField.mem_fixingSubgroup_iff _ _

theorem invApp (s : G) (x : Qb) : s⁻¹ (s x) = x := by
  rw [← AlgEquiv.mul_apply, inv_mul_cancel]; rfl

theorem appInv (s : G) (x : Qb) : s (s⁻¹ x) = x := by
  rw [← AlgEquiv.mul_apply, mul_inv_cancel]; rfl

theorem galSup {K N : Fld} {h : G} : h ∈ Gal (K ⊔ N) ↔ h ∈ Gal K ∧ h ∈ Gal N := by
  unfold CharactersWithLocalConditions.Gal; rw [IntermediateField.fixingSubgroup_sup]; exact Subgroup.mem_inf

theorem appMem {K : Fld} (t : G) (ht : ∀ g ∈ Gal K, t⁻¹ * g * t ∈ Gal K) {x : Qb} (hx : x ∈ K) : t x ∈ K := by
  have hK := InfiniteGalois.fixedField_fixingSubgroup K
  rw [← hK, IntermediateField.mem_fixedField_iff]
  intro g hg
  have h1 := memGal.1 (ht g hg) x hx
  have : g (t x) = t ((t⁻¹ * g * t) x) := by
    simp only [AlgEquiv.mul_apply, appInv]
  rw [this, h1]

theorem finMap (N : Fld) (t : G) (hN : FiniteDimensional ℚ N) :
    FiniteDimensional ℚ (N.map t.toAlgHom) :=
  LinearEquiv.finiteDimensional (IntermediateField.equivMap N t.toAlgHom).toLinearEquiv

theorem galMap {N : Fld} (t : G) {g : G} (hg : g ∈ Gal (N.map t.toAlgHom)) : t⁻¹ * g * t ∈ Gal N := by
  rw [memGal] at hg ⊢
  intro x hx
  have h1 := hg (t x) ((IntermediateField.mem_map N).2 ⟨x, hx, rfl⟩)
  simp only [AlgEquiv.mul_apply, h1, invApp]

theorem galMap' {N : Fld} (t : G) {g : G} (hg : g ∈ Gal N) : t * g * t⁻¹ ∈ Gal (N.map t.toAlgHom) := by
  rw [memGal] at hg ⊢
  intro y hy
  obtain ⟨x, hx, rfl⟩ := (IntermediateField.mem_map N).1 hy
  simp only [AlgEquiv.mul_apply]
  change t (g (t⁻¹ (t x))) = t x
  rw [invApp, hg x hx]

theorem tau_conj₂ {p : ℕ} [Fact p.Prime] (s h : G) (A : Rep 2 (Ol p)) : tau (cjR s A) (s * h * s⁻¹) = tau A h := by
  have e1 : s⁻¹ * (s * h * s⁻¹) * s = h := by group
  have e2 : s⁻¹ * (s * h * s⁻¹)⁻¹ * s = h⁻¹ := by group
  simp only [tau, gen, cjR, e1, e2]

end GaloisConjugateRep

open GaloisConjugateRep in
theorem cjL_holds : CjL := by
  intro p m _ K s A _ hs hA
  have hs' : ∀ g ∈ Gal K, s * g * s⁻¹ ∈ Gal K := fun g hg =>
    (hs (s * g * s⁻¹)).2 (by rw [show s⁻¹ * (s * g * s⁻¹) * s = g by group]; exact hg)
  have hs'' : ∀ g ∈ Gal K, s⁻¹ * g * s ∈ Gal K := fun g hg => (hs g).1 hg
  refine ⟨⟨fun a ha b hb => ?_, ?_⟩, ?_, ?_⟩
  · change A (s⁻¹ * (a * b) * s) = A (s⁻¹ * a * s) * A (s⁻¹ * b * s)
    rw [show s⁻¹ * (a * b) * s = (s⁻¹ * a * s) * (s⁻¹ * b * s) by group]
    exact hA.1 _ (hs'' a ha) _ (hs'' b hb)
  · change ContinuousOn ((fun g => ((gen A g : GL (Fin m) (Ql p)) : Matrix (Fin m) (Fin m) (Ql p))) ∘
      fun g => s⁻¹ * g * s) _
    exact hA.2.comp (by fun_prop : Continuous fun g : G => s⁻¹ * g * s).continuousOn
      (fun g hg => hs'' g hg)
  · rintro ⟨h2, N, hKN, hN, hAd, hSc⟩
    refine ⟨h2, N.map s.toAlgHom, ?_, finMap N s hN, ?_, ?_⟩
    · intro x hx
      refine (IntermediateField.mem_map N).2 ⟨s⁻¹ x, hKN (appMem s⁻¹ (by simpa using hs') hx), appInv s x⟩
    · intro W hW hinv
      refine hAd W hW (fun g hg X hX => ?_)
      have := hinv (s * g * s⁻¹) (galMap' s hg) X hX
      change ((gen A (s⁻¹ * (s * g * s⁻¹) * s) : GL (Fin m) (Ql p)) : Matrix (Fin m) (Fin m) (Ql p)) * X *
        ((gen A (s⁻¹ * (s * g * s⁻¹) * s))⁻¹ : GL (Fin m) (Ql p)) ∈ W at this
      rwa [show s⁻¹ * (s * g * s⁻¹) * s = g by group] at this
    · intro g hg
      exact hSc _ (galMap s hg)
  · intro A' _ _ A'' hS N hN
    obtain ⟨h, hh, h1, h2⟩ := hS (N.map s⁻¹.toAlgHom) (finMap N s⁻¹ hN)
    rw [galSup] at hh
    refine ⟨s * h * s⁻¹, galSup.2 ⟨hs' h hh.1, ?_⟩, ?_, ?_⟩
    · have := galMap s⁻¹ hh.2
      rwa [inv_inv] at this
    · rw [tau_conj₂]; exact h1
    · rw [tau_conj₂, tau_conj₂]; exact h2

end DeRhamReciprocity.F

end
end
section

open Polynomial

noncomputable section
namespace DeRhamReciprocity.F.SymPowerTensorMap
namespace SymmetricPowerHomogeneous

def homog {A : Type} [CommRing A] (n : ℕ) (P u v : A[X]) : A[X] :=
  ∑ i ∈ Finset.range (n + 1), C (P.coeff i) * u ^ (n - i) * v ^ i

theorem homog_lin {A : Type} [CommRing A] (n : ℕ) (a b : A) (P u v : A[X]) (hP : P.natDegree ≤ n) :
    homog (n + 1) ((C a + C b * X) * P) u v = (C a * u + C b * v) * homog n P u v := by
  have e1 : (C a + C b * X) * P = C a * P + C b * (X * P) := by ring
  have h0 : P.coeff (n + 1) = 0 := coeff_eq_zero_of_natDegree_lt (by omega)
  unfold homog
  rw [e1]
  simp only [coeff_add, coeff_C_mul, map_add, map_mul, add_mul, Finset.sum_add_distrib]
  rw [Finset.mul_sum, Finset.mul_sum]
  refine congrArg₂ (· + ·) ?_ ?_
  · rw [Finset.sum_range_succ, h0]
    simp only [map_zero, mul_zero, zero_mul, add_zero]
    refine Finset.sum_congr rfl fun i hi => ?_
    have hi' : i ≤ n := by simpa [Finset.mem_range, Nat.lt_succ_iff] using hi
    rw [show n + 1 - i = (n - i) + 1 by omega, pow_succ]
    ring
  · rw [Finset.sum_range_succ']
    simp only [coeff_X_mul_zero, coeff_X_mul, mul_zero, map_zero, zero_mul, add_zero]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [show n + 1 - (i + 1) = n - i by omega, pow_succ]
    ring

theorem natDegree_lin_le {A : Type} [CommRing A] (a b : A) : (C a + C b * X : A[X]).natDegree ≤ 1 := by
  compute_degree

theorem natDegree_linear_pow_le {A : Type} [CommRing A] (a b : A) (m : ℕ) :
    ((C a + C b * X : A[X]) ^ m).natDegree ≤ m :=
  natDegree_pow_le.trans (by simpa using Nat.mul_le_mul_left m (natDegree_lin_le a b))

theorem homog_pow {A : Type} [CommRing A] (a b : A) (u v : A[X]) :
    ∀ (m n : ℕ) (Q : A[X]), Q.natDegree ≤ n →
      homog (m + n) ((C a + C b * X) ^ m * Q) u v = (C a * u + C b * v) ^ m * homog n Q u v := by
  intro m
  induction m with
  | zero => intro n Q _; simp
  | succ m ih =>
    intro n Q hQ
    have hd : ((C a + C b * X) ^ m * Q).natDegree ≤ m + n :=
      natDegree_mul_le.trans (add_le_add (natDegree_linear_pow_le a b m) hQ)
    rw [show m + 1 + n = (m + n) + 1 by omega,
      show (C a + C b * X) ^ (m + 1) * Q = (C a + C b * X) * ((C a + C b * X) ^ m * Q) by ring,
      homog_lin _ _ _ _ _ _ hd, ih n Q hQ]
    ring

theorem homog_pow_one {A : Type} [CommRing A] (a b : A) (u v : A[X]) (m : ℕ) :
    homog m ((C a + C b * X) ^ m) u v = (C a * u + C b * v) ^ m := by
  have h := homog_pow a b u v m 0 1 (by simp)
  have h0 : homog 0 (1 : A[X]) u v = 1 := by simp [homog]
  rw [h0, mul_one, mul_one, add_zero] at h
  exact h

theorem col_eq {A : Type} [CommRing A] (k : ℕ) (x y : Matrix (Fin 2) (Fin 2) A) (j : ℕ) (hj : j ≤ k) :
    (C ((x * y) 0 0) + C ((x * y) 1 0) * X) ^ (k - j) * (C ((x * y) 0 1) + C ((x * y) 1 1) * X) ^ j =
      homog k ((C (y 0 0) + C (y 1 0) * X) ^ (k - j) * (C (y 0 1) + C (y 1 1) * X) ^ j)
        (C (x 0 0) + C (x 1 0) * X) (C (x 0 1) + C (x 1 1) * X) := by
  have hx : ∀ c : Fin 2, C ((x * y) 0 c) + C ((x * y) 1 c) * X =
      C (y 0 c) * (C (x 0 0) + C (x 1 0) * X) + C (y 1 c) * (C (x 0 1) + C (x 1 1) * X) := by
    intro c
    simp only [Matrix.mul_apply, Fin.sum_univ_two, map_add, map_mul]
    ring
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hj
  rw [Nat.add_sub_cancel_left, hx 0, hx 1, add_comm j m,
    homog_pow _ _ _ _ m j _ (natDegree_linear_pow_le _ _ j), homog_pow_one]

end SymmetricPowerHomogeneous

open SymmetricPowerHomogeneous in
theorem symMul_holds : SymMul := by
  intro A _ k x y
  refine Matrix.ext fun i j => ?_
  rw [Matrix.mul_apply]
  simp only [symMat]
  rw [col_eq k x y j.val (by omega), homog, finsetSum_coeff, ← Fin.sum_univ_eq_sum_range]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [mul_assoc, coeff_C_mul, mul_comm]

end DeRhamReciprocity.F.SymPowerTensorMap

end
end
section

namespace DeRhamReciprocity.F
theorem symA_holds : SymmetricPowerBlockAlgebra :=
  symPowerProperties_of_components SymPowerTensorMap.symMul_holds SymPowerTensorMap.symSpan1_holds SymPowerTensorMap.symSep_holds
end DeRhamReciprocity.F
end
section

open scoped Matrix

noncomputable section
namespace DeRhamReciprocity.F.BlockSumRelation
open PadicHodge
variable {p : ℕ} [Fact p.Prime]

def blockDiagFin {R : Type} [CommRing R] {a b : ℕ} (A : Matrix (Fin a) (Fin a) R) (D : Matrix (Fin b) (Fin b) R) :
    Matrix (Fin (a + b)) (Fin (a + b)) R :=
  Matrix.reindex finSumFinEquiv finSumFinEquiv (Matrix.fromBlocks A 0 0 D)

theorem blockDiagFin_mul {R : Type} [CommRing R] {a b : ℕ} (A A' : Matrix (Fin a) (Fin a) R)
    (D D' : Matrix (Fin b) (Fin b) R) : blockDiagFin A D * blockDiagFin A' D' = blockDiagFin (A * A') (D * D') := by
  simp [blockDiagFin, Matrix.fromBlocks_multiply]

theorem blockDiagFin_one {R : Type} [CommRing R] {a b : ℕ} :
    blockDiagFin (1 : Matrix (Fin a) (Fin a) R) (1 : Matrix (Fin b) (Fin b) R) = 1 := by
  simp [blockDiagFin, Matrix.fromBlocks_one]

def localBlockSum {a b : ℕ} (ρ₁ : LRep p a) (ρ₂ : LRep p b) : LRep p (a + b) := fun g =>
  ⟨blockDiagFin (ρ₁ g).val (ρ₂ g).val, blockDiagFin (ρ₁ g)⁻¹.val (ρ₂ g)⁻¹.val,
    by rw [blockDiagFin_mul, Units.mul_inv, Units.mul_inv, blockDiagFin_one],
    by rw [blockDiagFin_mul, Units.inv_mul, Units.inv_mul, blockDiagFin_one]⟩

theorem blockSum_val {a b : ℕ} (ρ₁ : LRep p a) (ρ₂ : LRep p b) (g : Γ p) :
    (localBlockSum ρ₁ ρ₂ g).val = blockDiagFin (ρ₁ g).val (ρ₂ g).val := rfl

variable (p)
def IntegralRepNearOneOnOpenSubgroup : Prop := ∀ (n : ℕ) (H : Subgroup (Γ p)) (ρ : LRep p n), IsRepL H ρ → IsIntegralRepOn H ρ →
  ∀ ε : ℝ, 0 < ε → ∃ U : Subgroup (Γ p), IsOpen (U : Set (Γ p)) ∧ U ≤ H ∧
    ∀ g ∈ U, ∀ i j, ‖((ρ g).val - 1) i j‖ ≤ ε
def ConjIntP : Prop := ∀ (n : ℕ) (H : Subgroup (Γ p)) (ρ : LRep p n) (X : GL (Fin n) (Qp p)),
  IsRepL H ρ → IsIntegralRepOn H ρ → ∃ U : Subgroup (Γ p), IsOpen (U : Set (Γ p)) ∧ U ≤ H ∧
    IsIntegralRepOn U (fun g => X * ρ g * X⁻¹)
def SumLawP : Prop := ∀ (a b : ℕ) (H : Subgroup (Γ p)) (ρ₁ : LRep p a) (ρ₂ : LRep p b),
  (Crys H ρ₁ → Crys H ρ₂ → Crys H (localBlockSum ρ₁ ρ₂)) ∧ (IsIntegralRepOn H ρ₁ → IsIntegralRepOn H ρ₂ → IsIntegralRepOn H (localBlockSum ρ₁ ρ₂)) ∧
  (DeR H ρ₁ → DeR H ρ₂ → ∀ γ M M', HasHT H ρ₁ γ M → HasHT H ρ₂ γ M' → HasHT H (localBlockSum ρ₁ ρ₂) γ (M + M'))
def RelSumP : Prop := ∀ (a b : ℕ) (H : Subgroup (Γ p)) (ρ₁ ρ₁' : LRep p a) (ρ₂ : LRep p b),
  Crys H ρ₂ → IsIntegralRepOn H ρ₂ → Rel ρ₁ ρ₁' → Rel (localBlockSum ρ₁ ρ₂) (localBlockSum ρ₁' ρ₂) ∧ Rel (localBlockSum ρ₂ ρ₁) (localBlockSum ρ₂ ρ₁')
def HodgeTateWeightsAlongRel : Prop := ∀ (n : ℕ) (ρ σ : LRep p n) (M : Γ p → Multiset ℤ), Rel ρ σ →
  (∃ H, Crys H ρ ∧ ∀ γ, HasHT H ρ γ (M γ)) → ∃ H, Crys H σ ∧ ∀ γ, HasHT H σ γ (M γ)
def WeightsOfCrystallineCharacterSum : Prop := ∀ (n : ℕ) (H : Subgroup (Γ p)) (χ : Fin n → Γ p → (Qp p)ˣ) (M : Γ p → Multiset ℤ),
  Crys H (dgL χ) → (∀ γ, HasHT H (dgL χ) γ (M γ)) →
  ∃ a : Γ p → Fin n → ℤ, PhiModuleTheory.P.Chr H χ a ∧ ∀ γ, Finset.univ.val.map (a γ) = M γ
variable {p}
def OppositeClustersTrivialBreaks : Prop := ∀ (N : ℕ) (a : Γ p → Fin N → ℤ) (I : Finset (Fin N)) (γ₁ γ₂ : Γ p), I.Nonempty → Iᶜ.Nonempty →
  (∀ i ∈ I, ∀ j ∉ I, a γ₁ i < a γ₁ j ∧ a γ₂ j < a γ₂ i) → ∀ k, PhiModuleTheory.P.Brk a k ↔ k = 0 ∨ k = N
def ChrMonoP : Prop := ∀ (n : ℕ) (H H' : Subgroup (Γ p)) (χ : Fin n → Γ p → (Qp p)ˣ) (a : Γ p → Fin n → ℤ),
  IsOpen (H' : Set (Γ p)) → H' ≤ H → PhiModuleTheory.P.Chr H χ a → PhiModuleTheory.P.Chr H' χ a
end DeRhamReciprocity.F.BlockSumRelation
end
end
section

noncomputable section
namespace DeRhamReciprocity.F.HodgeTateRestriction
open PadicHodge DeRhamReciprocity.F.BlockSumRelation
variable {p : ℕ} [Fact p.Prime]

theorem isHodgeTateLocal_of_crystalline₃ (hL : T.HodgeTateDeRhamProperties p) {n : ℕ} {H : Subgroup (Γ p)} {ρ : LRep p n} (c : Crys H ρ) : IsHodgeTateLocal H ρ :=
  hL.hodgeTateOfDeRham _ _ _ (hL.cris_dR _ _ _ c)

theorem crys_hasHT_iff_of_conj_restrict (hL : T.HodgeTateDeRhamProperties p) {n : ℕ} {H H' : Subgroup (Γ p)} {ρ ρ' : LRep p n} (c : Crys H ρ)
    (o : IsOpen (H' : Set (Γ p))) (le : H' ≤ H) {X : GL (Fin n) (Qp p)}
    (e : ∀ g ∈ H', ρ' g = X * ρ g * X⁻¹) : Crys H' ρ' ∧ ∀ γ M, HasHT H ρ γ M ↔ HasHT H' ρ' γ M :=
  have r := local_properties_restrict_iso hL o le e
  ⟨r.1 c, (r.2.2.2.1 (isHodgeTateLocal_of_crystalline₃ hL c)).2⟩

theorem crys_hasHT_iff_of_restrict (hL : T.HodgeTateDeRhamProperties p) {n : ℕ} {H H' : Subgroup (Γ p)} {ρ : LRep p n} (c : Crys H ρ)
    (o : IsOpen (H' : Set (Γ p))) (le : H' ≤ H) : Crys H' ρ ∧ ∀ γ M, HasHT H ρ γ M ↔ HasHT H' ρ γ M :=
  crys_hasHT_iff_of_conj_restrict hL c o le (X := 1) fun g _ => by simp

theorem chrMono (hL : T.HodgeTateDeRhamProperties p) : ChrMonoP (p := p) := by
  intro n H H' χ a ho le h l
  have r := crys_hasHT_iff_of_restrict hL (h l).1 ho le
  exact ⟨r.1, fun γ => (r.2 γ _).1 ((h l).2 γ)⟩

theorem htRel (hL : T.HodgeTateDeRhamProperties p) : HodgeTateWeightsAlongRel p := by
  intro n ρ σ M hr
  induction hr with
  | refl => exact id
  | tail _ hs ih =>
    intro h0
    obtain ⟨H, c, w⟩ := ih h0
    rcases hs with ⟨K, X, c1, -, -, e⟩ | ⟨K, X, 𝒜, r, M', x, y, -, -, -, -, -, h6, h7, h8⟩
    · have o : IsOpen ((H ⊓ K : Subgroup (Γ p)) : Set (Γ p)) := c.1.1.inter c1.1.1
      have ra := crys_hasHT_iff_of_restrict hL c o inf_le_left
      have rk := crys_hasHT_iff_of_restrict hL c1 o inf_le_right
      have rb := crys_hasHT_iff_of_conj_restrict hL c1 o inf_le_right fun g hg => e g hg.2
      refine ⟨H ⊓ K, rb.1, fun γ => (rb.2 γ _).1 ((rk.2 γ _).2 ((ra.2 γ _).1 (w γ)))⟩
    · subst h7 h8
      have o : IsOpen ((H ⊓ K : Subgroup (Γ p)) : Set (Γ p)) := c.1.1.inter (h6 x).1.1.1
      have ra := crys_hasHT_iff_of_restrict hL c o inf_le_left
      have rk := crys_hasHT_iff_of_restrict hL (h6 x).1 o inf_le_right
      refine ⟨K, (h6 y).1, fun γ => ?_⟩
      have : M γ = M' γ := ((ra.2 γ _).1 (w γ)).uniq ((rk.2 γ _).1 ((h6 x).2.2 γ))
      rw [this]; exact (h6 y).2.2 γ

theorem weightsOfCrystallineCharacterSum_of (hL : T.HodgeTateDeRhamProperties p) : WeightsOfCrystallineCharacterSum p := by
  intro n H χ M c w
  have o := c.1.1
  have d := (hL.diag n H χ o).1.1 c
  have ex : ∀ γ l, ∃ x, HasHT H (dgL fun _ : Fin 1 => χ l) γ {x} := fun γ l => by
    obtain ⟨M', hc, hM⟩ := (isHodgeTateLocal_of_crystalline₃ hL (d l)).2 γ
    obtain ⟨x, rfl⟩ := Multiset.card_eq_one.1 hc
    exact ⟨x, hM⟩
  choose a ha using ex
  refine ⟨a, fun l => ⟨d l, fun γ => ha γ l⟩, fun γ => ?_⟩
  exact ((hL.diag n H χ o).2.2 γ (a γ) fun l => ⟨isHodgeTateLocal_of_crystalline₃ hL (d l), ha γ l⟩).uniq (w γ)

theorem chr_eq (hL : T.HodgeTateDeRhamProperties p) {n n' : ℕ} {H H' : Subgroup (Γ p)} {χ : Fin n → Γ p → (Qp p)ˣ}
    {χ' : Fin n' → Γ p → (Qp p)ˣ} {a a'} (h : PhiModuleTheory.P.Chr H χ a) (h' : PhiModuleTheory.P.Chr H' χ' a') {l l'}
    (e : χ l = χ' l') (γ : Γ p) : a γ l = a' γ l' := by
  have o : IsOpen ((H ⊓ H' : Subgroup (Γ p)) : Set (Γ p)) := (h l).1.1.1.inter (h' l').1.1.1
  have r := crys_hasHT_iff_of_restrict hL (h l).1 o inf_le_left
  have r' := crys_hasHT_iff_of_restrict hL (h' l').1 o inf_le_right
  have v := (r'.2 γ _).1 ((h' l').2 γ)
  rw [← e] at v
  simpa using ((r.2 γ _).1 ((h l).2 γ)).uniq v

theorem oppositeClustersTrivialBreaks_holds : OppositeClustersTrivialBreaks (p := p) := by
  intro N a I γ₁ γ₂ hI hIc hs k
  constructor
  · rintro ⟨J, hJ, hlow⟩
    by_contra hk
    push Not at hk
    have hJn : J.Nonempty := Finset.card_pos.1 (by omega)
    have hJc : Jᶜ.Nonempty := by
      rw [Finset.nonempty_iff_ne_empty, Ne, Finset.compl_eq_empty_iff]
      rintro rfl
      simp at hJ
      omega
    obtain ⟨u, hu⟩ := hJn
    obtain ⟨v, hv⟩ := hJc
    rw [Finset.mem_compl] at hv
    obtain ⟨i₀, hi₀⟩ := hI
    obtain ⟨j₀, hj₀⟩ := hIc
    rw [Finset.mem_compl] at hj₀
    have L1 := hlow γ₁
    have L2 := hlow γ₂
    unfold PhiModuleTheory.P.Low at L1 L2
    by_cases a1 : u ∈ I
    · by_cases a3 : j₀ ∈ J
      · by_cases a2 : v ∈ I
        · have x := L1 j₀ a3 v hv; have y := (hs v a2 j₀ hj₀).1; omega
        · have x := L2 u hu v hv; have y := (hs u a1 v a2).2; omega
      · have x := L2 u hu j₀ a3; have y := (hs u a1 j₀ hj₀).2; omega
    · by_cases a4 : i₀ ∈ J
      · by_cases a2 : v ∈ I
        · have x := L1 u hu v hv; have y := (hs v a2 u a1).1; omega
        · have x := L2 i₀ a4 v hv; have y := (hs i₀ hi₀ v a2).2; omega
      · have x := L1 u hu i₀ a4; have y := (hs i₀ hi₀ u a1).1; omega
  · rintro (rfl | rfl)
    · exact ⟨∅, by simp, fun γ i hi => by simp at hi⟩
    · exact ⟨Finset.univ, by simp, fun γ i _ j hj => by simp at hj⟩

end DeRhamReciprocity.F.HodgeTateRestriction
end
end
section

noncomputable section
namespace DeRhamReciprocity.F.ClusterRelationAssembly
open PadicHodge DeRhamReciprocity.F.BlockSumRelation DeRhamReciprocity.F.HodgeTateRestriction
variable {p : ℕ} [Fact p.Prime]

def appendCharacters {a b : ℕ} (χ₁ : Fin a → Γ p → (Qp p)ˣ) (χ₂ : Fin b → Γ p → (Qp p)ˣ) : Fin (a + b) → Γ p → (Qp p)ˣ :=
  fun i => Sum.elim χ₁ χ₂ (finSumFinEquiv.symm i)

theorem bsum_dgL_eq_dgL_appC {a b : ℕ} (χ₁ : Fin a → Γ p → (Qp p)ˣ) (χ₂ : Fin b → Γ p → (Qp p)ˣ) :
    localBlockSum (dgL χ₁) (dgL χ₂) = dgL (appendCharacters χ₁ χ₂) := by
  funext g
  ext i j
  have eq : (i = j) ↔ (finSumFinEquiv.symm i = finSumFinEquiv.symm j) := finSumFinEquiv.symm.injective.eq_iff.symm
  rw [blockSum_val]
  simp only [blockDiagFin, dgL, Matrix.reindex_apply, Matrix.submatrix_apply]
  rcases h : finSumFinEquiv.symm i with i' | i' <;> rcases h' : finSumFinEquiv.symm j with j' | j' <;>
    rw [h, h'] at eq <;> simp [appendCharacters, h, h', Matrix.diagonal_apply, eq]

theorem side (hL : T.HodgeTateDeRhamProperties p) (hC : ConjIntP p) (hS : SumLawP p) (hR : RelSumP p) (hPD : T.LocalPotDiagonalizable p)
    {n₁ n₂ : ℕ} (H : Subgroup (Γ p)) (ρ : LRep p (n₁ + n₂)) (ρ₁ : LRep p n₁) (ρ₂ : LRep p n₂)
    (M : Γ p → Multiset ℤ) (hH : IsOpen (H : Set (Γ p))) (hM : ∀ γ, HasHT H ρ γ (M γ))
    (hc : HasTwoWeightClusters H ρ ρ₁ ρ₂) :
    ∃ (χ : Fin (n₁ + n₂) → Γ p → (Qp p)ˣ) (a : Γ p → Fin (n₁ + n₂) → ℤ) (K : Subgroup (Γ p)),
      IsOpen (K : Set (Γ p)) ∧ Rel ρ (dgL χ) ∧ PhiModuleTheory.P.Chr K χ a ∧ (∀ γ, Finset.univ.val.map (a γ) = M γ) ∧
      ∃ (I : Finset (Fin (n₁ + n₂))) (γ₁ γ₂ : Γ p), I.Nonempty ∧ Iᶜ.Nonempty ∧
        ∀ i ∈ I, ∀ j ∉ I, a γ₁ i < a γ₁ j ∧ a γ₂ j < a γ₂ i := by
  obtain ⟨X, M₁, M₂, γ₁, γ₂, hn1, hn2, hX, c1, c2, i1, i2, ht, o1, o2⟩ := hc
  obtain ⟨χ₁, K₁, k1, l1, r1⟩ := hPD n₁ H ρ₁ c1 i1
  obtain ⟨χ₂, K₂, k2, l2, r2⟩ := hPD n₂ H ρ₂ c2 i2
  have s1 := (hR n₁ n₂ H ρ₁ (dgL χ₁) ρ₂ c2 i2 r1).1
  have s2 := (hR n₂ n₁ K₁ ρ₂ (dgL χ₂) (dgL χ₁) k1 l1 r2).2
  rw [bsum_dgL_eq_dgL_appC] at s2
  have cB := (hS n₁ n₂ H ρ₁ ρ₂).1 c1 c2
  have iB := (hS n₁ n₂ H ρ₁ ρ₂).2.1 i1 i2
  have eρ : ∀ g ∈ H, ρ g = X * localBlockSum ρ₁ ρ₂ g * X⁻¹ := fun g hg =>
    Units.ext (by rw [Units.val_mul, Units.val_mul, blockSum_val]; exact hX g hg)
  obtain ⟨U, oU, leU, iU⟩ := hC _ H (localBlockSum ρ₁ ρ₂) X cB.1 iB
  have cU := (crys_hasHT_iff_of_conj_restrict hL cB oU leU fun g hg => eρ g (leU hg)).1
  have step : Rel ρ (localBlockSum ρ₁ ρ₂) := Relation.ReflTransGen.single (Or.inl ⟨U, X⁻¹, cU,
    fun g hg => by rw [eρ g (leU hg)]; exact iU g hg, fun g hg => iB g (leU hg),
    fun g hg => by rw [eρ g (leU hg)]; group⟩)
  have rel : Rel ρ (dgL (appendCharacters χ₁ χ₂)) := step.trans (s1.trans s2)
  have cρ := crys_hasHT_iff_of_conj_restrict hL cB hH le_rfl eρ
  obtain ⟨K, cK, wK⟩ := htRel hL _ _ _ M rel ⟨H, cρ.1, hM⟩
  obtain ⟨a, ha, hma⟩ := weightsOfCrystallineCharacterSum_of hL _ K _ M cK wK
  obtain ⟨K₁', cK1, wK1⟩ := htRel hL _ _ _ M₁ r1 ⟨H, c1, fun γ => (ht γ).1⟩
  obtain ⟨a₁, ha₁, hm1⟩ := weightsOfCrystallineCharacterSum_of hL _ _ _ _ cK1 wK1
  obtain ⟨K₂', cK2, wK2⟩ := htRel hL _ _ _ M₂ r2 ⟨H, c2, fun γ => (ht γ).2⟩
  obtain ⟨a₂, ha₂, hm2⟩ := weightsOfCrystallineCharacterSum_of hL _ _ _ _ cK2 wK2
  have e1 : ∀ γ j, a γ (finSumFinEquiv (Sum.inl j)) = a₁ γ j := fun γ j =>
    chr_eq hL ha ha₁ (by simp [appendCharacters]) γ
  have e2 : ∀ γ j, a γ (finSumFinEquiv (Sum.inr j)) = a₂ γ j := fun γ j =>
    chr_eq hL ha ha₂ (by simp [appendCharacters]) γ
  have m1 : ∀ γ j, a₁ γ j ∈ M₁ γ := fun γ j => hm1 γ ▸ Multiset.mem_map_of_mem _ (Finset.mem_univ_val j)
  have m2 : ∀ γ j, a₂ γ j ∈ M₂ γ := fun γ j => hm2 γ ▸ Multiset.mem_map_of_mem _ (Finset.mem_univ_val j)
  refine ⟨appendCharacters χ₁ χ₂, a, K, cK.1.1, rel, ha, hma,
    Finset.univ.filter (fun i => (finSumFinEquiv.symm i).isLeft = true), γ₁, γ₂,
    ⟨finSumFinEquiv (Sum.inl ⟨0, hn1⟩), by
      simp only [Finset.mem_filter, Finset.mem_univ, Equiv.symm_apply_apply, Sum.isLeft_inl, and_self]⟩, ⟨finSumFinEquiv (Sum.inr ⟨0, hn2⟩), by
      simp only [Finset.mem_compl, Finset.mem_filter, Equiv.symm_apply_apply, Sum.isLeft_inr]; simp⟩, ?_⟩
  intro i hi j hj
  obtain ⟨i', rfl⟩ : ∃ i', i = finSumFinEquiv (Sum.inl i') := by
    rcases h : finSumFinEquiv.symm i with i' | i'
    · exact ⟨i', by rw [← h]; simp⟩
    · simp [h] at hi
  obtain ⟨j', rfl⟩ : ∃ j', j = finSumFinEquiv (Sum.inr j') := by
    rcases h : finSumFinEquiv.symm j with j' | j'
    · simp [h] at hj
    · exact ⟨j', by rw [← h]; simp⟩
  rw [e1, e1, e2, e2]
  exact ⟨o1 _ (m1 _ _) _ (m2 _ _), o2 _ (m1 _ _) _ (m2 _ _)⟩

theorem side' (hL : T.HodgeTateDeRhamProperties p) (hC : ConjIntP p) (hS : SumLawP p) (hR : RelSumP p) (hPD : T.LocalPotDiagonalizable p)
    {N n₁ n₂ : ℕ} (h : N = n₁ + n₂) (H : Subgroup (Γ p)) (ρ : LRep p N) (ρ₁ : LRep p n₁) (ρ₂ : LRep p n₂)
    (M : Γ p → Multiset ℤ) (hH : IsOpen (H : Set (Γ p))) (hM : ∀ γ, HasHT H ρ γ (M γ))
    (hc : HasTwoWeightClusters H (h ▸ ρ) ρ₁ ρ₂) :
    ∃ (χ : Fin N → Γ p → (Qp p)ˣ) (a : Γ p → Fin N → ℤ) (K : Subgroup (Γ p)),
      IsOpen (K : Set (Γ p)) ∧ Rel ρ (dgL χ) ∧ PhiModuleTheory.P.Chr K χ a ∧ (∀ γ, Finset.univ.val.map (a γ) = M γ) ∧
      ∃ (I : Finset (Fin N)) (γ₁ γ₂ : Γ p), I.Nonempty ∧ Iᶜ.Nonempty ∧
        ∀ i ∈ I, ∀ j ∉ I, a γ₁ i < a γ₁ j ∧ a γ₂ j < a γ₂ i := by
  subst h
  exact side hL hC hS hR hPD H ρ ρ₁ ρ₂ M hH hM hc

theorem relCl_of (hL : T.HodgeTateDeRhamProperties p) (hC : ConjIntP p) (hS : SumLawP p) (hR : RelSumP p) : RelCl (p := p) := by
  intro hPDp hLoc N n₁ n₂ n₁' n₂' H ρ ρ' ρ₁ ρ₂ ρ₁' ρ₂' M h h' hH hM hc hc'
  obtain ⟨χ, a, K, oK, r, ch, ma, I, γ₁, γ₂, hI, hIc, hs⟩ :=
    side' hL hC hS hR hLoc h H ρ ρ₁ ρ₂ M hH (fun γ => (hM γ).2.1) hc
  obtain ⟨χ', a', K', oK', r', ch', ma', I', γ₁', γ₂', hI', hIc', hs'⟩ :=
    side' hL hC hS hR hLoc h' H ρ' ρ₁' ρ₂' M hH (fun γ => (hM γ).2.2) hc'
  have o : IsOpen ((K ⊓ K' : Subgroup (Γ p)) : Set (Γ p)) := oK.inter oK'
  have rg : ∀ (b : Γ p → Fin N → ℤ), (∀ γ, Finset.univ.val.map (b γ) = M γ) →
      ∀ γ x, x ∈ Set.range (b γ) ↔ x ∈ M γ := fun b hb γ x => by rw [← hb γ]; simp
  have pd := hPDp N (K ⊓ K') χ χ' a a' (chrMono hL _ _ _ _ _ o inf_le_left ch)
    (chrMono hL _ _ _ _ _ o inf_le_right ch') (fun γ x y hxy => by
      have nd := (hM γ).1
      rw [← ma γ] at nd
      exact Multiset.inj_on_of_nodup_map nd x (Finset.mem_univ_val x) y (Finset.mem_univ_val y) hxy)
    (fun γ => Set.ext fun x => (rg a ma γ x).trans (rg a' ma' γ x).symm)
    (fun k => (oppositeClustersTrivialBreaks_holds N a I γ₁ γ₂ hI hIc hs k).trans (oppositeClustersTrivialBreaks_holds N a' I' γ₁' γ₂' hI' hIc' hs' k).symm)
  exact r.trans (pd.trans (rel_symm hL r'))

end DeRhamReciprocity.F.ClusterRelationAssembly
end
end
section

open scoped Matrix

noncomputable section
namespace DeRhamReciprocity.F.IntegralConjugateBound
open PadicHodge DeRhamReciprocity.F.BlockSumRelation
variable {p : ℕ} [Fact p.Prime] {n : ℕ}

theorem mul_bound {A B : Matrix (Fin n) (Fin n) (Qp p)} {α β : ℝ} (hα : 0 ≤ α) (hβ : 0 ≤ β)
    (hA : ∀ i k, ‖A i k‖ ≤ α) (hB : ∀ k j, ‖B k j‖ ≤ β) (i j : Fin n) : ‖(A * B) i j‖ ≤ α * β := by
  rw [Matrix.mul_apply]
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (mul_nonneg hα hβ) fun k _ => ?_
  rw [norm_mul]
  exact mul_le_mul (hA i k) (hB k j) (norm_nonneg _) hα

theorem rep_one {H : Subgroup (Γ p)} {ρ : LRep p n} (h : IsRepL H ρ) : ρ 1 = 1 := by
  have := h.2.1 1 H.one_mem 1 H.one_mem
  rw [mul_one] at this
  exact (mul_eq_left.1 this.symm)

theorem rep_inv {H : Subgroup (Γ p)} {ρ : LRep p n} (h : IsRepL H ρ) {g : Γ p} (hg : g ∈ H) :
    ρ g⁻¹ = (ρ g)⁻¹ := by
  have := h.2.1 g hg g⁻¹ (H.inv_mem hg)
  rw [mul_inv_cancel, rep_one h] at this
  exact (eq_inv_of_mul_eq_one_right this.symm)

def nearSub {H : Subgroup (Γ p)} {ρ : LRep p n} (h : IsRepL H ρ) (hi : IsIntegralRepOn H ρ) (δ : ℝ) (hδ : 0 ≤ δ)
    (h1 : δ ≤ 1) : Subgroup (Γ p) where
  carrier := {g | g ∈ H ∧ ∀ i j, ‖((ρ g).val - 1) i j‖ ≤ δ}
  one_mem' := ⟨H.one_mem, fun i j => by simp [rep_one h, hδ]⟩
  mul_mem' := fun {a b} ha hb => ⟨H.mul_mem ha.1 hb.1, fun i j => by
    have e : (ρ (a * b)).val - 1 = ((ρ a).val - 1) * (ρ b).val + ((ρ b).val - 1) := by
      rw [h.2.1 a ha.1 b hb.1, Units.val_mul]; noncomm_ring
    rw [e, Matrix.add_apply]
    refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ (hb.2 i j))
    simpa using mul_bound hδ zero_le_one ha.2 (hi b hb.1) i j⟩
  inv_mem' := fun {a} ha => ⟨H.inv_mem ha.1, fun i j => by
    have e : (ρ a⁻¹).val - 1 = -(((ρ a).val - 1) * (ρ a⁻¹).val) := by
      rw [rep_inv h ha.1, sub_mul, Units.mul_inv, one_mul]; abel
    rw [e, Matrix.neg_apply, norm_neg]
    simpa using mul_bound hδ zero_le_one ha.2 (hi a⁻¹ (H.inv_mem ha.1)) i j⟩

theorem nearSub_open {H : Subgroup (Γ p)} {ρ : LRep p n} (h : IsRepL H ρ) (hi : IsIntegralRepOn H ρ) (δ : ℝ)
    (hδ : 0 < δ) (h1 : δ ≤ 1) : IsOpen ((nearSub h hi δ hδ.le h1 : Subgroup (Γ p)) : Set (Γ p)) := by
  refine Subgroup.isOpen_of_mem_nhds _ (g := 1) ?_
  have hH : (H : Set (Γ p)) ∈ nhds (1 : Γ p) := h.1.mem_nhds H.one_mem
  have ev : ∀ᶠ g in nhds (1 : Γ p), ∀ i j, ‖((ρ g).val - 1) i j‖ ≤ δ := by
    rw [Filter.eventually_all]; intro i
    rw [Filter.eventually_all]; intro j
    have c : ContinuousAt (fun g => (ρ g).val i j) 1 :=
      ((continuous_id.matrix_elem i j).comp_continuousOn h.2.2).continuousAt hH
    filter_upwards [c.eventually (Metric.closedBall_mem_nhds _ hδ)] with g hg
    rw [dist_eq_norm, rep_one h] at hg
    rw [Matrix.sub_apply]
    exact hg
  filter_upwards [ev, hH] with g a b
  exact ⟨b, a⟩

theorem near : IntegralRepNearOneOnOpenSubgroup p := by
  intro n H ρ h hi ε hε
  have hδ : 0 < min ε 1 := lt_min hε one_pos
  refine ⟨nearSub h hi (min ε 1) hδ.le (min_le_right _ _), nearSub_open h hi _ hδ (min_le_right _ _),
    fun g hg => hg.1, fun g hg i j => (hg.2 i j).trans (min_le_left _ _)⟩

theorem entry_le_sum (Y : Matrix (Fin n) (Fin n) (Qp p)) (i j : Fin n) : ‖Y i j‖ ≤ ∑ a, ∑ b, ‖Y a b‖ :=
  (Finset.single_le_sum (fun _ _ => norm_nonneg _) (Finset.mem_univ j)).trans
    (Finset.single_le_sum (f := fun a => ∑ b, ‖Y a b‖)
      (fun _ _ => Finset.sum_nonneg fun _ _ => norm_nonneg _) (Finset.mem_univ i))

theorem conjInt : ConjIntP p := by
  intro n H ρ X h hi
  have s1 : 0 ≤ ∑ a, ∑ b, ‖X.val a b‖ := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => norm_nonneg _
  have s2 : 0 ≤ ∑ a, ∑ b, ‖(X⁻¹).val a b‖ :=
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => norm_nonneg _
  set C : ℝ := 1 + ∑ a, ∑ b, ‖X.val a b‖ + ∑ a, ∑ b, ‖(X⁻¹).val a b‖ with hC
  have c1 : 1 ≤ C := by linarith
  have c0 : 0 < C := by linarith
  have bX : ∀ i j, ‖X.val i j‖ ≤ C := fun i j => by linarith [entry_le_sum X.val i j]
  have bY : ∀ i j, ‖(X⁻¹).val i j‖ ≤ C := fun i j => by linarith [entry_le_sum (X⁻¹).val i j]
  have δ0 : 0 < 1 / (C * C) := by positivity
  obtain ⟨U, oU, le, hU⟩ := near n H ρ h hi (1 / (C * C)) δ0
  refine ⟨U, oU, le, fun g hg i j => ?_⟩
  have e : (X * ρ g * X⁻¹).val = 1 + X.val * ((ρ g).val - 1) * (X⁻¹).val := by
    rw [Units.val_mul, Units.val_mul, mul_sub, sub_mul, mul_one, Units.mul_inv]; abel
  change ‖(X * ρ g * X⁻¹).val i j‖ ≤ 1
  rw [e, Matrix.add_apply]
  refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ ?_)
  · rw [Matrix.one_apply]; split_ifs <;> simp
  · have b1 := mul_bound c0.le δ0.le bX (hU g hg)
    have b2 := mul_bound (mul_nonneg c0.le δ0.le) c0.le b1 bY i j
    refine b2.trans (le_of_eq ?_)
    field_simp

end DeRhamReciprocity.F.IntegralConjugateBound
end
end
section

namespace DeRhamReciprocity.F.ClusterRelationFromSum
open DeRhamReciprocity.F.BlockSumRelation
variable {p : ℕ} [Fact p.Prime]
theorem relCl_of_sum (hS : SumLawP p) (hR : RelSumP p) : RelCl (p := p) :=
  ClusterRelationAssembly.relCl_of (PadicHodge.local_admissibility_laws p) IntegralConjugateBound.conjInt hS hR
end DeRhamReciprocity.F.ClusterRelationFromSum
end
section

open scoped Matrix TensorProduct

noncomputable section
namespace DeRhamReciprocity.F.BlockSumRelation.BlockSumCrystallineDeRham
open PadicHodge DeRhamReciprocity.F.BlockSumRelation
variable {p : ℕ} [Fact p.Prime]

theorem blockDiagFin_inl_inl {R : Type} [CommRing R] {a b : ℕ} (A : Matrix (Fin a) (Fin a) R)
    (D : Matrix (Fin b) (Fin b) R) (i j : Fin a) :
    blockDiagFin A D (finSumFinEquiv (Sum.inl i)) (finSumFinEquiv (Sum.inl j)) = A i j := by
  simp [blockDiagFin]
theorem blockDiagFin_inr_inr {R : Type} [CommRing R] {a b : ℕ} (A : Matrix (Fin a) (Fin a) R)
    (D : Matrix (Fin b) (Fin b) R) (i j : Fin b) :
    blockDiagFin A D (finSumFinEquiv (Sum.inr i)) (finSumFinEquiv (Sum.inr j)) = D i j := by
  simp [blockDiagFin]
theorem blockDiagFin_lr {R : Type} [CommRing R] {a b : ℕ} (A : Matrix (Fin a) (Fin a) R)
    (D : Matrix (Fin b) (Fin b) R) (i : Fin a) (j : Fin b) :
    blockDiagFin A D (finSumFinEquiv (Sum.inl i)) (finSumFinEquiv (Sum.inr j)) = 0 := by
  simp [blockDiagFin]
theorem blockDiagFin_inr_inl {R : Type} [CommRing R] {a b : ℕ} (A : Matrix (Fin a) (Fin a) R)
    (D : Matrix (Fin b) (Fin b) R) (i : Fin b) (j : Fin a) :
    blockDiagFin A D (finSumFinEquiv (Sum.inr i)) (finSumFinEquiv (Sum.inl j)) = 0 := by
  simp [blockDiagFin]

theorem blockDiagFin_map {R S : Type} [CommRing R] [CommRing S] {a b : ℕ} (A : Matrix (Fin a) (Fin a) R)
    (D : Matrix (Fin b) (Fin b) R) (f : R → S) (h : f 0 = 0) :
    (blockDiagFin A D).map f = blockDiagFin (A.map f) (D.map f) := by
  ext i j
  obtain ⟨i', rfl⟩ := finSumFinEquiv.surjective i
  obtain ⟨j', rfl⟩ := finSumFinEquiv.surjective j
  rcases i' with i' | i' <;> rcases j' with j' | j' <;> simp [blockDiagFin, h]

theorem blockDiagFin_mulVec_l {R : Type} [CommRing R] {a b : ℕ} (A : Matrix (Fin a) (Fin a) R)
    (D : Matrix (Fin b) (Fin b) R) (v : Fin (a + b) → R) (i : Fin a) :
    (blockDiagFin A D *ᵥ v) (finSumFinEquiv (Sum.inl i)) = (A *ᵥ fun j => v (finSumFinEquiv (Sum.inl j))) i := by
  simp only [Matrix.mulVec, dotProduct, ← finSumFinEquiv.sum_comp, Fintype.sum_sum_type,
    blockDiagFin_inl_inl, blockDiagFin_lr, zero_mul, Finset.sum_const_zero, add_zero]

theorem blockDiagFin_mulVec_r {R : Type} [CommRing R] {a b : ℕ} (A : Matrix (Fin a) (Fin a) R)
    (D : Matrix (Fin b) (Fin b) R) (v : Fin (a + b) → R) (i : Fin b) :
    (blockDiagFin A D *ᵥ v) (finSumFinEquiv (Sum.inr i)) = (D *ᵥ fun j => v (finSumFinEquiv (Sum.inr j))) i := by
  simp only [Matrix.mulVec, dotProduct, ← finSumFinEquiv.sum_comp, Fintype.sum_sum_type,
    blockDiagFin_inr_inr, blockDiagFin_inr_inl, zero_mul, Finset.sum_const_zero, zero_add]

def bsU {R : Type} [CommRing R] {a b : ℕ} (U : GL (Fin a) R) (V : GL (Fin b) R) : GL (Fin (a + b)) R :=
  ⟨blockDiagFin U.val V.val, blockDiagFin U⁻¹.val V⁻¹.val,
    by rw [blockDiagFin_mul, Units.mul_inv, Units.mul_inv, blockDiagFin_one],
    by rw [blockDiagFin_mul, Units.inv_mul, Units.inv_mul, blockDiagFin_one]⟩

theorem cont_blockDiagFin {a b : ℕ} : Continuous fun q : Matrix (Fin a) (Fin a) (Qp p) × Matrix (Fin b) (Fin b) (Qp p) =>
    blockDiagFin q.1 q.2 :=
  (Continuous.matrix_fromBlocks continuous_fst continuous_const continuous_const
    continuous_snd).matrix_reindex _ _

theorem isRep {a b : ℕ} {H : Subgroup (Γ p)} {ρ₁ : LRep p a} {ρ₂ : LRep p b}
    (h₁ : IsRepL H ρ₁) (h₂ : IsRepL H ρ₂) : IsRepL H (localBlockSum ρ₁ ρ₂) := by
  refine ⟨h₁.1, fun x hx y hy => Units.ext ?_, ?_⟩
  · rw [Units.val_mul, blockSum_val, blockSum_val, blockSum_val, blockDiagFin_mul, h₁.2.1 x hx y hy, h₂.2.1 x hx y hy]
    rfl
  · exact cont_blockDiagFin.comp_continuousOn (h₁.2.2.prodMk h₂.2.2)

theorem integral_blockSum₂ {a b : ℕ} {H : Subgroup (Γ p)} {ρ₁ : LRep p a} {ρ₂ : LRep p b}
    (h₁ : IsIntegralRepOn H ρ₁) (h₂ : IsIntegralRepOn H ρ₂) : IsIntegralRepOn H (localBlockSum ρ₁ ρ₂) := by
  intro g hg i j
  obtain ⟨i', rfl⟩ := finSumFinEquiv.surjective i
  obtain ⟨j', rfl⟩ := finSumFinEquiv.surjective j
  rw [blockSum_val]
  rcases i' with i' | i' <;> rcases j' with j' | j'
  · rw [blockDiagFin_inl_inl]; exact h₁ g hg i' j'
  · rw [blockDiagFin_lr, norm_zero]; exact zero_le_one
  · rw [blockDiagFin_inr_inl, norm_zero]; exact zero_le_one
  · rw [blockDiagFin_inr_inr]; exact h₂ g hg i' j'

theorem adm {R B : Type} [CommRing R] [CommRing B] [Algebra R (Qp p)] [Algebra R B]
    (σ : Γ p → B →ₐ[R] B) {a b : ℕ} {H : Subgroup (Γ p)} {ρ₁ : LRep p a} {ρ₂ : LRep p b}
    (h₁ : Adm σ H ρ₁) (h₂ : Adm σ H ρ₂) : Adm σ H (localBlockSum ρ₁ ρ₂) := by
  obtain ⟨W₁, e₁⟩ := h₁
  obtain ⟨W₂, e₂⟩ := h₂
  refine ⟨bsU W₁ W₂, fun g hg => ?_⟩
  change act σ (localBlockSum ρ₁ ρ₂) g (blockDiagFin W₁.val W₂.val) = blockDiagFin W₁.val W₂.val
  rw [act, blockSum_val, blockDiagFin_map _ _ _ (map_zero _), blockDiagFin_map _ _ _ (map_zero _), blockDiagFin_mul]
  exact congrArg₂ blockDiagFin (e₁ g hg) (e₂ g hg)

theorem crys {a b : ℕ} {H : Subgroup (Γ p)} {ρ₁ : LRep p a} {ρ₂ : LRep p b}
    (h₁ : Crys H ρ₁) (h₂ : Crys H ρ₂) : Crys H (localBlockSum ρ₁ ρ₂) :=
  ⟨isRep h₁.1 h₂.1, adm _ h₁.2 h₂.2⟩

theorem deR {a b : ℕ} {H : Subgroup (Γ p)} {ρ₁ : LRep p a} {ρ₂ : LRep p b}
    (h₁ : DeR H ρ₁) (h₂ : DeR H ρ₂) : DeR H (localBlockSum ρ₁ ρ₂) :=
  ⟨isRep h₁.1 h₂.1, adm _ h₁.2 h₂.2⟩

end DeRhamReciprocity.F.BlockSumRelation.BlockSumCrystallineDeRham
end
end
section

open scoped Matrix TensorProduct

noncomputable section
namespace DeRhamReciprocity.F.BlockSumRelation.BlockSumHodgeTate
open PadicHodge DeRhamReciprocity.F.BlockSumRelation DeRhamReciprocity.F.BlockSumRelation.BlockSumCrystallineDeRham
variable {p : ℕ} [Fact p.Prime]

theorem finrank_prod_le {K : Type} [Field K] (V₁ V₂ : Type) [AddCommGroup V₁] [Module K V₁]
    [AddCommGroup V₂] [Module K V₂] :
    Module.finrank K (V₁ × V₂) ≤ Module.finrank K V₁ + Module.finrank K V₂ := by
  by_cases f : Module.Finite K (V₁ × V₂)
  · have := Module.Finite.of_surjective (LinearMap.fst K V₁ V₂) LinearMap.fst_surjective
    have := Module.Finite.of_surjective (LinearMap.snd K V₁ V₂) LinearMap.snd_surjective
    exact (Module.finrank_prod).le
  · rw [Module.finrank_of_not_finite f]; exact Nat.zero_le _

theorem finrank_two_le {K T : Type} [Field K] [AddCommGroup T] [Module K T] {a b : ℕ}
    (S : Submodule K (Fin (a + b) → T)) (V₁ : Submodule K (Fin a → T)) (V₂ : Submodule K (Fin b → T))
    (mem : ∀ x, x ∈ S ↔ (fun l => x (finSumFinEquiv (Sum.inl l))) ∈ V₁ ∧
      (fun l => x (finSumFinEquiv (Sum.inr l))) ∈ V₂) :
    Module.finrank K S ≤ Module.finrank K V₁ + Module.finrank K V₂ := by
  let E : S ≃ₗ[K] V₁ × V₂ :=
    { toFun := fun x => (⟨_, ((mem x).1 x.2).1⟩, ⟨_, ((mem x).1 x.2).2⟩)
      invFun := fun y => ⟨fun k => Sum.elim y.1.1 y.2.1 (finSumFinEquiv.symm k),
        (mem _).2 ⟨by convert y.1.2 using 1; funext l; simp, by convert y.2.2 using 1; funext l; simp⟩⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      left_inv := fun x => Subtype.ext (funext fun k => by
        obtain ⟨k', rfl⟩ := finSumFinEquiv.surjective k
        rcases k' with k' | k' <;> simp)
      right_inv := fun y => Prod.ext (Subtype.ext (funext fun l => by simp))
        (Subtype.ext (funext fun l => by simp)) }
  exact E.finrank_eq.trans_le (finrank_prod_le _ _)

theorem mem_ht {a b : ℕ} {H : Subgroup (Γ p)} (ρ₁ : LRep p a) (ρ₂ : LRep p b) (γ : Γ p) (i : ℤ) (x) :
    x ∈ HodgeTateSpace H (localBlockSum ρ₁ ρ₂) γ i ↔ (fun l => x (finSumFinEquiv (Sum.inl l))) ∈ HodgeTateSpace H ρ₁ γ i ∧
      (fun l => x (finSumFinEquiv (Sum.inr l))) ∈ HodgeTateSpace H ρ₂ γ i := by
  refine ⟨fun hx => ⟨⟨fun g hg => funext fun l => ?_, fun c hc l => hx.2 c hc _⟩,
    ⟨fun g hg => funext fun l => ?_, fun c hc l => hx.2 c hc _⟩⟩,
    fun hx => ⟨fun g hg => funext fun l => ?_, fun c hc l => ?_⟩⟩
  · have := congrFun (hx.1 g hg) (finSumFinEquiv (Sum.inl l))
    rwa [blockSum_val, blockDiagFin_map _ _ _ (map_zero _), Pi.smul_apply, blockDiagFin_mulVec_l] at this
  · have := congrFun (hx.1 g hg) (finSumFinEquiv (Sum.inr l))
    rwa [blockSum_val, blockDiagFin_map _ _ _ (map_zero _), Pi.smul_apply, blockDiagFin_mulVec_r] at this
  · obtain ⟨l', rfl⟩ := finSumFinEquiv.surjective l
    rw [blockSum_val, blockDiagFin_map _ _ _ (map_zero _), Pi.smul_apply]
    rcases l' with l' | l'
    · rw [blockDiagFin_mulVec_l]; exact congrFun (hx.1.1 g hg) l'
    · rw [blockDiagFin_mulVec_r]; exact congrFun (hx.2.1 g hg) l'
  · obtain ⟨l', rfl⟩ := finSumFinEquiv.surjective l
    rcases l' with l' | l'
    · exact hx.1.2 c hc l'
    · exact hx.2.2 c hc l'

theorem ht (hL : T.HodgeTateDeRhamProperties p) {a b : ℕ} {H : Subgroup (Γ p)} {ρ₁ : LRep p a} {ρ₂ : LRep p b}
    (h₁ : DeR H ρ₁) (h₂ : DeR H ρ₂) (γ : Γ p) (M M' : Multiset ℤ) (hM : HasHT H ρ₁ γ M)
    (hM' : HasHT H ρ₂ γ M') : HasHT H (localBlockSum ρ₁ ρ₂) γ (M + M') := by
  obtain ⟨N, c, w⟩ := (hL.hodgeTateOfDeRham _ _ _ (deR h₁ h₂)).2 γ
  suffices N = M + M' from this ▸ w
  refine Multiset.eq_of_le_of_card_le (Multiset.le_iff_count.2 fun i => ?_) ?_
  · rw [w i, Multiset.count_add, hM i, hM' i]
    exact finrank_two_le _ _ _ (mem_ht ρ₁ ρ₂ γ i)
  · rw [c, Multiset.card_add, hM.card (hL.hodgeTateOfDeRham _ _ _ h₁), hM'.card (hL.hodgeTateOfDeRham _ _ _ h₂)]

end DeRhamReciprocity.F.BlockSumRelation.BlockSumHodgeTate
end
end
section

noncomputable section
namespace DeRhamReciprocity.F.BlockSumRelation
open PadicHodge
variable {p : ℕ} [Fact p.Prime]

theorem sumLawP_holds (hL : T.HodgeTateDeRhamProperties p) : SumLawP p := fun _ _ _ _ _ =>
  ⟨BlockSumCrystallineDeRham.crys, BlockSumCrystallineDeRham.integral_blockSum₂, fun h₁ h₂ γ M M' => BlockSumHodgeTate.ht hL h₁ h₂ γ M M'⟩

end DeRhamReciprocity.F.BlockSumRelation

end
end
section

open scoped Matrix

noncomputable section
namespace DeRhamReciprocity.F.BlockSumRelation
namespace BlockSumEntries
open PadicHodge
variable {p : ℕ} [Fact p.Prime]

theorem blockDiagFin_entry {R : Type} [CommRing R] {a b : ℕ} {Y : Type} (S : Set (Y → R))
    (A : Y → Matrix (Fin a) (Fin a) R) (D : Y → Matrix (Fin b) (Fin b) R)
    (h0 : (fun _ => (0 : R)) ∈ S) (hA : ∀ i j, (fun y => A y i j) ∈ S)
    (hD : ∀ i j, (fun y => D y i j) ∈ S) (i j : Fin (a + b)) :
    (fun y => blockDiagFin (A y) (D y) i j) ∈ S := by
  obtain ⟨i, rfl⟩ := finSumFinEquiv.surjective i
  obtain ⟨j, rfl⟩ := finSumFinEquiv.surjective j
  rcases i with i | i <;> rcases j with j | j <;>
    simpa [blockDiagFin, Matrix.reindex_apply] using (by first | exact hA i j | exact hD i j | exact h0)

theorem blockDiagFin_sub_one {R : Type} [CommRing R] {a b : ℕ} (A : Matrix (Fin a) (Fin a) R)
    (D : Matrix (Fin b) (Fin b) R) : blockDiagFin A D - 1 = blockDiagFin (A - 1) (D - 1) := by
  ext i j
  obtain ⟨i, rfl⟩ := finSumFinEquiv.surjective i
  obtain ⟨j, rfl⟩ := finSumFinEquiv.surjective j
  rcases i with i | i <;> rcases j with j | j <;>
    simp [blockDiagFin, Matrix.reindex_apply, Matrix.one_apply, Fin.ext_iff] <;> omega

theorem coe_mem {X : Type} (𝒜 : Subalgebra (Qp p) (X → ℂ_[p])) (c : Qp p) :
    (fun _ : X => ((c : Qp p) : ℂ_[p])) ∈ 𝒜 := by
  have := 𝒜.algebraMap_mem c
  exact this

end BlockSumEntries
end DeRhamReciprocity.F.BlockSumRelation
end
end
section

open scoped Matrix

noncomputable section
namespace DeRhamReciprocity.F.BlockSumRelation
namespace BlockSumAdditivity
open PadicHodge BlockSumEntries
variable {p : ℕ} [Fact p.Prime]

theorem crystalline_deRham_hodgeTate_restrict (hL : T.HodgeTateDeRhamProperties p) {n : ℕ} {H H' : Subgroup (Γ p)} {ρ : LRep p n}
    (ho : IsOpen (H' : Set (Γ p))) (hle : H' ≤ H) :
    (Crys H ρ → Crys H' ρ) ∧ (DeR H ρ → DeR H' ρ) ∧
      (IsHodgeTateLocal H ρ → ∀ γ M, HasHT H ρ γ M → HasHT H' ρ γ M) := by
  obtain ⟨h1, -, h3, h4, -⟩ := hL.res n H H' ρ ρ 1 1 ho (by intro g hg; simpa using hle hg)
    (by intro g hg; simp)
  exact ⟨h1, h3, fun hh γ M hm => ((h4 hh).2 γ M).1 (by simpa using hm)⟩

theorem integralLocalRep_mono {n : ℕ} {H H' : Subgroup (Γ p)} {ρ : LRep p n} (hle : H' ≤ H) (h : IsIntegralRepOn H ρ) :
    IsIntegralRepOn H' ρ := fun g hg => h g (hle hg)

theorem open_inf {H U : Subgroup (Γ p)} (hH : IsOpen (H : Set (Γ p))) (hU : IsOpen (U : Set (Γ p))) :
    IsOpen ((H ⊓ U : Subgroup (Γ p)) : Set (Γ p)) := by
  rw [Subgroup.coe_inf]; exact hH.inter hU

theorem norm_prime_pos₃ : 0 < ‖(p : Qp p)‖ :=
  norm_pos_iff.2 (by exact_mod_cast (Fact.out : p.Prime).ne_zero)

structure Adds (ρ₂ : LRep p b) {a m : ℕ} (F : LRep p a → LRep p m)
    (W : Multiset ℤ → Multiset ℤ → Multiset ℤ) : Prop where
  cr : ∀ H σ, Crys H σ → Crys H ρ₂ → Crys H (F σ)
  il : ∀ H σ, IsIntegralRepOn H σ → IsIntegralRepOn H ρ₂ → IsIntegralRepOn H (F σ)
  ht : ∀ H σ γ M M', DeR H σ → DeR H ρ₂ → HasHT H σ γ M → HasHT H ρ₂ γ M' → HasHT H (F σ) γ (W M M')
  cj : ∀ X : GL (Fin a) (Qp p), ∃ X' : GL (Fin m) (Qp p), ∀ (σ σ' : LRep p a) g,
    σ' g = X * σ g * X⁻¹ → F σ' g = X' * F σ g * X'⁻¹
  en : ∀ (Y : Type) (S : Set (Y → Qp p)) (s : Y → LRep p a) g, (fun _ => 0) ∈ S →
    (∀ i j, (fun y => (s y g).val i j) ∈ S) → (∀ i j, (fun _ => (ρ₂ g).val i j) ∈ S) →
    ∀ i j, (fun y => (F (s y) g).val i j) ∈ S
  en1 : ∀ (Y : Type) (S : Set (Y → Qp p)) (s : Y → LRep p a) g, (fun _ => 0) ∈ S →
    (∀ i j, (fun y => ((s y g).val - 1) i j) ∈ S) → (∀ i j, (fun _ => ((ρ₂ g).val - 1) i j) ∈ S) →
    ∀ i j, (fun y => ((F (s y) g).val - 1) i j) ∈ S

end BlockSumAdditivity
end DeRhamReciprocity.F.BlockSumRelation
end
end
section

open scoped Matrix

noncomputable section
namespace DeRhamReciprocity.F.BlockSumRelation
namespace RelationLifting
open PadicHodge BlockSumEntries BlockSumAdditivity
variable {p : ℕ} [Fact p.Prime]

theorem conj_step {a b m : ℕ} {ρ₂ : LRep p b} {H₂ : Subgroup (Γ p)} (hL : T.HodgeTateDeRhamProperties p)
    (hc2 : Crys H₂ ρ₂) (hi2 : IsIntegralRepOn H₂ ρ₂) {F : LRep p a → LRep p m} {W : Multiset ℤ → Multiset ℤ → Multiset ℤ}
    (hF : Adds ρ₂ F W) {σ σ' : LRep p a} (h : ConjStep σ σ') : ConjStep (F σ) (F σ') := by
  obtain ⟨H, X, hc, hi, hi', heq⟩ := h
  obtain ⟨X', hX'⟩ := hF.cj X
  have ho := open_inf hc.1.1 hc2.1.1
  refine ⟨H ⊓ H₂, X', hF.cr _ _ ((crystalline_deRham_hodgeTate_restrict hL ho inf_le_left).1 hc) ((crystalline_deRham_hodgeTate_restrict hL ho inf_le_right).1 hc2),
    hF.il _ _ (integralLocalRep_mono inf_le_left hi) (integralLocalRep_mono inf_le_right hi2),
    hF.il _ _ (integralLocalRep_mono inf_le_left hi') (integralLocalRep_mono inf_le_right hi2),
    fun g hg => hX' σ σ' g (heq g hg.1)⟩

theorem fam_step {a b m : ℕ} {ρ₂ : LRep p b} {H₂ : Subgroup (Γ p)} (hL : T.HodgeTateDeRhamProperties p) (hN : IntegralRepNearOneOnOpenSubgroup p)
    (hc2 : Crys H₂ ρ₂) (hi2 : IsIntegralRepOn H₂ ρ₂) {F : LRep p a → LRep p m} {W : Multiset ℤ → Multiset ℤ → Multiset ℤ}
    (hF : Adds ρ₂ F W) {σ σ' : LRep p a} (h : FamStep σ σ') : FamStep (F σ) (F σ') := by
  obtain ⟨H, Y, 𝒜, r, M, x, y, hdom, hcl, hmem, hnorm, hcont, hall, hx, hy⟩ := h
  have hHo : IsOpen (H : Set (Γ p)) := (hall x).1.1.1
  obtain ⟨U₀, hU₀o, hU₀le, hU₀⟩ := hN b H₂ ρ₂ hc2.1 hi2 _ (norm_prime_pos₃ (p := p))
  have hT := hL.hodgeTateOfDeRham b H₂ ρ₂ (hL.cris_dR _ _ _ hc2)
  choose M₂ hM₂ using hT.2
  have ho := open_inf hHo hU₀o
  have l1 : H ⊓ U₀ ≤ H := inf_le_left
  have l2 : H ⊓ U₀ ≤ H₂ := le_trans inf_le_right hU₀le
  have hc2' : Crys (H ⊓ U₀) ρ₂ := (crystalline_deRham_hodgeTate_restrict hL ho l2).1 hc2
  refine ⟨H ⊓ U₀, Y, 𝒜, fun z => F (r z), fun γ => W (M γ) (M₂ γ), x, y, hdom, hcl, ?_, ?_, ?_, ?_,
    congrArg F hx, congrArg F hy⟩
  · intro g hg i j
    exact hF.en Y {f | (fun z => ((f z : Qp p) : ℂ_[p])) ∈ 𝒜} r g (coe_mem 𝒜 0)
      (fun i j => hmem g hg.1 i j) (fun i j => coe_mem 𝒜 _) i j
  · intro z g hg i j
    exact hF.en1 Y {f | ∀ z, ‖f z‖ ≤ ‖(p : Qp p)‖} r g (fun _ => by simp)
      (fun i j z => hnorm z g hg.1 i j) (fun i j _ => hU₀ g hg.2 i j) i j z
  · intro ε hε
    obtain ⟨U, hUo, hU⟩ := hcont ε hε
    obtain ⟨V, hVo, -, hV⟩ := hN b H₂ ρ₂ hc2.1 hi2 ε hε
    refine ⟨U ⊓ V, open_inf hUo hVo, fun g hg hgH z i j => ?_⟩
    exact hF.en1 Y {f | ∀ z, ‖f z‖ ≤ ε} r g (fun _ => by simpa using hε.le)
      (fun i j z => hU g hg.1 hgH.1 z i j) (fun i j _ => hV g hg.2 i j) i j z
  · intro z
    have hcz : Crys (H ⊓ U₀) (r z) := (crystalline_deRham_hodgeTate_restrict hL ho l1).1 (hall z).1
    have hcF := hF.cr _ _ hcz hc2'
    refine ⟨hcF, hL.cris_dR _ _ _ hcF, fun γ => hF.ht _ _ γ _ _ (hL.cris_dR _ _ _ hcz)
      (hL.cris_dR _ _ _ hc2') ?_ ?_⟩
    · exact (crystalline_deRham_hodgeTate_restrict hL ho l1).2.2 (hL.hodgeTateOfDeRham _ _ _ (hall z).2.1) γ (M γ) ((hall z).2.2 γ)
    · exact (crystalline_deRham_hodgeTate_restrict hL ho l2).2.2 hT γ (M₂ γ) (hM₂ γ).2

theorem rel_lift {a b m : ℕ} {ρ₂ : LRep p b} {H₂ : Subgroup (Γ p)} (hL : T.HodgeTateDeRhamProperties p) (hN : IntegralRepNearOneOnOpenSubgroup p)
    (hc2 : Crys H₂ ρ₂) (hi2 : IsIntegralRepOn H₂ ρ₂) {F : LRep p a → LRep p m} {W : Multiset ℤ → Multiset ℤ → Multiset ℤ}
    (hF : Adds ρ₂ F W) {σ σ' : LRep p a} (h : PadicHodge.Rel σ σ') : PadicHodge.Rel (F σ) (F σ') := by
  unfold PadicHodge.Rel at h ⊢
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hs ih =>
    refine ih.tail ?_
    rcases hs with h | h
    exacts [Or.inl (conj_step hL hc2 hi2 hF h), Or.inr (fam_step hL hN hc2 hi2 hF h)]

end RelationLifting
end DeRhamReciprocity.F.BlockSumRelation
end
end
section

open scoped Matrix

noncomputable section
namespace DeRhamReciprocity.F.BlockSumRelation
namespace RelationDirectSum
open PadicHodge BlockSumEntries BlockSumAdditivity RelationLifting
variable {p : ℕ} [Fact p.Prime]

theorem adds_right (hS : SumLawP p) {a b : ℕ} (ρ₂ : LRep p b) :
    Adds ρ₂ (fun σ : LRep p a => localBlockSum σ ρ₂) (fun M M' => M + M') where
  cr H σ h h2 := (hS a b H σ ρ₂).1 h h2
  il H σ h h2 := (hS a b H σ ρ₂).2.1 h h2
  ht H σ γ M M' hd hd2 h h2 := (hS a b H σ ρ₂).2.2 hd hd2 γ M M' h h2
  cj X := by
    refine ⟨localBlockSum (fun _ => X) (fun _ => 1) 1, fun σ σ' g h => Units.ext ?_⟩
    show blockDiagFin (σ' g).val (ρ₂ g).val = blockDiagFin X.val (1 : GL (Fin b) (Qp p)).val *
      blockDiagFin (σ g).val (ρ₂ g).val * blockDiagFin (X⁻¹).val ((1 : GL (Fin b) (Qp p))⁻¹).val
    rw [blockDiagFin_mul, blockDiagFin_mul, h]
    simp
  en Y S s g h0 hA hD i j := blockDiagFin_entry S (fun y => (s y g).val) (fun _ => (ρ₂ g).val) h0 hA hD i j
  en1 Y S s g h0 hA hD i j := by
    simp only [blockSum_val, blockDiagFin_sub_one]
    exact blockDiagFin_entry S (fun y => (s y g).val - 1) (fun _ => (ρ₂ g).val - 1) h0 hA hD i j

theorem adds_left (hS : SumLawP p) {a b : ℕ} (ρ₂ : LRep p b) :
    Adds ρ₂ (fun σ : LRep p a => localBlockSum ρ₂ σ) (fun M M' => M' + M) where
  cr H σ h h2 := (hS b a H ρ₂ σ).1 h2 h
  il H σ h h2 := (hS b a H ρ₂ σ).2.1 h2 h
  ht H σ γ M M' hd hd2 h h2 := (hS b a H ρ₂ σ).2.2 hd2 hd γ M' M h2 h
  cj X := by
    refine ⟨localBlockSum (fun _ => 1) (fun _ => X) 1, fun σ σ' g h => Units.ext ?_⟩
    show blockDiagFin (ρ₂ g).val (σ' g).val = blockDiagFin (1 : GL (Fin b) (Qp p)).val X.val *
      blockDiagFin (ρ₂ g).val (σ g).val * blockDiagFin ((1 : GL (Fin b) (Qp p))⁻¹).val (X⁻¹).val
    rw [blockDiagFin_mul, blockDiagFin_mul, h]
    simp
  en Y S s g h0 hA hD i j := blockDiagFin_entry S (fun _ => (ρ₂ g).val) (fun y => (s y g).val) h0 hD hA i j
  en1 Y S s g h0 hA hD i j := by
    simp only [blockSum_val, blockDiagFin_sub_one]
    exact blockDiagFin_entry S (fun _ => (ρ₂ g).val - 1) (fun y => (s y g).val - 1) h0 hD hA i j

theorem rel_sum (hL : T.HodgeTateDeRhamProperties p) (hN : IntegralRepNearOneOnOpenSubgroup p) (hS : SumLawP p) : RelSumP p := by
  intro a b H ρ₁ ρ₁' ρ₂ hc2 hi2 h
  exact ⟨rel_lift hL hN hc2 hi2 (adds_right hS ρ₂) h, rel_lift hL hN hc2 hi2 (adds_left hS ρ₂) h⟩

end RelationDirectSum
end DeRhamReciprocity.F.BlockSumRelation
end
end
section

namespace DeRhamReciprocity.F.BlockSumRelation
variable {p : ℕ} [Fact p.Prime]

theorem relSumP_holds (hN : IntegralRepNearOneOnOpenSubgroup p) (hS : SumLawP p) : RelSumP p :=
  RelationDirectSum.rel_sum (PadicHodge.local_admissibility_laws p) hN hS

end DeRhamReciprocity.F.BlockSumRelation

end
section

namespace DeRhamReciprocity.F
open BlockSumRelation in
theorem relCl_holds {p : ℕ} [Fact p.Prime] (hL : PadicHodge.T.HodgeTateDeRhamProperties p) : RelCl (p := p) :=
  ClusterRelationFromSum.relCl_of_sum (sumLawP_holds hL) (relSumP_holds IntegralConjugateBound.near (sumLawP_holds hL))
end DeRhamReciprocity.F
end
section

open scoped Matrix
open Polynomial

noncomputable section
namespace DeRhamReciprocity.F.SymmetricPowerProduct
namespace SymmetricPowerMatrix

theorem symMat_map_eq {A A' : Type} [CommRing A] [CommRing A'] (f : A →+* A') (k : ℕ)
    (x : Matrix (Fin 2) (Fin 2) A) : (symMat k x).map f = symMat k (x.map f) := by
  ext i j
  simp only [Matrix.map_apply, symMat]
  rw [← Polynomial.coeff_map]
  simp [Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_add]

theorem symMat_one_eq {A : Type} [CommRing A] (k : ℕ) : symMat k (1 : Matrix (Fin 2) (Fin 2) A) = 1 := by
  ext i j
  simp [symMat, Matrix.one_apply, Polynomial.coeff_X_pow, Fin.ext_iff, eq_comm]

theorem symMat_diag_eq {A : Type} [CommRing A] (k : ℕ) (a b : A) (i j : Fin (k + 1)) :
    symMat k (Matrix.diagonal ![a, b]) i j = if i = j then a ^ (k - (j : ℕ)) * b ^ (j : ℕ) else 0 := by
  have h : (C (Matrix.diagonal ![a, b] 0 0) + C (Matrix.diagonal ![a, b] 1 0) * X) ^ (k - (j : ℕ)) *
      (C (Matrix.diagonal ![a, b] 0 1) + C (Matrix.diagonal ![a, b] 1 1) * X) ^ (j : ℕ) =
      C (a ^ (k - (j : ℕ)) * b ^ (j : ℕ)) * X ^ (j : ℕ) := by
    simp only [Matrix.diagonal_apply_eq, Matrix.diagonal_apply_ne _ (show (1 : Fin 2) ≠ 0 by decide),
      Matrix.diagonal_apply_ne _ (show (0 : Fin 2) ≠ 1 by decide), Matrix.cons_val_zero, Matrix.cons_val_one,
      C_0, zero_mul, add_zero, zero_add, C_mul, C_pow, mul_pow]
    ring
  simp only [symMat]
  rw [h, coeff_C_mul_X_pow]
  simp only [Fin.ext_iff]

variable {T : Type} [CommRing T] {s D : ℕ} (k : Fin s → ℕ) (e : Fin D ≃ ∀ t, Fin (k t + 1))

theorem prd_mul_mul (c c' : T) (y y' : Fin s → Matrix (Fin 2) (Fin 2) T) :
    symmetricPowerProductMatrix k e (c * c') (fun t => y t * y' t) = symmetricPowerProductMatrix k e c y * symmetricPowerProductMatrix k e c' y' := by
  have hm : ∀ t, symMat (k t) (y t * y' t) = symMat (k t) (y t) * symMat (k t) (y' t) :=
    fun t => DeRhamReciprocity.F.SymPowerTensorMap.symMul_holds T _ _ _
  ext u w
  simp only [symmetricPowerProductMatrix, Matrix.mul_apply, hm]
  rw [Fintype.prod_sum, ← e.sum_comp, Finset.mul_sum]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [Finset.prod_mul_distrib]
  ring

theorem symmetricPowerProductMatrix_one : symmetricPowerProductMatrix k e (1 : T) (fun _ => 1) = 1 := by
  ext u v
  simp only [symmetricPowerProductMatrix, one_mul, symMat_one_eq, Matrix.one_apply]
  by_cases h : u = v
  · subst h; simp
  · rw [if_neg h]
    have : e u ≠ e v := fun h' => h (e.injective h')
    obtain ⟨t, ht⟩ := Function.ne_iff.mp this
    exact Finset.prod_eq_zero (Finset.mem_univ t) (if_neg ht)

theorem symmetricPowerProductMatrix_map (T' : Type) [CommRing T'] (f : T →+* T') (c : T) (y : Fin s → Matrix (Fin 2) (Fin 2) T) :
    (symmetricPowerProductMatrix k e c y).map f = symmetricPowerProductMatrix k e (f c) (fun t => (y t).map f) := by
  ext u v
  simp only [symmetricPowerProductMatrix, Matrix.map_apply, map_mul, map_prod, ← symMat_map_eq]

theorem prd_diagonal (c : T) (a b : Fin s → T) : symmetricPowerProductMatrix k e c (fun t => Matrix.diagonal ![a t, b t]) =
    Matrix.diagonal fun u => c * ∏ t, a t ^ (k t - (e u t : ℕ)) * b t ^ (e u t : ℕ) := by
  ext u v
  simp only [symmetricPowerProductMatrix, symMat_diag_eq, Matrix.diagonal_apply]
  by_cases h : u = v
  · subst h; simp
  · rw [if_neg h]
    have : e u ≠ e v := fun h' => h (e.injective h')
    obtain ⟨t, ht⟩ := Function.ne_iff.mp this
    rw [Finset.prod_eq_zero (Finset.mem_univ t) (if_neg ht), mul_zero]

end SymmetricPowerMatrix

theorem symPowerProductMultiplicative_holds : SymPowerProductMultiplicative := fun _ _ _ _ k e =>
  ⟨SymmetricPowerMatrix.prd_mul_mul k e, SymmetricPowerMatrix.symmetricPowerProductMatrix_one k e, SymmetricPowerMatrix.symmetricPowerProductMatrix_map k e, SymmetricPowerMatrix.prd_diagonal k e⟩

end DeRhamReciprocity.F.SymmetricPowerProduct
end
end
section

namespace DeRhamReciprocity.F.SymmetricPowerProduct
namespace SymmetricPowerProperties

theorem all_three : SymPowerProductMultiplicative ∧ TensorSymPowerWeights ∧ SymPowerProductWeights := ⟨symPowerProductMultiplicative_holds, tensorSymPowerWeights_holds, symPowerProductWeights_holds⟩

end SymmetricPowerProperties
end DeRhamReciprocity.F.SymmetricPowerProduct

end
section

open scoped Matrix Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement Polynomial

noncomputable section
namespace DeRhamReciprocity.F.SymmetricPowerProductContinuity

section pc
variable {K : Type} [CommRing K] [TopologicalSpace K] [IsTopologicalRing K] {S : Set G}

def HasContinuousCoefficientsOn (F : G → K[X]) (S : Set G) : Prop := ∀ i, ContinuousOn (fun g => (F g).coeff i) S

theorem hasContinuousCoefficientsOn_add {F F' : G → K[X]} (h : HasContinuousCoefficientsOn F S) (h' : HasContinuousCoefficientsOn F' S) : HasContinuousCoefficientsOn (fun g => F g + F' g) S :=
  fun i => by
    simp only [coeff_add]
    exact (h i).add (h' i)

theorem hasContinuousCoefficientsOn_mul {F F' : G → K[X]} (h : HasContinuousCoefficientsOn F S) (h' : HasContinuousCoefficientsOn F' S) : HasContinuousCoefficientsOn (fun g => F g * F' g) S :=
  fun i => by
    simp only [coeff_mul]
    exact continuousOn_finsetSum _ fun x _ => (h x.1).mul (h' x.2)

omit [IsTopologicalRing K] in
theorem hasContinuousCoefficientsOn_C {a : G → K} (h : ContinuousOn a S) : HasContinuousCoefficientsOn (fun g => C (a g)) S := fun i => by
  by_cases hi : i = 0
  · simpa [coeff_C, hi] using h
  · simpa [coeff_C, hi] using (continuousOn_const : ContinuousOn (fun _ : G => (0 : K)) S)

omit [IsTopologicalRing K] in
theorem hasContinuousCoefficientsOn_X : HasContinuousCoefficientsOn (fun _ => (X : K[X])) S := fun _ => continuousOn_const

theorem hasContinuousCoefficientsOn_pow {F : G → K[X]} (h : HasContinuousCoefficientsOn F S) (n : ℕ) : HasContinuousCoefficientsOn (fun g => F g ^ n) S := by
  induction n with
  | zero => intro i; simpa only [pow_zero] using (continuousOn_const : ContinuousOn (fun _ : G => (1 : K[X]).coeff i) S)
  | succ n ih => simpa only [pow_succ] using hasContinuousCoefficientsOn_mul ih h

theorem sym_cont (k : ℕ) {f : G → Matrix (Fin 2) (Fin 2) K} (hf : ContinuousOn f S) (i j : Fin (k + 1)) :
    ContinuousOn (fun g => symMat k (f g) i j) S := by
  have hE : ∀ a b, ContinuousOn (fun g => f g a b) S := fun a b => continuousOn_pi.1 (continuousOn_pi.1 hf a) b
  have h1 := hasContinuousCoefficientsOn_pow (hasContinuousCoefficientsOn_add (hasContinuousCoefficientsOn_C (hE 0 0)) (hasContinuousCoefficientsOn_mul (hasContinuousCoefficientsOn_C (hE 1 0)) hasContinuousCoefficientsOn_X)) (k - j.val)
  have h2 := hasContinuousCoefficientsOn_pow (hasContinuousCoefficientsOn_add (hasContinuousCoefficientsOn_C (hE 0 1)) (hasContinuousCoefficientsOn_mul (hasContinuousCoefficientsOn_C (hE 1 1)) hasContinuousCoefficientsOn_X)) j.val
  exact hasContinuousCoefficientsOn_mul h1 h2 i.val

end pc

section mul
variable {A : Type} [CommRing A] {s D : ℕ} (k : Fin s → ℕ) (e : Fin D ≃ ∀ t, Fin (k t + 1))

def symmetricPowerProduct₂ (y : Fin s → Matrix (Fin 2) (Fin 2) A) : Matrix (Fin D) (Fin D) A :=
  fun u v => ∏ t, symMat (k t) (y t) (e u t) (e v t)

theorem symmetricPowerProduct_mul (y z : Fin s → Matrix (Fin 2) (Fin 2) A) : symmetricPowerProduct₂ k e (y * z) = symmetricPowerProduct₂ k e y * symmetricPowerProduct₂ k e z := by
  have hm' : ∀ t, symMat (k t) (y t * z t) = symMat (k t) (y t) * symMat (k t) (z t) :=
    fun t => SymPowerTensorMap.symMul_holds A _ _ _
  ext u w
  simp only [symmetricPowerProduct₂, Matrix.mul_apply, Pi.mul_apply, hm']
  rw [Fintype.prod_sum, ← e.sum_comp]
  simp only [Finset.prod_mul_distrib]

theorem symmetricPowerProduct_one : symmetricPowerProduct₂ k e (1 : Fin s → Matrix (Fin 2) (Fin 2) A) = 1 := by
  ext u v
  simp only [symmetricPowerProduct₂, Pi.one_apply, SymPowerTensorBasics.symMat_one', Matrix.one_apply]
  by_cases h : u = v
  · subst h; simp
  · rw [if_neg h]
    have : e u ≠ e v := fun h' => h (e.injective h')
    obtain ⟨t, ht⟩ := Function.ne_iff.mp this
    exact Finset.prod_eq_zero (Finset.mem_univ t) (if_neg ht)

end mul
end DeRhamReciprocity.F.SymmetricPowerProductContinuity
end
end
