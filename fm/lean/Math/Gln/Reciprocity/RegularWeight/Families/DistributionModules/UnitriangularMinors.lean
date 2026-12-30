import Gln.Reciprocity.RegularWeight.LinearAlgebra.LUDecomposition.Integrality
import Gln.ForMathlib.Compatibility.MemLp
import Gln.Reciprocity.RegularWeight.Families.Classicality.ClassicalQuotient
import Gln.Reciprocity.RegularWeight.Families.Classicality.TwistedExponents
import Gln.Reciprocity.RegularWeight.Families.Distributions.ConcretePoints
import Gln.Reciprocity.RegularWeight.Families.Distributions.AdicSums
import Gln.Reciprocity.RegularWeight.Families.DistributionModules.Filtration
import Gln.Reciprocity.RegularWeight.Families.DistributionModules.IwahoriCoordinates
import Gln.Reciprocity.RegularWeight.Families.Distributions.TorusContraction
import Gln.Reciprocity.RegularWeight.Families.Classicality.StrictMaps
section

open Matrix Finset ChangeOfWeight.MinorMonomialLattice ChangeOfWeight.IwahoriLUDecomposition

namespace PhiModuleTheory.D.UnitriangularMinors

variable {R : Type*} [CommRing R] {m : ℕ}

def minorSizeIndex (k : Fin m) : Fin m := ⟨m - 1 - k, by omega⟩

theorem card_rows {j k : Fin m} (h : j < k) : (insert j (Ioi k)).card = (minorSizeIndex k : ℕ) + 1 := by
  rw [card_insert_of_notMem (by simp; exact le_of_lt h), Fin.card_Ioi]; rfl

theorem minor_insert_Ioi_eq_entry {U : Matrix (Fin m) (Fin m) R} (hU : IsUni U) {j k : Fin m} (h : j < k)
    (hc : (insert j (Ioi k)).card = (minorSizeIndex k : ℕ) + 1) :
    lastColumnsMinor (minorSizeIndex k).isLt ⟨insert j (Ioi k), hc⟩ U = U j k := by
  have hk : (k : ℕ) < m := k.isLt
  have hjk : (j : ℕ) < k := h
  let g : Fin ((minorSizeIndex k : ℕ) + 1) → Fin m := fun a =>
    if (a : ℕ) = 0 then j else ⟨k + a, by have := a.isLt; simp only [minorSizeIndex] at this; omega⟩
  have g0 : g ⟨0, by omega⟩ = j := by simp only [g]; rfl
  have gv : ∀ a : Fin ((minorSizeIndex k : ℕ) + 1), (a : ℕ) ≠ 0 → ((g a : Fin m) : ℕ) = k + a := by
    intro a ha; simp only [g, ha, if_false]
  have hg : g = sortedEnum ⟨insert j (Ioi k), hc⟩ := by
    refine orderEmbOfFin_unique hc (fun a => ?_) (fun a b hab => ?_)
    · by_cases ha : (a : ℕ) = 0
      · simp only [g, ha, if_true]; exact mem_insert_self _ _
      · refine mem_insert_of_mem (mem_Ioi.2 ?_)
        rw [Fin.lt_def, gv a ha]; omega
    · rw [Fin.lt_def] at hab ⊢
      by_cases ha : (a : ℕ) = 0
      · have hb : (b : ℕ) ≠ 0 := by omega
        rw [gv b hb]; simp only [g, ha, if_true]; omega
      · rw [gv a ha, gv b (by omega)]; omega
  have hl : ∀ a : Fin ((minorSizeIndex k : ℕ) + 1), ((lastColumns (minorSizeIndex k).isLt a : Fin m) : ℕ) = k + a := by
    intro a; simp only [lastColumns, minorSizeIndex]; omega
  unfold lastColumnsMinor
  rw [← hg, det_of_isUpperTriangular]
  · rw [prod_eq_single ⟨0, by omega⟩]
    · simp only [submatrix_apply, g0]
      congr 1; exact Fin.ext (by rw [hl]; simp)
    · intro b _ hb
      have hb0 : (b : ℕ) ≠ 0 := fun e => hb (Fin.ext e)
      simp only [submatrix_apply]
      have : g b = lastColumns (minorSizeIndex k).isLt b := Fin.ext (by rw [gv b hb0, hl])
      rw [this]; exact hU.2 _
    · simp
  · intro a b hab
    have hab' : (b : ℕ) < a := hab
    simp only [submatrix_apply]
    apply hU.1
    show (lastColumns (minorSizeIndex k).isLt b : Fin m) < g a
    rw [Fin.lt_def, gv a (by omega), hl]; omega

def lastRows (k : Fin m) : CardSubset m ((k : ℕ) + 1) :=
  ⟨univ.map ⟨lastColumns k.isLt, lastColumns_injective _⟩, by simp⟩

theorem minor_lastRows_eq_one {U : Matrix (Fin m) (Fin m) R} (hU : IsUni U) (k : Fin m) :
    lastColumnsMinor k.isLt (lastRows k) U = 1 := by
  have hg : lastColumns k.isLt = sortedEnum (lastRows k) :=
    orderEmbOfFin_unique (lastRows k).2 (fun a => mem_map_of_mem _ (mem_univ a))
      (fun a b h => (lastColumns_lt_iff _ a b).2 h)
  unfold lastColumnsMinor
  rw [← hg, det_of_isUpperTriangular]
  · simp [hU.2]
  · intro a b h
    exact hU.1 ((lastColumns_lt_iff _ b a).2 h)

def MonoRep (a : Fin m → ℕ) (f : Matrix (Fin m) (Fin m) R → R) : Prop :=
  ∃ c : Mono a, ∀ U, IsUni U → minorMonomial a c U = f U

theorem rep_one (a : Fin m → ℕ) : MonoRep a (fun _ : Matrix (Fin m) (Fin m) R => (1 : R)) :=
  ⟨fun k _ => lastRows k, fun U hU => by simp [minorMonomial, minor_lastRows_eq_one hU]⟩

theorem rep_mul {a b : Fin m → ℕ} {f g : Matrix (Fin m) (Fin m) R → R} (hf : MonoRep a f)
    (hg : MonoRep b g) : MonoRep (a + b) (fun U => f U * g U) := by
  obtain ⟨c, hc⟩ := hf
  obtain ⟨d, hd⟩ := hg
  refine ⟨fun k => Fin.append (c k) (d k), fun U hU => ?_⟩
  show minorMonomial _ _ U = f U * g U
  rw [← hc U hU, ← hd U hU]
  simp only [minorMonomial, ← prod_mul_distrib]
  refine prod_congr rfl fun k _ => ?_
  show ∏ r : Fin (a k + b k), lastColumnsMinor k.isLt (Fin.append (c k) (d k) r) U = _
  rw [Fin.prod_univ_add]
  simp only [Fin.append_left, Fin.append_right]

theorem rep_pad {a b : Fin m → ℕ} {f : Matrix (Fin m) (Fin m) R → R} (hf : MonoRep a f)
    (h : ∀ k, a k ≤ b k) : MonoRep b f := by
  have h1 := rep_mul hf (rep_one (R := R) (b - a))
  have e : a + (b - a) = b := funext fun k => by simp [Nat.add_sub_cancel' (h k)]
  rw [e] at h1
  simpa only [mul_one] using h1

theorem rep_entry {j k : Fin m} (h : j < k) :
    MonoRep (Pi.single (minorSizeIndex k) 1 : Fin m → ℕ) (fun U : Matrix (Fin m) (Fin m) R => U j k) := by
  have hc : ∀ k' : Fin m, Fin ((Pi.single (minorSizeIndex k) 1 : Fin m → ℕ) k') →
      (insert j (Ioi k)).card = (k' : ℕ) + 1 := by
    intro k' r
    by_cases hk : k' = minorSizeIndex k
    · subst hk; exact card_rows h
    · exfalso; have := r.isLt; simp [hk] at this
  refine ⟨fun k' r => ⟨insert j (Ioi k), hc k' r⟩, fun U hU => ?_⟩
  unfold minorMonomial
  rw [prod_eq_single (minorSizeIndex k)]
  · have h1 : (Pi.single (minorSizeIndex k) 1 : Fin m → ℕ) (minorSizeIndex k) = 1 := by simp
    rw [prod_eq_single ⟨0, by rw [h1]; exact one_pos⟩]
    · exact minor_insert_Ioi_eq_entry hU h _
    · intro r _ hr; exfalso; apply hr; ext
      have h2 : (r : ℕ) < 1 := lt_of_lt_of_eq r.isLt h1
      show (r : ℕ) = 0; omega
    · simp
  · intro k' _ hk
    exact prod_eq_one fun r _ => by exfalso; have := r.isLt; simp [hk] at this
  · simp

theorem rep_pow {a : Fin m → ℕ} {f : Matrix (Fin m) (Fin m) R → R} (hf : MonoRep a f) (n : ℕ) :
    MonoRep (n • a) (fun U => f U ^ n) := by
  induction n with
  | zero => rw [zero_smul]; simp only [pow_zero]; exact rep_one 0
  | succ n ih => rw [succ_nsmul]; simp only [pow_succ]; exact rep_mul ih hf

theorem rep_prod {ι : Type*} (s : Finset ι) (a : ι → Fin m → ℕ)
    (f : ι → Matrix (Fin m) (Fin m) R → R) (h : ∀ i, MonoRep (a i) (f i)) :
    MonoRep (∑ i ∈ s, a i) (fun U => ∏ i ∈ s, f i U) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [sum_empty, prod_empty]; exact rep_one 0
  | insert i s hi ih => rw [sum_insert hi]; simp only [prod_insert hi]; exact rep_mul (h i) ih

theorem rep_monomial {ι : Type*} [Fintype ι] (jj kk : ι → Fin m) (hlt : ∀ i, jj i < kk i)
    (n : ι → ℕ) (a : Fin m → ℕ) (ha : ∀ k : Fin m, (k : ℕ) + 1 < m → ∑ i, n i ≤ a k) :
    MonoRep a (fun U : Matrix (Fin m) (Fin m) R => ∏ i, U (jj i) (kk i) ^ n i) := by
  have h1 := rep_prod (R := R) univ (fun i => n i • (Pi.single (minorSizeIndex (kk i)) 1 : Fin m → ℕ)) _
    (fun i => rep_pow (rep_entry (hlt i)) (n i))
  refine rep_pad h1 fun k => ?_
  rw [Finset.sum_apply]
  simp only [Pi.smul_apply, Pi.single_apply, smul_eq_mul, mul_ite, mul_one, mul_zero]
  by_cases hk : (k : ℕ) + 1 < m
  · refine le_trans (sum_le_sum fun i _ => ?_) (ha k hk)
    split_ifs <;> omega
  · refine (sum_eq_zero fun i _ => ?_).le.trans (Nat.zero_le _)
    rw [if_neg]
    intro e
    have e' := congrArg Fin.val e
    have := hlt i
    rw [Fin.lt_def] at this
    simp only [minorSizeIndex] at e'
    omega

end PhiModuleTheory.D.UnitriangularMinors
end
section

noncomputable section
namespace PhiModuleTheory.D

local instance UnitriangularWeightedDegree.fintype_posRoot (m : ℕ) : Fintype (ChangeOfWeight.UnipotentCoordinates.PositiveRoot m) :=
  inferInstanceAs (Fintype {p : Fin m × Fin m // p.1 < p.2})

namespace UnitriangularWeightedDegree
open ChangeOfWeight ChangeOfWeight.UnipotentCoordinates ChangeOfWeight.GoodLowerTriangular ChangeOfWeight.MinorMonomialLattice ChangeOfWeight.IwahoriLUDecomposition ChangeOfWeight.LowerUpperIntegrality Matrix Finset

theorem sum_positiveRoot_le_wdeg {F : Type} [Field F] {O : Subring F} (L : LocalDataAtP O) (S : Finset L.Emb)
    (J : PositiveRootVariables L S →₀ ℕ) (e : S) : ∑ q : UnipotentCoordinates.PositiveRoot L.m, J (e, q) ≤ weightedDegree (wv L S) J := by
  rw [weightedDegree, Finsupp.sum_fintype _ _ (fun _ => mul_zero _), Fintype.sum_prod_type]
  refine le_trans ?_ (single_le_sum (f := fun e' => ∑ q, wv L S (e', q) * J (e', q))
    (fun _ _ => Nat.zero_le _) (mem_univ e))
  refine sum_le_sum fun q _ => ?_
  have h1 : 1 ≤ wv L S (e, q) := by
    have := q.2
    simp only [wv, UnipotentCoordinates.PositiveRoot.ht]
    rw [Fin.lt_def] at this
    omega
  exact Nat.le_mul_of_pos_left _ h1

theorem prod_umat_pow {R : Type*} [CommRing R] {m : ℕ} (π : R) (s : ℕ) (y : UnipotentCoordinates.PositiveRoot m → R)
    (n : UnipotentCoordinates.PositiveRoot m → ℕ) :
    ∏ q : UnipotentCoordinates.PositiveRoot m, ScaledUnipotentMatrix π s y q.1.1 q.1.2 ^ n q = (∏ q, π ^ (s * q.ht * n q)) * ∏ q, y q ^ n q := by
  rw [← prod_mul_distrib]
  refine prod_congr rfl fun q _ => ?_
  rw [umat_apply_of_lt _ _ _ q.2, mul_pow, ← pow_mul, mul_comm]
  rfl

end UnitriangularWeightedDegree

open ChangeOfWeight ChangeOfWeight.UnipotentCoordinates ChangeOfWeight.GoodLowerTriangular ChangeOfWeight.MinorMonomialLattice ChangeOfWeight.IwahoriLUDecomposition ChangeOfWeight.LowerUpperIntegrality Matrix Finset

theorem clLow : ClLow := by
  intro F _ O _ L s S B _ _ _ β _ μ a hyp _ hinj ha j b₀ hj
  classical
  obtain ⟨c0, J⟩ := j
  have hrep : ∀ e : S, UnitriangularMinors.MonoRep (wMult (μ e))
      (fun U : Matrix (Fin L.m) (Fin L.m) O => ∏ q : UnipotentCoordinates.PositiveRoot L.m, U q.1.1 q.1.2 ^ J (e, q)) :=
    fun e => UnitriangularMinors.rep_monomial (fun q => q.1.1) (fun q => q.1.2) (fun q => q.2) (fun q => J (e, q))
      _ (fun k hk => le_trans (UnitriangularWeightedDegree.sum_positiveRoot_le_wdeg L S J e) (le_trans (le_of_lt hj) (ha e k hk)))
  choose cc hcc using hrep
  let φ : Cos L s → B := fun c => if c = c0 then 1 else 0
  let K : ∀ e : S, Mono (wMult (μ e)) → O := fun e c' =>
    ∏ k, ∏ r, sortedMinor₂ (cc e k r) (c' k r) ((L.τ e).mapMatrix c0.rep)⁻¹
  let z : B := ∏ e : S, algebraMap O B (∏ q : UnipotentCoordinates.PositiveRoot L.m, L.τ e L.ϖp ^ (s * q.ht * J (e, q)))
  refine ⟨z, ?_, ?_⟩
  · exact prod_ne_zero_iff.2 fun e _ => (map_ne_zero_iff _ hinj).2
      (prod_ne_zero_iff.2 fun q _ => pow_ne_zero _ (hyp.hτ e))
  have key : (z • fun p b => if b = b₀ then cosetMonomialValue L s S B (c0, J) p else 0) =
      ∑ C : (∀ e : S, Mono (wMult (μ e))), algebraMap O B (∏ e, K e (C e)) •
        (fun (p : Pt L s S) (b : β) => if b = b₀ then φ (levelCoset s p) *
          ∏ e : S, algebraMap O B (minorMonomial (wMult (μ e)) (C e) (pointMatrixIntegral₂ p e)) else 0) := by
    funext p b
    simp only [Pi.smul_apply, Finset.sum_apply, smul_eq_mul]
    have hc : levelCoset s p = p.1 := Cos.mk_rep p.1
    by_cases hb : b = b₀
    swap
    · simp [hb]
    simp only [hb, if_true, hc]
    by_cases hp : p.1 = c0
    swap
    · simp [cosetMonomialValue, hp, φ]
    have hU : ∀ e : S, ((L.τ e).mapMatrix c0.rep)⁻¹ * pointMatrixIntegral₂ p e = ScaledUnipotentMatrix (L.τ e L.ϖp) s (p.2 e) := by
      intro e
      rw [pointMatrixIntegral₂, hp, ← Matrix.mul_assoc,
        nonsing_inv_mul _ (by rw [det_uni (uni_map' _ c0.rep_uni)]; exact isUnit_one), Matrix.one_mul]
    have h1 : ∀ e : S, algebraMap O B (∏ q : UnipotentCoordinates.PositiveRoot L.m,
        ScaledUnipotentMatrix (L.τ e L.ϖp) s (p.2 e) q.1.1 q.1.2 ^ J (e, q)) =
        ∑ c' : Mono (wMult (μ e)), algebraMap O B (K e c') *
          algebraMap O B (minorMonomial (wMult (μ e)) c' (pointMatrixIntegral₂ p e)) := by
      intro e
      have hh : minorMonomial (wMult (μ e)) (cc e) (ScaledUnipotentMatrix (L.τ e L.ϖp) s (p.2 e)) =
          ∏ q : UnipotentCoordinates.PositiveRoot L.m, ScaledUnipotentMatrix (L.τ e L.ϖp) s (p.2 e) q.1.1 q.1.2 ^ J (e, q) :=
        hcc e _ (isUni_umat _ _ _)
      have hm := minorMonomial_mul_cauchyBinet (wMult (μ e)) (cc e) ((L.τ e).mapMatrix c0.rep)⁻¹ (pointMatrixIntegral₂ p e)
      rw [hU e] at hm
      rw [← hh, hm, map_sum]
      simp only [map_mul, K]
    have hev : cosetMonomialValue L s S B (c0, J) p =
        ∏ e : S, ∏ q : UnipotentCoordinates.PositiveRoot L.m, algebraMap O B (p.2 e q) ^ J (e, q) := by
      rw [cosetMonomialValue, if_pos (show p.1 = (c0, J).1 from hp), Finsupp.prod_fintype _ _ (fun _ => pow_zero _),
        Fintype.prod_prod_type]
    calc z * cosetMonomialValue L s S B (c0, J) p = ∏ e : S, algebraMap O B (∏ q : UnipotentCoordinates.PositiveRoot L.m,
          ScaledUnipotentMatrix (L.τ e L.ϖp) s (p.2 e) q.1.1 q.1.2 ^ J (e, q)) := by
          simp only [z]
          rw [hev, ← prod_mul_distrib]
          refine prod_congr rfl fun e _ => ?_
          rw [UnitriangularWeightedDegree.prod_umat_pow, map_mul]
          simp only [map_prod, map_pow]
      _ = ∏ e : S, ∑ c' : Mono (wMult (μ e)), algebraMap O B (K e c') *
          algebraMap O B (minorMonomial (wMult (μ e)) c' (pointMatrixIntegral₂ p e)) := prod_congr rfl fun e _ => h1 e
      _ = ∑ C : (∀ e : S, Mono (wMult (μ e))), ∏ e : S, algebraMap O B (K e (C e)) *
          algebraMap O B (minorMonomial (wMult (μ e)) (C e) (pointMatrixIntegral₂ p e)) := Fintype.prod_sum _
      _ = _ := sum_congr rfl fun C _ => by
          simp only [φ, if_pos hp, one_mul]
          rw [map_prod, prod_mul_distrib]
  rw [key]
  exact Submodule.sum_mem _ fun C _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨φ, C, b₀, rfl⟩)

end PhiModuleTheory.D
end
end
section

noncomputable section
namespace PhiModuleTheory.D.IwahoriTorusCases
open ChangeOfWeight ChangeOfWeight.UnipotentCoordinates ChangeOfWeight.IwahoriLUDecomposition ChangeOfWeight.LowerUpperIntegrality ChangeOfWeight.GoodLowerTriangular ChangeOfWeight.MinorMonomialLattice Matrix PhiModuleTheory.D.TorusConjugateCoset PhiModuleTheory.D.IwahoriMonoidCharacter PhiModuleTheory.D.MonomialProductSpan

variable {F : Type} [Field F] {O : Subring F} {L : LocalDataAtP O} {s : ℕ} {S : Finset L.Emb}
  {B : Type} [CommRing B] [Algebra O B] (μ : S → Fin L.m → ℤ)

theorem exists_ne_zero_mul_eq_combination_iwahori (hJ : ∀ y, IsUnit (L.ϖp * y + 1)) (hϖ : L.ϖp ∈ nonZeroDivisors L.Op)
    [IsLocalRing O] (hτ : ∀ e, L.τ e L.ϖp ≠ 0) (hτu : ∀ e, ¬ IsUnit (L.τ e L.ϖp))
    [Nontrivial B] (hμ : ∀ e, Antitone (μ e)) {γ : L.IntegralMatrix₂} (hγ : γ ∈ L.IwahoriSet₂) (c : ∀ e : S, Mono (wMult (μ e))) :
    ∃ z : B, z ≠ 0 ∧ ∃ K : (∀ e : S, Mono (wMult (μ e))) → B, ∀ p : Pt L s S,
      z * (((kapPow (A := B) (fun q : S × Fin L.m => μ q.1 q.2.rev) (upt γ p) : Bˣ) : B) *
        monoProd μ B c (ptAct γ p)) = ∑ C, K C * monoProd μ B C p := by
  choose Δ hΔ using fun e : S => iwahori_key (s := s) hJ hϖ hτ hτu hγ (μ e) (hμ e) e (c e)
  refine ⟨1, one_ne_zero, fun C => ∏ e : S, algebraMap O B ((Δ e : O) *
    ∏ k : Fin L.m, ∏ r : Fin (wMult (μ e) k), sortedMinor₂ (c e k r) (C e k r) ((L.τ e).mapMatrix γ)),
    fun p => ?_⟩
  have h1 : ∀ e : S, algebraMap O B ((∏ i, upt γ p (e, i) ^ μ e i.rev : Oˣ) : O) *
      algebraMap O B (minorMonomial (wMult (μ e)) (c e) (pointMatrixIntegral₂ (ptAct γ p) e)) =
      ∑ C' : Mono (wMult (μ e)), algebraMap O B ((Δ e : O) *
        ∏ k : Fin L.m, ∏ r : Fin (wMult (μ e) k), sortedMinor₂ (c e k r) (C' k r) ((L.τ e).mapMatrix γ)) *
          algebraMap O B (minorMonomial (wMult (μ e)) C' (pointMatrixIntegral₂ p e)) := fun e => by
    rw [← map_mul, hΔ e p, minorMonomial_mul_cauchyBinet, Finset.mul_sum, map_sum]
    refine Finset.sum_congr rfl fun C' _ => ?_
    rw [← map_mul, mul_assoc]
  rw [one_mul, kap_split, monoProd, ← Finset.prod_mul_distrib, Finset.prod_congr rfl fun e _ => h1 e,
    Fintype.prod_sum]
  refine Finset.sum_congr rfl fun C _ => ?_
  rw [Finset.prod_mul_distrib, monoProd]

theorem main_tor (hJ : ∀ y, IsUnit (L.ϖp * y + 1)) (hϖ : L.ϖp ∈ nonZeroDivisors L.Op)
    [IsLocalRing O] (hτ : ∀ e, L.τ e L.ϖp ≠ 0) (hτu : ∀ e, ¬ IsUnit (L.τ e L.ϖp)) [IsDomain B]
    (hinj : Function.Injective (algebraMap O B)) {d : Fin L.m → L.Op} {k : ℕ}
    (hd : ∀ i j : Fin L.m, i ≤ j → d j ∣ d i) (hk : ∀ i, d i ∣ L.ϖp ^ k)
    (c : ∀ e : S, Mono (wMult (μ e))) :
    ∃ z : B, z ≠ 0 ∧ ∃ K : (∀ e : S, Mono (wMult (μ e))) → B, ∀ p : Pt L s S,
      z * (((kapPow (A := B) (fun q : S × Fin L.m => μ q.1 q.2.rev) (upt (diagonal d) p) : Bˣ) : B) *
        monoProd μ B c (ptAct (diagonal d) p)) = ∑ C, K C * monoProd μ B C p := by
  refine ⟨∏ e : S, algebraMap O B (minorMonomialLowerChar (wMult (μ e))
      (diagonal (fun i => L.τ e (d i)) * diagonal (fun i => L.τ e (d i)))),
    Finset.prod_ne_zero_iff.2 fun e _ => (map_ne_zero_iff _ hinj).2
      (diagonalCharacter_mul_self_ne_zero e (tau_ne hτ hk e) _),
    fun C => if C = c then ((kapPow (A := B) (fun q : S × Fin L.m => μ q.1 q.2.rev) (unitTor d) : Bˣ) : B) *
      ∏ e : S, algebraMap O B (torC (wMult (μ e)) (c e)
        (fun i => L.τ e (d i)) (fun i => L.τ e (d i))) else 0, fun p => ?_⟩
  have key : (∏ e : S, algebraMap O B (minorMonomialLowerChar (wMult (μ e))
      (diagonal (fun i => L.τ e (d i)) * diagonal (fun i => L.τ e (d i))))) * monoProd μ B c (ptAct (diagonal d) p) =
      (∏ e : S, algebraMap O B (torC (wMult (μ e)) (c e)
        (fun i => L.τ e (d i)) (fun i => L.τ e (d i)))) * monoProd μ B c p := by
    unfold monoProd
    rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun e _ => ?_
    rw [← map_mul, ← map_mul, tor_mono hJ hϖ hτ hτu hd hk p e]
  rw [upt_diagonal_eq_unitTor hJ hϖ hτ hτu hd hk p]
  simp only [ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  rw [mul_left_comm, key, mul_assoc]

end PhiModuleTheory.D.IwahoriTorusCases
end
end
section

noncomputable section
namespace PhiModuleTheory.D
open ChangeOfWeight ChangeOfWeight.UnipotentCoordinates ChangeOfWeight.GoodLowerTriangular PhiModuleTheory.D.TorusConjugateCoset PhiModuleTheory.D.IwahoriMonoidCharacter PhiModuleTheory.D.MonomialProductSpan PhiModuleTheory.D.IwahoriTorusCases

theorem clSt : ClSt := by
  intro F _ O _ L s S B _ _ _ β _ _ μ R hH hμ hinj
  refine ⟨fun γ hγ r hr => assemble μ R γ (cosAct L r γ)
      (fun p => cosetReduction_pointAction_of_mem_monoid hH.hJ hH.hϖ hr (mem_Dl_of_mem_IwS hγ) p)
      (fun c => exists_ne_zero_mul_eq_combination_iwahori μ hH.hJ hH.hϖ hH.hτ hH.hτu hμ hγ c), fun g hg r hr => ?_, fun r hr => ?_⟩
  · obtain ⟨d, k, hd, hk, rfl⟩ := hg
    exact assemble μ R _ (cosAct L r (Matrix.diagonal d))
      (fun p => cosetReduction_pointAction_of_mem_monoid hH.hJ hH.hϖ hr (mem_Dl_of_mem_TpS ⟨d, k, hd, hk, rfl⟩) p)
      (fun c => main_tor μ hH.hJ hH.hϖ hH.hτ hH.hτu hinj hd hk c)
  · exact assemble μ R L.t0 torusConjCoset (fun p => cosetReduction_succ_pointAction_torus hH.hϖ hr p)
      (fun c => main_tor μ hH.hJ hH.hϖ hH.hτ hH.hτu hinj (d := fun i => L.ϖp ^ (L.m - 1 - (i : ℕ)))
        (k := L.m - 1) (fun i j h => pow_dvd_pow _ (Nat.sub_le_sub_left h _))
        (fun i => pow_dvd_pow _ (Nat.sub_le _ _)) c)

end PhiModuleTheory.D
end
end
section

noncomputable section
namespace PhiModuleTheory.D.MonomialClassicalSubspace
open ChangeOfWeight ChangeOfWeight.UnipotentCoordinates ChangeOfWeight.TateRestrictedSeries ChangeOfWeight.GoodLowerTriangular ChangeOfWeight.MinorMonomialLattice

theorem minorMonomial_mapMatrix {m : ℕ} {R R' : Type*} [CommRing R] [CommRing R'] (f : R →+* R') (a : Fin m → ℕ)
    (c : Mono a) (g : Matrix (Fin m) (Fin m) R) : minorMonomial a c (f.mapMatrix g) = f (minorMonomial a c g) := by
  simp only [minorMonomial, lastColumnsMinor, map_prod, RingHom.map_det]
  rfl

theorem mapMatrix_umat {m : ℕ} {R R' : Type*} [CommRing R] [CommRing R'] (f : R →+* R') (ϖ : R) (s : ℕ)
    (y : UnipotentCoordinates.PositiveRoot m → R) : f.mapMatrix (ScaledUnipotentMatrix ϖ s y) = ScaledUnipotentMatrix (f ϖ) s (fun q => f (y q)) := by
  ext i j
  simp only [ScaledUnipotentMatrix, upperPowerConj, UnitriangularOfCoords, RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply, map_mul, map_pow]
  split_ifs <;> simp

section
variable {F : Type} [Field F] {O : Subring F} (L : LocalDataAtP O) (s : ℕ) (S : Finset L.Emb)

def cosetPolynomialMatrix (c : Cos L s) (e : S) : Matrix (Fin L.m) (Fin L.m) (MvPolynomial (PositiveRootVariables L S) O) :=
  (MvPolynomial.C.comp (L.τ e)).mapMatrix c.rep *
    ScaledUnipotentMatrix (MvPolynomial.C (L.τ e L.ϖp)) s (fun q => MvPolynomial.X (e, q))

theorem eval_cosetPolynomialMatrix (p : Pt L s S) (e : S) :
    (MvPolynomial.eval fun v : PositiveRootVariables L S => p.2 v.1 v.2).mapMatrix (cosetPolynomialMatrix L s S p.1 e) = pointMatrixIntegral₂ p e := by
  rw [cosetPolynomialMatrix, map_mul, mapMatrix_umat]
  simp only [MvPolynomial.eval_C, MvPolynomial.eval_X, pointMatrixIntegral₂]
  congr 1
  ext i j
  simp

def cosetMinorPolynomial (μ : S → Fin L.m → ℤ) (ch : ∀ e : S, Mono (wMult (μ e))) (c : Cos L s) :
    MvPolynomial (PositiveRootVariables L S) O :=
  ∏ e : S, minorMonomial (wMult (μ e)) (ch e) (cosetPolynomialMatrix L s S c e)

theorem eval_cosetMinorPolynomial (μ : S → Fin L.m → ℤ) (ch : ∀ e : S, Mono (wMult (μ e))) (p : Pt L s S) :
    MvPolynomial.eval (fun v : PositiveRootVariables L S => p.2 v.1 v.2) (cosetMinorPolynomial L s S μ ch p.1) =
      ∏ e : S, minorMonomial (wMult (μ e)) (ch e) (pointMatrixIntegral₂ p e) := by
  simp only [cosetMinorPolynomial, map_prod, ← minorMonomial_mapMatrix, eval_cosetPolynomialMatrix]
end

section
variable {F : Type} [Field F] {O : Subring F} (L : LocalDataAtP O) (s : ℕ) (S : Finset L.Emb)

def cosetChangeLevel (r : ℕ) (c : Cos L s) : Cos L r := Quotient.mk (cosSetoid L r) ⟨c.rep, c.rep_uni⟩

theorem rows_clV {A : Type} [CommRing A] (ϖ : A) (B : Type) [CommRing B] [Algebra A B] [Algebra O B]
    (β : Type) [DecidableEq β] (μ : S → Fin L.m → ℤ) (r : ℕ) (hfin : Finite (Cos L s)) :
    ∀ f ∈ clV (s := s) (S := S) B β μ r, ∃ T, Rows ϖ (cosetMonomialValue L s S B) f T := by
  classical
  rintro f ⟨φ, ch, b₀, rfl⟩
  have := Fintype.ofFinite (Cos L s)
  set P := cosetMinorPolynomial L s S μ ch with hP
  refine ⟨fun lb => if lb.2 = b₀ then φ (cosetChangeLevel L s r lb.1.1) * algebraMap O B ((P lb.1.1).coeff lb.1.2) else 0,
    IsNull.of_support (Finset.univ.biUnion fun c => (P c).support.image fun m => ((c, m), b₀)) ?_,
    fun p b => ?_⟩
  · rintro ⟨⟨c, m⟩, b⟩ hj
    dsimp only
    split_ifs with hb
    · subst hb
      rw [CompatibilityTheory.MvPolynomial.notMem_support_iff.1 (fun hm => hj (Finset.mem_biUnion.2
        ⟨c, Finset.mem_univ _, Finset.mem_image.2 ⟨m, hm, rfl⟩⟩)), map_zero, mul_zero]
    · rfl
  · have hS : ∀ l ∉ (P p.1).support.image (fun m => (p.1, m)),
        (if b = b₀ then φ (cosetChangeLevel L s r l.1) * algebraMap O B ((P l.1).coeff l.2) else 0) *
          cosetMonomialValue L s S B l p = 0 := by
      rintro ⟨c, m⟩ hl
      by_cases hc : p.1 = c
      · subst hc
        split_ifs with hb
        · rw [CompatibilityTheory.MvPolynomial.notMem_support_iff.1 (fun hm => hl (Finset.mem_image.2 ⟨m, hm, rfl⟩)),
            map_zero, mul_zero, zero_mul]
        · rw [zero_mul]
      · simp only [cosetMonomialValue, if_neg hc, mul_zero]
    convert isLimSum_of_support _ hS using 1
    rw [Finset.sum_image (fun m _ m' _ h => congrArg Prod.snd h)]
    show (if b = b₀ then _ else 0) = _
    split_ifs with hb
    · rw [← map_prod, ← eval_cosetMinorPolynomial L s S μ ch p, CompatibilityTheory.MvPolynomial.eval_eq, map_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun m _ => ?_
      simp only [cosetMonomialValue, Finsupp.prod, map_mul, map_prod, map_pow, mul_assoc]
      rfl
    · simp
end

section
variable {F : Type} [Field F] {O : Subring F} {L : LocalDataAtP O} {s : ℕ} {S : Finset L.Emb}

theorem inContractedUnipotent_succ (hϖ : L.ϖp ∈ nonZeroDivisors L.Op) {r : ℕ} {v : L.IntegralMatrix₂} (h : InContractedUnipotent L.ϖp (r + 1) v) :
    InContractedUnipotent L.ϖp r v := by
  rw [inContractedUnipotent_iff hϖ] at h ⊢
  refine ⟨h.1, fun i j hij => Ideal.mem_span_singleton.2 (dvd_trans (pow_dvd_pow _ ?_)
    (Ideal.mem_span_singleton.1 (h.2 i j hij)))⟩
  exact Nat.mul_le_mul_right _ (Nat.le_succ r)

def down (hϖ : L.ϖp ∈ nonZeroDivisors L.Op) (r : ℕ) : Cos L (r + 1) → Cos L r :=
  Quotient.lift (fun n => Quotient.mk (cosSetoid L r) n) fun _ _ h => Quotient.sound (inContractedUnipotent_succ hϖ h)

theorem clV_succ (hϖ : L.ϖp ∈ nonZeroDivisors L.Op) (B : Type) [CommRing B] [Algebra O B] (β : Type)
    [DecidableEq β] (μ : S → Fin L.m → ℤ) (r : ℕ) :
    clV (s := s) (S := S) B β μ r ⊆ clV (s := s) (S := S) B β μ (r + 1) := by
  rintro f ⟨φ, ch, b₀, rfl⟩
  exact ⟨fun c => φ (down hϖ r c), ch, b₀, rfl⟩

theorem clV_mono (hϖ : L.ϖp ∈ nonZeroDivisors L.Op) (B : Type) [CommRing B] [Algebra O B] (β : Type)
    [DecidableEq β] (μ : S → Fin L.m → ℤ) {r r' : ℕ} (h : r ≤ r') :
    clV (s := s) (S := S) B β μ r ⊆ clV (s := s) (S := S) B β μ r' := by
  induction h with
  | refl => exact le_rfl
  | step _ ih => exact ih.trans (clV_succ hϖ B β μ _)
end

end PhiModuleTheory.D.MonomialClassicalSubspace
end
end
section

noncomputable section
namespace PhiModuleTheory.D
open ChangeOfWeight ChangeOfWeight.UnipotentCoordinates ChangeOfWeight.TateRestrictedSeries ChangeOfWeight.GoodLowerTriangular ChangeOfWeight.MinorMonomialLattice

namespace AnnihilatorStability

theorem isStableSubmodule_of_generators {F : Type} [Field F] {O : Subring F} {L : LocalDataAtP O} {A : Type} [CommRing A]
    (M : ProfiniteCoefficientModule A L.IwahoriTorusMonoid) (N : Submodule A M.X)
    (hg : ∀ γ : L.IwahoriTorusMonoid, γ.1 ∈ L.IwahoriSet₂ ∪ L.TpS → ∀ x ∈ N, M.act γ x ∈ N) : IsStableSubmodule₅ M N := by
  rintro ⟨g, hg'⟩
  refine Submonoid.closure_induction (motive := fun g hg' => ∀ v ∈ N, M.act ⟨g, hg'⟩ v ∈ N)
    (fun x hx => hg ⟨x, Submonoid.subset_closure hx⟩ hx) ?_ ?_ hg'
  · intro v hv
    have h1 : (⟨1, Submonoid.one_mem _⟩ : L.IwahoriTorusMonoid) = 1 := rfl
    rw [h1, map_one]
    exact hv
  · intro x y hx hy ihx ihy v hv
    have h1 : (⟨x * y, Submonoid.mul_mem _ hx hy⟩ : L.IwahoriTorusMonoid) = ⟨x, hx⟩ * ⟨y, hy⟩ := rfl
    rw [h1, map_mul, Module.End.mul_apply]
    exact ihx _ (ihy v hv)

theorem annihilator_anti₂ {A : Type} [CommRing A] {Δ : Type} [Monoid Δ] (ϖ : A) {B : Type} [CommRing B]
    [Algebra A B] {J P β : Type} (ev : J → P → B) (M : ProfiniteCoefficientModule A Δ) (ε : M.X ≃ₗ[A] (J × β → B))
    {𝒱 𝒱' : Set (P → β → B)} (h : 𝒱 ⊆ 𝒱') : AnnihilatorDistributions ϖ ev M ε 𝒱' ⊆ AnnihilatorDistributions ϖ ev M ε 𝒱 :=
  fun _ hx f hf T hT => hx f (h hf) T hT

theorem rows_single {A : Type} [CommRing A] (ϖ : A) {B : Type} [CommRing B] [Algebra A B] {J P β : Type}
    [DecidableEq J] [DecidableEq β] (ev : J → P → B) (j : J) (b₀ : β) :
    Rows ϖ ev (fun p b => if b = b₀ then ev j p else 0) (fun l => if l = (j, b₀) then 1 else 0) := by
  refine ⟨IsNull.of_support {(j, b₀)} fun l hl => if_neg (by simpa using hl), fun p b => ?_⟩
  have hS : ∀ l ∉ ({j} : Finset J), (if (l, b) = (j, b₀) then (1 : B) else 0) * ev l p = 0 :=
    fun l hl => by rw [if_neg (fun h => hl (Finset.mem_singleton.2 (Prod.ext_iff.1 h).1)), zero_mul]
  convert isLimSum_of_support _ hS using 1
  rw [Finset.sum_singleton]
  by_cases hb : b = b₀ <;> simp [hb]

theorem pair_single {A : Type} [CommRing A] (ϖ : A) {B : Type} [CommRing B] [Algebra A B] {J β : Type}
    [DecidableEq J] [DecidableEq β] (hc : IsAdicComplete (Ideal.span {algebraMap A B ϖ}) B) (j : J) (b₀ : β)
    (x : J × β → B) : pair ϖ (fun l => if l = (j, b₀) then 1 else 0) x = x (j, b₀) := by
  have := hc
  rw [pair, nsum_eq_sum_of_support_subset {(j, b₀)} fun l hl => by rw [if_neg (by simpa using hl), zero_mul]]
  simp

end AnnihilatorStability

open AnnihilatorStability in
theorem classicalQuotientSmallSlope_of_hypotheses (h1 : SmK) (h2 : ChainK) (h3 : AnnihilatorProperties) (h4 : ClSt) (h5 : ClLow) (h6 : SubQ) : ClassicalQuotientSmallSlope := by
  intro F _ O _ L s S A _ ϖ 𝔪 B _ _ _ _ β _ _ μ R K M ε Tp _ U 𝔇 t u p a h e hL hμ hinj ϖO hϖO _ hK hM
    hRep ht0 hD hcls hgap htf hha hu he hp
  classical
  have hπ : algebraMap A B ϖ ≠ 0 := fun h0 => one_ne_zero (htf 1 (by rw [h0, zero_mul]))
  have hid := PositiveRootVariablesFinite.ident_c L s S hK.cpl hπ hϖO
  obtain ⟨hsub, hlowA, hact⟩ := h3 A L.IwahoriTorusMonoid ϖ 𝔪 B (CosetMonomialIndex L s S) (Pt L s S) β (fun jb => monomialWeightedDegree₂ L s S jb.1)
    (cosetMonomialValue L s S B) K M ε hK hM hid
  have hrows : ∀ r, ∀ f ∈ clV (s := s) (S := S) B β μ r, ∃ T, Rows ϖ (cosetMonomialValue L s S B) f T :=
    fun r => MonomialClassicalSubspace.rows_clV L s S ϖ B β μ r hL.fin
  have hst := h4 F O L s S B β μ R hL hμ hinj
  choose Nr hNr using fun r => hsub (clV (s := s) (S := S) B β μ (min r s))
  have hmem : ∀ r x, x ∈ Nr r ↔ x ∈ AnnihilatorDistributions ϖ (cosetMonomialValue L s S B) M ε (clV (s := s) (S := S) B β μ (min r s)) :=
    fun r x => by rw [← (hNr r).1]; rfl
  have hstb : ∀ r, IsStableSubmodule₅ M (Nr r) := by
    intro r
    refine isStableSubmodule_of_generators M (Nr r) fun γ hγ x hx => ?_
    rw [hmem] at hx ⊢
    refine hact γ (ptAct γ.1) (clW B β μ R γ.1) (hRep γ) _ _ (hrows _) ?_ x hx
    rcases hγ with hγ | hγ
    · exact hst.1 γ.1 hγ (min r s) (min_le_right _ _)
    · exact hst.2.1 γ.1 hγ (min r s) (min_le_right _ _)
  have ht0s : ∀ r < s, ∀ x ∈ Nr r, M.act ⟨L.t0, L.t0_mem⟩ x ∈ Nr (r + 1) := by
    intro r hr x hx
    rw [hmem] at hx ⊢
    rw [min_eq_left hr.le] at hx
    rw [min_eq_left (Nat.succ_le_of_lt hr)]
    exact hact ⟨L.t0, L.t0_mem⟩ (ptAct L.t0) (clW B β μ R L.t0) (hRep _) _ _ (hrows _)
      (hst.2.2 r hr) x hx
  have hchain : ∀ r < s, ∀ δ, 𝔇.cls δ = t → ∀ x ∈ Nr r, M.act δ x ∈ Nr (r + 1) := by
    intro r hr δ hδ x hx
    obtain ⟨k, k', hk, hk', rfl⟩ := (hD.2.1 δ).1 hδ
    rw [map_mul, map_mul, Module.End.mul_apply, Module.End.mul_apply]
    exact hstb (r + 1) k _ (ht0s r hr _ (hstb r k' x hx))
  have hmono : ∀ r < s, Nr (r + 1) ≤ Nr r := by
    intro r _ x hx
    rw [hmem] at hx ⊢
    exact annihilator_anti₂ ϖ _ M ε (MonomialClassicalSubspace.clV_mono hL.hϖ B β μ (min_le_min_right s (Nat.le_succ r))) hx
  have hlow : ∀ x ∈ Nr s, ∀ j : CosetMonomialIndex L s S × β, monomialWeightedDegree₂ L s S j.1 < a → ε x j = 0 := by
    rintro x hx ⟨jm, b₀⟩ hj
    rw [hmem, min_self] at hx
    obtain ⟨z, hz, hzm⟩ := h5 F O L s S B β μ a hL hμ hinj hgap jm b₀ hj
    have := hlowA _ (hrows s) x hx _ z hz hzm _ (rows_single ϖ (cosetMonomialValue L s S B) jm b₀)
    rwa [pair_single ϖ hK.cpl] at this
  have hsm := h1 A L.IwahoriTorusMonoid ϖ 𝔪 B (CosetMonomialIndex L s S × β) (fun jb => monomialWeightedDegree₂ L s S jb.1) K M ε (Nr s) (hstb s) Tp U 𝔇 t
    ⟨L.t0, L.t0_mem⟩ u p a h e hK hM hD htf hha hu he hp ht0 (fun x hx => (hNr s).2 ϖ x hπ hx) hlow
  refine ⟨Nr 0, hstb 0, ?_, h2 A L.IwahoriTorusMonoid Tp U 𝔇 t u ϖ p h e s M Nr hstb _ hu he hp hmono hchain
    (fun _ hP => hP) (Gen.base hsm), h6 A L.IwahoriTorusMonoid M (Nr 0) (hstb 0)⟩
  rw [(hNr 0).1, Nat.zero_min]

end PhiModuleTheory.D
end
end
section

noncomputable section
namespace PhiModuleTheory.D

theorem classicalQuotientSmallSlope_holds : ClassicalQuotientSmallSlope := classicalQuotientSmallSlope_of_hypotheses smK chainK annK clSt clLow subQ

end PhiModuleTheory.D
end
end
section

namespace PhiModuleTheory.D
theorem conK : MatrixCocycleKernels := conK_of_cosetActions iwahoriCosetAnalyticAction_holds torAn
example : KapAlg := kapAlg
example : ClLow := clLow
example : ClSt := clSt
example : ClassicalQuotientSmallSlope := classicalQuotientSmallSlope_holds
example : FinitenessPassesToQuotient := finitenessPassesToQuotient_holds
example : QuotientFiber := quotientFiber_holds
end PhiModuleTheory.D
end
