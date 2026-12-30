import Gln.Functoriality.SmallRank.PadicHodgeTheory.PotentialDiagonalisability.SwissCheeseGaussNorms
import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.SemistableDeformations.PurityStatements
import Gln.Functoriality.SmallRank.PadicHodgeTheory.AdmissibleRepresentations.UnramifiedCrystalline
import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.SemistableFamilies.TangentDimensionCount
import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.SemistableDeformations.UniqueMinimalPrime
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.WeilDeligne.SymmetricPowerMatrix
section

open scoped Matrix
open Polynomial

namespace SemistableCompatibility.SwissCheesePullback
noncomputable section
variable {p : ℕ} [Fact p.Prime]

def pull {Y : Type} (𝒜 : Subalgebra (PadicHodge.Qp p) (Y → ℂ_[p])) : Subalgebra (PadicHodge.Qp p) (Y → PadicHodge.Qp p) :=
  𝒜.comap (AlgHom.compLeft (Algebra.ofId (PadicHodge.Qp p) ℂ_[p]) Y)

theorem mem_pull {Y : Type} (𝒜 : Subalgebra (PadicHodge.Qp p) (Y → ℂ_[p])) (f : Y → PadicHodge.Qp p) :
    f ∈ pull 𝒜 ↔ (fun x => ((f x : PadicHodge.Qp p) : ℂ_[p])) ∈ 𝒜 := Iff.rfl

theorem poly_mem {Y : Type} (𝒜 : Subalgebra (PadicHodge.Qp p) (Y → ℂ_[p])) {c : Y → PadicHodge.Qp p}
    (hc : c ∈ pull 𝒜) (q : (PadicHodge.Qp p)[X]) : (fun x => q.eval (c x)) ∈ pull 𝒜 := by
  induction q using Polynomial.induction_on with
  | C a =>
    have : (fun x => (C a).eval (c x)) = algebraMap (PadicHodge.Qp p) (Y → PadicHodge.Qp p) a := by
      funext x; simp
    rw [this]; exact Subalgebra.algebraMap_mem _ _
  | add f g hf hg =>
    have : (fun x => (f + g).eval (c x)) = (fun x => f.eval (c x)) + fun x => g.eval (c x) := by
      funext x; simp
    rw [this]; exact add_mem hf hg
  | monomial k a h =>
    have : (fun x => (C a * X ^ (k + 1)).eval (c x)) = (fun x => (C a * X ^ k).eval (c x)) * c := by
      funext x; simp [pow_succ, mul_assoc]
    rw [this]; exact mul_mem h hc

def coeffNormSum (q : (PadicHodge.Qp p)[X]) : ℝ := ∑ k ∈ Finset.range (q.natDegree + 1), ‖q.coeff k‖

theorem eval_le (q : (PadicHodge.Qp p)[X]) {s : PadicHodge.Qp p} (hs : ‖s‖ ≤ 1) : ‖q.eval s‖ ≤ coeffNormSum q := by
  rw [eval_eq_sum_range]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ => ?_)
  rw [norm_mul, norm_pow]
  exact mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) hs)

variable {n : ℕ}
def linearPathFromOne (Y : Matrix (Fin n) (Fin n) (PadicHodge.Qp p)) : Matrix (Fin n) (Fin n) (PadicHodge.Qp p)[X] :=
  1 + (X : (PadicHodge.Qp p)[X]) • (Y - 1).map C

theorem pth_eval (Y : Matrix (Fin n) (Fin n) (PadicHodge.Qp p)) (s : PadicHodge.Qp p) :
    (linearPathFromOne Y).map (eval s) = 1 + s • (Y - 1) := by
  ext i j
  by_cases h : i = j <;> simp [linearPathFromOne, h] <;> ring

section dom
variable {E : PadicHodge.PadicCoeffField p} {A : Type} [CommRing A] [Algebra ℤ_[p] A] (S : PadicHodge.Dom E A)
def scD : S.X → PadicHodge.Qp p := fun x => ((S.pt x S.s : PadicHodge.OE (S.fld x)) : PadicHodge.Qp p)

theorem sc_mem : scD S ∈ pull S.𝒜 := S.mem S.s

theorem sc_le (x : S.X) : ‖scD S x‖ ≤ 1 := (S.pt x S.s).2.2

theorem sc0 : scD S S.x0 = 0 := by simp [scD, S.s0]

theorem sc1 : scD S S.x1 = 1 := by simp [scD, S.s1]

theorem inv_pt {z : PadicHodge.Qp p} {N M : ℕ} {z' : PadicHodge.OE E} (e : z'.1 = p ^ M * z) {w : A}
    (hw : w * (p ^ M * S.s - S.o z') = p ^ (N + M)) (x : S.X) :
    ((S.pt x w : PadicHodge.OE (S.fld x)) : PadicHodge.Qp p) * (scD S x - z) = p ^ N := by
  have h1 := congrArg (fun a => ((S.pt x a : PadicHodge.OE (S.fld x)) : PadicHodge.Qp p)) hw
  have h2 : S.pt x (S.o z') = PadicHodge.inc (S.le x) z' := by rw [← AlgHom.comp_apply, S.pt_o]
  simp only [map_mul, map_sub, map_pow, map_natCast, h2] at h1
  push_cast at h1
  have h3 : ((PadicHodge.inc (S.le x) z' : PadicHodge.OE (S.fld x)) : PadicHodge.Qp p) = z'.1 := rfl
  rw [h3, e] at h1
  have hp : (p : PadicHodge.Qp p) ^ M ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero)
  apply mul_right_cancel₀ hp
  unfold scD
  linear_combination h1

theorem prod_inv (N : ℕ) (R : Multiset (PadicHodge.Qp p))
    (hR : ∀ z ∈ R, ∃ w : S.X → PadicHodge.Qp p, w ∈ pull S.𝒜 ∧ ∀ x, ‖w x‖ ≤ 1 ∧ w x * (scD S x - z) = p ^ N) :
    (∀ x, (R.map fun z => scD S x - z).prod ≠ 0) ∧
    (fun x => ((R.map fun z => scD S x - z).prod)⁻¹) ∈ pull S.𝒜 ∧
    ∀ x, ‖((R.map fun z => scD S x - z).prod)⁻¹‖ ≤ ((‖(p : PadicHodge.Qp p)‖ ^ N)⁻¹) ^ Multiset.card R := by
  have hp : (p : PadicHodge.Qp p) ^ N ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero)
  induction R using Multiset.induction_on with
  | empty =>
    refine ⟨fun x => by simp, ?_, fun x => by simp⟩
    simp only [Multiset.map_zero, Multiset.prod_zero, inv_one]
    exact one_mem _
  | cons z R ih =>
    obtain ⟨a, b, c⟩ := ih fun y hy => hR y (Multiset.mem_cons_of_mem hy)
    obtain ⟨w, wm, hw⟩ := hR z (Multiset.mem_cons_self _ _)
    have nz : ∀ x, scD S x - z ≠ 0 := fun x h => hp (by rw [← (hw x).2, h, mul_zero])
    have iv : ∀ x, (scD S x - z)⁻¹ = ((p : PadicHodge.Qp p) ^ N)⁻¹ * w x := fun x => by
      rw [← (hw x).2, mul_inv, mul_comm (w x)⁻¹, mul_assoc, inv_mul_cancel₀ (fun h => nz x (by
        have := (hw x).2; rw [h, zero_mul] at this; exact absurd this.symm hp)), mul_one]
    refine ⟨fun x => by
      simp only [Multiset.map_cons, Multiset.prod_cons]; exact mul_ne_zero (nz x) (a x), ?_, fun x => ?_⟩
    · have e : (fun x => ((((z ::ₘ R).map fun y => scD S x - y).prod)⁻¹)) =
          (((p : PadicHodge.Qp p) ^ N)⁻¹ • w) * fun x => ((R.map fun y => scD S x - y).prod)⁻¹ := by
        funext x; simp [iv x]; ring
      rw [e]; exact mul_mem (Subalgebra.smul_mem _ wm _) b
    · simp only [Multiset.map_cons, Multiset.prod_cons, mul_inv, norm_mul, Multiset.card_cons, pow_succ]
      rw [iv x, norm_mul, norm_inv, norm_pow, mul_comm _ ((‖(p : PadicHodge.Qp p)‖ ^ N)⁻¹)]
      refine mul_le_mul (mul_le_of_le_one_right (by positivity) (hw x).1) (c x) (norm_nonneg _) (by positivity)
end dom

end
end SemistableCompatibility.SwissCheesePullback
end
section

open scoped Matrix
open Polynomial Filter Topology

namespace SemistableCompatibility.SwissCheesePathDeterminant
noncomputable section
open SemistableCompatibility.SwissCheesePullback
variable {p : ℕ} [Fact p.Prime] {n : ℕ}

theorem entLe {δ : ℝ} (d0 : 0 ≤ δ) (A B : Matrix (Fin n) (Fin n) (PadicHodge.Qp p)) (hA : ∀ i j, ‖A i j‖ ≤ δ)
    (hB : ∀ i j, ‖B i j‖ ≤ 1) (i j : Fin n) : ‖(A * B) i j‖ ≤ δ := by
  rw [Matrix.mul_apply]
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg d0 fun k _ => ?_
  rw [norm_mul]
  exact (mul_le_mul (hA i k) (hB k j) (norm_nonneg _) d0).trans_eq (mul_one δ)

theorem small (H0 : Subgroup (PadicHodge.Γ p)) (ρ : PadicHodge.LRep p n) (hr : PadicHodge.IsRepL H0 ρ) (hi : PadicHodge.IsIntegralRepOn H0 ρ)
    {δ : ℝ} (d0 : 0 < δ) : ∃ U : Subgroup (PadicHodge.Γ p), IsOpen (U : Set (PadicHodge.Γ p)) ∧ U ≤ H0 ∧
      ∀ g ∈ U, ∀ i j, ‖((ρ g).val - 1) i j‖ ≤ δ := by
  obtain ⟨op, hom, cont⟩ := hr
  have r1 : ρ 1 = 1 := by
    have := hom 1 H0.one_mem 1 H0.one_mem
    rw [one_mul] at this
    exact mul_eq_left.1 this.symm
  let U : Subgroup (PadicHodge.Γ p) :=
    { carrier := {g | g ∈ H0 ∧ ∀ i j, ‖((ρ g).val - 1) i j‖ ≤ δ}
      one_mem' := ⟨H0.one_mem, fun i j => by simp [r1, d0.le]⟩
      mul_mem' := fun {a b} ha hb => ⟨H0.mul_mem ha.1 hb.1, by
        rw [hom a ha.1 b hb.1]
        have e : (ρ a * ρ b).val - 1 = ((ρ a).val - 1) * (ρ b).val + ((ρ b).val - 1) := by
          rw [Units.val_mul, sub_mul, one_mul, sub_add_sub_cancel]
        intro i j
        rw [e, Matrix.add_apply]
        exact (IsUltrametricDist.norm_add_le_max _ _).trans
          (max_le (entLe d0.le _ _ ha.2 (hi b hb.1) i j) (hb.2 i j))⟩
      inv_mem' := fun {a} ha => ⟨H0.inv_mem ha.1, by
        have h2 : ρ a * ρ a⁻¹ = 1 := by rw [← hom _ ha.1 _ (H0.inv_mem ha.1), mul_inv_cancel, r1]
        have e : (ρ a⁻¹).val - 1 = -(((ρ a).val - 1) * (ρ a⁻¹).val) := by
          rw [sub_mul, ← Units.val_mul, h2]; simp
        intro i j
        rw [e, Matrix.neg_apply, norm_neg]
        exact entLe d0.le _ _ ha.2 (hi _ (H0.inv_mem ha.1)) i j⟩ }
  have hc : ContinuousAt (fun g => (ρ g).val) 1 := cont.continuousAt (op.mem_nhds H0.one_mem)
  have t : ∀ i j, ∀ᶠ g in 𝓝 (1 : PadicHodge.Γ p), ‖((ρ g).val - 1) i j‖ ≤ δ := fun i j => by
    have c2 : ContinuousAt (fun g => ((ρ g).val - 1) i j) 1 :=
      (continuous_id.matrix_elem i j).continuousAt.comp (hc.sub continuousAt_const)
    have v : ((ρ 1).val - 1) i j = 0 := by simp [r1]
    filter_upwards [c2 (Metric.closedBall_mem_nhds _ d0)] with g hg
    simp only [Set.mem_preimage, Metric.mem_closedBall, dist_eq_norm] at hg
    rwa [v, sub_zero] at hg
  have nh : (U : Set (PadicHodge.Γ p)) ∈ 𝓝 (1 : PadicHodge.Γ p) := by
    filter_upwards [op.mem_nhds H0.one_mem, eventually_all.2 fun i => eventually_all.2 fun j => t i j]
      with g h1 h2 using ⟨h1, h2⟩
  exact ⟨U, Subgroup.isOpen_of_mem_nhds U nh, fun g hg => hg.1, fun g hg => hg.2⟩

theorem ev_pow {c : ℝ} (hc : 0 < c) : ∀ᶠ k in atTop, ‖(p : PadicHodge.Qp p)‖ ^ k ≤ c := by
  have h0 : ‖(p : PadicHodge.Qp p)‖ < 1 := PadicHodge.npQ (p := p) ▸ PadicHodge.norm_p_lt
  exact (tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg _) h0).eventually (ge_mem_nhds hc)

theorem pth_det (Y : Matrix (Fin n) (Fin n) (PadicHodge.Qp p)) (s : PadicHodge.Qp p) :
    (linearPathFromOne Y).det.eval s = (1 + s • (Y - 1)).det := by
  rw [← pth_eval, ← coe_evalRingHom, RingHom.map_det]; rfl

theorem fam_data (Y : GL (Fin n) (PadicHodge.Qp p)) : ∃ (A : Type) (_ : CommRing A) (_ : Algebra ℤ_[p] A)
    (E : PadicHodge.PadicCoeffField p) (S : PadicHodge.Dom E A) (Dn : S.X → PadicHodge.Qp p) (C : ℝ),
    (∀ x, Dn x * (linearPathFromOne Y.val).det.eval (scD S x) = 1) ∧ Dn ∈ pull S.𝒜 ∧ ∀ x, ‖Dn x‖ ≤ C := by
  classical
  set P := (linearPathFromOne Y.val).det with hP
  have e0 : P.eval 0 = 1 := by rw [hP, pth_det]; simp
  have e1 : P.eval 1 ≠ 0 := by
    rw [hP, pth_det, one_smul, add_sub_cancel]
    exact ((Matrix.isUnit_iff_isUnit_det _).1 Y.isUnit).ne_zero
  have P0 : P ≠ 0 := fun h => by rw [h, eval_zero] at e0; exact zero_ne_one e0
  have fac := C_leadingCoeff_mul_prod_multiset_X_sub_C (IsAlgClosed.card_roots_eq_natDegree (p := P))
  have ev : ∀ s, P.eval s = P.leadingCoeff * (P.roots.map fun z => s - z).prod := fun s => by
    conv_lhs => rw [← fac]
    rw [eval_mul, eval_C, eval_multiset_prod, Multiset.map_map]
    simp
  have l0 : P.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.2 P0
  set Z := P.roots.toFinset
  have rt : ∀ z ∈ Z, z ≠ 0 ∧ 1 - z ≠ 0 := fun z hz => by
    rw [Multiset.mem_toFinset, mem_roots P0, IsRoot.def] at hz
    refine ⟨fun h => ?_, fun h => ?_⟩
    · rw [h, e0] at hz; exact one_ne_zero hz
    · rw [show z = 1 by linear_combination -h] at hz; exact e1 hz
  let E : PadicHodge.PadicCoeffField p := IntermediateField.adjoin ℚ_[p] (Z : Set (PadicHodge.Qp p))
  have : Finite (Z : Set (PadicHodge.Qp p)) := Z.finite_toSet.to_subtype
  have fin : FiniteDimensional ℚ_[p] E :=
    IntermediateField.finiteDimensional_adjoin fun x _ => Algebra.IsIntegral.isIntegral (R := ℚ_[p]) x
  obtain ⟨N, hN⟩ := ((eventually_all_finset Z).2 fun z hz =>
    (ev_pow (p := p) (norm_pos_iff.2 (rt z hz).1)).and (ev_pow (p := p) (norm_pos_iff.2 (rt z hz).2))).exists
  obtain ⟨A, _, _, S, hS⟩ := PadicHodge.exists_swissCheese_domain E Z N fun z hz =>
    ⟨IntermediateField.subset_adjoin _ _ hz, (hN z hz).1, (hN z hz).2⟩
  have hw : ∀ z ∈ P.roots, ∃ w : S.X → PadicHodge.Qp p, w ∈ pull S.𝒜 ∧ ∀ x, ‖w x‖ ≤ 1 ∧ w x * (scD S x - z) = p ^ N := by
    intro z hz
    have hz' : z ∈ Z := Multiset.mem_toFinset.2 hz
    obtain ⟨M, hM⟩ := (ev_pow (p := p) (inv_pos.2 (norm_pos_iff.2 (rt z hz').1))).exists
    have m1 : (p : PadicHodge.Qp p) ^ M * z ∈ E :=
      mul_mem (pow_mem (IntermediateField.natCast_mem _ _) _) (IntermediateField.subset_adjoin _ _ hz')
    have m2 : ‖(p : PadicHodge.Qp p) ^ M * z‖ ≤ 1 := by
      rw [norm_mul, norm_pow]
      exact (mul_le_mul_of_nonneg_right hM (norm_nonneg _)).trans_eq (inv_mul_cancel₀ (norm_ne_zero_iff.2 (rt z hz').1))
    obtain ⟨w, hw⟩ := hS z hz' M ⟨_, m1, m2⟩ rfl
    exact ⟨fun x => ((S.pt x w : PadicHodge.OE (S.fld x)) : PadicHodge.Qp p), S.mem w,
      fun x => ⟨(S.pt x w).2.2, inv_pt S (z' := ⟨_, m1, m2⟩) rfl hw x⟩⟩
  obtain ⟨a, b, c⟩ := prod_inv S N P.roots hw
  refine ⟨A, inferInstance, inferInstance, E, S,
    fun x => (P.leadingCoeff)⁻¹ * ((P.roots.map fun z => scD S x - z).prod)⁻¹,
    ‖P.leadingCoeff‖⁻¹ * ((‖(p : PadicHodge.Qp p)‖ ^ N)⁻¹) ^ Multiset.card P.roots, fun x => ?_, ?_, fun x => ?_⟩
  · rw [ev]; field_simp [l0, a x]
  · exact Subalgebra.smul_mem _ b _
  · rw [norm_mul, norm_inv]
    exact mul_le_mul_of_nonneg_left (c x) (by positivity)

end
end SemistableCompatibility.SwissCheesePathDeterminant
end
section

open scoped Matrix
open Polynomial

namespace SemistableCompatibility
noncomputable section
namespace UltrametricMatrixBounds
open SemistableCompatibility.SwissCheesePullback SemistableCompatibility.SwissCheesePathDeterminant
variable {p : ℕ} [Fact p.Prime] {n : ℕ}

theorem norm_mul_mul_entry_le {C1 δ C2 : ℝ} (h1 : 0 ≤ C1) (hδ : 0 ≤ δ) (h2 : 0 ≤ C2) (M N K : Matrix (Fin n) (Fin n) (PadicHodge.Qp p))
    (hM : ∀ i j, ‖M i j‖ ≤ C1) (hN : ∀ i j, ‖N i j‖ ≤ δ) (hK : ∀ i j, ‖K i j‖ ≤ C2) (i j : Fin n) :
    ‖(M * N * K) i j‖ ≤ C1 * δ * C2 := by
  rw [Matrix.mul_apply]
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (by positivity) fun l _ => ?_
  rw [norm_mul, Matrix.mul_apply]
  refine mul_le_mul (IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (by positivity) fun k _ => ?_)
    (hK l j) (norm_nonneg _) (by positivity)
  rw [norm_mul]
  exact mul_le_mul (hM i k) (hN k l) (norm_nonneg _) h1

theorem le_sum_sum_of_nonneg {ι : Type} [Fintype ι] (f : ι → ι → ℝ) (hf : ∀ i j, 0 ≤ f i j) (i j : ι) :
    f i j ≤ ∑ a, ∑ b, f a b :=
  (Finset.single_le_sum (fun b _ => hf i b) (Finset.mem_univ j)).trans
    (Finset.single_le_sum (f := fun a => ∑ b, f a b) (fun a _ => Finset.sum_nonneg fun b _ => hf a b)
      (Finset.mem_univ i))

theorem coeffNormSum_nonneg₂ (q : (PadicHodge.Qp p)[X]) : 0 ≤ coeffNormSum q := Finset.sum_nonneg fun _ _ => norm_nonneg _

theorem famN_conj_of_semistable (hN : T.SemistableRepLaws p) {J : Matrix (Fin n) (Fin n) ℤ} {H0 : Subgroup (PadicHodge.Γ p)} {ρ : PadicHodge.LRep p n}
    (hs : PadicHodge.SSt H0 ρ) (ht : TyL J H0 ρ) (hi : PadicHodge.IsIntegralRepOn H0 ρ) (Y : GL (Fin n) (PadicHodge.Qp p)) :
    AreInIrreducibleFamilyOfType J ρ (fun g => Y * ρ g * Y⁻¹) := by
  obtain ⟨A, _, _, E, S, Dn, C, hD, hDm, hDC⟩ := fam_data Y
  have dne : ∀ x, (1 + scD S x • (Y.val - 1)).det ≠ 0 := fun x h => by
    have := hD x
    rw [pth_det, h, mul_zero] at this
    exact zero_ne_one this
  let Ys : S.X → GL (Fin n) (PadicHodge.Qp p) := fun x => Matrix.GeneralLinearGroup.mkOfDetNeZero _ (dne x)
  have ea : ∀ x i k, (Ys x).val i k = ((linearPathFromOne Y.val) i k).eval (scD S x) := fun x i k =>
    (congrFun (congrFun (pth_eval Y.val (scD S x)) i) k).symm
  have eb : ∀ x i k, (Ys x)⁻¹.val i k = Dn x * ((linearPathFromOne Y.val).adjugate i k).eval (scD S x) := fun x i k => by
    rw [Matrix.coe_units_inv, Matrix.inv_def, Ring.inverse_eq_inv]
    have d : (Ys x).val.det = (linearPathFromOne Y.val).det.eval (scD S x) := (pth_det _ _).symm
    have e2 : (Ys x).val = (linearPathFromOne Y.val).map (eval (scD S x)) := (pth_eval _ _).symm
    have e3 : ((linearPathFromOne Y.val).map (eval (scD S x))).adjugate = (linearPathFromOne Y.val).adjugate.map (eval (scD S x)) :=
      ((evalRingHom (scD S x)).map_adjugate (linearPathFromOne Y.val)).symm
    rw [d, ← eq_inv_of_mul_eq_one_left (hD x), Matrix.smul_apply, smul_eq_mul, e2, e3]
    rfl
  let r : S.X → PadicHodge.LRep p n := fun x g => Ys x * ρ g * (Ys x)⁻¹
  have ev : ∀ x g, (r x g).val = (Ys x).val * (ρ g).val * (Ys x)⁻¹.val := fun x g => by
    simp [r, Units.val_mul]
  have entLe : ∀ x g i j, ((r x g).val - 1) i j = ((Ys x).val * ((ρ g).val - 1) * (Ys x)⁻¹.val) i j := by
    intro x g i j
    have h1 : (Ys x).val * (Ys x)⁻¹.val = 1 := Units.mul_inv _
    rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, h1, ev]
  have C0 : 0 ≤ C := (norm_nonneg _).trans (hDC S.x0)
  have C1n : 0 ≤ ∑ a, ∑ b, coeffNormSum ((linearPathFromOne Y.val) a b) :=
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => coeffNormSum_nonneg₂ _
  have C2n : 0 ≤ C * ∑ a, ∑ b, coeffNormSum ((linearPathFromOne Y.val).adjugate a b) :=
    mul_nonneg C0 (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => coeffNormSum_nonneg₂ _)
  have hA : ∀ x i k, ‖(Ys x).val i k‖ ≤ ∑ a, ∑ b, coeffNormSum ((linearPathFromOne Y.val) a b) := fun x i k => by
    rw [ea]
    exact (eval_le _ (sc_le S x)).trans (le_sum_sum_of_nonneg (fun a b => coeffNormSum ((linearPathFromOne Y.val) a b)) (fun a b => coeffNormSum_nonneg₂ _) i k)
  have hB : ∀ x i k, ‖(Ys x)⁻¹.val i k‖ ≤ C * ∑ a, ∑ b, coeffNormSum ((linearPathFromOne Y.val).adjugate a b) := fun x i k => by
    rw [eb, norm_mul]
    exact mul_le_mul (hDC x) ((eval_le _ (sc_le S x)).trans
      (le_sum_sum_of_nonneg (fun a b => coeffNormSum ((linearPathFromOne Y.val).adjugate a b)) (fun a b => coeffNormSum_nonneg₂ _) i k)) (norm_nonneg _) C0
  have key : ∀ ε > 0, ∃ U : Subgroup (PadicHodge.Γ p), IsOpen (U : Set (PadicHodge.Γ p)) ∧ U ≤ H0 ∧
      ∀ g ∈ U, ∀ x i j, ‖((r x g).val - 1) i j‖ ≤ ε := fun ε hε => by
    set K := (∑ a, ∑ b, coeffNormSum ((linearPathFromOne Y.val) a b)) * (C * ∑ a, ∑ b, coeffNormSum ((linearPathFromOne Y.val).adjugate a b)) with hK
    have K0 : 0 ≤ K := mul_nonneg C1n C2n
    have Kp : 0 < K + 1 := by linarith
    obtain ⟨U, uo, uH, hU⟩ := small H0 ρ hs.1 hi (div_pos hε Kp)
    refine ⟨U, uo, uH, fun g hg x i j => ?_⟩
    rw [entLe]
    refine (norm_mul_mul_entry_le C1n (div_pos hε Kp).le C2n _ _ _ (hA x) (hU g hg) (hB x) i j).trans ?_
    have e : (∑ a, ∑ b, coeffNormSum ((linearPathFromOne Y.val) a b)) * (ε / (K + 1)) * (C * ∑ a, ∑ b, coeffNormSum ((linearPathFromOne Y.val).adjugate a b))
        = K / (K + 1) * ε := by rw [hK]; ring
    rw [e]
    exact mul_le_of_le_one_left hε.le ((div_le_one Kp).2 (by linarith))
  obtain ⟨Hf, fo, fH, hf⟩ := key ‖(p : PadicHodge.Qp p)‖ (norm_pos_iff.2 (Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero))
  have hHT := (PadicHodge.local_admissibility_laws p).hodgeTateOfDeRham n H0 ρ (hN.dR n H0 ρ hs)
  choose M hM using hHT.2
  have res := fun x => (PadicHodge.local_admissibility_laws p).res n H0 Hf ρ (r x) (Ys x) 1 fo (fun g hg => by simpa using fH hg)
    (fun g hg => by simp [r])
  have y0 : Ys S.x0 = 1 := Units.ext (by
    show 1 + scD S S.x0 • (Y.val - 1) = 1
    rw [sc0, zero_smul, add_zero])
  have y1 : Ys S.x1 = Y := Units.ext (by
    show 1 + scD S S.x1 • (Y.val - 1) = Y.val
    rw [sc1, one_smul, add_sub_cancel])
  refine ⟨Hf, S.X, S.𝒜, r, M, S.x0, S.x1, S.dom, S.closed, fun g _ i j => ?_, fun x g hg i j => hf g hg x i j,
    fun ε hε => ?_, fun x => ?_, ?_, ?_⟩
  · show (fun x => (r x g).val i j) ∈ pull S.𝒜
    have e : (fun x => (r x g).val i j) = ∑ l, ∑ k, (fun x => ((linearPathFromOne Y.val) i k).eval (scD S x)) *
        ((ρ g).val k l • (Dn * fun x => ((linearPathFromOne Y.val).adjugate l j).eval (scD S x))) := by
      funext x
      simp only [Finset.sum_apply, Pi.mul_apply, Pi.smul_apply, smul_eq_mul]
      rw [ev, Matrix.mul_apply]
      simp only [Matrix.mul_apply, Finset.sum_mul, ea, eb, mul_assoc]
    rw [e]
    exact Subalgebra.sum_mem _ fun l _ => Subalgebra.sum_mem _ fun k _ =>
      mul_mem (poly_mem _ (sc_mem S) _) (Subalgebra.smul_mem _ (mul_mem hDm (poly_mem _ (sc_mem S) _)) _)
  · obtain ⟨U, uo, _, hU⟩ := key ε hε
    exact ⟨U, uo, fun g hg _ x i j => hU g hg x i j⟩
  · have sst := (res x).2.1 hs
    exact ⟨sst, ⟨_, (res x).2.2.2.2 _ _ ht.choose_spec⟩, hN.dR n Hf (r x) sst,
      fun γ => (((res x).2.2.2.1 hHT).2 γ (M γ)).1 (by rw [mul_one]; exact (hM γ).2)⟩
  · funext g; simp [r, y0]
  · funext g; simp [r, y1]


end UltrametricMatrixBounds

variable {p : ℕ} [Fact p.Prime]
open UltrametricMatrixBounds in
theorem change_of_lattice_family_swissCheese (hN : T.SemistableRepLaws p) : T.LatticeChangeSwissCheeseFamily (p := p) := by
  rintro n J ρ ρ' ⟨H0, Y, hs, ht, hi, -, hc⟩
  exact ⟨H0, hs.1.1, fun U _ hU => ⟨ρ, fun g => Y * ρ g * Y⁻¹, fun g hg => ⟨rfl, (hc g (hU hg)).symm⟩,
    famN_conj_of_semistable hN hs ht hi Y⟩⟩

end
end SemistableCompatibility
end
section

open scoped Matrix
open PadicHodge PadicHodge.Z PadicHodge.G BreuilKisin BreuilKisin.ART Polynomial Module Matrix.GeneralLinearGroup PerfectRingCohomology.CrystallineLiftingDimension SemistableCompatibility.SemistableRingOperators SemistableCompatibility.PeriodMatrixInverseRelations
  SemistableCompatibility.InvariantColumnSpan SemistableCompatibility.InvariantModuleFiniteness

namespace SemistableCompatibility.GaloisFrobeniusSurjection
noncomputable section
variable {p : ℕ} [Fact p.Prime] {F : PadicCoeffField p} [FiniteDimensional ℚ_[p] F] {n : ℕ}
attribute [local instance] algebraBdRPlus algB

theorem semistable_galois_frobenius_comm (hC : SemistableCompatibility.T.LogCocycleLaws p) (g : Γ p) (y : SemistablePeriodRing₂ p (OE F)) :
    galoisActionPolynomial (OE F) g (fSp p _ y) = fSp p _ (galoisActionPolynomial (OE F) g y) := by
  have : (galoisActionPolynomial (OE F) g).comp (fSp p _) = (fSp p _).comp (galoisActionPolynomial (OE F) g) := ringHom_ext (fun b => by
    simp only [RingHom.comp_apply, fSp_C, gSp_C]; rw [σB_φB]) (by
    simp only [RingHom.comp_apply, fSp_X, gSp_X, map_mul, map_add, map_natCast, fSp_C, hC.phi]
    ring)
  exact RingHom.congr_fun this y

variable {a : GL (Fin n) (BmaxPlusWithCoefficients p (OE F))} {N : Matrix (Fin n) (Fin n) (BmaxPlusWithCoefficients p (OE F))}
theorem inv_mul_monodromy_eq_smul (NA : N * a.val = (p : BmaxPlusWithCoefficients p (OE F)) • (a.val * N.map (fB _))) :
    a⁻¹.val * N = (p : BmaxPlusWithCoefficients p (OE F)) • (N.map (fB _) * a⁻¹.val) := by
  have := congrArg (fun M => a⁻¹.val * M * a⁻¹.val) NA
  simp only [Matrix.mul_assoc, Units.mul_inv, Matrix.mul_one, Matrix.mul_smul, Matrix.smul_mul] at this
  rw [← Matrix.mul_assoc, Units.inv_mul, Matrix.one_mul] at this
  exact this
theorem relS (NA : N * a.val = (p : BmaxPlusWithCoefficients p (OE F)) • (a.val * N.map (fB _))) (Y : Matrix (Fin n) (Fin n) (SemistablePeriodRing₂ p (OE F))) :
    (Y.map (fSp p _) * a⁻¹.val.map C - Y).map (fun f => derivative f) +
      (Y.map (fSp p _) * a⁻¹.val.map C - Y) * N.map C =
    (p : F) • ((Y.map (fun f => derivative f) + Y * N.map C).map (fSp p _) * a⁻¹.val.map C) -
      (Y.map (fun f => derivative f) + Y * N.map C) := by
  have e1 : (Y.map (fSp p _)).map (fun f => derivative f) = (p : SemistablePeriodRing₂ p (OE F)) • (Y.map fun f => derivative f).map (fSp p _) :=
    Matrix.ext fun i j => dSp_f _
  have e2 : a⁻¹.val.map C * N.map C = (p : SemistablePeriodRing₂ p (OE F)) • ((N.map C).map (fSp p _) * a⁻¹.val.map C) := by
    rw [← Matrix.map_mul, inv_mul_monodromy_eq_smul NA]
    ext i j
    simp [Matrix.mul_apply, fSp_C, Finset.mul_sum, mul_assoc]
  have e3 : ∀ M : Matrix (Fin n) (Fin n) (SemistablePeriodRing₂ p (OE F)), (p : F) • M = (p : SemistablePeriodRing₂ p (OE F)) • M :=
    fun M => by ext i j; simp [Algebra.smul_def]
  rw [e3, Matrix.map_sub _ (fun _ _ => derivative_sub), map_derivative_mul, map_C_map_derivative, Matrix.mul_zero, add_zero, e1,
    sub_mul, Matrix.mul_assoc (Y.map (fSp p _)) (a⁻¹.val.map C) (N.map C), e2,
    Matrix.map_add _ (fun _ _ => map_add _ _ _), Matrix.map_mul]
  simp only [Matrix.mul_smul, Matrix.smul_mul, smul_add, add_mul, Matrix.mul_assoc]
  abel
theorem prime_smul_matrix_eq (M : Matrix (Fin n) (Fin n) (SemistablePeriodRing₂ p (OE F))) : (p : F) • M = (p : SemistablePeriodRing₂ p (OE F)) • M := by
  ext i j; simp [Algebra.smul_def]
theorem map_C_prime_smul (M : Matrix (Fin n) (Fin n) (BmaxPlusWithCoefficients p (OE F))) :
    ((p : BmaxPlusWithCoefficients p (OE F)) • M).map C = (p : SemistablePeriodRing₂ p (OE F)) • M.map C := by
  ext i j; simp
theorem map_C_map_semistable_frobenius (M : Matrix (Fin n) (Fin n) (BmaxPlusWithCoefficients p (OE F))) : (M.map C).map (fSp p _) = (M.map (fB _)).map C := by
  ext i j; simp [fSp_C]

theorem semistable_invariants_surjective (hI : SemistableCompatibility.T.PeriodInvariants₂ p) (hG : SemistableCompatibility.T.GenSurj p) {K : PadicCoeffField p} (hK : FiniteDimensional ℚ_[p] K)
    {ρ : Γ p → GL (Fin n) (OE F)} {P Q : Matrix (Fin n) (Fin n) (SemistablePeriodRing₂ p (OE F))} {c : ℕ}
    (iP : HasInvariantPeriodColumns K.fixingSubgroup ρ P) (PQ : P * Q = tSp p (OE F) ^ c • 1)
    (hRep : IsRepL K.fixingSubgroup (toL ρ)) (hGen : IsWeilDeligneGeneric K.fixingSubgroup (toL ρ))
    (φP : P.map (fSp p _) = P * a.val.map C) (dP : P.map (fun f => derivative f) = -(P * N.map C))
    (NA : N * a.val = (p : BmaxPlusWithCoefficients p (OE F)) • (a.val * N.map (fB _)))
    (aK : ∀ i j, a.val i j ∈ K0 (OE F) K ∧ a⁻¹.val i j ∈ K0 (OE F) K ∧ N i j ∈ K0 (OE F) K) :
    ∀ d ∈ DD K.fixingSubgroup (semistableMatrixAlgHom F n) (fun g => (semistableGaloisAlgHom g).mapMatrix) (rF ρ),
      ∃ d₁ ∈ DD K.fixingSubgroup (semistableMatrixAlgHom F n) (fun g => (semistableGaloisAlgHom g).mapMatrix) (rF ρ),
      ∃ d₂ ∈ DD K.fixingSubgroup (semistableMatrixAlgHom F n) (fun g => (semistableGaloisAlgHom g).mapMatrix) (rF ρ),
        d = (d₁.map (fun f => derivative f) + d₁ * N.map C) -
          ((p : F) • (d₂.map (fSp p _) * a⁻¹.val.map C) - d₂) := by
  have ffO := PointClosedness.ffO (E := F) inferInstance
  intro d hd
  obtain ⟨r, r1, r2⟩ := invariant_eq_period_mul_const hI (integers_isCoefficientRing F) ffO hK iP PQ (X := d) fun g hg => by
    rw [← semistableMatrixAlgHom_r]; exact hd g hg
  obtain ⟨Z₁, Z₂, hz, e⟩ := hG F K n c ρ P Q a N inferInstance hK hRep iP PQ φP dP NA aK hGen r r1
  have mem : ∀ Z : Matrix (Fin n) (Fin n) (BmaxPlusWithCoefficients p (OE F)), (∀ i j, Z i j ∈ K0 (OE F) K) →
      P * Z.map C ∈ DD K.fixingSubgroup (semistableMatrixAlgHom F n) (fun g => (semistableGaloisAlgHom g).mapMatrix) (rF ρ) :=
    fun Z hZ g hg => by rw [semistableMatrixAlgHom_r]; exact invP_mul_map_C ffO hK iP hZ g hg
  refine ⟨_, mem Z₁ fun i j => (hz i j).1, _, mem Z₂ fun i j => (hz i j).2, ?_⟩
  have k1 : (P * Z₁.map C).map (fun f => derivative f) + P * Z₁.map C * N.map C =
      P * (Z₁ * N - N * Z₁).map C := by
    rw [map_derivative_mul, dP, map_C_map_derivative, Matrix.mul_zero, add_zero, Matrix.map_sub _ (fun _ _ => map_sub _ _ _),
      Matrix.map_mul, Matrix.map_mul]
    simp only [Matrix.mul_sub, neg_mul, Matrix.mul_assoc]
    abel
  have k2 : (p : F) • ((P * Z₂.map C).map (fSp p _) * a⁻¹.val.map C) - P * Z₂.map C =
      P * ((p : BmaxPlusWithCoefficients p (OE F)) • (a.val * Z₂.map (fB _) * a⁻¹.val) - Z₂).map C := by
    rw [prime_smul_matrix_eq, Matrix.map_mul, φP, map_C_map_semistable_frobenius, Matrix.map_sub _ (fun _ _ => map_sub _ _ _), map_C_prime_smul,
      Matrix.map_mul, Matrix.map_mul]
    simp only [Matrix.mul_sub, Matrix.mul_smul, Matrix.mul_assoc]
  rw [k1, k2, r2, e, Matrix.map_sub _ (fun _ _ => map_sub _ _ _), Matrix.mul_sub]
end
end SemistableCompatibility.GaloisFrobeniusSurjection
end
section

open scoped Matrix
open PadicHodge PadicHodge.Z PadicHodge.G BreuilKisin BreuilKisin.ART Polynomial Module Matrix.GeneralLinearGroup PerfectRingCohomology.CrystallineLiftingDimension SemistableCompatibility.SemistableTangentDimensionCount SemistableCompatibility.SemistableRingOperators
  SemistableCompatibility.PeriodMatrixInverseRelations SemistableCompatibility.DeRhamImagePeriodKernel SemistableCompatibility.InvariantColumnSpan SemistableCompatibility.InvariantModuleFiniteness SemistableCompatibility.SemistableCocycleShape SemistableCompatibility.GaloisFrobeniusSurjection

namespace SemistableCompatibility.SemistableCocycleDimension
noncomputable section
variable {p : ℕ} [Fact p.Prime] {F : PadicCoeffField p} [FiniteDimensional ℚ_[p] F] {n : ℕ}
attribute [local instance] algebraBdRPlus algB
variable {P Q : Matrix (Fin n) (Fin n) (SemistablePeriodRing₂ p (OE F))} {c : ℕ} {ρ : Γ p → GL (Fin n) (OE F)}

theorem finrank_semistableCocycles_le (hI : SemistableCompatibility.T.PeriodInvariants₂ p) (hG : SemistableCompatibility.T.GenSurj p) (hC : SemistableCompatibility.T.LogCocycleLaws p) {K : PadicCoeffField p}
    (hK : FiniteDimensional ℚ_[p] K)
    (hH : ∀ γ : Γ p, ∀ u ∈ F.fixingSubgroup, γ⁻¹ * u * γ ∈ K.fixingSubgroup)
    (iP : HasInvariantPeriodColumns K.fixingSubgroup ρ P) (PQ : P * Q = tSp p (OE F) ^ c • 1)
    (ht : IsHodgeTateLocal K.fixingSubgroup (toL ρ)) (hom : Hom K.fixingSubgroup ρ)
    (hRep : IsRepL K.fixingSubgroup (toL ρ)) (hGen : IsWeilDeligneGeneric K.fixingSubgroup (toL ρ))
    {ι : Type} [Fintype ι] (γ : ι → Γ p) (cov : ∀ s, ∃ i, ∃ g ∈ K.fixingSubgroup, s = γ i * g)
    (μ : ι → Multiset ℤ) (hμ : ∀ i, HasHT K.fixingSubgroup (toL ρ) (γ i) (μ i)) :
    Module.Finite F (SemistableCompatibility.SemistableCocycleSpace.SemistableCocycles F K.fixingSubgroup ρ P) ∧
      finrank F (SemistableCompatibility.SemistableCocycleSpace.SemistableCocycles F K.fixingSubgroup ρ P) ≤ n ^ 2 + ∑ i, PerfectRingCohomology.inv (μ i) := by
  classical
  have hO := integers_isCoefficientRing F
  have ffO := PointClosedness.ffO (E := F) inferInstance
  have I := iv' p _ K ffO hK
  obtain ⟨l, -, hl⟩ := hC.ell
  have hl' : ∀ g, gD (OE F) g (jD p _ l) = jD p _ l + iota p _ (logKummerCocycle (OE F) g) := fun g => hl (OE F) hO g
  obtain ⟨a, N, φP, dP, -, NA, aK, -, -⟩ := hI.phi (OE F) K n c ρ P Q ffO hK iP PQ
  choose lam G M g1 g2 g3 g4 using fun i => shapeS hl' (γ i) (hH _) iP PQ ht hom
  choose ll l1 l2 using ex_l F
  have := finite_semistable_invariants hI hK hH iP PQ
  let U : ι → Matrix (Fin n) (Fin n) (SemistablePeriodRing₂ p (OE F)) →ₗ[F] Matrix (Fin n) (Fin n) (BdRPlus p) := fun i =>
    LinearMap.mulRight F (G i).val ∘ₗ LinearMap.mulLeft F (M i)⁻¹.val ∘ₗ (semistableToDeRham₂ F l (γ i)).mapMatrix.toLinearMap
  have hU : ∀ i Y, U i Y = (M i)⁻¹.val * Y.map (semistableToDeRham₂ F l (γ i)) * (G i).val := fun _ _ => rfl
  let J := Σ i : ι, {ab : Fin n × Fin n // (lam i ab.1 : ℤ) < lam i ab.2}
  let β : Matrix (Fin n) (Fin n) (SemistablePeriodRing₂ p (OE F)) →ₗ[F] (J → F) := LinearMap.pi fun x =>
    ll (lam x.1 x.2.1.1) ∘ₗ Matrix.entryLinearMap F _ x.2.1.1 x.2.1.2 ∘ₗ U x.1
  have hβ : ∀ Y x, β Y x = ll (lam x.1 x.2.1.1) (U x.1 Y x.2.1.1 x.2.1.2) := fun _ _ => rfl
  have lk : ∀ a b (κ : F) u, a < b → Z.tD p ^ b ∣ u - Z.tD p ^ a * fD p κ → ll a u = κ :=
    fun a b κ u h e => by
      have := l2 a _ ((pow_dvd_pow _ h).trans e)
      rw [map_sub, mul_comm, show fD p κ * Z.tD p ^ a = κ • Z.tD p ^ a from rfl, map_smul, l1,
        smul_eq_mul, mul_one] at this
      exact sub_eq_zero.1 this
  have UP : ∀ i (X : Matrix (Fin n) (Fin n) (BdRPlus p)) a b, Z.tD p ^ lam i b ∣
      ((M i)⁻¹.val * (X * P.map (semistableToDeRham₂ F l (γ i))) * (G i).val) a b := fun i X a b => by
    rw [Matrix.mul_assoc, Matrix.mul_assoc, g2, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
      Matrix.mul_diagonal]
    exact dvd_mul_left _ _
  have key := semistable_cocycle_dimension_count K.fixingSubgroup (semistableMatrixAlgHom F n) (fun g => (semistableGaloisAlgHom g).mapMatrix) (rF ρ) P (semistableFrobeniusAlgHom (F := F)).mapMatrix
    (semistableDerivative (F := F)).mapMatrix (N.map C) (p : F) (fun s => (semistableToDeRham₂ F l s).mapMatrix) (Matrix.GeneralLinearGroup.map C a) γ β
    (fun g x => Matrix.ext fun i j => (semistableGaloisAlgHom g).commutes _) (fun x => Matrix.ext fun i j => semistableFrobeniusAlgHom.commutes _)
    (fun g x => Matrix.ext fun i j => semistable_galois_frobenius_comm hC g _) (fun x y => map_derivative_mul x y)
    (fun x => Matrix.ext fun i j => derivative_C) (fun g x => Matrix.ext fun i j => (dSp_g g _).symm)
    (fun g hg => Matrix.ext fun i j => (gSp_C g _).trans (congrArg C ((I.fix _ (aK i j).2.2).2.2 g hg)))
    dP (fun s g x => Matrix.ext fun i j => cS_g hl' s g _)
    (fun g hg => by rw [semistableMatrixAlgHom_r]; exact iP g hg) φP
    (fun g hg => Matrix.ext fun i j => (gSp_C g _).trans (congrArg C ((I.fix _ (aK i j).1).2.2 g hg)))
    (fun x hx => by
      have : semistableMatrixAlgHom F n x = 0 := right_cancel (tSp_pow_mem_nonZeroDivisors c) PQ (hx.trans (zero_mul _).symm)
      ext1 i j
      have e : coefficientFieldToPeriodRing₂ F (x i j) = 0 := C_injective ((congrFun (congrFun this i) j).trans C_0.symm)
      refine Subtype.ext ((fD p).injective ?_)
      rw [← cF_aF 1, e, map_zero]
      exact (map_zero _).symm) cov (fun Z h1 h0 h2 => exists_eq_map_mul_of_deRham PQ φP dP Z h1 h0 h2)
    (fun w hw h0 i => by
      have : ∀ a b, Z.tD p ^ lam i b ∣ U i w.2 a b := fun a b => by
        obtain ⟨κ, hκ⟩ := tmod F (lam i a) (lam i b) (U i w.2 a b) fun u hu =>
          umod (σDp u) (Y := w.2.map (semistableToDeRham₂ F l (γ i))) (X := (semistableMatrixAlgHom F n (w.1 ⟨_, hH (γ i) u hu⟩)).map (semistableToDeRham₂ F l (γ i)))
            (G i) (M i) (g1 i u hu) (g2 i) (g3 i u hu) (by
            have := congrArg (·.map (semistableToDeRham₂ F l (γ i))) (hw ⟨_, hH (γ i) u hu⟩)
            simp only [semistableMatrixAlgHom_r, Matrix.map_sub _ (map_sub _)] at this
            rw [← map_semistableToDeRham_galoisAction hl' _ hu]
            exact this.trans Matrix.map_mul) a b
        by_cases h : lam i a < lam i b
        · have e := (lk _ _ _ _ h hκ).symm.trans (congrFun h0 ⟨i, (a, b), by exact_mod_cast h⟩)
          rwa [e, Pi.zero_apply, ZeroMemClass.coe_zero, map_zero, mul_zero, sub_zero] at hκ
        · exact (dvd_sub_left ((pow_dvd_pow _ (not_lt.1 h)).mul_right _)).1 hκ
      choose V hV using this
      have e : (M i)⁻¹.val * w.2.map (semistableToDeRham₂ F l (γ i)) * (G i).val =
          Matrix.of V * Matrix.diagonal fun l => Z.tD p ^ lam i l := Matrix.ext fun a b => by
        rw [Matrix.mul_diagonal, mul_comm]; exact hV a b
      refine ⟨(M i).val * Matrix.of V * (M i)⁻¹.val, (G i).mul_left_inj.1 ?_⟩
      change w.2.map (semistableToDeRham₂ F l (γ i)) * _ = _ * P.map (semistableToDeRham₂ F l (γ i)) * _
      rw [Matrix.mul_assoc, g2, Matrix.mul_assoc, Units.inv_mul_cancel_left, Matrix.mul_assoc, ← e,
        Matrix.mul_assoc, Units.mul_inv_cancel_left])
    (semistable_invariants_surjective hI hG hK iP PQ hRep hGen φP dP NA aK) (relS NA)
  refine ⟨key.1, key.2.trans (le_of_eq ?_)⟩
  rw [finrank_matrix, finrank_pi, Fintype.card_sigma, finrank_self, Fintype.card_fin, mul_one, _root_.sq]
  refine congrArg _ (Finset.sum_congr rfl fun i _ => ?_)
  rw [← inv_map fun a => (lam i a : ℤ)]
  exact congrArg PerfectRingCohomology.inv (Multiset.ext.2 fun a => (g4 i a).trans (hμ i a).symm)
end
end SemistableCompatibility.SemistableCocycleDimension
end
section

namespace SemistableCompatibility
theorem semistableCocycleDimBound_of_cocycleLaws (p : ℕ) [Fact p.Prime] (hI : SemistableCompatibility.T.PeriodInvariants₂ p) (hG : SemistableCompatibility.T.GenSurj p) (hC : SemistableCompatibility.T.LogCocycleLaws p) :
    SemistableCompatibility.SemistableCocycleSpace.SemistableCocycleDimBound p := fun _ _ _ _ _ _ _ _ _ _ γ μ hK hH iP PQ ht hom hRep hGen cov _ hμ =>
  SemistableCompatibility.SemistableCocycleDimension.finrank_semistableCocycles_le hI hG hC hK hH iP PQ ht hom hRep hGen γ cov μ hμ
end SemistableCompatibility
end
section

open scoped Matrix
open Polynomial

namespace SemistableCompatibility.SlTwoAdjointIrreducible
noncomputable section
set_option linter.unusedSectionVars false
variable {A : Type} [CommRing A]

theorem lin_mul (a b c d : A) : (C a + C b * X) * (C c + C d * X) = C (a * c) + C (a * d + b * c) * X + C (b * d) * X ^ 2 := by
  simp only [map_mul, map_add]; ring

theorem lin_sq (a b : A) : (C a + C b * X) ^ 2 = C (a ^ 2) + C (2 * a * b) * X + C (b ^ 2) * X ^ 2 := by
  simp only [map_mul, map_pow, map_ofNat]; ring

theorem coeff_q (a b c : A) (i : ℕ) : (C a + C b * X + C c * X ^ 2).coeff i =
    if i = 0 then a else if i = 1 then b else if i = 2 then c else 0 := by
  rcases i with _ | _ | _ | i <;> simp [coeff_X, coeff_C, coeff_X_pow]

theorem sym2_eq (x : Matrix (Fin 2) (Fin 2) A) : DeRhamReciprocity.F.symMat 2 x =
    !![x 0 0 ^ 2, x 0 0 * x 0 1, x 0 1 ^ 2;
       2 * x 0 0 * x 1 0, x 0 0 * x 1 1 + x 1 0 * x 0 1, 2 * x 0 1 * x 1 1;
       x 1 0 ^ 2, x 1 0 * x 1 1, x 1 1 ^ 2] := by
  ext i j
  fin_cases j
  · show ((C (x 0 0) + C (x 1 0) * X) ^ (2 - 0) * (C (x 0 1) + C (x 1 1) * X) ^ 0).coeff i.val = _
    rw [Nat.sub_zero, pow_zero, mul_one, lin_sq, coeff_q]; fin_cases i <;> simp
  · show ((C (x 0 0) + C (x 1 0) * X) ^ (2 - 1) * (C (x 0 1) + C (x 1 1) * X) ^ 1).coeff i.val = _
    rw [show 2 - 1 = 1 from rfl, pow_one, pow_one, lin_mul, coeff_q]; fin_cases i <;> simp
  · show ((C (x 0 0) + C (x 1 0) * X) ^ (2 - 2) * (C (x 0 1) + C (x 1 1) * X) ^ 2).coeff i.val = _
    rw [Nat.sub_self, pow_zero, one_mul, lin_sq, coeff_q]; fin_cases i <;> simp <;> ring

theorem sym2_smul (c : A) (x : Matrix (Fin 2) (Fin 2) A) : DeRhamReciprocity.F.symMat 2 (c • x) = c ^ 2 • DeRhamReciprocity.F.symMat 2 x := by
  rw [sym2_eq, sym2_eq]; ext i j; fin_cases i <;> fin_cases j <;> simp <;> ring

def eDiag : Matrix (Fin 3) (Fin 3) A := Matrix.diagonal ![1, 2, 1]

theorem sym2_transpose (x : Matrix (Fin 2) (Fin 2) A) :
    DeRhamReciprocity.F.symMat 2 xᵀ * eDiag = eDiag * (DeRhamReciprocity.F.symMat 2 x)ᵀ := by
  rw [sym2_eq, sym2_eq, eDiag]; ext i j; fin_cases i <;> fin_cases j <;> simp <;> ring

def sqVec (v : Fin 2 → A) : Fin 3 → A := ![v 0 ^ 2, 2 * v 0 * v 1, v 1 ^ 2]

theorem sym2_eig {x : Matrix (Fin 2) (Fin 2) A} {v : Fin 2 → A} {a : A} (h : x *ᵥ v = a • v) :
    DeRhamReciprocity.F.symMat 2 x *ᵥ sqVec v = a ^ 2 • sqVec v := by
  have h0 := congrFun h 0
  have h1 := congrFun h 1
  simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two] at h0 h1
  rw [sym2_eq]; ext i; fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three, sqVec]
  · linear_combination (x 0 0 * v 0 + x 0 1 * v 1 + a * v 0) * h0
  · linear_combination (2 * (x 1 0 * v 0 + x 1 1 * v 1)) * h0 + (2 * a * v 0) * h1
  · linear_combination (x 1 0 * v 0 + x 1 1 * v 1 + a * v 1) * h1

theorem sqVec_ne {F : Type} [Field F] {v : Fin 2 → F} (hv : v ≠ 0) : sqVec v ≠ 0 := by
  intro h
  apply hv
  have h0 := congrFun h 0
  have h2 := congrFun h 2
  simp [sqVec] at h0 h2
  ext i; fin_cases i <;> simp [h0, h2]

section irrSym
variable {F : Type} [Field F] [CharZero F]

def dgMat (t : F) : Matrix (Fin 2) (Fin 2) F := !![t, 0; 0, t⁻¹]

theorem dgMat_det {t : F} (ht : t ≠ 0) : (dgMat t).det = 1 := by
  simp [dgMat, Matrix.det_fin_two, ht]

theorem dgMat_mv {t : F} (ht : t ≠ 0) (v : Fin 3 → F) : DeRhamReciprocity.F.symMat 2 (dgMat t) *ᵥ v = ![t ^ 2 * v 0, v 1, t⁻¹ ^ 2 * v 2] := by
  rw [sym2_eq]; ext i; fin_cases i <;> simp [dgMat, Matrix.mulVec, dotProduct, Fin.sum_univ_three, ht]

variable {V : Submodule F (Fin 3 → F)}
  (hV : ∀ s : Matrix (Fin 2) (Fin 2) F, s.det = 1 → ∀ v ∈ V, DeRhamReciprocity.F.symMat 2 s *ᵥ v ∈ V)
include hV

theorem comp_mem {v : Fin 3 → F} (hv : v ∈ V) :
    Pi.single 0 (v 0) ∈ V ∧ Pi.single 2 (v 2) ∈ V ∧ Pi.single 1 (v 1) ∈ V := by
  have h2 : (2 : F) ≠ 0 := two_ne_zero
  have b := hV _ (dgMat_det h2) v hv
  have c := hV _ (dgMat_det (inv_ne_zero h2)) v hv
  rw [dgMat_mv h2] at b
  rw [dgMat_mv (inv_ne_zero h2)] at c
  have e0 : Pi.single 0 (v 0) = (16 / 45 : F) • ((![2 ^ 2 * v 0, v 1, 2⁻¹ ^ 2 * v 2] - v) +
      (1 / 4 : F) • (![2⁻¹ ^ 2 * v 0, v 1, 2⁻¹⁻¹ ^ 2 * v 2] - v)) := by
    ext i; fin_cases i <;> simp [Matrix.vecHead, Matrix.vecTail] <;> ring
  have e2 : Pi.single 2 (v 2) = (4 / 45 : F) • ((![2 ^ 2 * v 0, v 1, 2⁻¹ ^ 2 * v 2] - v) +
      (4 : F) • (![2⁻¹ ^ 2 * v 0, v 1, 2⁻¹⁻¹ ^ 2 * v 2] - v)) := by
    ext i; fin_cases i <;> simp [Matrix.vecHead, Matrix.vecTail] <;> ring
  have m0 : Pi.single 0 (v 0) ∈ V := by
    rw [e0]; exact V.smul_mem _ (V.add_mem (V.sub_mem b hv) (V.smul_mem _ (V.sub_mem c hv)))
  have m2 : Pi.single 2 (v 2) ∈ V := by
    rw [e2]; exact V.smul_mem _ (V.add_mem (V.sub_mem b hv) (V.smul_mem _ (V.sub_mem c hv)))
  have e1 : Pi.single 1 (v 1) = v - Pi.single 0 (v 0) - Pi.single 2 (v 2) := by
    ext i; fin_cases i <;> simp
  exact ⟨m0, m2, by rw [e1]; exact V.sub_mem (V.sub_mem hv m0) m2⟩

theorem single_mem {v : Fin 3 → F} (hv : v ∈ V) (i : Fin 3) (hi : v i ≠ 0) : Pi.single i 1 ∈ V := by
  obtain ⟨m0, m2, m1⟩ := comp_mem hV hv
  have e : Pi.single i (1 : F) = (v i)⁻¹ • Pi.single i (v i) := by
    rw [← Pi.single_smul']; simp [hi]
  rw [e]
  fin_cases i
  · exact V.smul_mem _ m0
  · exact V.smul_mem _ m1
  · exact V.smul_mem _ m2

theorem top_of_121 (h : (![1, 2, 1] : Fin 3 → F) ∈ V) : V = ⊤ := by
  have m : ∀ i, Pi.single i (1 : F) ∈ V := fun i => single_mem hV h i (by fin_cases i <;> simp)
  refine eq_top_iff.2 fun x _ => ?_
  have e : x = x 0 • Pi.single 0 (1 : F) + x 1 • Pi.single 1 (1 : F) + x 2 • Pi.single 2 (1 : F) := by
    ext i; fin_cases i <;> simp
  rw [e]
  exact V.add_mem (V.add_mem (V.smul_mem _ (m 0)) (V.smul_mem _ (m 1))) (V.smul_mem _ (m 2))

theorem sl2_irr : V = ⊥ ∨ V = ⊤ := by
  by_cases hb : V = ⊥
  · exact Or.inl hb
  right
  obtain ⟨v, hv, hne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hb
  let l : Matrix (Fin 2) (Fin 2) F := !![1, 0; 1, 1]
  let u : Matrix (Fin 2) (Fin 2) F := !![1, 1; 0, 1]
  have hl : l.det = 1 := by simp [l, Matrix.det_fin_two]
  have hu : u.det = 1 := by simp [u, Matrix.det_fin_two]
  have from0 : Pi.single 0 (1 : F) ∈ V → V = ⊤ := fun h0 => by
    have := hV l hl _ h0
    rw [sym2_eq] at this
    refine top_of_121 hV (by convert this using 1; ext i; fin_cases i <;>
      simp [l, Matrix.mulVec, dotProduct, Fin.sum_univ_three])
  by_cases h0 : v 0 ≠ 0
  · exact from0 (single_mem hV hv 0 h0)
  by_cases h2 : v 2 ≠ 0
  · have m := hV u hu _ (single_mem hV hv 2 h2)
    rw [sym2_eq] at m
    refine top_of_121 hV (by convert m using 1; ext i; fin_cases i <;>
      simp [u, Matrix.mulVec, dotProduct, Fin.sum_univ_three])
  have h1 : v 1 ≠ 0 := by
    intro h1; apply hne; push Not at h0 h2; ext i; fin_cases i <;> simp [h0, h1, h2]
  have m := hV u hu _ (single_mem hV hv 1 h1)
  rw [sym2_eq] at m
  exact from0 (single_mem hV m 0 (by simp [u, Matrix.mulVec, dotProduct, Fin.sum_univ_three]))

end irrSym

end
end SemistableCompatibility.SlTwoAdjointIrreducible
end
