import Gln.GaussianModel.SteinbergRankThree.Automorphic.GL3.ConverseTheorem.Family.FreeMean.FockWickTheorem
import Gln.GaussianModel.SteinbergRankThree.Automorphic.GL3.ConverseTheorem.Family.Hecke.Action
import Gln.GaussianModel.SteinbergRankThree.Automorphic.GL3.ConverseTheorem.Family.Hecke.Pieri
import Gln.GaussianModel.SteinbergRankThree.Automorphic.GL3.ConverseTheorem.Family.AdelicGroup

noncomputable section
namespace AutomorphicGLn.Family.Free
open AutomorphicGLn.Statement AutomorphicGLn.Statement.Adelic AutomorphicGLn.Converse MvPolynomial Function
open scoped Classical

variable {k : Type} [Field k] [NumberField k] {n : ℕ} {ψ : AddChar (Adele k) Circle} {F : G k n → ℂ} {Φ : State k n}
  {v w : Place k}

theorem whittakerAt_act (h : IsWhittakerAt v ψ F) (B : Poly k) : IsWhittakerAt v ψ (act B F) := by
  obtain ⟨S, c, e, -⟩ := act_eq_sum n B
  exact ⟨h.char, fun u hu g => by simp only [e, mul_assoc, h.left u hu, Finset.mul_sum, mul_left_comm], fixed_act h.fixed B⟩

theorem whittakerAt_heckeT (h : IsWhittakerAt v ψ F) (j) : IsWhittakerAt v ψ (heckeT v j F) := by
  obtain ⟨S, -, e⟩ := exists_isReps n v j
  exact ⟨h.char, fun u hu g => by simp only [e, mul_assoc, h.left u hu, Finset.mul_sum, mul_left_comm], fixed_heckeT h.fixed _ _⟩

def lam (ν : Fin n → ℤ) (i : Fin n) : ℤ := ν i - (n - 1 - i.1)

theorem sum_lam (ν : Fin n → ℤ) : ∑ i, lam ν i = height ν := by
  rw [height, Finset.sum_range, ← Equiv.sum_comp Fin.revPerm fun i : Fin n => (i.1 : ℤ), ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun i _ => by simp only [lam, Fin.revPerm_apply, Fin.val_rev]; omega

theorem strictAnti_of_succ {ν : Fin n → ℤ} (h : ∀ i i' : Fin n, i.1 + 1 = i' → ν i' < ν i) : StrictAnti ν := by
  obtain _ | n := n
  exacts [fun i => i.elim0, Fin.strictAnti_iff_succ_lt.2 fun i => h _ _ rfl]

def sorted (ν : Fin n → ℤ) : Fin n → ℤ := ν ∘ Tuple.sort (-ν)

theorem antitone_sorted (ν : Fin n → ℤ) : Antitone (sorted ν) := fun a b hab => by
  simpa [sorted] using Tuple.monotone_sort (-ν) hab

variable (P : Finset (Place k)) (ϖ : Place k → (Adele k)ˣ) (t : Fin n → (Adele k)ˣ)

def point (ν : Place k → Fin n → ℤ) (i : Fin n) : (Adele k)ˣ := t i * ∏ w ∈ P, ϖ w ^ lam (ν w) i

def modulus (ν : Place k → Fin n → ℤ) : ℂ := ∏ w ∈ P, ((√(ResidueFieldSize w) : ℝ) : ℂ) ^ (-∑ i, lam (ν w) i * (2 * i.1 + 1 - n))

def graph : Submodule ℂ ((G k n → ℂ) × State k n) where
  carrier := {x | (∀ w ∈ P, ∀ ν, Alt (slice x.2 w ν)) ∧
    ∀ ν, (∀ w ∈ P, StrictAnti (ν w)) → x.2 ν = modulus P ν * x.1 (torus (point P ϖ t ν))}
  zero_mem' := ⟨fun _ _ _ _ _ => (mul_zero _).symm, by simp⟩
  add_mem' h h' := ⟨fun w hw ν σ μ => (congrArg₂ (· + ·) (h.1 w hw ν σ μ) (h'.1 w hw ν σ μ)).trans (mul_add _ _ _).symm,
    fun ν hν => by simp [h.2 ν hν, h'.2 ν hν, mul_add]⟩
  smul_mem' c _ h := ⟨fun w hw ν σ μ => (congrArg (c * ·) (h.1 w hw ν σ μ)).trans (mul_left_comm _ _ _),
    fun ν hν => by simp [h.2 ν hν, mul_left_comm]⟩

variable {P ϖ t} (hϖ : ∀ w ∈ P, IsPrimeIdele w (ϖ w)) (ht : ∀ w ∈ P, ∀ i, Valued.v ((t i).1.2 w) = 1)
include hϖ ht

theorem val_point (hw : w ∈ P) (ν i) : Valued.v ((point P ϖ t ν i).1.2 w) = WithZero.exp (-lam (ν w) i) := by
  let f : (Adele k)ˣ →* WithZero (Multiplicative ℤ) := ⟨⟨fun x => Valued.v (x.1.2 w), by simp⟩, by simp⟩
  change f _ = _
  rw [point, map_mul, map_prod, Finset.prod_eq_single_of_mem w hw fun u hu ne => ?_, map_zpow]
  · rw [show f (t i) = 1 from ht w hw i, show f (ϖ w) = _ from (hϖ w hw).val, ← WithZero.exp_zsmul]; simp
  · rw [map_zpow]; simp [f, (hϖ u hu).snd w ne.symm]

theorem graph_heckeT (hw : w ∈ P) (hF : IsWhittakerAt w ψ F) (h : (F, Φ) ∈ graph P ϖ t) (j) :
    (heckeT w j F, atOne w (mulH j) Φ) ∈ graph P ϖ t := by
  refine ⟨fun u hu ν => ?_, fun ν hν => ?_⟩ <;> dsimp only
  · by_cases e : w = u
    · subst e; rw [slice_atOne]; exact (h.1 w hw ν).mulH _
    intro σ μ
    simp only [slice, atOne, mulH, update_of_ne e, Finset.mul_sum, update_comm (Ne.symm e)]
    exact Finset.sum_congr rfl fun a _ => h.1 u hu _ σ μ
  have := hF.pieri (hϖ w hw) (val_point hϖ ht hw ν) (g := 1) .rfl j
  simp only [mul_one] at this
  rw [this, atOne, (h.1 w hw ν).pieri (hν w hw), Finset.mul_sum]
  symm
  refine Finset.sum_congr (Finset.filter_congr fun d _ => forall₃_congr fun i i' e => by simp only [lam]; omega) fun d hd => ?_
  have hd := (Finset.mem_filter.1 hd).2
  refine .trans ?_ (h.2 _ fun u hu => ?_).symm
  swap
  · by_cases e : u = w
    · rw [e, update_self]; exact strictAnti_of_succ fun i i' e => by have := hd i i' e; omega
    · rw [update_of_ne e]; exact hν u hu
  have l (i) : lam (fun i => ν w i - d i) i = lam (ν w) i - d i := by simp only [lam]; ring
  rw [← mul_assoc]
  congr 1
  · simp only [modulus, ← Finset.prod_erase_mul P _ hw, update_self, l, mul_assoc]
    congr 1
    · exact Finset.prod_congr rfl fun u hu => by rw [update_of_ne (Finset.ne_of_mem_erase hu)]
    · rw [← zpow_add₀ (by simpa using (placeNorm_pos₈ w).ne')]
      simp only [sub_mul, Finset.sum_sub_distrib]; congr 1; ring
  · congr 2; funext i
    simp only [point, ← Finset.prod_erase_mul P _ hw, update_self, l, mul_assoc, zpow_sub, zpow_natCast]
    congr 2
    exact Finset.prod_congr rfl fun u hu => by rw [update_of_ne (Finset.ne_of_mem_erase hu)]

theorem graph_heckeX (hw : w ∈ P) (hF : IsWhittakerAt w ψ F) (h : (F, Φ) ∈ graph P ϖ t) {j} (hj : 0 < j) :
    (heckeX w j F, atOne w (mulPowerSum j) Φ) ∈ graph P ϖ t := by
  induction j using Nat.strong_induction_on generalizing F Φ with | _ j ih
  have := sub_mem ((graph P ϖ t).smul_mem (j : ℂ) (graph_heckeT hϖ ht hw hF h j)) (sum_mem (t := Finset.Ico 1 j) fun i hi =>
    ih i (Finset.mem_Ico.1 hi).2 (whittakerAt_heckeT hF _) (graph_heckeT hϖ ht hw hF h (j - i)) (Finset.mem_Ico.1 hi).1)
  refine (congrArg (· ∈ graph P ϖ t) (Prod.ext ?_ ?_)).mpr this
  · rw [heckeX, ← Finset.sum_range fun i => heckeX w i (heckeT w (j - i) F), Finset.sum_range_eq_add_Ico _ hj, heckeX]
    simp [Prod.fst_sum]
  · ext ν
    simp only [Prod.snd_sub, Prod.smul_snd, Prod.snd_sum, Pi.sub_apply, Pi.smul_apply, Finset.sum_apply, atOne, slice_atOne,
      smul_eq_mul]
    rw [newton, ← Finset.sum_Ico_add_eq_sum_Icc hj, Nat.sub_self, mulCompleteHomogeneous_zero, add_sub_cancel_left]

theorem graph_act (hF : ∀ w ∈ P, IsWhittakerAt w ψ F) (h : (F, Φ) ∈ graph P ϖ t) {B : Poly k} (hB : ∀ x ∈ B.vars, x.1 ∈ P) :
    (act B F, op B Φ) ∈ graph P ϖ t := by
  have key (a : Power k →₀ ℕ) (ha : ∀ x ∈ a.support, x.1 ∈ P) : (act (monomial a 1) F, op (monomial a 1) Φ) ∈ graph P ϖ t := by
    induction a using monomial_induction with
    | zero => simpa
    | step x a ih =>
      have hx := ha x (by simp)
      have ha' (y) (hy : y ∈ a.support) := ha y (by simp at hy; simp [hy])
      rw [monomial_step, act_mul (by simpa [Unram, -Prod.forall] using (hF _ hx).fixed)
        (fun y hy => (hF _ (ha' y (by rwa [vars_monomial one_ne_zero] at hy))).fixed), act_X, map_mul, Module.End.mul_apply,
        funext (op_X_eq x _)]
      exact graph_heckeX hϖ ht hx (whittakerAt_act (hF _ hx) _) (ih ha') x.2.pos
  rw [eq_sum_smul B, act_sum, map_sum, LinearMap.sum_apply, prod_mk_sum]
  refine sum_mem fun a ha => ?_
  rw [act_smul, map_smul]
  exact (graph P ϖ t).smul_mem (B.coeff a) (key a fun x hx => hB x (support_subset_vars_of_mem_support ha hx))

theorem local_period_eq_zero [IsImaginaryQuadratic k] (hP : ∀ w, w ∈ P ↔ w = v ∨ w = bar v) (hF : ∀ w ∈ P, IsWhittakerAt w ψ F)
    (row : ∀ g, F g ≠ 0 → ∀ w ∈ P, ∀ i j : Fin n, i.1 + 1 = n → Divides w 0 (g i j)) {l : ℕ}
    (det : ∀ g, F g ≠ 0 → WithZero.exp (-l : ℤ) ≤ Valued.v (g.1.det.2 (bar v))) {a a' : Power k →₀ ℕ}
    (ha : ∀ x ∈ a.support, x.1 ∈ P) (ha' : ∀ x ∈ a'.support, x.1 ∈ P) (le : l + expo (bar v) a' + expo (bar v) a ≤ n)
    (lt : l + expo (bar v) a' < expo v a) :
    ∑' d : Fin n → ℤ, (∏ w ∈ P, ((√(ResidueFieldSize w) : ℝ) : ℂ)) ^ (-∑ i, d i * (2 * i.1 + 1 - n)) *
      act (normal (monomial a 1) * monomial a' 1) F (torus fun i => t i * (∏ w ∈ P, ϖ w) ^ d i) = 0 := by
  let Φ : State k n := fun ν => (∏ w ∈ P, sgn (ν w)) *
    (modulus P (fun w => sorted (ν w)) * F (torus (point P ϖ t fun w => sorted (ν w))))
  have h : (F, Φ) ∈ graph P ϖ t := by
    refine ⟨fun w hw ν σ μ => ?_, fun ν hν => ?_⟩
    · have s : sorted (μ ∘ σ) = sorted μ :=
        Tuple.unique_antitone (f := μ) (σ := σ * Tuple.sort (-(μ ∘ σ))) (antitone_sorted (μ ∘ σ)) (antitone_sorted μ)
      simp only [slice, Φ, apply_update (fun _ => sorted), apply_update (fun _ => sgn), s, Finset.prod_update_of_mem hw,
        alt_sgn σ μ, mul_assoc]
    · have s (w) (hw : w ∈ P) : sorted (ν w) = ν w := Tuple.unique_antitone (τ := 1) (antitone_sorted _) (hν w hw).antitone
      unfold Φ modulus point
      simp +contextual only [s, fun w hw => sgn_of_strictAnti (hν w hw), Finset.prod_const_one, one_mul]
  have only : Only v (bar v) Φ := fun ν ν' e e' => by
    have s (w) (hw : w ∈ P) : ν w = ν' w := by rcases (hP w).1 hw with rfl | rfl <;> assumption
    unfold Φ modulus point
    simp +contextual only [s]
  have ne {ν} (z : Φ ν ≠ 0) := right_ne_zero_of_mul (right_ne_zero_of_mul z)
  have good (w) (hw : w ∈ P) : Good w Φ := ⟨h.1 w hw, fun ν z i => by
    obtain ⟨m, hm⟩ : ∃ m : Fin n, m.1 + 1 = n := ⟨⟨n - 1, by have := i.2; omega⟩, by have := i.2; simp only; omega⟩
    have h1 := row _ (ne z) w hw m m hm
    rw [Divides, torus_apply, ite_eq_left rfl, val_point hϖ ht hw, WithZero.exp_le_exp, lam] at h1
    have h2 := antitone_sorted (ν w) (show (Tuple.sort (-ν w)).symm i ≤ m by omega)
    simp only [sorted, comp_apply, Equiv.apply_symm_apply] at h1 h2; omega⟩
  have hb := (hP (bar v)).2 (.inr rfl)
  have mem : Φ ∈ fil n v (bar v) l := ⟨good _ ((hP v).2 (.inl rfl)), good _ hb, fun ν z => by
    have h1 := det _ (ne z)
    simp only [det_torus, Prod.snd_prod, fin_prod_apply, map_prod, val_point hϖ ht hb] at h1
    have e (f : Fin n → ℤ) (s : Finset (Fin n)) : ∏ i ∈ s, WithZero.exp (f i) = WithZero.exp (∑ i ∈ s, f i) := by
      induction s using Finset.induction_on <;> simp [*]
    rw [e, WithZero.exp_le_exp, Finset.sum_neg_distrib, sum_lam, neg_le_neg_iff] at h1
    simpa only [height, sorted, comp_apply, Equiv.sum_comp] using h1⟩
  have z := diagSum_normal (op_monomial_mem mem a') (only.op _) (a := a) (by omega) (by omega)
  rw [← Module.End.mul_apply, ← map_mul] at z
  have g := graph_act hϖ ht hF h (B := normal (monomial a 1) * monomial a' 1) fun x hx => by
    rcases Finset.mem_union.1 (vars_mul _ _ hx) with hx | hx
    · exact ha x (vars_monomial (one_ne_zero (α := ℂ)) ▸ vars_normal_subset _ hx)
    · exact ha' x (vars_monomial (one_ne_zero (α := ℂ)) ▸ hx)
  generalize normal (monomial a 1) * monomial a' 1 = B at z g
  refine .trans ?_ z
  rw [← (Equiv.subRight fun i : Fin n => (n - 1 - i.1 : ℤ)).tsum_eq]
  refine tsum_congr fun μ => ?_
  have e : (fun i => t i * (∏ w ∈ P, ϖ w) ^ lam μ i) = point P ϖ t fun _ => μ := by
    funext i; rw [point, Finset.prod_zpow]
  rw [show Equiv.subRight (fun i : Fin n => (n - 1 - i.1 : ℤ)) μ = lam μ from rfl, e]
  by_cases s : StrictAnti μ
  · rw [Set.indicator_of_mem s, ← Finset.prod_zpow]
    exact (g.2 (fun _ => μ) fun _ _ => s).symm
  rw [Set.indicator_of_notMem s]
  refine mul_eq_zero_of_right _ (by_contra fun z => s fun i i' lt => ?_)
  have := (whittakerAt_act (hF _ hb) B).antitone (val_point hϖ ht hb fun _ => μ) (g := 1) .rfl (by rwa [mul_one]) lt.le
  simp only [lam] at this; omega

end AutomorphicGLn.Family.Free
