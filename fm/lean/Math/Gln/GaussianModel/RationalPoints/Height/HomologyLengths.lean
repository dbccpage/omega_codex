import Gln.GaussianModel.RationalPoints.Height.Basic
import Gln.GaussianModel.RationalPoints.Height.OnePointLifting

noncomputable section
namespace GaussianFoundations.Points.Height
open Submodule Filter Topology
variable {k : Type} [Field k] {L : Lin} [World L] [Module k L.M] [Scalars k L] {P : Point k L} {j : ℕ} {p : M k}

def value (j : ℕ) (p : M k) : (Fin (j + 1) → k) →ₗ[k] k := ∑ i : Fin (j + 1), (s p ^ (j - i) * t p ^ (i : ℕ)) • .proj i

def timesS (j : ℕ) : (Fin j → k) →ₗ[k] Fin (j + 1) → k := .pi (Fin.snoc .proj 0)
def timesT (j : ℕ) : (Fin j → k) →ₗ[k] Fin (j + 1) → k := .pi (Fin.cons 0 .proj)

@[simp] theorem value_timesS (v) : value (j + 1) p (timesS _ v) = s p * value j p v := by
  rw [value, Fin.sum_univ_castSucc]; simp [value, timesS, Finset.mul_sum, Nat.sub_add_comm (Fin.is_le _), _root_.pow_succ', mul_assoc]

@[simp] theorem value_timesT (v) : value (j + 1) p (timesT _ v) = t p * value j p v := by
  rw [value, Fin.sum_univ_succ]; simp [value, timesT, Finset.mul_sum, _root_.pow_succ', mul_assoc, mul_left_comm]

theorem timesS_eq (v : Fin j → k) : timesS j v = Fin.snoc v 0 := by ext i; cases i using Fin.lastCases <;> simp [timesS]
theorem timesT_eq (v : Fin j → k) : timesT j v = Fin.cons 0 v := by ext i; cases i using Fin.cases <;> simp [timesT]

theorem times_comm (v : Fin j → k) : timesS _ (timesT _ v) = timesT _ (timesS _ v) := by simp only [timesS_eq, timesT_eq, Fin.cons_snoc_eq_snoc_cons]

theorem exists_value {f : M k → k} (h : f ∈ binary k j) : ∃ v, ∀ p, value j p v = f p := by
  suffices f ∈ LinearMap.range (.pi (value j)) from this.imp fun _ => congrFun
  refine span_le.2 ?_ (binary_le_span j h)
  rintro _ ⟨a, b, rfl, rfl⟩; exact ⟨Pi.single ⟨b, by omega⟩ 1, by ext; simp [value, Pi.single_apply]⟩

theorem value_surjective (j) (p : M k) : Function.Surjective (value j p) := fun c =>
  let ⟨f, m, n⟩ := (free_binary j).ne p; let ⟨v, e⟩ := exists_value m; ⟨(c / f p) • v, by simp [e, n]⟩

def gamma (P : Point k L) (j : ℕ) : ℝ := ht (P fun p => LinearMap.ker (value j p))

variable [Ground k]

theorem subbundle_value (j) : Subbundle fun p : M k => LinearMap.ker (value j p) :=
  .of_cut (u := fun (_ : Unit) p (i : Fin (j + 1)) => s p ^ (j - i) * t p ^ (i : ℕ))
    (fun _ => ⟨_, fun i => isForm_iff.2 (binary_le j (binary_mul (s_pow_mem (j - i)) (t_pow_mem i)))⟩)
    (by simp [value, finsum_eq_sum_of_fintype, mul_comm]) fun p q => by
      have e (p : M k) := (value j p).finrank_range_add_finrank_ker
      have a := e p; have b := e q
      rw [LinearMap.range_eq_top.2 (value_surjective _ _)] at a b; omega

variable (hP : Bdl (P line))
include hP

theorem gamma_concave (j) : gamma P (j + 2) + gamma P j ≤ gamma P (j + 1) + gamma P (j + 1) := by
  obtain ⟨ν, _, Z, α, β, b, m, x, d⟩ := exists_fibre hP (timesS _) (timesT _) (subbundle_value (j + 1)) (subbundle_value (j + 1)) (subbundle_value (j + 2))
    fun p => le_antisymm (sup_le (by rintro _ ⟨v, m, rfl⟩; simp_all) (by rintro _ ⟨v, m, rfl⟩; simp_all)) fun v m => by
      obtain ⟨a, b, rfl⟩ : ∃ a b, timesS _ a + timesT _ b = v := ⟨Fin.cons (v 0) 0, Fin.tail v, funext fun i => by
        rw [timesS_eq, ← Fin.cons_snoc_eq_snoc_cons, ← timesS_eq]; cases i using Fin.cases <;> simp [timesT_eq, Fin.tail]⟩
      obtain ⟨c, ea, eb⟩ : ∃ c, value _ p a = t p * c ∧ value _ p b = -(s p * c) := by
        simp at m; obtain n | n := s_or_t p
        exacts [⟨-value _ p b / s p, by grind⟩, ⟨value _ p a / t p, by grind⟩]
      obtain ⟨w, rfl⟩ := value_surjective j p c
      exact Submodule.mem_sup.2 ⟨_, ⟨a - timesT _ w, by simp [ea], rfl⟩, _, ⟨b + timesS _ w, by simp [eb], rfl⟩, by simp [times_comm]⟩
  refine le_trans (add_le_add le_rfl (ht_image hP (.funLeft k k Fin.succ ∘ₗ α) b (subbundle_value j) fun p => le_antisymm ?_ fun w h => ?_))
    ((add_comm ..).trans_le d)
  · rintro _ ⟨z, h, rfl⟩
    obtain ⟨ha, hb, e⟩ := m p z h
    have ea : α z = timesT _ (Fin.tail (α z)) := by
      have : α z 0 = 0 := by simpa [timesS_eq, timesT_eq] using congrFun e 0
      rw [timesT_eq, ← this, Fin.cons_self_tail]
    rw [ea, times_comm, timesT_eq, timesT_eq, Fin.cons_inj] at e
    rw [ea] at ha; rw [← e.2] at hb; simp at ha hb; have := s_or_t p
    change value j p (Fin.tail (α z)) = 0; tauto
  · obtain ⟨z, h, e, -⟩ := x p (timesT _ w) (by simp_all) (timesS _ w) (by simp_all) (times_comm w)
    exact ⟨z, h, by ext; simp [e, timesT_eq]⟩

theorem IsImage.le_gamma {φ Q n} (h : IsImage φ P Q) (f : HasForms φ n) : ht (Q pencil) ≤ gamma P (n + 1) := by
  obtain ⟨S, hS, T, hT, g, -, e⟩ := f
  obtain ⟨a, ha⟩ := exists_value hS; obtain ⟨b, hb⟩ := exists_value hT
  rw [h (isBundle_iff.2 .pencil)]
  by_cases u : Subbundle fun p => pencil (φ p)
  · rw [P.pull_inter (matrixOf (.smulRight (.proj 0) b - .smulRight (.proj 1) a)) (.const ⊤) (subbundle_value _) u fun p v => ?_]
    · simpa [gamma] using ht_kcomap_le _ (bundle_pull_of_line hP _)
    obtain ⟨c, hc, e₁, e₂, -⟩ := e p
    simp [ha, hb, e₁, e₂, pencil, mem_span_singleton, pencil_eq₂, funext_iff]
    refine ⟨by grind, fun _ => ?_⟩
    obtain n | n := s_or_t (φ p)
    exacts [⟨v 0 / s (φ p), by grind⟩, ⟨v 1 / t (φ p), by grind⟩]
  · rw [P.junk (by simpa), ht_bot]; exact ht_nonneg (bundle_pull_of_line hP _)

theorem gamma_one : gamma P 1 = ht (P pencil) := by
  refine le_antisymm (ht_image hP (.pi ![.proj 1, -.proj 0]) .pencil (subbundle_value 1) fun p => ?_) (IsImage.le_gamma hP (fun _ _ _ _ => rfl) hasForms_id)
  ext v; simp only [pencil, Submodule.map_span, Set.image_singleton, mem_span_singleton]; simp [value, pencil_eq₂, funext_iff]
  refine ⟨by grind, fun _ => ?_⟩
  obtain n | n := s_or_t p
  exacts [⟨-v 1 / s p, by grind⟩, ⟨v 0 / t p, by grind⟩]

theorem second_difference {d : ℕ → ℝ} (h : ∀ j, d (j + 2) + d j ≤ d (j + 1) + d (j + 1)) (one : d 1 - d 0 ≤ 2 * P.naive - P.canonical)
    (low : ∀ r, 4 ^ r * P.canonical ≤ d (4 ^ r)) (j) : 2 * d (j + 1) - d j - d (j + 2) ∈ Set.Icc 0 (2 * P.slack) := by
  have up j : d (j + 1) - d j ≤ d 1 - d 0 := by induction j with | zero => rfl | succ j ih => linarith [h j]
  have down j : P.canonical ≤ d (j + 1) - d j := by
    refine ge_of_tendsto (add_zero (_ - _ : ℝ) ▸ ((tendsto_pow_atTop_atTop_of_one_lt (r := (4 : ℝ)) (by norm_num)).const_div_atTop
      (d j - j * (d (j + 1) - d j))).const_add _) ((eventually_ge_atTop j).mono fun r hr => ?_)
    obtain ⟨i, hi⟩ := Nat.exists_eq_add_of_le (hr.trans (Nat.lt_pow_self (by norm_num : 1 < 4)).le)
    have a := (low r).trans (hi ▸ concave_le h j i)
    rw [← sub_le_iff_le_add', le_div_iff₀ (by positivity)]; rify at hi; rw [hi] at a ⊢; linarith
  exact ⟨by linarith [h j], by rw [Point.slack]; linarith [up j, down (j + 1)]⟩

theorem lengths (j) : 2 * delta P (j + 1) - delta P j - delta P (j + 2) ∈ Set.Icc 0 (2 * P.slack) ∧
    2 * gamma P (j + 1) - gamma P j - gamma P (j + 2) ∈ Set.Icc 0 (2 * P.slack) ∧ ht (P line) - delta P 2 ≤ 2 * P.slack := by
  have low (j : ℕ) : j * P.canonical ≤ delta P j := by
    induction j with | zero => simp [delta_zero hP] | succ j ih => push_cast; linarith [delta_succ hP j]
  refine ⟨second_difference hP ((plain k L).concave hP) (by linarith! [delta_zero hP, delta_one_le hP]) (fun r => mod_cast low _) j,
    second_difference hP (gamma_concave hP) ?_ (fun r => ?_) j, by have := low 2; rw [Point.slack, Point.naive]; push_cast at this; linarith⟩
  · linarith [gamma_one hP, Point.pencil_le hP, show 0 ≤ gamma P 0 from ht_nonneg (bundle_pull_of_line hP _)]
  · obtain ⟨n, q, f⟩ := hasForms_pow (k := k) r
    rw [← Point.canonical_two_pow hP, ← q]; exact (Point.canonical_le_pencil (Point.smul_mem _ hP)).trans ((isImage_nsmul P _).le_gamma hP f)

end GaussianFoundations.Points.Height
