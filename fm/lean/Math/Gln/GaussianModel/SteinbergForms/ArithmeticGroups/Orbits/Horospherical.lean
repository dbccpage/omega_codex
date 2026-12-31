import Gln.GaussianModel.SteinbergForms.ArithmeticGroups.SpecialLinear
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Analysis.SpecialFunctions.Sqrt

noncomputable section

namespace SteinbergForms.Orbits

open Filter Topology Set
open Matrix.SpecialLinearGroup (transvection transvection_coe transvection_inv)
open scoped MatrixGroups

theorem isClosed_exists {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] {B : Set Y} {P : X → Y → Prop} (c : IsCompact B)
    (h : IsClosed {p : X × Y | P p.1 p.2}) : IsClosed {x | ∃ y ∈ B, P x y} := ⟨isOpen_iff_mem_nhds.2 fun _ n =>
  (c.eventually_forall_of_forall_eventually (P := (¬P · ·)) fun y m => h.compl_mem_nhds fun p => n ⟨y, m, p⟩).mono fun _ k ⟨y, m, p⟩ => k y m p⟩

variable {K : Type} [NontriviallyNormedField K]

theorem drift {A : Type} [NormedRing A] [NormedAlgebra K A] [ProperSpace A] {E : A} (e : E * E = 0) {B : Set A} (c : IsClosed B)
    (inv : ∀ t : K, ∀ b ∈ B, (1 - t • E) * b * (1 + t • E) ∈ B) (acc : ∃ᶠ b in 𝓝 1, b ≠ 1 ∧ b ∈ B) : ∃ᶠ b in 𝓝 1, b ≠ 1 ∧ b ∈ B ∧ b * E = E * b := by
  intro no
  obtain ⟨a, l⟩ := NormedField.exists_one_lt_norm K
  let ν (p : A × A) := max ‖p.1‖ √‖p.2‖
  have k : IsCompact (ν ⁻¹' Icc 1 ‖a‖) := (isCompact_closedBall 0 (max ‖a‖ (‖a‖ ^ 2))).of_isClosed_subset (isClosed_Icc.preimage (by fun_prop))
    fun p h => mem_closedBall_zero_iff.2 (max_le_max (le_of_max_le_left h.2) (Real.sqrt_le_iff.1 (le_of_max_le_right h.2)).2)
  have C := isClosed_exists k (P := fun (b : A) p => (∀ s : K, b + s • (p.1 + s • p.2) ∈ B) ∧ p.2 * E = E * p.2 ∧
    ‖p.1 * E - E * p.1‖ ^ 2 = ‖(2 : K)‖ ^ 2 * ‖E * b * E‖ * ‖p.2‖) <| .and (by
      rw [ofPred_forall]; exact isClosed_iInter fun s => c.preimage (by fun_prop)) (.and (isClosed_eq (by fun_prop) (by fun_prop)) (isClosed_eq (by fun_prop) (by fun_prop)))
  obtain ⟨⟨p, q⟩, o, m, x, y⟩ := C.mem_of_frequently_of_tendsto (f := id) (hf := tendsto_id) <| (acc.and_eventually no).mono fun b ⟨⟨z, m⟩, h⟩ => by
    obtain ⟨j, r⟩ := exists_mem_Ico_zpow (x := ν (b * E - E * b, E * b * E)) (lt_max_of_lt_left (norm_pos_iff.2 fun e => h ⟨z, m, sub_eq_zero.1 e⟩)) l
    have p := one_pos.trans l
    obtain ⟨t, r⟩ : ∃ t : K, ‖t‖ * ν (b * E - E * b, E * b * E) ∈ Icc 1 ‖a‖ := ⟨(a ^ j)⁻¹, by
      rw [norm_inv, norm_zpow, mem_Icc, one_le_inv_mul₀ (by positivity), inv_mul_le_iff₀ (by positivity), ← zpow_add_one₀ p.ne']; exact ⟨r.1, r.2.le⟩⟩
    have e' (x) : E * (E * x) = 0 := by rw [← mul_assoc, e, zero_mul]
    refine ⟨(t • (b * E - E * b), -t ^ 2 • (E * b * E)), by simpa [ν, norm_smul, mul_max_of_nonneg] using r, fun s => ?_, by simp [mul_assoc, e, e'], ?_⟩
    · convert inv (s * t) b m using 1
      simp only [id, mul_add, sub_mul, one_mul, mul_one, smul_mul_assoc, mul_smul_comm]; module
    · rw [show t • (b * E - E * b) * E - E * t • (b * E - E * b) = (-2 * t) • (E * b * E) by
        simp only [mul_sub, sub_mul, smul_mul_assoc, mul_smul_comm, mul_assoc, e, e', mul_zero]; module]
      simp [norm_smul]; ring
  replace y : p * E = E * p := by simpa [e, sub_eq_zero] using y
  have z : ∀ᶠ s : K in 𝓝[≠] 0, p + s • q ≠ 0 := by
    obtain rfl | z := eq_or_ne p 0
    · exact eventually_nhdsWithin_of_forall fun s z => by rw [zero_add]; exact smul_ne_zero z (by rintro rfl; norm_num [ν] at o)
    · exact nhdsWithin_le_nhds (ContinuousAt.eventually_ne (by fun_prop) (by simpa))
  obtain ⟨s, z, o, h⟩ := (z.and (eventually_mem_nhdsWithin.and (nhdsWithin_le_nhds
    (Continuous.tendsto' (f := fun s : K => 1 + s • (p + s • q)) (by fun_prop) 0 1 (by simp) no)))).exists
  exact h ⟨add_ne_left.2 (smul_ne_zero o z), m s, by simp [add_mul, mul_add, y, show q * E = _ from x]⟩

variable [Base]

def row : (Fin m → K) →ₗ[K] Mat K where
  toFun x := .of (Fin.cons (Fin.cons 0 x) 0)
  map_add' _ _ := by ext i j; cases i using Fin.cases <;> cases j using Fin.cases <;> simp
  map_smul' _ _ := by ext i j; cases i using Fin.cases <;> cases j using Fin.cases <;> simp

@[simp] theorem row_succ (x : Fin m → K) (i : Fin m) (j) : row x i.succ j = 0 := rfl
@[simp] theorem row_zero (x : Fin m → K) (i) : row x i 0 = 0 := by cases i using Fin.cases <;> rfl
@[simp] theorem row_zero_succ (x : Fin m → K) (j : Fin m) : row x 0 j.succ = x j := rfl
@[simp] theorem row_mul (x y : Fin m → K) : row x * row y = 0 := by ext; simp [Matrix.mul_apply, Fin.sum_univ_succ]

def horo (x : Fin m → K) : SL(n, K) := ⟨1 + row x, by
  rw [Matrix.det_of_isUpperTriangular fun i j (h : j < i) => by cases i using Fin.cases; exacts [(Fin.not_lt_zero _ h).elim, by simp [h.ne']]]
  simp [Fin.prod_univ_succ]⟩

theorem val_horo (x : Fin m → K) : (horo x).1 = 1 + row x := rfl

theorem horo_add (x y : Fin m → K) : horo (x + y) = horo x * horo y :=
  Subtype.ext (show 1 + _ = (1 + row x) * (1 + row y) by simp [mul_add, add_mul, add_assoc])

@[simp] theorem horo_zero : horo (0 : Fin m → K) = 1 := Subtype.ext (by simp [val_horo])
theorem horo_neg (x : Fin m → K) : horo (-x) = (horo x)⁻¹ := eq_inv_of_mul_eq_one_left (by simp [← horo_add])
theorem horo_comm (x y : Fin m → K) : Commute (horo x) (horo y) := by rw [commute_iff_eq, ← horo_add, ← horo_add, add_comm]

def push (t : Kˣ) : SL(n, K) := ⟨.diagonal (Fin.cons (t.1 ^ m)⁻¹ fun _ => t), by simp⟩

theorem conj_push (t : Kˣ) (b : SL(n, K)) (i j) :
    ((push t)⁻¹ * b * push t).1 i j = b.1 i j * (if j = 0 then (t.1 ^ n)⁻¹ else 1) * if i = 0 then t.1 ^ n else 1 := by
  have := congrArg (·.1 i j) (mul_inv_cancel_left (push t) (b * push t))
  rw [mul_assoc]; generalize (push t)⁻¹ * _ = c at this
  have z := t.ne_zero
  simp only [Matrix.SpecialLinearGroup.coe_mul] at this
  cases i using Fin.cases <;> cases j using Fin.cases <;> simp [push, pow_succ] at this ⊢ <;> (try field_simp at this) <;> (try field_simp) <;> linear_combination this

@[fun_prop] theorem continuous_entry (i j) : Continuous fun b : SL(n, K) => b.1 i j := continuous_subtype_val.matrix_elem i j

variable (K) in
def large : Filter Kˣ := atTop.comap fun t => ‖t.1‖

instance : (large K).NeBot := atTop_basis.comap _ |>.neBot_iff.2 fun {r} _ => (NormedField.exists_lt_norm K (max r 0)).elim fun t h =>
  ⟨.mk0 t (norm_pos_iff.1 (max_lt_iff.1 h).2), (max_lt_iff.1 h).1.le⟩

theorem tendsto_large : Tendsto (fun t : Kˣ => ‖t.1‖ ^ n) (large K) atTop := (tendsto_pow_atTop n_ne_zero).comp tendsto_comap

theorem tendsto_cocompact_of {f : Kˣ → SL(n, K)} (i j) (h : Tendsto (fun t => ‖(f t).1 i j‖) (large K) atTop) : Tendsto f (large K) (cocompact _) :=
  hasBasis_cocompact.tendsto_right_iff.2 fun _ c => (SLn.exists_bound c i j).elim fun r k => (h.eventually_gt_atTop r).mono fun _ l m => l.not_ge (k _ m)

theorem tendsto_push : Tendsto push (large K) (cocompact _) := tendsto_cocompact_of (.succ 0) (.succ 0) <| tendsto_comap.congr fun t => by
  simp only [push, Matrix.diagonal_apply_eq, Fin.cons_succ]

theorem tendsto_push_horo {x} (h : x ≠ 0) : Tendsto (fun t => (push t)⁻¹ * horo x * push t) (large K) (cocompact _) :=
  (Function.ne_iff.1 h).elim fun j z => tendsto_cocompact_of 0 j.succ <| (tendsto_large.const_mul_atTop (norm_pos_iff.2 z)).congr fun t => by
    rw [conj_push]; simp [val_horo, (Fin.succ_ne_zero j).symm]

theorem push_horo (t : Kˣ) (x) : (push t)⁻¹ * horo x * push t = horo (t.1 ^ n • x) := by
  ext i j; rw [conj_push]
  cases i using Fin.cases <;> cases j using Fin.cases <;> simp [val_horo, (Fin.succ_ne_zero _).symm, mul_comm]

theorem exists_stable : ∃ X : SL(n, K) → Fin m → K,
    Tendsto (fun p : SL(n, K) × Kˣ => (push p.2)⁻¹ * (horo (X p.1) * p.1) * push p.2) (𝓝 1 ×ˢ large K) (𝓝 1) := by
  let X (b : SL(n, K)) (j : Fin m) := -b.1 0 j.succ / b.1 0 0
  have c : Continuous (horo (K := K)) := continuous_induced_rng.2 (continuous_const.add row.continuous_on_pi)
  have x : Tendsto X (𝓝 1) (𝓝 0) := tendsto_pi_nhds.2 fun j => by
    simpa [(Fin.succ_ne_zero j).symm] using! ((continuous_entry (K := K) 0 j.succ).tendsto 1).neg.div ((continuous_entry 0 0).tendsto 1) (by simp)
  replace x : Tendsto (fun b => b * horo (X b)) (𝓝 1) (𝓝 1) := by simpa using tendsto_id.mul ((c.tendsto 0).comp x)
  suffices h : Tendsto (fun p : SL(n, K) × Kˣ => (push p.2)⁻¹ * (p.1 * horo (X p.1)) * push p.2) (𝓝 1 ×ˢ large K) (𝓝 1) from
    ⟨fun b => -X b⁻¹, by simpa [horo_neg, mul_assoc] using (h.comp ((continuous_inv.tendsto' 1 1 inv_one).prodMap tendsto_id)).inv⟩
  refine tendsto_subtype_rng.2 (tendsto_pi_nhds.2 fun i => tendsto_pi_nhds.2 fun j => ?_)
  have k := (((continuous_entry i j).tendsto 1).comp x).comp (tendsto_fst (g := large K))
  simp only [conj_push]
  cases i using Fin.cases <;> cases j using Fin.cases
  · exact k.congr (by simp)
  · refine tendsto_const_nhds.congr' (tendsto_fst.eventually ((continuous_entry 0 0).continuousAt.eventually_ne (y := 0) (by simp)) |>.mono fun p z => ?_)
    simp [val_horo, mul_add, Matrix.mul_apply, Fin.sum_univ_succ, X, Matrix.one_apply, mul_div_cancel₀ _ z, (Fin.succ_ne_zero _).symm]
  · simpa using k.mul ((tendsto_zero_iff_norm_tendsto_zero (f := fun t : Kˣ => (t.1 ^ n)⁻¹)).2
      (by simpa using! (tendsto_large (K := K)).inv_tendsto_atTop) |>.comp tendsto_snd)
  · exact k.congr (by simp)

open scoped Matrix.Norms.Operator in
theorem infinite_horo [ProperSpace K] {B : Set SL(n, K)} (c : IsClosed B) (inv : ∀ x, ∀ b ∈ B, (horo x)⁻¹ * b * horo x ∈ B)
    (acc : ∃ᶠ b in 𝓝 1, b ≠ 1 ∧ b ∈ B) : (horo ⁻¹' B).Infinite := fun fin => by
  have := FiniteDimensional.proper K (Mat K)
  have v : IsClosedEmbedding fun b : SL(n, K) => b.1 := Matrix.SpecialLinearGroup.isClosedEmbedding_val
  have k (T : Finset (Fin m)) : ∃ᶠ b : Mat K in 𝓝 1, b ≠ 1 ∧ b ∈ (fun b : SL(n, K) => b.1) '' B ∩ ⋂ j ∈ T, {b | b * row (Pi.single j 1) = row (Pi.single j 1) * b} := by
    induction T using Finset.induction with
    | empty => exact (v.continuous.tendsto 1).frequently (acc.mono fun b h => ⟨v.injective.ne h.1, ⟨b, h.2, rfl⟩, by simp⟩)
    | insert j T _ h =>
      refine (drift (K := K) (row_mul (Pi.single j 1) _) ((v.isClosedMap _ c).inter (isClosed_biInter fun _ _ => isClosed_eq (by fun_prop) (by fun_prop))) ?_ h).mono
        fun b h => ⟨h.1, h.2.1.1, by simpa using And.intro h.2.2 h.2.1.2⟩
      rintro t _ ⟨⟨b, m, rfl⟩, h⟩
      refine ⟨⟨_, inv (t • Pi.single j 1) b m, by rw [← horo_neg]; simp [val_horo, sub_eq_add_neg]⟩, mem_iInter₂.2 fun i p => ?_⟩
      exact (Commute.mul_left (by simp [commute_iff_eq, mul_sub, sub_mul]) (mem_iInter₂.1 h i p)).mul_left (by simp [commute_iff_eq, mul_add, add_mul])
  refine k .univ (mem_of_superset (x := {a | ∀ b : SL(n, K), b.1 = a → _}) (eventually_comap.1 <| (v.isInducing.nhds_eq_comap 1).ge <|
    inter_mem (((fin.image horo).sdiff (t := {1})).isClosed.compl_mem_nhds (by simp))
      ((continuous_entry 0 0).continuousAt ((((Polynomial.nthRootsFinset n (1 : K)).finite_toSet).sdiff (t := {1})).isClosed.compl_mem_nhds (by simp)))) ?_)
  rintro _ h ⟨z, ⟨b, p, rfl⟩, e⟩
  replace e (j r s) := congrFun₂ (mem_iInter₂.1 e j (Finset.mem_univ _)) r s
  have q (i : Fin m) (j) : b.1 i.succ j = if i.succ = j then b.1 0 0 else 0 := by
    have := (e i 0 j).symm
    cases j using Fin.cases <;> simpa [Matrix.mul_apply, Fin.sum_univ_succ, Pi.single_apply, eq_comm (a := i)] using this
  have d := b.2
  rw [Matrix.det_of_isUpperTriangular fun i j (h : j < i) => by cases i using Fin.cases; exacts [(Fin.not_lt_zero _ h).elim, by simp [q, h.ne']]] at d
  have o : b.1 0 0 = 1 := not_not.1 fun o => (h b rfl).2 ⟨by simpa [Fin.prod_univ_succ, q, pow_succ'] using d, o⟩
  have : horo (b.1 0 ·.succ) = b := by
    ext i j; cases i using Fin.cases <;> cases j using Fin.cases <;> simp [val_horo, q, o, Matrix.one_apply, (Fin.succ_ne_zero _).symm]
  exact (h b rfl).1 ⟨⟨_, show _ ∈ B from this.symm ▸ p, this⟩, fun e => z (congrArg Subtype.val e)⟩

end SteinbergForms.Orbits
