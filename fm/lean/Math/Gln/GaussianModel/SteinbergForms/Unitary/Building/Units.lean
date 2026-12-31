import Gln.GaussianModel.SteinbergForms.Unitary.Building.Hecke
import Gln.GaussianModel.SteinbergForms.Unitary.Defs

noncomputable section

namespace SteinbergForms.Unitary.Building

open Minors Finset
open SteinbergForms.Hs (stab)
open scoped MatrixGroups Matrix

variable [Base] {J : Type} {S : Set (J × Fin n)} {r s : J × Fin n} {v : J → Fin n}

@[simps] def hat (s : J × Fin n) : affine J (Fin n) := ⟨fun p => p s.1 s.2, Submodule.subset_span ⟨some s, rfl⟩⟩

@[elab_as_elim] theorem affine_induction {P : affine J (Fin n) → Prop} (one : P (affineOne _ _)) (hat : ∀ s, P (hat s))
    (add : ∀ x y, P x → P y → P (x + y)) (smul : ∀ (c : ℝ) x, P x → P (c • x)) (φ) : P φ := by
  refine Submodule.span_induction (p := fun x h => P ⟨x, h⟩) ?_ (by simpa using! smul 0 _ one) (fun _ _ _ _ => add _ _) (fun c _ _ => smul c _) φ.2
  rintro _ ⟨_ | s, rfl⟩
  exacts [by convert one; ext; simp [Pos.cone], hat s]

theorem size_vecMul {x : SL(n, ℚ_[ℓ])} {k} (h : x ∈ stab k) (a) : size (Hs.corner k) (a ᵥ* x.1) = size (Hs.corner k) a := by
  rw [← size_smul, size_congr (Hs.mem_stab.1 h)]

theorem unitAt_eq (j : J) (α : SL(n, ℚ_[ℓ])) (p) : (unitAt j α).1 p = ∑ k, p j k * lb (size (Hs.corner k) (lastRow ᵥ* α.1)) := by
  have e : Pos.mix (p j) (fun k (_ : J) => .vertex k) j = p j := by ext; simp [Pos.mix]
  simpa only [unitAt_coe, e, size_smul] using! affine_mix (unitAt j α).2 (fun k _ => .vertex k) (p j)

variable [DecidableEq J]

def rise (s : J × Fin n) : Module.Dual ℝ (affine J (Fin n)) :=
  (.proj (Pos.corner (Pi.single s.1 (s.2 + 1))) - .proj (Pos.corner (Pi.single s.1 s.2)) : (Pos J (Fin n) → ℝ) →ₗ[ℝ] ℝ) ∘ₗ Submodule.subtype _

theorem rise_apply (s : J × Fin n) (φ) : rise s φ = φ.1 (.corner (Pi.single s.1 (s.2 + 1))) - φ.1 (.corner (Pi.single s.1 s.2)) := rfl

@[simp] theorem rise_one (s : J × Fin n) : rise s (affineOne _ _) = 0 := sub_self (1 : ℝ)

theorem rise_hat (s r : J × Fin n) : rise s (hat r) = (if r = next s then 1 else 0) - if r = s then 1 else 0 := by
  by_cases e : r.1 = s.1 <;> simp [rise_apply, Pos.corner, Prod.ext_iff, e, apply_ite (Rat.cast (K := ℝ))]

theorem pull_eq (s : J × Fin n) (φ) : pull ℓ (next s) φ = φ + ((ℓ + 1 : ℝ)⁻¹ * (rise (next s) φ - ℓ * rise s φ)) • hat (next s) := by
  induction φ using affine_induction with
  | one => ext; simp
  | hat r =>
    ext p
    by_cases e : r.1 = s.1
    swap; · simp [push_val, rise_hat, Prod.ext_iff, e]
    simp only [pull_val, hat_coe, push_val, rise_hat, Prod.ext_iff, e, true_and, ite_true, foot, Simplex.mix_val, Fin.sum_univ_two, Submodule.coe_add,
      Submodule.coe_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one, Simplex.vertex_val, add_sub_cancel_right]
    push_cast [apply_ite (Rat.cast (K := ℝ))]; field_simp; ring
  | add _ _ a b => simp only [map_add, a, b]; module
  | smul _ _ a => simp only [map_smul, a, smul_eq_mul]; module

theorem eq_of_rise [Fintype J] {φ : affine J (Fin n)} (h : ∀ s, rise s φ = 0) (p) : φ.1 p = φ.1 (.corner 0) := by
  have e (j) : ∀ k, φ.1 (.corner (Pi.single j k)) = φ.1 (.corner 0) := around 0 (by simp) fun k => (sub_eq_zero.1 (h (j, k))).trans
  suffices φ.1 p = φ.1 (.corner 0) + ∑ j, ∑ k, p j k * (φ.1 (.corner (Pi.single j k)) - φ.1 (.corner 0)) by simpa [e]
  clear h e
  induction φ using affine_induction with
  | one => simp
  | hat r =>
    rw [Fintype.sum_eq_single r.1 fun j e => by simp [Pos.corner, e.symm]]
    simp only [mul_sub, sum_sub_distrib, ← sum_mul, Simplex.sum_cast]; simp [Pos.corner, apply_ite (Rat.cast (K := ℝ))]
  | add _ _ a b => simp only [Submodule.coe_add, Pi.add_apply, a, b, add_sub_add_comm, mul_add, sum_add_distrib]; ring
  | smul c _ a => simp only [Submodule.coe_smul, Pi.smul_apply, smul_eq_mul, a, ← mul_sub, mul_left_comm _ c, ← mul_sum, mul_add]

def fall (j : J) (α : SL(n, ℚ_[ℓ])) (s : J × Fin n) : ℝ := if j = s.1 ∧ type (lastRow ᵥ* α.1) = s.2 then 1 else 0

theorem rise_unitAt (s) (j : J) (α) : rise s (unitAt j α) = (if j = s.1 then (m + 1 : ℝ)⁻¹ else 0) - fall j α s := by
  by_cases e : j = s.1
  · have := size_next (vecMul_ne_zero lastRow_ne_zero α) s.2
    simp only [rise_apply, unitAt_coe, Pos.corner, e, Pi.single_eq_same, size_smul, fall, true_and, ite_true, Hs.corner] at this ⊢; linarith
  · simp [rise_apply, Pos.corner, e, fall]

theorem sum_fall (j : J) (α s) : ∑ t, fall j (α * step s t j) s = fall j α s + fall j α (next s) := by
  by_cases e : j = s.1
  · simpa only [fall, e, true_and, step, Pi.mulSingle_eq_same, vecMul_sl] using sum_type (vecMul_ne_zero lastRow_ne_zero α) s.2
  · simp [fall, e]

theorem unitAt_step (j : J) (α s t) : unitAt j (α * step s t j) = unitAt j α + (fall j α s - fall j (α * step s t j) s) • hat (next s) := by
  obtain e | rfl := ne_or_eq j s.1
  · simp [step, e]
  ext p
  refine eq_add_of_sub_eq' ?_
  simp only [unitAt_eq, ← sum_sub_distrib, step, Pi.mulSingle_eq_same]
  rw [Fintype.sum_eq_single (s.2 + 1) fun k e => by rw [← vecMul_sl, size_vecMul (wallChamber_mem t k e), sub_self]]
  simp only [size_next (vecMul_ne_zero lastRow_ne_zero _), fall, true_and, Submodule.coe_smul, Pi.smul_apply, hat_coe, smul_eq_mul]
  rw [← vecMul_sl, size_vecMul (wallChamber_mem t _ (ne_next _))]; ring

theorem exists_normal {u} (h : u ∈ unitLogs m J) (s) : ∃ c : _ → ℝ, ∑ t, c t = 0 ∧ ∀ t, u (step s t)⁻¹ = pull ℓ (next s) (u 1) + c t • hat (next s) := by
  obtain rfl | ⟨j, α, β, rfl⟩ := h
  · exact ⟨0, by simp [pull_eq]⟩
  refine ⟨fun t => (fall j α s - fall j (α * step s t j) s) - (fall j β s - fall j (β * step s t j) s) -
    (ℓ + 1 : ℝ)⁻¹ * (rise (next s) (unitAt j α - unitAt j β) - ℓ * rise s (unitAt j α - unitAt j β)), ?_, fun t => ?_⟩
  · simp only [sum_sub_distrib, sum_fall, sum_option_zmod_const, map_sub, rise_unitAt, smul_eq_mul]; field_simp; ring
  · simp only [Pi.inv_apply, inv_inv, unitAt_step, Pi.one_apply, inv_one, mul_one, pull_eq]; module

theorem mean_glued {F : ChamberTranslates J → Forms m J} (h : F ∈ glued id S) (out : next s ∉ S) :
    (ℓ + 1 : ℝ)⁻¹ • ∑ t, F (step s t)⁻¹ = ExteriorAlgebra.map (pull ℓ (next s)) (F 1) := by
  classical
  obtain ⟨ω, h, e⟩ := h (univ.image fun t => (step s t)⁻¹)
  replace e (t) := e _ (mem_image_of_mem _ (mem_univ t)) (inv_mem (step_mem out t))
  rw [show F 1 = ω 1 by simpa [step, wallChamber] using e none]
  suffices ∃ y : _ → Forms m J, ∑ t, y t = 0 ∧ ∀ t, ω (step s t)⁻¹ = ExteriorAlgebra.map (pull ℓ (next s)) (ω 1) + ExteriorAlgebra.ι ℝ (hat (next s)) * y t by
    obtain ⟨y, z, k⟩ := this
    simp only [e, id, k, sum_add_distrib, ← mul_sum, z, mul_zero, add_zero, sum_option_zmod_const]; exact inv_smul_smul₀ (by positivity) _
  refine unitForms_induction h ⟨0, by simp⟩ (fun _ _ ⟨x, p, a⟩ ⟨y, q, b⟩ => ⟨fun t => x t + y t, by rw [sum_add_distrib, p, q, add_zero], ?_⟩)
    (fun c _ ⟨x, p, a⟩ => ⟨fun t => c • x t, by rw [← smul_sum, p, smul_zero], by simp [a]⟩) fun u h x _ ⟨y, q, b⟩ => ?_
  · intro t; simp only [Pi.add_apply, a, b, mul_add, map_add]; exact add_add_add_comm ..
  obtain ⟨c, p, a⟩ := exists_normal h s
  refine ⟨fun t => c t • ExteriorAlgebra.map (pull ℓ (next s)) (x 1) - ExteriorAlgebra.ι ℝ (pull ℓ (next s) (u 1)) * y t,
    by rw [sum_sub_distrib, ← sum_smul, ← mul_sum, p, q]; simp, fun t => ?_⟩
  simp [a, b, mul_add, add_mul, mul_sub, ← mul_assoc, eq_neg_of_add_eq_zero_left (ExteriorAlgebra.ι_add_mul_swap (R := ℝ) (hat (next s)) (pull ℓ (next s) (u 1))), add_assoc]

variable (J) in
def falls : Submodule ℝ (ChamberTranslates J → J × Fin n → ℝ) := .span ℝ (.range fun (x : J × SL(n, ℚ_[ℓ])) h => fall x.1 (x.2 * h x.1))

theorem sum_falls {D} (mem : D ∈ falls J) (h s) : ∑ t, D (h * step s t) s = D h s + D h (next s) := by
  induction mem using Submodule.span_induction with
  | mem _ k => obtain ⟨x, rfl⟩ := k; simp only [Pi.mul_apply, ← mul_assoc, sum_fall]
  | zero => simp
  | add _ _ _ _ a b => simp only [Pi.add_apply, sum_add_distrib, a, b]; ring
  | smul _ _ _ a => simp only [Pi.smul_apply, ← smul_sum, a, smul_add]

theorem exists_rise {D} (mem : D ∈ falls J) :
    ∃ u ∈ Submodule.span ℝ (unitLogs m J), ∀ h s, rise s (u h⁻¹) = D h s - (∑ k, D h (s.1, k)) * fall s.1 (h s.1) s := by
  induction mem using Submodule.span_induction with
  | mem _ k =>
    obtain ⟨⟨j, α⟩, rfl⟩ := k
    exact ⟨_, Submodule.subset_span (.inr ⟨j, 1, α, rfl⟩), fun h s => by by_cases e : j = s.1 <;> simp [rise_unitAt, fall, e]⟩
  | zero => exact ⟨0, by simp⟩
  | add _ _ _ _ a b =>
    obtain ⟨⟨_, p, a⟩, _, q, b⟩ := And.intro a b
    exact ⟨_, add_mem p q, fun _ _ => by simp only [Pi.add_apply, map_add, a, b, sum_add_distrib]; ring⟩
  | smul c _ _ a => obtain ⟨_, p, a⟩ := a; exact ⟨_, Submodule.smul_mem _ c p, by simp [a, ← mul_sum, mul_sub, mul_assoc]⟩

theorem fall_eq {α : SL(n, ℚ_[ℓ])} (e : lastRow ᵥ* α.1 = Pi.single s.2 1) {h : ChamberTranslates J} (mem : h ∈ faceStabiliser S) (p : s ∈ S) (q : r ∈ S) :
    s.1 = r.1 ∧ type (lastRow ᵥ* (α * h s.1).1) = r.2 ↔ s = r ∧ h ∈ faceStabiliser (insert (next s) S) := by
  rw [← vecMul_sl, e]; rw [mem_faceStabiliser] at mem ⊢
  constructor
  · rintro ⟨a, b⟩
    rw [← row_eq] at b
    have ⟨c, d⟩ := type_row (mem s.1 s.2 p) (mem _ _ (by rwa [b, a]))
    exact ⟨Prod.ext a (c.symm.trans b), by rintro j k (⟨⟨⟩⟩ | z); exacts [d, mem _ _ z]⟩
  · rintro ⟨rfl, k⟩; exact ⟨rfl, (type_vecMul (mem _ _ p) (k _ _ (.inl rfl))).2 (by simp)⟩

variable [Fintype J]

theorem exists_falls (sub : hull [v] ⊆ S) (p : s ∈ S) {φ : ChamberTranslates J → ℝ} (level : faceStabiliser (insert (next s) S) ≤ periods φ) :
    ∃ D ∈ falls J, ∀ h ∈ faceStabiliser S, ∀ r ∈ S, D h r = if s = r then φ h else 0 := by
  classical
  have f := finite_cosets (isOpen_stabs (insert (next s) S)) <| (isCompact_univ_pi fun j => Hs.isCompact_stab (v j)).of_isClosed_subset
    (Subgroup.isClosed_of_isOpen _ (isOpen_stabs S)) fun h k j _ => mem_faceStabiliser.1 k _ _ (sub (by simp [hull]))
  choose! x mem eq using fun q (h : q ∈ f.toFinset) => f.mem_toFinset.1 h
  obtain ⟨α, e⟩ := exists_lastRow s.2
  refine ⟨_, sum_mem (t := f.toFinset) fun q _ => (falls J).smul_mem (φ (x q)) (Submodule.subset_span ⟨(s.1, α * (x q s.1)⁻¹), rfl⟩), fun h k r z => ?_⟩
  have val (q) (t : q ∈ f.toFinset) : fall s.1 (α * (x q s.1)⁻¹ * h s.1) r = if s = r ∧ q = ↑h then 1 else 0 :=
    if_congr (by rw [mul_assoc]; exact (fall_eq e (mul_mem (inv_mem (mem q t)) k) p z).trans (by rw [← QuotientGroup.eq, eq q t])) rfl rfl
  have t := f.mem_toFinset.2 ⟨h, k, rfl⟩
  simp only [Finset.sum_apply, Pi.smul_apply]
  rw [sum_eq_single_of_mem _ t fun q t z => by simp [val q t, z], val _ t, ← level (QuotientGroup.eq.1 (eq _ t)) (x _)]; simp

theorem exists_unit (sub : hull [v] ⊆ S) {w : ChamberTranslates J → affine J (Fin n)} (level : faceStabiliser .univ ≤ periods w)
    (eq : ∀ s, next s ∉ S → ∀ h, mean s w h = pull ℓ (next s) (w h)) : ∃ u ∈ Submodule.span ℝ (unitLogs m J), ∀ h ∈ faceStabiliser S, w h = u h⁻¹ := by
  classical
  have base (j) : (j, v j) ∈ S := sub (by simp [hull])
  have fixed {S'} (le : S ⊆ S') (L : Module.Dual ℝ _) (z : ∀ s ∉ S', L (hat s) = 0) : faceStabiliser S' ≤ periods fun h => L (w h) :=
    le_periods (level.trans (periods_comp ..)) fun s p => funext fun h => by simp [map_mean, eq s (mt (@le _) p), pull_eq, z _ p]
  choose! D mem val using fun s p => exists_falls sub p (fixed (Set.subset_insert (next s) S) (rise s) fun r q => by
    simp [rise_hat, (ne_of_mem_of_not_mem p (not_or.1 q).2).symm, (not_or.1 q).1])
  obtain ⟨D, mem, val⟩ : ∃ D ∈ falls J, ∀ s ∈ S, ∀ h ∈ faceStabiliser S, D h s = rise s (w h) :=
    ⟨∑ s with s ∈ S, D s, sum_mem fun s p => mem s (mem_filter.1 p).2, fun r q h k => by
      rw [Finset.sum_apply, Finset.sum_apply, sum_congr rfl fun s p => val s (mem_filter.1 p).2 h k r q]; simp [q]⟩
  replace val (j) : ∀ k, ∀ h ∈ faceStabiliser S, D h (j, k) = rise (j, k) (w h) := around _ (val _ (base j)) fun k last h p => by
    by_cases out : next (j, k) ∈ S
    · exact val _ out h p
    have e := congrArg (rise (j, k)) (eq _ out h)
    rw [mean_apply, map_smul, map_sum, ← sum_congr rfl fun t _ => last _ (mul_mem p (step_mem out t)), sum_falls mem, last h p] at e
    simp only [pull_eq, map_add, map_smul, rise_hat, Prod.mk.injEq, (ne_next k).symm, and_false, ite_true, ite_false, smul_eq_mul] at e
    field_simp at e; linarith
  obtain ⟨u, mem, e⟩ := exists_rise mem
  refine ⟨_, add_mem mem (Submodule.smul_mem _ ((w 1 - u 1).1 (.corner v)) (Submodule.subset_span (.inl rfl))), fun h k => Subtype.ext (funext fun p => ?_)⟩
  have round (j) : ∑ k, rise (j, k) (w h) = 0 := by
    simp only [rise_apply, sum_sub_distrib, sub_eq_zero]; exact Fintype.sum_equiv (.addRight 1) _ _ fun _ => rfl
  have c := eq_of_rise (φ := w h - u h⁻¹) fun (j, l) => by simp [e, val _ _ h k, round]
  have a := fixed le_rfl (.proj (Pos.corner v) ∘ₗ Submodule.subtype _) (fun (j, l) z => by
    have : l ≠ v j := fun e => z (e ▸ base j)
    simp [Pos.corner, this]) k 1
  have b : (u h⁻¹).1 (.corner v) = (u 1).1 (.corner v) := by
    clear e c
    induction mem using Submodule.span_induction with
    | mem _ z =>
      obtain rfl | ⟨j, α, β, rfl⟩ := z
      · rfl
      have := size_vecMul (mem_faceStabiliser.1 k _ _ (base j))
      simp only [Hs.corner] at this
      simp only [Submodule.coe_sub, Pi.sub_apply, unitAt_coe, size_smul, Pi.inv_apply, inv_inv, Pi.one_apply, inv_one, mul_one, ← vecMul_sl, Pos.corner, this]
    | zero => rfl
    | add _ _ _ _ a b => exact congr($a + $b)
    | smul c _ _ a => exact congr(c * $a)
  have := (c p).trans (c (.corner v)).symm
  simp at this a ⊢; linarith

end SteinbergForms.Unitary.Building
