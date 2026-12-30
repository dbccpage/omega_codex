import Gln.Reciprocity.FontaineMazur.JetTransfer.Pencil.Defs
import Gln.Reciprocity.FontaineMazur.Windows.FullVectors

open Finset Filter Topology MetricLattice CompleteMetricLattice NumberField IsDedekindDomain Discrete CatZeroCone
open EuclideanCone ModP FontaineMazurTheory.Window
open Real (exp log)
open scoped NNReal RealInnerProductSpace
noncomputable section
namespace FontaineMazurTheory.Transfer

variable {F T : Type} [Field F] [NumberField F] {X : FiltrationCone F} {Λ : DepthSpace} {G : Ground Λ}
  {P : PrimeDepths Λ} {V : FieldDepths P F}

namespace Plane

open FiltrationCone

variable {ℓ : ℕ} {a b : DigitProfile} {c c' : OnePoint (𝓞 F)}

theorem flat_apply (j μ) : (flat ℓ j μ : ℝ) = if j < 1 ∧ μ ∈ Set.Ioc (1 : ℝ) ℓ then 1 else 0 := by
  rw [flat, DigitProfile.window_apply]; split_ifs <;> rfl

theorem steep_apply (j μ) : (steep ℓ j μ : ℝ) = if j < 1 ∧ μ ∈ Set.Ioc (1 : ℝ) ℓ then μ else 0 := by
  by_cases h : j = 0 <;> by_cases m : μ ∈ Set.Ioc (1 : ℝ) ℓ <;> simp [steep, h, m, Profile.ramp, -Set.mem_Ioc]
  rw [max_eq_left (by linarith [m.1]), min_eq_left m.2]

theorem flat_le_steep : flat ℓ ≤ steep ℓ := fun j μ => by
  rw [← NNReal.coe_le_coe, flat_apply, steep_apply]; split_ifs with h; exacts [h.2.1.le, le_rfl]

theorem steep_le : steep ℓ ≤ (ℓ : ℝ≥0) • flat ℓ := fun j μ => show (steep ℓ j μ : ℝ) ≤ ℓ * flat ℓ j μ by
  rw [flat_apply, steep_apply]; split_ifs with h; exacts [by simpa using h.2.2, by simp]

theorem isSupportedIn_flat : (flat ℓ).IsSupportedIn 1 1 ℓ := DigitProfile.isSupportedIn_window _ _ _

theorem isSupportedIn_steep : (steep ℓ).IsSupportedIn 1 1 ℓ := (isSupportedIn_flat.smul _).of_le steep_le

theorem isLow_steep : IsLow (steep ℓ) := fun j μ pos => by rw [steep_apply]; split_ifs <;> linarith

theorem isLow_flat : IsLow (flat ℓ) := fun j μ pos => (NNReal.coe_le_coe.2 (flat_le_steep j μ)).trans (isLow_steep j μ pos)

theorem oneDigit (ha : a.IsSupportedIn 1 1 ℓ) : OneDigit a := ⟨1, one_pos, _, ha⟩

variable [prime : Fact ℓ.Prime]

variable (ℓ) in
theorem two_le : (2 : ℝ) ≤ ℓ := mod_cast prime.out.two_le

variable (ℓ) in
theorem half_le_log : 1 / 2 ≤ log ℓ := by linarith [Real.log_le_log two_pos (two_le ℓ), Real.log_two_gt_d9]

theorem logInner_eq_integral (ha : a.IsSupportedIn 1 1 ℓ) (f : ℝ → ℝ)
    (eq : ∀ μ ∈ Set.Ioc (1 : ℝ) ℓ, (a 0 μ * b 0 μ : ℝ) = f μ * μ) : logInner a b = ∫ μ in (1 : ℝ)..ℓ, f μ := by
  rw [(oneDigit ha).logInner_eq, intervalIntegral.integral_of_le (by linarith [two_le ℓ]),
    MeasureTheory.setIntegral_eq_of_subset_of_forall_diff_eq_zero (s := Set.Ioc (1 : ℝ) ℓ) measurableSet_Ioi
      (fun μ h => one_pos.trans h.1) fun μ h => by simp [not_not.1 fun ne => h.2 (ha (i := 0) ne).2]]
  exact MeasureTheory.setIntegral_congr_fun measurableSet_Ioc fun μ h => div_eq_of_eq_mul (one_pos.trans h.1).ne' (eq μ h)

theorem logMass_flat : logMass (flat ℓ) = log ℓ := by
  simpa using! DigitProfile.logMass_window (j := 1) one_pos (one_le_two.trans (two_le ℓ))

theorem logInner_flat : logInner (flat ℓ) (flat ℓ) = log ℓ :=
  (DigitProfile.logInner_eq_logMass_of_eq_one_on_support fun j μ => by
    rw [flat, DigitProfile.window_apply]; split_ifs <;> simp).trans logMass_flat

theorem logInner_flat_steep : logInner (flat ℓ) (steep ℓ) = ℓ - 1 := by
  rw [logInner_eq_integral isSupportedIn_flat (fun _ => 1) fun μ h => by simp [flat_apply, steep_apply, h.1, h.2]]
  simp

theorem logInner_steep : logInner (steep ℓ) (steep ℓ) = (ℓ ^ 2 - 1) / 2 := by
  rw [logInner_eq_integral isSupportedIn_steep (fun μ => μ) fun μ h => by simp [steep_apply, h.1, h.2]]
  simp

theorem degree_pos : 0 < degree ℓ :=
  have := one_half_pos.trans_le (half_le_log ℓ)
  div_pos (by linarith [two_le ℓ]) (by positivity)

variable (X) in
theorem alwaysFull_seed (ha : a.IsSupportedIn 1 1 ℓ) : AlwaysFull X (fun _ => a) fun o k => (seed ℓ o k).val := by
  have key (q) (eq : q = ℓ ^ 1) (E : SampleSpace → Fin 2 → ZMod q) (hE : Uniform E) :
      AlwaysFull X (fun _ => a) fun o k => (E o k).val := by
    subst eq
    exact alwaysFull_val prime.out one_pos (fun _ => by simpa using ha) hE
  exact key ℓ (by simp) _ (uniform_seed ℓ)

variable (X) in
theorem alwaysFull_pair (ha : a.IsSupportedIn 1 1 ℓ) (hb : b.IsSupportedIn 1 1 ℓ) (ne : c ≠ c') :
    AlwaysFull X (Sum.elim (fun _ => a) fun _ => b) (concat (form ℓ c) (form ℓ c')) := by
  let row (c : OnePoint (𝓞 F)) : Fin 2 → 𝓞 F := c.elim ![0, 1] (![1, ·])
  have det : (Matrix.of ![row c, row c']).toLin'.det ≠ 0 := by
    rw [LinearMap.det_toLin', Matrix.det_fin_two]
    cases c <;> cases c' <;> simpa [row, sub_eq_zero] using ne.symm
  convert (((alwaysFull_seed X (ha.add hb)).linearMap det fun _ _ _ => le_rfl).comp
    (e := Sum.elim (fun _ : Unit => 0) fun _ : Unit => 1) (by decide)).of_le (b := Sum.elim (fun _ => a) fun _ => b)
      (by rintro (_ | _) <;> simp) using 1
  funext o k
  rcases k with _ | _ <;> [cases c; cases c'] <;> simp [row, form, Matrix.mulVec, dotProduct]

theorem exists_other (c : OnePoint (𝓞 F)) : ∃ c', c ≠ c' := (exists_ne c).imp fun _ => Ne.symm

variable (X) in
theorem alwaysFull_form (ha : a.IsSupportedIn 1 1 ℓ) (c : OnePoint (𝓞 F)) : AlwaysFull X (fun _ => a) (form ℓ c) :=
  (alwaysFull_pair X ha ha (exists_other c).choose_spec).comp Sum.inl_injective

theorem path_eq_info {κ Γ : Type} [Fintype κ] [DecidableEq κ] [Fintype Γ] {U} {E : SampleSpace → Γ}
    (h : AlwaysFull X (fun _ : κ => flat ℓ) U) (hE : Uniform E) (factors : U.FactorsThrough E)
    (card : Fintype.card Γ = ℓ ^ Fintype.card κ) (u : ℝ) : path X (fun _ => flat ℓ) U u = info X E :=
  (h.full u).digitPoint_eq_info_of_entropy_eq_profileMass (by rw [flat, dilate_window]; exact isIndicator_window) hE factors
    (by simp [hE.entropy_eq, card, profileMass, (oneDigit isSupportedIn_flat).logMass_dilate, logMass_flat])

omit [NumberField F] in
theorem factorsThrough_form (c : OnePoint (𝓞 F)) : (form ℓ c).FactorsThrough (seed ℓ) := fun _ _ h => by
  unfold form; rw [h]

theorem path_coneAdd_path (ne : c ≠ c') (u : ℝ) :
    path X (fun _ => flat ℓ) (form ℓ c) u ∔ path X (fun _ => flat ℓ) (form ℓ c') u = info X (seed ℓ) := by
  have h := alwaysFull_pair (ℓ := ℓ) X isSupportedIn_flat isSupportedIn_flat ne
  have full := h.full u
  rw [dilate_sumElim] at full
  refine full.digitPoint_sumElim.symm.trans ?_
  rw [Sum.elim_lam_const_lam_const] at h ⊢
  exact path_eq_info h (uniform_seed ℓ) (fun _ _ h => by simp only [concat, factorsThrough_form _ h]) (by simp) u

theorem path_zero (u : ℝ) : path X (fun _ => flat ℓ) (form ℓ (.some 0)) u = info X (seed ℓ · 0) :=
  path_eq_info (alwaysFull_form X isSupportedIn_flat _) ((uniform_seed ℓ).comp (isBalanced_eval 0))
    (fun o o' (h : seed ℓ o 0 = seed ℓ o' 0) => funext fun _ => by simp [form, h]) (by simp) u

theorem path_infty (u : ℝ) : path X (fun _ => flat ℓ) (form ℓ .infty) u = info X (seed ℓ · 1) :=
  path_eq_info (alwaysFull_form X isSupportedIn_flat _) ((uniform_seed ℓ).comp (isBalanced_eval 1))
    (fun o o' (h : seed ℓ o 1 = seed ℓ o' 1) => funext fun _ => by simp [form, h]) (by simp) u

end Plane

end FontaineMazurTheory.Transfer
