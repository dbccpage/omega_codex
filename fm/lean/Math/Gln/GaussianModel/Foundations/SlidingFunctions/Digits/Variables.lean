import Gln.GaussianModel.Foundations.Statement.Coherence

noncomputable section
namespace GaussianFoundations.SlidingFunctions
open GaussianFoundations.Flag GaussianFoundations.Motives Set Function MeasureTheory ProbabilityTheory
export GaussianFoundations.Motives.Digit (lead)
variable {L : Lin} [World L] {ℓ N n m : ℕ} {I A α β : Type}

theorem nonempty_digits (L : Lin) [World L] [HasReadings L] (ℓ : ℕ) [Fact (1 < ℓ)] : Nonempty (Digits L ℓ) :=
  let ⟨R, e⟩ := HasReadings.sited (L := L) ℓ Digit; ⟨R, e⟩

def pull (γ : Gate I A) (x : I → A) : I → A := γ⁻¹.1 x

@[simp] theorem pull_one (x : I → A) : pull 1 x = x := rfl
@[simp] theorem pull_mul (γ δ : Gate I A) (x) : pull (γ * δ) x = pull δ (pull γ x) := rfl
theorem pull_inv (γ : Gate I A) (x) : pull γ⁻¹ x = γ.1 x := rfl
@[simp] theorem pull_inv_pull (γ : Gate I A) (x) : pull γ⁻¹ (pull γ x) = x := γ.1.apply_symm_apply x
@[simp] theorem pull_pull_inv (γ : Gate I A) (x) : pull γ (pull γ⁻¹ x) = x := γ.1.symm_apply_apply x
theorem gate_ext {γ δ : Gate I A} (h : ∀ x, pull γ x = pull δ x) : γ = δ := inv_injective (Subtype.ext (Equiv.ext h))

namespace Digits
variable (R : Digits L ℓ) {S T : Set Digit} {k : State ℓ → α} {γ : Gate Digit (Fin ℓ)} {y : L.SubspaceFlag}

def readings : Readings L ℓ Digit :=
  ⟨R.toCharts, R.entropic, R.site, fun γ c => image_univ ▸ R.on_flags ⟨γ, c, γ.2.choose_spec.2.mono (subset_univ _), subset_univ _, rfl⟩,
    fun S => ⟨1, R.site '' S, fun _ m => by simpa using R.on_flags m,
      fun _ m t => by simpa using On.mono (R.on_flags m t) (image_compl_subset R.site.injective)⟩⟩

@[simp] theorem readings_toCharts : R.readings.toCharts = R.toCharts := rfl

theorem disjoint_sites (d : Disjoint S T) : Disjoint (R.site '' S) (R.site '' T) := (disjoint_image_iff R.site.injective).2 d

theorem factors (d : Disjoint S T) : Factors (fun X : L.Sub Unit => On (R.site '' S) X) fun X => On (R.site '' T) X :=
  factors_on (R.disjoint_sites d)

theorem gate_eq_self (g : GateOn T γ.1) (h : y.In (On (R.site '' S) ·)) (d : Disjoint S T) : R.gate γ • y = y :=
  Aut.smul_flag_eq_self (R.on_gate g) fun t => On.mono (h t) (R.disjoint_sites d).subset_compl_right

variable [Fact (1 < ℓ)]

theorem on_flag (r : Reads k n) (d : DependsOn k S) : (R.flag k).In (On (R.site '' S) ·) := R.on_of (R.of_flag r d)

theorem digits_lemma1 (r : Reads k n) (γ) : R.gate γ • R.flag k = R.flag fun x => k (pull γ x) := R.gate_smul_flag_of_reads r γ

end Digits

theorem lead_add_toAddCircle {q : ℕ} [NeZero q] (t : UnitAddCircle) (j : ZMod q) : lead q (t + j.toAddCircle) = lead q t + j := by
  induction t using QuotientAddGroup.induction_on
  rw [ZMod.toAddCircle_apply, ← AddCircle.coe_add, Motives.Digit.lead_coe, Motives.Digit.lead_coe, mul_add, mul_div_cancel₀ _ (NeZero.ne _),
    Int.floor_add_natCast]
  simp

@[simp] theorem lead_zero (q : ℕ) : lead q 0 = 0 := by simpa using Motives.Digit.lead_coe q 0

@[simp] theorem lead_toAddCircle {q : ℕ} [NeZero q] (j : ZMod q) : lead q j.toAddCircle = j := by simpa using lead_add_toAddCircle 0 j

theorem exists_carry {q K : ℕ} {s t : UnitAddCircle} (h : q * dist s t ≤ K) : ∃ e : ℤ, |e| ≤ K ∧ lead q s = lead q t + e := by
  obtain ⟨d, rfl, e⟩ : ∃ d : ℝ, s = t + d ∧ dist s t = |d| := by
    obtain ⟨d, e⟩ := QuotientAddGroup.mk_surjective (s - t)
    exact ⟨d - _root_.round d, by simp [e, (AddCircle.coe_eq_zero_iff (1 : ℝ) (x := _root_.round d)).2 (by simp)],
      by rw [dist_eq_norm, ← e, UnitAddCircle.norm_eq]⟩
  induction t using QuotientAddGroup.induction_on with | _ t
  have b : |q * d| ≤ K := by rwa [abs_mul, Nat.abs_cast, ← e]
  refine ⟨⌊q * (t + d)⌋ - ⌊q * t⌋, ?_, by rw [← AddCircle.coe_add, Motives.Digit.lead_coe, Motives.Digit.lead_coe]; simp⟩
  rw [abs_sub_le_iff, sub_le_iff_le_add', sub_le_iff_le_add', ← Int.floor_add_natCast, ← Int.floor_add_natCast]
  constructor <;> apply Int.floor_mono <;> linarith [abs_le.1 b]

section
variable [Fact (1 < ℓ)]

theorem reads_const (a : α) : Reads (fun _ : I → Fin ℓ => a) 0 := ⟨.const _, by simp⟩

@[simp] theorem flag_const (R : Charts L ℓ I) (a : α) : R.flag (fun _ => a) = 0 := by simpa using R.norm_flag (reads_const a)

theorem reads_of_gates [AddCommGroup β] [Fintype β] {k : (I → Fin ℓ) → α} {a : (I → Fin ℓ) → β} (r : Reads k n) (f : Finitary a)
    (card : Fintype.card β = ℓ ^ m) (h : ∀ v, ∃ γ : Gate I (Fin ℓ), ∀ ω, k (γ.1 ω) = k ω ∧ a (γ.1 ω) = a ω + v) :
    Reads (fun ω => (k ω, a ω)) (n + m) := by
  have F := r.finitary.pair f
  refine ⟨F, fun o => ?_⟩
  let P j := unif.real {ω | (k ω, a ω) = (k o, j)}
  have c j : P j = P 0 := let ⟨γ, e⟩ := h j; by simpa [P, e] using (unif_real_comp_gate (F.map (· = (k o, j))) γ).symm
  have s : ∑ j, P j = unif.real {ω | k ω = k o} := by
    rw [← measureReal_iUnion_fintype (fun i j n => by simp +contextual [onFun, disjoint_left, n]) fun j => (F.map (· = (k o, j))).measurableSet]
    congr; ext; simp
  refine (c _).trans ?_
  rw [pow_add, ← r.fibre o, ← s]; simp [c, card, field, NeZero.ne]

end

variable {k : State ℓ → α} {k' : State ℓ → β} {x f : State ℓ → UnitAddCircle}

namespace VariesOn
variable (h : VariesOn N k x)
include h

theorem of_factors (e : k'.FactorsThrough k) : VariesOn N k' x := ⟨h.1, h.2, h.3.imp fun _ h ω => ⟨e (h ω).1, (h ω).2⟩⟩
theorem isVariable : IsVariable N x := h.of_factors fun _ _ _ => rfl

theorem add (F : Finitary f) (e : f.FactorsThrough k) : VariesOn N k fun ω => x ω + f ω :=
  ⟨h.1, (h.2.pair F).map fun a => a.1 + a.2, h.3.imp fun _ h ω => ⟨(h ω).1, by simp [h, e (h ω).1, add_right_comm]⟩⟩

theorem comp (δ : Gate Digit (Fin ℓ)) : VariesOn N (fun ω => k (δ.1 ω)) fun ω => x (δ.1 ω) :=
  let ⟨γ, e⟩ := h.3; ⟨h.1, h.2.gate δ, δ⁻¹ * γ * δ, by simp [e]⟩

theorem neg : VariesOn N k fun ω => -x ω := by
  obtain ⟨γ, e⟩ := h.3
  exact ⟨h.1, h.2.map _, γ⁻¹, γ.1.surjective.forall.2 (by simp [e])⟩

variable [Fact (1 < ℓ)]

theorem exists_gate (j : ZMod (ℓ ^ N)) : ∃ γ : Gate Digit (Fin ℓ), ∀ ω, k (γ.1 ω) = k ω ∧ x (γ.1 ω) = x ω + j.toAddCircle := by
  obtain ⟨j, rfl⟩ := ZMod.natCast_zmod_surjective j
  obtain ⟨γ, e⟩ := h.3
  simp only [ZMod.toAddCircle_natCast]
  induction j with
  | zero => exact ⟨1, by simp⟩
  | succ j ih => obtain ⟨δ, d⟩ := ih; exact ⟨γ * δ, by simp [e, d, add_div, add_assoc]⟩

theorem mono (p : 0 < m) (l : m ≤ N) : VariesOn m k x := by
  refine ⟨p, h.2, ?_⟩
  obtain ⟨a, rfl⟩ := exists_add_of_le l
  convert h.exists_gate (ℓ ^ a : ℕ)
  rw [ZMod.toAddCircle_natCast]; congr 1; simp [pow_add, field, NeZero.ne]

theorem reads (r : Reads k n) : Reads (fun ω => (k ω, lead (ℓ ^ N) (x ω))) (n + N) :=
  reads_of_gates r (h.2.map _) (by simp) fun j => (h.exists_gate j).imp fun _ e => by simp [e, lead_add_toAddCircle]

theorem reads_lead : Reads (fun ω => lead (ℓ ^ N) (x ω)) N := by simpa using (h.isVariable.reads (reads_const _)).congr (by simp)

theorem flag (R : Charts L ℓ Digit) (r : Reads k n) :
    (R.flag fun ω => (k ω, lead (ℓ ^ N) (x ω))) = R.flag k + (R.flag fun ω => lead (ℓ ^ N) (x ω)) ∧
      pair (R.flag k) (R.flag fun ω => lead (ℓ ^ N) (x ω)) = 0 :=
  R.flag_indep r h.reads_lead (h.reads r)

theorem apart (F : Finitary k) {S : Set Digit} (s : DependsOn k S) (d : DependsOn x S) (d' : DependsOn k' Sᶜ) :
    VariesOn N (fun ω => (k' ω, k ω)) x := by
  obtain ⟨T, u, d⟩ := (F.pair h.2).exists_subset (dependsOn_pair s d)
  obtain ⟨δ, e⟩ := h.3
  obtain ⟨γ, g, e⟩ := exists_gateOn_of_exists_gate (γ := δ) d (dependsOn_map d fun a => (a.1, a.2 + ↑((ℓ : ℝ) ^ N)⁻¹)) (by simp [e])
  exact ⟨h.1, h.2, γ, by simpa [g.fix d' (disjoint_compl_left.mono_right u)] using e⟩

end VariesOn

theorem variesOn_iff [Fact (1 < ℓ)] (h : Finitary k) : VariesOn N k x ↔
    0 < N ∧ Finitary x ∧ ∀ a, unif.real {ω | (k ω, x ω) = a} = unif.real {ω | (k ω, x ω + ↑((ℓ : ℝ) ^ N)⁻¹) = a} := by
  refine ⟨fun ⟨p, f, γ, e⟩ => ⟨p, f, fun a => by simpa only [e] using (unif_real_comp_gate ((h.pair f).map (· = a)) γ).symm⟩, fun ⟨p, f, e⟩ => ⟨p, f, ?_⟩⟩
  obtain ⟨T, d⟩ := h.pair f
  exact (exists_gate_of_law_eq d (dependsOn_map d fun a => (a.1, a.2 + ↑((ℓ : ℝ) ^ N)⁻¹)) e).imp fun _ h => by simpa using h.2

namespace Lead
variable {R : Digits L ℓ} (c : Lead R)

theorem digits_lemma1 (N γ x) : R.gate γ • c.flag N x = c.flag N fun ω => x (pull γ ω) := c.gate N γ x

theorem norm_le (N x) : ‖c.flag N x‖ ≤ 1 := by
  have h := c.moment N x .sq
  have v := variance_id_gaussianReal (μ := 0) (v := 1)
  rw [variance_of_integral_eq_zero aemeasurable_id (by simp)] at v
  rw [← cost_differenceMean_zero _ (φ := (· ^ 2)) (by fun_prop), cost_diffMean_sq, ← ofReal_integral_eq_lintegral_ofReal (f := fun t : ℝ => t ^ 2)
    (memLp_id_gaussianReal 2).integrable_sq (.of_forall sq_nonneg)] at h
  simp only [id] at v
  rw [v, ENNReal.ofReal_le_ofReal_iff (by simp)] at h
  exact le_of_abs_le (by simpa using h)

end GaussianFoundations.SlidingFunctions.Lead
