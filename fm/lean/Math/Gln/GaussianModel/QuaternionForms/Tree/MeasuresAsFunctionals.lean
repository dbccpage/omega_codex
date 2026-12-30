import Gln.GaussianModel.QuaternionForms.Tree.InvariantProbabilities

noncomputable section
namespace QuaternionForms.Ram
open MeasureTheory Set Filter Topology Function

variable {I : Type} [TopologicalSpace I]

variable (I) in
abbrev Dual := C(I, ℝ) →L[ℝ] ℝ

section
variable [CompactSpace I] [MeasurableSpace I] [BorelSpace I]

theorem integrable_cont {E : Type*} [NormedAddCommGroup E] {μ : Measure I} [IsFiniteMeasure μ] {f : I → E} (c : Continuous f := by fun_prop) :
    Integrable f μ := c.integrable_of_hasCompactSupport (.of_compactSpace _)

open Classical in
def fn (μ : Measure I) : Dual I :=
  if _ : IsFiniteMeasure μ then
    LinearMap.mkContinuous ⟨⟨fun φ : C(I, ℝ) => ∫ σ, φ σ ∂μ, fun _ _ => integral_add integrable_cont integrable_cont⟩, fun c _ => integral_smul c _⟩
      (μ.real univ) fun φ => (norm_integral_le_of_norm_le_const (ae_of_all _ φ.norm_coe_le_norm)).trans_eq (mul_comm ..)
  else 0

theorem fn_apply (μ : Measure I) [h : IsFiniteMeasure μ] (φ : C(I, ℝ)) : fn μ φ = ∫ σ, φ σ ∂μ := by rw [fn, dite_eq_left h]; rfl

theorem fn_add (μ ν : Measure I) [IsFiniteMeasure μ] [IsFiniteMeasure ν] : fn (μ + ν) = fn μ + fn ν := by
  ext φ; simpa [fn_apply] using integral_add_measure integrable_cont integrable_cont

theorem eq_of_fn_eq [HasOuterApproxClosed I] {μ ν : Measure I} [IsFiniteMeasure μ] [IsFiniteMeasure ν] (h : fn μ = fn ν) : μ = ν :=
  ext_of_forall_integral_eq_of_IsFiniteMeasure fun φ => by simpa [fn_apply] using congr($h φ.toContinuousMap)
end

variable [Group I] [IsTopologicalGroup I]

def lt (σ : I) : C(I, ℝ) →L[ℝ] C(I, ℝ) := ContinuousMap.compCLM ℝ ℝ ⟨(σ * ·), by fun_prop⟩
def rt (σ : I) : C(I, ℝ) →L[ℝ] C(I, ℝ) := ContinuousMap.compCLM ℝ ℝ ⟨(· * σ), by fun_prop⟩
def iv : C(I, ℝ) →L[ℝ] C(I, ℝ) := ContinuousMap.compCLM ℝ ℝ ⟨(·⁻¹), by fun_prop⟩

variable {σ τ : I} {φ ψ : C(I, ℝ)} {μ ν ρ : Dual I} {J K : Subgroup I}

@[simp] theorem lt_apply : lt σ φ τ = φ (σ * τ) := rfl
@[simp] theorem rightTranslate_apply₈ : rt σ φ τ = φ (τ * σ) := rfl
@[simp] theorem compInv_apply : iv φ τ = φ τ⁻¹ := rfl
@[simp] theorem lt_one : lt 1 φ = φ := by ext; simp
@[simp] theorem rightTranslate_one₁₉ : rt 1 φ = φ := by ext; simp
@[simp] theorem lt_const : lt σ 1 = 1 := rfl
@[simp] theorem rightTranslate_const : rt σ 1 = 1 := rfl
@[simp] theorem lt_lt : lt τ (lt σ φ) = lt (σ * τ) φ := by ext; simp [mul_assoc]
@[simp] theorem rightTranslate_rightTranslate₁₅ : rt σ (rt τ φ) = rt (σ * τ) φ := by ext; simp [mul_assoc]
@[simp] theorem leftTranslate_rightTranslate : lt σ (rt τ φ) = rt τ (lt σ φ) := by ext; simp [mul_assoc]
@[simp] theorem inversion_inversion₂ : iv (iv φ) = φ := by ext; simp
@[simp] theorem compInv_lt : iv (lt σ φ) = rt σ⁻¹ (iv φ) := by ext; simp
@[simp] theorem compInv_rt : iv (rt σ φ) = lt σ⁻¹ (iv φ) := by ext; simp

@[fun_prop] theorem continuous_lt (φ : C(I, ℝ)) : Continuous (lt · φ) := (ContinuousMap.curry ⟨fun p : I × I => φ (p.1 * p.2), by fun_prop⟩).continuous
@[fun_prop] theorem continuous_rightTranslate (φ : C(I, ℝ)) : Continuous (rt · φ) := (ContinuousMap.curry ⟨fun p : I × I => φ (p.2 * p.1), by fun_prop⟩).continuous
theorem continuous_apply_lt (μ : Dual I) (φ : C(I, ℝ)) : Continuous fun σ => μ (lt σ φ) := μ.continuous.comp (continuous_lt φ)

def Below (μ ν : Dual I) : Prop := ∀ φ, ∃ σ, μ φ ≤ ν (lt σ φ)

def Balanced (ν : Dual I) : Prop := ∀ τ, ∃ σ, ∀ φ, ν (rt τ φ) = ν (lt σ φ)

def stab (μ : Dual I) : Subgroup I where
  carrier := {τ | ∀ φ, μ (rt τ φ) = μ φ}
  one_mem' := by simp
  mul_mem' a b φ := by rw [← rightTranslate_rightTranslate₁₅, a, b]
  inv_mem' {τ} a φ := by simpa using (a (rt τ⁻¹ φ)).symm

theorem mem_stab : τ ∈ stab μ ↔ ∀ φ, μ (rt τ φ) = μ φ := .rfl

theorem isClosed_stab (μ : Dual I) : IsClosed (stab μ : Set I) := by
  change IsClosed {τ | ∀ φ, _}; rw [ofPred_forall]
  exact isClosed_iInter fun φ => isClosed_eq (μ.continuous.comp (continuous_rightTranslate φ)) continuous_const

theorem Below.stab_le (h : Below μ ν) : stab ν ≤ stab μ := fun τ m => by
  have k (φ) : μ (rt τ φ) ≤ μ φ := let ⟨σ, e⟩ := h (rt τ φ - φ); by simpa [m _] using e
  exact fun φ => (k φ).antisymm (by simpa using k (-φ))

theorem Below.trans (h : Below μ ν) (k : Below ν ρ) : Below μ ρ := fun φ =>
  let ⟨σ, a⟩ := h φ; let ⟨τ, b⟩ := k (lt σ φ); ⟨σ * τ, by simpa using a.trans b⟩

theorem below_lt (μ : Dual I) (σ) : Below μ (μ ∘L lt σ) := fun _ => ⟨σ⁻¹, by simp⟩
theorem lt_below (μ : Dual I) (σ) : Below (μ ∘L lt σ) μ := fun _ => ⟨σ, le_rfl⟩
@[simp] theorem stab_lt : stab (μ ∘L lt σ) = stab μ := le_antisymm (below_lt _ _).stab_le (lt_below _ _).stab_le

theorem Balanced.normal (h : Balanced ν) : (stab ν).Normal :=
  ⟨fun n m τ φ => let ⟨σ, e⟩ := h τ; by rw [← rightTranslate_rightTranslate₁₅, ← rightTranslate_rightTranslate₁₅, e, leftTranslate_rightTranslate, m, ← e]; simp⟩

theorem Balanced.lt (h : Balanced ν) (γ : I) : Balanced (ν ∘L lt γ) := fun τ => let ⟨σ, e⟩ := h τ; ⟨γ * σ * γ⁻¹, by simp [e]⟩

def Inv (J : Subgroup I) (φ : C(I, ℝ)) : Prop := ∀ τ ∈ J, rt τ φ = φ

theorem Inv.mono (h : Inv J φ) (l : K ≤ J) : Inv K φ := fun _ m => h _ (l m)
theorem Inv.lt (h : Inv J φ) (σ) : Inv J (lt σ φ) := fun τ m => by rw [← leftTranslate_rightTranslate, h τ m]
theorem Inv.sub (h : Inv J φ) (k : Inv J ψ) : Inv J (φ - ψ) := fun τ m => by simp [h τ m, k τ m]
theorem Inv.lt_eq [n : J.Normal] (h : Inv J φ) (m : τ ∈ J) : Ram.lt τ φ = φ := by ext σ; simpa [mul_assoc] using congr($(h _ (n.conj_mem' τ m σ)) σ)
theorem Inv.rt [n : J.Normal] (h : Inv J φ) (σ) : Inv J (rt σ φ) := fun τ m => by simpa [mul_assoc] using congr(Ram.rt σ $(h _ (n.conj_mem' τ m σ)))

variable [CompactSpace I]

def top (μ : Dual I) (φ : C(I, ℝ)) : ℝ := ⨆ σ, μ (lt σ φ)

theorem apply_le_top (μ : Dual I) (φ σ) : μ (lt σ φ) ≤ top μ φ := le_ciSup (isCompact_range (continuous_apply_lt μ φ)).bddAbove σ

theorem exists_top (μ : Dual I) (φ) : ∃ σ, μ (lt σ φ) = top μ φ := (isCompact_range (continuous_apply_lt μ φ)).sSup_mem (range_nonempty _)

theorem below_iff : Below μ ν ↔ ∀ φ, top μ φ ≤ top ν φ :=
  ⟨fun h φ => ciSup_le fun σ => let ⟨τ, e⟩ := h (lt σ φ); e.trans (by simpa using apply_le_top ..),
    fun h φ => (exists_top ν φ).imp fun σ e => by simpa [e] using (apply_le_top μ φ 1).trans (h φ)⟩

@[simp] theorem top_lt : top (μ ∘L lt σ) φ = top μ φ := (below_iff.1 (lt_below _ _) φ).antisymm (below_iff.1 (below_lt _ _) φ)

variable [MeasurableSpace I] [BorelSpace I]

def avg (J : Subgroup I) (φ : C(I, ℝ)) : C(I, ℝ) := ∫ τ, rt τ φ ∂prob J

theorem map_avg {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] (f : C(I, ℝ) →L[ℝ] E) :
    f (avg J φ) = ∫ τ, f (rt τ φ) ∂prob J := (f.integral_comp_comm (integrable_cont (continuous_rightTranslate φ))).symm

theorem avg_apply : avg J φ σ = ∫ τ, φ (σ * τ) ∂prob J := map_avg (ContinuousMap.evalCLM ℝ σ)
theorem inv_avg (h : IsCompact (J : Set I)) (φ) : Inv J (avg J φ) := fun τ m => by simpa [map_avg] using! integral_prob_mul_left h m (rt · φ)

variable [T2Space I]

theorem apply_avg (h : IsCompact (J : Set I)) (l : J ≤ stab μ) : μ (avg J φ) = μ φ := by
  rw [map_avg, integral_congr_ae ((ae_prob h).mono fun τ m => l m φ)]; simp

theorem mem_of_inv (k : IsClosed (J : Set I)) (h : ∀ φ, Inv J φ → φ 1 ≤ φ τ) : τ ∈ J := by
  by_contra n
  obtain ⟨φ, z, o, -⟩ := exists_continuous_zero_one_of_isClosed (k.preimage (continuous_const_mul τ⁻¹)) k
    (disjoint_left.2 fun σ a b => n (by simpa using J.mul_mem b (J.inv_mem a)))
  have := h _ (inv_avg k.isCompact φ)
  rw [avg_apply, avg_apply, integral_congr_ae (g := fun _ => 1) ((ae_prob k.isCompact).mono fun σ m => by simpa using o m),
    integral_congr_ae (f := fun σ => φ (τ * σ)) (g := 0) ((ae_prob k.isCompact).mono fun σ m => z (by simpa))] at this
  norm_num at this

theorem exists_peak (ν : Dual I) (φ : C(I, ℝ)) : ∃ ψ, ∀ μ, Below μ ν → μ ψ ≤ ν ψ ∧ (μ φ ≠ ν φ → μ ψ < ν ψ) := by
  let m : Measure I := .haar
  let f (μ : Dual I) : C(I, ℝ) := ⟨_, continuous_apply_lt μ φ⟩
  let Ψ (μ : Dual I) : C(I, ℝ) := ∫ σ, f μ σ⁻¹ • lt σ⁻¹ φ ∂m
  have e (μ ρ : Dual I) : ρ (Ψ μ) = ∫ σ, f μ σ⁻¹ * f ρ σ⁻¹ ∂m := by
    rw [← ρ.integral_comp_comm (φ := fun σ => f μ σ⁻¹ • lt σ⁻¹ φ) (integrable_cont (((f μ).continuous.smul (continuous_lt φ)).comp' continuous_inv))]; simp [f]
  have q (μ ρ : Dual I) : ∫ σ, (f μ σ⁻¹ - f ρ σ⁻¹) ^ 2 ∂m = μ (Ψ μ) + ρ (Ψ ρ) - 2 * ρ (Ψ μ) := by
    rw [e, e, e, ← integral_add integrable_cont integrable_cont, ← integral_const_mul, ← integral_sub integrable_cont integrable_cont]
    congr; ext; ring
  refine ⟨Ψ ν, fun μ b => ?_⟩
  obtain ⟨τ, l⟩ := b (Ψ μ)
  have a : (ν ∘L lt τ) (Ψ (ν ∘L lt τ)) = ν (Ψ ν) := by rw [e, e, ← integral_mul_left_eq_self _ τ]; simp [f]
  have p (μ ρ) := (q μ ρ) ▸ integral_nonneg (μ := m) (f := fun σ => (f μ σ⁻¹ - f ρ σ⁻¹) ^ 2) fun _ => sq_nonneg _
  have := p μ (ν ∘L lt τ)
  rw [a, ContinuousLinearMap.comp_apply] at this
  refine ⟨by linarith [p ν μ], fun n => ?_⟩
  have := Continuous.integral_pos_of_hasCompactSupport_nonneg_nonzero (μ := m) (f := fun σ => (f ν σ⁻¹ - f μ σ⁻¹) ^ 2) (x := 1) (by fun_prop)
    (.of_compactSpace _) (fun _ => sq_nonneg _) (by simpa [f, sub_eq_zero] using n.symm)
  linarith [q ν μ]

theorem exists_barrier {U : I → Dual I} (c : ∀ φ, Continuous (U · φ)) (b : ∀ σ, Below (U σ) ν) {g : I → ℝ} (k : Continuous g)
    (p : ∀ σ, U σ = ν → 0 < g σ) : ∃ ψ, ∀ σ, U σ ψ - ν ψ < g σ := by
  let C := {ψ // ∀ σ, U σ ψ ≤ ν ψ}
  have : Nonempty C := ⟨0, by simp⟩
  obtain ⟨ψ, e⟩ := isCompact_univ.elim_directed_cover (fun ψ : C => {σ | U σ ψ - ν ψ < g σ}) (fun ψ => isOpen_lt ((c _).sub continuous_const) k)
    (fun σ _ => mem_iUnion.2 <| by
      by_cases h : U σ = ν
      · exact ⟨⟨0, by simp⟩, by simpa using p σ h⟩
      obtain ⟨φ, n⟩ := DFunLike.ne_iff.1 h
      obtain ⟨ψ, e⟩ := exists_peak ν φ
      obtain ⟨N, l⟩ := exists_lt_nsmul (sub_pos.2 ((e _ (b σ)).2 n)) (-g σ)
      refine ⟨⟨(N : ℝ) • ψ, fun τ => by simp only [map_smul, smul_eq_mul]; gcongr; exact (e _ (b τ)).1⟩, ?_⟩
      simp at l ⊢; linarith)
    (fun φ ψ => ⟨⟨φ + ψ, fun σ => by simpa using add_le_add (φ.2 σ) (ψ.2 σ)⟩,
      fun σ m => by have := ψ.2 σ; simp at m ⊢; linarith, fun σ m => by have := φ.2 σ; simp at m ⊢; linarith⟩)
  exact ⟨ψ, fun σ => e (mem_univ σ)⟩

theorem exists_eq_of_below {U : I → Dual I} (c : ∀ φ, Continuous (U · φ)) (b : ∀ σ, Below (U σ) ν) (h : ∀ φ, ∃ σ, ν φ ≤ U σ φ) : ∃ σ, U σ = ν := by
  by_contra! n
  obtain ⟨ψ, e⟩ := exists_barrier c b (g := 0) continuous_const (by simp [n])
  obtain ⟨σ, l⟩ := h ψ
  exact (e σ).not_ge (sub_nonneg.2 l)

theorem Below.antisymm (h : Below μ ν) (k : Below ν μ) : ∃ σ, μ ∘L lt σ = ν :=
  exists_eq_of_below (continuous_apply_lt μ) (fun σ => (lt_below μ σ).trans h) k

theorem Below.antisymm_inversion (h : Below (μ ∘L iv) (ν ∘L iv)) (k : Below ν μ) (n : Balanced (ν ∘L iv)) : ∃ σ, μ ∘L lt σ = ν := by
  refine (exists_eq_of_below (U := fun σ => μ ∘L lt σ ∘L iv) (ν := ν ∘L iv) (fun _ => continuous_apply_lt μ _) (fun τ φ => ?_) fun φ => k _).imp
    fun σ e => by ext φ; simpa using congr($e (iv φ))
  obtain ⟨σ, l⟩ := h (rt τ⁻¹ φ)
  obtain ⟨γ, e⟩ := n τ⁻¹
  rw [leftTranslate_rightTranslate, e, lt_lt] at l
  exact ⟨_, le_trans (by simp) l⟩

def top₂ (μ ν : Dual I) (φ ψ : C(I, ℝ)) : ℝ := ⨆ σ, μ (lt σ φ) + ν (lt σ ψ)

omit [MeasurableSpace I] [BorelSpace I] [T2Space I] in
theorem le_top₂ (μ ν : Dual I) (φ ψ σ) : μ (lt σ φ) + ν (lt σ ψ) ≤ top₂ μ ν φ ψ :=
  le_ciSup (isCompact_range ((continuous_apply_lt μ φ).add (continuous_apply_lt ν ψ))).bddAbove σ

theorem le_on_sheet {a b : Dual I} {p q : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q) (one : p + q = 1) (i : ∀ σ, ν ∘L lt σ = ν → lt σ φ = φ)
    (h : ∀ ψ, top₂ μ ν φ ψ ≤ p * top₂ a ν φ ψ + q * top₂ b ν φ ψ) : μ φ ≤ p * a φ + q * b φ := by
  refine le_of_forall_pos_le_add fun δ pos => ?_
  obtain ⟨ψ, e⟩ := exists_barrier (U := fun σ => ν ∘L lt σ) (continuous_apply_lt ν) (lt_below ν)
    (g := fun σ => min (a φ + δ - a (lt σ φ)) (b φ + δ - b (lt σ φ)))
    ((continuous_const.sub (continuous_apply_lt ..)).min (continuous_const.sub (continuous_apply_lt ..))) fun σ e => by simpa [i σ e]
  simp only [lt_min_iff, ContinuousLinearMap.comp_apply] at e
  have l := (le_top₂ μ ν φ ψ 1).trans (h ψ)
  have x : top₂ a ν φ ψ ≤ a φ + δ + ν ψ := ciSup_le fun σ => by linarith [(e σ).1]
  have y : top₂ b ν φ ψ ≤ b φ + δ + ν ψ := ciSup_le fun σ => by linarith [(e σ).2]
  simp only [lt_one] at l
  linear_combination l + p * x + q * y + (δ + ν ψ) * one

end QuaternionForms.Ram
