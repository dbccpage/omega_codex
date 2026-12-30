import Gln.GaussianModel.SteinbergForms.FactorTheorem.Tube.PolynomialBounds
import Gln.GaussianModel.SteinbergForms.FactorTheorem.Tube.Defs

namespace SteinbergForms.Lam.Tube

open GaussianFoundations Maass RankTwoForms SteinbergRankThree.Half SteinbergRankThree.Lam SteinbergRankThree.Lam.Cuts Factor Factor.Koszul Filter MeasureTheory Set
open SteinbergRankThree (AdicField Bop)
open scoped NNReal Pointwise

noncomputable section

variable [Datum] {σ : Scale} {K : Lin} [Tensor K] [ValuedField K] [AdicField σ K] {V : Set Gd} {B : Set LeafGroup} {δ ε : D'ˣ} {γ γ' : Fin 2 → Γ}

abbrev ProductSquare := Fin 2 → Hs₂

abbrev TubeGroup := Fin 2 → LeafGroup

def turn (γ : Fin 2 → Γ) (ε : D'ˣ) : D'ˣ := (γ 1).1 * ε * (γ 0).1⁻¹

@[simp] theorem turn_one : turn 1 ε = ε := by simp [turn]

theorem turn_mul : turn (γ * γ') ε = turn γ (turn γ' ε) := by simp [turn, mul_assoc]

@[simp] theorem turn_inj : turn γ δ = turn γ ε ↔ δ = ε := by simp [turn]

def sheet (V : Set Gd) (ε : D'ˣ) : Set TubeGroup := {g | shift (g 0) (g 1) ε ∈ V}

@[simp] theorem smul_mem_sheet {g : TubeGroup} : γ • g ∈ sheet V (turn γ ε) ↔ g ∈ sheet V ε := by simp [sheet, turn, shift, smul_G, mul_assoc]

theorem smul_sheet : γ • sheet V ε = sheet V (turn γ ε) := by ext g; rw [mem_smul_set_iff_inv_smul_mem, ← smul_mem_sheet (γ := γ), smul_inv_smul]

theorem measurable_sheet (v : MeasurableSet V) (ε) : MeasurableSet (sheet V ε) :=
  (show Continuous fun g : TubeGroup => shift (g 0) (g 1) ε by fun_prop).measurable v

def strip (B : Set LeafGroup) (V : Set Gd) (δ : D'ˣ) : Set TubeGroup := {g | g 0 ∈ B} ∩ sheet V δ

theorem measurable_strip (b : MeasurableSet B) (v : MeasurableSet V) (δ) : MeasurableSet (strip B V δ) :=
  (measurable_pi_apply 0 b).inter (measurable_sheet v δ)

def other (ε : D'ˣ) (z : ProductSquare) : Hs₂ := unitMat ε⁻¹ • z 1

theorem other_turn (z) : other (turn γ ε) z = γ 0 • other ε (γ⁻¹ • z) := by simp [other, turn, smul_eq_unitMat, mul_smul]

theorem isFn_other {𝕜} (ε j) : IsFn 𝕜 (other ε · j) := (isFn_apply j).comp (isFn_pair_smul (isFn_apply 1) _)

theorem isFn_entry {𝕜} (k j) : IsFn 𝕜 fun z : ProductSquare => z k j := (isFn_apply (A := fun _ => Hs m) j).comp (isFn_apply k)

variable {L : Label K ProductSquare (Fin 2 → Γ) TubeGroup} {j j' : Cocycle σ ProductSquare (Fin 2 → Γ)} {Φ : D'ˣ → L.Fun} {φ : L.Fun}

variable (L) in
def tubes (j : Cocycle σ ProductSquare (Fin 2 → Γ)) (V : Set Gd) : Submodule (Bop K)ᵐᵒᵖ (D'ˣ → L.Fun) where
  carrier := {Φ | ∀ ε, L.only (sheet V ε) (Φ ε) = Φ ε ∧ ∀ γ, L.act j γ (Φ ε) = L.only (γ • L.window) (Φ (turn γ ε))}
  zero_mem' := by simp
  add_mem' a b ε := by simp [a ε, b ε]
  smul_mem' c _ a ε := by simp [a ε]

theorem isClosed_tubes : IsClosed (tubes L j V : Set (D'ˣ → L.Fun)) := by
  simp only [tubes, Submodule.coe_set_mk, AddSubmonoid.coe_set_mk, AddSubsemigroup.coe_set_mk, ofPred_forall, ofPred_and]
  exact isClosed_iInter fun ε => (isClosed_eq (by fun_prop) (by fun_prop)).inter (isClosed_iInter fun γ => isClosed_eq (by fun_prop) (by fun_prop))

theorem form_mem_tubes {μ θ} (f : IsForm L j' μ θ) (v : MeasurableSet V) (h : Φ ∈ tubes L j V) : (fun ε => θ (Φ ε)) ∈ tubes L (j * j') V := fun ε =>
  ⟨by rw [(f.commute_only (measurable_sheet v ε)).swap_apply, (h ε).1],
    fun γ => by rw [f.act, (h ε).2, (f.commute_only (L.measurable_smul_window γ)).swap_apply]⟩

theorem only_mem_tubes (v : MeasurableSet V) (h : φ ∈ L.sections j) : (fun ε => L.only (sheet V ε) φ) ∈ tubes L j V := fun ε =>
  have s := measurable_sheet v
  ⟨by simp [only_only, s], fun γ => by
    simp [Label.act_only, (Label.mem_sections.1 h).2, smul_sheet, only_only, s, L.measurable_smul_window, inter_comm]⟩

structure Thin (R : ℕ) (B : Set LeafGroup) : Prop where
  measurable : MeasurableSet B
  bounded : IsCompact (closure B)
  apart : ∀ γ : Γ, ∀ g ∈ B, γ • g ∈ B → ∀ z ∈ region Hs₂ R, γ • z ∈ region Hs₂ R → γ = 1

theorem exists_series {μ : D'ˣ → σ → TubeGroup → ProductSquare → ℝ≥0} (w : ∀ ε, IsWeight (μ ε))
    (k : ∀ γ, ∀ᶠ i in σ.𝒰, ∀ g z, ‖j γ i z‖₊ * μ δ i (γ⁻¹ • g) (γ⁻¹ • z) = μ (turn γ δ) i g z) (b : Thin 1 B) (v : MeasurableSet V) {e : ℝ} (p : 0 < e)
    (o : L.only (strip B V δ) φ = φ) (l : L.Le φ fun i g z => (height (z 0))⁻¹ ^ expo e i * μ δ i g z) : ∃ Φ ∈ tubes L j V,
      (∀ ε, L.Le (Φ ε) (μ ε)) ∧ L.Le (L.only (strip B V δ) (Φ δ - φ)) fun i g z => (height (z 0) / ℓ) ^ expo e i * μ δ i g z := by
  classical
  have Z := measurable_strip b.1 v δ
  obtain ⟨𝕜, l'⟩ := (o ▸ l.only (τ := fun (i : σ) g (z : ProductSquare) => if g ∈ strip B V δ then (height (z 0))⁻¹ ^ expo e i * μ δ i g z else 0) Z
    (by simp +contextual) : L.Le φ _).2
  have A (γ) : L.LeOver 𝕜 (L.act j γ φ) fun i g z => if (γ 0)⁻¹ • g 0 ∈ B then (height ((γ 0)⁻¹ • z 0))⁻¹ ^ expo e i * μ (turn γ δ) i g z else 0 :=
    Label.leOver_act l' (.ite Z (((IsMetric.eval (P := fun _ => Hs₂) 0 .height).inv.power (.expo e)).1.mul (w δ)) (.const 0)) fun _ =>
      (k γ).mono fun i k g _ _ z _ => by
        rw [Cocycle.translate, ← k]; split_ifs with a b
        exacts [(mul_left_comm ..).le, (b a.1).elim, by simp, by simp]
  let f (ε γ) := if turn γ δ = ε then L.act j γ φ else 0
  have S (ε) : Summable (f ε) := Jets.summable_iff.2 fun R t => by
    obtain ⟨u, U⟩ := ((w ε).eventually_le R L.bounded).exists
    obtain ⟨η, q, small⟩ := exists_pos_pow_exponent_le_size (σ := σ) p (t - u)
    obtain ⟨R', r, big⟩ := ((eventually_ge_atTop R).and ((tendsto_pow_atTop_atTop_of_one_lt one_lt_ell).eventually_ge_atTop η⁻¹)).exists
    filter_upwards [((IsLamination.proper (P := Hs₂) (Γ := Γ) R' ((L.bounded.image (continuous_apply 0)).union b.2)).biUnion
      (t := fun a => {γ : Fin 2 → Γ | (γ 0)⁻¹ = a ∧ turn γ δ = ε}) fun a _ => Subsingleton.finite fun γ x γ' y => by
        have := inv_injective (x.1.trans y.1.symm)
        exact funext (Fin.forall_fin_two.2 ⟨this, by simpa [turn, this] using x.2.trans y.2.symm⟩)).eventually_cofinite_notMem] with γ n
    simp only [f]; split_ifs with c; swap; · exact zero_mem _
    refine Le.bdd ⟨Label.only_univ_act .., 𝕜, A γ⟩ ((U.and small).mono fun i ⟨U, small⟩ g x z y => ?_)
    split_ifs with d; swap; · simp
    have : (ℓ : ℝ≥0) ^ R' < height ((γ 0)⁻¹ • z 0) := not_le.1 fun h => n (mem_biUnion (x := (γ 0)⁻¹)
      ⟨⟨g 0, .inl ⟨g, subset_closure x, rfl⟩, .inr (subset_closure d)⟩, z 0, region_mono r (mem_region_pi.1 y 0), mem_region_iff_height.2 h⟩ ⟨rfl, c⟩)
    grw [inv_le_of_inv_le₀ q (big.trans this.le), small, c, U g (subset_closure x) z y, ← size_add, sub_add_cancel]
  refine ⟨fun ε => ∑' γ, f ε γ, fun ε => ⟨?_, fun γ => ?_⟩, fun ε => le_tsum (𝕜 := 𝕜) (fun γ => ?_) fun γ => ?_, ?_⟩
  · refine ((S ε).map_tsum _ (continuous_only _)).trans (tsum_congr fun γ => ?_)
    simp only [f]; split_ifs with c; swap; · simp
    rw [← c, ← smul_sheet, ← Label.act_only _ (measurable_sheet v δ), ← o, only_only (measurable_sheet v δ) Z, strip, inter_eq_right.2 inter_subset_right]
  · dsimp only
    rw [(S ε).map_tsum _ (Label.continuous_act γ), (S _).map_tsum _ (continuous_only _), ← (Equiv.mulLeft γ).tsum_eq fun a => L.only _ (f _ a)]
    exact tsum_congr fun a => by simp only [f, Equiv.coe_mulLeft, turn_mul, turn_inj]; split_ifs <;> simp [Label.act_act]
  · simp only [f]; split_ifs <;> simp [Label.only_univ_act]
  · simp only [f]; split_ifs with c; swap; · exact .zero
    refine (A γ).mono fun _ => .of_forall fun i g _ z _ => ?_
    split_ifs; exacts [c ▸ mul_le_of_le_one_left' (pow_le_one' (inv_le_one_of_one_le₀ (by simp)) _), by simp]
  have := ((hasSum_ite_sub_hasSum (S δ).hasSum 1).map (L.only (strip B V δ)) (continuous_only _)).tsum_eq
  rw [show f δ 1 = φ by simp [f, Label.act_one, l.1]] at this
  rw [← this]
  refine le_tsum (𝕜 := 𝕜) (fun _ => only_univ_cut Z _) fun γ => ?_
  simp only [f, Function.comp_apply]; split_ifs with n c
  · rw [map_zero]; exact .zero
  swap; · rw [map_zero]; exact .zero
  refine (A γ).only Z fun _ => .of_forall fun i g x z _ => ?_
  split_ifs with d; swap; · simp
  rw [c]; gcongr ?_ ^ _ * _
  rw [le_div_iff₀ ell_pos, inv_mul_le_iff₀ (by simp)]
  by_contra! h
  have := inv_eq_one.1 (b.apart _ _ x.1.1 d (z 0) (mem_region_iff_height.2 (by grw [pow_one, ← h]; simp))
    (mem_region_iff_height.2 (by grw [pow_one, ← h]; simp)))
  exact n (funext (Fin.forall_fin_two.2 ⟨this, by simpa [turn, this] using c⟩))

end

end SteinbergForms.Lam.Tube
