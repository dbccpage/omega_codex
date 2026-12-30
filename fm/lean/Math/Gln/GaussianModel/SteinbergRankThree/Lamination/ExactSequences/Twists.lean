import Gln.GaussianModel.SteinbergRankThree.Lamination.ExactSequences.Colourings

noncomputable section

namespace SteinbergRankThree.Lam

open Maass Half Filter Topology MeasureTheory Set
open scoped NNReal Pointwise

variable [Datum] {σ : Scale} {P Γ H : Type} [Leaf P] [TopologicalSpace H] [MeasureSpace H] [Group Γ] [MulAction Γ P] [MulAction Γ H]
  {ω : P → ℝ≥0} {μ ν : H → P → ℝ≥0} {ρ : σ → H → P → ℝ≥0}

theorem ell_inv_le_one : (ℓ : ℝ≥0)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ one_lt_ell.le

variable (σ Γ) in
structure IsShade (ω : P → ℝ≥0) (μ : H → P → ℝ≥0) : Prop where
  isMetric : IsMetric fun _ : σ => μ
  ge (g z) : (ℓ : ℝ≥0)⁻¹ ≤ μ g z
  le (g z) : μ g z ≤ 1
  smul (γ : Γ) (g z) : μ (γ • g) (γ • z) = μ g z
  nef (g) : Nef ⊥ fun z => μ g z * ω z

namespace IsShade

theorem least (h : Nef ⊥ ω) : IsShade σ Γ ω fun (_ : H) _ => (ℓ : ℝ≥0)⁻¹ :=
  ⟨.const (inv_pos.2 ell_pos), fun _ _ => le_rfl, fun _ _ => ell_inv_le_one, fun _ _ _ => rfl, fun _ => by simpa [Pi.mul_def] using (Nef.ell (-1)).mul h⟩

theorem sup (a : IsShade σ Γ ω μ) (b : IsShade σ Γ ω ν) : IsShade σ Γ ω fun g z => μ g z ⊔ ν g z :=
  ⟨a.isMetric.sup_right b.isMetric.1, fun g z => le_sup_of_le_left (a.ge g z), fun g z => sup_le (a.le g z) (b.le g z), by simp [a.smul, b.smul],
    fun g => by simp only [NNReal.sup_mul]; exact (a.nef g).sup (b.nef g)⟩

theorem isNef (a : IsShade σ Γ ω μ) (h : Ample ω) : IsNef fun (_ : σ) g z => μ g z * ω z := (a.isMetric.mul h.isMetric).1.isNef a.nef

theorem keeps (a : IsShade σ Γ ω μ) {j : Cocycle σ P Γ} (k : j.Keeps ρ) (n : σ → ℕ) : j.Keeps fun i g z => ρ i g z * μ g z ^ n i :=
  k.mul_right (.of_invariant (by simp [a.smul]))

end IsShade

theorem IsWide.shade (h : IsWide ω ρ) (a : Ample ω) : ∀ᶠ ε in 𝓝[>] 0, ∀ μ, IsShade σ Γ ω μ →
    (IsNef fun i g z => ρ i g z * μ g z ^ expo ε i) ∧ IsNef fun i g z => ρ i g z * μ g z ^ expo ε i / ω z ^ expo ε i := by
  obtain ⟨δ, d, n⟩ := h.out
  filter_upwards [Ioo_mem_nhdsGT (half_pos d)] with ε ⟨p, l⟩ μ s
  have := s.isMetric
  have z z := (a.1 z).ne'
  have : IsNef fun i g z => ρ i g z * μ g z ^ expo ε i / ω z ^ expo ε i := by
    refine ((n.mul ((s.isNef a).power (.expo ε))).mul (a.isNef.power (.expo (δ - ε - ε)))).congr (by ordinary) fun R g => ?_
    filter_upwards [eventually_exponent_eq_add_sub p.le (by linarith : ε ≤ δ), eventually_exponent_eq_add_sub p.le (by linarith : ε ≤ δ - ε)] with i e f y _
    have := z y
    simp only [e, f, pow_add, mul_pow]; field_simp
  exact ⟨(this.mul (a.isNef.power (.expo ε))).congr (by ordinary) fun R g => .of_forall fun i y _ => by simp [z], this⟩

namespace Net

variable (N : Net P Γ H) {c : Fin N.m} {g : H} {z : P} {x : ℝ≥0}

def shade (c : Fin N.m) (g : H) (z : P) : ℝ≥0 := (ℓ : ℝ≥0)⁻¹ ⊔ ⨆ a : {a // g ∈ N.Z c a}, ‖N.θ c a z‖₊ / N.ω z

theorem shade_le : N.shade c g z ≤ x ↔ (ℓ : ℝ≥0)⁻¹ ≤ x ∧ ∀ a, g ∈ N.Z c a → ‖N.θ c a z‖₊ ≤ x * N.ω z := by
  rw [shade, sup_le_iff, ciSup_le_iff' ⟨1, forall_mem_range.2 fun a => div_le_one_of_le₀ (N.le ..) zero_le⟩]
  simp [div_le_iff₀ (N.pos z)]

open Classical in
theorem exists_shade_eq (c R) {C : Set H} (h : IsCompact C) : ∃ F : Finset N.α, ∀ g ∈ C, ∀ z ∈ region P R,
    N.shade c g z = ((ℓ : ℝ≥0)⁻¹ * N.ω z ⊔ F.sup fun a => if g ∈ N.Z c a then ‖N.θ c a z‖₊ else 0) / N.ω z := by
  refine ⟨(eventually_cofinite.1 (N.small c R h (inv_pos.2 ell_pos))).toFinset, fun g m z r => eq_of_forall_ge_iff fun x => ?_⟩
  rw [shade_le, div_le_iff₀ (N.pos z), sup_le_iff, mul_le_mul_iff_left₀ (N.pos z), Finset.sup_le_iff]
  refine and_congr_right fun l => ⟨fun k a _ => by split_ifs with u; exacts [k a u, zero_le], fun k a u => by_contra fun n => n ?_⟩
  simpa [u] using k a ((Finite.mem_toFinset _).2 fun s => n ((s ⟨g, u, m⟩ z r).trans (by gcongr)))

theorem isShade (w : IsMetric fun (_ : σ) (_ : H) => N.ω) (c) : IsShade σ Γ N.ω (N.shade c) := by
  classical
  refine ⟨.of_locally fun R C h => ?_, fun _ _ => le_sup_left, fun _ _ => N.shade_le.2 ⟨ell_inv_le_one, by simp [N.le]⟩,
    fun γ g z => eq_of_forall_ge_iff fun x => ?_, fun g R => ?_⟩
  · obtain ⟨F, e⟩ := N.exists_shade_eq c R h
    exact ⟨_, (((IsMetric.const (inv_pos.2 ell_pos)).mul w).sup_right (.finsetSup (s := F) fun a _ =>
      .ite (N.measurable c a) (N.isFn c a).isMult.isWeight (.const 0))).div w, fun _ => e⟩
  · obtain ⟨e, h⟩ := N.permutes γ
    have k := N.keeps γ (γ • z)
    have p : 0 < ‖N.factor γ (γ • z)‖₊ := pos_of_mul_pos_left ((N.pos _).trans_eq k.symm) zero_le
    rw [shade_le, shade_le, ← e.forall_congr_right, ← k, mul_left_comm]
    simp only [h, smul_mem_smul_set_iff, inv_smul_smul, nnnorm_mul, mul_le_mul_iff_right₀ p]
  · obtain ⟨F, e⟩ := N.exists_shade_eq c R (isCompact_singleton (x := g))
    refine (((IsShade.least (σ := σ) (Γ := Γ) N.nef).nef g R).sup (.finsetSup (s := F)
      (ρ := fun a z => if g ∈ N.Z c a then ‖N.θ c a z‖₊ else 0) fun a _ => ?_)).congr fun z m => by simp [e g rfl z m, (N.pos z).ne']
    split_ifs; exacts [(N.isFn c a).nefOn, .zero]

theorem shade_induction (w : IsMetric fun (_ : σ) (_ : H) => N.ω) {Q : (H → P → ℝ≥0) → Prop} (top : ∀ μ, (∀ g z, 1 ≤ μ g z) → Q μ)
    (step : ∀ c μ, IsShade σ Γ N.ω μ → Q (fun g z => μ g z ⊔ N.shade c g z) → Q μ) (h : IsShade σ Γ N.ω μ) : Q μ := by
  suffices ∀ (S : Finset (Fin N.m)) μ, IsShade σ Γ N.ω μ → (∀ c ∉ S, ∀ g z, N.shade c g z ≤ μ g z) → Q μ from this .univ μ h (by simp)
  intro S
  induction S using Finset.induction with
  | empty =>
    refine fun μ _ l => top μ fun g z => ?_
    obtain ⟨c, a, m, e⟩ := N.cover g z
    simpa [e, N.pos z] using (N.shade_le.1 (l c (by simp) g z)).2 a m
  | insert c S _ ih =>
    refine fun μ s l => step c μ s (ih _ (s.sup (N.isShade w c)) fun b n g z => ?_)
    rcases eq_or_ne b c with rfl | e; exacts [le_sup_right, le_sup_of_le_left (l b (by simp [e, n]) g z)]

end Net

open Classical in
def lowerOnPatch (Z : Set H) (R : ℕ) (μ : H → P → ℝ≥0) (g : H) (z : P) : ℝ≥0 := if g ∈ Z ∧ z ∈ region P R then (ℓ : ℝ≥0)⁻¹ else μ g z

theorem dip_one_le_one (Z R) (g : H) (z : P) : lowerOnPatch Z R 1 g z ≤ 1 := by unfold lowerOnPatch; split_ifs; exacts [ell_inv_le_one, le_rfl]

theorem isWeight_dip_univ_one (R) : IsWeight fun _ : σ => lowerOnPatch univ R (1 : H → P → ℝ≥0) :=
  IsWeight.of_bounded (ω := lowerOnPatch univ R 1 (0 : ℝ)) fun _ => ⟨1, fun z _ => dip_one_le_one ..⟩

theorem IsShade.mul_dip_one_le_dip (h : IsShade σ Γ ω μ) (Z R g z) : μ g z * lowerOnPatch Z R 1 g z ≤ lowerOnPatch Z R μ g z := by
  unfold lowerOnPatch; split_ifs; exacts [mul_le_of_le_one_left' (h.le g z), by simp]

theorem IsShade.le_loweredWeight (h : IsShade σ Γ ω μ) (Z R g z) : (ℓ : ℝ≥0)⁻¹ ≤ lowerOnPatch Z R μ g z := by unfold lowerOnPatch; split_ifs; exacts [le_rfl, h.ge g z]

theorem IsShade.loweredWeight_le (h : IsShade σ Γ ω μ) (Z R g z) : lowerOnPatch Z R μ g z ≤ μ g z := by unfold lowerOnPatch; split_ifs; exacts [h.ge g z, le_rfl]

theorem IsShade.dip_univ_le_dip (h : IsShade σ Γ ω μ) (Z R g z) : lowerOnPatch univ R μ g z ≤ lowerOnPatch Z R μ g z := by
  by_cases m : z ∈ region P R
  · exact le_trans (by simp [lowerOnPatch, m]) (h.le_loweredWeight ..)
  · simp [lowerOnPatch, m]

theorem IsShade.isMetric_dip_of_isShade (h : IsShade σ Γ ω μ) {Z} (m : MeasurableSet Z) (R) : IsMetric fun _ : σ => lowerOnPatch Z R μ := by
  classical
  refine (IsMetric.const (inv_pos.2 ell_pos)).mono ⟨fun R' => ?_, fun R' g => (h.isMetric.le R' g).imp fun t e => e.mono fun i l z r => le_trans ?_ (l z r)⟩
    fun _ g => .of_forall fun _ z _ => h.le_loweredWeight ..
  · exact ((isStep_mem m).prodMk (h.isMetric.step R')).mono fun g g' e => by
      simp only [Prod.mk.injEq, funext_iff] at e; ext i z; simp [lowerOnPatch, e.1, e.2 i z]
  · exact h.loweredWeight_le ..

end SteinbergRankThree.Lam
