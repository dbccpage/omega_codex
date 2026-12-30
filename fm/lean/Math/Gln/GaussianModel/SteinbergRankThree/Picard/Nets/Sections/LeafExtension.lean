import Gln.GaussianModel.SteinbergRankThree.Picard.Nets.Sections.CauchyLimits
import Gln.GaussianModel.SteinbergRankThree.Picard.Nets.Sections.SectionRing

noncomputable section

namespace SteinbergRankThree.Picard

open Maass Half Lam Set Filter Topology
open Bundles (fine)
open scoped NNReal

variable [Datum] {σ : Scale} {P H : Type} [Leaf P] [TopologicalSpace H] [MeasurableSpace H] {ω : P → ℝ≥0} {η : ℝ≥0}

theorem exists_cutoff (a : Ample ω) (R) : ∃ D, Nef ⊥ D ∧ (∀ z, D z ≤ ω z) ∧ EqOn D ω (region P R) ∧
    ∀ η > 0, ∀ᶠ R in atTop, ∀ z ∉ region P R, D z ≤ η * ω z := by
  obtain ⟨C, h⟩ := a.2
  obtain ⟨s, h, e⟩ := h R
  refine ⟨_, fun _ => ⟨s, fun θ m => (h θ m).isFn, eqOn_refl ..⟩, fun z => Finset.sup_le fun θ m => (h θ m).le z, e, fun η p => ?_⟩
  filter_upwards [s.eventually_all.2 fun θ m => (h θ m).eventually_mem p] with R h z n using Finset.sup_le fun θ m => not_lt.1 (mt (h θ m z) n)

theorem runge_pow (a : Ample ω) (R) (p : 0 < η) : ∀ᶠ R' in atTop, ∀ j > 0, ∀ ε ≥ η ^ (j : ℕ), ∀ τ : P → ℝ≥0, IsSemiample τ → ∀ R'', ∃ m > 0, ∀ n > 0,
    m ∣ n → ∀ f : P → Cl, IsFn ⊥ f → (∀ z ∈ region P R', ‖f z‖₊ ≤ (τ z * ω z ^ j) ^ n) → ∃ g : P → Cl, IsFn ⊥ g ∧
      (∀ z ∈ region P R'', ‖g z‖₊ ≤ (τ z * ω z ^ j) ^ n) ∧ ∀ z ∈ region P R, ‖g z - f z‖₊ ≤ (ε * (τ z * ω z ^ j)) ^ n := by
  obtain ⟨c, c0, h⟩ := a.runge
  obtain ⟨R₀, K, -, h⟩ := h R η p
  filter_upwards [eventually_ge_atTop R₀] with R' l j j0 ε le τ s R''
  obtain ⟨m, o, s⟩ := s (R₀ ⊔ R'')
  obtain ⟨k, h⟩ := eventually_atTop.1 (h ⊥ _ {τ ^ m} (region_mono (le_max_left R₀ R'')) (by simpa))
  refine ⟨m * (k + 1), by positivity, fun n pos d f fn b => ?_⟩
  obtain ⟨g, x, y⟩ := h (j * n) (by have := Nat.le_of_dvd pos d; nlinarith) (τ ^ n)
    (by obtain ⟨_, rfl⟩ := dvd_of_mul_right_dvd d; rw [pow_mul]; exact pow_mem (Submonoid.subset_closure (by simp)) _) f
    ⟨fn, fun z r => by simpa [mul_pow, pow_mul] using b z (region_mono l r)⟩
  refine ⟨g, x.1, fun z r => (x.2 z (region_mono le_sup_right r)).trans ?_, fun z r => ?_⟩
  · beta_reduce; grw [NNReal.rpow_le_one inf_le_left c0.le, mul_one, mul_pow, pow_mul, Pi.pow_apply]
  · grw [← nnnorm_neg, ← le.le]; simpa [mul_pow, pow_mul] using y.2 z r

variable (σ) in
theorem runge (a : Ample ω) (R) (p : 0 < η) : ∀ᶠ R' in atTop, ∀ j > 0, ∀ ε ≥ η ^ (j : ℕ), ∀ w > 0, ∀ τ : P → ℝ≥0, IsSemiample τ → ∀ R'',
    ∀ f ∈ bounded σ w R' (τ * ω ^ j), (∀ i, IsFn ⊥ (f i)) →
      ∃ g ∈ bounded σ w R'' (τ * ω ^ j), (∀ i, IsFn ⊥ (g i)) ∧ g - f ∈ bounded σ w R (ε • (τ * ω ^ j)) := by
  filter_upwards [runge_pow a R p] with R' h j j0 ε le w o τ s R'' f b fn
  obtain ⟨m, pos, h⟩ := h j j0 ε le τ s R''
  have : Nonempty {g : P → Cl // IsFn ⊥ g} := ⟨_, isFn_zero⟩
  obtain ⟨g, k⟩ := Filter.skolem.1 <| ((scaledExponent_pos o).and ((eventually_dvd_exponent w pos.ne').and b)).mono fun i k =>
    Subtype.exists'.1 (bex_def.2 (h _ k.1 k.2.1 _ (fn i) k.2.2))
  exact ⟨(g ·), k.mono fun _ h => h.1, fun i => (g i).2, k.mono fun _ h => h.2⟩

variable (σ H) in
theorem exists_extension (a : Ample ω) (R) (p : 0 < η) : ∀ᶠ R' in atTop, ∀ j > (0 : ℕ), ∀ w > 0, ∀ τ : H → P → ℝ≥0, (IsWeight fun _ : σ => τ) →
    (∀ g, IsSemiample (τ g)) → ∀ φ : H → σ → P → Cl, IsStep φ → (∀ g i, IsFn ⊥ (φ g i)) → (∀ g, φ g ∈ bounded σ w R' (τ g * ω ^ j)) →
      ∃ f : H → σ → P → Cl, IsTimes (fun i g => f g i) ∧ (∀ R g, f g ∈ bounded σ w R (τ g * ω ^ j)) ∧
        ∀ g, f g - φ g ∈ bounded σ w R (η ^ j • (τ g * ω ^ j)) := by
  choose r ge h using fun k => ((eventually_ge_atTop (R + k)).and (runge σ a (R + k) (mul_pos (pow_pos inv_ell_pos k) p))).exists
  filter_upwards [eventually_ge_atTop (r 0)] with R' l j j0 w o τ wt s φ st fn b
  let T (k) := {φ : H → σ → P → Cl // IsStep φ ∧ ∀ g, φ g ∈ bounded σ w (r k) (τ g * ω ^ j) ∧ ∀ i, IsFn ⊥ (φ g i)}
  have (k) (φ : T k) : ∃ ψ : T (k + 1), ∀ g, ψ.1 g - φ.1 g ∈ bounded σ w (R + k) (((ℓ : ℝ≥0)⁻¹ ^ k * η ^ j) • (τ g * ω ^ j)) := by
    specialize h k j j0 ((ℓ : ℝ≥0)⁻¹ ^ k * η ^ j) (by grw [ge_iff_le, mul_pow, pow_le_of_le_one zero_le (pow_le_one' inv_ell_lt_one.le k) j0.ne'])
    refine (exists_isStep ?_ fun g => h w o _ (s g) (r (k + 1)) _ (φ.2.2 g).1 (φ.2.2 g).2).elim fun ψ h =>
      ⟨⟨ψ, h.1, fun g => ⟨(h.2 g).1, (h.2 g).2.1⟩⟩, fun g => (h.2 g).2.2⟩
    refine (φ.2.1.prodMk ((wt.step (r (k + 1))).prodMk (wt.step (R + k)))).mono fun g g' e => ?_
    simp only [Prod.mk.injEq] at e
    obtain ⟨x, y, z⟩ := e
    simp only [funext_iff, Subtype.forall] at y z
    obtain ⟨i, -⟩ := σ.𝒰.nonempty_of_mem univ_mem
    simp +contextual only [mem_bounded, Pi.smul_apply, Pi.mul_apply, x, y i, z i]
  choose next near using this
  let ψ (k) : T k := k.rec ⟨φ, st, fun g => ⟨bounded_mono l (fun _ _ => le_rfl) (b g), fn g⟩⟩ next
  have cauchy (g k) : ∀ n ≥ k, (ψ n).1 g - (ψ k).1 g ∈ bounded σ w (R + k) (((ℓ : ℝ≥0)⁻¹ ^ k * η ^ j) • (τ g * ω ^ j)) :=
    Nat.le_induction (by simp) fun n l h => sub_add_sub_cancel _ ((ψ n).1 g) _ ▸ add_mem
      (bounded_smul (by omega) (by grw [pow_le_pow_right_of_le_one' inv_ell_lt_one.le l]) (near n _ g)) h
  have := a.isMetric (σ := σ) (H := H)
  obtain ⟨f, t, le, conv⟩ := exists_limit (l := atTop) (τ := (τ · * ω ^ j)) (φ := (ψ · |>.1)) o (wt.mul (this.1.pow j)) (fun k g => ((ψ k).2.2 g).2)
    (fun n g => (eventually_ge_atTop n).mono fun k l => bounded_mono (by grind) (fun _ _ => le_rfl) ((ψ k).2.2 g).1)
    (fun k _ _ => (ψ k).2.1.fine.mono fun _ e g m x n => by simp [e g m x n]) fun _ _ n ε e => by
      filter_upwards [eventually_ge_atTop n, ((NNReal.tendsto_pow_atTop_nhds_zero_of_lt_one inv_ell_lt_one).mul_const (η ^ j)).eventually_le_const
        (u := ε) (by simpa)] with k l e g _
      exact eventually_atTop.2 ⟨k, fun j m => bounded_smul (by omega) e (cauchy g k j m)⟩
  refine ⟨f, t, le, fun g => ?_⟩
  obtain ⟨k, h⟩ := (conv R g _ (pow_pos p j)).exists
  exact sub_add_sub_cancel (f g) _ _ ▸ add_mem h (bounded_smul le_rfl (by simp) (cauchy g 0 k zero_le))

end SteinbergRankThree.Picard
