import Gln.GaussianModel.SteinbergRankThree.Picard.Nets.Sections.LeafExtension
import Gln.GaussianModel.SteinbergRankThree.Picard.Nets.Sections.PoincareSeries

noncomputable section

namespace SteinbergRankThree.Picard

open Maass Half Lam Set Filter Topology
open Bundles (fine)
open scoped NNReal

variable [Datum] {σ : Scale} {P Γ H κ : Type} [Leaf P] [Group Γ] [MulAction Γ P] [TopologicalSpace H] [MeasureTheory.MeasureSpace H] [MulAction Γ H]
  [IsLamination P Γ H] [LeafAction P Γ] {p : Polarisation P Γ} {ν μ : Line P Γ H} {w : ℝ} {η : ℝ≥0}

variable (σ H p)

theorem exists_isSect (R) (pos : 0 < η) : ∀ᶠ R' in atTop, ∀ j > (0 : ℕ), ∀ ν μ : Line P Γ H, μ = ν + j • .polar H p + j • .polar H p → ∀ Z C,
    IsCompact C → Z ⊆ C → MeasurableSet Z → ∀ D, Nef ⊥ D → (∀ z, D z ≤ p.ω z) → (∀ η > 0, ∀ᶠ R in atTop, ∀ z ∉ region P R, D z ≤ η * p.ω z) →
      ∀ w > 0, ∀ φ : H → σ → P → Cl, IsStep φ → (∀ g i, IsFn ⊥ (φ g i)) → (∀ g ∈ Z, φ g ∈ bounded σ w R' (ν.ω g * D ^ j * p.ω ^ j)) →
        ∃ (f : σ → H → P → Cl) (ψ : H → σ → P → Cl), IsSect 0 μ w f ∧ (∀ g ∉ Z, ψ g = 0) ∧ (∀ R g, ψ g ∈ bounded σ w R (ν.ω g * D ^ j * p.ω ^ j)) ∧
          (∀ g ∈ Z, ψ g - φ g ∈ bounded σ w R (η ^ j • (ν.ω g * D ^ j * p.ω ^ j))) ∧
            ∀ R g, ∀ᶠ F : Finset Γ in atTop, (f · g) - ∑ γ ∈ F, μ.move w γ (ψ (γ⁻¹ • g)) ∈ bounded σ w R (η ^ j • μ.ω g) := by
  classical
  filter_upwards [exists_extension σ H p.ample R pos] with R' h j j0 ν μ e Z C c s m D n l d w o φ st fn b
  obtain ⟨ψ, t, le, near⟩ := h j j0 w o (ν.ω · * D ^ j) (ν.isWeight_ω.mul (n.pow j).isWeight) (fun g => (ν.nef g).mul (n.pow j).semiample) _
    (st.indicator m) (fun g i => by by_cases k : g ∈ Z <;> simp [k, fn]; exact isFn_zero) fun g => by by_cases k : g ∈ Z <;> simp [k, b]
  replace le (R g) : Z.indicator ψ g ∈ bounded σ w R (ν.ω g * D ^ j * p.ω ^ j) := by by_cases k : g ∈ Z <;> simp [k, le]
  obtain ⟨f, k, conv⟩ := μ.exists_series (φ := Z.indicator ψ) (d := fun z => D z / p.ω z) o
    (by convert t.ite m using 4 with i g; split <;> simp [*]) c (fun g n => indicator_of_notMem (mt (s ·) n) _)
    (fun z => div_le_one_of_le₀ (l z) zero_le) (by simpa only [div_le_iff₀ (p.pos _)]) fun R g => bounded_mono le_rfl (fun z _ => by
      have := p.pos z; grw [← pow_le_of_le_one zero_le (div_le_one_of_le₀ (l z) zero_le) j0.ne']; simp [e, div_pow]; field_simp; rfl) (le R g)
  exact ⟨f, _, k, fun g n => indicator_of_notMem n ψ, le, fun g m => by simpa [m] using near g, (conv · · _ (pow_pos pos j))⟩

theorem exists_near (R) : ∀ᶠ R' in atTop, ∃ R'', ∀ ν μ : Line P Γ H, μ = ν + .polar H p + .polar H p → ∀ Z C, IsCompact C → Z ⊆ C →
    MeasurableSet Z → Bundles.Alone P Γ R'' Z → ∀ w > 0, ∀ φ : H → σ → P → Cl, IsStep φ → (∀ g i, IsFn ⊥ (φ g i)) →
      (∀ g ∈ Z, φ g ∈ bounded σ w R' (μ.ω g)) → ∃ f, IsSect 0 μ w f ∧ ∀ g ∈ Z, (f · g) - φ g ∈ bounded σ w R ((ℓ : ℝ≥0)⁻¹ • μ.ω g) := by
  classical
  filter_upwards [exists_isSect σ H p R inv_ell_pos] with R' h
  specialize h 1 one_pos; simp only [one_smul, pow_one] at h
  obtain ⟨D, n, l, eq, d⟩ := exists_cutoff p.ample R'
  obtain ⟨R'', ge, far⟩ := ((eventually_ge_atTop R).and (d _ inv_ell_pos)).exists
  refine ⟨R'', fun ν μ e Z C c s m a w o φ st fn b => ?_⟩
  obtain ⟨f, ψ, k, zero, le, near, conv⟩ := h ν μ e Z C c s m D n l d w o φ st fn fun g m => bounded_mono le_rfl (fun z r => by simp [e, eq r]) (b g m)
  refine ⟨f, k, fun g m => ?_⟩
  obtain ⟨F, one, h⟩ := ((eventually_ge_atTop {1}).and (conv R g)).exists
  have : ∑ γ ∈ F.erase 1, μ.move w γ (ψ (γ⁻¹ • g)) ∈ bounded σ w R ((ℓ : ℝ≥0)⁻¹ • μ.ω g) := sum_mem fun γ n => by
    by_cases k : γ⁻¹ • g ∈ Z; swap; simp [zero _ k]
    obtain ⟨T, t⟩ := (LeafAction.isFn (P := P) γ⁻¹).exists_mapsTo R
    refine (mem_bounded.1 (le T (γ⁻¹ • g))).mono fun i h z r => ?_
    rw [Line.move_apply]; apply Line.factor_le; grw [h _ (t r)]
    simp only [Pi.mul_apply]; grw [far _ fun x => Finset.ne_of_mem_erase n (inv_eq_one.1 (a _ g m k z (region_mono ge r) x))]
    exact le_of_eq (by simp [e]; ring)
  have := add_mem (add_mem h this) (bounded_mono le_rfl (fun z _ => by simp only [Pi.smul_apply, Pi.mul_apply]; grw [l]; simp [e]) (near g m))
  rwa [Finset.sum_erase_eq_sub (one (Finset.mem_singleton_self _)), sub_add_sub_cancel, Line.move_one, inv_one, one_smul, sub_add_sub_cancel] at this

variable {σ H p}

theorem IsSect.small_orbit {f : σ → H → P → Cl} (h : IsSect 0 μ w f) (o : 0 < η) {Z C : Set H} (c : IsCompact C) (s : Z ⊆ C) {R}
    (b : ∀ g ∈ Z, (f · g) ∈ bounded σ w R (η • μ.ω g)) (R' g) :
    ∀ᶠ i in σ.𝒰, ∀ z ∈ region P R', ∀ γ : Γ, γ⁻¹ • g ∈ Z → γ⁻¹ • z ∈ region P R → ‖f i g z‖₊ ≤ (η * μ.ω g z) ^ expo w i := by
  filter_upwards [(IsLamination.proper (P := P) (Γ := Γ) (R ⊔ R') (c.insert g)).eventually_all.2 fun γ _ =>
    (mem_bounded.1 (h.sub_move o γ R' g)).and (eventually_imp_distrib_left.2 fun m => mem_bounded.1 (b (γ⁻¹ • g) m))] with i k z r γ m n
  obtain ⟨x, y⟩ := k γ ⟨⟨_, .inr (s m), by simp⟩, _, region_mono le_sup_left n, by simpa using region_mono (le_max_right R R') r⟩
  simpa using ultra_add (x z r) (Line.factor_le (y m _ n))

end SteinbergRankThree.Picard
