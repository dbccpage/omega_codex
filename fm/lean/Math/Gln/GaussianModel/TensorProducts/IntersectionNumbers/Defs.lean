import Gln.GaussianModel.TensorProducts.IntersectionNumbers.CuspidalTests

noncomputable section
namespace GaussianTensorProducts.Number
open Grand Grand.Limit Real Theory Finset

variable {I P ι : Type} {n N : I → ℕ} [Fintype I] [Setting I n P] {R α t c : ι → ℝ} {𝒯 : Theory R P} {F : ∀ k, GL (Fin (n k)) 𝔸 → ℂ}
  {A : ∀ k, GaussianFoundations.Ideles.Place ℚ → Fin (n k) → ℂ} {ρ v : ℝ} {X : ι → Loc P} {a : ι → ℝ → ℝ} {B B' W W' V : ι → P → ℝ} {y y' : ι → Cls P}

variable (𝒯 F ρ) in
def Applies (α : ι → ℝ) (a : ι → ℝ → ℝ) (B W : ι → P → ℝ) (y : ι → Cls P) : Prop :=
  ∃ X, 𝒯.full.IsProduct F ρ α X ∧ Evals R 𝒯.good B (fun i => shaped ρ (α i) (a i) (X i)) W y

theorem label_mul_shaped (g : ℝ → ℝ) (α a) (X : Loc P) : lab (fun p => g (spot α p)) * shaped ρ α a X = shaped ρ α (fun σ => g σ * a σ) X := by
  have : profile (P := P) α (fun σ => g σ * a σ) = fun p => g (spot α p) * profile α a p := by ext; simp [profile]; ring
  rw [shaped, shaped, this, label_mul₃]; ring

namespace Applies

theorem of_below (x : 𝒯.full.IsProduct F ρ α X) (s : 𝒯.full.Slim fun i p => strip ρ (α i) p / 2) (l : 𝒯.full.Below W fun i p => strip ρ (α i) p / 2)
    (h : Evals R 𝒯.good B (fun i => lab (profile (α i) (a i)) * X i) W y) : Applies 𝒯 F ρ α a B W y :=
  ⟨X, x, Evals.null (𝒯 := 𝒯.full) h s (Null.zero.congr fun i => by simp [shaped, mul_sub, ← mul_assoc]) l fun i => (Step.cut _).mul ((Step.lab _).mul (x.lives.tame.step i))⟩

variable (h : Applies 𝒯 F ρ α a B W y)
include h

theorem bdd : Bdd R y := h.choose_spec.2.bdd

theorem comp {κ : Type} (e : κ → ι) :
    Applies (𝒯.comp e) F ρ (fun k => α (e k)) (fun k => a (e k)) (fun k => B (e k)) (fun k => W (e k)) fun k => y (e k) := let ⟨_, x, k⟩ := h; ⟨_, x.comp e, k.comp e⟩

theorem mono (l : GaussianTensorProducts.Under R B B') : Applies 𝒯 F ρ α a B' W y := h.imp fun _ => .imp_right (·.mono l)

theorem congr (e : ∀ i, ∀ p ∈ 𝒯.good i, W i p = W' i p) (k : ∀ i, y i = y' i) : Applies 𝒯 F ρ α a B W' y' := h.imp fun _ => .imp_right (·.congr (fun _ => rfl) e k)

theorem const_mul (b : Bounded R c) : Applies 𝒯 F ρ α a B (fun i p => c i * W i p) fun i => (c i : ℂ) • y i := h.imp fun _ => .imp_right (·.const_mul b)

end Applies

variable [Nonempty I]

theorem Applies.evals (h : Applies 𝒯 F ρ α a B W y) (f : Forms N 𝒯 F A ρ v) (s : Shape R (ρ / 2) α a) (g : 𝒯.full.Good W) (x : 𝒯.full.IsProduct F ρ α X) :
    Evals R 𝒯.good B (fun i => shaped ρ (α i) (a i) (X i)) W y :=
  let ⟨_, x', e⟩ := h
  have t := f.placed s.bounded x
  Evals.null (𝒯 := 𝒯.full) e (slim_abs_of_good g) ((((x'.unique x).mul_left (t.profile s).isTest.tame).mul_left (.cut (slim_abs_of_good g))).congr fun i => by unfold shaped; ring)
    (.of_le_mul (.const 1) (by simp)) (t.shaped s).supportedTest.tame.step

theorem Applies.of_lives {Y : ι → Loc P} (f : Forms N 𝒯 F A ρ v) (s : Shape R (ρ / 2) α a) (x : 𝒯.full.IsProduct F ρ α X)
    (l : 𝒯.full.Lives (fun i => near ρ (α i)) Y) (e : 𝒯.full.Null fun i => cut (fun p => strip ρ (α i) p / 2) * Y i - shaped ρ (α i) (a i) (X i))
    (w : Fits 𝒯 (fun i => near ρ (α i)) (fun i p => strip ρ (α i) p / 2) W) (h : Evals R 𝒯.good B Y W y) : Applies 𝒯 F ρ α a B W y := by
  obtain ⟨g, Q, b, le⟩ := w
  have t := ((f.placed s.bounded x).shaped s).supportedTest
  have u := (slim_abs_of_good g).div_const (c := fun i => big (Q i)) (.inv_of_le one_pos fun _ => one_le_big _) fun _ => (big_pos _).le
  have k := ((Lives.layer u (u.min t.test.slim)).mul l).null fun i p m k => k.1 (min_eq_left ((div_le_iff₀' (big_pos _)).2
    ((le i p m k.2).trans (mul_le_mul_of_nonneg_right (le_big _) (t.test.slim.nonneg i p m))))).symm
  exact ⟨X, x, Evals.null (𝒯 := 𝒯.full) h u ((k.add (e.mul_left (.cut u))).congr fun i => by rw [cut_min]; ring)
    (.of_le_mul b.big fun i p _ => (mul_div_cancel₀ _ (big_pos _).ne').ge) t.tame.step⟩

variable (P) in
theorem exists_factor {M : ℕ} (vec : ∀ k, IsVector M (A k) (F k)) (r : 0 < ρ) (r' : ρ ≤ 1 / 8) : ∃ c : ℝ → ℂ, (∀ t, ‖c t‖ ^ 2 = exp (half n * t)) ∧
    ∀ {ι : Type} {R α t : ι → ℝ} {𝒯 : Theory R P} {N v a B W y}, Forms N 𝒯 F A ρ v → (∀ i, 𝒯.good i ⊆ placesOver {q | ¬q ∣ 6 * M}) →
      (∀ i, flow (t i) ⁻¹' 𝒯.good i = 𝒯.good i) → (Bounded R fun i => exp |t i|) → Shape R (ρ / 2) α a → 𝒯.full.Good (fun i p => W i (flow (t i) p)) →
      Applies 𝒯 F ρ α a B W y → Applies 𝒯 F ρ (fun i => α i + t i) (fun i σ => a i (σ - t i)) (fun i p => B i (flow (t i) p)) (fun i p => W i (flow (t i) p))
        fun i => c (t i) • (isMap_flow P (t i)).pull (y i) := by
  obtain ⟨τ, phase⟩ := exists_phase P vec r r'
  let c (t : ℝ) : ℂ := (exp (half n / 2 * t) : ℝ) / Complex.exp (τ * t * .I)
  have norm (t) : ‖c t‖ = exp (half n / 2 * t) := by simp [c, Complex.norm_exp]
  refine ⟨c, fun t => by rw [norm, ← exp_nat_mul]; congr 1; ring, fun {ι R α t 𝒯 N v a B W y} f good same b s g ⟨X, x, h⟩ => ?_⟩
  have bc : Bounded R fun i => c (t i) := (bounded_exp (x := fun i => half n / 2 * t i) b (half n / 2) 0 fun i => by rw [add_zero]; gcongr; exact le_abs_self _).of_le fun _ => (norm _).le
  have s' : Shape R (ρ / 2) (fun i => α i + t i) fun i σ => a i (σ - t i) :=
    ⟨(s.bounded.mul b).of_nonneg (fun _ => exp_nonneg _) fun i => by grw [abs_add_le, exp_add], fun i σ ne => by simpa [sub_add_eq_sub_sub_swap] using s.around i _ ne, s.lip.shift t⟩
  obtain ⟨Y, k⟩ := exists_product vec r r' s'.bounded good
  have pl := f.placed s'.bounded k
  have e := (h.flow b).smul bc
  simp only [same] at e
  refine ⟨Y, k, Evals.null (𝒯 := 𝒯.full) e (slim_abs_of_good g) (((((phase b (fun i _ m => (same i).ge m) x k good).mul_left (pl.profile s').isTest.tame).mul_left
    (.cut (slim_abs_of_good g))).smul (c := fun i => (Complex.exp (τ * t i * .I))⁻¹) (.of_le_const 1 (by simp [Complex.norm_exp]))).congr fun i => ?_)
    (.of_le_mul (.const 1) (by simp)) (pl.shaped s').supportedTest.tame.step⟩
  have : profile (P := P) (α i + t i) (fun σ => a i (σ - t i)) = fun p => (exp (half n / 2 * t i) : ℝ) * profile (α i) (a i) (flow (t i) p) := by
    ext p; simp only [profile, spot_flow, ← Complex.ofReal_mul, ← mul_assoc, ← exp_add]; congr 3; ring
  simp only [mul_sub, smul_sub, mul_smul_comm, inv_smul_smul₀ (Complex.exp_ne_zero _)]
  simp only [shaped, map_mul, Loc.pull_cut, Loc.pull_label₂, strip_flow, this, label_const_mul, c, div_eq_mul_inv, Algebra.smul_def]; ring

end GaussianTensorProducts.Number
