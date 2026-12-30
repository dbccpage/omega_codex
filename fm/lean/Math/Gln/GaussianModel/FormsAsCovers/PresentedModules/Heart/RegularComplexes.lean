import Gln.GaussianModel.FormsAsCovers.GenericFibre.RationalHeart.HighTwistNarrow

namespace FormsAsCovers.Language
open CategoryTheory Limits Real Set Filter RamanujanBound RamanujanBound.Slicing FormsAsCovers.Hall.Angles.Ordinary FormsAsCovers.Hall.Angles.Regular
open FormsAsCovers.GenericFibreTheory.Rational (Points fall points_ideal)

variable {r : ℕ} {z : CentralCharge r} {K K' ψ φ ξ : ℝ}

theorem exists_drop (p : Points z ψ) {a} (m : Narrow r K a) (θ : ℝ) (n : sin (θ - ψ) ≠ 0) : ∃ β ∈ Ioc (0 : ℝ) (1 / 2), ∀ {s : Setting r} {σ : Stability s.D}, Good σ z K →
    ∀ X, (σ.below (θ + β) X → σ.below (θ - β) ((s.T a).obj X)) ∧ (σ.above (θ - β) X → σ.above (θ + β) ((s.T (-a)).obj X)) := by
  obtain ⟨δ, o, d⟩ := exists_detect (Complex.reCLM.comp (Complex.exp ((π / 2 - θ : ℝ) * .I) • z)) (fun v d e => by
    change (Complex.exp _ * z v).re = 0 at e
    rw [p v d, ← mul_assoc, ← Complex.exp_add, ← add_mul, ← Complex.ofReal_add, Complex.re_mul_ofReal, Complex.exp_ofReal_mul_I_re, sub_add, cos_pi_div_two_sub] at e
    exact funext (Fin.cases ((mul_eq_zero.1 e).resolve_left n) fun i => by simpa [der_apply] using! congrFun d i.castSucc)) m.1
  obtain ⟨β, b, h⟩ := Hall.Angles.Regular.exists_drop m o
  refine ⟨β, b, fun {s σ} g X => ?_⟩
  replace h := h s _ _ (good_rotate g (π / 2 - θ)) d
  exact ⟨fun l => below.mono (σ := σ.toSlicing) ((h X).1 l.mono), fun l => above.mono (σ := σ.toSlicing) ((h X).2 l.mono)⟩

variable {ι : Type*} {s : ι → Setting r} {σ τ : ∀ i, Stability (s i).D} {𝓕 : Filter (Σ i, (s i).D)}

def EventuallyAnglesNear (σ : ∀ i, Stability (s i).D) (ψ φ : ℝ) (𝓕 : Filter (Σ i, (s i).D)) : Prop := ∀ᶠ X in 𝓕, (σ X.1).Between (ψ - φ) (ψ + φ) X.2

variable (move : ∀ a, Tendsto (fun X : Σ i, (s i).D => (⟨X.1, ((s X.1).T a).obj X.2⟩ : Σ i, (s i).D)) 𝓕 𝓕)
include move

theorem EventuallyAnglesNear.tighten (h : EventuallyAnglesNear σ ψ φ 𝓕) (l : φ < π) (g : ∀ i, Good (σ i) z K) (p : Points z ψ) (pos : 0 < ξ) : EventuallyAnglesNear σ ψ ξ 𝓕 := by
  have ne {θ} (m : θ ∈ Ioc 0 φ) := (sin_pos_of_pos_of_lt_pi m.1 (m.2.trans_lt l)).ne'
  obtain ⟨a, n, -⟩ := exists_narrow r K one_pos
  refine Eventually.mono (Eventually.and
    (fall (φ := φ) (P := fun θ => ∀ᶠ X in 𝓕, (σ X.1).above (ψ - θ) X.2) (fun _ _ _ h => h.mono fun _ k => k.mono) (h.mono fun _ k => k.1) ?_ pos)
    (fall (φ := φ) (P := fun θ => ∀ᶠ X in 𝓕, (σ X.1).below (ψ + θ) X.2) (fun _ _ _ h => h.mono fun _ k => k.mono) (h.mono fun _ k => k.2) ?_ pos))
    (fun _ k => ⟨k.1, k.2⟩) <;> intro θ m
  · obtain ⟨β, ⟨b, -⟩, k⟩ := exists_drop p n (ψ - θ) (by simpa using ne m)
    exact ⟨β, b, fun e => ((move a).eventually e).mono fun X e => ((k (g X.1) _).2 e.mono).mono.of_iso ((s X.1).cancel (a := a) X.2)⟩
  · obtain ⟨β, ⟨b, -⟩, k⟩ := exists_drop p n (ψ + θ) (by simpa using ne m)
    exact ⟨β, b, fun e => ((move (-a)).eventually e).mono fun X e => ((k (g X.1) _).1 e.mono).mono.of_iso ((s X.1).cancel (a := -a) X.2)⟩

theorem EventuallyAnglesNear.exists_chain (h : EventuallyAnglesNear σ 0 1 𝓕) (g : ∀ i, Good (σ i) z K) (K0 : 0 < K) (adm : Admissible z) (p : Points z 0) (pos : 0 < ξ) (l : ℕ) :
    ∃ (τ : ∀ i, Stability (s i).D) (w : _), ∃ K > 0, (∀ i, ImChain ξ (σ i) z l (τ i) w) ∧ (∀ i, Good (τ i) w K) ∧ Admissible w ∧ Points w (-(l * (π / 2))) ∧ EventuallyAnglesNear (s := s) τ (-(l * (π / 2))) 1 𝓕 := by
  induction l with
  | zero => exact ⟨σ, z, K, K0, fun _ => ⟨rfl, rfl⟩, g, adm, by simpa, by simpa⟩
  | succ l ih =>
    obtain ⟨ρ, w, K, K0, c, g, adm, p, h⟩ := ih
    obtain ⟨η, n, small⟩ := exists_narrow r K pos
    obtain ⟨K', K1, _, -, μ, φ, lt, k⟩ := exists_step (Z := {w}) isCompact_singleton (by simpa) n K0 one_pos one_pos
    choose τ g' st off _ using fun i => k (s i) (ρ i) w rfl (g i) (-Complex.I) (by simp) (by simp) (by simp)
    have p' : Points (step η (-Complex.I) w) (-((l + 1 : ℕ) * (π / 2))) := fun v d => by
      rw [step_apply, quot_eq _ (by simp [d]), d, map_zero, zero_add, p v d, ← mul_assoc, ← Complex.exp_neg_pi_div_two_mul_I, ← Complex.exp_add]
      congr 2; push_cast; ring
    rw [show centre μ (-Complex.I) = -(π / 2) by simp [centre]] at off
    exact ⟨τ, _, K', K1, fun i => ⟨ρ i, w, η, c i, st i, by rwa [abs_of_pos (mod_cast n.1)], rfl, (g' i).Z⟩, g', adm.step _ (by simp) (by simp), p',
      .tighten move (φ := 1 + φ) (h.mono fun X b => ((off X.1).between (a := -((l + 1) * (π / 2)) - 1) (b := -((l + 1) * (π / 2)) + 1)
        ⟨b.1.mono, b.2.mono⟩).mono) (by linarith [two_le_pi]) g' p' one_pos⟩

theorem EventuallyAnglesNear.ideal (h : EventuallyAnglesNear σ 0 1 𝓕) (g : ∀ i, Good (σ i) z K) (K0 : 0 < K) (adm : Admissible z) (p : Points z 0) (good : ∀ i, Good (τ i) (ideal r) K') (pos : 0 < ξ)
    (turns : ∀ i ρ w, ImChain ξ (σ i) z (4 * (r + 1)) ρ w → (τ i).Turns ρ.toSlicing id 1) (small : 0 < φ) : EventuallyAnglesNear τ (-(2 * (r + 1) * π)) φ 𝓕 := by
  obtain ⟨ρ, w, -, -, c, -, -, -, h⟩ := h.exists_chain move g K0 adm p pos (4 * (r + 1))
  exact .tighten move (φ := 2) (h.mono fun X b => ((turns X.1 _ w (c _)).symm.between b).mono) (by linarith [pi_gt_three]) good (points_ideal r) small

end FormsAsCovers.Language
