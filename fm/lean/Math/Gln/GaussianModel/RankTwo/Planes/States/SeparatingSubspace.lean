import Gln.GaussianModel.RankTwo.Planes.States.ApproximateCorrelations
import Gln.GaussianModel.RankTwo.Planes.States.SymmetricFunction

noncomputable section
namespace RankTwoForms.Planes.States
open GaussianFoundations Maass Lattices Letters Sheets Lines Points Filter Topology MeasureTheory Finset
open scoped BigOperators
variable {τ : Scale} {L : Lin} [World L] [Sheaves L] [Places L] {W : AllFields τ L} {d : ℕ} {A c : ℝ} {g : G}
  {X : Script W d A} {ρ : Reader W X.T X.S X.J}

variable (W) in
structure Test (Y : Problem → L.Sub Unit) (g : G) where
  X : L.Sub Unit
  B : G
  r : Leg
  (t lo hi : ℝ)
  Good : ℝ → RayPrime → ℕ → Prop
  one_le : ((1 : Leg) : ℝ) ≤ r
  pos : 0 < t
  lt : lo < hi
  usual : ∀ᶠ ζ in atTop, ∀ θ > 0, ∀ᶠ x in usual, Good θ x.1 ζ ∧ Good θ x.1 x.2
  high {θ} : 0 < θ → Sure W (fun p Q => ∃ ζ, Good θ p ζ ∧ Congruent W (power W p θ) t ⟨B, r, 1, ζ⟩ Q) fun F Q => hi ≤ share Y X F Q
  low {θ} : 0 < θ → Sure W (fun p Q => ∃ ζ, Good θ p ζ ∧ Congruent W (power W p θ) t ⟨B * g, r, 1, ζ⟩ Q) fun F Q => share Y X F Q ≤ lo

theorem nonempty_test (Λ : Pair (X := X) ρ c g) (p : 0 < c) (a : 1 ≤ A) (f : ρ.Symmetric (State d) (Stage d) A c) :
    Nonempty (Test W (fun P => f.val (lists X P)) g) := by
  obtain ⟨T, lo, hi, lt, h⟩ := f.tells (fun e a => Λ.E (a * state e Λ.B)) fun _ _ _ => (Λ.on ..).1
  have eq (F : Far W) (Q : F.I → Problem) (σ e : State d) :
      𝔼 a, meet (fun t => fibre F fun i => ρ.cell (lists X (Q i) σ a) t) (fun t => fibre F fun _ => Λ.E (a * state e Λ.B) t) =
        fibreCorrelation Λ F Q fun i => (state e Λ.B)⁻¹ * state σ (Q i).B :=
    Fintype.expect_equiv (.mulRight (state e Λ.B)) _ _ fun k => by simp only [Equiv.coe_mulRight, mul_assoc, mul_inv_cancel_left]; rfl
  replace h (F : Far W) (Q : F.I → Problem) := h F.limit (fun i => lists X (Q i)) (trivialOn F)
  simp only [eq] at h
  obtain ⟨t, z, small⟩ := exists_pos_mul_lt (lt_min Λ.pos one_pos) X.lip
  rw [lt_min_iff] at small
  let Good θ p (ζ : ℕ) := CopiesAtMostPlaces Λ θ p ⟨Λ.B, Λ.r, 1, ζ⟩ ∧ CopiesAtMostPlaces Λ θ p ⟨Λ.B * g, Λ.r, 1, ζ⟩ ∧ 7 * c ≤ corr Λ ⟨Λ.B, Λ.r, 1, ζ⟩ 1 ∧
    ∀ u, down u = level g → corr Λ ⟨Λ.B * g, Λ.r, 1, ζ⟩ u ≤ 2 * c
  have sure {θ B} (o : 0 < θ) (firm : ∀ {p ζ}, Good θ p ζ → CopiesAtMostPlaces Λ θ p ⟨B, Λ.r, 1, ζ⟩) :
      Sure W (fun p Q => ∃ ζ, Good θ p ζ ∧ Congruent W (power W p θ) t ⟨B, Λ.r, 1, ζ⟩ Q) fun F Q => ∃ p ζ, Good θ p ζ ∧ ∀ σ : State d, ∃ k, down k = level B ∧
        ∀ e : State d, |(fibreCorrelation Λ F Q fun i => (state e Λ.B)⁻¹ * state σ (Q i).B) - corr Λ ⟨B, Λ.r, 1, ζ⟩ ((state e Λ.B)⁻¹ * k)| ≤ 2 * c := by
    refine ⟨fun p Q v => ∃ ζ u, Good θ p ζ ∧ level B = level Q.B * down u ∧ Copies Λ θ p ⟨B, Λ.r, 1, ζ⟩ Q u v, fun p Q ⟨ζ, g, k⟩ => ?_, fun F Q k => ?_⟩
    · obtain ⟨u, k, e⟩ := Joined.congruent (d := d) X.one_le k
      exact ((firm g Q u (k.mono small.1.le)).trans (by norm_num)).trans' (measureReal_mono (by exact fun v n c => n ⟨ζ, u, g, e small.2, c⟩))
    obtain ⟨i, ⟨-, ζ, u, g, e, k⟩, near⟩ := (k.and (eventually_all.2 fun σ : State d => eventually_all.2 fun e : State d =>
      eventually_copies Λ p o F Q fun i => (state e Λ.B)⁻¹ * state σ (Q i).B)).exists
    exact ⟨_, ζ, g, fun σ => ⟨state σ (Q i).B * u, by simp [e], fun e => by simpa only [mul_assoc] using near σ e _ _ k⟩⟩
  refine ⟨T, Λ.B, Λ.r, t, lo, hi, Good, Λ.one_le, z, lt, ?_, fun o => (sure o (·.1)).mono fun F Q _ ⟨_, _, g, k⟩ => (h F Q).1 fun σ => ?_,
    fun o => (sure o (·.2.1)).mono fun F Q _ ⟨_, _, g, k⟩ => (h F Q).2 ⟨1, fun e => ?_⟩⟩
  · filter_upwards [eventually_firm₂ Λ p a Λ.rigid, eventually_firm₂ Λ p a Λ.rigid', eventually_forall_ge_atTop.2 <|
      Λ.own.and <| eventually_all.2 fun u => eventually_all.2 (Λ.other u)] with ζ u v w θ o
    have this (f : ℕ → ℕ) (m : ∀ᶠ x in atTop, f x ∈ Set.Icc ζ x) : ∀ᶠ x in usual, Good θ x.1 (f x.2) := by
      filter_upwards [u θ o f m, v θ o f m, usual_snd.eventually m] with x u v m
      exact ⟨u, v, by simpa only [corr, mul_one] using w _ m.1⟩
    exact (this (fun _ => ζ) ((eventually_ge_atTop ζ).mono (by simp))).and (this id ((eventually_ge_atTop ζ).mono (by simp)))
  · obtain ⟨k, z, l⟩ := k σ
    obtain ⟨e, rfl⟩ := exists_state z
    specialize l e; rw [inv_mul_cancel] at l
    exact ⟨e, by linarith [neg_le_of_abs_le l, g.2.2.1]⟩
  · obtain ⟨k, z, l⟩ := k 1
    linarith [le_of_abs_le (l e), g.2.2.2 ((state e Λ.B)⁻¹ * k) (by simp [z])]

end RankTwoForms.Planes.States
