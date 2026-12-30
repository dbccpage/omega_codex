import Gln.GaussianModel.FormsAsCovers.Period.GenericModules.Defs

noncomputable section
namespace FormsAsCovers.Period.Pieces
open GaussianFoundations GaussianFoundations.Laurent FormsAsCovers.Tuples Lin.Sub MeasureTheory Filter Topology
open GaussianFoundations.Rules (Thin mass)

variable {Z : Flow} {ψ φ χ φ₀ φ₁ : Z → ℝ} {δ ε : ℝ} {σ : Z}

namespace Layer
theorem mono (h : Layer ψ δ σ φ χ) (l : δ ≤ ε) : Layer ψ ε σ φ χ := { h with thin := h.thin.mono l }
theorem left_le (h : Layer ψ δ σ φ χ) : φ ≤ χ := fun z => sub_nonneg.1 (h.thin.1.1 z)
theorem le' (h : Layer ψ δ σ φ χ) : φ ≤ ψ := h.left_le.trans h.le
end Layer

structure Step (φ₀ φ₁ : Z → ℝ) (δ : ℝ) (σ : Z) (φ χ : Z → ℝ) : Prop extends Layer φ₁ δ σ φ χ where
  lt : φ₀ σ < φ₁ σ
  continuous : Continuous φ₀ → Continuous φ₁ → Continuous φ ∧ Continuous χ

theorem exists_steps (p : IsProfile φ₀) (q : IsProfile φ₁) (c : BddAbove (Set.range φ₁)) (l : φ₀ ≤ φ₁) (pos : 0 < δ) :
    Relation.ReflTransGen (fun φ χ => ∃ σ, Step φ₀ φ₁ δ σ φ χ) φ₀ φ₁ := by
  let r := Relation.ReflTransGen fun φ χ => ∃ σ, Step φ₀ φ₁ δ σ φ χ
  let cut (β : Z → ℝ) (σ) := min (φ₁ σ) (φ₀ σ + β σ)
  let bump (z σ : Z) := max 0 (δ / 2 - dist σ z)
  have below {φ : Z → ℝ} (m : AEStronglyMeasurable φ) (h : ∀ σ, 0 ≤ φ σ ∧ φ σ ≤ φ₁ σ) : IsProfile φ :=
    ⟨fun σ => (h σ).1, q.2.mono' m (.of_forall fun σ => by simp [abs_of_nonneg, h]), q.3.mono fun σ n e => n (by have := h σ; grind)⟩
  have prof {β} (c : Continuous β) (h : ∀ σ, 0 ≤ β σ) : IsProfile (cut β) :=
    below (q.2.1.inf (p.2.1.add c.aestronglyMeasurable)) fun σ => ⟨le_min (q.1 σ) (add_nonneg (p.1 σ) (h σ)), min_le_left ..⟩
  let S : AddSubmonoid (Z → ℝ) :=
    { carrier := {β | Continuous β ∧ (∀ σ, 0 ≤ β σ) ∧ ∀ γ, Continuous γ → (∀ σ, 0 ≤ γ σ) → r (cut γ) (cut (γ + β))}
      zero_mem' := ⟨continuous_const, fun _ => le_rfl, fun γ _ _ => by rw [add_zero]⟩
      add_mem' := fun {α β} h k => ⟨h.1.add k.1, fun σ => add_nonneg (h.2.1 σ) (k.2.1 σ), fun γ c n =>
        add_assoc γ α β ▸ (h.2.2 γ c n).trans (k.2.2 _ (c.add h.1) fun σ => add_nonneg (n σ) (h.2.1 σ))⟩ }
  have mem z : bump z ∈ S := by
    have cb : Continuous (bump z) := by fun_prop
    refine ⟨cb, fun _ => le_max_left .., fun γ cγ n => ?_⟩
    have u := prof cγ n
    have v := prof (β := γ + bump z) (cγ.add cb) fun σ => add_nonneg (n σ) (le_max_left ..)
    have d σ : 0 ≤ cut (γ + bump z) σ - cut γ σ ∧ cut (γ + bump z) σ - cut γ σ ≤ max 0 (δ / 2 - dist σ z) := by
      simp only [cut, bump, Pi.add_apply]; grind
    by_cases e : cut γ = cut (γ + bump z)
    · rw [← e]
    obtain ⟨σ, e⟩ := Function.ne_iff.1 e
    refine .single ⟨σ, ⟨u, v, fun _ => min_le_left .., below (v.2.1.sub u.2.1) fun x => ⟨(d x).1, ?_⟩, fun x => ?_, fun {x} h => ?_⟩, ?_,
      fun c₀ c₁ => ⟨c₁.min (c₀.add cγ), c₁.min (c₀.add (cγ.add cb))⟩⟩
    · exact (sub_le_self _ (u.1 x)).trans (min_le_left ..)
    · exact (d x).2.trans (max_le pos.le (by linarith [dist_nonneg (x := x) (y := z)]))
    · have := d x; have := d σ; have := dist_triangle_right x σ z; rw [Pi.sub_apply] at h; clear_value cut; grind
    · have := n σ; simp only [cut, bump, Pi.add_apply] at e; clear d; grind
  obtain ⟨t, -, cover⟩ := q.3.isCompact.elim_nhds_subcover (fun z => Metric.ball z (δ / 4)) fun z _ => Metric.ball_mem_nhds z (by positivity)
  obtain ⟨M, hM⟩ := c
  obtain ⟨n, hn⟩ := Archimedean.arch M (show 0 < δ / 4 by positivity)
  have m := S.nsmul_mem (S.sum_mem (t := t) fun z _ => mem z) n
  have e₀ : cut 0 = φ₀ := funext fun σ => by simpa [cut] using l σ
  have e₁ : cut (0 + n • ∑ z ∈ t, bump z) = φ₁ := funext fun σ => min_eq_left <| le_add_of_nonneg_of_le (p.1 σ) <| by
    rw [zero_add]
    by_cases e : φ₁ σ = 0
    · exact e ▸ m.2.1 σ
    obtain ⟨z, hz, d⟩ := Set.mem_iUnion₂.1 (cover (subset_tsupport _ e))
    rw [Pi.smul_apply, Finset.sum_apply]
    refine (hM ⟨σ, rfl⟩).trans (hn.trans (nsmul_le_nsmul_right (.trans ?_ (Finset.single_le_sum (f := (bump · σ)) (fun _ _ => le_max_left ..) hz)) _))
    exact le_max_of_le_right (by linarith [Metric.mem_ball.1 d])
  simpa only [e₀, e₁] using m.2.2 0 continuous_const fun _ => le_rfl

theorem le_of_steps (p : IsProfile φ₀) (q : IsProfile φ₁) (c : BddAbove (Set.range φ₁)) (l : φ₀ ≤ φ₁) (F : (Z → ℝ) → ℝ)
    (h : ∀ ε > 0, ∃ δ > 0, ∀ ⦃σ φ χ⦄, Step φ₀ φ₁ δ σ φ χ → F φ ≤ F χ + ε * mass (χ - φ)) : F φ₀ ≤ F φ₁ := by
  have t : Tendsto (fun ε => F φ₁ + ε * (mass φ₁ - mass φ₀)) (𝓝 0) (𝓝 (F φ₁)) := Continuous.tendsto' (by fun_prop) _ _ (by simp)
  refine ge_of_tendsto (t.mono_left (nhdsWithin_le_nhds (s := .Ioi 0))) (eventually_nhdsWithin_of_forall fun ε pos => ?_)
  obtain ⟨δ, pos, h⟩ := h ε pos
  suffices ∀ χ, Relation.ReflTransGen (fun φ χ => ∃ σ, Step φ₀ φ₁ δ σ φ χ) φ₀ χ → F φ₀ ≤ F χ + ε * (mass χ - mass φ₀) from
    this _ (exists_steps p q c l pos)
  intro χ k
  induction k with
  | refl => simp
  | tail _ s k => obtain ⟨σ, s⟩ := s; have := h s; rw [Rules.mass_sub s.right s.left] at this; linarith

end FormsAsCovers.Period.Pieces
