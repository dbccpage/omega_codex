import Gln.GaussianModel.Varieties.Descent.Defs
import Gln.GaussianModel.Varieties.CycleClasses.GaugeVanishing

namespace GaussianVarieties.Return
open GaussianCohomology Filter Topology GaussianFoundations.Laurent Germs RamanujanBound GaussianVarieties.Class

variable {S : Blocks} {F R α : Type} [OpField F] [Algebra Qbar F] [OpField R] [Algebra Qbar R] [IsHard (lin R)] [AlgClosed R] [Fintype α]
  {γ : Germs F R} (X : Variety Qbar) [Embedded X S] {W : Problem S F α} {a₀ a : ℕ}

theorem cl_shift (h : γ.RegularFrom a₀ W) (l : S.room ≤ a₀) (a : ℕ) : γ.RegularFrom (a + a₀) (W.shift a) ∧ γ.cl X (W.shift a) = ray X γ (-a) * γ.cl X W := by
  classical
  have r : γ.RegularFrom (a + a₀) (W.shift a) := ⟨(h.1.image _).union (Set.countable_range _), fun b high => by
    have le (k) : (a₀ : ℝ) ≤ b k - a := le_sub_iff_add_le'.2 (mod_cast high k)
    simpa using (γ.shift_eq (W := W) (W' := W) (g := 0) (a := (b · - a)) S.divides_room (fun k => le_trans (mod_cast l) (le k)) a).2.1.trans (h.2 _ le)⟩
  obtain ⟨g, le, x, y⟩ := ((eventually_ge_atTop (a₀ : ℤ)).and ((eventually_value γ X a₀).and
    ((tendsto_atTop_add_const_right _ (a : ℤ) tendsto_id).eventually (eventually_value γ X (a + a₀))))).exists
  have f := (follows_of_regularFrom (X := X) h).mono le
  have : ray X γ (g + a) * γ.cl X (W.shift a) = ray X γ g * γ.cl X W := Module.eval_apply_injective ℝ <| LinearMap.ext fun L => have c := computes_coord L
    (y r.2 _ _ c).limUnder_eq.symm.trans ((f.shift S.divides_room (by omega) a c.gauge).trans (tendsto_nhds_unique (f.tendsto_value c.gauge) (x h.2 _ _ c)))
  exact ⟨r, by simpa [ray_ray, -neg_add_rev, show -(g + a) + g = -a by ring] using congr(ray X γ (-(g + a)) * $this)⟩

theorem shift_map {F' α : Type} [OpField F'] [Algebra Qbar F'] (φ : F →ₒ[Qbar] F') (W : Problem S F α) : (W.shift a).map φ = (W.map φ).shift a := by
  simp only [Problem.shift, Problem.map, Set.image_union, Set.image_image, ← Set.range_comp]
  exact congrArg₂ _ rfl (congrArg _ (funext fun p => Prod.ext rfl (funext fun b => by by_cases h : b = p.2 <;> simp [h])))

variable {X}

theorem exists_whole_test (ℓ : Λ X γ →ₗ[ℝ] ℝ) (a) : ∃ μ, γ.Test a μ ∧ ∀ {α : Type} [Fintype α] {W : Problem S F α}, γ.RegularFrom a W → ℓ (γ.cl X W) = μ W :=
  let ⟨_, _, _, t, high, val⟩ := γ.exists_test ℓ fun _ => a
  (t.exists_test high).imp fun _ ⟨t, e⟩ => ⟨t, fun r => (val _ _ r.2).limUnder_eq.symm.trans (e _ fun _ m => r.2 _ (high _ m))⟩

variable [IsHard (lin F)] [γ.HasSections] [DecidableEq α] {A : Submodule ℝ (Λ X γ)} (closed : ∀ a : ℕ, ∀ x ∈ A, ray X γ (-a) * x ∈ A)
  (one : γ.RegularFrom S.room (∅ : Problem S F Unit) ∧ γ.cl X (∅ : Problem S F Unit) ∈ A) (h : γ.RegularFrom a₀ W)
include closed one h

theorem remove (l₁ : a₀ + S.room ≤ a) (l₂ : 2 * S.room ≤ a) (H : ∀ δ ∈ Set.Ioc 0 1, ∀ N > 0, ∀ W', γ.IsSmoothed S.room W [(a, δ)] N W' → γ.cl X W' ∈ A) : γ.cl X W ∈ A := by
  refine (Subspace.forall_mem_dualAnnihilator_apply_eq_zero_iff ..).1 fun ℓ z => ?_
  rw [Submodule.mem_dualAnnihilator] at z
  obtain ⟨μ, grid, C, t, high, val⟩ := γ.exists_test ℓ fun _ => a + S.room
  have shift {α : Type} [Fintype α] {W : Problem S F α} (r : γ.RegularFrom S.room W) (m : γ.cl X W ∈ A) : limUnder atTop (fun s => μ ((W.shift a).part s)) = 0 :=
    have ⟨r, e⟩ := cl_shift X r le_rfl a
    (val _ _ fun b l => r.2 b (by simpa using! l)).limUnder_eq.trans (z _ (e ▸ closed a _ m))
  choose! N pos W' s using fun δ (m : δ ∈ Set.Ioc 0 1) => h.exists_smoothed (steps := [(a, δ)]) (by simp) l₁ (List.forall_mem_singleton.2 ⟨l₂, m⟩)
  rw [← (val _ W fun b l => h.2 b fun k => le_trans (by dsimp only; norm_cast; omega) (l k)).limUnder_eq]
  refine tendsto_nhds_unique (h.tendsto_jets l₁ l₂ t high s) (tendsto_nhds_of_eventually_eq ?_)
  filter_upwards [Ioc_mem_nhdsGT one_pos] with δ m
  rw [shift one.1 one.2, shift (s δ m).1 (H δ m _ (pos δ m) _ (s δ m))]; simp

theorem remove_block {g l : ℕ} (ha : 2 * S.room ≤ a) (hg : a₀ + 2 * S.room ≤ g) (H : ∀ d (δ : List ℝ), δ.length = l → (∀ x ∈ d :: δ, 0 < x ∧ x ≤ 1) →
    ∀ N > 0, ∀ W', γ.IsSmoothed S.room W (δ.map (a, ·) ++ [(g, d)]) N W' → γ.cl X W' ∈ A) : γ.cl X W ∈ A := by
  induction l with
  | zero => exact remove closed one h (a := g) (by omega) (by omega) fun d m => H d [] rfl (List.forall_mem_singleton.2 m)
  | succ l ih =>
    exact ih fun d δ e m N pos W' s => remove closed one s.1 (by omega) ha fun x k N' pos' W'' s' => H d (x :: δ) (by simpa) (by grind) _ (mul_pos pos pos') _ (s.trans s')

end GaussianVarieties.Return
