import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.InteriorAlongRays.Defs
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.InteriorAlongRays.ThetaPolarisationTranslates
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.HodgeBound.Main

set_option backward.isDefEq.respectTransparency false

namespace FormsAsCovers.Summit.Robustness.InteriorAlongRays
open CategoryTheory RamanujanBound RamanujanBound.Axes FormsAsCovers.Language Transport Filter Topology Hodge Robustness.Inner Polytopes
open Grand.Limit (Divisors IsConvex)
open FormsAsCovers.Blur.True (special)
open scoped Pointwise

variable {P P₀ ι : Type} [Divisors P] {n d d₀ : ℕ} [Grand.HasField n] [Graph.Meets d₀ P₀] {X : Summit.Model P d} {X₀ : Summit.Model P₀ (d₀ + 1)}
  (χ : P₀ → Grand.Chain n) (Θ : Thetas n) (π : (P₀ → ℝ) → P → ℝ) (𝒰 : Ultrafilter ι) (C : ι → Inner.Cover X) (j : ℕ)

structure IsPolar (u : P₀ → ℝ) (W : P → ℝ) (term idx : ι → ℕ) : Prop where
  e (i : ι) : (C i).e.1 = π (Θ.div χ j (term i))
  runs : Tendsto term 𝒰 atTop
  later : ∀ᶠ i in 𝒰, j ≤ idx i
  grows : ∃ U, 0 ≤ W ∧ X.Negligible W (π (legs χ)) ∧ X.IsBig U ∧ ∀ N : ℕ → ℕ → ℝ, ∀ᶠ i in 𝒰, U + N (term i) (idx i) • W ≤ (C i).q.1

structure IsRay (x : ℝ) (D : ι → P₀ → ℝ) : Prop where
  convex (i : ι) : IsConvex (D i)
  slight : Slight 𝒰 C fun i => π |D i - Θ.Q χ j| - x • (C i).e.1

variable {χ Θ π 𝒰 C j} {u v : P₀ → ℝ} {W : P → ℝ} {term idx : ι → ℕ} {x κ : ℝ} {D D' : ι → P₀ → ℝ} {Q r ω : Degs C} (h : IsShtukas X₀ χ) (f : X₀.Hom X π)

theorem close_add {y : ℝ} (parts : Parts C Q r) (edge : Slight 𝒰 C fun i => -(C i).e.1) (l : |y| ≤ x) (one : 0 ≤ 1 + y) : Close 𝒰 C x Q fun i => Q i + y • (C i).e :=
  ⟨.of_forall fun i => show Q i + y • (C i).e ∈ (C i).A.nef by convert add_mem ((C i).A.nef.smul_mem one (C i).e_nef) (flat_nef (parts.theta i) 1) using 1; module,
    (edge.smul (x := x + y) (by grind)).le fun _ _ => by dsimp; linarith only, (edge.smul (x := x - y) (by grind)).le fun _ _ => by dsimp; linarith only⟩

include f

theorem IsRay.sup (a : IsRay χ Θ π 𝒰 C j x D) (b : IsRay χ Θ π 𝒰 C j x D') : IsRay χ Θ π 𝒰 C j x (D ⊔ D') :=
  ⟨fun i => (a.1 i).max (b.1 i), (a.2.sup b.2).le fun i p => by
    obtain ⟨_, e⟩ | e := f.isPull.apply p <;> simp only [e, Pi.sup_apply, Pi.sub_apply, Pi.abs_apply] <;> clear * - <;> grind⟩

namespace IsPolar
variable (s : IsPolar χ Θ π 𝒰 C j u W term idx)
include s

theorem slight {A B : ℕ → ℕ → P₀ → ℝ} (k : X₀.ExcessTendstoZero (legs χ) 𝒰 (fun i => A (term i) (idx i)) fun i => B (term i) (idx i)) :
    Slight 𝒰 C fun i => π (A (term i) (idx i)) - π (B (term i) (idx i)) := fun θ pos => by
  obtain ⟨U, z, base, big, grows⟩ := s.grows
  replace k := (k.pull f).base base ((map_zero f.isPull.linear).ge.trans (f.isPull.monotone (legs_nonneg χ))) z (big.smul pos)
  filter_upwards [k, grows fun a b => θ⁻¹ * Classical.epsilon fun N : ℝ => X.Effective (θ • U + N • W - (π (A a b) - π (B a b))⁺)] with i e le
  exact (Classical.epsilon_spec e.exists).mono (by grw [← smul_le_smul_of_nonneg_left le pos.le, smul_add, smul_smul, mul_inv_cancel_left₀ pos.ne'])

theorem isRay {A : ℕ → ℕ → P₀ → ℝ} (c : ∀ a b, IsConvex (A a b))
    (k : X₀.ExcessTendstoZero (legs χ) 𝒰 (fun i => |A (term i) (idx i) - Θ.Q χ j|) fun i => x • Θ.div χ j (term i)) : IsRay χ Θ π 𝒰 C j x fun i => A (term i) (idx i) :=
  ⟨fun _ => c _ _, (s.slight f (A := fun a b => |A a b - Θ.Q χ j|) (B := fun a _ => x • Θ.div χ j a) k).le fun i p => by
    rw [s.e, show π (x • _) = x • π _ from map_smul f.isPull.linear ..]⟩

include h

theorem flat (parts : Parts C Q r) (i) (t : ℝ) : IsConvex (t • ((Q i).1 - π (Θ.Q χ j))) :=
  (IsConvex.add (flat_nef (parts.theta i) t) (f.isPull.convex (.of_unit (Submodule.smul_mem _ t (h.units.unit (Θ.γ (term i) - Θ.γ 0)))))).congr fun p => by
    change t * ((Q i).1 p - (C i).e.1 p) + _ = _
    rw [s.e, Θ.div_eq χ j]
    obtain ⟨_, e⟩ | e := f.isPull.apply p <;> simp only [e, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul] <;> ring

theorem close (parts : Parts C Q r) (a : IsRay χ Θ π 𝒰 C j x D) (val : ∀ i, (ω i).1 = π (D i) + ((Q i).1 - π (Θ.Q χ j))) : Close 𝒰 C x Q ω := by
  refine ⟨.of_forall fun i => val i ▸ Divisors.add_mem (f.isPull.convex (a.1 i)) (by simpa only [one_smul] using! s.flat h f parts i 1), ?_, ?_⟩ <;>
    refine a.2.le fun i p => ?_ <;> obtain ⟨_, e⟩ | e := f.isPull.apply p <;>
    simp only [val, e, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, Pi.abs_apply, smul_eq_mul] <;> clear * - <;> grind

end IsPolar

variable [NeZero n] (Θ)
include h

theorem eventually_edge : ∀ᶠ j in atTop, ∀ {ι : Type} {𝒰 : Ultrafilter ι} {C : ι → Inner.Cover X} {u W term idx}, IsPolar χ Θ π 𝒰 C j u W term idx →
    Slight 𝒰 C fun i => -(C i).e.1 := (h.div_nonneg Θ).mono fun j k _ _ _ _ _ _ _ s =>
  (s.slight f (A := fun _ _ => 0) (B := fun a _ => Θ.div χ j a) (.of_eventually (.of_forall fun _ => k _))).le fun i p => by
    rw [s.e, show π 0 = 0 from map_zero f.isPull.linear, zero_sub]

theorem exists_isRay : ∃ B > (0 : ℝ), ∃ β ∈ 𝓝 1, ∀ x > (0 : ℝ), ∀ᶠ j in atTop, ∀ κ ∈ Set.Ioc (0 : ℝ) 1, B * κ ≤ x → ∀ v, IsConvex v → 0 ≤ v → Low χ (κ / B) v →
    ∀ {ι : Type} {𝒰 : Ultrafilter ι} {C : ι → Inner.Cover X} {u W term idx}, IsPolar χ Θ π 𝒰 C j u W term idx →
      Slight 𝒰 C (fun i => π (Θ.polar χ 1 j κ v (term i)) - π (Θ.Q χ (idx i))) ∧ ∀ g ∈ β, g ∈ special n →
        IsRay χ Θ π 𝒰 C j x (fun i => hull χ (Θ.γ 0) (g • Θ.Φ (idx i))) ∧ IsRay χ Θ π 𝒰 C j x fun i => Θ.polar χ g j κ v (term i) := by
  obtain ⟨⟨B, b, β, near, polar⟩, β', near', close⟩ := And.intro (h.polar_close Θ) (h.exists_close Θ)
  refine ⟨B, b, _, inter_mem near near', fun x z => ?_⟩
  filter_upwards [polar x z, close x z] with j polar close κ m le v c pos low ι 𝒰 C u W term idx s
  obtain ⟨below, polar⟩ := polar κ m le v c.isDivisor pos low
  refine ⟨s.slight f (A := fun a _ => Θ.polar χ 1 j κ v a) (B := fun _ m => Θ.Q χ m)
    ((below.comp s.runs).mono (s.later.mono fun i l p => le_max_of_le_left (sub_le_sub_left (Θ.Q_mono χ l p) _))), fun g mem sp => ?_⟩
  have cg (j) := (isHull_hull h.units ((Θ.finite j).smul_set (a := g)) (Θ.nonempty j).smul_set (Θ.γ 0)).convex
  exact ⟨s.isRay f (fun _ => cg) (.of_eventually (((s.runs.eventually_ge_atTop 1).and s.later).mono fun i l => (close g mem.2 sp _ l.1 _ l.2).1)),
    s.isRay f (A := fun a _ => Θ.polar χ g j κ v a) (fun _ _ => (((cg j).add c).const_mul (sub_nonneg.2 m.2)).add (.of_unit (Submodule.smul_mem _ κ (h.units.unit _))))
      ((polar g mem.1 sp).comp s.runs)⟩

theorem exists_slight : ∃ B > (0 : ℝ), ∀ᶠ j in atTop, ∀ x > (0 : ℝ), ∀ v, IsConvex v → 0 ≤ v → Low χ (x / B) v →
    ∀ {ι : Type} {𝒰 : Ultrafilter ι} {C : ι → Inner.Cover X} {u W term idx}, IsPolar χ Θ π 𝒰 C j u W term idx → Slight 𝒰 C fun i => |π v| - x • (C i).e.1 := by
  obtain ⟨B, z, k⟩ := h.low_le Θ
  refine ⟨B, z, k.mono fun j k x y v c pos low _ _ _ _ _ _ _ s => (s.slight f (A := fun _ _ => v) (B := fun a _ => (x / B * B) • Θ.div χ j a)
    ((k _ (div_pos y z) v c.isDivisor low).comp s.runs)).le fun i p => ?_⟩
  rw [s.e, div_mul_cancel₀ _ z.ne', show π (x • _) = x • π _ from map_smul f.isPull.linear ..,
    abs_of_nonneg ((map_zero f.isPull.linear).ge.trans (f.isPull.monotone pos))]

end FormsAsCovers.Summit.Robustness.InteriorAlongRays
