import Gln.GaussianModel.FormsAsCovers.MainTheorem.Model.Defs
import Gln.GaussianModel.FormsAsCovers.ShtukaGraph.IntersectionNumbers

noncomputable section
namespace FormsAsCovers.Summit
open Grand Grand.Limit Filter Topology

variable {P P₀ Q Q₀ : Type} [Divisors P] [Divisors P₀] {d d₀ : ℕ} {j : Q → P} {u v w : P → ℝ}

abbrev Finer.induced [Nonempty Q] (j : Q → P) : Divisors Q where
  majorant q := majorant (j q)
  units := (units P).map (LinearMap.funLeft ℝ ℝ j)
  cone := {u | ∀ ε > 0, ∃ v : P → ℝ, IsConvex v ∧ ∀ q, |u q - v (j q)| ≤ ε * majorant (j q)}
  nonempty := ‹_›
  majorant_pos _ := majorant_pos _
  majorant_mem ε z := ⟨_, Divisors.majorant_mem, fun q => by simpa using (mul_pos z (majorant_pos (j q))).le⟩
  unit_mem := by rintro _ ⟨v, m, rfl⟩ ε z; exact ⟨v, Divisors.unit_mem m, fun q => by simpa using (mul_pos z (majorant_pos (j q))).le⟩
  exists_le {u} h := by
    obtain ⟨v, c, l⟩ := h 1 one_pos
    obtain ⟨M, k⟩ := Divisors.exists_le c
    exact ⟨M + 1, fun q => by linarith [l q, k (j q), abs_sub_abs_le_abs_sub (u q) (v (j q))]⟩
  add_mem {u u'} h k ε z := by
    obtain ⟨⟨v, a, x⟩, v', b, y⟩ := And.intro (h _ (half_pos z)) (k _ (half_pos z))
    exact ⟨_, Divisors.add_mem a b, fun q => by simp only [Pi.add_apply, add_sub_add_comm]; linarith [x q, y q, abs_add_le (u q - v (j q)) (u' q - v' (j q))]⟩
  smul_mem {u c} p h ε z := by
    obtain ⟨δ, o, l⟩ := exists_pos_mul_lt z c
    obtain ⟨v, a, x⟩ := h δ o
    refine ⟨_, Divisors.smul_mem p a, fun q => ?_⟩
    have := majorant_pos (j q)
    simp only [Pi.smul_apply, smul_eq_mul, ← mul_sub, abs_mul, abs_of_nonneg p]
    grw [x, ← mul_assoc, l]
  sup_mem h k ε z := let ⟨_, a, x⟩ := h ε z; let ⟨_, b, y⟩ := k ε z; ⟨_, Divisors.sup_mem a b, fun q => (abs_max_sub_max_le_max ..).trans (max_le (x q) (y q))⟩
  limit_mem {u} h ε z := by
    obtain ⟨u', k, x⟩ := h _ (half_pos z)
    exact (k _ (half_pos z)).imp fun v => .imp_right fun y q => by linarith [x q, y q, abs_sub_le (u q) (u' q) (v (j q))]

structure Finer.Approaches (w : P → ℝ) (s : ℕ → P) (p : P) : Prop where
  lim ⦃u : P → ℝ⦄ : IsConvex u → Tendsto (u <| s ·) atTop (𝓝 (u p))
  weak : ∀ᶠ k in atTop, w (s k) ≤ 2 * w p

open Finer

structure AreDense [Divisors Q] (j : Q → P) (w : P → ℝ) : Prop where
  majorant_eq (q : Q) : majorant q = majorant (j q)
  mem_units (u : Q → ℝ) : u ∈ units Q ↔ ∃ v ∈ units P, v ∘ j = u
  convex_iff (u : Q → ℝ) : IsConvex u ↔ ∃ v, IsConvex v ∧ v ∘ j = u
  approach (p : P) : ∃ s : ℕ → Q, Approaches w (j ∘ s) p

theorem Finer.areDense [Nonempty Q] (h : ∀ p, ∃ s : ℕ → Q, Approaches w (j ∘ s) p) : letI := induced j; AreDense j w := by
  refine @AreDense.mk _ _ _ (induced j) _ _ (fun _ => rfl) (fun _ => .rfl) (fun u => ⟨fun c => ?_, ?_⟩) h
  swap
  · rintro ⟨v, c, rfl⟩ ε z; exact ⟨v, c, fun q => by simpa using (mul_pos z (majorant_pos (j q))).le⟩
  choose! v c l using show ∀ ε > 0, ∃ v : P → ℝ, IsConvex v ∧ ∀ q, |u q - v (j q)| ≤ ε * majorant (j q) from c
  have this (p) : ∃ x, ∀ ε > 0, |x - v ε p| ≤ ε * majorant p := by
    obtain ⟨s, t, -⟩ := h p
    obtain ⟨x, a, b⟩ := exists_between_of_forall_le ((Set.nonempty_Ioi (a := (0 : ℝ))).image fun ε => v ε p - ε * majorant p)
      ((Set.nonempty_Ioi (a := (0 : ℝ))).image fun ε => v ε p + ε * majorant p) <| Set.forall_mem_image.2 fun ε a => Set.forall_mem_image.2 fun δ b =>
        le_of_tendsto_of_tendsto' ((t (c ε a)).sub ((t Divisors.majorant_mem).const_mul ε)) ((t (c δ b)).add ((t Divisors.majorant_mem).const_mul δ))
          fun k => by simp only [Function.comp_apply]; linarith [(abs_le.1 (l ε a (s k))).1, (abs_le.1 (l δ b (s k))).2]
    exact ⟨x, fun ε z => abs_le.2 ⟨by linarith [a ⟨ε, z, rfl⟩], by linarith [b ⟨ε, z, rfl⟩]⟩⟩
  choose U k using this
  refine ⟨U, Divisors.limit_mem fun ε z => ⟨_, c ε z, (k · ε z)⟩, funext fun q => eq_of_forall_dist_le fun ε z => ?_⟩
  obtain ⟨δ, o, small⟩ := exists_pos_mul_lt z (2 * majorant (j q))
  exact (dist_triangle_right _ _ (v δ (j q))).trans ((add_le_add (k (j q) δ o) (l δ o q)).trans (by linarith))

variable [Divisors Q] [Divisors Q₀]

namespace AreDense
variable (h : AreDense j w)
include h

theorem pulls ⦃u : P → ℝ⦄ (c : IsConvex u) : IsConvex (u ∘ j) := (h.convex_iff _).2 ⟨u, c, rfl⟩

theorem le (a : IsConvex u) (b : IsConvex v) {ε : ℝ} (z : 0 ≤ ε) (l : ∀ q, u (j q) ≤ v (j q) + ε * w (j q)) (p) : u p ≤ v p + ε * (2 * w p) :=
  let ⟨s, t, k⟩ := h.approach p
  le_of_tendsto_of_tendsto (t a) ((t b).add_const _) (k.mono fun i k => (l (s i)).trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left k z)))

theorem le_iff (a : IsConvex u) (b : IsConvex v) : u ∘ j ≤ v ∘ j ↔ u ≤ v :=
  ⟨fun l p => by simpa using h.le a b le_rfl (fun q => by simpa using l q) p, fun l _ => l _⟩

open Classical in
def ext (u : Q → ℝ) : P → ℝ := if c : IsConvex u then ((h.convex_iff u).1 c).choose else 0

theorem ext_comp (c : IsConvex u) : h.ext (u ∘ j) = u := by
  obtain ⟨a, e⟩ := ((h.convex_iff _).1 (h.pulls c)).choose_spec
  rw [ext, dite_eq_left (h.pulls c)]
  exact ((h.le_iff a c).1 e.le).antisymm ((h.le_iff c a).1 e.ge)

end AreDense

namespace Model
variable (X : Model P d) {X₀ : Model P₀ d₀} (h : AreDense j X.weak)

abbrev restrict : Model Q d where
  k := X.k
  F := X.F
  E := X.E
  chart := X.chart
  val n q := X.val n (j q)
  unit n φ := (h.mem_units _).2 ⟨_, X.unit n φ, rfl⟩
  mono l := (X.mono l).imp fun _ => .imp_right fun e q => e (j q)
  weak q := X.weak (j q)
  le_weak q := (h.majorant_eq q).trans_le (X.le_weak _)
  dense c ε z := by
    obtain ⟨v, a, rfl⟩ := (h.convex_iff _).1 c
    exact let ⟨n, Δ, q, l⟩ := X.dense a ε z; ⟨n, Δ, q, fun _ => l _⟩
  vol u := X.vol (h.ext u)
  vol_eq q := (X.vol_eq q).trans (congrArg X.vol (h.ext_comp (X.isConvex q)).symm)
  vol_near c ε z := by
    obtain ⟨u, a, rfl⟩ := (h.convex_iff _).1 c
    obtain ⟨δ, o, near⟩ := X.vol_near a ε z
    refine ⟨_, half_pos o, fun _ k l => ?_⟩
    obtain ⟨v, b, rfl⟩ := (h.convex_iff _).1 k
    rw [h.ext_comp a, h.ext_comp b]
    exact near v b fun p => abs_le.2 ⟨by linarith [h.le a b (half_pos o).le (fun q => neg_le_sub_iff_le_add.1 (abs_le.1 (l q)).1) p],
      by linarith [h.le b a (half_pos o).le (fun q => sub_le_iff_le_add'.1 (abs_le.1 (l q)).2) p]⟩

theorem vol_restrict (c : IsConvex u) : (X.restrict h).vol (u ∘ j) = X.vol u := congrArg X.vol (h.ext_comp c)

def toRestrict : X.Hom (X.restrict h) (· ∘ j) := ⟨⟨fun q => .inl ⟨j q, fun _ => rfl⟩, (h.pulls ·)⟩, .id .., fun _ => .id _,
  fun n => ⟨fun _ => rfl, (X.chart n).axioms.narrow.congr fun _ => (Set.image_id _).symm⟩, fun _ _ => rfl, 1, one_pos, fun _ => (one_mul _).ge⟩

variable {X}

theorem NearlyContainsPolytopes.restrict (k : X.NearlyContainsPolytopes) : (X.restrict h).NearlyContainsPolytopes := fun _ c ε z => by
  obtain ⟨v, a, rfl⟩ := (h.convex_iff _).1 c
  exact let ⟨n, Δ, p, l⟩ := k a ε z; ⟨n, Δ, p, fun q => h.majorant_eq q ▸ l (j q)⟩

abbrev Hom.restrict {pull} (f : X₀.Hom X pull) {ρ : Q → P₀} (e : ∀ u q, pull u (j q) = u (ρ q)) : X₀.Hom (X.restrict h) (· ∘ ρ) where
  isPull := ⟨fun q => .inl ⟨ρ q, fun _ => rfl⟩, fun {u} c => (h.convex_iff _).2 ⟨_, f.isPull.convex c, funext (e u)⟩⟩
  change := f.change
  exp := f.exp
  maps := f.maps
  val n φ := funext fun q => (congrFun (f.val n φ) (j q)).trans (e ..)
  weak := f.weak.imp fun _ => .imp_right fun l q => (e X₀.weak q).ge.trans (l (j q))

abbrev Hom.corestrict {i : Q₀ → P₀} {ρ : P → Q₀} (f : X₀.Hom X (· ∘ i ∘ ρ)) (k : AreDense i X₀.weak) : (X₀.restrict k).Hom X (· ∘ ρ) where
  isPull := ⟨fun q => .inl ⟨ρ q, fun _ => rfl⟩, fun c => let ⟨_, a, e⟩ := (k.convex_iff _).1 c; e ▸ f.isPull.convex a⟩
  change := f.change
  exp := f.exp
  maps := f.maps
  val := f.val
  weak := f.weak

end Model
end FormsAsCovers.Summit
