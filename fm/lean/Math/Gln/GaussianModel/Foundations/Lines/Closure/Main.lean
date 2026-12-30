import Gln.GaussianModel.Foundations.Lines.Closure.AdjoinPoint

noncomputable section
namespace GaussianFoundations.Lines.Flags
open Galois
open NewPoints (Ext box either fst snd part part₂ incl covers_deg)
variable {Ω : Lin} [Tensor Ω] [Complete Ω] {A A' : Flags Ω} [A.IsLine] [A'.IsLine]

def Descends (A A' : Flags Ω) : Prop := ∀ (E : Ext Ω) (y : (A.map E.j).Point) (z : (A'.map E.j).Point) {s : Set (A.space.tens A'.space).Sub},
  s.Countable → ∃ (a : A.Point) (b : A'.Point), ∀ Y ∈ s, ∀ {w} u v, Y ≤ (A.deg w).tens (A'.deg w) →
    Y.excess (box (a.step u) (b.step v)) = (Space.Sub.map₂ E.j Y).excess (box (y.step u) (z.step v))

theorem exists_descends {N : Type} (A : N → Flags Ω) [∀ r, (A r).IsLine] : ∃ E : Ext Ω, ∀ r r', ((A r).map E.j).Descends ((A r').map E.j) := by
  have cast {E : Ext Ω} {B B' : Flags E.N} (e : B = B') (a : B.Point) : ∃ b : B'.Point, ∀ c, HEq (b.step c).1 (a.step c).1 := e ▸ ⟨a, fun _ => .rfl⟩
  obtain ⟨E, h⟩ := NewPoints.exists_closed (Ω := Ω) (T := Σ r r', (ℕ → Finset (A r).space.I) × (ℕ → Finset (A r').space.I) × (ℕ → ℝ → ℝ → ℝ))
    (ι := fun p n => p.2.2.1 n × p.2.2.2.1 n) (fun p E X => ∃ (a : ℝ → Ind E.N (A p.1).space.I) (b : ℝ → Ind E.N (A p.2.1).space.I),
      (∃ z : ((A p.1).map E.j).Point, ∀ c, (z.step c).1 = a c) ∧ (∃ z : ((A p.2.1).map E.j).Point, ∀ c, (z.step c).1 = b c) ∧
        ∀ n u v, GaussianFoundations.exc (X n) (either (fst ((a u).on _)) (snd ((b v).on _))) = p.2.2.2.2 n u v) (by
    rintro p E E' X σ ⟨a, b, y, z, e⟩
    have up {r} {a : ℝ → Ind E.N (A r).space.I} : (∃ z : ((A r).map E.j).Point, ∀ c, (z.step c).1 = a c) →
        ∃ z : ((A r).map E'.j).Point, ∀ c, (z.step c).1 = (a c).map σ.j.toEmb := fun ⟨z, e⟩ =>
      (cast (((A r).map_map E.j σ.j).trans (congrArg _ (SitedFieldEmbedding.ext fun _ _ => σ.comm))) (z.map σ.j)).imp fun _ h c =>
        (eq_of_heq (h c)).trans (((z.step c).val_map σ.j).trans (congrArg _ (e c)))
    exact ⟨_, _, up y, up z, fun n u v => by rw [← e, ← σ.j.excess_hom_eq]; simp [either]⟩)
  refine ⟨E, fun r r' E' y z s c => ?_⟩
  obtain ⟨Y, sub⟩ := Set.countable_iff_exists_subset_range.1 c
  let w (n) := Classical.epsilon fun w => Y n ≤ (((A r).map E.j).deg w).tens (((A r').map E.j).deg w)
  choose F f using fun n => (covers_deg ((A r).map E.j) (w n)).exists
  choose G g using fun n => (covers_deg ((A r').map E.j) (w n)).exists
  obtain ⟨_, _, ⟨a, p⟩, ⟨b, q⟩, e⟩ := h ⟨r, r', F, G, fun n u v => GaussianFoundations.exc (E'.j (part₂ (Y n) (incl (F n)) (incl (G n))))
      (either (fst (part (y.step u) (incl (F n)))) (snd (part (z.step v) (incl (G n)))))⟩ (fun n => part₂ (Y n) (incl (F n)) (incl (G n)))
    (E' := ⟨E'.N, E'.j.comp E.j⟩) ⟨E'.j, fun _ => rfl⟩ ⟨fun c => (y.step c).1, fun c => (z.step c).1,
      (@cast ⟨E'.N, E'.j.comp E.j⟩ _ _ (map_map ..) y).imp fun _ h c => eq_of_heq (h c),
      (@cast ⟨E'.N, E'.j.comp E.j⟩ _ _ (map_map ..) z).imp fun _ h c => eq_of_heq (h c), fun _ _ _ => rfl⟩
  obtain rfl := funext p; obtain rfl := funext q
  refine ⟨a, b, fun _ m _ u v l => ?_⟩
  obtain ⟨n, rfl⟩ := sub m
  replace l := Classical.epsilon_spec (p := fun w => Y n ≤ (((A r).map E.j).deg w).tens (((A r').map E.j).deg w)) ⟨_, l⟩
  exact ((f n).excess_box (g n) l ..).trans ((congrArg _ (e n u v)).trans ((f n).excess_map (g n) l ..).symm)

theorem Descends.exists_point (h : A.Descends A) (E : Ext Ω) (z : (A.map E.j).Point) {s : Set A.space.Sub} (c : s.Countable) :
    ∃ a : A.Point, ∀ U ∈ s, ∀ {w} u, U ≤ A.deg w → (U ≤ a.step u ↔ U.map E.j ≤ z.step u) := by
  have T : A.IsTripod := IsLine.tripod
  have key {Ω : Lin} [Tensor Ω] [Complete Ω] {A : Flags Ω} [A.IsLine] (b : A.Point) : ¬A.deg 1 ≤ b.step 1 := fun l => by
    simpa [Closure.rank_deg, IsLine.tripod.unit_pos.not_ge] using Space.Sub.rank_eq_zero.2 ((Closure.isCompl_step b 1).disjoint.eq_bot_of_le l)
  obtain ⟨a, b, e⟩ := h E z z (c.image (·.tens (A.deg 1)))
  refine ⟨a, fun U m w u l => ?_⟩
  have := congrArg (· = 0) (e _ ⟨U, m, rfl⟩ u 1 (Space.Sub.tens_mono (l.trans (T.mono (le_max_left w 1))) (T.mono (le_max_right w 1))))
  simpa [Space.Sub.excess_tens, Space.Sub.isExcess.eq_zero, key b, key z] using this

theorem Descends.infinite (h : A.Descends A) : Infinite A.Point := ⟨fun _ => by
  obtain ⟨D, g, -⟩ := IsLine.diagonal (A := A)
  obtain ⟨E, z, -, new⟩ := NewPoints.proposition47 g (Closure.isIdeal_bot g) bot_ne_top
  obtain ⟨a, e⟩ := h.exists_point E z (Set.countable_range fun a : A.Point => A.deg 2 ⊓ a.step 1)
  exact new rfl a ((e _ ⟨a, rfl⟩ 1 inf_le_left).1 inf_le_right)⟩

end Flags

open Galois Model
variable {Ω : Lin} [Tensor Ω] [Complete Ω] {A A' : Flags Ω} {N : Type} [Finite N] [Nonempty N] {E : N × Fin 8 → Space Ω}
  [∀ i, Nontrivial (E i).Sub] {r r' : N} {B : Line (Model E) r} {B' : Line (Model E) r'}

theorem Line.Models.closed (h : B.Models A) (d : A.Descends A) : B.Closed := by
  have := h.isLine
  refine ⟨h.point.infinite_iff.1 d.infinite, fun {k l 𝔞 U c w} n a ne i u le _ m => ?_⟩
  obtain ⟨𝔞, rfl⟩ := (h.leg l).exists_eq a; obtain ⟨U, rfl⟩ := (h.leg k).exists_eq u
  obtain ⟨D, g, -⟩ := Flags.IsLine.diagonal (A := A)
  rw [(h.tripod k).deg, Chart.le_iff] at le
  obtain ⟨E, z, p, -⟩ := NewPoints.proposition47 g (𝔞 := 𝔞) (fun c p => (h.pair h n).le_iff.1 (by
    simpa only [Line.rem, proj, map_inf, map_sup, map_top, Chart.pair_tens, inf_top_eq, top_inf_eq, (h.tripod _).deg, h.diag g n] using i c p))
    (by rintro rfl; exact ne (map_top _))
  obtain ⟨a, e⟩ := d.exists_point E z (Set.countable_singleton U)
  refine ⟨h.point a, ?_⟩
  rw [h.step_point, Chart.le_iff, e U rfl c le]
  refine p ((Flags.IsLine.tripod.isSpace w).mono le) ((h.pair h n).le_iff.1 ?_)
  simpa only [map_sup, map_top, Chart.pair_tens, inf_top_eq, top_inf_eq, h.diag g n]
    using (le_proj_sup ((B.isGraph n).isCompl c)).trans (sup_le_sup_right m _)

theorem Line.Models.saturated (h : B.Models A) (h' : B'.Models A') (d : A.Descends A') : B.Saturated B' := fun {k l} n a b s c => by
  have := h.isLine; have := h'.isLine
  obtain ⟨a, rfl⟩ := h.point.surjective.comp_left a; obtain ⟨b, rfl⟩ := h'.point.surjective.comp_left b
  obtain ⟨E, y, z, lim⟩ := NewPoints.exists_tendsto a b
  obtain ⟨y, z, e⟩ := d E y z (c.preimage (f := (h.pair h' n ·)) fun _ _ => (Chart.inj _).1)
  refine ⟨h.point y, h'.point z, fun Y m w u v o le => ?_⟩
  obtain ⟨Y, rfl⟩ := (h.pair h' n).exists_eq o
  replace le : Y ≤ (A.deg w).tens (A'.deg w) := (h.pair h' n).le_iff.1 (by simpa only [Chart.pair_tens, (h.tripod _).deg, (h'.tripod _).deg] using le)
  simpa only [← e Y m u v le, ← (h.pair h' n).excess_eq, map_sup, map_top, Chart.pair_tens, inf_top_eq, top_inf_eq, Function.comp, step_point]
    using lim u v le

theorem exists_closed (A : N → Flags Ω) [∀ r, (A r).IsLine] : ∃ (Ω' : Lin) (_ : Tensor Ω') (_ : Complete Ω') (j : SitedFieldEmbedding Ω Ω'),
    ∀ r, (line (fun r => (A r).map j) r).Closed ∧ ∀ r', (line (fun r => (A r).map j) r).Saturated (line _ r') :=
  let ⟨E, d⟩ := Flags.exists_descends A
  have h := models fun r => (A r).map E.j
  ⟨E.N, _, _, E.j, fun r => ⟨(h r).closed (d r r), fun r' => (h r).saturated (h r') (d r r')⟩⟩

end GaussianFoundations.Lines
