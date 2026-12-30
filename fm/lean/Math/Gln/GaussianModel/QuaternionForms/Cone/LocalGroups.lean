import Gln.GaussianModel.QuaternionForms.Cone.Covers
import Gln.GaussianModel.QuaternionForms.Cone.Compositum
import Gln.GaussianModel.QuaternionForms.Cone.CrossingMeasureHypothesis
import Gln.GaussianModel.QuaternionForms.WeilGroup.Theorems

noncomputable section
namespace QuaternionForms.Translations
open GaussianFoundations.Laurent Set Function Filter Topology MeasureTheory Cone Spin
open GaussianFoundations (Flow)
variable {K : Type} [CField K] {α : Translations K Flow.line} {Z : Flow} {κ : Measure Z} {o₀ : α.Place} {C : o₀.Completion} {s : Spot}

structure Localisation (X : α.Extension Z) (M : C.S.Covering) where
  o : X.β.Place
  above : X.Above o o₀
  B : o.Completion
  r : ScaledHom M.G o.D
  surjective : Surjective r
  e : X.L →ₒ M.L
  base (a) : e (X.i a) = M.φ (C.ι a)
  equivariant (σ a) : M.T σ (e a) = e (X.β (r σ) a)
  finite {a} : 0 ≤ v (e a) ↔ a ∈ o.z.finite
  crossing (Δ : Disc M.T.hat) : B.disc.crossing = (Δ.crossing.map r).restrict {1}ᶜ

namespace Localisation
variable {X : α.Extension Z} {M : C.S.Covering} (l : Localisation X M) (h : o₀.IsOver s) {Δ : Disc M.T.hat} {Y : Shape M.G} (y : Δ.Obeys Y)
include h y

theorem local_push : Local s (l.B.measure s) (Y.push l.r l.surjective) (Cocompact.incl l.o.D) := by
  obtain ⟨Y', k, -⟩ := l.B.disc.exists_obeys
  exact ⟨l.above.isOver.2 h, by rw [(l.B.local (l.above.isOver.2 h) k).eq, ← k.crossing_pos, y.crossing_push l.surjective (l.crossing Δ)]⟩

protected theorem «local» : Local s (l.B.measure s) Y ((Cocompact.incl l.o.D).comp l.r) := by
  refine ⟨.trans (by simpa [comp_def] using l.surjective.range_comp pos) (l.above.isOver.2 h), ?_⟩
  rw [(l.local_push h y).eq, Y.measure_push, Measure.restrict_map l.r.continuous.measurable (Cone.measurable_pos measurableSet_Ioi),
    Measure.map_map (ScaledHom.continuous _).measurable l.r.continuous.measurable]
  simp only [preimage_preimage, l.r.pos_map]; rfl

theorem image_ker (A : Arithmetic X.β κ) {c N} (f : HasForm κ c) (w : WeightTwo c N) (bad : ∀ p : Nat.Primes, s = p → p.1 ∣ N ∧ ‖c p‖ = 1) :
    Y.image (l.r : M.G →* l.o.D).ker = ⊥ := by
  obtain ⟨D, μ, S, -, e⟩ := A.exists_splits (l.above.isOver.2 h) l.B
  exact (Y.map_H ..).symm.trans ((e ▸ l.local_push h y : Local s (μ s) _ _).bot S A.full A.crossing.choose_spec f w bad)

end Localisation

variable [α.Integral]

variable (C) in
theorem eventually_localisation (X : α.Extension Z) : ∀ᶠ M : C.S.Covering in atTop, Nonempty (Localisation X M) := by
  obtain ⟨o, a⟩ := X.exists_above o₀
  obtain ⟨B⟩ := (Integral.out X).choose_spec.nonempty_completion o
  obtain ⟨L, _, T, φ, π, e, j, t, c, sc, je, base, eq⟩ := a.exists_covers C.toGerm B.toGerm
  filter_upwards [eventually_ge_atTop (⟨L, o.D, T, φ, π, c⟩ : C.S.Covering)] with M le
  obtain ⟨i, r, b, d, -⟩ := Scaling.Covering.exists_tower le
  refine ⟨o, a, B, r, d.surjective, i.toOpHom.comp e, fun a => (congrArg i (base a)).trans (b _),
    fun σ a => (d.apply_map σ (e a)).trans (congrArg i (j.injective (show j (T _ _) = j (e _) by rw [← eq, je, je, B.equivariant]))), ?_, fun Δ => ?_⟩
  · exact fun {a} => show 0 ≤ v (i (e a)) ↔ _ by rw [i.v_map, ← B.finite, ← je, sc.v_nonneg_iff]
  have := α.arithmetic.choose_spec.closed
  have := AlgClosed.of_surjective C.surjective_const
  obtain ⟨Δ', -⟩ := c.exists_disc C.generated
  obtain ⟨k, _, -, q⟩ := Scaling.exists_nearQuot sc (fun x s ε p => let ⟨a, l⟩ := B.dense x (s + 1)
    ⟨e a, by rwa [je, rks_eq_zero (l.trans_lt' (mod_cast lt_add_one s))]⟩) (fun x m => by
      obtain ⟨a, n, rfl⟩ := B.mem_consts.1 m
      obtain ⟨a, k, rfl⟩ := X.out.mem_consts.1 n
      exact ⟨_, base a ▸ c.map_const (C.mem_consts.2 ⟨a, k, rfl⟩), je _⟩) eq
  rw [B.disc.crossing_covers Δ' q, show ⇑(ScaledHom.id o.D) = id from rfl, Measure.map_id, Δ'.crossing_covers Δ d.isQuot.nearQuot,
    Measure.restrict_restrict_of_subset le_rfl]

instance Place.Germ.closed (A : o₀.Germ) : AlgClosed (Const A.F) := have := α.arithmetic.choose_spec.closed; .of_surjective A.surjective_const

theorem exists_obeys (M : C.S.Covering) : ∃ (Δ : Disc M.T.hat) (Y : Shape M.G), Δ.Obeys Y :=
  let ⟨Δ, _⟩ := M.covers.exists_disc C.generated; ⟨Δ, Δ.exists_obeys.imp fun _ => And.left⟩

theorem Place.pos_injective (o : α.Place) : Injective (pos : o.D → ℝ) := Subtype.val_injective

variable (C)

theorem eventually_image (h : o₀.IsOver s) : ∀ᶠ M : C.S.Covering in atTop, range (pos : M.G → ℝ) = s.periods ∧ ∀ (Δ : Disc M.T.hat) Y, Δ.Obeys Y →
    s.elim (∃ g, Y.image (inertia M.G) = conjBy g pin) fun _ => Y.image (inertia M.G) = ⊤ := (eventually_localisation C α.self).mono fun M ⟨l⟩ => by
  obtain ⟨κ, A⟩ := Integral.out α.self
  obtain ⟨D, μ, S, -, e⟩ := A.exists_splits (l.above.isOver.2 h) l.B
  obtain ⟨Δ, Y, y⟩ := exists_obeys M
  exact ⟨(l.local h y).periods, fun Δ Y y => (e ▸ l.local h y : Local s (μ s) _ _).image S A.full⟩

theorem HasSpin.exists_half (k : α.HasSpin s) (h : o₀.IsOver s) : ∃ M : C.S.Covering, M.HasHalf := by
  obtain ⟨Z, X, κ, c, N, A, f, w, bad⟩ := k
  obtain ⟨M, ⟨l⟩⟩ := (eventually_localisation C X).exists
  obtain ⟨Δ, Y, y⟩ := exists_obeys M
  exact ⟨M, Δ, Y, y, le_bot_iff.1 ((Y.H_le_image _).trans (l.image_ker h y A f w bad).le)⟩

structure Largest where
  M : C.S.Covering
  top : IsTop M
  disc : Disc M.T.hat
  Y : Shape M.G
  obeys : disc.Obeys Y
  bot : Y.H = ⊥

variable {C} in
theorem Largest.holds (T : Largest C) {P : C.S.Covering → Prop} (h : ∀ᶠ M in atTop, P M) : P T.M := let ⟨N, k⟩ := eventually_atTop.1 h; k _ (T.top N)

theorem exists_largest_infinity (k : α.HasSpin none) (h : o₀.IsOver none) :
    ∃ (T : Largest C) (w : T.M.G ≃ₜ* WeilReal), T.Y.image (inertia _) = pin ∧ ∀ σ, (w σ).1.1 = T.Y.u σ := by
  obtain ⟨M, half⟩ := k.exists_half C h
  have top : IsTop M := fun P => by
    obtain ⟨N, ⟨per, im⟩, a, b⟩ := ((eventually_image C h).and ((eventually_ge_atTop M).and (eventually_ge_atTop P))).exists
    obtain ⟨j, r, -, c, back⟩ := Scaling.Covering.exists_tower a
    obtain ⟨Δ, Y, y⟩ := exists_obeys N
    obtain ⟨g, e⟩ := im Δ Y y
    exact b.trans (back ((injective_iff_map_eq_one r).2 fun σ z => y.eq_one (Spot.line per) (e ▸ conjBy_pin_ne g) (by rw [← r.pos_map, z, pos_one])
      (Shape.rot_eq_one (half.tower c y) z ▸ one_mem _)))
  obtain ⟨Δ, Y, y, b⟩ := half
  obtain ⟨per, im⟩ := Largest.holds ⟨M, top, Δ, Y, y, b⟩ (eventually_image C h)
  obtain ⟨g, e⟩ := im Δ Y y
  obtain ⟨w, u⟩ := (y.conj g⁻¹).exists_weilReal (Spot.line per) (by simp [b]) (by simp [e])
  exact ⟨⟨M, top, Δ, _, y.conj g⁻¹, by simp [b]⟩, w, by simp [e], u⟩

theorem Hypothesis.eventually_product (H : α.Hypothesis) {p : Nat.Primes} (h : o₀.IsOver p) : ∃ X : α.Extension (.prod GaussianFoundations.Motives.GalQ),
    ∀ (M : C.S.Covering) (l : Localisation X M) (Δ : Disc M.T.hat) (Y), Δ.Obeys Y → Y.H = ⊥ → ∃ (w : M.G ≃ₜ* WeilGroup p × S3) (ι : _),
      (∀ σ, (w σ).2 = Y.rot σ ∧ WeilGroup.weilToQuaternion (w σ) = Y.u σ ∧ (l.r σ).1.2 = PadicAbsoluteGaloisGroup.restrict ι (WeilGroup.gal (w σ).1)) ∧
        ∀ σ, l.r σ = 1 → Y.rot σ = 1 → σ = 1 := by
  obtain ⟨X, κ, A, tower⟩ := H.exists_tower
  refine ⟨X, fun M l Δ Y y b => ?_⟩
  obtain ⟨D, μ, S, d, e⟩ := A.exists_splits (l.above.isOver.2 h) l.B
  obtain ⟨j, id⟩ : ∃ j : l.o.D ≃ₜ* D p, ∀ σ, (j σ).1 = σ := by rw [d]; exact ⟨.refl _, fun _ => rfl⟩
  obtain ⟨ι, w, usual, gal⟩ := (tower D μ S).exists_usual l.B.disc j (fun σ => congrArg _ (id σ)) (by simp only [id]; exact e)
  obtain ⟨w', f, u, -⟩ := usual.exists_product (fun V n => by
    filter_upwards [eventually_nhdsWithin_iff.1 ((eventually_nhds_subtype_iff _ _ fun g => ∀ σ : M.G, σ * g * σ⁻¹ ∈ V).1 (M.covers.small n)),
      (Spot.cyclic (l.local h y).periods).isOpen_inertia.mem_nhds (one_mem _)] with g k m
    exact k (o₀.pos_injective (by simpa using m))) l.r l.surjective (l.crossing Δ) y b
  exact ⟨w', ι, fun σ => ⟨by rw [f], u σ, by rw [f, ← gal, id]; rfl⟩, fun σ a b => w'.injective (by rw [map_one, f, a, b, map_one]; rfl)⟩

theorem Hypothesis.nonempty_largest (H : α.Hypothesis) {p : Nat.Primes} (h : o₀.IsOver p) (k : ∃ M : C.S.Covering, M.HasHalf) : Nonempty (Largest C) := by
  obtain ⟨X, prod⟩ := H.eventually_product C h
  obtain ⟨M₀, half⟩ := k
  obtain ⟨M, ⟨l⟩, le⟩ := ((eventually_localisation C X).and (eventually_ge_atTop M₀)).exists
  obtain ⟨Δ, Y, y⟩ := exists_obeys M
  refine ⟨M, isTop_iff_isMax.2 fun N a => ?_, Δ, Y, y, half.bot le y⟩
  obtain ⟨j, r, b, c, back⟩ := Scaling.Covering.exists_tower a
  obtain ⟨Δ', Y', y'⟩ := exists_obeys N
  obtain ⟨-, -, -, one⟩ := prod N ⟨l.o, l.above, l.B, l.r.comp r, l.surjective.comp c.surjective, j.toOpHom.comp l.e, by simp [l.base, b],
    by simp [c.apply_map, l.equivariant], by simp [l.finite], fun Δ' => by
      rw [l.crossing Δ, Δ.crossing_covers Δ' c.isQuot.nearQuot, Measure.restrict_map l.r.continuous.measurable (.compl (.singleton _)),
        Measure.restrict_restrict_of_subset (by simp), ← Measure.restrict_map l.r.continuous.measurable (.compl (.singleton _)),
        Measure.map_map l.r.continuous.measurable r.continuous.measurable]; rfl⟩ Δ' Y' y' (half.bot (le.trans a) y')
  exact back ((injective_iff_map_eq_one r).2 fun σ z => one σ ((congrArg l.r z).trans (map_one _))
    (Shape.rot_eq_one (Scaling.Covering.HasHalf.tower ⟨Δ, Y, y, half.bot le y⟩ c y') z))

end QuaternionForms.Translations
