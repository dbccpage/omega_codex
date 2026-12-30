import Gln.GaussianModel.QuaternionForms.Statement.Places
import Gln.GaussianModel.QuaternionForms.LocalFactors.Main
import Gln.GaussianModel.QuaternionForms.Threefold.Main
import Gln.GaussianModel.QuaternionForms.Complements.Places.UnitQuaternionRepresentations.Complex

noncomputable section
namespace QuaternionForms
open GaussianFoundations.Laurent Set Function Filter Topology MeasureTheory Cone Spin Text.Spins
open GaussianFoundations (Flow)
open GaussianFoundations.Motives (GalQ IsFrobenius)
variable {K : Type} [CField K] {α : Translations K Flow.line} {Z : Flow} {κ : Measure Z}

theorem GlobalCurve.theorem141 [AlgClosed (Const K)] {β : Translations K Z} (G : GlobalCurve β κ) : β.CrossingMeasureTheorem κ where
  const _ := G.exists_place
  countable := G.countable_orbits
  compact o := let ⟨_, c, h⟩ := Cocompact.exists_compact o.D
    ⟨(c.image QuotientGroup.continuous_mk).of_isClosed_subset isClosed_univ (QuotientGroup.forall_mk.2 fun σ _ =>
      let ⟨_, m, k⟩ := h σ; ⟨_, k, QuotientGroup.mk_mul_of_mem σ m⟩)⟩
  completion o := ⟨G.nonempty_completion o, (·.disc.exists_disc_agrees.nonempty)⟩
  unique C _ w h := C.isValuation_comp.exists_mul w fun a p => (h a).2 (C.finite.1 p.le)
  cut o := exists_isCut o.D
  crossings C _ _ t c := G.lintegral_eq t C c

theorem PreDisc.Obeys.configurations {F D : Type} [VField F] [VComplete F] [Group D] [TopologicalSpace D] [MeasurableSpace D] [Scaled D] {S : Scaling F D}
    {Δ : Disc S} {Y} (y : Δ.Obeys Y) (l : Scaled.Line D) (n : Y.image (inertia D) ≠ ⊤) (r : Y.Rigid) : Δ.Configurations Y := fun I => by
  obtain ⟨f, c, p⟩ := y.exists_configuration_of_positions l n r I
  have e (q : Pt (ConfigurationRing F I)) : (ConfigurationRing.lift fun i => (ConfigurationRing.var _ i).map q.hom).pt = q := by rw [← ConfigurationRing.comp_lift, ConfigurationRing.lift_var_eq_id]; exact q.pt_hom
  refine ⟨⟨f, c, p, fun a b => by simpa only [e] using y.pt_eq_iff l n r (p a) (p b), fun q z t => ?_⟩, fun _ _ _ _ _ => y.green_eq l n⟩
  obtain ⟨a, k⟩ := y (fun i => (ConfigurationRing.var _ i).map q.hom) (by simpa only [← Point.depthAt_pt, q.pt_hom]) (by simpa only [← Point.depthAt_pt, q.pt_hom])
  exact ⟨fun i => .mk0 _ (k.ne_zero i), (e _).symm.trans (((y.pt_eq_iff l n r (p _) k).2 ⟨1, by simp⟩).trans (e q))⟩

namespace Translations
variable [α.Integral] {o : α.Place} (C : o.Completion) {s : Spot} {p : Nat.Primes}

theorem exists_compositum {X : α.Extension Z} (h : o.IsOver s) (A : Arithmetic X.β κ) {c N} (f : HasForm κ c) (w : WeightTwo c N)
    (bad : ∀ p : Nat.Primes, s = p → p.1 ∣ N ∧ ‖c p‖ = 1) : ∃ (z : X.β.Place) (B : z.Completion) (_ : Compositum C B) (Y : _), B.disc.Obeys Y ∧ Y.H = ⊥ := by
  obtain ⟨z, above⟩ := X.exists_above o
  obtain ⟨B⟩ := A.nonempty_completion z
  obtain ⟨Y, y, -⟩ := B.disc.exists_obeys
  obtain ⟨D, μ, S, -, e⟩ := A.exists_splits (above.isOver.2 h) B
  exact ⟨z, B, (nonempty_compositum above C B).some, Y, y, (e ▸ B.local (above.isOver.2 h) y : Local s (μ s) _ _).bot S A.full A.crossing.choose_spec f w bad⟩

variable {C} in
theorem hasLie {X : α.Extension Z} (lie : GaussianFoundations.Lie.IsLie Z.ker) {z : X.β.Place} {B : z.Completion} (Q : Compositum C B) {Y} (y : B.disc.Obeys Y) (bot : Y.H = ⊥) :
    C.HasLie := by
  refine ⟨Z, X, z, B, Y, Q.cover, .refl _, Q.e, lie, y, bot, Q.base, fun σ a => Q.j.toOpHom.injective ?_, fun a => ?_, fun N l => ?_⟩
  · simp only [ValuedFieldHom.coe_toOpHom, ← Q.equivariant, ← Q.map_ι]
    obtain ⟨c, m, r, n, e⟩ := (red (E := B.F)).special.resolves (B.ι a)
    have int (x) (m : x ∈ (red (E := B.F)).special.finite) : Q.S σ (Q.k x) = Q.k (B.S σ x) := congrArg 𝒪.val (Q.same.comm σ (.mk x (Special.Place.mem_red.1 m)))
    have : Q.S σ (Q.k (B.ι a - c)) = Q.k (B.S σ (B.ι a - c)) := left_inv_eq_right_inv (a := Q.k (B.S σ r))
      (by rw [← int r n, ← map_mul, ← map_mul, e]; simp) (by rw [← map_mul, ← map_mul, mul_eq_one_symm e]; simp)
    simpa [int c (CSubring.const_mem _ m), B.equivariant] using this
  · rw [← B.finite, ← Q.j.v_map, ← Q.map_ι]; exact Q.scales.v_nonneg_iff
  obtain ⟨j, r, base, c, -⟩ := Scaling.Covering.exists_tower l
  obtain ⟨⟨Δ, -⟩, Δ', -⟩ := And.intro (exists_obeys Q.cover) (exists_obeys N)
  refine ⟨j.toOpHom, r, base, c.apply_map, Δ', _, (Q.obeys_hat y bot Δ).pull bot _ c.isQuot.nearQuot, by simp [Shape.pull, bot], fun σ => ?_⟩
  have : Y.rot (r σ) = (Y.pull r).rot σ := inv_mul_eq_one.1 (bot.le (Y.mem_H.2 (by
    simpa using mul_mem (inv_mem (Y.rot_mem (r σ))) (show (r σ, (Y.pull r).rot σ) ∈ Y.graph from (Y.pull r).rot_mem σ))))
  simp [Shape.u, this]

variable {C} in
theorem Hypothesis.theorem164 (H : α.Hypothesis) {M} (top : IsTop M) : C.LargestCoverTheorem M := by
  obtain ⟨N, bot⟩ := H.localGroups.large C
  replace bot := bot M (top N)
  refine ⟨fun {_ I} _ _ x h e => ?_, bot _ _, fun y => Largest.unique ⟨M, top, _, _, y, bot _ _ y⟩, fun {Δ Y} p h y => ?_⟩
  · choose t h using h
    obtain ⟨k⟩ := ‹Nonempty I›
    exact ⟨_, _, Ultra.diag _, (Hat.scales_extend (h k)).int.comp (𝒪.ofConst _), fun i => ⟨(Hat.scales_extend (h i)).int, Hat.seq_surjective.forall.2 fun c => 𝒪.ext <|
      (Hat.extend_seq _ c).trans ((congrArg _ (funext fun n => e i k _ (c n).mem)).trans (Hat.extend_seq (h k) c).symm)⟩, fun i a => Hat.extend_of (h i) a⟩
  have all := (Y.image_of_bot (bot _ _ y) _).symm.trans (Largest.image_prime ⟨M, top, _, _, y, bot _ _ y⟩ (p := p) h)
  refine subset_antisymm (image_subset_iff.2 fun σ (z : _ = _) => by simp [z]) fun q (n : _ = _) => ?_
  obtain ⟨σ, z : pos σ = 0, e : Y.rot σ = _⟩ := all.ge (Subgroup.mem_top ⟨q, by simpa⟩)
  exact ⟨σ, z, by simp [Shape.u, z, e]⟩

theorem Hypothesis.exists_infinity (H : α.Hypothesis) (h : o.IsOver none) : ∃ (Z : Flow) (X : α.Extension Z) (z : X.β.Place) (B : z.Completion) (_ : Compositum C B) (Y : _)
    (w : z.D ≃ₜ* WeilReal), B.disc.Obeys Y ∧ Y.H = ⊥ ∧ Y.image (inertia _) = pin ∧ ∀ σ, (w σ).1.1 = Y.u σ := by
  obtain ⟨Z, X, κ, c, N, A, f, w, bad⟩ := H.infinity
  obtain ⟨z, B, Q, Y, y, bot⟩ := exists_compositum C h A f w bad
  obtain ⟨g, im, w, e⟩ := Q.weilReal y bot h
  exact ⟨Z, X, z, B, Q, _, w, y.conj g, by simp [bot], im, e⟩

theorem Extension.IsNumbers.isTower {E : α.Extension (.prod GalQ)} (f : E.IsNumbers) {κ D μ} (A : Arithmetic E.β κ) (s : Cone.Splits κ D μ) :
    Weil.IsTower (Flow.snd GalQ) D μ := by
  obtain ⟨S, ⟨𝓔, c, g⟩, i⟩ := A.crossing
  refine ⟨⟨mapsTo_univ .., fun _ a _ b => Prod.ext (a.trans b.symm), fun g _ => ⟨(1, g), rfl, rfl⟩⟩, 𝓔, κ, S, ⟨c, g, i, fun V o => ?_⟩, s⟩
  obtain ⟨U, le⟩ := IsTopologicalGroup.exist_openNormalSubgroup_sub_clopen_nhds_of_one ⟨V.isClosed_of_isOpen o, o⟩ V.one_mem
  have := QuotientGroup.discreteTopology U.isOpen'
  refine (Extension.Frobenius.ae (f := (QuotientGroup.mk' U.toSubgroup).comp (Flow.snd GalQ).1) (f _ U.isOpen') A).mono fun p k hp j l => ?_
  obtain ⟨θ, ⟨σ, fr, e⟩, k⟩ := k hp
  refine (k j l (Flow.snd GalQ ⁻¹' (QuotientGroup.mk ⁻¹' {x : GalQ ⧸ U.toSubgroup | ∃ σ, IsFrobenius p σ ∧ ↑(σ ^ j) = x}))
    (((isOpen_discrete _).preimage (QuotientGroup.continuous_mk (N := U.toSubgroup))).preimage (map_continuous _)).measurableSet fun g z q => ⟨_, fr.conj (Flow.snd GalQ g), ?_⟩).mono
      fun _ => .imp fun _ => .imp_right fun e => le (QuotientGroup.eq.1 e)
  replace q : (Flow.snd GalQ z : GalQ ⧸ U.toSubgroup) = ↑σ ^ j := e ▸ q
  simp [q]

variable {C} in
theorem Extension.IsNumbers.exists_product {E : α.Extension (.prod GalQ)} (f : E.IsNumbers) (T : Largest C) (l : Localisation E T.M) (h : o.IsOver p) :
    ∃ (w : T.M.G ≃ₜ* WeilGroup p × S3) (ι : _), (∀ σ, (w σ).2 = T.Y.rot σ) ∧ (∀ σ, WeilGroup.weilToQuaternion (w σ) = T.Y.u σ) ∧
      (∀ σ, Flow.snd GalQ (l.r σ) = PadicAbsoluteGaloisGroup.restrict ι (WeilGroup.gal (w σ).1)) ∧ (ENNReal.ofReal (Real.log p) • T.disc.crossing).map w = WeilGroup.measure p := by
  obtain ⟨κ, A⟩ := Integral.out E
  obtain ⟨D, μ, S, d, e⟩ := A.exists_splits (l.above.isOver.2 h) l.B
  obtain ⟨j, id⟩ : ∃ j : l.o.D ≃ₜ* D p, ∀ σ, (j σ).1 = σ := by rw [d]; exact ⟨.refl _, fun _ => rfl⟩
  obtain ⟨ι, w, usual, gal⟩ := (f.isTower A S).exists_usual l.B.disc j (fun σ => congrArg _ (id σ)) (by simp only [id]; exact e)
  obtain ⟨w', f, u, m⟩ := usual.exists_product (fun V n => by
    filter_upwards [eventually_nhdsWithin_iff.1 ((eventually_nhds_subtype_iff _ _ fun g => ∀ σ : T.M.G, σ * g * σ⁻¹ ∈ V).1 (T.M.covers.small n)),
      (Spot.cyclic (l.local h T.obeys).periods).isOpen_inertia.mem_nhds (one_mem _)] with g k m
    exact k (o.pos_injective (by simpa using m))) l.r l.surjective (l.crossing T.disc) T.obeys T.bot
  exact ⟨w', ι, by simp [f], u, fun σ => by rw [f, ← gal, id], m⟩

variable {C} in
theorem Hypothesis.theorems (H : α.Hypothesis) {X : α.Extension Z} (lie : GaussianFoundations.Lie.IsLie Z.ker) {z : X.β.Place} {B : z.Completion} (Q : Compositum C B) {Y}
    (y : B.disc.Obeys Y) (bot : Y.H = ⊥) : C.Theorems := by
  refine ⟨hasLie lie Q y bot, fun _ => H.theorem164, fun h => ⟨?_, C.coulomb h⟩, ⟨fun A => ?_, fun {M} top => ?_, fun h => ?_⟩, fun p h E f => ?_⟩
  · obtain ⟨Z, X, z, B, Q, Y, w, y, bot, im, e⟩ := H.exists_infinity C h
    exact ⟨Q.cover, Q.N, _, _, Q.j, Q.S, Q.disc, Y, w, (Q.isTop y bot h).1, (Q.isTop y bot h).2, Q.dense, Set.ext fun _ => Q.mem_consts, Q.equivariant,
      Q.disc.exists_disc_agrees.nonempty, Q.obeys y bot, bot, e, (Q.obeys y bot).configurations (Compositum.line h Q.cover) (im ▸ pin_ne_top) (Q.rigid y bot)⟩
  · exact Subalgebra.eq_bot_of_finrank_one (A.equiv.some.toLinearEquiv.finrank_eq.trans (Q.real y bot ▸ Subalgebra.finrank_bot))
  · refine ⟨Completed M.L, _, inferInstance, Completed.of _, Completed.dense _, fun A => Algebra.toSubmodule_eq_top.1 (Submodule.eq_top_of_finrank_eq ?_)⟩
    exact (A.equiv.some.trans ((Subalgebra.equivOfEq _ _ (Q.quaternionic y bot (Scaling.Covering.exists_tower (top Q.cover)).choose)).trans
      Subalgebra.topEquiv)).toLinearEquiv.finrank_eq
  · obtain ⟨Z, X, z, B, Q, Y, w, y, bot, im, -⟩ := H.exists_infinity C h
    obtain ⟨F, D, _, _, _, _, _, _, S, π, j, -, one, mem, -, iso, -⟩ := Q.complex y bot im
    obtain ⟨Δ, -⟩ := exists_obeys Q.cover
    refine ⟨Q.cover, Y.u, F, _, ‹_›, j, (Q.isTop y bot h).1, ⟨Δ, Y, Q.obeys_hat y bot Δ, bot, fun _ => rfl⟩, fun a => (mem a).trans (forall_congr' fun σ => ?_),
      fun A => ⟨A.equiv.some.trans iso.some⟩⟩
    rw [one, and_imp]; exact imp_congr_right fun z => by simp [Shape.u, z, mem_circle]
  obtain ⟨T⟩ := H.largest C (p := p) h
  have l := T.localisation E
  obtain ⟨w, ι, -, u, gal, m⟩ := f.exists_product T l h
  exact ⟨T.M, w, l.e, ι, T.top, ⟨_, _, T.obeys, T.bot, u⟩, l.base, fun σ => ⟨_, l.equivariant σ, gal σ⟩, _, m⟩

end QuaternionForms.Translations
