import Gln.GaussianModel.SteinbergForms.Canonical.LimitComparison.Limit
import Gln.GaussianModel.SteinbergForms.Canonical.LimitComparison.PositionSets
import Gln.GaussianModel.SteinbergForms.Canonical.LimitComparison.RealTranslates
import Gln.GaussianModel.SteinbergForms.Canonical.Separation.LimitFibre
import Gln.GaussianModel.SteinbergForms.Canonical.Forms.ChartHypotheses
import Gln.GaussianModel.SteinbergForms.Canonical.LimitFibre.FarFunctional.Main
import Gln.GaussianModel.SteinbergForms.Canonical.LimitFibre.Toric.SeparatingForms

noncomputable section
namespace SteinbergForms.Canonical.Approach
open GaussianFoundations GaussianFoundations.Galois Maass RankTwoForms ValuedField Filter Topology MeasureTheory Filling
open SteinbergRankThree (Bop)
variable [Datum] {O : SteinbergRankThree.Origin} [Sheaves O.L] [Places O.L] {C : TrueCover O} [C.Large] {E E' Fn : Lin} [Tensor E] [Complete E] [IsRich E] [Tensor E'] [Complete E']
  [Tensor Fn] [Complete Fn] {𝔰 : Scope C E} {Φ : Type} [Group Φ] [TopologicalSpace Φ] {𝓕 : Functions 𝔾c Φ E' Fn} {𝓜₀ : Model 𝔰} {𝓜 : 𝓕.Framed} {T : Legs.Tower C.N}
  {X : Base 𝓜₀ 𝓜 T} {𝒱 : Ultrafilter ℕ} [SteinbergRankThree.Datum] (A : Approach X 𝒱) {S : Set Position}

abbrev Side := ∀ i, (A.fibre i).Y.Pt → Bool

abbrev ratio : ℕ := SteinbergRankThree.Datum.ℓ ^ A.kind

theorem nearby {P} (h : Graph.Nearby A.kind (Cover.Points.leafLattice A.G.c.𝔭) @P) : ∀ᶠ i in 𝒱, P (A.fibre i).Y (A.M i) :=
  (A.big.eventually h).mono fun i h => h _ (A.fibre i).tubular.bumps (A.onCircle i)

theorem embeds : Graph.Embeds (Cover.Points.leafLattice A.G.c.𝔭) := .of Cover.Points.isLattice_leaf Cover.Points.faithful_leaf

structure Cuts (S : Set Position) (Z : A.Side) : Prop where
  null : Position.haar (frontier S) = 0
  stable : ∀ᶠ u in 𝓝 1, ∀ w, Types.place A.G.c (w * (1, u)) ∈ S ↔ Types.place A.G.c w ∈ S
  side : ∀ᶠ i in 𝒱, ∀ᶠ y in (A.fibre i).Y.gauss.mean.ae, A.pos i y ∉ frontier S ∧ (Z i y ↔ A.pos i y ∈ S)

theorem frontier_eq (S) : Types.place A.G.c ⁻¹' frontier S = frontier (Types.place A.G.c ⁻¹' S) :=
  (Types.isOpenQuotientMap_place _).isOpenMap.preimage_frontier_eq_frontier_preimage (Types.isOpenQuotientMap_place _).continuous S

theorem ae_notMem (null : Position.haar (frontier S) = 0) (h : ∀ᶠ u in 𝓝 1, ∀ w, Types.place A.G.c (w * (1, u)) ∈ S ↔ Types.place A.G.c w ∈ S) (k) :
    ∀ᵐ g, (g, k) ∉ frontier (Types.place A.G.c ⁻¹' S) := by
  rw [← frontier_eq]
  refine Position.ae_notMem A.G.c null (h.mono fun u e w m => ?_) k
  rw [← Set.mem_preimage, frontier_eq] at m ⊢
  exact ((Homeomorph.mulRight (1, u)).preimage_frontier _).ge ((congrArg frontier (Set.ext e)).ge m)

variable {A} {Z : A.Side}

theorem Cuts.of_labels {B} (e : Types.place A.G.c ⁻¹' S = B) (inv : Cover.Points.OfLabels (Cover.Points.leafLattice A.G.c.𝔭) {A.kind} (· ∈ B))
    (null : Cover.Points.haar A.G.c.𝔭 (frontier B) = 0) (h : ∀ i, ∀ᶠ y in (A.fibre i).Y.gauss.mean.ae, Z i y ↔ Cover.Points.label (A.fibre i).Y {A.kind} y ∈ B) : A.Cuts S Z := by
  subst e
  refine ⟨?_, mem_of_superset (Cover.Points.isOpen_level.mem_nhds (one_mem _)) fun u m w => by simpa using inv 1 (one_mem _) u m w, ?_⟩
  · rwa [← Types.map_haar A.G.c, Measure.map_apply (Types.isOpenQuotientMap_place _).continuous.measurable isClosed_frontier.measurableSet, frontier_eq]
  filter_upwards [A.nearby (Graph.nearby_at (A.fibre 0).tubular.big)] with i k
  have := (A.fibre i).tubular.prob_le Cover.Points.spreads (r := 0) (.inl rfl) inv.frontier isClosed_frontier
  simp only [Cover.Points.deep, Pi.zero_apply, ite_self] at this; erw [(A.fibre i).Y.toric.vertex_zero] at this
  filter_upwards [k (A.fibre i).tubular, h i, (Weight.ae_iff (A.fibre i).Y.gauss.mean (p := (Cover.Points.label (A.fibre i).Y {A.kind} · ∉ frontier (Types.place A.G.c ⁻¹' S)))).2
    ((Weight.prob_nonneg ..).antisymm' (by simpa [measureReal_def, null] using! this))] with y k h f
  exact ⟨fun m => f ((k inv.frontier).2 ((A.frontier_eq S).le m)), h.trans (k inv)⟩

theorem Cuts.separated (h : A.Cuts S Z) : ∀ᶠ i in 𝒱, (A.fibre i).Y.toric.Separated (Z i) A.ratio (A.M i / 20) := by
  filter_upwards [h.side, A.nearby (Graph.nearby_separated (A.fibre 0).tubular.big (h.stable.mono fun u e γ m w k => (e _).2 (by rwa [(Types.place_eq _).2 ⟨γ, m, rfl⟩]))
    (A.ae_notMem h.null h.stable) A.embeds)] with i side k using k _ (by rw [← frontier_eq]; exact side)

variable (A) in
structure Sees {α : Sort*} (f : Position → α) : Prop where
  level {u} : u ∈ Cover.Points.level n {A.kind} → ∀ w, f (Types.place A.G.c (w * (1, u))) = f (Types.place A.G.c w)
  twin {z w} : Cover.Points.Twin A.G.c.𝔭 z w → f (Types.place A.G.c (Cover.Points.flip z)) = f (Types.place A.G.c (Cover.Points.flip w))

def Depends (S : Set Position) (𝒞 : Set C(Position, ℂ)) : Prop := ∀ p q, (∀ f ∈ 𝒞, f p = f q) → (p ∈ S) = (q ∈ S)

theorem Depends.sees {𝒞} (h : Depends S 𝒞) {e : Position → Position} (k : ∀ f ∈ 𝒞, A.Sees (f <| e ·)) : A.Sees (e · ∈ S) :=
  ⟨fun m w => h _ _ fun f c => (k f c).level m w, fun t => h _ _ fun f c => (k f c).twin t⟩

theorem Sees.ofLabels {α : Type} {f : Position → α} (h : A.Sees f) : Cover.Points.OfLabels (Cover.Points.leafLattice A.G.c.𝔭) {A.kind} (f <| Types.place A.G.c ·) :=
  fun γ m _ l _ => (h.level l _).trans (congrArg f ((Types.place_eq _).2 ⟨γ, m, rfl⟩))

theorem haar_frontier : Cover.Points.haar A.G.c.𝔭 (frontier (Types.place A.G.c ⁻¹' S)) = Position.haar (frontier S) := by
  rw [← Types.map_haar A.G.c, Measure.map_apply (Types.isOpenQuotientMap_place _).continuous.measurable isClosed_frontier.measurableSet, frontier_eq]

open Classical in
theorem Sees.exists_cuts (h : A.Sees (· ∈ S)) (null : Position.haar (frontier S) = 0) : ∃ Z, A.Cuts S Z :=
  ⟨fun i y => Types.place A.G.c (Cover.Points.label (A.fibre i).Y {A.kind} y) ∈ S, .of_labels rfl h.ofLabels (haar_frontier.trans null) (by simp)⟩

theorem Sees.exists_joined {f : C(Position, ℂ)} (sees : A.Sees f) {p q} (ne : f p ≠ f q) {𝒞 : Set C(Position, ℂ)} (all : ∀ f ∈ 𝒞, A.Sees f)
    (move : ∀ h, ∃ k ∈ 𝒞, ∀ g, k (.of g) = f (.of (g * (realSplit D ∅ CM.place).sl h))) :
    ∃ S ∈ 𝓝 p, Position.haar (frontier S) = 0 ∧ Depends S 𝒞 ∧ ∃ E, ∃ κ > 0, ∀ {Z}, A.Cuts S Z → ∀ᶠ i in 𝒱, (A.fibre i).Y.Joined (Z i) E κ (A.M i) := by
  obtain ⟨K, compact, E, κ, pκ, H⟩ := Graph.joined_of_sparse A.kind (A.fibre 0).tubular.big A.embeds
  obtain ⟨s, ε, pε, far⟩ := exists_translates A.G.c sees.ofLabels ne compact
  choose k mem e using move
  obtain ⟨d, cont, zero, dep, sparse⟩ : ∃ d : Position → ℝ, Continuous d ∧ d p = 0 ∧ (∀ t, Depends {r | d r < t} 𝒞) ∧
      ∀ a b, d a < ε / 2 → d b < ε / 2 → ∀ h ∈ s, dist (k h a) (k h b) ≤ ε :=
    ⟨fun r => dist (fun h : s => k h r) fun h : s => k h p, by fun_prop, dist_self _, fun t a b h => by simp [h _ (mem _)], fun a b x y h m =>
      (dist_le_pi_dist (fun h : s => k h a) (fun h : s => k h b) ⟨h, m⟩).trans ((dist_triangle_right ..).trans ((add_le_add x.le y.le).trans (add_halves ε).le))⟩
  obtain ⟨t, null, pt, lt⟩ := ((Measure.countable_meas_level_set_pos (μ := Position.haar) cont.measurable).dense_compl ℝ).exists_between (show 0 < ε / 4 by positivity)
  replace null : Position.haar (frontier {r | d r < t}) = 0 := measure_mono_null (frontier_lt_subset_eq cont continuous_const) (by simpa using null)
  have st (t) : Graph.Stable (Cover.Points.leafLattice A.G.c.𝔭) (Graph.labels n A.kind) (Types.place A.G.c ⁻¹' {r | d r < t}) := fun γ a u b w =>
    (((dep t).sees (e := id) all).ofLabels γ a u b w).mpr
  have c := (Types.isOpenQuotientMap_place A.G.c).continuous
  have o (t) := (isOpen_lt cont (continuous_const (y := t))).preimage c
  have sub {a b} (l : a < b) : closure (Types.place A.G.c ⁻¹' {r | d r < a}) ⊆ Types.place A.G.c ⁻¹' {r | d r < b} :=
    (c.closure_preimage_subset _).trans (Set.preimage_mono ((closure_lt_subset_le cont continuous_const).trans fun _ => l.trans_le'))
  refine ⟨_, (isOpen_lt cont continuous_const).mem_nhds (zero.trans_lt pt), null, dep t, E, κ, pκ, fun h => ?_⟩
  replace H := H (B₁ := Types.place A.G.c ⁻¹' {r | d r < ε / 2}) (far.mono fun g far z a u m b => far z u m fun h m => by simpa only [Types.place, e] using sparse _ _ b a h m)
    (o (ε / 4)) (st _) (sub (by linarith)) (Graph.IsOpenNullBoundary.of (μ := volume) (o t) (st t) (A.ae_notMem null h.stable)) (st t) (sub lt)
  filter_upwards [h.side, A.nearby (Graph.nearby_at (A.fibre 0).tubular.big), A.nearby H] with i side same k
  exact k (A.fibre i).tubular _ ((side.and (same (A.fibre i).tubular)).mono fun y ⟨a, b⟩ z => (b (st t).ofLabels).2 (a.2.1 z))

variable (A) in
theorem exists_scale : ∃ (σ : Equiv.Perm (Fin 2)) (c : Width), c.Pos ∧ ∀ w, A.width w = fun k => c k * w (σ k) := (A.pulls 0).elim fun _ h => h.2.1.exists_scale

variable (A) in
def swap := A.exists_scale.choose

variable (A) in
def scale := A.exists_scale.choose_spec.choose

theorem scale_pos (k) : 0 < A.scale k := A.exists_scale.choose_spec.choose_spec.1 k

theorem width_eq (w k) : A.width w k = A.scale k * w (A.swap k) := congrFun (A.exists_scale.choose_spec.choose_spec.2 w) k

instance (i) : HasRationals (A.fibre i).P.V.K := let ⟨ρ, l⟩ := (HasRationals.of_adic (K := A.𝔊.K) (A.S.τ.outer A.𝒲)).out
  ⟨(A.fibre i).F.value.comp (RingHom.pi fun _ => ((Pi.constRingHom _ _).comp ρ).codRestrict _ fun x => Sheets.const_mem_holo (l x)), fun _ => Sheets.norm_limOp_le ..⟩

namespace Limit
variable (L : A.Limit) (s : Φ)

instance : HasRationals L.V.K := L.sequence.hasRationals

abbrev chart : Chart n := ⟨L.V.K, L.fibre.toFibre, fun k => A.scale k * (𝓕.scaling s).scale (A.swap k), A.swap, fun _ => mul_pos (scale_pos _) ((𝓕.scaling s).scale_pos _)⟩

theorem div_eq (w) : (L.chart s).div w = .std n (A.widths s w) :=
  congrArg (Filling.Divisor.std n) (funext fun _ => (mul_assoc ..).trans (width_eq (_ * w) _).symm)

abbrev side (Z : A.Side) := L.fibre.side (Z <| L.π ·)

theorem ae_side (h : A.Cuts S Z) : ∀ᶠ x in L.fibre.gauss.mean.ae, L.gauss.pos x ∉ frontier S → (L.side Z x ↔ L.gauss.pos x ∈ S) := by
  filter_upwards [L.fibre.ae_of (p := fun i y => (∀ᶠ y in (A.fibre (L.π i)).Y.gauss.mean.ae, Z _ y ↔ A.pos _ y ∈ S) → (Z _ y ↔ A.pos _ y ∈ S))
    fun _ => eventually_imp_distrib_left.2 id] with x k f
  have : ∀ᶠ q in 𝓝 (L.gauss.pos x), q ∈ S ↔ L.gauss.pos x ∈ S := by
    obtain m | m := (compl_frontier_eq_union_interior (s := S)).le f <;>
      exact mem_of_superset (mem_interior_iff_mem_nhds.1 m) fun _ _ => by have := interior_subset m; simp_all only [Set.mem_compl_iff, Set.mem_ofPred]
  simp only [side, Sequence.Limit.side, decide_eq_true_eq]
  refine (eventually_congr ?_).trans eventually_const
  filter_upwards [k, L.tendsto.eventually h.side, (L.tendsto_pos x).eventually this] with i k h e using (k (h.mono fun _ => And.right)).trans e

theorem mass_pos (h : A.Cuts S Z) {q} (m : S ∈ 𝓝 q) : 0 < L.fibre.gauss.mean.prob {x | L.side Z x} := by
  obtain ⟨f, out, one, mem⟩ := exists_continuous_zero_one_of_isClosed (isOpen_interior (s := S)).isClosed_compl (isClosed_singleton (x := q)) (by simpa [mem_interior_iff_mem_nhds])
  refine ((f.2.integral_pos_of_hasCompactSupport_nonneg_nonzero (x := q) (.of_compactSpace _) (mem · |>.1) (by simp [one rfl])).trans_eq (L.law f).symm).trans_le
    (Weight.mono_ae _ ((L.ae_side h).mono fun x k => ?_) (.of_mem fun _ => mem _))
  by_cases i : L.gauss.pos x ∈ interior S
  · simpa [(k (·.2 i)).2 (interior_subset i)] using (mem _).2
  exact (out i).trans_le (Set.indicator_nonneg (by simp) _)

variable (sep : ∀ i, (A.fibre (L.π i)).Y.toric.Separated (Z _) A.ratio (A.M (L.π i) / 20))
include sep

theorem exists_corner : ∃ w ≥ 0, ∃ f, (L.chart s).Separates (L.side Z) 1 w f ∧ Off L.fibre.sites (f true + f false) ∧ Canonical.Limit.Inverts L.fibre.toFibre w (f true + f false) := by
  have := L.c_pos
  obtain ⟨f, h, u, i⟩ := L.fibre.exists_corner (Z := (Z <| L.π ·)) (q := A.ratio) (𝒯 := fun i => (A.fibre (L.π i)).Y.toric) (c := (20 * L.c)⁻¹) (by positivity) L.fibre.countable le_rfl
    (fun i => by convert sep i using 1; field_simp) one_pos
  exact ⟨_, smul_nonneg (by positivity) (by simp [Pi.le_def]), f, ⟨(h · |>.1), (h · |>.2.2), u⟩, (h _).2.1.add (h _).2.1, i⟩

theorem meets (h : A.Cuts S Z) {q} (m : S ∈ 𝓝 q) (one : L.c = 1) {D κ} (p : 0 < κ) (j : ∀ i, (A.fibre (L.π i)).Y.Joined (Z _) D κ (A.M (L.π i))) : (L.chart s).Meets (L.side Z) := by
  refine ⟨L.exists_corner s sep, L.mass_pos h m, 1 * κ / 4, by positivity, fun e int z => L.fibre.joined_of (by simpa only [one, one_mul] using j) p ⟨one_pos, le_rfl⟩ int fun σ d =>
    (z.le.trans' (Weight.mono_ae _ ?_)).antisymm (L.fibre.gauss.length_nonneg ..)⟩
  filter_upwards [d, (Fibre.integral_iff.2 int).vanishes.ae] with x d l
  replace l : (e x).lattice ≤ ball 0 := by simpa [Fibre.height_standard] using l
  have k := Bop.deep_iff.1 (d.mul (Bop.deep_iff.2 l) (add_zero _).ge)
  split_ifs at d k ⊢ with c
  · rw [Pi.mul_apply, lenIn, len_of_le (inf_le_of_left_le k)]; exact len_nonneg ..
  have w : (e x).lattice ≲ ball 1 := l.trans_within (by within)
  rw [Pi.mul_apply, FilledFibreForms.lenIn_eq k, FilledFibreForms.lenIn_eq (l.trans (ball_le_ball (by simp))), Bop.lattice_mul]
  exact (len_mono_right _ (by simpa [Bop.lattice, ← act_twist] using (twist 1).mono (Bop.deep_iff.1 d)) (w.act _)).trans (len_act_le _ _ _ w)

end Limit
end SteinbergForms.Canonical.Approach
