import Gln.GaussianModel.RationalPoints.Construction.Peeling.Fibres
import Gln.GaussianModel.RationalPoints.Construction.Peeling.NearMaximisers

noncomputable section
namespace GaussianFoundations.Points.Construction.Peel
open Lin.Sub Filter Topology
variable {L : Lin} [World L] [Sheaves L] [Places L] {Z : Flow} {ι : Type} [Finite ι] {c : Curve L Z} {α : Type} [Lattice α] [OrderBot α] [RankLattice α]
  [c.Spectral] [c.spectrum.Growth] {𝔣 : Fibres ι c α} {s : Finset (Axis c)} {V U W W' : Vars c} {S : Set Site} {p q r : Spectator c} {T T' X Y : α} {w : Weights α} {t M : ℝ}
open Peel.Fibres

theorem _root_.GaussianFoundations.Points.Construction.Vars.IsUnion.le_of (u : V.IsUnion U W S) (a : V ≤ W') (b : U ≤ W') : W ≤ W' := fun F m => by
  rcases Finset.mem_union.1 (u.axes ▸ m) with m | m
  exacts [⟨(a m).1, (a m).2.trans (u.left m).2.symm⟩, ⟨(b m).1, (b m).2.trans (u.right m).2.symm⟩]

namespace Spectator

theorem _root_.GaussianFoundations.Points.Construction.Vars.IsUnion.notMem {F} (u : V.IsUnion U W S) (m : F ∈ U.axes) : F ∉ V.axes := fun n =>
  (sites_nonempty F).elim fun _ h => u.sub' (U.sites_subset m h) (u.sub (V.sites_subset n h))

variable (p) in
theorem sh_times {A Y : L.Sub ι} (u : V.IsUnion p.vars W p.sitesᶜ) (a : V.SubsheafClass A) (y : V.SubsheafClass Y) (o : On p.sitesᶜ A) (o' : On p.sitesᶜ Y) (l : Y ≤ A) (k : A ≤ V.amb.pow ι) :
    W.SubsheafClass (p.times A Y) ∧ p.times A Y ≤ W.amb.pow ι := by
  have := u.sh a o; have := u.sh y o'
  have := u.symm.sh p.sh_lo (by simpa using p.on_lo); have := u.symm.sh p.sh_hi (by simpa using p.on_hi)
  exact ⟨by unfold times; in_class, by grw [p.times_le l, u.amb, pow_inf, k, p.le_ambient_pow]⟩

variable (p V W) in
structure View (v : Axis c → c.spectrum.N) (D : Axis c → Z → ℝ) (lo hi : L.Sub Unit) (ν : ℝ) : Prop where
  lifts : W.Lifts v D
  left : V.Lifts v D
  eq : ∀ F ∈ V.axes, D F = V.lift v F
  ν_eq : W.ν D = V.ν D + ν
  subq : IsSubbundlePair lo hi
  on_lo : On p.sites lo
  on_hi : On p.sites hi
  rk_eq : rk hi - rk lo = p.ε
  ht_eq : ht lo - ht hi = -ν * p.ε
  slopes : SlopesLe 0 lo hi (-ν)
  ev_times {ι : Type} [Finite ι] {A Y : L.Sub ι} : V.SubsheafClass A → V.SubsheafClass Y → On p.sitesᶜ A → On p.sitesᶜ Y → W.ev D (p.times A Y) = V.ev D Y ⊓ hi.pow ι ⊔ V.ev D A ⊓ lo.pow ι

theorem Flat.exists_view {v φ} (f : p.Flat) (u : V.IsUnion p.vars W p.sitesᶜ) (e : ∀ F ∈ p.vars.axes, v F = φ) : ∃ D lo hi ν, p.View V W v D lo hi ν := by
  obtain ⟨D, d, eq⟩ : ∃ D, W.Lifts v D ∧ ∀ F ∈ V.axes, D F = V.lift v F := by
    refine ⟨fun F => if F ∈ V.axes then V.lift v F else W.lift v F, ?_, fun _ m => ite_eq_left m⟩
    constructor <;> intro F m <;> split_ifs with n
    exacts [(V.lifts v).1 n, (W.lifts v).1 m, (V.lifts v).2 n, (W.lifts v).2 m, (u.left n).2 ▸ (V.lifts v).3 n, (W.lifts v).3 m]
  have r : p.vars.Lifts (fun _ => φ) D := ⟨fun m => d.divisor (u.right m).1, fun m => (d.classOf (u.right m).1).trans (e _ m), fun m => (u.right m).2 ▸ d.lt (u.right m).1⟩
  obtain ⟨a, b, k⟩ := f φ
  have x := Vars.moving_of_subsheaf p.sh_lo; have y := Vars.moving_of_subsheaf p.sh_hi
  rw [r.deg_eq a.right a.le_ambient_pow, r.deg_eq a.left (a.le.trans a.le_ambient_pow)] at k
  refine ⟨D, _, _, p.vars.ν D, d, ⟨fun m => d.divisor (u.left m).1, fun m => d.classOf (u.left m).1, fun m => (u.left m).2 ▸ d.lt (u.left m).1⟩, eq,
    by rw [Vars.ν, u.axes, Finset.sum_union (Finset.disjoint_right.2 fun _ => u.notMem)]; rfl, r.isFiniteDegreeSubquotient_eval a, r.fits.on_ev x p.sub p.on_lo, r.fits.on_ev y p.sub p.on_hi,
    by rw [PartialRankEmbedding.rk_eq _ x, PartialRankEmbedding.rk_eq _ y, ε], by unfold ε; linarith, (slopesLe_iff (r.isFiniteDegreeSubquotient_eval a)).2 (by simpa [r.h0_eq a] using b.le), fun {ι _ A Y} h h' o o' => ?_⟩
  have ol : On p.sitesᶜᶜ p.lo := by simpa using p.on_lo
  have oh : On p.sitesᶜᶜ p.hi := by simpa using p.on_hi
  have := Vars.moving_of_subsheaf (u.sh h o); have := Vars.moving_of_subsheaf (u.sh h' o'); have := Vars.moving_of_subsheaf (u.symm.sh p.sh_lo ol); have := Vars.moving_of_subsheaf (u.symm.sh p.sh_hi oh)
  rw [times, (W.ev D).map_sup, (W.ev D).map_inf, (W.ev D).map_inf, (W.ev D).map_pow, (W.ev D).map_pow, u.ev d.fits (Vars.moving_of_subsheaf h) o, u.ev d.fits (Vars.moving_of_subsheaf h') o',
    u.symm.ev d.fits x ol, u.symm.ev d.fits y oh] <;> in_class

theorem Flat.alike {v φ} {A Y Y' : L.Sub ι} (f : p.Flat) (u : V.IsUnion p.vars W p.sitesᶜ) (e : ∀ F ∈ p.vars.axes, v F = φ) (y : V.IsFiniteDegreeSubquotient v Y Y') (a : V.IsFiniteDegreeSubquotient v Y' A)
    (o : On p.sitesᶜ Y) (o' : On p.sitesᶜ Y') (oA : On p.sitesᶜ A) : W.IsFiniteDegreeSubquotient v (p.times A Y) (p.times A Y') ∧
      W.deg v (p.times A Y') - W.deg v (p.times A Y) = p.ε * (V.deg v Y' - V.deg v Y) ∧ ∀ t, W.h0 v (p.times A Y) (p.times A Y') t ≤ p.ε * V.h0 v Y Y' t := by
  obtain ⟨D, lo, hi, ν, k⟩ := f.exists_view u e
  have E {Y : L.Sub ι} (y : V.Fin v Y) (o : On p.sitesᶜ Y) := k.ev_times (Vars.sh_of_fin a.right) (Vars.sh_of_fin y) oA o
  have F {Y : L.Sub ι} (y : V.IsFiniteDegreeSubquotient v Y A) (o : On p.sitesᶜ Y) : W.Fin v (p.times A Y) ∧ p.times A Y ≤ W.amb.pow ι := by
    have h := p.sh_times u (Vars.sh_of_fin y.right) (Vars.sh_of_fin y.left) oA o y.le y.le_ambient_pow
    refine ⟨(k.lifts.fin_iff h.1 h.2).2 ?_, h.2⟩
    have ⟨_, _, _⟩ := k.left.isFiniteDegreeSubquotient_eval y; have ⟨_, _, _⟩ := k.subq
    rw [E y.left o]; in_class
  have ya : V.IsFiniteDegreeSubquotient v Y A := ⟨y.left, a.right, y.le.trans a.le, a.le_ambient_pow⟩
  have sub : W.IsFiniteDegreeSubquotient v (p.times A Y) (p.times A Y') := ⟨(F ya o).1, (F a o').1, p.times_mono y.le, (F a o').2⟩
  have O {Y : L.Sub ι} (y : V.Fin v Y) (o : On p.sitesᶜ Y) := k.left.fits.on_ev (Vars.moving_of_subsheaf (Vars.sh_of_fin y)) u.sub o
  have I {Y Y' : L.Sub ι} (y : V.IsFiniteDegreeSubquotient v Y Y') o o' := (On.indep_compl (Class.prod _ k.on_lo k.on_hi) (Class.prod _ (O y.left o) (O y.right o'))).symm
  have G {Y : L.Sub ι} (y : V.IsFiniteDegreeSubquotient v Y A) (o : On p.sitesᶜ Y) : W.deg v (p.times A Y) - p.ε * V.deg v Y =
      W.ν D * rk A * rk p.lo - ht (V.ev D A ⊓ hi.pow ι) + p.ε * (ht (V.ev D A) + ν * rk A) := by
    have h := (adds_pow (k.left.isFiniteDegreeSubquotient_eval y) k.subq (I y o oA)).ht_eq
    rw [k.rk_eq, k.ht_eq, (V.ev D).rk_eq (Vars.moving_of_subsheaf (Vars.sh_of_fin y.left)), (V.ev D).rk_eq (Vars.moving_of_subsheaf (Vars.sh_of_fin y.right))] at h
    rw [k.lifts.deg_eq (F y o).1 (F y o).2, p.rk_times oA o y.le, E y.left o, k.left.deg_eq y.left (y.le.trans y.le_ambient_pow), k.ν_eq]; linarith
  refine ⟨sub, by linarith [G ya o, G a o'], fun t => ?_⟩
  have h := adds_layer (k.left.isFiniteDegreeSubquotient_eval y) k.subq (I y o o')
  have l := (h0_inf_le h.isSubbundlePair_tensor (k.left.isFiniteDegreeSubquotient_eval a).right (t + W.ν D)).trans (h.symm.h0_le k.slopes _)
  rw [sup_comm, sup_inf_assoc_of_le _ (inf_le_left.trans (k.left.isFiniteDegreeSubquotient_eval ya).le), sup_comm (lo.pow ι), sup_inf_assoc_of_le _ (inf_le_left.trans (k.left.isFiniteDegreeSubquotient_eval a).le),
    inf_comm (lo.pow ι), k.rk_eq] at l
  rw [k.lifts.h0_eq sub, E y.left o, E y.right o', k.left.h0_eq y]; convert l using 3; linarith [k.ν_eq]

theorem Flat.mul (f : p.Flat) (g : q.Flat) (d : Disjoint p.sites q.sites) : (p.mul q d).Flat := fun φ => by
  have o := On.compl p.on_hi d.symm
  obtain ⟨a, b, e⟩ := f φ
  obtain ⟨x, y, z⟩ := g.alike (Vars.isUnion (d.mono p.sub q.sub) (p.sub.trans d.subset_compl_right) (by simpa using q.sub)) (fun _ _ => rfl) a
    ⟨a.right, a.right, le_rfl, a.le_ambient_pow⟩ (On.compl p.on_lo d.symm) o o
  exact ⟨x, le_antisymm (by simpa [b] using z 0) (h0_nonneg ((Vars.lifts _ _).isFiniteDegreeSubquotient_eval x) _), by simpa [e, sub_eq_zero] using y⟩

theorem Flat.exists_copy (f : p.Flat) (g) :
    ∃ q : Spectator c, q.Flat ∧ p.vars.Copy q.vars g (·.copy g) ∧ q.sites = g '' p.sites ∧ q.lo = perm g p.lo ∧ q.hi = perm g p.hi := by
  obtain ⟨U, k⟩ := p.vars.exists_copy (g := g) (e := (·.copy g)) fun _ _ => .copy ..
  have l : perm g p.hi ≤ U.amb := k.amb ▸ (perm g).mono p.le_ambient_pow
  refine ⟨⟨U, _, _, _, p.countable.image g, k.sites ▸ Set.image_mono p.sub, by simpa [lt_iff_le_not_ge] using p.lt, On.image p.on_lo g, On.image p.on_hi g,
    k.sh_iff.2 p.sh_lo, k.sh_iff.2 p.sh_hi, l⟩, fun φ => ?_, k, rfl, rfl, rfl⟩
  obtain ⟨a, b, e⟩ := f φ
  have A := k.agree (ι := Unit) fun _ => φ
  have x := And.intro p.sh_lo (a.le.trans a.le_ambient_pow); have y := And.intro p.sh_hi a.le_ambient_pow
  exact ⟨⟨(A.fin x).2 a.left, (A.fin y).2 a.right, (perm g).mono a.le, by simpa⟩, (congrFun (A.h0 x y a) 0).trans b, (A.deg y a.right).trans (e.trans (A.deg x a.left).symm)⟩

end Spectator

namespace Direction
variable (R : Direction 𝔣 s)

theorem amb (V : Vars c) : (R.D V).C (𝔣.const (V.amb.pow ι)) := R.const (fun _ => Class.pow _ Vars.finite_ambient) le_rfl

variable (V S p W T) in
structure Over : Prop where
  flat : p.Flat
  disjoint : Disjoint S p.sites
  union : V.IsUnion p.vars W p.sitesᶜ
  mem : (R.D W).C T
  on : 𝔣.LiesOnSites₂ (S ∪ p.sites) T
  lo : 𝔣.times p (V.amb.pow ι) ⊥ ≤ T
  hi : T ≤ 𝔣.const (V.amb.pow ι ⊓ p.hi.pow ι)

variable (𝔣 V p T) in
def size : ℝ := (rk T - rk (𝔣.times p (V.amb.pow ι) ⊥)) / p.ε

variable (V w t p W T) in
def value : ℝ := ((R.D W).d T - (R.D W).d (𝔣.times p (V.amb.pow ι) ⊥)) / p.ε + t * size 𝔣 V p T + w.sum fun F => size 𝔣 V p (T ⊓ 𝔣.times p (V.amb.pow ι) F)

variable (𝔣 s V S w) in
structure Base : Prop where
  axes : s ⊆ V.axes
  countable : S.Countable
  sites : V.sites ⊆ S
  weights : w.WeightsInClass fun F => 𝔣.LiesOnSites₂ S F ∧ F ≤ 𝔣.const (V.amb.pow ι)

variable {R}

theorem Over.size_mem (h : R.Over V W S p T) : size 𝔣 V p T ∈ Set.Icc 0 (rk (𝔣.const (V.amb.pow ι))) := by
  have o := Class.pow (κ := ι) _ (On.mono V.on_sites_ambient h.union.sub)
  refine ⟨div_nonneg (sub_nonneg.2 (rk_mono h.lo)) p.pos.le, (div_le_iff₀' p.pos).2 ?_⟩
  grw [h.hi, ← times_self, rk_times o (all_const o) le_rfl, rk_times o on_bot bot_le, rk_bot]; linarith

theorem Over.top_mem (h : R.Over V W S p T) (l : s ⊆ V.axes) : (R.D W).C (𝔣.const (V.amb.pow ι ⊓ p.hi.pow ι)) ∧ (R.D W).C (𝔣.times p (V.amb.pow ι) ⊥) :=
  have o := Class.pow (κ := ι) _ (On.mono V.on_sites_ambient h.union.sub)
  ⟨times_self (𝔣 := 𝔣) ▸ (R.times l h.flat h.union o (all_const o) (R.amb V) (R.amb V) le_rfl).1, (R.times l h.flat h.union o on_bot (R.amb V) (Deg.bot _) bot_le).1⟩

namespace Base
variable (B : Base 𝔣 s V S w)
include B

theorem on_ambient_pow : On S (V.amb.pow ι) := Class.pow _ (On.mono V.on_sites_ambient B.sites)

theorem lift (h : R.Over V W S p T) (f : q.Flat) (d : Disjoint (S ∪ p.sites) q.sites) (u : W.IsUnion q.vars W' q.sitesᶜ) (flat : r.Flat)
    (union : V.IsUnion r.vars W' r.sitesᶜ) (sites : r.sites = p.sites ∪ q.sites) (ε : r.ε = p.ε * q.ε)
    (e : ∀ Y : L.Sub ι, On S Y → r.times (V.amb.pow ι) Y = q.times (V.amb.pow ι ⊓ p.hi.pow ι) (p.times (V.amb.pow ι) Y)) :
    let T' := 𝔣.times q (V.amb.pow ι ⊓ p.hi.pow ι) T
    R.Over V W' S r T' ∧ size 𝔣 V r T' = size 𝔣 V p T ∧ R.value V W' r T' w t = R.value V W p T w t := by
  have E {Y} (o : 𝔣.LiesOnSites₂ S Y) := ((𝔣.is Y).times r _).eq (((𝔣.is Y).times p _).times q _) (o.mono fun _ => e _)
  have oA : On (S ∪ p.sites) (V.amb.pow ι ⊓ p.hi.pow ι) := Class.inf _ (On.inl B.on_ambient_pow) (Class.pow _ (On.inr p.on_hi))
  have l := d.subset_compl_right
  have O {Y} (o : 𝔣.LiesOnSites₂ S Y) := on_mono (on_times (q := p) Set.subset_union_right (On.inl B.on_ambient_pow) (on_mono o Set.subset_union_left)) l
  have K {X} (o : 𝔣.LiesOnSites₂ q.sitesᶜ X) (le : X ≤ T) : size 𝔣 V r (𝔣.times q (V.amb.pow ι ⊓ p.hi.pow ι) X) = size 𝔣 V p X := by
    rw [size, E on_bot, rk_times (On.mono oA l) o (le.trans h.hi), rk_times (On.mono oA l) (O on_bot) (h.lo.trans h.hi), size, ε]
    field [p.pos.ne', q.pos.ne']
  have D {X} o := R.times (X := X) (B.axes.trans fun _ m => (h.union.left m).1) f u (On.mono oA l) o (h.top_mem B.axes).1
  have oT := on_mono h.on l
  refine ⟨⟨flat, sites ▸ h.disjoint.union_right (d.mono_left Set.subset_union_left), union, (D oT h.mem h.hi).1, ?_, E on_bot ▸ times_mono h.lo, ?_⟩, K oT le_rfl, ?_⟩
  · rw [sites, ← Set.union_assoc]; exact on_times Set.subset_union_right (On.inl oA) (on_mono h.on Set.subset_union_left)
  · rw [← times_self (q := r), E (all_const B.on_ambient_pow), times_self (q := p)]; exact times_mono h.hi
  unfold value; rw [K oT le_rfl]; congr 1
  · rw [(D oT h.mem h.hi).2, E on_bot, (D (O on_bot) (h.top_mem B.axes).2 (h.lo.trans h.hi)).2, ε]; field [p.pos.ne', q.pos.ne']
  · exact B.weights.sum_eq fun F m => by
      rw [E m.1, ← times_inf oT (O m.1) h.hi ((times_mono m.2).trans times_self.le), K (on_inf oT (O m.1)) inf_le_left]

theorem pair {W' T'} (h : R.Over V W S p T) (k : R.Over V W' S q T') (d : Disjoint p.sites q.sites) : ∃ r U X Y, R.Over V U S r X ∧ R.Over V U S r Y ∧
    R.value V W p T w t + R.value V W' q T' w t ≤ R.value V U r X w t + R.value V U r Y w t ∧
      dist (𝔣.times q (V.amb.pow ι ⊓ p.hi.pow ι) T) (𝔣.times p (V.amb.pow ι ⊓ q.hi.pow ι) T') = p.ε * q.ε * (2 * size 𝔣 V r X - size 𝔣 V p T - size 𝔣 V q T') := by
  let r := p.mul q d
  have e := (h.disjoint.union_right k.disjoint).mono_left B.sites
  obtain ⟨U, u⟩ : ∃ U, V.IsUnion r.vars U r.sitesᶜ := ⟨_, Vars.isUnion (e.mono_right r.sub) e.subset_compl_right (by simpa using r.sub)⟩
  have a : p.vars ≤ U := (Vars.le_union_left (d.mono p.sub q.sub)).trans u.right
  have b : q.vars ≤ U := (Vars.le_union_right (d.mono p.sub q.sub)).trans u.right
  have ax : U.axes = V.axes ∪ (p.vars.axes ∪ q.vars.axes) := u.axes
  have H {p q : Spectator c} {W} (h : V.IsUnion p.vars W p.sitesᶜ) (k : V.sites ⊆ q.sitesᶜ) (d : Disjoint p.sites q.sites) (a : p.vars ≤ U) (b : q.vars ≤ U)
      (ax : U.axes = V.axes ∪ (p.vars.axes ∪ q.vars.axes)) : W.IsUnion q.vars U q.sitesᶜ :=
    ⟨h.le_of u.left a, b, by rw [ax, h.axes, Finset.union_assoc], Set.iUnion₂_subset fun F m => (Finset.mem_union.1 (h.axes ▸ m)).elim
      (fun m => (V.sites_subset m).trans k) fun m => (p.vars.sites_subset m).trans (p.sub.trans d.subset_compl_right), by simpa using q.sub⟩
  have op {Y : L.Sub ι} (o : On S Y) := On.compl o h.disjoint.symm
  have oq {Y : L.Sub ι} (o : On S Y) := On.compl o k.disjoint.symm
  have m (Y) o := Spectator.mul_times (Y := Y) d (op B.on_ambient_pow) (oq B.on_ambient_pow) (oq o)
  obtain ⟨x, x₁, x₂⟩ := B.lift (t := t) h k.flat (k.disjoint.union_left d) (H h.union k.union.sub d a b ax) (h.flat.mul k.flat d) u rfl (Spectator.mul_ε d) m
  obtain ⟨y, y₁, y₂⟩ := B.lift (t := t) k h.flat (h.disjoint.union_left d.symm) (H k.union h.union.sub d.symm b a (Finset.union_comm p.vars.axes _ ▸ ax))
    (h.flat.mul k.flat d) u (Set.union_comm ..) ((Spectator.mul_ε d).trans (mul_comm ..))
    fun Y o => (m Y o).trans (Spectator.times_comm d (op B.on_ambient_pow) (oq B.on_ambient_pow) (op o) (oq o))
  rw [← x₁, ← x₂, ← y₁, ← y₂, ← Spectator.mul_ε d]
  generalize 𝔣.times q _ T = X at x; generalize 𝔣.times p _ T' = Y at y; generalize p.mul q d = r at x y
  have z := r.pos
  refine ⟨r, U, X ⊔ Y, X ⊓ Y, ⟨x.1, x.2, x.3, Deg.sup _ x.mem y.mem, on_sup x.on y.on, le_sup_of_le_left x.lo, sup_le x.hi y.hi⟩,
    ⟨x.1, x.2, x.3, Deg.inf _ x.mem y.mem, on_inf x.on y.on, le_inf x.lo y.lo, inf_le_left.trans x.hi⟩, ?_, ?_⟩
  · have := Weights.sum_le (w := w) (f := fun F => size 𝔣 V r (X ⊓ 𝔣.times r (V.amb.pow ι) F) + size 𝔣 V r (Y ⊓ 𝔣.times r (V.amb.pow ι) F))
      (g := fun F => size 𝔣 V r ((X ⊔ Y) ⊓ 𝔣.times r (V.amb.pow ι) F) + size 𝔣 V r (X ⊓ Y ⊓ 𝔣.times r (V.amb.pow ι) F)) fun F => by
        unfold size; linear_combination r.ε⁻¹ * rk_inf_super X Y (𝔣.times r (V.amb.pow ι) F)
    simp only [Weights.sum_add, value, size] at this ⊢
    linear_combination this + r.ε⁻¹ * (R.D U).super x.mem y.mem - t / r.ε * rk_sup_add_inf X Y
  · simp only [size, dist_eq_two_mul_excess, exc]; field

theorem move (h : R.Over V W S p T) {g : Equiv.Perm Site} (fix : ∀ s ∈ S, g s = s) : ∃ q U X, R.Over V U S q X ∧ q.sites = g '' p.sites ∧
    size 𝔣 V q X = size 𝔣 V p T ∧ R.value V U q X w t = R.value V W p T w t := by
  obtain ⟨q, f, k, sites, lo, hi⟩ := h.flat.exists_copy g
  have d : Disjoint S q.sites := sites ▸ Site.image_of_fix fix ▸ (Set.disjoint_image_iff g.injective).2 h.disjoint
  have e := d.mono_left B.sites
  obtain ⟨U, u⟩ : ∃ U, V.IsUnion q.vars U q.sitesᶜ := ⟨_, Vars.isUnion (e.mono_right q.sub) e.subset_compl_right (by simpa using q.sub)⟩
  have m {F} (m : F ∈ p.vars.axes) : F.copy g ∈ q.vars.axes := k.axes ▸ Finset.mem_image_of_mem _ m
  have C {X} := R.copy (V := W) (W := U) (g := g) (e := fun F => if F ∈ V.axes then F else F.copy g) (X := X)
    ⟨by rw [u.axes, h.union.axes, Finset.image_union, k.axes]; congr 1
        · exact Finset.image_id.symm.trans (Finset.image_congr fun F m => (ite_eq_left m).symm)
        · exact Finset.image_congr fun F m => (ite_eq_right (h.union.notMem m)).symm,
      fun {F} _ => by split; exacts [.self fun s m => fix s (B.sites (V.sites_subset ‹_› m)), .copy ..],
      fun {F} n => by
        rcases Finset.mem_union.1 (h.union.axes ▸ n) with n | n
        · rw [ite_eq_left n, (u.left n).2, (h.union.left n).2]
        · rw [ite_eq_right (h.union.notMem n), (u.right (m n)).2, (h.union.right n).2, k.w_eq n]⟩
    fun F n => (Finset.mem_union.1 (h.union.axes ▸ n)).imp (ite_eq_left ·) fun n => by
      rw [ite_eq_right (h.union.notMem n)]; exact ⟨mt (B.axes ·) (h.union.notMem n), mt (B.axes ·) (u.notMem (m n))⟩
  have E {Y} (o : 𝔣.LiesOnSites₂ S Y) : 𝔣.times q (V.amb.pow ι) Y = 𝔣.copy g (𝔣.times p (V.amb.pow ι) Y) :=
    ((𝔣.is Y).times q _).eq (((𝔣.is Y).times p _).copy g) <| o.mono fun _ o => by
      simp only [Spectator.times, Hom.map_sup, Hom.map_inf, On.fixed o fix, On.fixed B.on_ambient_pow fix]; simp [lo, hi]
  have ε : q.ε = p.ε := by simp [Spectator.ε, lo, hi]
  have K (X) : size 𝔣 V q (𝔣.copy g X) = size 𝔣 V p X := by simp only [size, E on_bot, rk_copy, ε]
  refine ⟨q, U, _, ⟨f, d, u, (C h.mem).1, sites ▸ ((𝔣.is T).copy g).all (h.on.mono fun _ o => On.copy o fix), E on_bot ▸ copy_mono g h.lo, ?_⟩, sites, K T, ?_⟩
  · rw [← times_self, E (all_const B.on_ambient_pow), times_self]; exact copy_mono g h.hi
  · rw [value, K, (C h.mem).2, E on_bot, (C (h.top_mem B.axes).2).2, ε, B.weights.sum_eq fun F m => by rw [E m.1, ← copy_inf, K]]; rfl

theorem freeze {W' T' A η} (h : R.Over V W S p T) (k : R.Over V W' S q T') (d : Disjoint p.sites q.sites) (a : A.Countable) (e : Disjoint A S)
    (l : dist (𝔣.times q (V.amb.pow ι ⊓ p.hi.pow ι) T) (𝔣.times p (V.amb.pow ι ⊓ q.hi.pow ι) T') < p.ε * η) :
    ∃ X, 𝔣.IsAmbientSubsheaf V X ∧ 𝔣.LiesOnSites₂ Aᶜ X ∧ dist (𝔣.times q (V.amb.pow ι) X) T' < η := by
  obtain ⟨g, C, off⟩ := exists_copies ℕ (B.countable.union q.countable) p.countable a (h.disjoint.union_left d.symm)
  have I (N r) (l : r < N) : ∃ X, 𝔣.HasGeneralFibres X fun x => sorted (fun i => perm (g i) (𝔣.fib T x)) N (r + 1) := by
    convert sorted_induction' (X := fun i x => perm (g i) (𝔣.fib T x)) (fun A => ∃ X, 𝔣.HasGeneralFibres X A) (fun ⟨_, a⟩ ⟨_, b⟩ => ⟨_, a.sup b⟩)
      (fun ⟨_, a⟩ ⟨_, b⟩ => ⟨_, a.inf b⟩) (fun i _ => ⟨_, (𝔣.is T).copy _⟩) r.succ_pos l with _ x
    exact (map_sorted (fun A : _ → L.Sub ι => A x) rfl rfl (fun _ _ => rfl) (fun _ _ => rfl) (fun i x => perm (g i) (𝔣.fib T x)) ..).symm
  choose! X I using I
  obtain ⟨N, r, n, l⟩ : ∃ N r, r < N ∧ dist (𝔣.times q (V.amb.pow ι) (X N r)) T' < η := 𝔣.general <| by
    filter_upwards [h.on, k.on, le_const.1 h.hi, le_const.1 k.hi, (𝔣.is_bot.times q _).of_le (𝔣.is T') k.lo,
      ((𝔣.is T).times q (V.amb.pow ι ⊓ p.hi.pow ι)).dist ((𝔣.is T').times p (V.amb.pow ι ⊓ q.hi.pow ι)),
      eventually_countable_forall.2 fun N => eventually_countable_forall.2 fun r => eventually_imp_distrib_left.2 fun l => ((I N r l).times q (V.amb.pow ι)).dist (𝔣.is T')]
      with x o o' hi hi' lo e E
    obtain ⟨N, r, n, l⟩ := Spectator.freeze C k.disjoint B.on_ambient_pow o (hi.trans inf_le_left) o' lo hi' (e ▸ l)
    exact ⟨N, r, n, (E N r n).trans_lt l⟩
  have fix (i s) (m : s ∈ S) := C.fix i s (.inl m)
  refine ⟨_, (I N r n).all ?_, (I N r n).all (h.on.mono fun _ o => Class.sorted _ fun i _ => On.compl (On.copy o (fix i)) (e.union_right (off i))), l⟩
  filter_upwards [R.sh h.mem, le_const.1 h.hi] with x m l
  exact ⟨Class.sorted _ fun i _ => (Vars.copy_self fun s m => fix i s (B.sites m)).sh_iff.2 (Vars.subsheafClass_freeze h.union.left m.1),
    sorted_le (fun i _ => ((perm _).mono (l.trans inf_le_left)).trans (On.fixed B.on_ambient_pow (fix i)).le) r.succ_pos⟩

theorem dist_lift (h : R.Over V W S p T) (d : Disjoint (S ∪ p.sites) q.sites) (x : 𝔣.IsAmbientSubsheaf V X) (o : 𝔣.LiesOnSites₂ q.sitesᶜ X) :
    dist (𝔣.times q (V.amb.pow ι ⊓ p.hi.pow ι) (𝔣.times p (V.amb.pow ι) X)) (𝔣.times q (V.amb.pow ι ⊓ p.hi.pow ι) T) = q.ε * dist (𝔣.times p (V.amb.pow ι) X) T :=
  have ⟨a, b⟩ := Set.union_subset_iff.1 d.subset_compl_right
  dist_times (Class.inf _ (On.mono B.on_ambient_pow a) (Class.pow _ (On.mono p.on_hi b))) (on_times b (On.mono B.on_ambient_pow a) o) (on_mono h.on d.subset_compl_right)
    ((times_mono (le_ambient_pow x)).trans times_self.le) h.hi

theorem abs_size_le (h : R.Over V W S p T) (o : 𝔣.LiesOnSites₂ p.sitesᶜ X) (l : X ≤ 𝔣.const (V.amb.pow ι)) (Y) :
    |size 𝔣 V p Y - rk X| ≤ dist (𝔣.times p (V.amb.pow ι) X) Y / p.ε := by
  have a := On.compl B.on_ambient_pow h.disjoint.symm
  have z := p.pos
  grw [dist_comm, ← abs_rk_sub_le, ← abs_of_pos z, ← abs_div, size, rk_times a o l, rk_times a on_bot bot_le, rk_bot]
  exact (congrArg _ (by field)).le

theorem near (x : 𝔣.IsAmbientSubsheaf V X) (l : (R.D V).C X → (R.D V).d X + t * rk X + w.sum (fun F => rk (X ⊓ F)) < M) :
    ∃ K ≥ 0, ∀ {p W T}, R.Over V W S p T → 𝔣.LiesOnSites₂ p.sitesᶜ X → R.value V W p T w t ≤ M + K * (dist (𝔣.times p (V.amb.pow ι) X) T / p.ε) := by
  obtain ⟨K, k⟩ := R.near (t := M - t * rk X - w.sum fun F => rk (X ⊓ F)) B.axes x fun m => by linarith [l m]
  refine ⟨|K| + |t| + w.total, by positivity [w.total_nonneg], fun {p W T} h o => ?_⟩
  have z := p.pos
  have a := k h.flat h.union o h.mem h.lo h.hi
  grw [le_abs_self K, dist_comm] at a
  have b := (le_abs_self _).trans ((abs_mul ..).trans_le (mul_le_mul_of_nonneg_left (B.abs_size_le h o (le_ambient_pow x) T) (abs_nonneg t)))
  have c := B.weights.sum_le (f := fun F => size 𝔣 V p (T ⊓ 𝔣.times p (V.amb.pow ι) F) - rk (X ⊓ F)) (g := fun _ => dist (𝔣.times p (V.amb.pow ι) X) T / p.ε) fun F m => by
    have f := on_mono m.1 h.disjoint.subset_compl_right
    grw [le_abs_self (_ - _), B.abs_size_le h (on_inf o f) (inf_le_right.trans m.2), times_inf o f (le_ambient_pow x) m.2, dist_inf_inf, dist_self, add_zero]
  rw [Weights.sum_sub, Weights.sum_const] at c
  unfold value; linear_combination p.ε⁻¹ * a + b + c + (M - t * rk X - w.sum fun F => rk (X ⊓ F)) * mul_inv_cancel₀ z.ne'

theorem value_le [CompleteSpace α] (H : ∀ X, (R.D V).C X → (R.D V).d X + t * rk X + w.sum (fun F => rk (X ⊓ F)) ≤ M) (h : R.Over V W S p T) :
    R.value V W p T w t ≤ M := by
  let τ := {x : Spectator c × Vars c × α // R.Over V x.2.1 S x.1 x.2.2}
  have : Nonempty τ := ⟨⟨(p, W, T), h⟩⟩
  obtain ⟨K, n, k⟩ := B.near (R := R) (t := t) (R.sh (Deg.bot _)) fun _ => lt_add_one _
  obtain ⟨m, x, le, lim, gap⟩ := exists_extreme (f := fun x : τ => R.value V x.1.2.1 x.1.1 x.1.2.2 w t)
    (fun x => (k x.2 on_bot).trans (add_le_add_right (mul_le_mul_of_nonneg_left ((congrArg (· / _) (dist_of_le x.2.lo)).trans_le x.2.size_mem.2) n) _)) (·.2.size_mem.1) (·.2.size_mem.2)
  refine (le ⟨(p, W, T), h⟩).trans ?_
  clear h k n K
  obtain ⟨g, C, -⟩ := exists_copies ℕ B.countable (Set.countable_iUnion fun n => (x n).1.1.countable) B.countable (Set.disjoint_iUnion_right.2 fun n => (x n).2.disjoint)
  choose p W T h sites size val using fun n => B.move (t := t) (x n).2 (C.fix n)
  simp only [← size, ← val] at lim gap
  have d {i j} (n : i ≠ j) : Disjoint (p i).sites (p j).sites := by
    rw [sites, sites]; exact (C.pairwise n).mono (Set.image_mono (Set.subset_iUnion_of_subset i le_rfl)) (Set.image_mono (Set.subset_iUnion_of_subset j le_rfl))
  let far (i X) := dist (𝔣.times (p i) (V.amb.pow ι) X) (T i) / (p i).ε
  let Good (X) := 𝔣.IsAmbientSubsheaf V X ∧ ∀ i, 𝔣.LiesOnSites₂ (p i).sitesᶜ X
  have oA (i) := On.compl B.on_ambient_pow (h i).disjoint.symm
  have N {δ : ℝ} (z : 0 < δ) : ∃ X, Good X ∧ ∀ᶠ i in atTop, far i X ≤ δ := by
    obtain ⟨η, -, e⟩ := gap (δ / 5) (by positivity)
    obtain ⟨n, e⟩ := eventually_atTop.1 e
    have G {i} (l : n < i) : dist (𝔣.times (p n) (V.amb.pow ι ⊓ (p i).hi.pow ι) (T i)) (𝔣.times (p i) (V.amb.pow ι ⊓ (p n).hi.pow ι) (T n)) < (p i).ε * ((p n).ε * (δ / 2)) := by
      obtain ⟨r, U, X, Y, a, b, v, E⟩ := B.pair (t := t) (h i) (h n) (d l.ne')
      have v : m - 2 * η ≤ R.value V U r X w t := by linarith [le ⟨(r, U, Y), b⟩, (e i l.le).1, (e n le_rfl).1]
      rw [E, ← mul_assoc]
      exact mul_lt_mul_of_pos_left (by linarith [(e i l.le).2 ⟨(r, U, X), a⟩ v, (e n le_rfl).2 ⟨(r, U, X), a⟩ v]) (mul_pos (p i).pos (p n).pos)
    obtain ⟨X, sh, o, l⟩ := B.freeze (h _) (h n) (d n.succ_ne_self) (Set.countable_iUnion fun i => (p i).countable)
      (Set.disjoint_iUnion_left.2 fun i => (h i).disjoint.symm) (G n.lt_succ_self)
    replace o (i) : 𝔣.LiesOnSites₂ (p i).sitesᶜ X := on_mono o (Set.compl_subset_compl.2 (Set.subset_iUnion_of_subset i le_rfl))
    refine ⟨X, ⟨sh, o⟩, (eventually_gt_atTop n).mono fun i k => (div_le_iff₀ (p i).pos).2 (le_of_mul_le_mul_left ?_ (p n).pos)⟩
    rw [← B.dist_lift (h i) ((h n).disjoint.union_left (d k.ne')) sh (o n), (((𝔣.is X).times _ _).times _ _).eq (((𝔣.is X).times _ _).times _ _)
      (((o i).and (o n)).mono fun _ o => Spectator.times_comm (d k.ne') (oA i) (oA n) o.1 o.2)]
    grw [dist_triangle_right _ _ (𝔣.times (p i) (V.amb.pow ι ⊓ (p n).hi.pow ι) (T n)), B.dist_lift (h n) ((h i).disjoint.union_left (d k.ne)) sh (o i)]
    linarith [G k, mul_lt_mul_of_pos_left l (p i).pos]
  obtain ⟨u, anti, z, zero⟩ := exists_seq_strictAnti_tendsto (0 : ℝ)
  choose X good F using fun n => N (z n)
  have D {X Y} (x : Good X) (y : Good Y) (i) : dist X Y = dist (𝔣.times (p i) (V.amb.pow ι) X) (𝔣.times (p i) (V.amb.pow ι) Y) / (p i).ε := by
    rw [dist_times (oA i) (x.2 i) (y.2 i) (le_ambient_pow x.1) (le_ambient_pow y.1), mul_div_cancel_left₀ _ (p i).pos.ne']
  obtain ⟨Y, y⟩ := cauchySeq_tendsto_of_complete <| cauchySeq_of_le_tendsto_0' (s := X) (fun n => u n + u n) (fun a b l => by
    obtain ⟨i, x, y⟩ := ((F a).and (F b)).exists
    have := (p i).pos
    grw [D (good a) (good b) i, dist_triangle_right _ _ (T i), add_div]; exact add_le_add x (y.trans (anti.antitone l))) (by simpa using zero.add zero)
  have G : Good Y := ⟨isClosed_sh.mem_of_tendsto y (.of_forall fun n => (good n).1), fun i => (isClosed_all (On.closed _ ι)).mem_of_tendsto y (.of_forall fun n => (good n).2 i)⟩
  refine le_of_forall_gt_imp_ge_of_dense fun M' l => ?_
  obtain ⟨K, k0, k⟩ := B.near G.1 fun c => (H Y c).trans_lt l
  refine ge_of_tendsto' (by simpa using (((tendsto_iff_dist_tendsto_zero.1 y).add zero).const_mul K).const_add M') fun n => le_of_tendsto lim ((F n).mono fun i f => ?_)
  have := (p i).pos
  grw [k (h i) (G.2 i), ← f, D (good n) G i, ← add_div, dist_triangle_left _ (T i) (𝔣.times (p i) (V.amb.pow ι) (X n))]

end Base
end Direction
end GaussianFoundations.Points.Construction.Peel
