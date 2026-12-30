import Gln.GaussianModel.SteinbergForms.Crossing.Fibres.WidthPullback
import Gln.GaussianModel.SteinbergForms.Crossing.Fibres.CentralTranslates
import Gln.GaussianModel.SteinbergForms.FilledFibre.AnnulusComparison.AnnulusPartition
import Gln.GaussianModel.SteinbergForms.FilledFibre.AnnulusComparison.Circles
import Gln.GaussianModel.SteinbergForms.FilledFibre.AnnulusChow.Theta.GeneralGroundField
import Gln.GaussianModel.SteinbergForms.FilledFibre.AnnulusChow.BaseFunctions.Main

noncomputable section
namespace SteinbergForms.Crossing.Fibres
open GaussianFoundations GaussianFoundations.Galois Maass RankTwoForms Filter Topology SteinbergForms.Filling SteinbergForms.Filling.Stokes SteinbergForms.Base Set
open SteinbergRankThree.Datum (ℓ)
open Filling.FilledFibreOverMultiple (Leaves General)
open Cover.Points (Pos leafLattice)
variable [SteinbergRankThree.Datum]

section
variable {K : Lin} [Tensor K] [ValuedField K] {𝒦 : Ultrafilter ℕ} {P P' : Sheets.Power K 𝒦} (F : Sheets.Fibre P) {out : P'.J → P.J} (t : ∀ k, Tendsto out (P'.inner k) (P.inner k))

def finer : Sheets.Fibre P' := ⟨fun i => F.pt (i.1, out i.2), fun _ => F.small _, F.spread.imp fun _ => .imp_right fun h k x => t k (h k x)⟩

theorem off_finer (h : Local.Off (range F.pt) Leaf.Roots.up) : Local.Off (range (finer F t).pt) Leaf.Roots.up :=
  ⟨h.1.imp fun _ => .imp_right fun h => forall_mem_range.2 fun _ => h _ ⟨_, rfl⟩, h.2.imp fun _ => .imp_right fun h => forall_mem_range.2 fun _ => h _ ⟨_, rfl⟩⟩

theorem onCircle_finer {M} (h : F.OnCircle M) : (finer F t).OnCircle M := ⟨fun _ => h.near _, fun k x => t k (h.spread k x)⟩

include F in
theorem hasRationals {σ : Scale} [SteinbergRankThree.AdicField σ K] : HasRationals P.V.K := let ⟨ρ, l⟩ := (HasRationals.of_adic (K := K) σ).out
  ⟨F.value.comp (RingHom.pi fun _ => ((Pi.constRingHom _ _).comp ρ).codRestrict _ fun x => Sheets.const_mem_holo (l x)), fun _ => Sheets.norm_limOp_le ..⟩

end

variable [Datum] {O : SteinbergRankThree.Origin} [Sheaves O.L] [Places O.L] {C : TrueCover O} [C.Large] {E E' Fn : Lin} [Tensor E] [Complete E] [IsRich E] [Tensor E']
  [Complete E'] [IsRich E'] [Tensor Fn] [Complete Fn] [IsRich Fn] {𝔰 : Scope C E} {Φ : Type} [Group Φ] [TopologicalSpace Φ] {𝓕 : Functions 𝔾c Φ E' Fn} {𝓜₀ : Model 𝔰}
  {𝓜 : 𝓕.Framed} {T : SteinbergForms.Legs.Tower C.N} (X : Canonical.Base 𝓜₀ 𝓜 T) {q : Quot C} {S : O.Stretch} {𝒲 : Ultrafilter ℕ} {𝔊 : GroundField S 𝒲} {G : AtPrime T q 𝔊}
  {γ : C.Z} {z : (Full D)ˣ} {j : ℕ} {U : Set Site}

variable (𝔰 G U) in
structure Harbour where
  ready : G.Ready 𝔰
  𝔪 : 𝔰.Marks
  general : General G.c 𝔪 𝔊.const.toSitedFieldEmbedding
  good : G.Good 𝔪
  big : (10 * n) ^ 6 ≤ ℓ
  Λ : Leaves G.c.𝔭 𝔊.K
  shared : Shared Λ.setting
  off : Disjoint U (Λ.setting.sites ∪ shared.room 4)

variable (T q S 𝒲) in
theorem eventually_harbour (h : 𝔰.Small) (𝔪 : 𝔰.Marks) (big : (10 * n) ^ 6 ≤ ℓ) (c : U.Countable) :
    ∀ᶠ 𝔊 in generalGround S 𝒲, ∀ G : AtPrime T q 𝔊, Nonempty (Harbour 𝔰 G U) := by
  filter_upwards [AtPrime.eventually_ready T q S 𝒲 h, FilledFibreOverMultiple.eventually_general 𝔪 T q S 𝒲, AtPrime.eventually_good (T := T) (q := q) (S := S) (𝒲 := 𝒲) 𝔪] with 𝔊 r g good G
  have Λ : Leaves G.c.𝔭 𝔊.K := Classical.ofNonempty
  obtain ⟨L, a, b, d⟩ := exists_setting_off Λ.L c
  let Λ' : Leaves G.c.𝔭 𝔊.K := ⟨L, a.trans Λ.toG, b.trans Λ.toSL⟩
  obtain ⟨s, e⟩ := exists_shared_off (L := Λ'.setting) c d
  exact ⟨r G, 𝔪, g G, good G, big, Λ', s, .union_right d e⟩

variable {H : Harbour 𝔰 G U}

variable (H j) in
structure Plot where
  {P : Sheets.Power 𝔊.K (hyperfilter ℕ)}
  F : Sheets.Fibre P
  off : Local.Off (range F.pt) Leaf.Roots.up
  regular : ∃ π : ℕ × P.J → Finset (Option (Canonical.Types.Big T.K)), Tendsto π (uiter (hyperfilter ℕ) P.inner) atTop
  rim : Leaf.Rim
  generic : (F.times j).IsGeneric rim
  kind : rim.HasKind j
  J : Indexed (F.times j)
  Z : Limit.Levels H.shared.toCommon (uiter (hyperfilter ℕ) J.power.inner) J.outer
  R : Z.Orders
  depth : ∃ t, ∀ o, (Z.outline o).area.depth = t
  back : R.back = H.shared.back
  centre (o) : (Z.outline o).area.centre = Leaf.Roots.up (J.pt o)

namespace Plot
variable (p : Plot j H)

abbrev built : Built (hyperfilter ℕ) H.shared := .of p.J p.Z p.R p.depth p.back p.centre
abbrev root : Sheets.Fibre p.J.power := finer p.F p.J.tendsto_out

theorem isGeneric : p.built.IsGeneric p.rim := p.generic

theorem eventually_kind {i} (kind : p.rim.HasKind i) : ∀ᶠ y in Chow.generic p.rim, Cover.Points.HasKind i y := by
  obtain ⟨_, Z, ⟨P⟩, -, -, k⟩ := exists_passage (B := fun _ => p.built) (c := fun _ => p.rim) Nat.hyperfilter_le_atTop (fun _ => p.isGeneric) fun _ => kind
  obtain ⟨μ, pos, h⟩ := Passage.exists_holds (X := H.shared.region Z _ Nat.hyperfilter_le_atTop) (B := fun _ => p.built) (r := fun _ => p.rim) P (fun _ => p.isGeneric) 0
  exact eventually_of_mem (Chow.generic_holds h) fun y m => k y (set_anti _ pos.le m)

theorem base_pt : p.J.base.pt = (ℓ : ℚ_[ℓ]) ^ j • p.root.pt := funext p.J.base_pt

end Plot

variable (H) in
theorem exists_plot {P} {F : Sheets.Fibre (K := 𝔊.K) (𝒦 := hyperfilter ℕ) P} {r} (off : Local.Off (range F.pt) Leaf.Roots.up) (g : (F.times j).IsGeneric r) (k : r.HasKind j) :
    ∃ p : Plot j H, p.rim = r ∧ ∀ M, F.OnCircle M → p.root.OnCircle M := by
  let inner (k) := uiter (P.inner k) fun _ => Ultrafilter.of (atTop : Filter (Finset (Option (Canonical.Types.Big T.K))))
  have : GaussianFoundations.Unbounded _ := ⟨_, Limit.tendsto_level P inner⟩
  let P' : Sheets.Power 𝔊.K _ := ⟨P.free, _, inner, (exists_valuedPow _ _ one_pos).choose⟩
  have t (k) : Tendsto (fun i : P'.J => i.1) (P'.inner k).1 (P.inner k).1 := tendsto_fst_uiter
  obtain ⟨J, Z, R, d, b, e⟩ := H.shared.full.exists_areas H.shared.back ((finer F t).times j)
  exact ⟨⟨finer F t, off_finer F t off, ⟨(·.2.2), fun _ m => eventually_uiter.2 (.of_forall fun _ => eventually_uiter.2 (.of_forall fun _ => Ultrafilter.of_le _ m))⟩,
    r, fun k x => t k (g k x), k, J, Z, R, d, b, e⟩, rfl, fun _ h => onCircle_finer _ _ (onCircle_finer F t h)⟩

variable (H γ j) in
structure Stop extends Plot j H where
  b : (G.below γ).Inner toPlot.root
  anchor : G.Anchor 𝔰 γ b

variable (H γ) in
theorem exists_middle : ∃ s : Stop γ 0 H, ∀ j ≤ 1, s.rim.HasKind j := by
  obtain ⟨F, r, off, g, k⟩ := Sheets.Fibre.exists_middle 𝔊.K Nat.hyperfilter_le_atTop (le_trans (le_trans (by have := NeZero.pos n; omega) (Nat.le_self_pow (by simp) _)) H.big)
  obtain ⟨p, rfl, -⟩ := exists_plot H off (j := 0) (by simpa [Sheets.Fibre.IsGeneric] using g) (k 0 zero_le_one)
  obtain ⟨b, h⟩ := H.ready.exists_anchor γ (off_finer _ p.J.tendsto_out p.off)
  exact ⟨⟨p, b, h⟩, k⟩

variable (mem : (γ⁻¹, z) ∈ CM.conjugations C)

@[reducible] def Stop.station (s : Stop γ j H) : Canonical.FilledFibreOverMultiple X G γ z j H.𝔪 where
  P := s.J.power
  F := s.root
  b := s.b
  anchor := s.anchor
  pt_out := s.J.pt_outer.mono fun i e => e.trans (s.J.base_pt i)
  Y := FilledFibreOverMultiple.filled s.built
  σ := ⟨_, CM.conjugations.mem_sym 𝔰 mem⟩
  σ_eq := ⟨rfl, rfl⟩
  emb := _
  emb_eq := rfl
  input := H.general.input (Sheets.Fibre.off_times s.off j) _ _ _ _ _ _ s.isGeneric H.big (s.eventually_kind s.kind) H.ready.small X.part
    (by simpa [Canonical.hecke, offset] using (Canonical.over_shift (G := G) 𝓜₀ X.ext.isFree X.ext.range_sup_range X.comm (σ := ⟨_, CM.conjugations.mem_sym 𝔰 mem⟩) rfl 0).adjoin_eq)
    (fun B => 𝓕.const.range_apply.2 ⟨_, ((congrArg (X.ext.emb ·) (𝔰.act_const _ B)).trans (X.ext.emb_const _)).symm⟩)
    (Full.isOpenQuotientMap_toGc.surjective.forall.2 fun g B => .trans (congrArg (X.ext.emb ·) (by
      change _ = 𝔰.translate _ _
      rw [𝔰.translate_toGc, ← Action.mul_apply, ← Action.mul_apply]
      obtain ⟨v, -, e⟩ := mem.2.2
      exact congrArg (𝔰.act · B) (Subtype.ext (Prod.ext (Commute.one_left _) (by obtain rfl : _ = z := e; exact (Legs.Central.subfieldIdeleHom_mul_comm ..).symm))))) (X.ext.emb_translate ..))
    (X.ae_takes s.anchor s.base_pt rfl)
  tubular := FilledFibreOverMultiple.tubular s.isGeneric Nat.hyperfilter_le_atTop H.big (s.eventually_kind s.kind)
  regular := let ⟨π, t⟩ := s.regular; ⟨fun i => π (i.1, s.J.out i.2), fun _ m => eventually_uiter.2 ((eventually_uiter.1 (t m)).mono fun k => (s.J.tendsto_out k ·))⟩
  flags := FilledFibreOverMultiple.flags _ s.isGeneric Nat.hyperfilter_le_atTop
  stationary := FilledFibreOverMultiple.stationary _
  irreducible := FilledFibreOverMultiple.irreducible _
  dense := H.general.dense
  cheap a b _ p := (Chow.Marked.uniform 𝔊.K (G.c.tame _) G.c.𝔭.G.subtype a b FilledFibreOverMultiple.rational p).hasFormOfSmallImage_filled s.built.orders s.built.centre s.built.V (FilledFibreOverMultiple.onCircle s.isGeneric)
  sound := ⟨FilledFibreOverMultiple.stationary _, FilledFibreOverMultiple.irreducible _, s.built.orders.sized s.built.V s.built.centre, s.built.orders.potentials s.built.V s.built.centre,
    ⟨_, s.built.orders.poles s.built.V s.built.centre⟩, (s.Z.outline · |>.slack), fun _ => Limit.Outline.slack_pos _, s.Z.slack_arbitrarily_small⟩

theorem Stop.tubular (s : Stop γ j H) {J : Finset ℕ} (e : J.Nonempty) (kind : ∀ i ∈ J, s.rim.HasKind i) : Cover.Points.Tubular (s.station X mem).Y J :=
  { (s.station X mem).tubular with
    nonempty := e
    kind := J.eventually_all.2 fun i m => (FilledFibreOverMultiple.tubular s.isGeneric Nat.hyperfilter_le_atTop H.big (s.eventually_kind (kind i m))).kind.mono fun _ h => h i (by simp) }

structure SmallFibreConnection (𝒱 : Ultrafilter ℕ) (mid : Stop γ 0 H) (j : ℕ) where
  kind : mid.rim.HasKind j
  small : ℕ → Stop γ j H
  circle (i : ℕ) : (small i).root.OnCircle (i + 1 : ℕ)
  diagonal (W : ValuedProd 𝒱 (fun i => (small i).J.power.V.K) fun i => (i + 1 : ℕ)) : ∃ y : SitedFieldEmbedding T.K W.K, Sheets.IsDiagonal T.second T.first.old y ∧
    ∀ {ι : Type} [Finite ι] (B : T.K.Sub ι), y B = W.lim fun i => (small i).b.emb B

variable {𝒱 : Ultrafilter ℕ} {mid : Stop γ 0 H} (free : (𝒱 : Filter ℕ) ≤ atTop)

include free in
theorem tendsto_size : Tendsto (fun i : ℕ => ((i + 1 : ℕ) : ℝ)) 𝒱 atTop := (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1)).mono_left free

include free in
theorem nonempty_route_of_hasKind (kind : mid.rim.HasKind j) : Nonempty (SmallFibreConnection 𝒱 mid j) := by
  have (i : ℕ) : ∃ p : Plot j H, p.root.OnCircle (i + 1 : ℕ) := by
    obtain ⟨F, c, off⟩ := Sheets.exists_onCircle_off (K := 𝔊.K) Nat.hyperfilter_le_atTop (i + 1)
    obtain ⟨r, g, k⟩ := c.exists_isGeneric_hasKind off (by simp) j
    exact (exists_plot H off g k).imp fun _ h => h.2 _ c
  choose p c using this
  obtain ⟨_, fix⟩ := G.c.exists_fixes_sl G.torus.choose_spec 0
  obtain ⟨b, h, d⟩ := H.ready.exists_approach γ fix (tendsto_size free) (.of_forall c) fun i => off_finer _ _ (p i).off
  exact ⟨kind, fun i => ⟨p i, b i, (h i).1⟩, c, d⟩

set_option maxHeartbeats 400000 in
theorem Stop.exists_annulus {d : Fin 2 → ℕ} (s : ∀ k, Stop γ (d k) H) (kind : ∀ k, (s k).rim.HasKind j) : ∃ 𝒜 : Annulus fun k => ((s k).station X mem).Y.toFibre,
    𝒜.DeepStokes ∧ 𝒜.Rich ∧ Canonical.FilledFibreOverMultiple.Joins (fun k => (s k).station X mem) 𝒜 (H.Λ.setting.sites ∪ H.shared.room 4) ∧
      ∀ {A : Set (Pos G.c.𝔭)}, IsOpen A → (∀ {J}, j ∈ J → Cover.Points.OfLabels (leafLattice G.c.𝔭) J (· ∈ A)) → Cover.Points.haar G.c.𝔭 (frontier A) = 0 →
        𝒜.Cuts (fun k y => sideOf j (Cover.Points.colour j A) ((s k).built.place y)) (ℓ ^ j) := by
  have gen (k) := (s k).isGeneric
  obtain ⟨_, Z, ⟨p⟩, st, sur, kind⟩ := exists_passage Nat.hyperfilter_le_atTop gen kind
  obtain ⟨τ, t⟩ := (s 0).J.base.exists_transport (s 1).J.base
  refine ⟨p.annulus, p.deepStokes, p.fibre_pair_annulus_rich, ⟨p.packs, H.Λ.setting.countable.union (H.shared.countable 4), ?_,
    fun k => (s k).J.base, τ, fun _ => Plot.base_pt _, t, fun m o ε e => ?_⟩, fun o inv null => (p.cuts_labels kind H.big o inv null).1⟩
  · have := FilledFibreOverMultiple.General.shares (X := H.shared.region Z _ Nat.hyperfilter_le_atTop) (B := (s · |>.built)) (r := (s · |>.rim)) (𝓕 := 𝓕)
      (β := fun k => X.ext.emb.comp (𝔰.act ((s k).station X mem).σ)) (u := fun k => ((s k).station X mem).emb) H.general p gen (s · |>.kind.small_centre) st (sur · _ le_top)
    replace := this fun k => ((s k).station X mem).input
    exact this
  obtain ⟨_, ⟨κ, _, f, V, h, eq⟩, a, b⟩ := Passage.exists_sliced_of (X := H.shared.region Z _ Nat.hyperfilter_le_atTop) (Q := (s · |>.P)) (F := fun k => (s k).F.times (d k))
    (J := (s · |>.J)) (V := (s · |>.Z)) (O := (s · |>.R)) (d := (s · |>.depth)) (b := (s · |>.back)) (e := (s · |>.centre)) (c := (s · |>.rim)) st p gen (sur · _ le_rfl) t m o e
  rw [dist_comm, ← eq] at a b
  exact ⟨κ, _, f, V, h, a.le, b.le⟩

def Stop.width (s : Stop γ j H) : Width →L[ℝ] Width := (s.station X mem).exists_pulls.choose

namespace SmallFibreConnection
variable (r : SmallFibreConnection 𝒱 mid j)

@[reducible] def stop : ∀ a : Option ℕ, Stop γ (a.elim 0 fun _ => j) H | none => mid | some i => r.small i

theorem exists_annulus (i) : ∃ 𝒜 : Annulus fun k => ((r.stop (ends i k)).station X mem).Y.toFibre, 𝒜.DeepStokes ∧ 𝒜.Rich ∧
    Canonical.FilledFibreOverMultiple.Joins (fun k => (r.stop (ends i k)).station X mem) 𝒜 (H.Λ.setting.sites ∪ H.shared.room 4) ∧
      ∀ {A : Set (Pos G.c.𝔭)}, IsOpen A → (∀ {J}, j ∈ J → Cover.Points.OfLabels (leafLattice G.c.𝔭) J (· ∈ A)) → Cover.Points.haar G.c.𝔭 (frontier A) = 0 →
        𝒜.Cuts (fun k y => sideOf j (Cover.Points.colour j A) ((r.stop (ends i k)).built.place y)) (ℓ ^ j) := by
  have kind : ∀ a, (r.stop a).rim.HasKind j := Option.rec r.kind (r.small · |>.kind)
  exact Stop.exists_annulus X mem (fun k => r.stop (ends i k)) fun _ => kind _

theorem pulls (a) : ((r.stop a).station X mem).cover.Pulls (mid.width X mem) := by
  have m := (mid.station X mem).exists_pulls.choose_spec
  rcases a with _ | i
  · exact m
  obtain ⟨⟨f, p⟩, _, stokes, rich, h, -⟩ := And.intro ((r.small i).station X mem).exists_pulls (r.exists_annulus X mem i)
  rwa [show f = mid.width X mem from h.pulls_eq (CM.conjugations.mem_sym 𝔰 mem) stokes rich (f := ![f, _]) (Fin.forall_fin_two.2 ⟨p, m⟩)] at p

@[reducible] def approach (large : CM.torusBound < ℓ) : Canonical.Approach X 𝒱 :=
  { G, γ, z, mem, large, ready := H.ready, kind := j, 𝔪 := H.𝔪, good := H.good, fibre i := (r.small i).station X mem, M := _, one_le := by simp, big := tendsto_size free,
    circle := r.circle, diagonal := r.diagonal, width := mid.width X mem, pulls i := ⟨_, Canonical.FilledFibreOverMultiple.gives_cover _, r.pulls X mem (some i), Canonical.FilledFibreOverMultiple.wide _⟩ }

variable {A : Set (Pos G.c.𝔭)} (o : IsOpen A) (inv : ∀ {J}, j ∈ J → Cover.Points.OfLabels (leafLattice G.c.𝔭) J (· ∈ A)) (null : Cover.Points.haar G.c.𝔭 (frontier A) = 0)

@[reducible] def track : Track 𝓜 n U where
  K a := (r.stop a).J.power.V.K
  rat a := hasRationals (r.stop a).root
  Y a := ((r.stop a).station X mem).Y.toFibre
  map a := ((r.stop a).station X mem).map
  off _ := (disjoint_union_right.1 H.off).2.subset_compl_right
  κ := mid.width X mem 1 ⊔ 1
  pos _ := lt_sup_of_lt_right one_pos
  covers a := Canonical.FilledFibreOverMultiple.covers _ ((r.pulls X mem a).stretch le_sup_left)
  q := ℓ ^ j
  Z a y := sideOf j (Cover.Points.colour j A) ((r.stop a).built.place y)
  𝒜 i := (r.exists_annulus X mem i).choose
  stokes i := (r.exists_annulus X mem i).choose_spec.1
  rich i := (r.exists_annulus X mem i).choose_spec.2.1
  cuts i := (r.exists_annulus X mem i).choose_spec.2.2.2 o inv null

end SmallFibreConnection
end SteinbergForms.Crossing.Fibres
