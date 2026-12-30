import Gln.GaussianModel.RankTwo.SecondReduction.TwoPrimes.LatticesInPieces
import Gln.GaussianModel.RankTwo.SecondReduction.TwoPrimes.FactorExchange
import Gln.GaussianModel.RankTwo.GenericSurface.FunctionField.LetterSymmetries
import Gln.GaussianModel.RankTwo.Leaf.Tube.VanishingPolynomials
import Gln.GaussianModel.RankTwo.SecondReduction.LeafDensity.LongPoints.ApproximateConstancy
import Gln.GaussianModel.RankTwo.SecondReduction.Frames.FramesAtLargePrime
import Gln.GaussianModel.RankTwo.SecondReduction.Jensen.LargePrime.JetDilates
import Gln.GaussianModel.RankTwo.SecondReduction.Frames.LargePrime.LineCollisions
import Gln.GaussianModel.RankTwo.SecondReduction.Orbits.Statement
import Gln.GaussianModel.RankTwo.SecondReduction.Orbits.LargePrime.Main
import Gln.GaussianModel.RankTwo.SecondReduction.Series.Statement

noncomputable section
namespace RankTwoForms.Integers
open GaussianFoundations GaussianFoundations.Galois Maass Planes Points ValuedField Filter Topology Finset Equiv Orbits Leaf
open GaussianFoundations.Motives (Qbar)

variable {τ : Scale} {L Ω : Lin} [World L] [Sheaves L] [Places L] {W : AllFields τ L} [Tensor Ω] [Complete Ω] {S : GenericSurface Ω} {Y : Coordinate W}
  (R : S.Realises Y) (F₀ : Far W) [F₀.Principal] (f₀ : SitedFieldEmbedding S.const.lin F₀.K)

variable (Y) in
structure ContainsBasicElements (Ψ : Frame W (.N τ)) (O : SubField L) : Prop where
  val (g s w) : O (Y.val ⟨g, s, w, 0⟩)
  polys (v) : O (Ψ.polys Unit v)
  kernel (α ε) : O (Ψ.kernel Unit 1 α ε)
  steps (n v) : O (Ψ.polys (Fin n) v)
  zeros (n : ℕ) (α ε) : O (Ψ.kernel (Fin n) n α ε)
  mulBy (n m α) (ε : ℚ) : O (Ψ.oper (Fin n) (Fin m) fun i p => (Width.N τ).root α ε i * p).graph
  rem (n α) (ε : ℚ) : 0 ≤ ε → O (Ψ.rem (Fin n) ((Width.N τ).root α ε)).graph

structure CountableFieldCopy where
  F : Far W
  [countable : Countable F.I]
  [principal : F.Principal]
  f : SitedFieldEmbedding S.const.lin F.K
  embeds₀ : F₀.Embeds R f₀
  embeds : F.Embeds R f
  (field const : SubField F₀.K)
  constants : HasConstants field const
  twists : field.HasTwists
  carried (m) : Carried const Y.sites (F₀.value Y.toRules · m)
  emb : PartialFieldEmb field F.K
  valued : emb.IsValued
  named : SubField S.const.lin
  value_mem₂ (g m) : named (S.const.toLin (S.value g m))
  emb_eq_of_mem {C : S.const.lin.Sub Unit} : named C → field (f₀ C) ∧ emb (f₀ C) = f C
  known : SubField L
  emb_compatibility {ι : Type} [Finite ι] {X : L.Sub ι} : known X → field (F₀.limit.lim fun _ => X) ∧ emb (F₀.limit.lim fun _ => X) = F.limit.lim fun _ => X

attribute [instance] CountableFieldCopy.countable CountableFieldCopy.principal

structure Link extends CountableFieldCopy R F₀ f₀ where
  P : F.Chart
  P₀ : F₀.PrimePolys P.frame
  finite : Y.sites.Finite
  disjoint : Disjoint P.low.sites Y.sites
  isKnown : ContainsBasicElements Y P.frame known
  basis (n) : ∃ β : F₀.K.Map (Fin n) (Fin n), field β.graph ∧ β.act (ball 0) = P₀.scaled.lattice (Fin n)
  B : SubField F.K
  mem ⦃ι : Type⦄ [Finite ι] ⦃X : F₀.K.Sub ι⦄ : field X → B (emb X)
  traceless : Series.Traceless P.toPolys B P.c
  rich : (Series.ground P.toPolys B P.c).Rich
  {J : Type}
  {A : J → F.Pt → F.K.Sub Unit}
  leaves : P.Leaves A (Series.ground P.toPolys B P.c)
  has_value (m) : leaves.Has (F.value Y.toRules · m)

variable {R F₀ f₀} {N N' : Piece S} {T T' : Set Site}

variable (Y) in
abbrev Piece.inBasis (N : Piece S) {F : Far W} [F.Principal] (f : SitedFieldEmbedding S.const.lin F.K) (φ : F.K.Map Unit Unit) (z : F.Pt) := φ.preimage (N.eval f (F.value Y.toRules z))

variable (R) in
include R in
theorem on_value (F : Far W) [F.Principal] (z m) : On S.sites (F.value Y.toRules z m) := R.sites_eq ▸ F.on_member ..

theorem _root_.RankTwoForms.Points.Far.Embeds.value_fixed {F : Far W} [F.Principal] {f} (e : F.Embeds R f) (g k m) :
    F.value Y.toRules (F.fixed g k) m = f (S.const.toLin (S.value (g * Lattices.slide (k : Adele) * Lattices.fricke) m)) := by
  rw [Dense.value_fixed, e.value]
  refine congrArg F.limit.lim (funext fun i => ?_)
  simpa [Rules.fn, Rules.member] using (Y.val_eq (Generic.near_swap (s := (F.p i).leg) (w := 1) (g * Lattices.slide (k : Adele)) m.mirror)).symm

variable (R) in
include R in
theorem Piece.rk_plain (N : Piece S) (F : Far W) [F.Principal] [Countable F.I] (z) : rk (Dense.plain F Y.toRules N.copy N.member z) = 1 - 1 / 2 ^ Fintype.card N.α := by
  have d := R.sites_eq ▸ N.apart
  refine (congrArg rk (F.lim_product Y.toRules N.member d _)).symm.trans (F.limit.rk_lim_eq (tendsto_const_nhds.congr fun i => ?_))
  rw [← Line.corank_product Y.toRules (m := N.member) d, sub_sub_cancel]

namespace Piece.Spans
variable {F : Far W} [F.Principal] [Countable F.I] {f : SitedFieldEmbedding S.const.lin F.K} {ψ : F.K.Map Unit Unit} (h : N.Spans f T ψ) (R)
include h R

theorem plain {P : F.Polys} (d : Disjoint P.low.sites T) : ∃ B, P.System (Dense.plain F Y.toRules N.copy N.member) B :=
  P.exists_system Y.toRules N.member (R.sites_eq ▸ N.apart) fun a => R.sites_eq ▸ d.mono_right ((N.subset_sites a).trans h.sites)

theorem system {P : F.Polys} (d : Disjoint P.low.sites T) : ∃ B, P.System (N.inBasis Y f ψ) B := by
  obtain ⟨B, s⟩ := h.plain R d
  have o : (On P.low.sitesᶜ).HasMap ψ := On.compl h.on d
  refine ⟨B.piece, ?_⟩
  convert s.relImage (((o.comp (.ofMat (.snd : Mat (Unit ⊕ Unit) Unit))).sub (.ofMat .fst)).preimage (On.compl (f.on N.on_C') (d.mono_right h.sites))) using 2 with z
  change ψ.preimage (Dense.plain F Y.toRules N.copy N.member z ⊔ _) = _
  ext x; simp [Lin.Sub.Rel, Lin.Sub.mem_sup, ← eq_sub_iff_add_eq']

theorem long {P : F.Chart} (d : Disjoint P.low.sites T) : Frames.Long P.points (fun g k => N.inBasis Y f ψ (F.fixed g k)) (Far.rank (N.inBasis Y f ψ)) :=
  let ⟨_, s⟩ := h.plain R d
  Frames.long_preimage (P := P) (A := Dense.plain F Y.toRules N.copy N.member) (C := f N.C') (φ := ψ) s (N.rk_plain R F)
    (On.compl (f.on N.on_C') (d.mono_right h.sites)) (On.compl h.on d)

end Piece.Spans

def Piece.Gives (N : Piece S) (O : Sys Ω) : Prop :=
  ∃ A, On N.sites A ∧ Maass.sys (S.const.incl N.C) A = O ∧ S.const.incl N.C ⊓ A = S.const.incl N.C ⊓ N.eval S.const.incl S.member

theorem Piece.gives (N : Piece S) : N.Gives N.sys := ⟨_, N.on_eval S.const.incl S.on_member, rfl, rfl⟩

namespace Piece.Gives
variable {O O' : Sys Ω}

theorem move (σ : Perm Site) : N.Gives O → (N.move σ).Gives O
  | ⟨A, o, e, k⟩ => ⟨perm σ A, by simpa using On.image o σ, by simp [SitedFieldEmbedding.map_perm, e], by simpa [SitedFieldEmbedding.map_perm] using congrArg (perm σ ·) k⟩

theorem mul (d) : N.Gives O → N'.Gives O' → (N.mul N' d).Gives (O * O')
  | ⟨A, o, e, k⟩, ⟨A', o', e', k'⟩ => by
    have c : On N.sites _ := S.const.incl.on N.on_C; have c' := On.compl (S.const.incl.on N'.on_C) d
    refine ⟨A ⊔ A', by rw [sites_mul]; sites, by rw [← e, ← e', sys_mul c o c' (On.compl o' d), mul_C, Hom.map_inf], ?_⟩
    rw [mul_C, Hom.map_inf, eval_mul _ _ _ _ S.on_member, ← inf_inf_sup c o c' (On.compl o' d), k, k',
      inf_inf_sup c (N.on_eval _ S.on_member) c' (On.compl (N'.on_eval _ S.on_member) d)]

theorem rank_eq : N.Gives O → O.rank = N.sys.rank | ⟨_, _, e, k⟩ => by rw [← e, Piece.sys, Sys.rank_sys, Sys.rank_sys, excess_eq_rank_sub_rank_inf₂, excess_eq_rank_sub_rank_inf₂, k]; rfl

theorem degreeLe {i d} (h : N.Gives O) (l : DegreeLe S O i d) : DegreeLe S N.sys i d := fun Λ p => by
  have r := h.rank_eq
  obtain ⟨A, -, rfl, k⟩ := h
  refine le_of_eq_of_le ?_ (l Λ p)
  rw [Piece.sys, Sys.rank_sys, Sys.rank_sys] at r
  rw [Piece.sys, Height.tilt_sys _ trivial trivial, Height.tilt_sys _ trivial trivial, r, ← PHom.map_inf _ trivial trivial, ← PHom.map_inf _ trivial trivial, k]; rfl

end Piece.Gives

namespace CountableFieldCopy
variable (Λ : CountableFieldCopy R F₀ f₀) {φ φ' : F₀.K.Map Unit Unit}

structure Pair (N : Piece S) (T : Set Site) (φ : F₀.K.Map Unit Unit) (ψ : Λ.F.K.Map Unit Unit) : Prop where
  finite : T.Finite
  C : Λ.named N.C
  C' : Λ.named N.C'
  mem : Λ.field φ.graph
  graph : Λ.emb φ.graph = ψ.graph
  fst : N.Spans f₀ T φ

variable {Λ} {ψ ψ' : Λ.F.K.Map Unit Unit}

theorem act_ball {ι : Type} [Finite ι] {φ : F₀.K.Map ι ι} {ψ : Λ.F.K.Map ι ι} (m : Λ.field φ.graph) (e : Λ.emb φ.graph = ψ.graph) :
    Λ.field.mods (φ.act (ball 0)) ∧ Λ.valued.mod (φ.act (ball 0)) = ψ.act (ball 0) := by
  simp only [act_eq_relImage]
  exact ⟨Class.relImage _ (Class.submoduleClass_sub m) (by simp), by rw [PHom.map_relImage _ (Class.submoduleClass_sub m) (by simp), Λ.valued.mod_sub m, Λ.valued.mod_ball, ← e]⟩

namespace Pair
variable (h : Λ.Pair N T φ ψ)
include h

theorem snd : N.Spans Λ.f T ψ := by
  have ⟨a, b⟩ := act_ball h.mem h.graph; have ⟨c, e⟩ := Λ.emb_eq_of_mem h.C
  have l : Λ.field.mods (lat (f₀ N.C)) := Class.inf _ (Class.submoduleClass_sub c) (by simp)
  refine ⟨h.fst.sites, h.graph ▸ Λ.emb.on h.mem h.fst.on, ?_, ?_⟩ <;> rw [← b, ← e, ← Λ.valued.mod_lat c]
  exacts [(Λ.valued.mod_le_iff a l).2 h.fst.le, (Λ.valued.mod_within_iff l a).2 h.fst.ge]

theorem fixed (g k) : Λ.field (N.inBasis Y f₀ φ (F₀.fixed g k)) ∧ Λ.emb (N.inBasis Y f₀ φ (F₀.fixed g k)) = N.inBasis Y Λ.f ψ (Λ.F.fixed g k) := by
  let C := N.eval (.id _) fun m => S.const.toLin (S.value (g * Lattices.slide (k : Adele) * Lattices.fricke) m)
  have e {F : Far W} [F.Principal] {f} (e : F.Embeds R f) : N.eval f (F.value Y.toRules (F.fixed g k)) = f C := by
    simp [C, Piece.eval, f.map_perm, e.value_fixed]
  have ⟨a, b⟩ := Λ.emb_eq_of_mem (C := C) (Class.sup _ (Class.finsetSup _ fun _ _ => Λ.named.perm_mem _ (Λ.value_mem₂ ..)) h.C')
  simp only [Piece.inBasis, e Λ.embeds₀, e Λ.embeds, Lin.Map.preimage]
  exact ⟨Class.relPreimage _ h.mem a, by rw [PHom.map_relPreimage _ h.mem a, ← b, ← h.graph]⟩

theorem move (σ : Perm Site) : Λ.Pair (N.move σ) (σ '' T) ((perm σ).onMap φ) ((perm σ).onMap ψ) :=
  ⟨h.finite.image σ, Λ.named.perm_mem σ h.C, Λ.named.perm_mem σ h.C', by simpa only [Hom.map_graph] using Λ.field.perm_mem σ h.mem,
    by simp only [← Hom.map_graph, Λ.emb.map_perm σ h.mem, h.graph], h.fst.move σ⟩

theorem mul (h' : Λ.Pair N' T' φ' ψ') (d : Disjoint T T') : Λ.Pair (N.mul N' (d.mono h.fst.sites h'.fst.sites)) (T ∪ T') (φ * φ') (ψ * ψ') :=
  ⟨h.finite.union h'.finite, Class.inf _ h.C h'.C, Class.inf _ (Class.inf _ h.C h'.C) (Class.sup _ h.C' h'.C'), Class.HasMap.comp h.mem h'.mem,
    show Λ.emb (φ.comp φ').graph = (ψ.comp ψ').graph by rw [Lin.Map.graph_comp, Lin.Map.graph_comp, PHom.map_relComp _ h.mem h'.mem, ← h.graph, ← h'.graph],
    h.fst.mul h'.fst d⟩

end CountableFieldCopy.Pair

namespace Link
variable (Λ : Link R F₀ f₀)

structure Shows (A : Λ.F.Pt → Λ.F.K.Sub Unit) (X : Marked Λ.leaves.leaf) : Prop where
  r : X.r = Far.rank A
  jet (g m) : Λ.leaves.field.incl (X.jet g m) = Λ.P.jets A m g

def Has (O : Sys Ω) (A : F₀.Pt → F₀.K.Sub Unit) (X : Marked Λ.leaves.leaf) : Prop :=
  ∃ N φ ψ, Λ.Pair N X.sites φ ψ ∧ N.Gives O ∧ N.inBasis Y f₀ φ = A ∧ Λ.Shows (N.inBasis Y Λ.f ψ) X

variable {Λ} {O O' : Sys Ω} {A A' : F₀.Pt → F₀.K.Sub Unit} {X X' : Marked Λ.leaves.leaf}

theorem shows_marked {A B} (x : Λ.leaves.Has A) (s : Λ.P.System A B) (c : T.Countable) (d o) : Λ.Shows A (x.marked s c d o) :=
  ⟨rfl, fun g m => by
    have := ((Far.Chart.isSurface s c d o).system g).jetOf_coe m 0
    simp only [Angle.coe_zero] at this
    ext; simp [Marked.jet, x.incl_jets, this]⟩

theorem Has.copy (σ fix) : Λ.Has O A X → Λ.Has O (fun z => perm σ (A z)) (X.copy σ fix) := by
  rintro ⟨N, φ, ψ, h, o, rfl, x⟩
  have e {F : Far W} [F.Principal] (f φ) : (N.move σ).inBasis Y (F := F) f ((perm σ).onMap φ) = fun z => perm σ (N.inBasis Y f φ z) := by ext1; simp [Piece.inBasis]
  refine ⟨_, _, _, h.move σ, o.move σ, e .., e Λ.f ψ ▸ ⟨x.r.trans (by ext; simp only [Far.rank, Emb.rk_eq]), fun g m => ?_⟩⟩
  refine .trans ?_ (Jensen.Far.jets_perm ((h.snd.long R X.disjoint).hasJets g) fix m).symm
  exact .trans (by simp [Marked.jet, SitedFieldEmbedding.map_perm]) (congrArg (perm σ ·) (x.jet g m))

theorem Has.mul (d) : Λ.Has O A X → Λ.Has O' A' X' → Λ.Has (O * O') (fun z => A z ⊔ A' z) (X.mul X' d) := by
  rintro ⟨N, φ, ψ, h, o, rfl, x⟩ ⟨N', φ', ψ', h', o', rfl, x'⟩
  refine ⟨_, _, _, h.mul h' d, o.mul _ o', funext fun z => h.fst.kernel_mul h'.fst d (on_value R _ z), ?_⟩
  have l := h.snd.long R X.disjoint; have l' := h'.snd.long R X'.disjoint
  have k := (h.mul h' d).snd.long R (X.mul X' d).disjoint
  rw [show Piece.inBasis Y _ Λ.f (ψ * ψ') = _ from funext fun z => h.snd.kernel_mul h'.snd d (on_value R _ z)] at k ⊢
  have r (g) : X.r g * X'.r g = Far.rank (fun z => N.inBasis Y Λ.f ψ z ⊔ N'.inBasis Y Λ.f ψ' z) g := by
    have := tendsto_nhds_unique ((k.tendsto_rk g).const_sub 1) <| (((l.tendsto_rk g).const_sub 1).mul ((l'.tendsto_rk g).const_sub 1)).congr fun j => by
      simpa [exc] using (excess_inf_sup_of_on_compl₂ (Class.top _) (h.snd.on_kernel (on_value R _ (Λ.F.fixed g j))) (Class.top _)
        (On.compl (h'.snd.on_kernel (on_value R _ (Λ.F.fixed g j))) d)).symm
    simpa [x.r, x'.r] using this.symm
  refine ⟨funext r, fun g m => eq_of_le_of_rk_le ?_ ?_⟩
  · rw [show (X.mul X' d).jet g m = X.jet g m ⊔ X'.jet g m by simp [Marked.jet, Lin.Sub.reindex_eq_map, Lin.Sub.map_sup], Hom.map_sup, x.jet, x'.jet]
    exact sup_le ((l.hasJets g).mono m.cast_nonneg (by simp) (k.hasJets g) fun _ => le_sup_left)
      ((l'.hasJets g).mono m.cast_nonneg (by simp) (k.hasJets g) fun _ => le_sup_right)
  · rw [Emb.rk_eq, Tube.rk_jet, Marked.mul_r, r]
    exact ((k.hasJets g).rk_jets m.cast_nonneg (by simp)).le.trans (by simp [mul_comm])

theorem Has.on (h : Λ.Has O A X) (z) : On X.sites (A z) := by obtain ⟨N, φ, ψ, h, -, rfl, -⟩ := h; exact h.fst.on_kernel (on_value R _ z)

theorem Has.exists_swap {ι : Type} [Finite ι] (h : Λ.Has O A X) {Z : F₀.K.Res.Sub ι} (z : Λ.field.fibres Z) (g) {ε} (e : 0 < ε) :
    ∃ Θ, Λ.field.fibres Θ ∧ IsPacking Θ ∧ dist (turn Θ Z) (perm g Z) < ε ∧ ∀ z, dist (turn Θ (red (A z))) (perm g (red (A z))) < ε := by
  refine Λ.constants.exists_swap X.countable h.on (fun g V c i fix d => ?_) z g e
  obtain ⟨N, φ, ψ, h, -, rfl, -⟩ := h
  refine (Imitated.const (Λ.constants.leBasePart h.mem)).map₂ (.sup (.finsetSup (fun a => ?_) _) (.const (Λ.constants.leBasePart (Λ.emb_eq_of_mem h.C').1)))
    Lin.Sub.relPreimage fun _ _ _ _ => (add_le_add (excess_relPreimage_le ..) (excess_relPreimage_le ..)).trans (add_add_add_comm ..).le
  exact (Λ.carried _).imitated Y.countable (fun _ => F₀.on_member ..) _ c i fix (R.sites_eq ▸ d.mono_left ((N.subset_sites a).trans h.fst.sites))

variable (Λ)

theorem _root_.RankTwoForms.Integers.CountableFieldCopy.pair_single (Λ : CountableFieldCopy R F₀ f₀) (fin : Y.sites.Finite) (m) : Λ.Pair (.single S m) Y.sites 1 1 :=
  ⟨fin, Class.top _, Class.bot _, Class.HasMap.one, (Λ.emb.graph_onMap Class.HasMap.one).symm.trans (by simp), R.sites_eq ▸ Piece.spans_single f₀ m⟩

theorem inBasis_single {F : Far W} [F.Principal] (f m) : (Piece.single S m).inBasis Y (F := F) f 1 = (F.value Y.toRules · m) := by ext; simp

theorem system_member (m) : ∃ B, Λ.P.System (Λ.F.value Y.toRules · m) B := inBasis_single (Y := Y) Λ.f m ▸ (Λ.pair_single Λ.finite m).snd.system R Λ.disjoint

def member (m : Member) : Marked Λ.leaves.leaf := (Λ.has_value m).marked (Λ.system_member m).choose_spec Y.countable Λ.disjoint fun _ => Λ.F.on_member ..

theorem sys_single (m) : (Piece.single S m).sys = S.sys m := congrArg₂ Maass.sys (by simp) (Piece.eval_single ..)

theorem has_member (m) : Λ.Has (S.sys m) (F₀.value Y.toRules · m) (Λ.member m) :=
  ⟨_, _, _, Λ.pair_single Λ.finite m, sys_single (S := S) m ▸ Piece.gives _, inBasis_single .., by rw [inBasis_single]; exact shows_marked ..⟩

end RankTwoForms.Integers.Link
