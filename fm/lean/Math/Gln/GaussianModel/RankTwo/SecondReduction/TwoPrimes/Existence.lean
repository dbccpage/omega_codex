import Gln.GaussianModel.RankTwo.SecondReduction.TwoPrimes.FiniteSupport
import Gln.GaussianModel.RankTwo.SecondReduction.TwoPrimes.Pencil
import Gln.GaussianModel.RankTwo.SecondReduction.TwoPrimes.ValuationExtension.Defs
import Gln.GaussianModel.RankTwo.SecondReduction.TwoPrimes.ValuationExtension.FactorExchange
import Gln.GaussianModel.RankTwo.SecondReduction.Frames.LargePrime.Main
import Gln.GaussianModel.RankTwo.SecondReduction.Orbits.Main
import Gln.GaussianModel.RankTwo.Foundations.ValuedLimits.Extension
import Gln.GaussianModel.RankTwo.Points.Legs.Embedding
import Gln.GaussianModel.RankTwo.Square.FarImages.Main
import Gln.GaussianModel.RankTwo.Square.Reciprocity.Main

noncomputable section
namespace RankTwoForms.Integers
open GaussianFoundations GaussianFoundations.Galois Maass Planes Points ValuedField Filter Topology Series Orbits MeasureTheory

variable {τ : Scale} {L Ω : Lin} [World L] [Sheaves L] [Places L] {W : AllFields τ L} [Tensor Ω] [Complete Ω] {S : GenericSurface Ω} {Y : Coordinate W}
  {R : S.Realises Y} {Θ : Theta L} {Q : Square Θ} {ι : Type} [Finite ι] {F₀ : Far W} [F₀.Principal]

theorem _root_.RankTwoForms.Points.Far.Polys.carries_line {F : Far W} [F.Principal] [Countable F.I] (P : F.Polys) :
    Galois.Carries ((red (K := F.K)).comp F.limit.diagPoint).toSpec P.frame.toActs P.line.toActs := fun _ => P.graph_act_line

theorem CountableFieldCopy.reduction_mem_overfield {f₀} (Λ : CountableFieldCopy R F₀ f₀) {X : Λ.F.K.Sub ι} (h : Maass.old Λ.emb.range X) : Maass.old Λ.emb.range.fibres (red X) := by
  have m := Λ.constants.le; have r := Λ.constants.rich
  let e := Λ.emb.restrict m
  have k : HasConstants Λ.emb.range e.range := ⟨e.range_le.2 fun _ _ _ x => Λ.emb.range_self (m x), r.range e,
    (PartialFieldEmb.range_le _).2 fun _ _ _ x => r.compatible_with_map Λ.emb m (fun _ _ _ => e.range_self) x (Λ.constants.leBasePart x), by
      rintro ι _ _ _ ⟨X, x, rfl⟩ ⟨Y, y, rfl⟩
      change red (Λ.emb X ⊔ Λ.emb Y) = red (Λ.emb X) ⊔ red (Λ.emb Y)
      rw [← Λ.emb.map_sup (m x) (m y), ← Λ.valued.res_red (m (Λ.const.sup x y)), Λ.constants.red_sup x y,
        Λ.valued.res.map_sup (Class.fibres_red (m x)) (Class.fibres_red (m y)), Λ.valued.res_red (m x), Λ.valued.res_red (m y)]⟩
  exact k.rich.value_mem_overfield (y := (red (K := Λ.F.K)).toPPoint ⊤) (σ := k.emb) ⟨le_top, fun _ => rfl⟩ (fun _ _ _ x => SubField.fibres_red (k.le x)) trivial (auxiliary_comparison k.leBasePart h)

structure Link.Valuations {f₀} (Λ : Link R F₀ f₀) (Q : Square Θ) (j : SitedFieldEmbedding L F₀.K.Res) (shapes : Set (Shape W)) where
  rich : (Λ.field.fibres ⊔ j.range).Rich
  names : FrameAndFunctionData Q W
  shapes_eq : names.shapes = shapes
  known_le : Λ.known ≤ names.old
  valued : Valued names Λ.P.toPolys Λ.B Λ.P.c
  H : SubField L
  leBaseSubfield : H ≤ names.old
  enough (p) : ∀ᵐ v ∂placesOver W.primes p, Total.Suffices W j (p, v) Λ.field.fibres H
  M : SubField F₀.K.Res
  le : Λ.field.fibres ≤ M
  emb : PartialFieldEmb M Λ.F.K.Res
  mem ⦃ι : Type⦄ [Finite ι] ⦃Z : F₀.K.Res.Sub ι⦄ : M Z → Λ.ground (emb Z)
  emb_eq {ι : Type} [Finite ι] {Z : F₀.K.Res.Sub ι} : Λ.field.fibres Z → emb Z = Λ.valued.res Z
  emb_compatibility {ι : Type} [Finite ι] {X : L.Sub ι} : H X → M (j X) ∧ emb (j X) = fibre Λ.F fun _ => X

variable [HasCopies L] (Φ : HugePrime Q W)

theorem exists_finitary_associatedSubfield_value (fin : Y.sites.Finite) : ∃ Ξ : L.Sub (Unit ⊕ Unit), finitary Ξ ∧
    ∀ᶠ x in scenes Φ, ∀ k : SubField x.F.K, k (value x.F fun _ => Ξ) → ∀ z m, Maass.old k (x.F.value Y.toRules z m) := by
  obtain ⟨v, d⟩ := TopologicalSpace.exists_dense_seq (Lattices.G × Leg × Leg)
  let X (α : _ × Cls) (x : Lattices.G × Leg × Leg) := Y.val (.on α.2 x.1 x.2.1 x.2.2 α.1)
  have k (P : Problem) {ε} (e : 0 < ε) : ∃ a : ℕ × _, dist (X a.2 (v a.1)) (Y.val P) < ε :=
    let ⟨n, l⟩ := d.mem_nhds (Metric.continuous_iff'.1 (show Continuous (X (P.α, P.sheet)) from Y.continuous _) (P.B, P.s, P.w) ε e); ⟨(n, P.α, P.sheet), l⟩
  refine (exists_associatedSubfield_lim (Φ := Φ) (X := fun a : ℕ × _ => X a.2 (v a.1)) fin fun _ => Y.on _).imp fun Ξ h => ⟨h.1, h.2.mono fun x h E e z m => ?_⟩
  choose a l using fun i => k (m.problem (Points.far (x.F.p i) (z i))) (inv_pos.2 (prime_pos (x.F.p i)))
  have := h E a e
  rwa [x.F.limit.lim_eq_of_tendsto (squeeze_zero (fun _ => dist_nonneg) (fun i => (l i).le) x.F.tendsto_real.inv_tendsto_atTop)] at this

namespace HugePrime

def ample : Filter (SubField Φ.Star) := .ofCountableInter {s | ∃ B, IsPart B ∧ B ≤ Φ.bounded ∧ ∀ ⦃E⦄, B ≤ E → E ∈ s}
  (fun s c h => by
    obtain ⟨f, r⟩ := Set.countable_iff_exists_subset_range.1 c
    choose B p b l using fun n : {n // f n ∈ s} => h n.2
    exact ⟨iSup B, .iSup (F := B) p, iSup_le b, fun E e t m => by obtain ⟨n, rfl⟩ := r m; exact l ⟨n, m⟩ ((le_iSup B _).trans e)⟩)
  fun _ _ ⟨B, p, b, l⟩ k => ⟨B, p, b, fun _ e => k (l e)⟩

instance : CountableInterFilter Φ.ample := countableInter_ofCountableInter ..

variable {Φ}

theorem eventually_mem {X : Φ.Star.Sub ι} (h : Φ.finite X) : ∀ᶠ B : SubField _ in Φ.ample, B X :=
  ⟨_, .single h.2, SubField.single_le.2 h.1, fun _ l => SubField.single_le.1 l⟩

theorem eventually_submoduleClass_of_finite {M : Φ.Star.Mod ι} : Φ.finite.mods M → ∀ᶠ B : SubField _ in Φ.ample, B.mods M
  | ⟨κ, i, t, R, r, e⟩ => (eventually_mem r).mono fun _ r => ⟨κ, i, t, R, r, e⟩

theorem eventually_image {K : Lin} [Tensor K] {E : SubField K} (j : SitedFieldEmbedding K Φ.Star) (b : ∀ {ι : Type} [Finite ι] (X : K.Sub ι), Φ.bounded (j X)) :
    IsPart E → ∀ᶠ B : SubField _ in Φ.ample, E ≤ B.preimage j := by
  rintro ⟨I, _, s, _, A, a, rfl⟩
  exact (eventually_countable_forall.2 fun i => eventually_mem ⟨b (A i), (a i).imp fun _ => .imp_right j.on⟩).mono fun B h => (SubField.gen_le (F := B.preimage j)).2 h

variable [Φ.Bounds]

theorem exists_of_ample {p : SubField Φ.Star → Prop} : (∀ᶠ B in Φ.ample, p B) → ∃ B k, IsPart B ∧ B ≤ Φ.bounded ∧ HasConstants B k ∧ p B
  | ⟨B, p, b, l⟩ => let ⟨k, c, q, r, o⟩ := (merges_consts Φ).exists_isPart_rich_le p (b.trans Φ.hasConstants.leBasePart)
    ⟨B ⊔ k, k, p.sup q, sup_le b (c.trans consts_le), ⟨le_sup_right, r, sup_le o le_baseConstantPart, fun _ _ _ _ x y => Φ.red_sup_consts (c x) (c y)⟩, l le_sup_left⟩

theorem bounded_baseUltrapowerEmb (X : L.Sub ι) : Φ.bounded (Φ.baseUltrapowerEmb X) :=
  closure_minimal (t := {Z | Φ.bounded.preimage Φ.baseUltrapowerEmb Z}) (fun Z z => show Φ.bounded (Φ.baseUltrapowerEmb Z) from Φ.baseUltrapowerEmb_eq Z ▸ bounded_lim_const z)
    ((Φ.bounded.preimage Φ.baseUltrapowerEmb).closed ι) (Degrees.dense X)

theorem eventually_generators {M : Φ.Star.Mod ι} {T : Set Site} (m : ModOver Φ.bounded M) (w : M ≲ ball 0) (w' : ball 0 ≲ M) (t : T.Finite) (o : Lies T M) :
    ∀ᶠ B : SubField _ in Φ.ample, ∃ φ : Φ.Star.Map ι ι, B φ.graph ∧ φ.act (ball 0) = M :=
  let ⟨φ, b, e⟩ := exists_generators m w (by within) t o; (eventually_mem b).mono fun _ b => ⟨φ, b, e⟩

variable (Φ) in
def residueEmbedding : SitedFieldEmbedding L Φ.toFar.K.Res := (Φ.pow.isScalingEmbedding₂ one_pos).res.comp Φ.baseResidueEmb

theorem residueEmbedding_apply (X : L.Sub ι) : Φ.residueEmbedding X = red (Φ.toFar.limit.lim fun _ => X) := (IsScalingEmbedding.res_red ..).trans (congrArg (red ·) (Φ.baseUltrapowerEmb_eq X).symm)

variable [Q.Taylor] [Q.HasMembers Y] [Total.ValuationExtendsToCompositum] [Series.Claim Φ]

theorem exists_link {f₀ : SitedFieldEmbedding S.const.lin Φ.toFar.K} (e₀ : Φ.toFar.Embeds R f₀) (lim : Y.HasLimits) (moves : Y.Faithful) (fin : Y.sites.Finite)
    {Ψ : Frame W (.N τ)} (polys : Ψ.HasPolys) (d : Disjoint Ψ.sites Y.sites) {shapes : Set (Shape W)} (few : shapes.Countable) (copy : ∀ D ∈ shapes, ∃ g, D.Y = Ψ.move g)
    {O : SubField L} (o : IsPart O) {p : Far W → Prop} (typical : ∀ᶠ x in scenes Φ, p x.F) {q : SubField Φ.Star → Prop} (large : ∀ᶠ B in Φ.ample, q B)
    {J : Type} [Countable J] {N : J → Piece S} {T : J → Set Site} {φ : J → Φ.toFar.K.Map Unit Unit} (spans : ∀ j, (N j).Spans f₀ (T j) (φ j))
    (t : ∀ j, (T j).Finite) (off : ∀ j, Disjoint Ψ.sites (T j)) (b : ∀ j, Φ.bounded (φ j).graph) :
    ∃ Λ : Link R Φ.toFar f₀, Λ.P.frame = Ψ ∧ O ≤ Λ.known ∧ p Λ.F ∧ q Λ.field ∧ Nonempty (Λ.Valuations Q Φ.residueEmbedding shapes) ∧
      ∀ j, ∃ ψ, Λ.Pair (N j) (T j) (φ j) ψ ∧ Λ.leaves.Has ((N j).inBasis Y Λ.f ψ) := by
  obtain ⟨P₀⟩ : Nonempty (Φ.toFar.PrimePolys Ψ) := inferInstance
  obtain ⟨Ξ, ξ, old⟩ := exists_finitary_associatedSubfield_value Φ fin
  obtain ⟨Ξ₀, ξ₀, carried⟩ := Φ.exists_carrier Y fin
  obtain ⟨known, o, ⟨le, ξ⟩, isKnown⟩ : ∃ K, IsPart K ∧ (O ≤ K ∧ K Ξ) ∧ ContainsBasicElements Y Ψ K := let ⟨_, p, k⟩ := exists_known Y Ψ fin
    ⟨_, (o.sup (.single ξ)).sup p, ⟨le_sup_of_le_left le_sup_left, SubField.single_le.1 (le_sup_of_le_left le_sup_right)⟩, k _ le_sup_right⟩
  obtain ⟨named, n, value, consts⟩ : ∃ E, IsPart E ∧ (∀ g m, E (S.const.toLin (S.value g m))) ∧ (SubField.gen fun j => (N j).C) ⊔ (.gen fun j => (N j).C') ≤ E :=
    have f (j) := (t j).subset (spans j).sites
    let ⟨_, p, k⟩ := exists_values e₀ (R.sites_eq ▸ fin)
    ⟨_, p.sup (.sup (.gen fun j => ⟨_, f j, (N j).on_C⟩) (.gen fun j => ⟨_, f j, (N j).on_C'⟩)), fun g m => SubField.sup_left (k g m), le_sup_right⟩
  simp only [sup_le_iff, SubField.gen_le] at consts
  obtain ⟨field, const, part, bounded, constants, large, ξ₀, φ₀, named₀, known₀, twists, basis⟩ := exists_of_ample <| large.and <| (eventually_mem ξ₀).and <|
    (eventually_countable_forall.2 fun j => eventually_mem ⟨b j, _, t j, (spans j).on⟩).and <| (eventually_image f₀ (bounded_ground e₀) n).and <|
    (eventually_image Φ.baseUltrapowerEmb bounded_baseUltrapowerEmb o).and <| (eventually_countable_forall.2 fun t : ℚ =>
      eventually_generators (ι := Unit) (Bounds.isValued.modOver_ball t) (by within) (by within) Set.finite_empty (lies_ball ..)).and <|
    eventually_countable_forall.2 fun n => eventually_generators (modOver_lattice (κ := Fin n) P₀) (.of_le P₀.scaled.lattice_le)
      (.trans (by within) (.of_le P₀.scaled.ball_le_lattice)) (P₀.sites_eq ▸ Ψ.finite) P₀.scaled.lies_lattice
  obtain ⟨H, h, enough⟩ := Total.ValuationExtendsToCompositum.out W Φ.residueEmbedding part.fibres
  obtain ⟨M, -, part', bounded', -, le', h₀⟩ := exists_of_ample (Eventually.and (p := (field ≤ ·)) ⟨field, part, bounded, fun _ => id⟩ (eventually_image Φ.baseUltrapowerEmb bounded_baseUltrapowerEmb h))
  let names : FrameAndFunctionData Q W := ⟨Ψ, known ⊔ H, o.sup h, Empty, fun _ => Unit, nofun, nofun, nofun, shapes, few, copy⟩
  have := Claim.neBot (Φ := Φ)
  obtain ⟨x, typical, old, dom, olds, same, answers⟩ := (typical.and <| old.and <| (eventually_part part').and <| (eventually_names_const_of_isPart (o.sup h)).and <|
    (eventually_consts (ι := Unit) e₀ n).and (Claim.out names part' bounded')).exists
  obtain ⟨f, e⟩ := x.unit.exists_embeds R
  obtain ⟨P, rfl⟩ := polys x.F
  obtain ⟨B, answers, -, mem⟩ := answers P rfl
  rw [P.sites_frame] at d off
  let Λ : CountableFieldCopy R Φ.toFar f₀ := ⟨x.F, f, e₀, e, field, const, constants, fun t p => let ⟨_, m, e⟩ := twists t; ⟨_, m, by rw [IsScalingEmbedding.lat_map_snd, ← act_eq_relImage, e, inf_of_le_left (ball_le_ball (by positivity))]⟩,
    carried _ (constants.leBasePart ξ₀), x.σ.emb.restrict (le'.trans dom), x.σ.valued.restrict _, named, value, fun c => ⟨named₀ c, same f e _ c⟩, known,
    fun {_ _ X} k => ⟨Φ.baseUltrapowerEmb_eq X ▸ known₀ k, (congrArg (x.σ.emb ·) (Φ.toFar_limit_lim_eq fun _ => X)).trans (olds (SubField.sup_left k)).eq⟩⟩
  have pair (j) : Λ.Pair (N j) (T j) (φ j) (Λ.emb.onMap (φ j)) := ⟨t j, consts.1 j, consts.2 j, φ₀ j, (Λ.emb.graph_onMap (φ₀ j)).symm, spans j⟩
  have range : Λ.emb.range ≤ B := Λ.emb.range_le.2 fun _ _ _ m => mem (le' m)
  have low {ι : Type} [Finite ι] {X : L.Sub ι} (k : known X) : Λ.emb.range (x.F.limit.lim fun _ => X) := ⟨_, Λ.emb_compatibility k⟩
  have red {X : x.F.K.Sub Unit} (h) := Maass.auxiliaryOperator_mono (SubField.fibres_mono range) (Λ.reduction_mem_overfield (X := X) h)
  replace old := old _ (low ξ)
  have ground : P.Ground (fun j => (N j).inBasis Y f (Λ.emb.onMap (φ j))) B.fibres := ⟨fun j => (pair j).snd.system R (off j),
    fun j => ⟨_, t j, fun z => (pair j).snd.on_kernel (on_value R _ z)⟩, answers.part.fibres, answers.rich,
    ⟨fun n α ε => (P.carries_line.kernel ..).subst (SubField.fibres_red (range (low (isKnown.zeros n α ε)))),
      fun n v => (P.carries_line.polys _).subst (SubField.fibres_red (range (low (isKnown.steps n v)))),
      fun n m α ε => (P.carries_line.oper (.mul (.root (.adm α)))).subst (SubField.fibres_red (range (low (isKnown.mulBy n m α ε))))⟩,
    fun j z => red (Class.HasMap.preimage (le_baseConstantPart ⟨_, φ₀ j, (pair j).graph⟩) (Class.sup _ (Class.finsetSup _ fun _ _ => SubField.perm_mem _ _ (old z _))
      (le_baseConstantPart ⟨_, Λ.emb_eq_of_mem (consts.2 j)⟩)))⟩
  obtain ⟨bad, leaves⟩ := Far.exists_of_general (ground.exists_leaves x.unit R.toMembers lim moves d fin fun z m => red (old z m))
  obtain ⟨c, good, ⟨valued⟩⟩ := answers.valued ((Set.countable_range bad).insert 0)
  have u : ∀ᶠ i in x.F.𝒰, ¬((x.F.q i : ℕ) : ℤ) ∣ c i := by simpa using good 0 (.inl rfl)
  have jets {N T φ ψ} (h : Λ.Pair N T φ ψ) (d : Disjoint P.low.sites T) (n g) : Series.ground P B c ((Far.Chart.mk P c u).jets (N.inBasis Y f ψ) n g) :=
    jets_mem_ground ((h.snd.long (P := ⟨P, c, u⟩) R d).hasJets g) n.cast_nonneg (by simp) fun k => range ⟨_, h.fixed g k⟩
  obtain ⟨leaves, members⟩ := leaves c (fun n => (good _ (.inr ⟨n, rfl⟩)).mono fun _ => mt (·.symm.dvd)) u (Series.ground P B c)
    (SubField.fibres_mono (Gauss.le_adjoin _ _ _)) (fun j => jets (pair j) (off j)) fun m => Link.inBasis_single (Y := Y) f m ▸ jets (Λ.pair_single fin m) d
  exact ⟨⟨Λ, ⟨P, c, u⟩, P₀, fin, d, isKnown, basis, B, fun _ _ _ m => mem (le' m), valued.traceless, valued.rich, leaves, members⟩, rfl, le, typical, large,
    ⟨Φ.rich_sup_range (fun _ _ _ => IsScalingEmbedding.res_red ..) (SubField.fibres_mono bounded), names, rfl, le_sup_left, valued, H, le_sup_right, enough, M.fibres, SubField.fibres_mono le', PartialRankEmbedding.IsValued.resField (σ := x.σ.emb.restrict dom) (x.σ.valued.restrict _),
      fun _ _ _ => PartialRankEmbedding.IsValued.res_mem _ fun _ _ _ m => Gauss.le_adjoin _ _ _ (mem m), Λ.valued.res_congr _ fun _ _ _ m => ⟨le' m, rfl⟩, fun {_ _ X} k => by
        rw [residueEmbedding_apply, Φ.baseUltrapowerEmb_eq]
        have m : M (Φ.baseUltrapowerEmb X) := h₀ k
        exact ⟨SubField.fibres_red m, (PartialRankEmbedding.IsValued.res_red _ m).trans (congrArg (ValuedField.red (K := x.F.K) ·) (olds (SubField.sup_right k)).eq)⟩⟩,
    fun j => ⟨_, pair j, leaves.has j⟩⟩

end RankTwoForms.Integers.HugePrime
