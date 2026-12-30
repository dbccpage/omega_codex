import Gln.GaussianModel.SteinbergForms.Local.SpecialPoints.FixedPointPositions
import Gln.GaussianModel.SteinbergForms.Local.SpecialPoints.CountableConditions
import Gln.GaussianModel.SteinbergForms.HodgeMetric.Points.CoordinateContinuity
import Gln.GaussianModel.SteinbergForms.Model.Scopes

noncomputable section

namespace SteinbergForms.Scope
open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Integers Maass Filter Set MeasureTheory
open SteinbergForms.Theta (Family Pattern HaveSameType)
open SteinbergForms.Local (Address Choice)
open RankTwoForms (IsPart)
open GaussianFoundations.Nullstellensatz.Constants (le_baseConstantPart)
open scoped Topology

variable [Datum] [SteinbergRankThree.Datum]

instance : Nonempty Address := ⟨0, 1, by simp⟩

instance : SecondCountableTopology CM.units := TopologicalSpace.Subtype.secondCountableTopology (CM.units : Set (Full D)ˣ)

def toAddress : D → Address := Function.invFun Subtype.val

theorem push_toAddress {K : Lin} [Tensor K] {p : Pattern K D} (h : p.AtLevel) (c : addrLevel.Coprime SteinbergRankThree.Datum.ℓ) : (p.push toAddress).push Subtype.val = p := by
  obtain ⟨k, a, b⟩ := h
  have e {a} (h : addrLevel ^ k • a ∈ CM.lattice 1) : (toAddress a).1 = a := Function.invFun_eq (f := (Subtype.val : Address → D)) ⟨⟨a, _, c.pow_left k, h⟩, rfl⟩
  simp only [Pattern.push, Function.comp_def, e a, e (b _)]

theorem on_map {K K' : Lin} [Tensor K] [Tensor K'] {A : Type} {p : Pattern K A} {S} (h : p.In (On S)) (j : SitedFieldEmbedding K K') : (p.map j).In (On S) := ⟨(j.on <| h.1 ·), (j.on <| h.2 ·)⟩

theorem isSeparable_label {K : Lin} [Tensor K] (u : Galois.Label K ℝ) : TopologicalSpace.IsSeparable (range u) := by
  have := u.prob
  obtain ⟨𝒜, count, dense⟩ := exists_countable_measureDense (μ := u.law)
  have this {Z} (m : MeasurableSet Z) : u Z ∈ closure (u '' 𝒜) := Metric.mem_closure_iff.2 fun ε pos =>
    let ⟨A, a, l⟩ := dense.approx Z m (measure_ne_top _ _) ε pos
    ⟨_, ⟨A, a, rfl⟩, (u.dist_eq m (dense.measurable A a)).trans_lt (ENNReal.toReal_lt_of_lt_ofReal l)⟩
  refine ⟨_, count.image u, range_subset_iff.2 fun Z => ?_⟩
  by_cases m : MeasurableSet Z; exacts [this m, by simpa [u.junk m] using this .empty]

variable {O : SteinbergRankThree.Origin} [Sheaves O.L] [Places O.L] [Legs.Claims O.W] {C : TrueCover O} [C.Large] {E Ω Ω' : Lin} [Tensor E] [Complete E] [Tensor Ω] [Complete Ω]
  [Tensor Ω'] (𝔰 : Scope C E) (j : SitedFieldEmbedding (constants O.L).lin Ω) (x : CM.Label → Family Ω Address)

structure Small : Prop where
  countable : 𝔰.patterns.Countable
  finite : ∀ p ∈ 𝔰.patterns, ∃ S : Set Site, S.Finite ∧ p.In (On S)
  coprime : addrLevel.Coprime SteinbergRankThree.Datum.ℓ

def values (q : 𝔰.Coord) : Ω.Sub Unit := ((q.1.1.push toAddress).map j).value (x (q.2.1, q.2.2))

instance {I : Type} (x : I → _) (q) : HasLim fun i => 𝔰.values j (x i) q :=
  let ⟨_, c, o⟩ := ((q.1.1.push toAddress).map j).exists_on; .of_on c fun _ => Pattern.on_value _ o

def Takes (d : SitedFieldEmbedding Ω Ω') (φ : SitedFieldEmbedding 𝔰.Far Ω') : Prop := ∀ q, φ (𝔰.coord q) = d (𝔰.values j x q)

variable {𝔰 j x} in
theorem Takes.move {d} {φ : SitedFieldEmbedding _ Ω'} (h : 𝔰.Takes j x d φ) (g : NormOneGroup D FullAdeleRing) : 𝔰.Takes j (x ∘ fun l => (g.1 * l.1, l.2)) d (φ.comp (𝔰.act (𝔰.ofNormOne g⁻¹))) := fun q => by
  rw [SitedFieldEmbedding.comp_apply, act_coord, h]; simp [values]

structure Fine (d : ℕ) (κ : ℝ) : Prop where
  steady (l) : Cover.Points.Steady (x l)
  regular (p : 𝔰.patterns) (l) : ((p.1.push toAddress).map j).Regular (x l) d κ
  continuous (p) : Continuous fun l => 𝔰.values j x (p, l)

structure Marks where
  k : SubField (constants O.L).lin
  small : IsPart (⊤ : SubField k.lin)
  [rich : IsRich k.lin]
  pat : 𝔰.patterns → Pattern k.lin Address
  eq (p) : (pat p).map k.incl = p.1.push toAddress

attribute [instance] Marks.rich

variable {𝔰 j x}

theorem Small.nonempty_marks (h : 𝔰.Small) : Nonempty 𝔰.Marks := by
  have := h.countable.to_subtype
  have part : IsPart (⨆ p : 𝔰.patterns, SubField.gen p.1.mark ⊔ .gen p.1.label) := .iSup fun p => let ⟨S, f, o⟩ := h.finite p p.2
    .sup (.gen fun a => ⟨S, f, o.mark a⟩) (.of_separable (isSeparable_label _) fun V => ⟨S, f, o.label V⟩)
  obtain ⟨N, -, small, rich, old⟩ := ((RankTwoForms.merges_constants O.L).range (constants O.L).toLin).exists_isPart_rich_le part fun _ _ X _ =>
    le_baseConstantPart ⟨_, (constants O.L).incl_mem X, by simp⟩
  obtain ⟨k, small, rich, le⟩ : ∃ k, IsPart k ∧ k.Rich ∧ (⨆ p : 𝔰.patterns, SubField.gen p.1.mark ⊔ .gen p.1.label) ≤ k :=
    ⟨_, small.sup part, rich.hasPackingsAndSwaps_of_le_of_le le_sup_left (sup_le le_baseConstantPart old), le_sup_right⟩
  simp only [iSup_le_iff, sup_le_iff, SubField.gen_le] at le
  have this (p : 𝔰.patterns) : ∃ q : Pattern k.lin Address, q.map k.incl = p.1.push toAddress := by
    choose Y e using fun a => k.exists_incl ((le p).1 a)
    obtain ⟨v, f⟩ := p.1.label.exists_image k.incl.toEmb fun V => k.exists_incl ((le p).2 V)
    obtain ⟨S, T, s, t, d, a, b⟩ := p.1.apart
    have u := p.1.uniform
    rw [← f] at u b
    exact ⟨{ p.1.push toAddress with mark := Y, label := v, uniform := u, apart := ⟨S, T, s, t, d, fun i => k.incl.on_iff.1 (e i ▸ a i), fun V => k.incl.on_iff.1 (b V)⟩ },
      by unfold Pattern.map Pattern.push; congr 1; exact funext e⟩
  choose pat eq using this
  have := rich.isRich_lin
  exact ⟨k, .of_image k.incl (by rwa [← SitedFieldEmbedding.range, k.range_incl]), pat, eq⟩

theorem Marks.fine (m : 𝔰.Marks) : ∃ d κ, ∀ {Ω : Lin} [Tensor Ω] [Complete Ω] {j : SitedFieldEmbedding _ Ω} {x},
    HaveSameType (C.farLegs.emb.comp ((Legs.const C.N).comp m.k.incl)) (j.comp m.k.incl) C.tameFamily x → 𝔰.Fine j x d κ := by
  obtain ⟨d, κ, r⟩ := (Local.sameType_farValue (C := C) (i := (Legs.const C.N).comp m.k.incl) (fun _ => rfl) (u := .id _) (v := m.k.incl) rfl).1
  refine ⟨d, κ, fun h => ⟨Cover.Points.steady_of_continuous_of_sameTests (Local.continuous_tameFamily C _) h, fun p l => m.eq p ▸ h.regular (p := m.pat p) (r _ l), fun p => ?_⟩⟩
  obtain ⟨σ, -, e⟩ := (Local.sameType_farValue h (u := .id _) (v := m.k.incl) rfl).2.exists_emb
  simp only [values, ← m.eq]
  exact ((σ.continuous (fun l => SubField.adjoin_self _ _ (m.pat p, l)) (C.continuous_farValue (((m.pat p).push Subtype.val).map m.k.incl))).congr fun l => e (m.pat p, l)).comp
    (continuous_subtype_val.prodMap continuous_id)

theorem Small.eventually_fine (h : 𝔰.Small) (S : O.Stretch) (𝒱 o) {Z} {N : GaussianFoundations.Integers.Cover O.codes.Θ Z} (le : N.field ≤ C.N.field) : ∃ d κ, ∀ᶠ 𝔊 in generalGround S 𝒱,
    ∀ {c : Choice}, c.Under 𝔊 → ∀ᵐ z, ∀ {𝒦} {P : Sheets.Power 𝔊.K 𝒦} {F : Sheets.Fibre P}, F.TwoLegs C le → Local.Off (range F.pt) Leaf.Roots.up →
      𝔰.Fine (P.diag.comp 𝔊.const.toSitedFieldEmbedding) (c.fixed P.V o F.pt z) d κ := by
  obtain ⟨m⟩ := h.nonempty_marks
  refine m.fine.imp fun d => .imp fun κ fine => ?_
  have mem (X : m.k.lin.Sub Unit) := (constants O.L).incl_mem (m.k.incl X)
  filter_upwards [Local.ae_good C S 𝒱 volume o le m.small ((Legs.const C.N).comp m.k.incl) fun X => SubField.sup_left ((legs C.N).fst.range_self (C.N.act.constants_le (mem X)))]
    with 𝔊 h c under
  filter_upwards [Measure.quasiMeasurePreserving_snd.ae (h under)] with z h 𝒦 P F t off
  unfold Choice.fixed
  exact fine (h t off (fun X => ((t.fst (C.N.act.constants_le (mem X))).trans (congrArg _ (𝔊.leg_neutral _ (mem X)))).symm) z.1)

theorem Small.eventually_takes (h : 𝔰.Small) [Complete Ω'] {E' Fn : Lin} [Tensor E'] [Complete E'] [Tensor Fn] [Complete Fn] (small : IsPart (⊤ : SubField E')) {a : SitedFieldEmbedding E' Fn}
    {β : SitedFieldEmbedding 𝔰.Far Fn} (gen : a.range.adjoin (fun q => β (𝔰.coord q)) = ⊤) {u : SitedFieldEmbedding E' Ω'} {e : SitedFieldEmbedding Ω Ω'} {Z : Type} {l : Filter Z} [CountableInterFilter l] {x : Z → _} {d κ}
    (fine : ∀ᶠ z in l, 𝔰.Fine j (x z) d κ) (ranks : ∀ (n : ℕ) (p : Fin n → Equiv.Perm Site) (q : Fin n → _) Y, ∀ᶠ z in l,
      rk (.pi (fun i => perm (p i) (e (𝔰.values j (x z) (q i)))) ⊓ u Y) = rk (.pi (fun i => perm (p i) (β (𝔰.coord (q i)))) ⊓ a Y)) :
    ∀ᶠ z in l, ∃ φ : SitedFieldEmbedding Fn Ω', φ.comp a = u ∧ 𝔰.Takes j (x z) e (φ.comp β) := by
  have := h.countable.to_subtype
  filter_upwards [Local.Ranks.eventually_sameType small (A := fun q => β (𝔰.coord q)) (v := fun z q => e (𝔰.values j (x z) q))
    (fun p => (h.finite p p.2).imp fun S => .imp_right fun o t => ⟨β.on (𝔰.emb.on_iff.1 (by
      rw [emb_coord, ← C.value_farFamily]; exact Pattern.on_value _ (on_map (on_map o _) _))),
      fun z => e.on (Pattern.on_value _ ⟨(on_map o j).1, (on_map o j).2⟩)⟩)
    (fun p => β.continuous.comp (𝔰.continuous_coord p)) (fine.mono fun _ h p => e.continuous.comp (h.continuous p)) ranks] with z type
  obtain ⟨σ, p, q⟩ := type.exists_emb
  exact ⟨σ.after (.id _) fun _ _ _ => gen.ge trivial, SitedFieldEmbedding.ext fun _ _ X => (p _ (a.range_self X)).trans (by simp), q⟩

end SteinbergForms.Scope
