import Gln.Results.Clauses.PadicHodgeTheory.PeriodRingComparison.CohomologyCuspFormsStatement
import Gln.Results.Clauses.PadicHodgeTheory.PeriodRings.ResidueDegree
import Gln.Results.Clauses.LFunctions.Varieties.Statement
import Gln.Reciprocity.AllWeights.PadicHodgeTheory.JannsenWeightMonodromy.Statement
import Gln.Reciprocity.AllWeights.PadicHodgeTheory.JannsenWeightMonodromy.WeilGroupComparison
import Gln.Reciprocity.AllWeights.PadicHodgeTheory.JannsenWeightMonodromy.PurityInvariance
import Gln.Reciprocity.AllWeights.PadicHodgeTheory.LocalGlobalCompatibility.EmbeddingIndependence
import Gln.Reciprocity.AllWeights.PadicHodgeTheory.PeriodRingComparison.LabelledHodgeTateWeights
import Gln.Reciprocity.AllWeights.PadicHodgeTheory.PeriodRingComparison.MonodromyScaling
import Gln.Reciprocity.AllWeights.PadicHodgeTheory.LocalGlobalCompatibility.WeilGroupDegree
import Gln.Reciprocity.AllWeights.PadicHodgeTheory.PeriodRingComparison.CompatibilityAtEll
import Gln.Reciprocity.AllWeights.GaloisRepresentations.FrobeniusSemisimplicity.Statement

set_option autoImplicit false

noncomputable section

open Matrix Polynomial NumberField IsDedekindDomain AlgebraicGeometry CategoryTheory ReciprocityAllWeights.EtaleCohomologyOfVarieties FontaineMazurTheory.Automorphy.CMFields

namespace MainClauses.ArithmeticGeometry.Ring

namespace Apply

variable (Rg : Rings) (Fn : Functors) (T : FontaineDefinitionsAgree)

section

variable {p n : ℕ} [Fact p.Prime] {K : PadicHodge.PadicCoeffField p} {ρ : PadicHodge.Γ p → GL (Fin n) (PadicHodge.Qp p)}

theorem mono {L : PadicHodge.PadicCoeffField p} (h : IsRep K ρ) (le : K ≤ L) (fin : FiniteDimensional ℚ_[p] L) : IsRep L ρ :=
  have le := IntermediateField.fixingSubgroup_antitone le
  ⟨fin, fun a ha b hb => h.mul a (le ha) b (le hb), h.continuous.mono le⟩

include Rg Fn in
theorem isPure {w : ℕ} (h : IsPureAtP K.fixingSubgroup ρ w) : IsPure K ρ w := by
  have rep := (((words p).adm n K ρ).2.2.1 h.1).1
  obtain ⟨A, -, W, -⟩ := Fn p n K ρ rep
  have dR := A.deRham.2.2 h.1
  have := rep.finite
  have := Degree.finite K
  obtain ⟨F, hF⟩ := (Rg p).2.2.2.2.1.frobenius.1
  obtain ⟨g, mem, deg⟩ := (Degree.degree K hF).1
  exact ⟨rep, dR, ⟨A.monodromy.1.1 dR, fun L s => ((Fn p n L ρ (mono rep s.le s.finite)).2.2.2.2 s.semistable).1⟩, W.exists_iff.1 dR,
    ⟨g, mem, _, Module.finrank_pos, deg⟩, fun r N k Φ m j pos d => (h.2.2 r N ((W.agrees r N).1 k) Φ m j pos d).2⟩

include Fn in
theorem polynomial (rep : IsRep K ρ) (c : IsCrystalline K ρ) {r N} (h : IsFontaineWeilDeligne K ρ r N) {g} (mem : g ∈ K.fixingSubgroup) {f : ℕ}
    (deg : HasDegree g 0 f) : HasFrobeniusPolynomial K ρ f (r g).charpoly := fun τ => by
  obtain ⟨A, -, W, -⟩ := Fn p n K ρ rep
  obtain ⟨b, hb⟩ := W.choices r N h K τ ⟨le_rfl, rep.finite, fun g hg a ha => by rwa [(K.mem_fixingSubgroup_iff g).1 hg a ha],
    (A.crystalline.2.2.1 c).1⟩
  refine ⟨b, r g, hb.injective, hb.range_eq, fun y => ?_, rfl⟩
  have fixed : diagonalAction PadicHodge.σS ρ g (b y) = b y :=
    (Submodule.mem_iInf _).1 ((Submodule.mem_iInf _).1 (hb.range_eq.le ⟨y, rfl⟩).1 g) mem
  have := hb.weil_eq g mem 0 f deg y
  rwa [fixed] at this

end

variable {F : CharactersWithLocalConditions.Fld} [NumberField F] {ℓ r : ℕ} [Fact ℓ.Prime] {R : Gal(CharactersWithLocalConditions.Qb/F) →* GL (Fin r) (PadicAlgCl ℓ)}
  {e : CharactersWithLocalConditions.Qb →+* PadicAlgCl ℓ} {v : HeightOneSpectrum (𝓞 F)}

theorem isOver (h : PadicHodge.Ind e (WeilDeligneTheory.ptV F v).P) : ReciprocityAllWeights.LocalGlobalCompatibility.IsOver v e := fun z =>
  (Ideal.ext_iff.1 (WeilDeligneTheory.ptV F v).ov z).symm.trans (h (algebraMap (𝓞 F) CharactersWithLocalConditions.Zb z))

omit [NumberField F] in
theorem mem_of_isOver (h : ReciprocityAllWeights.LocalGlobalCompatibility.IsOver v e) : (ℓ : 𝓞 F) ∈ v.asIdeal := (h _).2 (by
  simpa using FontaineMazurTheory.Character.Adic.norm_prime_lt ℓ)

include Fn T in
theorem jumps (cont : Continuous R) (dR : IsDeRham (completion F e) (ReciprocityAllWeights.LocalGlobalCompatibility.localRep R e)) {h : Multiset ℤ}
    (all : ∀ e', ReciprocityAllWeights.LocalGlobalCompatibility.HasWeights R e' h) (τ : PadicHodge.Γ ℓ) (a : ℤ) : gradedPieceDim (deRhamEmbeddingPart (completion F e) (ReciprocityAllWeights.LocalGlobalCompatibility.localRep R e) τ) a = h.count a := by
  obtain ⟨fix, rep, -⟩ := (T F ℓ r R cont).2 e
  obtain ⟨A, -, -, Fl, -⟩ := Fn ℓ r _ _ rep
  obtain ⟨h', -, -, count, iff⟩ := (Fl dR).weights τ
  let e' : CharactersWithLocalConditions.Qb →+* PadicAlgCl ℓ := τ.toRingEquiv.toRingHom.comp e
  have eq (x) : e' x = τ (e x) := rfl
  have ht := (PadicHodge.local_admissibility_laws ℓ).hodgeTateOfDeRham _ _ _ (A.deRham.2.1 dR)
  rw [fix] at ht iff
  have := (((PadicHodge.local_admissibility_laws ℓ).res r ((CharactersWithLocalConditions.Gal F).comap (PadicHodge.res e)) ((CharactersWithLocalConditions.Gal F).comap (PadicHodge.res e')) (ReciprocityAllWeights.LocalGlobalCompatibility.localRep R e) (ReciprocityAllWeights.LocalGlobalCompatibility.localRep R e') 1 τ
    (F.fixingSubgroup_isOpen.preimage (LarsenPink.res_cont e')) (fun g m => by rwa [Subgroup.mem_comap, LarsenPink.res_conj eq] at m)
    fun g _ => by rw [ReciprocityAllWeights.LocalGlobalCompatibility.localRep, ReciprocityAllWeights.LocalGlobalCompatibility.localRep, LarsenPink.res_conj eq, inv_one, one_mul, mul_one]).2.2.2.1 ht).2 1 h
  rw [one_mul] at this
  rw [count, (iff h).1 (this.2 ((ReciprocityAllWeights.LocalGlobalCompatibility.hasWeights_iff cont).1 (all e')).2)]

include Rg Fn T in
theorem frobenius (cont : Continuous R) {e₀ : CharactersWithLocalConditions.Qb →+* PadicAlgCl ℓ} (along : PadicHodge.Ind e₀ (WeilDeligneTheory.ptV F v).P) (lies : ReciprocityAllWeights.LocalGlobalCompatibility.IsOver v e)
    (c : IsCrystalline (completion F e) (ReciprocityAllWeights.LocalGlobalCompatibility.localRep R e)) {V} (hV : IsFontaine (WeilDeligneTheory.ptV F v) (matrixOf R) V) {Q}
    (hQ : ∀ Φ : (WeilDeligneTheory.ptV F v).W, WeilDeligneTheory.deg F (WeilDeligneTheory.ptV F v).P Φ = -1 → (V.ρ Φ).charpoly = Q) :
    Ideal.absNorm v.asIdeal = ℓ ^ Module.finrank ℚ_[ℓ] (unramifiedPart (completion F e)) ∧
      HasFrobeniusPolynomial (completion F e) (ReciprocityAllWeights.LocalGlobalCompatibility.localRep R e) (Module.finrank ℚ_[ℓ] (unramifiedPart (completion F e))) Q := by
  obtain ⟨s, γ, conj⟩ := ReciprocityAllWeights.LocalGlobalCompatibility.exists_conj (K := F) (e := e₀) (e' := e) fun z => (isOver along z).symm.trans (lies z)
  let e₁ : CharactersWithLocalConditions.Qb →+* PadicAlgCl ℓ := e.comp s.toRingEquiv.toRingHom
  have along₁ : PadicHodge.Ind e₁ (WeilDeligneTheory.ptV F v).P := fun z => (along z).trans (by rw [show e₁ z = _ from conj z, PadicHodge.norm_gal])
  have same : completion F e₁ = completion F e :=
    congrArg (IntermediateField.adjoin ℚ_[ℓ]) (Set.image_congr fun x hx => congrArg e (s.commutes ⟨x, hx⟩))
  obtain ⟨fix, rep, val, -⟩ := (T F ℓ r R cont).2 e
  obtain ⟨fix₁, rep₁, val₁, -, -, -, wd⟩ := (T F ℓ r R cont).2 e₁
  have wd := (wd v along₁ V).1 hV
  rw [same] at fix₁ rep₁ wd
  have := rep.finite
  have wd' := ((Fn ℓ r _ _ rep).2.2.1.agrees _ _).2 ((Move.conj (R s) (fun g hg => by
    obtain ⟨a, ha⟩ : ∃ a : Gal(CharactersWithLocalConditions.Qb/F), a.restrictScalars ℚ = PadicHodge.res e g := ⟨{ (PadicHodge.res e g).toRingEquiv with commutes' := fix.le hg }, rfl⟩
    have one (x) : e (a x) = g (e x) := (congrArg (fun b : CharactersWithLocalConditions.G => e (b x)) ha).trans (PadicHodge.res_spec e g x)
    rw [val g a one, val₁ g (s⁻¹ * a * s) fun x => (congrArg e (s.apply_symm_apply _)).trans (one _), map_mul, map_mul, map_inv]
    group) (completion F e).fixingSubgroup_isOpen).2 _ _ (((Fn ℓ r _ _ rep₁).2.2.1.agrees _ _).1 wd))
  obtain ⟨Fr, hF⟩ := (Rg ℓ).2.2.2.2.1.frobenius.1
  obtain ⟨⟨g, mem, deg⟩, dvd⟩ := Degree.degree (completion F e) hF
  obtain ⟨f, pos, size, deg_eq, onto⟩ := exists_weil (x := WeilDeligneTheory.ptV F v) along₁
  obtain ⟨weil, d, -, q⟩ := WeilDeligneTheory.weil.phi (WeilDeligneTheory.ptV F v)
  obtain ⟨g', a, b, lifts, deg'⟩ := onto _ weil
  have mem' : PadicHodge.res e₁ g' ∈ CharactersWithLocalConditions.Gal F := lifts ▸ ((WeilDeligneTheory.weil.mem _ _).1 weil).choose_spec.1
  have one := (deg_eq g' a b mem' deg').2
  rw [lifts, d] at one
  have two := dvd g' (fix₁.ge mem') a b deg'
  obtain ⟨weil₁, three⟩ := deg_eq g 0 _ (fix₁.le mem) deg
  obtain rfl : Module.finrank ℚ_[ℓ] (unramifiedPart (completion F e)) = f := by
    refine Nat.dvd_antisymm (Int.natCast_dvd_natCast.1 ?_) (Int.natCast_dvd_natCast.1 ?_)
    · rw [← one] at two
      simpa using two
    · have := Dvd.intro _ three
      simpa using this
  refine ⟨q.symm.trans size, ?_⟩
  have four := polynomial Fn rep c wd' mem deg
  have five := hQ ⟨_, weil₁⟩ (mul_left_cancel₀ (Int.natCast_ne_zero.2 pos.ne') (three.trans (by simp)))
  rw [← five]
  have six : WeilDeligneTheory.subgroupExtendByZero₃ (fun w => V.ρ w) (PadicHodge.res e₁ g) = V.ρ ⟨_, weil₁⟩ := dif_pos weil₁
  exact six ▸ four

end Apply

open Apply

theorem applications_of (Rg : Rings) (Fn : Functors) (T : FontaineDefinitionsAgree) (loc : JannsenOverPAdicFields) (glob : PureAlongEmbeddings)
    (main : Variety.HasseWeilSerre) (hodge : Hodge.HodgeTate) (terms : ReciprocityAllWeights.LocalGlobalCompatibility.FontaineLocalGlobalCompatibility) (rec : ReciprocityAllWeights.GaloisAwayFromEll.Reciprocity)
    (exact : ReciprocityAllWeights.LocalGlobalCompatibility.Untwisted) (good : ReciprocityAllWeights.LocalGlobalCompatibility.GoodPlaces) (semi : ReciprocityAllWeights.LocalGlobalCompatibility.SemistablePlaces) (fss : ReciprocityAllWeights.FrobeniusSemisimplicity₂.FrobeniusSemisimplicity) :
    Applications := by
  refine ⟨fun p _ K _ X f d hf i => ⟨(loc p K X f d hf i).1, fun r R ρ h e => isPure Rg Fn ((loc p K X f d hf i).2 r R ρ h e)⟩,
    fun k _ X f d hf => ?_, rec, fun F _ i ℓ _ σ r ρ P pos g m => ⟨terms.1 F ℓ, ?_⟩⟩
  · obtain ⟨b, P, sys, each⟩ := main k X f d hf
    refine ⟨b, P, sys, (hodge k X f d hf).1, fun ℓ _ => ⟨fun v mem => (terms.1 k ℓ v mem).imp fun _ => isOver, fun i R coh e => ?_⟩⟩
    have cont := (sys.independent ℓ i _ R coh).2.1
    obtain ⟨fix, -, -, cris, -⟩ := (T k ℓ _ R cont).2 e
    have pure : IsPure (completion k e) (ReciprocityAllWeights.LocalGlobalCompatibility.localRep R e) i := isPure Rg Fn (fix ▸ glob k X f d hf ℓ i _ R coh e)
    refine ⟨pure, fun m ε closed eq σ => ?_⟩
    have jump := jumps Fn T cont pure.deRham fun e' => (((((hodge k X f d hf).2 m ε closed eq i).2 ℓ).2.2.2 _ R coh).weights e' σ _).2 rfl
    refine ⟨jump, fun v lies red => ?_⟩
    obtain ⟨A, U, D, m, -, ⟨c⟩, all⟩ := each i
    obtain ⟨⟨σ'⟩, all⟩ := all ℓ
    have side := all c σ' R coh
    have mem := mem_of_isOver lies
    have cr := cris.1 (side.crystalline v e red mem lies)
    obtain ⟨e₀, along⟩ := terms.1 k ℓ v mem
    obtain ⟨V, hV⟩ := (side.pure.2 v mem).1
    obtain ⟨q, poly⟩ := frobenius Rg Fn T cont along lies cr hV (side.unramified v V red (.inr ⟨mem, hV⟩)).2
    exact ⟨cr, q, poly⟩
  · obtain ⟨w, ex⟩ := exact rec F i ℓ σ r ρ P pos g m
    have : Algebra.IsIntegral F CharactersWithLocalConditions.Qb := .tower_top (R := ℚ)
    have cont : Continuous (ρ.comp i.autCongr.toMonoidHom) := g.1.comp (FontaineMazurTheory.Character.Euler.continuous_autCongr i)
    obtain ⟨dR, each⟩ := T F ℓ r _ cont
    have back : (ρ.comp i.autCongr.toMonoidHom).comp i.autCongr.symm.toMonoidHom = ρ :=
      MonoidHom.ext fun s => congrArg ρ (i.autCongr.apply_symm_apply s)
    refine ⟨w, fun e => ?_⟩
    obtain ⟨-, rep, -, cris, sst, wt, wd⟩ := each e
    have dR := (dR i).1 (back.symm ▸ g.4) e
    obtain ⟨⟨h, hh, -⟩, par⟩ := ex.weights e
    refine ⟨rep, dR, ⟨h, ((ReciprocityAllWeights.LocalGlobalCompatibility.hasWeights_iff cont).1 hh).1, (wt dR h).1 hh, par h hh⟩, fun v => ⟨fun lies => ?_, fun along => ?_⟩⟩
    · have mem := mem_of_isOver lies
      exact ⟨(((good rec F i ℓ σ r ρ P pos g m).2 v mem).1 e lies).trans cris, (((semi rec F i ℓ σ r ρ P pos g m).2 v mem).1 e lies).trans sst⟩
    · have mem := mem_of_isOver (isOver along)
      obtain ⟨⟨V, hV⟩, par⟩ := ex.above v mem
      exact ⟨⟨V, (wd v along V).1 hV⟩, fun V k => ⟨fss F i ℓ r ρ pos g v V (.inr ⟨mem, (wd v along V).2 k⟩), par V ((wd v along V).2 k)⟩⟩

end MainClauses.ArithmeticGeometry.Ring
