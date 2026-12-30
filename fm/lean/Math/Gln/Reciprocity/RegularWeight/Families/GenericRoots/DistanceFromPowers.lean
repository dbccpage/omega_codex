import Gln.Reciprocity.RegularWeight.Families.WeightChange.StepData
import Gln.Reciprocity.RegularWeight.Families.CoefficientRings.BadModuleTransport
import Gln.Reciprocity.RegularWeight.Statements.ChangeOfWeight.StandardBaseChoices
import Gln.Reciprocity.RegularWeight.Families.Patching.HeckeSubringExtension
section

open scoped Classical Matrix
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing PolarisedDeformation Classicality NormFunctor NumberField IsLocalRing Filter
open IwahoriModel (Rank)
open FramedDeformation (TaylorWilesPrimes GlobalLiftingData OPt BlockMatrix₃ spanAlgebraMapPow TanLe)
open FramedDeformation.GlobalPatchedRing FramedDeformation.PatchedFullnessStatements ChangeOfWeight.PatchingLocalRings ChangeOfWeight.WeightChangeSteps ChangeOfWeight.WeightDescent₂

set_option linter.unusedVariables false
noncomputable section
namespace ReciprocityAssembly.RootProductMargin

theorem pos_min {ι : Type} [Finite ι] (f : ι → ℝ) (hf : ∀ i, 0 < f i) : ∃ ε > (0 : ℝ), ∀ i, ε ≤ f i := by
  cases isEmpty_or_nonempty ι with
  | inl h => exact ⟨1, one_pos, fun i => (IsEmpty.false i).elim⟩
  | inr h =>
    obtain ⟨j, hj⟩ := Finite.exists_min f
    exact ⟨f j, hf j, hj⟩

theorem isClosed_range_algebraMap_padic₂ (l : ℕ) [Fact l.Prime] : IsClosed (Set.range (algebraMap ℚ_[l] (Ql l))) := by
  have hi : Isometry (algebraMap ℚ_[l] (Ql l)) :=
    AddMonoidHomClass.isometry_of_norm _ (fun x => PadicAlgCl.norm_extends (p := l) x)
  exact hi.isUniformInducing.isComplete_range.isClosed

theorem margin_Q {l : ℕ} [Fact l.Prime] {n m : ℕ} (β : Fin n → Fin m → Ql l) (cc : Fin n → Fin n) (w : Ql l)
    (hw : w ∈ Set.range (algebraMap ℚ_[l] (Ql l)))
    (h : ∀ c j j', β c j * β (cc c) j' ∉ Set.range (algebraMap ℚ_[l] (Ql l))) :
    ∃ κ > (0 : ℝ), ∀ c j j' (e : ℤ), κ ≤ ‖β c j * β (cc c) j' - w ^ e‖ := by
  have hop := (isClosed_range_algebraMap_padic₂ l).isOpen_compl
  choose δ hδ hδb using fun p : Fin n × Fin m × Fin m =>
    Metric.isOpen_iff.1 hop (β p.1 p.2.1 * β (cc p.1) p.2.2) (h p.1 p.2.1 p.2.2)
  obtain ⟨κ, hκ, hκle⟩ := pos_min δ hδ
  refine ⟨κ, hκ, fun c j j' e => ?_⟩
  obtain ⟨a, ha⟩ := hw
  have hwe : w ^ e ∈ Set.range (algebraMap ℚ_[l] (Ql l)) := ⟨a ^ e, by rw [map_zpow₀, ha]⟩
  refine (hκle (c, j, j')).trans (not_lt.1 fun hlt => hδb (c, j, j') ?_ hwe)
  rw [Metric.mem_ball, dist_eq_norm, norm_sub_rev]
  exact hlt

section
variable [Rank] {l : ℕ} [Fact l.Prime] {E : Cf l} {L : Fld} [NumberField L] [IsCMField L] {q : ℕ}
  {D : GlobalLiftingData l E Rank.r} {Q : ℕ → TaylorWilesPrimes q} {J : LvJ L Rank.r} {S : Finset (AdelicSymplecticBasics.Pl L)} {r : ℕ} {Λp : CompleteNoetherianLocalAlgebra E}
  (b : WeightChangeBaseData E L D Q J S r Λp) (x : Cx D Λp)

theorem testElementsNearBasePoint_of_rootD {iw : Prop} {R' : AutomorphyLiftingStatement.Rep Rank.r (Ol l)} {rad : ℝ → ℝ} {K0 : Fld} (hH : b.HeckeIdealLaws iw R' rad K0)
    (hGG : TestElementsNearPoint b) (i : b.𝒜.Ig) (hrt : ConjugateRootsAgree b x i) (heps : ∀ j : ℕ, 0 < j → AutomorphyLiftingStatement.eps l (b.g₀ i) ^ j ≠ 1) :
    TestElementsNearBasePoint b x := by
  intro k ξ hO
  have hR := hrt k ξ hO
  have hq : b.𝒜.qL i * AutomorphyLiftingStatement.eps l (b.g₀ i) = 1 := (hH.qL i).2
  have hqe : ∀ e, 1 ≤ e → e ≤ 2 * Rank.r → b.𝒜.qL i ^ e ≠ 1 := by
    intro e he1 _ h
    apply heps e he1
    have h2 : (b.𝒜.qL i * AutomorphyLiftingStatement.eps l (b.g₀ i)) ^ e = 1 := by rw [hq, one_pow]
    rwa [mul_pow, h, one_mul] at h2
  have hw : b.𝒜.qL i ∈ Set.range (algebraMap ℚ_[l] (Ql l)) := by
    rw [eq_inv_of_mul_eq_one_left hq]
    exact ⟨_, (map_inv₀ (algebraMap ℚ_[l] (Ql l)) _).trans rfl⟩
  have hM := margin_Q (fun c j => hR.choose (b.σk c) j) b.𝒜.cc (b.𝒜.qL i) hw
    (fun c j j' => (hR.choose_spec.2 (b.σk c) (b.σk (b.𝒜.cc c)) j j').2.2)
  have hG := hGG ξ i (fun c j => hR.choose (b.σk c) j) hM.choose Set.univ hM.choose_spec.1
    (fun c => hR.choose_spec.1 (b.σk c)) hqe
    (fun c j => (hR.choose_spec.2 (b.σk c) (b.σk c) j j).1)
    (fun c j j' h => (hR.choose_spec.2 (b.σk c) (b.σk c) j j').2.1 (by
      rw [h]
      linear_combination (hR.choose (b.σk c) j') * hq))
    (fun c j j' e _ => hM.choose_spec.2 c j j' e)
  exact ⟨hG.choose, hG.choose_spec.1, fun z hz hann hnear μ => ⟨i, hG.choose_spec.2 z hz hann hnear μ fun _ _ => trivial⟩⟩
end
end ReciprocityAssembly.RootProductMargin
end
end
section

open scoped Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing PolarisedDeformation Classicality NormFunctor NumberField IsLocalRing Filter
open IwahoriModel (Rank)
open FramedDeformation (TaylorWilesPrimes GlobalLiftingData OPt BlockMatrix₃)
open ChangeOfWeight.PatchingLocalRings ChangeOfWeight.WeightChangeSteps

set_option linter.unusedVariables false
noncomputable section
namespace ReciprocityAssembly.SpanSnocSlowGrowth

theorem amC {l : ℕ} [Fact l.Prime] {E : Cf l} {h : ℕ} (o : OE E) :
    algebraMap (OE E) (PS E h) o = MvPowerSeries.C o := by
  rw [MvPowerSeries.algebraMap_apply]; rfl

theorem span_snoc {l : ℕ} [Fact l.Prime] {E : Cf l} {h r : ℕ} (f : Fin r → PS E h) (g : PS E h) :
    Ideal.span (Set.range (Fin.snoc (α := fun _ => PS E h) f g)) = Ideal.span (Set.range f) ⊔ Ideal.span {g} := by
  rw [← Ideal.span_union]; congr 1
  ext v; constructor
  · rintro ⟨k, rfl⟩
    induction k using Fin.lastCases with
    | last => simp
    | cast i => simp
  · rintro (⟨i, rfl⟩ | hv)
    · exact ⟨i.castSucc, by simp⟩
    · rw [Set.mem_singleton_iff.1 hv]; exact ⟨Fin.last r, by simp⟩

theorem norm_mul_natCast_lt_one {l : ℕ} [Fact l.Prime] {E : Cf l} (s : OE E) (hs : ‖(s : Ql l)‖ < 1) (n : ℕ) :
    ‖((s * (n : OE E) : OE E) : Ql l)‖ < 1 := by
  rw [show ((s * (n : OE E) : OE E) : Ql l) = (s : Ql l) * ((n : OE E) : Ql l) from rfl, norm_mul]
  exact mul_lt_one_of_nonneg_of_lt_one_left (norm_nonneg _) hs (LocalLiftingRing.nle _)

theorem iσ_inj (q r : ℕ) : Function.Injective (iσ q r) := by
  intro i j hij
  have := congrArg Fin.val hij
  simp [iσ] at this
  exact Fin.ext this

theorem snoc_inj (q r : ℕ) : Function.Injective (Fin.snoc (α := fun _ => Fin (q + r + 1)) (iσ q r) (iy q r)) := by
  intro i j hij
  have hv := congrArg Fin.val hij
  induction i using Fin.lastCases with
  | last =>
    induction j using Fin.lastCases with
    | last => rfl
    | cast j => simp [iσ, iy] at hv; omega
  | cast i =>
    induction j using Fin.lastCases with
    | last => simp [iσ, iy] at hv; omega
    | cast j => simp [iσ, iy] at hv; exact congrArg _ (Fin.ext hv)

theorem slow_mono {F : Type} [Field F] [NumberField F] {l q : ℕ} {U : Ultrafilter ℕ} (Λ : Classicality.AuxiliaryLocalData F l q U)
    {n n' : ℕ → ℕ} (h : ∀ k, n k ≤ n' k) (hs : Classicality.T.Slow Λ n') : Classicality.T.Slow Λ n :=
  fun k => (hs k).imp id (fun h' => le_trans (h _) h')

end ReciprocityAssembly.SpanSnocSlowGrowth
end
end
section

open scoped Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing PolarisedDeformation Classicality NormFunctor NumberField IsLocalRing Filter
open IwahoriModel (Rank)
open FramedDeformation (TaylorWilesPrimes GlobalLiftingData OPt BlockMatrix₃)
open ChangeOfWeight.PatchingLocalRings ChangeOfWeight.WeightChangeSteps

set_option linter.unusedVariables false
noncomputable section
namespace ReciprocityAssembly.PowerSeriesQuotientIso
open ReciprocityAssembly.SpanSnocSlowGrowth
variable [Rank] {l : ℕ} [Fact l.Prime] {E : Cf l} {L : Fld} [NumberField L] [IsCMField L] {q : ℕ}
  {D : GlobalLiftingData l E Rank.r} {Q : ℕ → TaylorWilesPrimes q} {J : LvJ L Rank.r} {S : Finset (AdelicSymplecticBasics.Pl L)} {r : ℕ} {Λp : CompleteNoetherianLocalAlgebra E}

theorem quo (b : WeightChangeBaseData E L D Q J S r Λp) (x : Cx D Λp) (hd : FiniteDimensional ℚ_[l] E)
    (hsc : ‖((x.ϖ ^ x.c₁ : OE E) : Ql l)‖ < 1) (a : Fin r → ℕ) (y0 : Bool) :
    ∃ (hB : ℕ) (e : (b.A.R ⧸ Iμ b x a y0) ≃+* PS E hB), ∀ o : OE E,
      e (Ideal.Quotient.mk _ (MvPowerSeries.C o)) = MvPowerSeries.C o := by
  cases y0 with
  | false =>
    obtain ⟨e, he⟩ := Classicality.quotient_powerSeries_holds l E (q + r + 1) r (iσ q r) (fun i => x.ϖ ^ x.c₁ * ((a i : ℕ) : OE E)) hd
      (iσ_inj q r) (fun i => norm_mul_natCast_lt_one _ hsc _)
    have hI : Iμ b x a false = Ideal.span (Set.range fun k => (MvPowerSeries.X (iσ q r k) -
        MvPowerSeries.C (x.ϖ ^ x.c₁ * ((a k : ℕ) : OE E)) : PS E (q + r + 1))) := by
      show patchingVariableIdeal q r _ a false = _
      simp only [patchingVariableIdeal, Bool.false_eq_true, if_false, sup_bot_eq]
    exact ⟨_, (Ideal.quotEquivOfEq hI).trans e, fun o => by
      rw [RingEquiv.trans_apply, Ideal.quotEquivOfEq_mk, he]⟩
  | true =>
    obtain ⟨e, he⟩ := Classicality.quotient_powerSeries_holds l E (q + r + 1) (r + 1)
      (Fin.snoc (α := fun _ => Fin (q + r + 1)) (iσ q r) (iy q r))
      (Fin.snoc (α := fun _ => OE E) (fun i => x.ϖ ^ x.c₁ * ((a i : ℕ) : OE E)) 0) hd (snoc_inj q r) (by
        intro k
        induction k using Fin.lastCases with
        | last => simp
        | cast i => simpa using norm_mul_natCast_lt_one _ hsc (a i))
    have hf : (fun k => (MvPowerSeries.X (Fin.snoc (α := fun _ => Fin (q + r + 1)) (iσ q r) (iy q r) k) -
        MvPowerSeries.C (Fin.snoc (α := fun _ => OE E) (fun i => x.ϖ ^ x.c₁ * ((a i : ℕ) : OE E)) 0 k) :
          PS E (q + r + 1))) =
        Fin.snoc (α := fun _ => PS E (q + r + 1))
          (fun i => MvPowerSeries.X (iσ q r i) - MvPowerSeries.C (x.ϖ ^ x.c₁ * ((a i : ℕ) : OE E)))
          (MvPowerSeries.X (iy q r)) := by
      funext k
      induction k using Fin.lastCases with
      | last => simp
      | cast i => simp
    have hI : Iμ b x a true = Ideal.span (Set.range fun k =>
        (MvPowerSeries.X (Fin.snoc (α := fun _ => Fin (q + r + 1)) (iσ q r) (iy q r) k) -
        MvPowerSeries.C (Fin.snoc (α := fun _ => OE E) (fun i => x.ϖ ^ x.c₁ * ((a i : ℕ) : OE E)) 0 k) :
          PS E (q + r + 1))) := by
      rw [hf, span_snoc]
      show patchingVariableIdeal q r _ a true = _
      simp only [patchingVariableIdeal, if_true]
    exact ⟨_, (Ideal.quotEquivOfEq hI).trans e, fun o => by
      rw [RingEquiv.trans_apply, Ideal.quotEquivOfEq_mk, he]⟩

theorem nonempty_quotient_equiv_powerSeries (b : WeightChangeBaseData E L D Q J S r Λp) (x : Cx D Λp) (hd : FiniteDimensional ℚ_[l] E)
    (hsc : ‖((x.ϖ ^ x.c₁ : OE E) : Ql l)‖ < 1) (a : Fin r → ℕ) (y0 : Bool) :
    ∃ hB : ℕ, Nonempty ((b.A.R ⧸ Iμ b x a y0) ≃ₐ[OE E] PS E hB) := by
  obtain ⟨hB, e, he⟩ := quo b x hd hsc a y0
  refine ⟨hB, ⟨AlgEquiv.ofRingEquiv (f := e) (fun o => ?_)⟩⟩
  have h1 : algebraMap (OE E) (b.A.R ⧸ Iμ b x a y0) o = Ideal.Quotient.mk _ (MvPowerSeries.C o) := by
    exact congrArg (Ideal.Quotient.mk (Iμ b x a y0)) (amC (h := q + r + 1) o)
  rw [h1, he, amC]

end ReciprocityAssembly.PowerSeriesQuotientIso
end
end
section

open scoped Classical Matrix
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing PolarisedDeformation Classicality NormFunctor NumberField IsLocalRing Filter
open IwahoriModel (Rank)
open FramedDeformation (TaylorWilesPrimes GlobalLiftingData OPt BlockMatrix₃ spanAlgebraMapPow TanLe)
open FramedDeformation.GlobalPatchedRing FramedDeformation.PatchedFullnessStatements ChangeOfWeight.PatchingLocalRings ChangeOfWeight.WeightChangeSteps

set_option linter.unusedVariables false
noncomputable section
namespace ReciprocityAssembly.DeRhamCase

theorem dr (hD : ChangeOfWeight.T.DeRhamOfBlockCondition) {L : Fld} [NumberField L] [IsCMField L] {n₀ mC l : ℕ} [Fact l.Prime] {ι : Ql l ≃+* ℂ}
    {E : Cf l} (I : ChangeOfWeight.PatchingInputRecord L n₀ mC l ι E) {r : ℕ} (b : I.Base r) (hok : I.PatchingBaseLaws b) :
    letI := I.rk; ChangeOfWeight.WeightDescent₂.DeRhamOnBase b := by
  letI := I.rk
  haveI := I.top.ok.fd
  intro A y hy
  have hy' := ((hok.ga.box A).2.2 y).mp hy
  refine hD l E L b.O' (b.LM.B Rank.r) _ _ _ _ I.D b.cx b.Pd b.Cp b.Gl (if A = I.A₀ then I.𝒞 else I.𝒞A A) y
    I.top.ok hok.pl.ok ?_ ?_ ?_
  · intro v
    rw [(hok.pl.eV v).1]
    exact (b.eV v).1.2
  · split_ifs
    · exact I.cond_deRham
    · exact I.deR A
  · intro P hP
    have h := hy' P hP
    split_ifs at h ⊢ <;> exact h

end ReciprocityAssembly.DeRhamCase
end
end
section

open scoped Classical Matrix
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing PolarisedDeformation Classicality NormFunctor NumberField IsLocalRing Filter
open IwahoriModel (Rank)
open FramedDeformation (TaylorWilesPrimes GlobalLiftingData OPt BlockMatrix₃ spanAlgebraMapPow TanLe)
open FramedDeformation.GlobalPatchedRing FramedDeformation.PatchedFullnessStatements ChangeOfWeight.PatchingLocalRings ChangeOfWeight.WeightChangeSteps

set_option linter.unusedVariables false
noncomputable section
namespace ReciprocityAssembly.PointClosenessMonotone

theorem spanAlgebraMapPow_antitone₂ {l : ℕ} [Fact l.Prime] {E : Cf l} (ϖ : OE E) {c N : ℕ} (h : c ≤ N) :
    spanAlgebraMapPow ϖ N (OE E) ≤ spanAlgebraMapPow ϖ c (OE E) := by
  unfold FramedDeformation.spanAlgebraMapPow
  rw [Ideal.span_le, Set.singleton_subset_iff, ← Nat.add_sub_cancel' h, pow_add]
  exact Ideal.mul_mem_right _ _ (Ideal.subset_span (Set.mem_singleton _))

section
variable [Rank] {l : ℕ} [Fact l.Prime] {E : Cf l} {L : Fld} [NumberField L] [IsCMField L] {q : ℕ}
  {D : GlobalLiftingData l E Rank.r} {Q : ℕ → TaylorWilesPrimes q} {J : LvJ L Rank.r} {S : Finset (AdelicSymplecticBasics.Pl L)} {r : ℕ} {Λp : CompleteNoetherianLocalAlgebra E}
  (b : WeightChangeBaseData E L D Q J S r Λp) (x : Cx D Λp)

theorem close (h : (PlainSetting b x).Near x.p₀ x.N b.ξs) (c' : ℕ) (ξ : OPt b.Z.R) (hc : c' ≤ x.N)
    (hn : (PlainSetting b x).Near x.p₀ c' ξ) (z : b.Z.R.R) : ξ z - b.ξs z ∈ spanAlgebraMapPow x.ϖ c' (OE E) := by
  obtain ⟨a', ha'⟩ := Ideal.Quotient.mk_surjective ((PlainSetting b x).jΛ ((PlainSetting b x).xΛ z))
  have h1 := hn z a' ha'
  have h2 := spanAlgebraMapPow_antitone₂ x.ϖ hc (h z a' ha')
  have e : ξ z - b.ξs z = (ξ z - x.p₀ a') - (b.ξs z - x.p₀ a') := by ring
  rw [e]
  exact Ideal.sub_mem _ h1 h2
end

end ReciprocityAssembly.PointClosenessMonotone
end
end
section

open scoped Classical Matrix
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing PolarisedDeformation Classicality NormFunctor NumberField IsLocalRing Filter
open IwahoriModel (Rank)
open FramedDeformation (TaylorWilesPrimes GlobalLiftingData OPt BlockMatrix₃ spanAlgebraMapPow TanLe)
open FramedDeformation.GlobalPatchedRing FramedDeformation.PatchedFullnessStatements ChangeOfWeight.PatchingLocalRings ChangeOfWeight.WeightChangeSteps

set_option linter.unusedVariables false
noncomputable section
namespace ReciprocityAssembly.NormBallBound

theorem nle {l : ℕ} [Fact l.Prime] {a : Ql l} (h : a ∈ Ol l) : ‖a‖ ≤ 1 := by
  rw [← PadicAlgCl.valuation_coe]; exact_mod_cast (Valuation.mem_valuationSubring_iff _ _).1 h

theorem norm_integer_le_one₂ {l : ℕ} [Fact l.Prime] {E : Cf l} (o : OE E) : ‖(o : Ql l)‖ ≤ 1 := nle (Subring.mem_inf.1 o.2).2

theorem norm_le_of_mem_spanAlgebraMapPow {l : ℕ} [Fact l.Prime] {E : Cf l} (ϖ : OE E) (c : ℕ) (o : OE E) (h : o ∈ spanAlgebraMapPow ϖ c (OE E)) :
    ‖(o : Ql l)‖ ≤ ‖(ϖ : Ql l)‖ ^ c := by
  unfold FramedDeformation.spanAlgebraMapPow at h
  obtain ⟨t, rfl⟩ := Ideal.mem_span_singleton'.1 h
  have e : ((t * algebraMap (OE E) (OE E) ϖ ^ c : OE E) : Ql l) = (t : Ql l) * (ϖ : Ql l) ^ c := by
    rw [Algebra.algebraMap_self, RingHom.id_apply]; push_cast; rfl
  rw [e, norm_mul, norm_pow]
  calc ‖(t : Ql l)‖ * ‖(ϖ : Ql l)‖ ^ c ≤ 1 * ‖(ϖ : Ql l)‖ ^ c := by gcongr; exact norm_integer_le_one₂ t
    _ = _ := one_mul _

theorem tendsto_charpoly_coeff {l m : ℕ} [Fact l.Prime] {U : Filter ℕ} (M : ℕ → Matrix (Fin m) (Fin m) (Ql l))
    (M₀ : Matrix (Fin m) (Fin m) (Ql l)) (h : ∀ i j, Tendsto (fun n => M n i j) U (nhds (M₀ i j))) (e : ℕ) :
    Tendsto (fun n => (M n).charpoly.coeff e) U (nhds (M₀.charpoly.coeff e)) := by
  have key : ∀ N : Matrix (Fin m) (Fin m) (Ql l), N.charpoly.coeff e = MvPolynomial.eval
      (fun ij : Fin m × Fin m => N ij.1 ij.2)
      (MvPolynomial.map (Int.castRingHom (Ql l)) ((Matrix.charpoly.univ ℤ (Fin m)).coeff e)) := by
    intro N
    rw [MvPolynomial.eval_map]
    exact (Matrix.charpoly.univ_coeff_eval₂Hom (Fin m) (Int.castRingHom (Ql l)) (fun ij => N ij.1 ij.2) e).symm
  simp_rw [key]
  exact ((MvPolynomial.continuous_eval _).tendsto _).comp (tendsto_pi_nhds.2 fun ij => h ij.1 ij.2)


section
variable [Rank] {l : ℕ} [Fact l.Prime] {E : Cf l} {L : Fld} [NumberField L] [IsCMField L] {q : ℕ}
  {D : GlobalLiftingData l E Rank.r} {Q : ℕ → TaylorWilesPrimes q} {J : LvJ L Rank.r} {S : Finset (AdelicSymplecticBasics.Pl L)} {r : ℕ} {Λp : CompleteNoetherianLocalAlgebra E}
  (b : WeightChangeBaseData E L D Q J S r Λp) (x : Cx D Λp)

theorem basePoint_coeff_eq_limit (hxs : ∀ γ, IsSequenceInSubgroup (Gal D.F) γ → ∀ i j, IsUltrafilterLimit b.U (fun n => D.R' (γ n) i j) (b.ξs (b.Z.r γ i j)))
    (R' : AutomorphyLiftingStatement.Rep Rank.r (Ol l))
    (hblk : ∀ g ∈ Gal L, (D.R' g).toBlocks₁₁.map ((↑) : OE E → Ql l) = (gen R' g).val) (hLF : Gal L ≤ Gal D.F)
    (th : (ℕ → G) → ℕ → Ql l)
    (hth : ∀ γ, (∀ n, γ n ∈ Gal L) → ∀ e, Tendsto (fun n => ((gen R' (γ n)).val.charpoly.coeff e : Ql l))
      (b.U : Filter ℕ) (nhds (th γ e)))
    (γ : ℕ → G) (hγ : ∀ n, γ n ∈ Gal L) (e : ℕ) : ((b.ξs (cfZ b γ e) : OE E) : Ql l) = th γ e := by
  let f : b.Z.R.R →+* Ql l := (OE E).subtype.comp (b.ξs : b.Z.R.R →+* OE E)
  have h1 : ((b.ξs (cfZ b γ e) : OE E) : Ql l) = ((b.Z.r γ).toBlocks₁₁.map f).charpoly.coeff e := by
    rw [Matrix.charpoly_map, Polynomial.coeff_map]; rfl
  rw [h1]
  refine tendsto_nhds_unique (tendsto_charpoly_coeff _ _ ?_ e) (hth γ hγ e)
  intro i j
  have hl := hxs γ (fun n => hLF (hγ n)) (Sum.inl i) (Sum.inl j)
  have e2 : (fun n => (gen R' (γ n)).val i j) = fun n => ((D.R' (γ n) (Sum.inl i) (Sum.inl j) : OE E) : Ql l) :=
    funext fun n => by rw [← hblk _ (hγ n)]; rfl
  rw [e2]
  exact hl
end

theorem ball (hRA : FramedDeformation.GlobalPatchedRing.PatchedRingGeneration) {L : Fld} [NumberField L] [IsCMField L] {n₀ mC l : ℕ} [Fact l.Prime]
    {ι : Ql l ≃+* ℂ} {E : Cf l} (I : ChangeOfWeight.PatchingInputRecord L n₀ mC l ι E) (r : ℕ) (b : I.Base r) (e : ℕ) (hc)
    (hs : I.Std b e) (hsm : ChangeOfWeight.WeightDescent₂.Small I) {p₁} (hN : letI := I.rk; ChangeOfWeight.WeightDescent₂.PathEndpointsNearness b (I.x b e hc) p₁) :
    letI := I.rk; ChangeOfWeight.WeightDescent₂.RigidNearBasePoint b (I.x b e hc) := by
  letI := I.rk
  intro ξ hξ
  have hok := hs.ok
  have hLF : Gal I.D.L ≤ Gal I.D.F := IntermediateField.fixingSubgroup_le I.top.ok.cm.le
  have hcN : (I.x b e hc).cm ≤ (I.x b e hc).N :=
    le_trans (Nat.sub_le _ _) I.top.cN
  have hcl := hN.close _ ξ hcN hξ
  have hcm : I.c - (I.Ks + 3) * I.b ≤ (I.x b e hc).cm :=
    Nat.sub_le_sub_left (Nat.mul_le_mul_right _ (by show I.Ks - 1 + 2 ≤ I.Ks + 3; omega)) _
  have hpw : ‖((I.ϖ : OE E) : Ql l)‖ ^ (I.x b e hc).cm ≤ min I.ε₀ (I.rad I.δ₀ I.ε₀) :=
    le_trans (pow_le_pow_of_le_one (norm_nonneg _) (norm_integer_le_one₂ _) hcm) I.ball
  have hd : ∀ z, ‖((ξ z - b.ξs z : OE E) : Ql l)‖ ≤ min I.ε₀ (I.rad I.δ₀ I.ε₀) :=
    fun z => (norm_le_of_mem_spanAlgebraMapPow _ _ _ (hcl z)).trans hpw
  have hrad : b.𝒜.rad (I.x b e hc).ε₀ = I.rad I.δ₀ I.ε₀ := by
    show b.𝒜.rad I.ε₀ = _
    rw [← hs.eq.2.2.2]; exact hok.hk.eps0.2.2
  obtain ⟨g, hg, hδ⟩ := I.gram
  obtain ⟨hcF, hcL, hcc, -⟩ := hok.pl.cx.2
  have hgL : ∀ i, g i ∈ Gal b.L₁ ∧ g i ∈ Gal I.D.L := fun i =>
    ⟨hok.lv.psi.inf (hg i), by rw [I.top.hL]; exact (Subgroup.mem_inf.1 (hg i)).1⟩
  have hdeep := hsm.deep E I.q 1 I.D b.U b.Z (I.x b e hc).c₀ (I.x b e hc).hc b.aG b.L₁ b.ξs ξ I.top.ok
    (hRA l E _ _ 1 I.D b.U _ _ b.Rw I.top.ok hok.lv.free) hLF hcF hcL hcc (fun h => absurd h I.top.polarization_condition)
    hok.ga.aG hok.ga.xs.1 ⟨g, hgL, hδ⟩ I.exists_regular_element (fun z => (hd z).trans (min_le_left _ _))
  refine ⟨⟨hdeep.1, hdeep.2.1, hdeep.2.2.1, hdeep.2.2.2.1⟩, ⟨b.L₁, hok.ga.den.2, hdeep.2.2.2.2⟩, ?_, ?_⟩
  · intro i a
    have h0 := hok.ga.xs.2.2.1 i a
    have h1 := hd (b.Z.η i a)
    rw [h0, sub_zero] at h1
    rw [hrad]; exact h1.trans (min_le_right _ _)
  · intro γ hγ k hk
    have hγL : ∀ n, γ n ∈ Gal L := fun n => by rw [← I.top.hL]; exact hok.ga.den.1 n (hγ n)
    have hth := basePoint_coeff_eq_limit b hok.ga.xs.1 I.R' (fun g hg => (I.blk g hg).1)
      (fun g hg => hLF (by rw [I.top.hL]; exact hg)) b.𝒜.th₀ hok.hk.th₀ γ hγL k
    rw [← hth, hrad]
    have h1 := hd (cfZ b γ k)
    push_cast at h1
    exact h1.trans (min_le_right _ _)

end ReciprocityAssembly.NormBallBound
end
end
section

open scoped Classical Matrix
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing PolarisedDeformation Classicality NormFunctor NumberField IsLocalRing Filter
open IwahoriModel (Rank)
open FramedDeformation (TaylorWilesPrimes GlobalLiftingData OPt BlockMatrix₃ spanAlgebraMapPow TanLe)
open FramedDeformation.GlobalPatchedRing FramedDeformation.PatchedFullnessStatements ChangeOfWeight.PatchingLocalRings ChangeOfWeight.WeightChangeSteps

set_option linter.unusedVariables false
noncomputable section
namespace ReciprocityAssembly.GenericityGluing

theorem glue : ChangeOfWeight.WeightDescent₂.T.NeedGGlue := by
  intro hS hF hN hB hGG hGI hR hGn hGi hD hL n₀ mC l _ δ₁ δ₀ hδ₁ hδ₀
  by_cases hm : 0 < n₀ * mC
  · obtain ⟨ε₁, hε₁, hsm⟩ := hS l (n₀ * mC) δ₁ δ₀ hm hδ₁ hδ₀
    refine ⟨ε₁, hε₁, ?_⟩
    intro L _ _ ι E I hd1 hd0 hε
    have hsmall : ChangeOfWeight.WeightDescent₂.Small I := by
      have h := hsm I.ε₀ I.ε₀pos hε
      rw [← hd1, ← hd0] at h
      exact h
    obtain ⟨n₁, hn₁⟩ := hL l I.q
    refine ⟨n₁, ?_⟩
    intro r b e hc hs hsl hA hH
    letI := I.rk
    have hLim := hn₁ I r b e hc rfl hs hsmall hsl hA (hF I r b e hc hs hsmall)
    have hNr := hN I r b e hc hs hsmall
    have hRt := hR I r b e hc hs hsmall
    exact { tan := fun k _ => I.top.tangent_le₂ _
            ball := hB I r b e hc hs hsmall hNr
            dR := hD I r b e hc hs hsmall
            gne := hGn I r b e hc hs hsmall (hGG I r b e hc hs hsmall) hRt
            galoisCondition := hGi I r b e hc hs hsmall hNr (hGI I r b e hc hs hsmall) hRt
            a2 := hLim.1
            plain_limit := hLim.2 }
  · refine ⟨1, one_pos, ?_⟩
    intro L _ _ ι E I
    exact absurd I.one_lt (by omega)

end ReciprocityAssembly.GenericityGluing
end
end
