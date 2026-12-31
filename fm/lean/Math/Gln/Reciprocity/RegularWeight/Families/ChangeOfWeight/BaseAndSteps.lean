import Gln.Reciprocity.RegularWeight.Families.ChangeOfWeight.EndpointStatements
import Gln.Reciprocity.RegularWeight.Algebra.CompleteLocalRings.DepthAssociatedPrimes
import Gln.Reciprocity.RegularWeight.Families.WeightChange.StepData
import Gln.Reciprocity.RegularWeight.HeckeAlgebras.ParahoricLevel.ResidueFieldCardinality
section

open scoped Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing PolarisedDeformation Classicality NormFunctor NumberField IsLocalRing Filter
open IwahoriModel (Rank)
open FramedDeformation (TaylorWilesPrimes GlobalLiftingData OPt BlockMatrix₃ spanAlgebraMapPow TanLe)
open FramedDeformation.GlobalPatchedRing FramedDeformation.PatchedFullnessStatements ChangeOfWeight.PatchingLocalRings ChangeOfWeight.WeightChangeSteps

set_option linter.unusedVariables false
noncomputable section
namespace ChangeOfWeight.WeightChangeData
section
variable [Rank] {l : ℕ} [Fact l.Prime] {E : Cf l} {L : Fld} [NumberField L] [IsCMField L] {q : ℕ}
  {D : GlobalLiftingData l E Rank.r} {Q : ℕ → TaylorWilesPrimes q} {J : LvJ L Rank.r} {S : Finset (AdelicSymplecticBasics.Pl L)} {r : ℕ} {Λp : CompleteNoetherianLocalAlgebra E}
  (b : WeightChangeBaseData E L D Q J S r Λp) (x : Cx D Λp)

structure ExtraBaseRequirements (p₁ : OPt x.A₀) : Prop where
  near : WeightDescent₂.PathEndpointsNearness b x p₁
  fin : WeightDescent₂.StandardModulesFinite b
  galoisCondition : WeightDescent₂.GaloisInputAtPoint b x
  gne : WeightDescent₂.TestElementsNearPoint b

variable (s : Fin (x.Kn + 1) → WeightChangeData₂ b)
abbrev stX : Fin (x.Kn + 1) → WeightStepData (PlainSetting b x) r := fun k => (s k).X x k
structure StepOutputsValid : Prop where
  rings : Rings x fun k => (s k).R
  a₀ : (s 0).R.a = 0
  st : ∀ k, (s k).Pre x k ∧ (s k).Ok x k ∧ AtEnd b x (s k).R k
def GaloisConditionsBase (p₁ : OPt x.A₀) : Prop := ∀ gs ge : Tr b,
  GalIn (PlainSetting b x) (fun _ => 1) Q b.GaloisSubsetSequence x.δ x.c₀ b.aG x.ε₀ (stX b x s) x.p₀ p₁ D.J D.J x.c x.cm x.dF gs ge b.ξs b.ξR
def LocalConditionsBase : Prop := LocIn (PlainSetting b x) b.GaloisSubsetSequence x.δ (stX b x s) (fun k => b.Pd.IsAdjacentSwap ((s k).R.lam 0).1) x.p₀
def InitialConditionsBase : Prop := ∃ gs : Tr b, SeedIn ((PlainSetting b x).upd ((stX b x s 0).Vp 0) D.J x.c x.dF gs) (fun _ => 1) Q b.GaloisSubsetSequence x.δ x.c₀
  x.hc b.aG x.ε₀ b.ξs x.p₀
def EndpointConditionsBase (ι : Ql l ≃+* ℂ) (R : AutomorphyLiftingStatement.Rep Rank.r (Ol l)) (ν : HodgeTateWeightFamily l) (E₀ : Fld) : Prop := ∃ ge : Tr b,
  (∀ z : Tr b →+* Ql l, Lin b z → (∀ t, z (b.𝒜.𝔇.utT l t) = (s (Fin.last _)).R.uE 1 t) → z ge ≠ 0) ∧
  EndIn (PlainSetting b x) b.GaloisSubsetSequence ((stX b x s (Fin.last _)).Vp 1) ge b.ξR L ι R ν J S E₀ b.cP
end

section
variable {L : Fld} [NumberField L] [IsCMField L] {n₀ mC l : ℕ} [Fact l.Prime] {ι : Ql l ≃+* ℂ} {E : Cf l}
structure Dat (I : PatchingInputRecord L n₀ mC l ι E) : Type 2 where
  r : ℕ
  b : I.Base r
  e : ℕ
  hc : letI := I.rk; ∀ g ∈ Gal I.D.L, b.cx * g * b.cx⁻¹ ∈ Gal I.D.L
  T : letI := I.rk; StD (n₀ := n₀) (mC := mC) b.Pd E I.Ks
variable {I : PatchingInputRecord L n₀ mC l ι E} (Y : Dat I)
abbrev Dat.x : letI := I.rk; Cx I.D I.Λ :=
  letI := I.rk; chainNumbersOf I Y.e (I.q - AutomorphicCohomology.lz L (n₀ * mC)) Y.b.cx Y.hc I.ε₀
structure Dat.Ready : Prop where
  std : I.Std Y.b Y.e
  small : WeightDescent₂.Small I
  need : letI := I.rk; Need Y.b Y.x
  ring : WeightChangeCompatibility I Y.b Y.T Y.e
  ends : letI := I.rk; ExtraBaseRequirements Y.b Y.x I.a₁
abbrev Dat.WeightStepSequence : Type 2 := letI := I.rk; Fin (Y.x.Kn + 1) → WeightChangeData₂ Y.b
end

def ForAllPatchingSteps (Φ : ∀ {L : Fld} [NumberField L] [IsCMField L] {n₀ mC l : ℕ} [Fact l.Prime] {ι : Ql l ≃+* ℂ} {E : Cf l}
    (I : PatchingInputRecord L n₀ mC l ι E) (Y : Dat I), Y.WeightStepSequence → Prop) : Prop :=
  ∀ {L : Fld} [NumberField L] [IsCMField L] {n₀ mC l : ℕ} [Fact l.Prime] {ι : Ql l ≃+* ℂ} {E : Cf l}
    (I : PatchingInputRecord L n₀ mC l ι E) (Y : Dat I) (s : Y.WeightStepSequence), Y.Ready → (letI := I.rk; StepOutputsValid Y.b Y.x s) → Φ I Y s
end ChangeOfWeight.WeightChangeData

namespace ChangeOfWeight.T
open WeightChangeData
def ReadyEx : Prop := ∀ (n₀ mC l : ℕ) [Fact l.Prime] (δ₁ δ₀ : ℝ), 0 < δ₁ → 0 < δ₀ → ∃ ε₁ > (0 : ℝ),
  ∀ (L : Fld) [NumberField L] [IsCMField L] (ι : Ql l ≃+* ℂ) (E : Cf l) (I : PatchingInputRecord L n₀ mC l ι E),
  I.δ₁ = δ₁ → I.δ₀ = δ₀ → I.ε₀ ≤ ε₁ → ∃ Y : Dat I, Y.Ready
def GalOfB : Prop := ForAllPatchingSteps fun I Y s => letI := I.rk; GaloisConditionsBase Y.b Y.x s I.a₁
def LocOfB : Prop := ForAllPatchingSteps fun I Y s => letI := I.rk; WeightChangeData.LocalConditionsBase Y.b Y.x s
def SeedOfB : Prop := ForAllPatchingSteps fun I Y s => letI := I.rk; InitialConditionsBase Y.b Y.x s
def EndOfB : Prop := ForAllPatchingSteps fun {_} _ _ {_ _ _} _ {ι _} I Y s => letI := I.rk; EndpointConditionsBase Y.b Y.x s ι I.R I.ν I.E₀
def SetOf : Prop := ReadyEx → WeightChangeSteps.T.RingEx → WeightChangeSteps.T.StepEx → GalOfB → LocOfB → SeedOfB → EndOfB → WeightChangeSetupExists
end ChangeOfWeight.T
end
end
section

open scoped Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing PolarisedDeformation Classicality NormFunctor NumberField IsLocalRing
open IwahoriModel (Rank)
open ArithmeticGroupCohomology (GLa)

noncomputable section
namespace ChangeOfWeight.GenericWeightParameters

theorem half (a : ℕ) : (a + 1) * (a + 1 - 1) / 2 = a * (a - 1) / 2 + a := by
  rcases a with _ | n
  · simp
  · have h : (n + 1 + 1) * (n + 1 + 1 - 1) = (n + 1) * (n + 1 - 1) + (n + 1) * 2 := by
      simp only [Nat.add_sub_cancel]; ring
    rw [h, Nat.add_mul_div_right _ _ (by norm_num)]

theorem prod_succ {K : Type} [CommMonoid K] {m : ℕ} (α : Fin m → K) (a : ℕ) (ha : a < m) :
    (∏ i : Fin m, if i.val < a + 1 then α i else 1) = (∏ i : Fin m, if i.val < a then α i else 1) * α ⟨a, ha⟩ := by
  have h2 : α ⟨a, ha⟩ = ∏ i : Fin m, if i = ⟨a, ha⟩ then α i else 1 := by
    rw [Finset.prod_ite_eq']; simp
  rw [h2, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  by_cases h1 : i.val < a
  · have h4 : i ≠ ⟨a, ha⟩ := fun h => by rw [h] at h1; exact lt_irrefl _ h1
    simp [h1, h4, Nat.lt_succ_of_lt h1]
  · by_cases h3 : i = ⟨a, ha⟩
    · subst h3; simp
    · have h5 : ¬ i.val < a + 1 := fun h => h3 (Fin.ext (by simp; omega))
      simp [h1, h3, h5]

end ChangeOfWeight.GenericWeightParameters
end
end
section

open scoped Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing PolarisedDeformation Classicality NormFunctor NumberField IsLocalRing
open IwahoriModel (Rank)
open ArithmeticGroupCohomology (GLa)

noncomputable section
namespace ChangeOfWeight.GenericWeightParameters
variable [Rank] {l : ℕ} [Fact l.Prime] {E : Cf l} {L : Fld} [NumberField L] [IsCMField L] {q : ℕ} {U : Ultrafilter ℕ}
  {Λ : AuxiliaryLocalData L l q U} {𝒬 : GlobalLevelData Λ Rank.r (GLa L Rank.r)} {J : LvJ L Rank.r} {hA : ℕ} [IsLocalRing (PS E hA)]
  {O' : Subring E} {LB : LocalDataAtP O'} {𝔇 : PatchedFunctor (PS E hA) LB.IwahoriTorusMonoid LB.IwahoriDoubleCoset₃ U}

theorem generic_of_frobenius_ratios (W : ConcretePatchedFunctor l E L Λ 𝒬 J hA LB 𝔇) {R : Type} [CommRing R] (Pd : PlacesOverPData l LB.m R LB.Emb LB.IwahoriDoubleCoset₃)
    (C : PlaceComparison W.D Pd) (lam : LB.Emb → Fin LB.m → ℤ) (u : LB.IwahoriDoubleCoset₃ → Ql l) (α : Pd.V → Fin LB.m → Ql l)
    (hO : Pd.Ord lam α (fun _ => 1) u) (hne : ∀ v a, α v a ≠ 0)
    (hg : ∀ v, 0 < Pd.f v → ∀ a b : Fin LB.m, a ≠ b → α v a ≠ (l : Ql l) ^ Pd.f v * α v b) :
    IsGenericOperatorValues W lam u := by
  intro v' δ hδ u' qv
  obtain ⟨v, rfl⟩ := C.pv.surjective v'
  have hq : qv = (l : Ql l) ^ Pd.f v := by
    show ((Ideal.absNorm (W.pa (C.pv v)).asIdeal : ℕ) : Ql l) = _
    rw [← SemistableCompatibility.LocalResidueCardinality.card_eq_absNorm W.loc (C.pv v), C.q v]; push_cast; ring
  have hf : 0 < Pd.f v := by
    rcases Nat.eq_zero_or_pos (Pd.f v) with h | h
    · exfalso
      have h1 := C.q v
      rw [h, pow_zero, SemistableCompatibility.LocalResidueCardinality.card_eq_absNorm W.loc (C.pv v), Ideal.absNorm_eq_one_iff] at h1
      exact (W.pa (C.pv v)).isPrime.ne_top h1
    · exact h
  have hu : ∀ k ≤ LB.m, u' k * ((l : Ql l) ^ Pd.f v) ^ (k * (k - 1) / 2) =
      ∏ i : Fin LB.m, if i.val < k then α v i else 1 := by
    intro k hk
    obtain ⟨δ', hδ't, hδ'φ⟩ := C.tU v k hk
    have hcls : LB.cls (δ k) = Pd.tU v k := by
      rw [hδ't]; congr 1; apply SemistableCompatibility.LocalResidueCardinality.phi_inj W.D; apply Subtype.ext; rw [hδ k hk, hδ'φ]
    have h2 := hO.2 v k hk
    simp only [PlacesOverPData.aU, Equiv.Perm.coe_one, id] at h2
    rw [← h2]
    have hP : (∏ e ∈ Finset.univ.filter (fun e => W.LA.pl (W.D.em e) = C.pv v), (((LB.τ e LB.ϖp : O') : E) : Ql l) ^
        (∑ a ∈ Finset.univ.filter (fun a : Fin LB.m => a.val < k), lam e a.rev)) =
        ∏ d ∈ Pd.T v, Pd.π v d ^ PeriodModule.partialWeightSum (fun a : Fin LB.m => lam (Pd.em v d) a.rev) k := by
      symm
      apply Finset.prod_nbij (Pd.em v)
      · intro d hd; simpa using (C.em v).mapsTo hd
      · exact (C.em v).injOn
      · intro e he; simpa using (C.em v).surjOn (by simpa using he)
      · intro d hd
        rw [C.π v d hd, PeriodModule.partialWeightSum, Finset.sum_filter]
    show (u (LB.cls (δ k)) * _) * _ = _
    rw [hcls, hP]; ring
  have hQ : ((l : Ql l) ^ Pd.f v) ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.2 (Fact.out : l.Prime).ne_zero)
  have hAp : ∀ k, (∏ i : Fin LB.m, if i.val < k then α v i else 1) ≠ 0 := fun k =>
    Finset.prod_ne_zero_iff.2 fun i _ => by split_ifs; exacts [hne v i, one_ne_zero]
  have hnz : ∀ k ≤ LB.m, u' k ≠ 0 := fun k hk h0 => hAp k (by rw [← hu k hk, h0, zero_mul])
  have hrat : ∀ a (ha : a < LB.m), qv ^ a * u' (a + 1) / u' a = α v ⟨a, ha⟩ := by
    intro a ha
    have e1 := hu (a + 1) ha
    have e0 := hu a ha.le
    rw [half a, pow_add, prod_succ _ a ha] at e1
    rw [div_eq_iff (hnz a ha.le), hq]
    apply mul_right_cancel₀ (pow_ne_zero (a * (a - 1) / 2) hQ)
    linear_combination e1 - α v ⟨a, ha⟩ * e0
  refine ⟨hnz, fun a ha b hb hab => ?_⟩
  rw [hrat a ha, hrat b hb, hq]
  exact hg v hf _ _ (fun h => hab (congrArg Fin.val h))

end ChangeOfWeight.GenericWeightParameters
end
end
section

open scoped Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing PolarisedDeformation Classicality NormFunctor NumberField IsLocalRing
open IwahoriModel (Rank)
open FramedDeformation (TaylorWilesPrimes GlobalLiftingData OPt BlockMatrix₃ spanAlgebraMapPow TanLe)
open FramedDeformation.GlobalPatchedRing FramedDeformation.PatchedFullnessStatements ChangeOfWeight.PatchingLocalRings

noncomputable section
namespace ChangeOfWeight.GenericWeightParameters

theorem frobenius_value_ne_zero {p n₀ m : ℕ} [Fact p.Prime] {S : SemistableCompatibility.WeightChangeStepData p n₀ m} {H : Subgroup (PadicHodge.Γ p)} {C : Fin n₀ → PadicHodge.LRep p m}
    {c : ℕ} (h : S.Ok H C c) (k : ℕ) (a : Fin (n₀ * m)) : S.twistedFrobeniusEigenvalue k a ≠ 0 := by
  have h1 := (h.et (n₀ * m) le_rfl).2.2.1
  simp only [Fin.is_lt, if_true] at h1
  have h2 := Finset.prod_ne_zero_iff.1 h1 a (Finset.mem_univ _)
  have h3 := ((h.th (S.blk a)).1).2.2.1
  exact mul_ne_zero h2 (pow_ne_zero _ h3)

theorem genY_main : ChangeOfWeight.WeightChangeSteps.T.AllR fun I r b x T => letI := I.rk; ∀ (k : Fin I.Ks) (ε : Fin 2) lam u,
    PeriodModule.HasHodgeTateWeightsOfStep b.Pd (fun v => T.S v k) ε lam → b.Pd.Ord lam (fun v a => (T.S v k).twistedFrobeniusEigenvalue ε a ^ b.Pd.f v) (fun _ => 1) u →
    x.iw ∨ ChangeOfWeight.WeightChangeSteps.BaseGenericCharacter b lam u := by
  intro L _ _ n₀ mC l _ ι E I r b e δ c₀ hc ε₀ T hA hR
  intro k ε lam u _ hO
  letI := I.rk
  rcases hR.iw with hi | hm
  · exact Or.inl hi
  · right
    refine generic_of_frobenius_ratios b.W b.Pd b.Cp lam u _ hO (fun v a => pow_ne_zero _ (frobenius_value_ne_zero ((hR.plc v).1.ok k) _ a)) ?_
    intro v hf a a' haa
    exact ((hR.plc v).1.ok k).gen hm ε.val (by omega) (b.Pd.f v) hf a a' haa

end ChangeOfWeight.GenericWeightParameters
end
end
section

open scoped Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing PolarisedDeformation Classicality NormFunctor NumberField IsLocalRing Filter
open IwahoriModel (Rank)
open FramedDeformation (TaylorWilesPrimes GlobalLiftingData OPt BlockMatrix₃ spanAlgebraMapPow TanLe)
open FramedDeformation.GlobalPatchedRing FramedDeformation.PatchedFullnessStatements ChangeOfWeight.PatchingLocalRings ChangeOfWeight.WeightChangeSteps

noncomputable section
namespace ChangeOfWeight.T
open WeightChangeData

theorem setOfHolds : SetOf := by
  intro hR hRi hSt hG hL hSe hEn n₀ mC l _ δ₁ δ₀ p₁ p₀
  obtain ⟨ε₁, hε, H⟩ := hR n₀ mC l δ₁ δ₀ p₁ p₀
  refine ⟨ε₁, hε, fun L _ _ ι E I e₁ e₀ le => ?_⟩
  obtain ⟨Y, hY⟩ := H L ι E I e₁ e₀ le
  letI := I.rk
  obtain ⟨R, hRg, ha⟩ := hRi I Y.r Y.b Y.e _ Y.b.cx Y.hc I.ε₀ Y.T hY.need.A hY.ring
  obtain ⟨s, hs, hst, hIn⟩ := hSt Y.b Y.x hY.need R hRg
  obtain rfl : R = fun k => (s k).R := funext fun k => (hs k).symm
  have hO : StepOutputsValid Y.b Y.x s := ⟨hRg, ha, hst⟩
  obtain ⟨gs, hgs⟩ := hSe I Y s hY hO
  obtain ⟨ge, hge, hE⟩ := hEn I Y s hY hO
  exact ⟨Y.b.cP, Y.b.L₁, 1, Y.b.U, fun _ => 1, Y.b.GaloisSubsetSequence, Y.b.A, Y.b.LocalRingAtRank.IwahoriTorusMonoid, Y.b.LocalRingAtRank.IwahoriDoubleCoset₃, inferInstance, inferInstance,
    PlainSetting Y.b Y.x, Y.x.δ, Y.x.c₀, Y.x.hc, Y.b.aG, Y.x.ε₀, Y.r, Y.x.Kn, stX Y.b Y.x s, fun k => Y.b.Pd.IsAdjacentSwap ((s k).R.lam 0).1,
    Y.x.p₀, I.a₁, I.D.J, I.D.J, Y.x.c, Y.x.cm, Y.x.dF, gs, ge, Y.b.ξs, Y.b.ξR, hY.std.ok.lv.psi,
    hG I Y s hY hO gs ge, hIn ge hge, hL I Y s hY hO, hgs, hE⟩
end ChangeOfWeight.T
end
end
