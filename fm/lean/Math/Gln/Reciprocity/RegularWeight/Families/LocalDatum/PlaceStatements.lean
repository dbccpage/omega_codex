import Gln.Reciprocity.RegularWeight.Statements.WeightChange.AutomorphicDatumExistence
import Gln.Functoriality.SmallRank.NumberFields.CharactersWithLocalConditions.InertiaLifting
section

open NumberField CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing PolarisedDeformation FramedDeformation
open AdelicSymplecticBasics (Fv)

noncomputable section
namespace ChangeOfWeight
namespace CompletionEmbedding
def EmbeddingExtendsToCompletion : Prop := ∀ (l : ℕ) [Fact l.Prime] (E : Cf l) (L : Fld) [NumberField L] [IsCMField L] (LA : Classicality.LocalDataAtPrime l (OE E) E)
  (pa : LA.V → AdelicSymplecticBasics.Pl L) (κa : ∀ v, LA.K v ≃+* Fv L (pa v)), Classicality.IsLocA LA pa κa →
  ∀ (v : LA.V) (j : Qb →+* Ql l), (∀ x : 𝓞 L, x ∈ (pa v).asIdeal ↔ ‖j ((x : L) : Qb)‖ < 1) →
    ∃ Φ : LA.K v →ₐ[ℚ_[l]] Ql l, (∀ x : L, Φ ((κa v).symm (algebraMap L _ x)) = j x) ∧
      ∀ y, Φ y ∈ IntermediateField.adjoin ℚ_[l] (Set.range fun x : L => j x)
def RdF : Prop := ∀ (l : ℕ) [Fact l.Prime] (E : Cf l) (L : Fld) [NumberField L] [IsCMField L] (LA : Classicality.LocalDataAtPrime l (OE E) E)
  (pa : LA.V → AdelicSymplecticBasics.Pl L) (κa : ∀ v, LA.K v ≃+* Fv L (pa v)), Classicality.IsLocA LA pa κa →
  ∀ (v : LA.V) (j : Qb →+* Ql l) (P : Ideal Zb) (f : ℕ), (∀ x : 𝓞 L, x ∈ (pa v).asIdeal ↔ ‖j ((x : L) : Qb)‖ < 1) →
    PadicHodge.Ind j P → Nat.card (LA.Ov v ⧸ Ideal.span {(⟨LA.ϖ v, (LA.mem v).1⟩ : LA.Ov v)}) = l ^ f →
    PeriodModule.RDx (PadicHodge.localGaloisComap j L P) f ∧ ∀ e, LA.pl e = v →
      ‖((LA.τ e (LA.ϖ (LA.pl e) : LA.K (LA.pl e)) : E) : Ql l)‖ ^ LA.d v = ‖(l : Ql l)‖ ^ f
def PlacesRepresentedByPrimes : Prop := ∀ (l : ℕ) [Fact l.Prime] (E : Cf l) (L : Fld) [NumberField L] [IsCMField L] (m : ℕ)
  (LA : Classicality.LocalDataAtPrime l (OE E) E) (pa : LA.V → AdelicSymplecticBasics.Pl L) (κa : ∀ v, LA.K v ≃+* Fv L (pa v)) (D : GlobalLiftingData l E m) (cx : G),
  D.Ok → D.L = L → Classicality.IsLocA LA pa κa → AutomorphicRepresentationsGL.IsCx cx →
  ∀ v, ∃ P ∈ D.T, (l : Zb) ∈ P ∧ ∃ b : Bool, ∀ j : Qb →+* Ql l, PadicHodge.Ind j P → ∀ x : 𝓞 L,
    x ∈ (pa v).asIdeal ↔ ‖j (if b then ((x : L) : Qb) else cx ((x : L) : Qb))‖ < 1
end CompletionEmbedding
end ChangeOfWeight
end
end
section

open NumberField CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing PolarisedDeformation FramedDeformation IsDedekindDomain
open scoped Pointwise

noncomputable section
namespace ChangeOfWeight
namespace ConjugationPlaceOver

theorem exOver (L : Fld) [NumberField L] (w : HeightOneSpectrum (𝓞 L)) :
    ∃ P : Ideal Zb, P.IsMaximal ∧ ∀ x : 𝓞 L, x ∈ w.asIdeal ↔ algebraMap (𝓞 L) Zb x ∈ P := by
  have : w.asIdeal.IsMaximal := w.isMaximal
  obtain ⟨P, hP, hl⟩ := Ideal.exists_maximal_ideal_liesOver_of_isIntegral (S := Zb) w.asIdeal
  refine ⟨P, hP, fun x => ?_⟩
  rw [hl.over]; rfl

theorem complexConj_mem_gal_of_totallyReal {F : Fld} (hF : TR F) {c : G} (h : GreenbergWilesCohomology.Conj c) : c ∈ Gal F := by
  obtain ⟨φ, hφ⟩ := h
  have := hF.1
  have := hF.2
  refine mem_Gal.2 fun x hx => φ.injective ?_
  rw [hφ]
  exact RingHom.congr_fun (NumberField.IsTotallyReal.complexEmbedding_isReal (φ.comp F.val.toRingHom)) ⟨x, hx⟩

theorem core {l : ℕ} [Fact l.Prime] {E : Cf l} {m : ℕ} (D : GlobalLiftingData l E m) (hD : D.Ok) [NumberField D.L]
    (cx : G) (hcx : GreenbergWilesCohomology.Conj cx) (w : HeightOneSpectrum (𝓞 D.L)) (hw : (l : 𝓞 D.L) ∈ w.asIdeal) :
    ∃ P ∈ D.T, (l : Zb) ∈ P ∧ ∃ b : Bool, ∀ x : 𝓞 D.L,
      x ∈ w.asIdeal ↔ (if b then algebraMap (𝓞 D.L) Zb x else cx • algebraMap (𝓞 D.L) Zb x) ∈ P := by
  obtain ⟨P₀, hP₀, hx⟩ := exOver D.L w
  have hl0 : (l : Zb) ∈ P₀ := by simpa using (hx _).1 hw
  have hout : ¬ GreenbergWilesCohomology.Out D.F D.T P₀ := fun h => hD.ell P₀ hP₀ h hl0
  simp only [GreenbergWilesCohomology.Out, not_forall, not_not] at hout
  obtain ⟨P, hPT, g, hgF, hg⟩ := hout
  have key : ∀ x : 𝓞 D.L, x ∈ w.asIdeal ↔ g⁻¹ • algebraMap (𝓞 D.L) Zb x ∈ P := by
    intro x; rw [hx, hg, Ideal.mem_pointwise_smul_iff_inv_smul_mem]
  have hlP : (l : Zb) ∈ P := by
    have := (key (l : 𝓞 D.L)).1 hw
    have e : (g⁻¹ • (l : Zb)) = l := map_natCast (MulSemiringAction.toRingHom G Zb g⁻¹) l
    simp only [map_natCast, e] at this
    exact this
  refine ⟨P, hPT, hlP, ?_⟩
  by_cases hgL : g ∈ Gal D.L
  · refine ⟨true, fun x => ?_⟩
    rw [key, smul_alg (inv_mem hgL)]; rfl
  · refine ⟨false, fun x => ?_⟩
    have hcF : cx ∈ Gal D.F := complexConj_mem_gal_of_totallyReal hD.cm.tr hcx
    have hh : g * cx ∈ Gal D.L := hD.cm.two g hgF cx hcF hgL (hD.cm.cx cx hcx)
    have e : g⁻¹ = cx * (g * cx)⁻¹ := by group
    rw [key, e, mul_smul, smul_alg (inv_mem hh)]; rfl

end ConjugationPlaceOver
end ChangeOfWeight
end
end
section

open NumberField CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing PolarisedDeformation FramedDeformation IsDedekindDomain

noncomputable section
namespace ChangeOfWeight
namespace CompletionEmbedding

theorem repFHolds : ChangeOfWeight.CompletionEmbedding.PlacesRepresentedByPrimes := by
  intro l _ E L _ _ m LA pa κa D cx hD hL hA hcx v
  subst hL
  have hw : (l : 𝓞 D.L) ∈ (pa v).asIdeal := (hA.mem (pa v)).2 ⟨v, rfl⟩
  obtain ⟨P, hPT, hlP, b, hb⟩ := ChangeOfWeight.ConjugationPlaceOver.core D hD cx hcx (pa v) hw
  refine ⟨P, hPT, hlP, b, fun j hj x => ?_⟩
  rw [hb x]
  cases b
  · exact hj _
  · exact hj _

end CompletionEmbedding
end ChangeOfWeight
end
end
section

open scoped Classical
open CharactersWithLocalConditions NumberField

noncomputable section
namespace ChangeOfWeight
namespace PlaceResidueDegrees

theorem isCx_apply_eq_complexConj₂ {L : Fld} [NumberField L] [IsCMField L] {cx : G} (hc : AutomorphicRepresentationsGL.IsCx cx) (x : L) :
    cx (x : Qb) = ((IsCMField.complexConj L x : L) : Qb) := by
  obtain ⟨φ, hφ⟩ := hc
  apply φ.injective
  rw [hφ]
  have := IsCMField.complexEmbedding_complexConj L (φ.comp L.val.toRingHom) x
  exact this.symm

theorem isCx_apply_mem_cmField₂ {L : Fld} [NumberField L] [IsCMField L] {cx : G} (hc : AutomorphicRepresentationsGL.IsCx cx) {y : Qb} (hy : y ∈ L) :
    cx y ∈ L := by
  have := isCx_apply_eq_complexConj₂ hc ⟨y, hy⟩
  simp only at this
  rw [this]
  exact SetLike.coe_mem _

theorem isCx_apply_apply {L : Fld} [NumberField L] [IsCMField L] {cx : G} (hc : AutomorphicRepresentationsGL.IsCx cx) (x : L) :
    cx (cx (x : Qb)) = x := by
  rw [isCx_apply_eq_complexConj₂ hc x, isCx_apply_eq_complexConj₂ hc, IsCMField.complexConj_apply_apply]

end PlaceResidueDegrees
end ChangeOfWeight
end
end
section

open ChangeOfWeight NumberField CharactersWithLocalConditions AutomorphyLiftingStatement IsDedekindDomain
open scoped Classical Pointwise

noncomputable section
namespace ChangeOfWeight
namespace PlaceResidueDegrees
variable {l : ℕ} [Fact l.Prime]

theorem isCx_apply_of_totallyReal {F : Fld} (hF : TR F) {cx : G} (hc : AutomorphicRepresentationsGL.IsCx cx) {y : Qb} (hy : y ∈ F) : cx y = y := by
  obtain ⟨φ, hφ⟩ := hc
  apply φ.injective
  rw [hφ]
  have h := hF.2.isReal (InfinitePlace.mk (φ.comp F.val.toRingHom))
  rw [InfinitePlace.isReal_mk_iff] at h
  exact RingHom.congr_fun h ⟨y, hy⟩

def toRingOfIntegers (k : Fld) (y : Zb) (hy : (y : Qb) ∈ k) : 𝓞 k :=
  ⟨⟨y, hy⟩, (isIntegral_algHom_iff (k.val.restrictScalars ℤ) Subtype.val_injective).1 y.2⟩

theorem coe_toRingOfIntegers (k : Fld) (y : Zb) (hy : (y : Qb) ∈ k) : (((toRingOfIntegers k y hy : 𝓞 k) : k) : Qb) = y := rfl

theorem under_eq {F L : Fld} (hFL : F ≤ L) (hF : TR F) {cx : G} (hc : AutomorphicRepresentationsGL.IsCx cx) {P P' : Ideal Zb}
    {j j' : Qb →+* Ql l} (hj : PadicHodge.Ind j P) (hj' : PadicHodge.Ind j' P') (b b' : Bool)
    (h : ∀ x : 𝓞 L, ‖j (if b then ((x : L) : Qb) else cx ((x : L) : Qb))‖ < 1 ↔
      ‖j' (if b' then ((x : L) : Qb) else cx ((x : L) : Qb))‖ < 1) :
    P.under (𝓞 F) = P'.under (𝓞 F) := by
  ext x
  show algebraMap (𝓞 F) Zb x ∈ P ↔ algebraMap (𝓞 F) Zb x ∈ P'
  rw [hj, hj']
  have hy : ((algebraMap (𝓞 F) Zb x : Zb) : Qb) ∈ F := (x : F).2
  have hc' := isCx_apply_of_totallyReal hF hc hy
  have := h (toRingOfIntegers L _ (hFL hy))
  simp only [coe_toRingOfIntegers] at this
  rw [hc'] at this
  simpa using this

theorem same_T {F L : Fld} (hFL : F ≤ L) (hF : TR F) {cx : G} (hc : AutomorphicRepresentationsGL.IsCx cx) {T : Finset (Ideal Zb)}
    (hT : PolarisedDeformation.GreenbergWilesCohomology.Reps F T) {P P' : Ideal Zb} (hP : P ∈ T) (hP' : P' ∈ T)
    {j j' : Qb →+* Ql l} (hj : PadicHodge.Ind j P) (hj' : PadicHodge.Ind j' P') (b b' : Bool)
    (h : ∀ x : 𝓞 L, ‖j (if b then ((x : L) : Qb) else cx ((x : L) : Qb))‖ < 1 ↔
      ‖j' (if b' then ((x : L) : Qb) else cx ((x : L) : Qb))‖ < 1) : P = P' := by
  have := hT.1 P hP
  have := hT.1 P' hP'
  obtain ⟨g, hg, e⟩ := trans_primes F P P' (under_eq hFL hF hc hj hj' b b' h)
  exact hT.2 P hP P' hP' ⟨g, hg, e⟩

end PlaceResidueDegrees
end ChangeOfWeight
end
end
section

open ChangeOfWeight NumberField CharactersWithLocalConditions AutomorphyLiftingStatement IsDedekindDomain
open scoped Classical Pointwise

noncomputable section
namespace ChangeOfWeight
namespace PlaceResidueDegrees
variable {l : ℕ} [Fact l.Prime]

theorem cPl_eq_self_of_norm_iff {L : Fld} [NumberField L] [IsCMField L] {cx : G} (hc : AutomorphicRepresentationsGL.IsCx cx) {P : Ideal Zb}
    {j j' : Qb →+* Ql l} (hj : PadicHodge.Ind j P) (hj' : PadicHodge.Ind j' P) (b : Bool) (w : HeightOneSpectrum (𝓞 L))
    (hw : ∀ x : 𝓞 L, x ∈ w.asIdeal ↔ ‖j (if b then ((x : L) : Qb) else cx ((x : L) : Qb))‖ < 1)
    (hw' : ∀ x : 𝓞 L, x ∈ w.asIdeal ↔ ‖j' (if !b then ((x : L) : Qb) else cx ((x : L) : Qb))‖ < 1) :
    AutomorphyLiftingStatement.conjPlace L w = w := by
  have key : ∀ z : Zb, ‖j z‖ < 1 ↔ ‖j' z‖ < 1 := fun z => (hj z).symm.trans (hj' z)
  have h1 : ∀ x : 𝓞 L, ((x : L) : Qb) = ((algebraMap (𝓞 L) Zb x : Zb) : Qb) := fun x => rfl
  have h2 : ∀ x : 𝓞 L, cx ((x : L) : Qb) = ((cx • algebraMap (𝓞 L) Zb x : Zb) : Qb) := fun x => (coe_smul cx (algebraMap (𝓞 L) Zb x)).symm
  have hcj : ∀ x : 𝓞 L, (((IsCMField.ringOfIntegersComplexConj L x : 𝓞 L) : L) : Qb) = cx ((x : L) : Qb) := by
    intro x
    rw [IsCMField.coe_ringOfIntegersComplexConj, isCx_apply_eq_complexConj₂ hc]
  apply HeightOneSpectrum.ext
  ext x
  show IsCMField.ringOfIntegersComplexConj L x ∈ w.asIdeal ↔ x ∈ w.asIdeal
  rw [hw, hw' x, hcj, isCx_apply_apply hc]
  cases b
  · simp only [Bool.false_eq_true, if_false, Bool.not_false, if_true]
    rw [h1, key]
  · simp only [if_true, Bool.not_true, Bool.false_eq_true, if_false]
    rw [h2, key]

def blockIntegerEmbedding (L : Fld) (cx : G) (b : Bool) : 𝓞 L →+* Zb :=
  if b then algebraMap (𝓞 L) Zb else (MulSemiringAction.toRingHom G Zb cx).comp (algebraMap (𝓞 L) Zb)

theorem gOf_coe (L : Fld) (cx : G) (b : Bool) (x : 𝓞 L) :
    ((blockIntegerEmbedding L cx b x : Zb) : Qb) = if b then ((x : L) : Qb) else cx ((x : L) : Qb) := by
  cases b
  · exact coe_smul cx (algebraMap (𝓞 L) Zb x)
  · rfl

def placeOfPrime₂ (L : Fld) [NumberField L] (cx : G) (P : Ideal Zb) [P.IsPrime] (b : Bool) (hl : (l : Zb) ∈ P) :
    HeightOneSpectrum (𝓞 L) where
  asIdeal := P.comap (blockIntegerEmbedding L cx b)
  isPrime := Ideal.comap_isPrime _ _
  ne_bot := by
    intro h0
    have : ((l : ℕ) : 𝓞 L) ∈ P.comap (blockIntegerEmbedding L cx b) := by rw [Ideal.mem_comap, map_natCast]; exact hl
    rw [h0, Ideal.mem_bot, Nat.cast_eq_zero] at this
    exact (Fact.out : l.Prime).ne_zero this

theorem mem_plOf_iff_norm_lt_one (L : Fld) [NumberField L] (cx : G) {P : Ideal Zb} [P.IsPrime] (b : Bool) (hl : (l : Zb) ∈ P)
    {j : Qb →+* Ql l} (hj : PadicHodge.Ind j P) (x : 𝓞 L) :
    x ∈ (placeOfPrime₂ L cx P b hl).asIdeal ↔ ‖j (if b then ((x : L) : Qb) else cx ((x : L) : Qb))‖ < 1 := by
  show blockIntegerEmbedding L cx b x ∈ P ↔ _
  rw [hj, gOf_coe]

theorem plOf_mem_ovP (L : Fld) [NumberField L] (cx : G) {P : Ideal Zb} [P.IsPrime] (b : Bool) (hl : (l : Zb) ∈ P) :
    placeOfPrime₂ L cx P b hl ∈ UnitaryTraceFormula.ovP L l := by
  show ((l : ℕ) : 𝓞 L) ∈ P.comap (blockIntegerEmbedding L cx b)
  rw [Ideal.mem_comap, map_natCast]
  exact hl

end PlaceResidueDegrees
end ChangeOfWeight
end
end
section

open ChangeOfWeight NumberField IsLocalRing CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing PolarisedDeformation FramedDeformation IsDedekindDomain
open AdelicSymplecticBasics (Fv)
open scoped Classical Pointwise

noncomputable section
namespace ChangeOfWeight
namespace PlaceResidueDegrees
variable {l : ℕ} [Fact l.Prime] {E : Cf l} {L : Fld} [NumberField L] [IsCMField L] {m : ℕ}
  {LA : Classicality.LocalDataAtPrime l (OE E) E} {pa : LA.V → AdelicSymplecticBasics.Pl L} {κa : ∀ v, LA.K v ≃+* Fv L (pa v)} {D : GlobalLiftingData l E m} {cx : G}

def primeOverPlace (hF : PlaceLocalFieldProperties LA pa κa D cx) (v : LA.V) : D.T := ⟨(hF.rep v).choose, (hF.rep v).choose_spec.1⟩
def blockOfPlace (hF : PlaceLocalFieldProperties LA pa κa D cx) (v : LA.V) : Bool := (hF.rep v).choose_spec.2.2.choose

theorem l_pT (hF : PlaceLocalFieldProperties LA pa κa D cx) (v : LA.V) : (l : Zb) ∈ (primeOverPlace hF v).1 := (hF.rep v).choose_spec.2.1

theorem cond_pT (hF : PlaceLocalFieldProperties LA pa κa D cx) (v : LA.V) (j : Qb →+* Ql l) (hj : PadicHodge.Ind j (primeOverPlace hF v).1) (x : 𝓞 L) :
    x ∈ (pa v).asIdeal ↔ ‖j (if blockOfPlace hF v then ((x : L) : Qb) else cx ((x : L) : Qb))‖ < 1 :=
  (hF.rep v).choose_spec.2.2.choose_spec j hj x

variable (j₀ : D.T → Bool → Qb →+* Ql l)

def embeddingOfPlace (hF : PlaceLocalFieldProperties LA pa κa D cx) (v : LA.V) : Qb →+* Ql l :=
  if blockOfPlace hF v then j₀ (primeOverPlace hF v) (blockOfPlace hF v) else (j₀ (primeOverPlace hF v) (blockOfPlace hF v)).comp (cx : Qb →+* Qb)

theorem embeddingOfPlace_apply (hF : PlaceLocalFieldProperties LA pa κa D cx) (v : LA.V) (x : Qb) :
    embeddingOfPlace j₀ hF v x = if blockOfPlace hF v then j₀ (primeOverPlace hF v) (blockOfPlace hF v) x else j₀ (primeOverPlace hF v) (blockOfPlace hF v) (cx x) := by
  unfold embeddingOfPlace
  split_ifs <;> rfl

theorem mem_asIdeal_iff_norm_embeddingOfPlace_lt_one (hj₀ : ∀ P : D.T, (l : Zb) ∈ P.1 → ∀ b, PadicHodge.Ind (j₀ P b) P.1) (hF : PlaceLocalFieldProperties LA pa κa D cx)
    (v : LA.V) (x : 𝓞 L) : x ∈ (pa v).asIdeal ↔ ‖embeddingOfPlace j₀ hF v ((x : L) : Qb)‖ < 1 := by
  rw [cond_pT hF v _ (hj₀ _ (l_pT hF v) (blockOfPlace hF v)), embeddingOfPlace_apply]
  split_ifs <;> rfl

theorem pT_uniq (hj₀ : ∀ P : D.T, (l : Zb) ∈ P.1 → ∀ b, PadicHodge.Ind (j₀ P b) P.1) (hOk : D.Ok) (hL : D.L = L)
    (hA : Classicality.IsLocA LA pa κa) (hc : AutomorphicRepresentationsGL.IsCx cx) (hF : PlaceLocalFieldProperties LA pa κa D cx) (P : D.T) (hl : (l : Zb) ∈ P.1)
    (b : Bool) : ∃! v, primeOverPlace hF v = P ∧ blockOfPlace hF v = b := by
  have hmax := hOk.reps.1 P.1 P.2
  have : P.1.IsPrime := hmax.isPrime
  obtain ⟨v, hv⟩ := (hA.mem (placeOfPrime₂ L cx P.1 b hl)).1 (plOf_mem_ovP L cx b hl)
  have hv' : ∀ x : 𝓞 L, x ∈ (pa v).asIdeal ↔ ‖j₀ P b (if b then ((x : L) : Qb) else cx ((x : L) : Qb))‖ < 1 := by
    intro x
    rw [← hv]
    exact mem_plOf_iff_norm_lt_one L cx b hl (hj₀ P hl b) x
  have hFL : D.F ≤ L := hL ▸ hOk.cm.le
  have hPT : primeOverPlace hF v = P := by
    apply Subtype.ext
    refine same_T hFL hOk.cm.tr hc hOk.reps (primeOverPlace hF v).2 P.2 (hj₀ _ (l_pT hF v) (blockOfPlace hF v)) (hj₀ P hl b)
      (blockOfPlace hF v) b fun x => ?_
    rw [← cond_pT hF v _ (hj₀ _ (l_pT hF v) (blockOfPlace hF v)), hv']
  refine ⟨v, ⟨hPT, ?_⟩, ?_⟩
  · by_contra hb
    have hb' : b = !blockOfPlace hF v := by cases b <;> cases h : blockOfPlace hF v <;> simp_all
    have hj1 : PadicHodge.Ind (j₀ (primeOverPlace hF v) (blockOfPlace hF v)) P.1 := hPT ▸ hj₀ _ (l_pT hF v) (blockOfPlace hF v)
    apply hA.spl v
    refine cPl_eq_self_of_norm_iff hc hj1 (hj₀ P hl b) (blockOfPlace hF v) (pa v) (cond_pT hF v _ (hj₀ _ (l_pT hF v) (blockOfPlace hF v))) ?_
    rw [← hb']
    exact hv'
  · rintro v' ⟨h1, h2⟩
    apply hA.inj
    apply HeightOneSpectrum.ext
    ext x
    rw [cond_pT hF v' _ (hj₀ _ (l_pT hF v') (blockOfPlace hF v')), h1, h2, hv']

end PlaceResidueDegrees
end ChangeOfWeight
end
end
section

open ChangeOfWeight NumberField CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing PolarisedDeformation
open scoped Classical

noncomputable section
namespace ChangeOfWeight
namespace PlaceResidueDegrees
variable {l : ℕ} [Fact l.Prime] {E : Cf l} {O : Type} [CommRing O] [Algebra O E] (LA : Classicality.LocalDataAtPrime l O E)

theorem finiteDimensional_localField (v : LA.V) : FiniteDimensional ℚ_[l] (LA.K v) := Module.Finite.of_basis (LA.bs v)

theorem finrankK (v : LA.V) : Module.finrank ℚ_[l] (LA.K v) = LA.d v := by
  rw [Module.finrank_eq_card_basis (LA.bs v), Fintype.card_fin]

def localEmbedding (v : LA.V) (e : {e // LA.pl e = v}) : LA.K v →ₐ[ℚ_[l]] Ql l := by
  obtain ⟨e, h⟩ := e
  subst h
  exact (IntermediateField.val E).comp (LA.τ e)

theorem localEmbedding_apply₂ (v : LA.V) (e : LA.Emb) (h : LA.pl e = v) (x : ∀ w, LA.K w) :
    localEmbedding LA v ⟨e, h⟩ (x v) = ((LA.τ e (x (LA.pl e)) : E) : Ql l) := by
  subst h
  rfl

theorem localEmbedding_injective (hinj : ∀ e e', LA.pl e = LA.pl e' → (∀ x : ∀ v, LA.K v, LA.τ e (x _) = LA.τ e' (x _)) → e = e')
    (v : LA.V) : Function.Injective (localEmbedding LA v) := by
  rintro ⟨e, he⟩ ⟨e', he'⟩ hEq
  apply Subtype.ext
  apply hinj e e' (he.trans he'.symm)
  intro x
  have := congrArg (fun f => f (x v)) hEq
  simp only [localEmbedding_apply₂] at this
  exact Subtype.ext this

theorem localEmbedding_bijective (hinj : ∀ e e', LA.pl e = LA.pl e' → (∀ x : ∀ v, LA.K v, LA.τ e (x _) = LA.τ e' (x _)) → e = e')
    (hcard : ∀ v, (Finset.univ.filter fun e => LA.pl e = v).card = LA.d v) (v : LA.V) :
    Function.Bijective (localEmbedding LA v) := by
  have := finiteDimensional_localField LA v
  rw [Fintype.bijective_iff_injective_and_card]
  refine ⟨localEmbedding_injective LA hinj v, ?_⟩
  rw [AlgHom.card, finrankK, Fintype.card_subtype, hcard]

theorem emb_ex (hinj : ∀ e e', LA.pl e = LA.pl e' → (∀ x : ∀ v, LA.K v, LA.τ e (x _) = LA.τ e' (x _)) → e = e')
    (hcard : ∀ v, (Finset.univ.filter fun e => LA.pl e = v).card = LA.d v) (ψ : ∀ w, LA.K w →ₐ[ℚ_[l]] Ql l)
    (v : LA.V) : ∃ e, LA.pl e = v ∧ ∀ y : LA.K (LA.pl e), ((LA.τ e y : E) : Ql l) = ψ (LA.pl e) y := by
  obtain ⟨⟨e, h⟩, he⟩ := (localEmbedding_bijective LA hinj hcard v).2 (ψ v)
  refine ⟨e, h, ?_⟩
  subst h
  intro y
  exact congrArg (fun f => f y) he

theorem emb_uniq (hinj : ∀ e e', LA.pl e = LA.pl e' → (∀ x : ∀ v, LA.K v, LA.τ e (x _) = LA.τ e' (x _)) → e = e')
    (ψ : ∀ w, LA.K w →ₐ[ℚ_[l]] Ql l) {e e' : LA.Emb} (h : LA.pl e = LA.pl e')
    (he : ∀ y : LA.K (LA.pl e), ((LA.τ e y : E) : Ql l) = ψ (LA.pl e) y)
    (he' : ∀ y : LA.K (LA.pl e'), ((LA.τ e' y : E) : Ql l) = ψ (LA.pl e') y) : e = e' := by
  apply hinj e e' h
  intro x
  apply Subtype.ext
  rw [he, he']
  exact congrArg (fun w => ψ w (x w)) h

end PlaceResidueDegrees
end ChangeOfWeight
end
end
