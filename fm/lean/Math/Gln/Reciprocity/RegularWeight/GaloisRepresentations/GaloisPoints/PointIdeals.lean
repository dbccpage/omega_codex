import Gln.Reciprocity.RegularWeight.HeckeAlgebras.TaylorWilesLevel.PatchedHeckeAlgebra
import Gln.ForMathlib.Compatibility.MemLp
import Gln.Reciprocity.RegularWeight.AutomorphicForms.AutomorphyLifting.CMFieldStatements
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.GaloisPoints.RepeatedRootDiscriminant
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.GaloisPoints.TorsionToGalois
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.PolarisedPair.Defs
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.AutomorphyLifting.SymmetricPairingHomomorphism
import Gln.Functoriality.SmallRank.GaloisRepresentations.Basics.FrobeniusEigenvalues
import Gln.Functoriality.SmallRank.PadicHodgeTheory.TameInertiaWeights.EmbeddingsKrasner
import Gln.Reciprocity.RegularWeight.Algebra.Polynomials.IntegralExtensionHomomorphism
import Gln.Reciprocity.RegularWeight.Heights.UnitaryReduction.MajorantBlocks
import Gln.Functoriality.SmallRank.RealGroups.LanglandsClassification.Main
import Gln.Functoriality.SmallRank.TraceFormula.OrbitalIntegrals.MatrixIntegrality
import Gln.Functoriality.SmallRank.Adeles.AdelicGroups.Topology
import Gln.Functoriality.SmallRank.Adeles.AdelicGroups.LocalField
import Gln.Functoriality.SmallRank.GaloisRepresentations.WeilDeligne.LocalParameters
import Gln.Functoriality.SmallRank.GaloisRepresentations.AutomorphyLifting.DoubleCosetCount
import Gln.Reciprocity.RegularWeight.Statements.WeightChange.AutomorphicDatum
section

open scoped Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing PolarisedDeformation IsLocalRing Filter MvPolynomial
open DerivedPatching (Cx cc)
open ArithmeticGroupCohomology (Level)
open TameTaylorWilesSystems (firstS)
set_option linter.unusedVariables false

noncomputable section
namespace NormFunctor.IdealProductCondition
variable {l : ℕ} [Fact l.Prime] {E : Cf l} {F : Type} [Field F] [NumberField F] {m q D : ℕ} {𝒢 Γ : Type}
  [Group 𝒢] [Group Γ] {K : Subgroup 𝒢} {I₀ : Type} {X₀ : I₀ → Multiset 𝒢} {Y : ∀ n, TaylorWilesLevelData E F m q n 𝒢 K X₀}
  {ι : Γ →* 𝒢} {d : ℕ} {W : Γ →* Matrix (Fin d) (Fin d) (OE E)} {U : Ultrafilter ℕ} {R : ℕ → Type}
  [∀ n, CommRing (R n)] [∀ n, MulSemiringAction (WQ q m) (R n)]
  (α : ∀ n, (Y n).PP →+* FixedPoints.subring (R n) (WQ q m)) (ψ : ∀ n, (Y n).T₁ →+* R n)

theorem upEq (e1 : ∀ n o, ψ n (C o) = α n (C (MvPowerSeries.C o)))
    (e2 : ∀ n i, ψ n (X (Sum.inl i)) = α n (X (Sum.inl i))) (n : ℕ) (p : MvPolynomial (Y n).I (OE E)) :
    ψ n (rename Sum.inl p) = (α n ((Y n).up p) : R n) := by
  have h := MvPolynomial.ringHom_ext (f := (ψ n).comp (rename Sum.inl).toRingHom)
    (g := (FixedPoints.subring (R n) (WQ q m)).subtype.comp ((α n).comp (Y n).up))
    (fun o => by simp [TaylorWilesLevelData.up, e1]) (fun i => by simp [TaylorWilesLevelData.up, e2])
  exact RingHom.congr_fun h p

theorem bCond (Dc : ∀ n, Cx (FixedPoints.subring (R n) (WQ q m))) (kapN b : ℕ → ℕ) {N₁ : ℕ} {κ : Type}
    [Fintype κ] (hU : (U : Filter ℕ) ≤ atTop) (hk : Tendsto kapN atTop atTop) (hb : ∀ n, b n ≤ n)
    (g : ∀ n, ℕ → MvPolynomial (Y n).I (OE E)) (J : κ → ∀ n, ℕ → Ideal (Y n).T₁)
    (hkill : ∀ n, ∀ b ≤ n, ∀ f ∈ (Ideal.span {rename Sum.inl (g n b)} * ∏ i, J i n b) ^ N₁, ∀ j,
      AnnihilatesLatticeCohomology (Y n).a₁ ι W (IntegersModPrimePow E b) j f) (𝔷 : ∀ n, Ideal (R n))
    (e1 : ∀ n o, ψ n (C o) = α n (C (MvPowerSeries.C o)))
    (e2 : ∀ n i, ψ n (X (Sum.inl i)) = α n (X (Sum.inl i)))
    (hK : ∀ n, 0 < kapN n → ∀ 𝔞 : Ideal (Y n).T₁, (∀ f ∈ 𝔞, ∀ j, AnnihilatesLatticeCohomology (Y n).a₁ ι W (IntegersModPrimePow E (b n)) j f) →
      ∀ x : FixedPoints.subring (R n) (WQ q m), (x : R n) ∈ 𝔞.map (ψ n) ⊔ 𝔷 n → ∀ j,
        (Fintype.card (WQ q m) : FixedPoints.subring (R n) (WQ q m)) * x ^ (D + 1) ∈ (Dc n).QuotientCohomologyAnnihilator ⊥ j)
    (𝔄 : Ideal (∀ n, FixedPoints.subring (R n) (WQ q m)))
    (hrad : ∀ f : ∀ n, FixedPoints.subring (R n) (WQ q m), (∀ᶠ n in (U : Filter ℕ), ∀ j, f n ∈ (Dc n).QuotientCohomologyAnnihilator ⊥ j) →
      f ∈ 𝔄.radical)
    (bs : κ → ∀ n, FixedPoints.subring (R n) (WQ q m))
    (hbs : ∀ i n, (bs i n : R n) ∈ (J i n (b n)).map (ψ n) ⊔ 𝔷 n) :
    ∃ c : ℕ, c ≠ 0 ∧ c * (TowerOccurrenceComparison.aProd α (fun n => (Y n).up (g n (b n))) * ∏ i, bs i) ∈ 𝔄.radical := by
  refine ⟨Fintype.card (WQ q m), Fintype.card_ne_zero, ?_⟩
  set y := TowerOccurrenceComparison.aProd α (fun n => (Y n).up (g n (b n))) * ∏ i, bs i
  have hf : ((Fintype.card (WQ q m) : ℕ) : ∀ n, FixedPoints.subring (R n) (WQ q m)) * y ^ (N₁ * (D + 1)) ∈
      𝔄.radical := by
    refine hrad _ ?_
    filter_upwards [hU (hk.eventually_ge_atTop 1)] with n hn j
    have hyn : (y n : R n) = ψ n (rename Sum.inl (g n (b n))) * ∏ i, (bs i n : R n) := by
      rw [upEq α ψ e1 e2]
      simp [y, TowerOccurrenceComparison.aProd, Finset.prod_apply]
    have hmem : ((y n ^ N₁ : FixedPoints.subring (R n) (WQ q m)) : R n) ∈
        ((Ideal.span {rename Sum.inl (g n (b n))} * ∏ i, J i n (b n)) ^ N₁).map (ψ n) ⊔ 𝔷 n := by
      have h1 : ψ n (rename Sum.inl (g n (b n))) ∈ (Ideal.span {rename Sum.inl (g n (b n))}).map (ψ n) ⊔ 𝔷 n :=
        Ideal.mem_sup_left (Ideal.mem_map_of_mem _ (Ideal.mem_span_singleton_self _))
      have h2 : ∏ i, (bs i n : R n) ∈ (∏ i, J i n (b n)).map (ψ n) ⊔ 𝔷 n :=
        PatchedHeckeIdealProducts.prodSup (ψ n) Finset.univ (fun i => J i n (b n)) (𝔷 n) (fun i => (bs i n : R n)) fun i _ => hbs i n
      have h3 := PatchedHeckeIdealProducts.powSup (PatchedHeckeIdealProducts.mulSup h1 h2) N₁
      rw [← Ideal.map_mul, ← Ideal.map_pow, ← hyn, ← SubmonoidClass.coe_pow] at h3
      exact h3
    have := hK n hn _ (hkill n (b n) (hb n)) _ hmem j
    simpa [pow_mul] using this
  refine (Ideal.radical_isRadical 𝔄) ⟨N₁ * (D + 1) + 1, ?_⟩
  have e : ((Fintype.card (WQ q m) : ℕ) * y : ∀ n, FixedPoints.subring (R n) (WQ q m)) ^ (N₁ * (D + 1) + 1) =
      ((Fintype.card (WQ q m) : ℕ) : ∀ n, FixedPoints.subring (R n) (WQ q m)) ^ (N₁ * (D + 1)) * y *
        (((Fintype.card (WQ q m) : ℕ) : ∀ n, FixedPoints.subring (R n) (WQ q m)) * y ^ (N₁ * (D + 1))) := by
    ring
  rw [e]
  exact 𝔄.radical.mul_mem_left _ hf
end NormFunctor.IdealProductCondition
end
end
section

open scoped Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing PolarisedDeformation IsLocalRing Filter MvPolynomial
open DerivedPatching (Cx cc)
open ArithmeticGroupCohomology (Level)
open TameTaylorWilesSystems (firstS)
set_option linter.unusedVariables false

noncomputable section
namespace NormFunctor.IdealProductTorsionPoint
variable {l : ℕ} [Fact l.Prime] {E : Cf l} {F : Type} [Field F] [NumberField F] {m q : ℕ} {𝒢 : Type}
  [Group 𝒢] {K : Subgroup 𝒢} {I₀ : Type} {X₀ : I₀ → Multiset 𝒢} {Y : ∀ n, TaylorWilesLevelData E F m q n 𝒢 K X₀}
  {U : Ultrafilter ℕ} {R : ℕ → Type} [∀ n, CommRing (R n)] [∀ n, MulSemiringAction (WQ q m) (R n)]
  (α : ∀ n, (Y n).PP →+* FixedPoints.subring (R n) (WQ q m)) (ψ : ∀ n, (Y n).T₁ →+* R n)

theorem torPt (hE : FiniteDimensional ℚ_[l] E) {κ : Type} (b : ℕ → ℕ) (J : κ → ∀ n, ℕ → Ideal (Y n).T₁)
    (t : ∀ n, Fin q × Fin m → (R n)ˣ) (𝔷 : ∀ n, Ideal (R n))
    (e1 : ∀ n o, ψ n (C o) = α n (C (MvPowerSeries.C o)))
    (e2 : ∀ n i, ψ n (X (Sum.inl i)) = α n (X (Sum.inl i)))
    (e3 : ∀ n s, ψ n (X (Sum.inr (Sum.inl s))) - (1 + (α n (C (etaVariable E s.1)) : R n) * ((t n s)⁻¹ : (R n)ˣ)) ∈ 𝔷 n)
    (e4 : ∀ n (s : Fin q × Fin m), ψ n (X (Sum.inr (Sum.inr s))) =
      ∏ i ∈ firstS m (s.2.val + 1), (t n (s.1, i) : R n))
    (e5 : ∀ n (s : Fin q × Fin m), (α n (X (Sum.inr s)) : R n) = elementarySymmetricValue (fun i => (t n (s.1, i) : R n)) (s.2.val + 1))
    (z : (∀ n, (Y n).PP) →+* Ql l) (hz0 : ∀ o : OE E, z (constantLevelPolyPiHom Y (MvPowerSeries.C o)) = o) (i : κ) (E' : Cf l)
    (zz : (∀ n, R n) →+* OE E') (hEE : E ≤ E') (fd' : FiniteDimensional ℚ_[l] E')
    (hzz : ∀ f, (zz (fun n => (TowerOccurrenceComparison.aProd α f n : R n)) : Ql l) = z f)
    (hx : ∀ k : ℕ, ∃ S ∈ U, ∃ x : ∀ n ∈ S, R n →+* OE E' ⧸ Ideal.span {(l : OE E') ^ k},
      (∀ n hn, (J i n (b n)).map (ψ n) ⊔ 𝔷 n ≤ RingHom.ker (x n hn)) ∧
      ∀ f, ∀ᶠ n in (U : Filter ℕ), ∀ hn : n ∈ S, x n hn (f n) = Ideal.Quotient.mk _ (zz f)) :
    TorPt Y U (fun n => J i n (b n)) z := by
  let AR : (∀ n, (Y n).PP) →+* ∀ n, R n :=
    RingHom.pi fun n => (FixedPoints.subring (R n) (WQ q m)).subtype.comp ((α n).comp (Pi.evalRingHom _ n))
  let tt : Fin q × Fin m → (∀ n, R n)ˣ := fun s =>
    ⟨fun n => t n s, fun n => ((t n s)⁻¹ : (R n)ˣ), funext fun n => (t n s).mul_inv, funext fun n => (t n s).inv_mul⟩
  let tU : Fin q × Fin m → (OE E')ˣ := fun s => Units.map zz.toMonoidHom (tt s)
  refine ⟨E', hEE, zz.comp AR, tU, fd', hzz, fun s => ?_, fun k => ?_⟩
  · have h1 : AR (fun n => X (Sum.inr s)) = elementarySymmetricValue (fun i => ((tt (s.1, i) : (∀ n, R n)ˣ) : ∀ n, R n)) (s.2.val + 1) :=
      funext fun n => by
        have h2 := PatchedHeckeIdealProducts.map_esymm_fin₃ (Pi.evalRingHom R n) (fun i => ((tt (s.1, i) : (∀ n, R n)ˣ) : ∀ n, R n)) (s.2.val + 1)
        rw [Pi.evalRingHom_apply] at h2
        rw [h2]
        exact e5 n s
    rw [RingHom.comp_apply, h1, PatchedHeckeIdealProducts.map_esymm_fin₃]
    rfl
  obtain ⟨S, hS, x, hJ, hev⟩ := hx k
  obtain ⟨T, hT⟩ := PatchedHeckeIdealProducts.homEq hE k
  have A1 : ∀ᶠ n in (U : Filter ℕ), ∀ hn : n ∈ S, ∀ o ∈ T,
      x n hn (ψ n (C o)) = Ideal.Quotient.mk _ (incO hEE o) := by
    have := (Filter.eventually_all_finset T).2 fun o _ => hev (AR (constantLevelPolyPiHom Y (MvPowerSeries.C o)))
    filter_upwards [this] with n hn hS' o ho
    have e : zz (AR (constantLevelPolyPiHom Y (MvPowerSeries.C o))) = incO hEE o := Subtype.ext ((hzz _).trans (hz0 o))
    rw [e1, ← e]
    exact hn o ho hS'
  have A2 : ∀ᶠ n in (U : Filter ℕ), ∀ hn : n ∈ S, ∀ s, x n hn (ψ n (X (Sum.inr (Sum.inl s)))) =
      Ideal.Quotient.mk _ (1 + (zz.comp AR) (constantLevelPolyPiHom Y (etaVariable E s.1)) * ((tU s)⁻¹ : (OE E')ˣ)) := by
    have := Filter.eventually_all.2 fun s : Fin q × Fin m =>
      hev (1 + AR (constantLevelPolyPiHom Y (etaVariable E s.1)) * (((tt s)⁻¹ : (∀ n, R n)ˣ) : ∀ n, R n))
    filter_upwards [this] with n hn hS' s
    have h0 := hJ n hS' (Ideal.mem_sup_right (e3 n s))
    rw [RingHom.mem_ker, map_sub, sub_eq_zero] at h0
    rw [h0]
    have h1 := hn s hS'
    simp only [map_add, map_one, map_mul] at h1
    simp only [RingHom.comp_apply]
    exact h1
  have A3 : ∀ᶠ n in (U : Filter ℕ), ∀ hn : n ∈ S, ∀ s : Fin q × Fin m, x n hn (ψ n (X (Sum.inr (Sum.inr s)))) =
      Ideal.Quotient.mk _ (∏ i ∈ firstS m (s.2.val + 1), (tU (s.1, i) : OE E')) := by
    have := Filter.eventually_all.2 fun s : Fin q × Fin m =>
      hev (∏ i ∈ firstS m (s.2.val + 1), ((tt (s.1, i) : (∀ n, R n)ˣ) : ∀ n, R n))
    filter_upwards [this] with n hn hS' s
    have h1 := hn s hS'
    rw [map_prod, Finset.prod_apply] at h1
    rw [e4]
    exact h1
  let S' : Set ℕ := {n | ∃ hn : n ∈ S, (∀ o ∈ T, x n hn (ψ n (C o)) = Ideal.Quotient.mk _ (incO hEE o)) ∧
    (∀ s, x n hn (ψ n (X (Sum.inr (Sum.inl s)))) =
      Ideal.Quotient.mk _ (1 + (zz.comp AR) (constantLevelPolyPiHom Y (etaVariable E s.1)) * ((tU s)⁻¹ : (OE E')ˣ))) ∧
    ∀ s : Fin q × Fin m, x n hn (ψ n (X (Sum.inr (Sum.inr s)))) =
      Ideal.Quotient.mk _ (∏ i ∈ firstS m (s.2.val + 1), (tU (s.1, i) : OE E'))}
  have hS' : S' ∈ U := by
    filter_upwards [hS, A1, A2, A3] with n h0 h1 h2 h3 using ⟨h0, h1 h0, h2 h0, h3 h0⟩
  have hlk : ((l : OE E' ⧸ Ideal.span {(l : OE E') ^ k})) ^ k = 0 := by
    rw [← map_natCast (Ideal.Quotient.mk _), ← map_pow, Ideal.Quotient.eq_zero_iff_mem]
    exact Ideal.mem_span_singleton_self _
  refine ⟨S', hS', fun n hn => (x n hn.1).comp (ψ n), fun n hn => ⟨fun f hf => ?_, fun o => ?_,
    hn.2.2.1, hn.2.2.2⟩, fun i' => ?_⟩
  · exact hJ n hn.1 (Ideal.mem_sup_left (Ideal.mem_map_of_mem _ hf))
  · have := hT _ ((x n hn.1).comp ((ψ n).comp C)) ((Ideal.Quotient.mk _).comp (incO hEE)) hlk
      fun o ho => hn.2.1 o ho
    exact RingHom.congr_fun this o
  · filter_upwards [hev (AR fun n => X (Sum.inl (i' n)))] with n h hn
    rw [RingHom.comp_apply, e2]
    exact h hn.1
end NormFunctor.IdealProductTorsionPoint
end
end
section

open scoped Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing PolarisedDeformation IsLocalRing Filter MvPolynomial
open DerivedPatching (Cx cc)
open ArithmeticGroupCohomology (Level)
open TameTaylorWilesSystems (firstS)
set_option linter.unusedVariables false

noncomputable section
namespace NormFunctor.MapToZeroRing
def toZero (A B : Type) [CommRing A] [CommRing B] (h : ∀ x y : B, x = y) : A →+* B where
  toFun _ := 0
  map_one' := h _ _
  map_mul' _ _ := h _ _
  map_zero' := rfl
  map_add' _ _ := h _ _
end NormFunctor.MapToZeroRing

theorem NormFunctor.C.midM (h1 : NormFunctor.C.OneLev) (h2 : NormFunctor.C.AbstractAutomorphicPatching) (h3 : NormFunctor.C.PointsWithFiniteIdealFamilies) : NormFunctor.C.Mid := by
  intro l _ E F _ _ m q D N₁ 𝒢 Γ _ _ K I₀ X₀ Y a₀ ι d W U κ _ _ g J hE hm hU hsys hfin hfinQ hkill
  obtain ⟨G, hG⟩ := h1 l E m q D hE hm
  choose b₀ hb₀ using hG
  obtain ⟨B, hB, hBge⟩ : ∃ B : ℕ → ℕ, (∀ k, k ≤ B k) ∧ ∀ k (h : 0 < k), b₀ k h ≤ B k :=
    ⟨fun k => if h : 0 < k then max k (b₀ k h) else k,
      fun k => by dsimp only; split_ifs with h; exacts [le_max_left _ _, le_rfl],
      fun k h => by dsimp only; rw [dif_pos h]; exact le_max_right _ _⟩
  choose n₀ hn₀ using hb₀
  obtain ⟨N, hBN, hNge⟩ : ∃ N : ℕ → ℕ, (∀ k, B k ≤ N k) ∧ ∀ k (h : 0 < k), n₀ k h (B k) (hBge k h) ≤ N k :=
    ⟨fun k => if h : 0 < k then max (B k) (n₀ k h (B k) (hBge k h)) else B k,
      fun k => by dsimp only; split_ifs with h; exacts [le_max_left _ _, le_rfl],
      fun k h => by dsimp only; rw [dif_pos h]; exact le_max_right _ _⟩
  have key : ∀ n, ∃ (R : Type) (_ : CommRing R) (_ : MulSemiringAction (WQ q m) R)
      (α : (Y n).PP →+* FixedPoints.subring R (WQ q m)) (ψ : (Y n).T₁ →+* R) (t : Fin q × Fin m → Rˣ)
      (𝔷 : Ideal R) (γ : Fin G → R) (Dc : Cx (FixedPoints.subring R (WQ q m))),
      Submodule.span (FixedPoints.subring R (WQ q m)) (Set.range γ) = ⊤ ∧
      (∀ o, ψ (C o) = α (C (MvPowerSeries.C o))) ∧ (∀ i, ψ (X (Sum.inl i)) = α (X (Sum.inl i))) ∧
      (∀ s, ψ (X (Sum.inr (Sum.inl s))) - (1 + (α (C (etaVariable E s.1)) : R) * ((t s)⁻¹ : Rˣ)) ∈ 𝔷) ∧
      (∀ s : Fin q × Fin m, ψ (X (Sum.inr (Sum.inr s))) = ∏ i ∈ firstS m (s.2.val + 1), (t (s.1, i) : R)) ∧
      (∀ s : Fin q × Fin m, (α (X (Sum.inr s)) : R) = elementarySymmetricValue (fun i => (t (s.1, i) : R)) (s.2.val + 1)) ∧
      (0 < PatchedHeckeIdealProducts.greatestIndexLe N n → TermsFreeOverQuotient Dc (α.comp C) (maximalIdeal (PS E (q * 1)) ^ PatchedHeckeIdealProducts.greatestIndexLe N n) ∧
        (∀ j, Nonempty (Dc.H ((maximalIdeal (PS E (q * 1))).map (α.comp C)) j ≃
          AutomorphicCohomology.coefficientCohomology (Level.triv (OE E) K).scalarHeckeAction (latticeRepBaseChange W (IntegersModMaximalPow E 1)) ι j)) ∧
        (∀ r ≤ PatchedHeckeIdealProducts.greatestIndexLe N n, ∀ j f, α f ∈ Dc.QuotientCohomologyAnnihilator ((augmentationSupMaximalPow E (q * 1) r).map (α.comp C)) j ↔
          AnnihilatesLatticeCohomology a₀ ι W (IntegersModMaximalPow E r) j ((Y n).β f)) ∧
        ∀ 𝔞 : Ideal (Y n).T₁, (∀ f ∈ 𝔞, ∀ j, AnnihilatesLatticeCohomology (Y n).a₁ ι W (IntegersModPrimePow E (PatchedHeckeIdealProducts.bLev B N n)) j f) →
          ∀ x : FixedPoints.subring R (WQ q m), (x : R) ∈ 𝔞.map ψ ⊔ 𝔷 → ∀ j,
            (Fintype.card (WQ q m) : FixedPoints.subring R (WQ q m)) * x ^ (D + 1) ∈ Dc.QuotientCohomologyAnnihilator ⊥ j) := by
    intro n
    by_cases hk : 0 < PatchedHeckeIdealProducts.greatestIndexLe N n
    · have hb : PatchedHeckeIdealProducts.bLev B N n = B (PatchedHeckeIdealProducts.greatestIndexLe N n) := if_pos hk
      have hn : n₀ (PatchedHeckeIdealProducts.greatestIndexLe N n) hk (B (PatchedHeckeIdealProducts.greatestIndexLe N n)) (hBge _ hk) ≤ n :=
        (hNge _ hk).trans (PatchedHeckeIdealProducts.kapNSpec N n hk)
      obtain ⟨R, iR, aR, α, ψ, t, 𝔷, γ, Dc, c1, c2, c3, c4, c5, c6, c7, c8, c9, c10⟩ :=
        hn₀ (PatchedHeckeIdealProducts.greatestIndexLe N n) hk (B (PatchedHeckeIdealProducts.greatestIndexLe N n)) (hBge _ hk) n hn F 𝒢 Γ K I₀ X₀ (Y n) a₀ ι d W hsys hfin (hfinQ n)
      rw [hb]
      exact ⟨R, iR, aR, α, ψ, t, 𝔷, γ, Dc, c1, c2, c3, c4, c5, c6, fun _ => ⟨c7, c8, c9, c10⟩⟩
    · let act : MulSemiringAction (WQ q m) PUnit :=
        { smul := fun _ x => x, one_smul := fun _ => rfl, mul_smul := fun _ _ _ => rfl, smul_zero := fun _ => rfl,
          smul_add := fun _ _ _ => rfl, smul_one := fun _ => rfl, smul_mul := fun _ _ _ => rfl }
      have hs : ∀ x y : FixedPoints.subring PUnit (WQ q m), x = y := fun x y => Subtype.ext (Subsingleton.elim _ _)
      refine ⟨PUnit, inferInstance, act, MapToZeroRing.toZero _ _ hs, MapToZeroRing.toZero _ _ fun x y => Subsingleton.elim x y,
        fun _ => 1, ⊤, fun _ => 0, { X := fun _ => PUnit, d := fun _ => 0, sq := fun _ _ => rfl },
        eq_top_iff.2 fun x _ => by rw [Subsingleton.elim x 0]; exact Submodule.zero_mem _,
        fun _ => Subsingleton.elim _ _, fun _ => Subsingleton.elim _ _, fun _ => Submodule.mem_top,
        fun _ => Subsingleton.elim _ _, fun _ => Subsingleton.elim _ _, fun h => absurd h hk⟩
  choose R iR aR α ψ t 𝔷 γ Dc e6 e1 e2 e3 e4 e5 hgood using key
  obtain ⟨𝔄, hfi, hin, hrad, c1, c2, c3, c4⟩ := TowerOccurrenceComparison.exists_ideal_normComplexTower_mem_radical α Dc (PatchedHeckeIdealProducts.greatestIndexLe N) h2 hE hU (PatchedHeckeIdealProducts.kapNTend N) hfin
    (fun n h => (hgood n h).1) (fun n h => (hgood n h).2.1) (fun n h => (hgood n h).2.2.1)
  refine ⟨PatchedHeckeIdealProducts.bLev B N, (𝔄.comap (TowerOccurrenceComparison.aProd α)).radical, PatchedHeckeIdealProducts.bLevTend B N hB, PatchedHeckeIdealProducts.bLevLe B N hBN, c1, c2, c3, c4,
    fun z hz0 hzk hzg => ?_⟩
  have hs : (TowerOccurrenceComparison.aProd α).comp (constantLevelPolyPiHom Y) = RingHom.pi fun n => (α n).comp C := RingHom.ext fun _ => rfl
  obtain ⟨i, E', zz, hEE, fd', hzz, hx⟩ := h3 l E (q * 1) U (WQ q m) R (fun n => (α n).comp C) 𝔄 κ
    (fun i n => (J i n (PatchedHeckeIdealProducts.bLev B N n)).map (ψ n) ⊔ 𝔷 n) G γ ((n : ℕ) → (Y n).PP) (constantLevelPolyPiHom Y) (TowerOccurrenceComparison.aProd α)
    (fun n => (Y n).up (g n (PatchedHeckeIdealProducts.bLev B N n))) z hE hs hfi hin e6
    (fun bs hbs => IdealProductCondition.bCond α ψ Dc (PatchedHeckeIdealProducts.greatestIndexLe N) (PatchedHeckeIdealProducts.bLev B N) hU (PatchedHeckeIdealProducts.kapNTend N) (PatchedHeckeIdealProducts.bLevLe B N hBN) g J hkill 𝔷
      e1 e2 (fun n h => (hgood n h).2.2.2) 𝔄 hrad bs hbs) hz0 (Ideal.le_radical.trans hzk) hzg
  exact ⟨i, IdealProductTorsionPoint.torPt α ψ hE (PatchedHeckeIdealProducts.bLev B N) J t 𝔷 e1 e2 e3 e4 e5 z hz0 i E' zz hEE fd' hzz hx⟩
end
end
section

open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing PolarisedDeformation Filter MvPolynomial

noncomputable section
namespace NormFunctor.HeckeSystemNearness
variable {l : ℕ} [Fact l.Prime] {E : Cf l} {F : Type} [Field F] [NumberField F] {m q : ℕ} {𝒢 : Type} [Group 𝒢]
  {K : Subgroup 𝒢} {I₀ : Type} {X₀ : I₀ → Multiset 𝒢} {Y : ∀ n, TaylorWilesLevelData E F m q n 𝒢 K X₀} (θ' : I₀ → OE E)

theorem aeval_beta_C (n : ℕ) (a : PS E (q * 1)) :
    aeval θ' ((Y n).β (C a)) = DerivedPatching.cc E (q * 1) a := by
  simp [TaylorWilesLevelData.β]

theorem aeval_beta_inl (n : ℕ) (a : (Y n).I) : aeval θ' ((Y n).β (X (Sum.inl a))) = θ' ((Y n).inj a) := by
  simp [TaylorWilesLevelData.β]

theorem aeval_beta_inr (n : ℕ) (z : Fin q × Fin m) :
    aeval θ' ((Y n).β (X (Sum.inr z))) = θ' ((Y n).sph z) := by
  simp [TaylorWilesLevelData.β]

theorem aeval_beta_up (n : ℕ) (g : MvPolynomial (Y n).I (OE E)) :
    aeval θ' ((Y n).β ((Y n).up g)) = aeval (θ' ∘ (Y n).inj) g := by
  induction g using MvPolynomial.induction_on with
  | C a => simp [TaylorWilesLevelData.β, TaylorWilesLevelData.up, DerivedPatching.cc]
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p i hp => simp only [map_mul, hp]; simp [TaylorWilesLevelData.β, TaylorWilesLevelData.up]

variable {U : Ultrafilter ℕ} {y' : (∀ n, (Y n).PP) →+* OE E}
  (hlim : ∀ f, Tendsto (fun n => ((aeval θ' ((Y n).β (f n)) : OE E) : Ql l)) (U : Filter ℕ) (nhds (y' f : Ql l)))
include hlim

theorem y_sig (a : PS E (q * 1)) : y' (constantLevelPolyPiHom Y a) = DerivedPatching.cc E (q * 1) a := by
  have h := hlim (constantLevelPolyPiHom Y a)
  have e : (fun n => ((aeval θ' ((Y n).β (constantLevelPolyPiHom Y a n)) : OE E) : Ql l)) = fun _ => ((DerivedPatching.cc E (q * 1) a : OE E) : Ql l) := by
    funext n; exact congrArg _ (aeval_beta_C θ' n a)
  rw [e] at h
  exact Subtype.ext (tendsto_nhds_unique h tendsto_const_nhds)

theorem y_const (o : OE E) : y' (constantLevelPolyPiHom Y (MvPowerSeries.C o)) = o := by
  rw [y_sig θ' hlim]; simp [DerivedPatching.cc]

theorem y_eta (i : Fin q) : y' (constantLevelPolyPiHom Y (etaVariable E i)) = 0 := by
  rw [y_sig θ' hlim]; simp [DerivedPatching.cc, etaVariable]

theorem z_close {ε₁ : ℝ} (z : (∀ n, (Y n).PP) →+* Ql l) (hz : ∀ o : OE E, z (constantLevelPolyPiHom Y (MvPowerSeries.C o)) = o)
    (hzy : ∀ f, y' f = 0 → ‖z f‖ ≤ ε₁) (f : ∀ n, (Y n).PP) : ‖z f - y' f‖ ≤ ε₁ := by
  have h := hzy (f - constantLevelPolyPiHom Y (MvPowerSeries.C (y' f))) (by rw [map_sub, y_const θ' hlim, sub_self])
  rwa [map_sub, hz] at h

theorem y_norm_ge {c : ℝ} (f : ∀ n, (Y n).PP) (h : ∀ n, c ≤ ‖((aeval θ' ((Y n).β (f n)) : OE E) : Ql l)‖) :
    c ≤ ‖(y' f : Ql l)‖ :=
  (isClosed_le continuous_const continuous_norm).mem_of_tendsto (hlim f) (Eventually.of_forall h)

theorem y_near {δ : ℝ} (hδ : 0 < δ) (f : ∀ n, (Y n).PP) :
    ∀ᶠ n in (U : Filter ℕ), ‖((aeval θ' ((Y n).β (f n)) : OE E) : Ql l) - y' f‖ < δ := by
  have := (Metric.tendsto_nhds.1 (hlim f)) δ hδ
  simpa [dist_eq_norm] using this

end NormFunctor.HeckeSystemNearness
end
end
section

open scoped Matrix Classical NumberField
open CharactersWithLocalConditions LocalLiftingRing IsLocalRing NumberField Filter MvPolynomial
open AutomorphyLiftingStatement hiding Pl
open PolarisedDeformation hiding IsAttachedIntegerExponent hp hf Rg Known Out Res
open ArithmeticGroupCohomology (GLa)
open FramedDeformation (Trc HasRepresentativeNear TaylorWilesPrimes)

noncomputable section
namespace NormFunctor.C

theorem galStepM : NormFunctor.C.GalStep := by
  intro hGr hGal L _ _ m l _ E D R' 𝒯 C₀ J S d q s N₁ cg W θ' ε' Kf b Q Y g 𝔍 Iw Cw U δ₀ y' Dn ix hOk hnp hL hF
    hblk hTrT hExistsGaloisClosureFrobenius hV hU hb hε' hδ₀ hTV hlev hlim hDn hne ε hε
  subst hL
  obtain ⟨K₀, hK₀⟩ := exists_pow_lt_of_lt_one hδ₀ (InjectivityOfNearRoots.norm_l_lt (l := l))
  have hc₀ : 0 < ‖(l : Ql l)‖ ^ K₀ := pow_pos InjectivityOfNearRoots.norm_l_pos _
  set ε₀ := min ε (min (1 / 2) (‖(l : Ql l)‖ ^ K₀)) with hε₀def
  have hε₀ : 0 < ε₀ := lt_min hε (lt_min (by norm_num) hc₀)
  have hε₀1 : ε₀ < 1 := (min_le_right _ _).trans_lt ((min_le_left _ _).trans_lt (by norm_num))
  have hε₀c : ε₀ ≤ ‖(l : Ql l)‖ ^ K₀ := (min_le_right _ _).trans (min_le_right _ _)
  have hεp := hε' ε₀ hε₀
  have hcg : 0 < ‖(l : Ql l)‖ ^ cg := pow_pos InjectivityOfNearRoots.norm_l_pos _
  set ε₁ := min (ε' ε₀ / 2) (‖(l : Ql l)‖ ^ cg / 2) with hε₁def
  have hε₁ : 0 < ε₁ := lt_min (by linarith) (by linarith)
  have hε₁a : 2 * ε₁ ≤ ε' ε₀ := by have := min_le_left (ε' ε₀ / 2) (‖(l : Ql l)‖ ^ cg / 2); linarith
  have hε₁b : ε₁ < ‖(l : Ql l)‖ ^ cg := by
    have := min_le_right (ε' ε₀ / 2) (‖(l : Ql l)‖ ^ cg / 2); linarith
  refine ⟨ε₁, hε₁, fun z hz hzy => ⟨?_, fun i hT => ?_⟩⟩
  · intro h0
    have h1 := HeckeSystemNearness.z_close θ' hlim z hz hzy (fun n => (Y n).up (g n))
    have h2 : ‖(l : Ql l)‖ ^ cg ≤ ‖(y' (fun n => (Y n).up (g n)) : Ql l)‖ :=
      HeckeSystemNearness.y_norm_ge θ' hlim _ fun n => by rw [HeckeSystemNearness.aeval_beta_up]; exact (hlev n).2.2.1.1
    rw [h0, zero_sub, norm_neg] at h1
    linarith
  · obtain ⟨E', hE, z', t, hfd, hz', ht, htor⟩ := hT
    have hClos' : LimitClosureCondition (bothBlocksCondition 𝒯) C₀ D.pol D.F D.L (fun g => D.a g) := by rw [eq_false hnp]; exact hExistsGaloisClosureFrobenius
    set η : Fin q → OE E' := fun i => z' (constantLevelPolyPiHom Y (etaVariable E i)) with hηdef
    set xg : (ℕ → G) → OE E' := fun γ => z' fun n => ix n (γ n) with hxgdef
    have hclose : ∀ f, ‖((z' f : OE E') : Ql l) - y' f‖ ≤ ε₁ := fun f => by
      rw [hz']; exact HeckeSystemNearness.z_close θ' hlim z hz hzy f
    have hbk : ∀ k, ∀ᶠ n in (U : Filter ℕ), k ≤ b n := fun k => hU (hb.eventually (eventually_ge_atTop k))
    have hesy : ∀ᶠ n in (U : Filter ℕ), ∀ zz : Fin q × Fin m,
        ‖((elementarySymmetricValue (fun a => (t (zz.1, a) : OE E')) (zz.2.val + 1) : OE E') : Ql l) - θ' ((Y n).sph zz)‖ ≤ ε' ε₀ := by
      refine eventually_all.2 fun zz => ?_
      filter_upwards [HeckeSystemNearness.y_near θ' hlim hε₁ (fun n => X (Sum.inr zz))] with n hn
      rw [HeckeSystemNearness.aeval_beta_inr] at hn
      rw [← ht zz]
      have h3 := hclose (fun n => X (Sum.inr zz))
      calc _ ≤ ‖((z' (fun n => X (Sum.inr zz)) : OE E') : Ql l) - y' (fun n => X (Sum.inr zz))‖ +
            ‖(y' (fun n => X (Sum.inr zz)) : Ql l) - θ' ((Y n).sph zz)‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
        _ ≤ ε' ε₀ := by rw [norm_sub_rev ((y' _ : OE E) : Ql l)]; linarith
    have hdel : ∀ zz : Fin q × Fin m, ‖((1 + η zz.1 * ((t zz)⁻¹ : (OE E')ˣ) : OE E') : Ql l) - 1‖ ≤ ε' ε₀ := by
      intro zz
      have h1 : ‖((η zz.1 : OE E') : Ql l)‖ ≤ ε₁ := by
        rw [hηdef, hz']; exact hzy _ (HeckeSystemNearness.y_eta θ' hlim _)
      have h2 : ‖((((t zz)⁻¹ : (OE E')ˣ) : OE E') : Ql l)‖ ≤ 1 :=
        (InjectivityOfNearRoots.mem_padicClosureIntegers_iff _).1 (Subring.mem_inf.1 (((t zz)⁻¹ : (OE E')ˣ) : OE E').2).2
      have e : ((1 + η zz.1 * ((t zz)⁻¹ : (OE E')ˣ) : OE E') : Ql l) - 1 =
          ((η zz.1 : OE E') : Ql l) * ((((t zz)⁻¹ : (OE E')ˣ) : OE E') : Ql l) := by
        push_cast; ring
      rw [e, norm_mul]
      calc _ ≤ ε₁ * 1 := mul_le_mul h1 h2 (norm_nonneg _) hε₁.le
        _ ≤ ε' ε₀ := by linarith
    have lev : ∀ K', ∃ S' ∈ U, ∃ x : ∀ n ∈ S', (Y n).T₁ →+* IntegersModPrimePow E' (max (Kf ε₀ K') K'),
        (∀ a : ∀ n, (Y n).I, ∀ᶠ n in (U : Filter ℕ), ∀ hn : n ∈ S',
          x n hn (X (Sum.inl (a n))) = Ideal.Quotient.mk _ (z' fun n => X (Sum.inl (a n)))) ∧
        ∀ᶠ n in (U : Filter ℕ), ∃ hn : n ∈ S', ∃ ρ : G → Matrix (Fin m) (Fin m) (Trc E' K'),
          TorsionRepOfLevel D.L D.T R' 𝒯 (Q n) ε₀ (fun z => mkT E' K' (t z : OE E'))
            (fun z => mkT E' K' (1 + η z.1 * ((t z)⁻¹ : (OE E')ˣ))) ρ ∧
          ∀ a P φ, ((Y n).inj a).1.1 ∈ Cw → ((Y n).inj a).2.val = 0 → TameTaylorWilesSystems.Ov ((Y n).inj a).1.1 P → IsFrob D.L P φ →
            Cmn (x n hn (X (Sum.inl a))) (ρ φ⁻¹).trace := by
      intro K'
      obtain ⟨S', hS', x, hx1, hx2⟩ := htor (max (Kf ε₀ K') K')
      refine ⟨S', hS', x, hx2, ?_⟩
      have hall : ∀ᶠ n in (U : Filter ℕ), ∀ a : (Y n).I, ∀ hn : n ∈ S',
          HasRepresentativeNear (ε' ε₀) (x n hn (X (Sum.inl a))) (θ' ((Y n).inj a)) := by
        refine UltrafilterUniformChoice.all_good U hne (fun n a => ∀ hn : n ∈ S', HasRepresentativeNear (ε' ε₀) (x n hn (X (Sum.inl a)))
          (θ' ((Y n).inj a))) fun a => ?_
        filter_upwards [hx2 a, HeckeSystemNearness.y_near θ' hlim hε₁ (fun n => X (Sum.inl (a n)))] with n hn1 hn2 hn
        refine ⟨z' fun n => X (Sum.inl (a n)), (hn1 hn).symm, ?_⟩
        rw [HeckeSystemNearness.aeval_beta_inl] at hn2
        have h3 := hclose (fun n => X (Sum.inl (a n)))
        calc _ ≤ ‖((z' (fun n => X (Sum.inl (a n))) : OE E') : Ql l) - y' (fun n => X (Sum.inl (a n)))‖ +
              ‖(y' (fun n => X (Sum.inl (a n))) : Ql l) - θ' ((Y n).inj (a n))‖ :=
            norm_sub_le_norm_sub_add_norm_sub _ _ _
          _ ≤ ε' ε₀ := by rw [norm_sub_rev ((y' _ : OE E) : Ql l)]; linarith
      filter_upwards [hS', hall, hesy, hbk (max (Kf ε₀ K') K')] with n hnS hna hne' hnb
      obtain ⟨hJ, hC, hd, hu⟩ := hx1 n hnS
      obtain ⟨ρ, hρ, hc⟩ := (hlev n).2.2.1.2.2 i ε₀ (max (Kf ε₀ K') K') K' E' hE (x n hnS)
        (fun z => (t z : OE E')) (fun z => 1 + η z.1 * ((t z)⁻¹ : (OE E')ˣ)) hε₀ (le_max_left _ _) hnb hfd hJ hC
        (fun z => (t z).isUnit) hd hu (fun a => hna a hnS) hdel hne'
      exact ⟨hnS, ρ, hρ, hc⟩
    have hinj : ∀ i, Function.Injective fun s => t (i, s) := by
      intro j
      obtain ⟨S', hS', x, hxa, hev⟩ := lev K₀
      obtain ⟨n, hnS, ρ, hρ, -⟩ := hev.exists
      have hφ := ((hlev n).2.2.2 j).2.1
      have hφG : (Q n).φ j ∈ Gal D.L := hφ.1
      have hφi : ((Q n).φ j)⁻¹ ∈ Gal D.L := inv_mem hφG
      refine InjectivityOfNearRoots.inj_of_near hOk.pos E' (R' ((Q n).φ j)) (ρ ((Q n).φ j)) (ρ ((Q n).φ j)⁻¹) (fun s => t (j, s)) ε₀
        hε₀c ?_ (fun a c => hρ.near _ hφG a c) (hρ.frob j) (hK₀.trans_le ((hlev n).2.2.2 j).2.2)
      rw [← hρ.hom _ hφG _ hφi, mul_inv_cancel, hρ.one]
    have hK : ∀ K, ∃ r : ℕ → G → FramedDeformation.BlockMatrix₃ m (Trc E' K), (∀ᶠ n in (U : Filter ℕ), TorsionPointOfLevel D (bothBlocksCondition 𝒯) (Q n) ε₀ hE
        (fun s => mkT E' K (t s)) (fun s => mkT E' K (1 + η s.1 * ((t s)⁻¹ : (OE E')ˣ))) (r n)) ∧
        ∀ γ : ℕ → G, (∀ n, γ n ∈ Dn n) → ∀ᶠ n in (U : Filter ℕ), (r n (γ n)).toBlocks₁₁.trace = mkT E' K (xg γ) := by
      intro K
      obtain ⟨S', hS', x, hxa, hev⟩ := lev K
      have hr : ∀ n, ∃ r : G → FramedDeformation.BlockMatrix₃ m (Trc E' K), (∃ hn : n ∈ S', ∃ ρ : G → Matrix (Fin m) (Fin m) (Trc E' K),
          TorsionRepOfLevel D.L D.T R' 𝒯 (Q n) ε₀ (fun z => mkT E' K (t z : OE E'))
            (fun z => mkT E' K (1 + η z.1 * ((t z)⁻¹ : (OE E')ˣ))) ρ ∧
          ∀ a P φ, ((Y n).inj a).1.1 ∈ Cw → ((Y n).inj a).2.val = 0 → TameTaylorWilesSystems.Ov ((Y n).inj a).1.1 P → IsFrob D.L P φ →
            Cmn (x n hn (X (Sum.inl a))) (ρ φ⁻¹).trace) →
          TorsionPointOfLevel D (bothBlocksCondition 𝒯) (Q n) ε₀ hE (fun s => mkT E' K (t s))
            (fun s => mkT E' K (1 + η s.1 * ((t s)⁻¹ : (OE E')ˣ))) r ∧
          ∀ hn : n ∈ S', ∀ g ∈ Gal D.L, ∀ a P, ((Y n).inj a).1.1 ∈ Cw → ((Y n).inj a).2.val = 0 → TameTaylorWilesSystems.Ov ((Y n).inj a).1.1 P →
            IsFrob D.L P g⁻¹ → Cmn (x n hn (X (Sum.inl a))) (r g).toBlocks₁₁.trace := by
        intro n
        by_cases h : ∃ hn : n ∈ S', ∃ ρ : G → Matrix (Fin m) (Fin m) (Trc E' K),
            TorsionRepOfLevel D.L D.T R' 𝒯 (Q n) ε₀ (fun z => mkT E' K (t z : OE E'))
              (fun z => mkT E' K (1 + η z.1 * ((t z)⁻¹ : (OE E')ˣ))) ρ ∧
            ∀ a P φ, ((Y n).inj a).1.1 ∈ Cw → ((Y n).inj a).2.val = 0 → TameTaylorWilesSystems.Ov ((Y n).inj a).1.1 P → IsFrob D.L P φ →
              Cmn (x n hn (X (Sum.inl a))) (ρ φ⁻¹).trace
        · obtain ⟨hn, ρ, hρ, hc⟩ := h
          obtain ⟨r, hr1, hr2⟩ := hGr l E m q n D R' 𝒯 (Q n) ε₀ E' hE K _ _ ρ hOk hnp hF (hlev n).1 hTrT hblk hρ
          refine ⟨r, fun _ => ⟨hr1, fun hn' g hg a P hcw hz hov hfr => ?_⟩⟩
          rw [hr2 g hg]
          have := hc a P g⁻¹ hcw hz hov hfr
          rwa [inv_inv] at this
        · exact ⟨0, fun h' => absurd h' h⟩
      choose r hr using hr
      refine ⟨r, hev.mono fun n hn => (hr n hn).1, fun γ hγ => ?_⟩
      choose a P hix hcw hz hov hfr using fun n => hDn n (γ n) (hγ n)
      have hf : (fun n => ix n (γ n)) = fun n => X (Sum.inl (a n)) := funext hix
      filter_upwards [hxa a, hev] with n hn1 hn2
      have hgL : γ n ∈ Gal D.L := by simpa using inv_mem (hfr n).1
      obtain ⟨o, ho1, ho2⟩ := (hr n hn2).2 hn2.1 (γ n) hgL (a n) (P n) (hcw n) (hz n) (hov n) (hfr n)
      rw [← ho2]
      show mkT E' K o = mkT E' K (z' fun n => ix n (γ n))
      rw [hf]
      exact UltrafilterUniformChoice.mk_lower (le_max_right _ _) (ho1.trans (hn1 hn2.1))
    have key := hGal l E m q D (bothBlocksCondition 𝒯) C₀ U Q Dn ε₀ E' hE t η xg hOk hfd hU (fun n => (hlev n).1) hε₀1 hClos' hV
      hinj hK
    have e1 : (fun i (_ : Fin 1) => ((η i : OE E') : Ql l)) = fun i _ => z (constantLevelPolyPiHom Y (etaVariable E i)) := by
      funext i _; exact hz' _
    have e2 : (fun γ => ((xg γ : OE E') : Ql l)) = fun γ => z fun n => ix n (γ n) := by
      funext γ; exact hz' _
    rw [e1, e2] at key
    exact UltrafilterUniformChoice.galPt_mono D U _ Q Dn (min_le_left _ _) _ _ key

end NormFunctor.C
end
end
section

open scoped Matrix Classical NumberField Pointwise
open CharactersWithLocalConditions LocalLiftingRing IsLocalRing NumberField Filter MvPolynomial
open AutomorphyLiftingStatement hiding Pl
open PolarisedDeformation hiding IsAttachedIntegerExponent hp hf Rg Known Out Res
open AutomorphyLifting.E (IsAttachedHalfExponent hf)
open AdelicSymplecticBasics (Pl Fv)
open AutomorphicRepresentationsGL (Cusp)
open ArithmeticGroupCohomology (Level GLa GLq rationalToAdelicGL₅ localToAdelicGL localComponentGL prodGL IsLev)
open FramedDeformation (Trc HasRepresentativeNear TaylorWilesPrimes CyclotomicTowerGroup BlockMatrix₃ GlobalLiftingData BlockLocalCondition OPt)
set_option linter.unusedVariables false

noncomputable section
namespace NormFunctor
variable {l : ℕ} [Fact l.Prime] {m : ℕ}
def RelAll {E : Cf l} (D : GlobalLiftingData l E m) {q : ℕ} (Q : ℕ → TaylorWilesPrimes q) (r : G → BlockMatrix₃ m (OE E)) (l₀ : ℕ) : Prop :=
  ∀ (U : Ultrafilter ℕ) (Dn : ℕ → Set G) (B₀ : CompleteNoetherianLocalAlgebra E) (η : Fin q → Fin 1 → B₀.R) (X : (ℕ → G) → B₀.R) (z₀ : OPt B₀),
    FramedDeformation.AutIn D U (fun _ => 1) Q Dn B₀ η X z₀ (q * 1 - l₀) →
    ∀ (σ : PS E (q * 1) →ₐ[OE E] B₀.R) (x : (ℕ → G) → OE E),
      (∀ i b, σ (MvPowerSeries.X (finProdFinEquiv (i, b))) = η i b) → FramedDeformation.TrLim U Dn r x →
      ∀ p : MvPolynomial {γ : ℕ → G // ∀ n, γ n ∈ Dn n} (PS E (q * 1)),
        MvPolynomial.eval₂ (σ : PS E (q * 1) →+* B₀.R) (fun γ => X γ.1) p = 0 →
        MvPolynomial.eval₂ MvPowerSeries.constantCoeff (fun γ => x γ.1) p = 0
def cjR (c : G) (R : Rep m (Ol l)) : Rep m (Ol l) := fun g => R (c * g * c)

namespace C
def CoreF : Prop := ∀ (L : Fld) [NumberField L] [IsCMField L] (m l : ℕ) [Fact l.Prime] (ι : Ql l ≃+* ℂ) (E : Cf l)
  (D : GlobalLiftingData l E m) (r : G → BlockMatrix₃ m (OE E)) (R R' : Rep m (Ol l)) (𝒯 : TorsionLocalCondition l (Fin m)) (C₀ : BlockLocalCondition l m) wt (π' : Cusp L (Fin m))
  (J : LvJ L m) (S : Finset (Pl L)) (E₀ L₁ : Fld) (c d q : ℕ) (V : Type) [AddCommGroup V] [Module ℂ V]
  (ρC : Representation ℂ (GLq L m) V) (W : levelArithmeticSubgroup l J →* Matrix (Fin d) (Fin d) (OE E)) (Q : ℕ → TaylorWilesPrimes q) (δ₀ : ℝ),
  Fd L → D.Ok → ¬ D.pol → D.L = L → D.F = kp L →
  (∀ g ∈ Gal L, (D.R' g).toBlocks₁₁.map ((↑) : OE E → Ql l) = (gen R' g).val ∧
    (r g).toBlocks₁₁.map ((↑) : OE E → Ql l) = (gen R g).val) → IsRep (Gal L) R →
  Submodule.span (Ql l) ((fun g => (gen R g).val) '' CyclotomicTowerGroup l L) = ⊤ →
  Submodule.span (Ql l) ((fun g => (gen R' g).val) '' CyclotomicTowerGroup l L) = ⊤ →
  TrT 𝒯 → LimitClosureCondition (bothBlocksCondition 𝒯) C₀ False D.F D.L (fun g => D.a g) →
  (∀ y : Pt D.R₀, y ∈ PolarisedDeformation.V D.R₀ D.J ↔ ∀ P : D.T, (l : Zb) ∈ P.1 → C₀ D.L P.1 fun g => (D.ρ (Sum.inl P) g).map y) →
  SeedAt ι wt π' J S R' → (∀ w P, TameTaylorWilesSystems.Ov w P → (GreenbergWilesCohomology.Out (kp L) D.T P ↔ w ∉ S)) → IsCyclotomicCongruenceField l m c L E₀ L₁ →
  AutomorphicCohomology.IsWt wt ρC → LatOf ι ρC W → 0 < δ₀ →
  (∀ n, (Q n).Ok l n D.F D.L D.T ∧ ∀ i, δ₀ ≤ ‖(gen R' ((Q n).φ i)).val.charpoly.discr‖) →
  (∀ θ' : IxS m S → OE E, (∀ x, IsHeckeEigenvalueOfRep R' x.1.1 (x.2.val + 1) (θ' x)) →
    ∃ (s N₁ cg : ℕ) (ε' : ℝ → ℝ) (Kf : ℝ → ℕ → ℕ), (∀ ε > 0, 0 < ε' ε) ∧
    ∀ (n b : ℕ) (Y : TaylorWilesLevelData E L m q n (GLa L m) (levelAwayFromPrime l J) (sphericalHeckeMultiset m S)), b ≤ n → TwOf Y (Q n) (placesOverSplitPrimes E₀ L) →
      ∃ (g : MvPolynomial Y.I (OE E)) (𝔍 : Fin (s + 1) → Ideal Y.T₁), DegreeShiftingLevel W θ' D.T 𝒯 R' N₁ cg ε' Kf (heckeComparisonPlaces₂ l c E₀ L) b (Q n) Y g 𝔍) →
  RelAll D Q r (AutomorphicCohomology.lz L m) → ∃ π : Cusp L (Fin m), π.Wt wt ∧ HasLocalFixedVectors π J ∧ IsAttachedHalfExponent π ι (hf m) R
def PreFld : Prop := ∀ (K Y : Fld) (B : Finset ℕ) (l N : ℕ), l.Prime → Fd K → DeRhamReciprocity.IsAvoidField K Y →
  ∃ L E₀ k₀ : Fld, DeRhamReciprocity.Ext K L Y ∧ GalOver (kp K) L ∧ UnitarySimilitudeShimura.Base L E₀ ∧ N ≤ Module.finrank ℚ (kp L) ∧
    (∀ P : Ideal Zb, P.IsMaximal → ¬ Off B P → Dec P ≤ Gal E₀) ∧
    k₀ ≤ kp L ∧ Module.finrank ℚ k₀ = 2 ∧ ∀ P : Ideal Zb, P.IsMaximal → (l : Zb) ∈ P → Dec P ≤ Gal k₀
def FldUp : Prop := ∀ (L L' E₀ k₀ : Fld) [NumberField L'] [IsCMField L'] (B : Finset ℕ) (l m : ℕ) (S : Finset (Pl L')),
  l.Prime → l ∈ B → (∀ p ≤ (2 * m + 1) ^ 2, p.Prime → p ∈ B) → Fd L → L ≤ L' → Fd L' → UnitarySimilitudeShimura.Base L E₀ →
  2 * m + 2 ≤ Module.finrank ℚ (kp L) → (∀ P : Ideal Zb, P.IsMaximal → ¬ Off B P → Dec P ≤ Gal E₀) → k₀ ≤ kp L →
  Module.finrank ℚ k₀ = 2 → (∀ P : Ideal Zb, P.IsMaximal → (l : Zb) ∈ P → Dec P ≤ Gal k₀) →
  (∀ w P, TameTaylorWilesSystems.Ov w P → (Off B P ↔ w ∉ S)) → AdmissibleFieldData l m L' E₀ S
def GrEx : Prop := ∀ (l : ℕ) [Fact l.Prime] (m : ℕ) (L : Fld) (B : Finset ℕ) (R R' : Rep m (Ol l)) (c : G), 0 < m → Fd L → l ∈ B →
  GreenbergWilesCohomology.Conj c → IsRep (Gal L) R → IsRep (Gal L) R' → (∀ g ∈ Gal L, red R g = red R' g) → DeRhamReciprocity.RegularElementsSpan₂ L R R' →
  (∀ P : Ideal Zb, P.IsMaximal → Off B P → Unram L P R ∧ Unram L P R') →
  (∀ P : Ideal Zb, P.IsMaximal → (l : Zb) ∉ P → DeRhamReciprocity.MonEq L P R R' ∧ DeRhamReciprocity.IsPotentiallyGenericAt L P R') →
  ∃ r r' : G → BlockMatrix₃ m (Ql l), FramedDeformation.Pair False L B 1 r r' ∧ FramedDeformation.InertiallyConjugateAwayFromEll L B r r' ∧ FramedDeformation.Ext L r R ∧ FramedDeformation.Ext L r' R' ∧
    (∀ g ∈ Gal L, (r g).toBlocks₂₂ = (gen (cjR c R) g).val ∧ (r' g).toBlocks₂₂ = (gen (cjR c R') g).val) ∧
    IsRep (Gal L) (cjR c R) ∧ IsRep (Gal L) (cjR c R') ∧
    (DeRhamReciprocity.IsConnectedOverP R' R → ∀ P : Ideal Zb, P.IsMaximal → (l : Zb) ∈ P → FramedDeformation.RelAt P R R' ∧ FramedDeformation.RelAt P (cjR c R) (cjR c R'))
def LevEx : Prop := AllG fun L _ _ m l _ ι => ∀ (π : Cusp L (Fin m)) (B : Finset ℕ), l ∈ B → (∃ p ∈ B, p.Prime ∧ p ≠ l) →
  (∀ P : Ideal Zb, P.IsMaximal → Off B P ∨ (l : Zb) ∈ P → Sph π P) →
  ∃ (J : LvJ L m) (S : Finset (Pl L)), IsHyperspecialOutsideLevel l J S ∧ HasLocalFixedVectors π J ∧ (∀ w P, TameTaylorWilesSystems.Ov w P → (Off B P ↔ w ∉ S)) ∧
    (∀ w ∈ UnitaryTraceFormula.ovP L l, J w = SymplecticTransfer.IntegralGLSubgroup w (Fin m)) ∧ IsPrincipalCongruenceLevel l J ∧
    ∀ π₁ : Cusp L (Fin m), HasLocalFixedVectors π₁ J → DeRhamReciprocity.IsSphericalOverP l π₁
def AutWt : Prop := UnitaryTraceFormula.WeakGaloisRepresentationsOfCuspForms → ∀ (l : ℕ) [Fact l.Prime] (m : ℕ) (ι : Ql l ≃+* ℂ) (μ : HodgeTateWeightFamily l), 1 < m → ∃ A : ℕ,
  ∀ (L : Fld) [NumberField L] [IsCMField L] (R' : Rep m (Ol l)) (π' : Cusp L (Fin m)), DeRhamReciprocity.Aut L ι (hf m) μ R' π' →
  Irr (Gal L) (gen R') → (∀ j, ∀ x ∈ μ j, |x| ≤ A) ∧ ∃ wt : (L →+* ℂ) → Fin m → ℤ, π'.Wt wt ∧ (∀ τ i, |wt τ i| ≤ A) ∧
    (∀ w P, TameTaylorWilesSystems.Ov w P → (l : Zb) ∉ P → Sph π' P → UnitarySimilitudeShimura.HasFrobeniusCharpoly ι L P R' (UnitaryTraceFormula.NormalizedHeckePolynomial m w (AutomorphicTensorProduct.sat (π'.loc w)))) ∧
    ∀ (π : Cusp L (Fin m)) (R : Rep m (Ol l)), π.Wt wt → IsAttachedHalfExponent π ι (hf m) R → DeRhamReciprocity.IsAttachedToUnitaryCuspForm False L ι (hf m) μ R π
end C
end NormFunctor
end
end
section

open scoped Matrix Pointwise
open CharactersWithLocalConditions AutomorphyLiftingStatement Matrix PolarisedDeformation

noncomputable section
namespace NormFunctor.GaloisPointConjugation
variable {l : ℕ} [Fact l.Prime] {m : ℕ}

abbrev rq (L : Fld) (c : G) (R : Rep m (Ol l)) : G → FramedDeformation.BlockMatrix₃ m (Ql l) :=
  GrA.rr (Gal L) c (fun g => (gen R g).val)

lemma gen_mul {L : Fld} {R : Rep m (Ol l)} (hR : IsRep (Gal L) R) {a b : G} (ha : a ∈ Gal L)
    (hb : b ∈ Gal L) : (gen R (a * b)).val = (gen R a).val * (gen R b).val := by
  simp [gen, hR.1 a ha b hb]

theorem hyp {L : Fld} {c : G} {R : Rep m (Ol l)} (hL : Fd L) (hc : GreenbergWilesCohomology.Conj c) (hR : IsRep (Gal L) R) :
    GrA.Hyp (Gal (kp L)) (Gal L) c (fun g => (gen R g).val) where
  le := IntermediateField.fixingSubgroup_antitone hL.1.le
  cH := PolarisedDeformation.hu.conj_mem hc
  cK := hL.1.cx c hc
  cc := PolarisedDeformation.hf.conj_sq hc
  two := hL.1.two
  hom := fun _ ha _ hb => gen_mul hR ha hb
  one := FramedDeformation.GradedHomContinuity.gen_one hR

theorem isRep_conjugate {L : Fld} {c : G} {R : Rep m (Ol l)} (hL : Fd L) (hc : GreenbergWilesCohomology.Conj c) (hR : IsRep (Gal L) R) :
    IsRep (Gal L) (cjR c R) := by
  have h := hyp hL hc hR
  refine ⟨fun a ha b hb => ?_, ?_⟩
  · show R (c * (a * b) * c) = R (c * a * c) * R (c * b * c)
    rw [← hR.1 _ (GrA.conj_mul_mul_mem h ha) _ (GrA.conj_mul_mul_mem h hb)]
    congr 1; simp only [mul_assoc, GrA.cc' h]
  · have hcont : Continuous fun g : G => c * g * c :=
      (continuous_const.mul continuous_id).mul continuous_const
    exact hR.2.comp hcont.continuousOn fun g hg => GrA.conj_mul_mul_mem h hg

lemma rq_eq_map_rr (L : Fld) (c : G) (R : Rep m (Ol l)) (g : G) :
    rq L c R g = (GrA.rr (Gal L) c (fun g => (R g).val) g).map (algebraMap (Ol l) (Ql l)) := by
  rw [GrA.inducedMatrix_map₂]; rfl

theorem cong {L : Fld} {c : G} {R R' : Rep m (Ol l)} (hL : Fd L) (hc : GreenbergWilesCohomology.Conj c) (hR : IsRep (Gal L) R)
    (hred : ∀ g ∈ Gal L, red R g = red R' g) :
    ∀ g ∈ Gal (kp L), ∀ i j, ‖rq L c R g i j - rq L c R' g i j‖ < 1 := by
  intro g hg i j
  have h := hyp hL hc hR
  have e1 : (GrA.rr (Gal L) c (fun g => (R g).val) g).map (IsLocalRing.residue (Ol l)) =
      (GrA.rr (Gal L) c (fun g => (R' g).val) g).map (IsLocalRing.residue (Ol l)) := by
    rw [GrA.inducedMatrix_map₂, GrA.inducedMatrix_map₂]
    exact GrA.inducedMatrix_congr₂ (fun g hg gK => GrA.off_mem h hg gK) (fun g hg => GrA.conj_mul_mul_mem h hg)
      (fun g hg => by rw [← FramedDeformation.GradedHomRationality.red_val, ← FramedDeformation.GradedHomRationality.red_val, hred g hg]) hg
  have e2 := congrFun (congrFun e1 i) j
  rw [Matrix.map_apply, Matrix.map_apply] at e2
  have e3 : IsLocalRing.residue (Ol l) ((GrA.rr (Gal L) c (fun g => (R g).val) g) i j -
      (GrA.rr (Gal L) c (fun g => (R' g).val) g) i j) = 0 := by rw [map_sub, e2, sub_self]
  have e4 := FramedDeformation.GradedHomSubringEntries.res_zero' e3
  have r1 := congrFun (congrFun (rq_eq_map_rr L c R g) i) j
  have r2 := congrFun (congrFun (rq_eq_map_rr L c R' g) i) j
  rw [Matrix.map_apply] at r1 r2
  rw [r1, r2, ← map_sub]
  exact e4

lemma natCast_smul (c : G) (n : ℕ) : c • (n : Zb) = n :=
  map_natCast (MulSemiringAction.toRingHom G Zb c) n

lemma off_smul {B : Finset ℕ} {P : Ideal Zb} (h : Off B P) (c : G) : Off B (c • P) := fun p hp pp => by
  rw [Ideal.mem_pointwise_smul_iff_inv_smul_mem, natCast_smul]; exact h p hp pp

theorem unr {L : Fld} {c : G} {R : Rep m (Ol l)} {B : Finset ℕ} (hL : Fd L) (hc : GreenbergWilesCohomology.Conj c)
    (hR : IsRep (Gal L) R) (hU : ∀ P : Ideal Zb, P.IsMaximal → Off B P → Unram L P R) {P : Ideal Zb}
    (hP : P.IsMaximal) (hO : Off B P) : ∀ g ∈ Ine P ⊓ Gal (kp L), rq L c R g = 1 := by
  intro g hg
  have h := hyp hL hc hR
  have gK : g ∈ Gal L := hL.1.unr P hP hg
  have ci : c⁻¹ = c := inv_eq_of_mul_eq_one_right h.cc
  have hi : c * g * c ∈ Ine (c • P) := by
    rw [AutomorphicRepresentationsGL.GaloisRepresentationBasics.mem_inertia_smul_iff, ci]
    have e : c * (c * g * c) * c = g := by simp only [mul_assoc, GrA.cc' h, h.cc, mul_one]
    rw [e]; exact hg.1
  have e1 : R g = 1 := hU P hP hO g ⟨hg.1, gK⟩
  have e2 : R (c * g * c) = 1 := hU (c • P) (WeilDeligneTheory.smul_max hP c) (off_smul hO c) _ ⟨hi, GrA.conj_mul_mul_mem h gK⟩
  simp only [rq]
  rw [GrA.inducedMatrix_of_mem _ gK, GrA.dg]
  simp [gen, e1, e2, fromBlocks_one]

lemma entries_generic_mem_integers {R : Rep m (Ol l)} {E : LocalLiftingRing.Cf l} {g : G} (h : ∀ i j, (gen R g).val i j ∈ E) :
    FramedDeformation.GradedHomSubringEntries.EntriesInSubring₃ (LocalLiftingRing.OE E) (gen R g).val := fun i j =>
  LocalLiftingRing.mem_coefficientRing_iff.2 ⟨h i j, mem_padicClosureIntegers_iff_norm_le_one₂.1 ((R g).val i j).2⟩

lemma entries_one_mem_subring {S : Subring (Ql l)} : FramedDeformation.GradedHomSubringEntries.EntriesInSubring₃ S (1 : Matrix (Fin m) (Fin m) (Ql l)) := fun i j => by
  rw [Matrix.one_apply]; split_ifs
  exacts [S.one_mem, S.zero_mem]

theorem entries_mem_integers_of_entries_mem {L : Fld} {c : G} {R : Rep m (Ol l)} (hL : Fd L) (hc : GreenbergWilesCohomology.Conj c) (hR : IsRep (Gal L) R)
    {E : LocalLiftingRing.Cf l} (hE : ∀ g ∈ Gal L, ∀ i j, (gen R g).val i j ∈ E) :
    ∀ g ∈ Gal (kp L), ∀ i j, rq L c R g i j ∈ LocalLiftingRing.OE E := by
  have h := hyp hL hc hR
  have hd : ∀ g ∈ Gal L, FramedDeformation.GradedHomSubringEntries.EntriesInSubring₃ (LocalLiftingRing.OE E) (GrA.dg (fun g => (gen R g).val) c g) := fun g hg =>
    FramedDeformation.GradedHomSubringEntries.EntriesInSubring₃.blocks (entries_generic_mem_integers (hE g hg)) FramedDeformation.GradedHomSubringEntries.EntriesInSubring₃.zero FramedDeformation.GradedHomSubringEntries.EntriesInSubring₃.zero
      (entries_generic_mem_integers (hE _ (GrA.conj_mul_mul_mem h hg)))
  intro g hg
  simp only [rq]
  by_cases gK : g ∈ Gal L
  · rw [GrA.inducedMatrix_of_mem _ gK]; exact hd g gK
  · rw [GrA.inducedMatrix_of_not_mem _ gK, GrA.cm]
    exact FramedDeformation.GradedHomSubringEntries.EntriesInSubring₃.mul (hd _ (GrA.off_mem h hg gK))
      (FramedDeformation.GradedHomSubringEntries.EntriesInSubring₃.blocks FramedDeformation.GradedHomSubringEntries.EntriesInSubring₃.zero entries_one_mem_subring entries_one_mem_subring FramedDeformation.GradedHomSubringEntries.EntriesInSubring₃.zero)

end NormFunctor.GaloisPointConjugation

end
end
section

open scoped Matrix Pointwise
open CharactersWithLocalConditions AutomorphyLiftingStatement Matrix PolarisedDeformation

noncomputable section
namespace NormFunctor.GaloisPointApproximation₂
variable {l : ℕ} [Fact l.Prime] {m : ℕ}
open NormFunctor.GaloisPointConjugation

lemma blk_near {A D : Matrix (Fin m) (Fin m) (Ql l)} {ε : ℝ}
    (hA : ∀ a b, ‖A a b - (1 : Matrix (Fin m) (Fin m) (Ql l)) a b‖ < ε)
    (hD : ∀ a b, ‖D a b - (1 : Matrix (Fin m) (Fin m) (Ql l)) a b‖ < ε) (hε : 0 < ε) :
    ∀ i j, ‖(fromBlocks A 0 0 D - 1 : FramedDeformation.BlockMatrix₃ m (Ql l)) i j‖ ≤ ε := by
  intro i j
  rw [← fromBlocks_one]
  rcases i with a | a <;> rcases j with b | b
  · simpa only [Matrix.sub_apply, fromBlocks_apply₁₁] using (hA a b).le
  · simp only [Matrix.sub_apply, fromBlocks_apply₁₂, Matrix.zero_apply, sub_zero, norm_zero]; exact hε.le
  · simp only [Matrix.sub_apply, fromBlocks_apply₂₁, Matrix.zero_apply, sub_zero, norm_zero]; exact hε.le
  · simpa only [Matrix.sub_apply, fromBlocks_apply₂₂] using (hD a b).le

theorem cont {L : Fld} {c : G} {R R' : Rep m (Ol l)} (hL : Fd L) (hc : GreenbergWilesCohomology.Conj c) (hR : IsRep (Gal L) R)
    (hR' : IsRep (Gal L) R') : ∀ ε > (0 : ℝ), ∃ N : Fld, FiniteDimensional ℚ N ∧ ∀ g ∈ Gal (kp L),
      g ∈ Gal N → ∀ i j, ‖(rq L c R g - 1) i j‖ ≤ ε ∧ ‖(rq L c R' g - 1) i j‖ ≤ ε := by
  intro ε hε
  obtain ⟨N₁, f₁, h₁⟩ := FramedDeformation.GradedHomContinuity.near hR hε
  obtain ⟨N₂, f₂, h₂⟩ := FramedDeformation.GradedHomContinuity.near (isRep_conjugate hL hc hR) hε
  obtain ⟨N₃, f₃, h₃⟩ := FramedDeformation.GradedHomContinuity.near hR' hε
  obtain ⟨N₄, f₄, h₄⟩ := FramedDeformation.GradedHomContinuity.near (isRep_conjugate hL hc hR') hε
  have := hL.1.fd
  refine ⟨L ⊔ N₁ ⊔ N₂ ⊔ N₃ ⊔ N₄, inferInstance, fun g _ hN i j => ?_⟩
  have s : ∀ K : Fld, K ≤ L ⊔ N₁ ⊔ N₂ ⊔ N₃ ⊔ N₄ → g ∈ Gal K := fun K hK =>
    IntermediateField.fixingSubgroup_antitone hK hN
  have gL : g ∈ Gal L := s L (le_sup_left.trans (le_sup_left.trans (le_sup_left.trans le_sup_left)))
  have g1 : g ∈ Gal N₁ := s N₁ (le_sup_right.trans (le_sup_left.trans (le_sup_left.trans le_sup_left)))
  have g2 : g ∈ Gal N₂ := s N₂ (le_sup_right.trans (le_sup_left.trans le_sup_left))
  have g3 : g ∈ Gal N₃ := s N₃ (le_sup_right.trans le_sup_left)
  have g4 : g ∈ Gal N₄ := s N₄ le_sup_right
  simp only [rq]
  rw [GrA.inducedMatrix_of_mem _ gL, GrA.inducedMatrix_of_mem _ gL, GrA.dg, GrA.dg]
  exact ⟨blk_near (h₁ g gL g1).1 (h₂ g gL g2).1 hε i j, blk_near (h₃ g gL g3).1 (h₄ g gL g4).1 hε i j⟩

lemma cyc_one {g : G} (h : eps l g = 1) : cyclotomicCharacter Qb l g.toRingEquiv = 1 := by
  have e : eps l g = algebraMap ℚ_[l] (Ql l)
      (((cyclotomicCharacter Qb l g.toRingEquiv : ℤ_[l]ˣ) : ℤ_[l]) : ℚ_[l]) := rfl
  rw [e, ← map_one (algebraMap ℚ_[l] (Ql l)), (algebraMap ℚ_[l] (Ql l)).injective.eq_iff] at h
  exact Units.val_eq_one.mp (Subtype.ext (h.trans PadicInt.coe_one.symm))

lemma mem_hinf_of_eps_eq_one {L : Fld} {g : G} (hg : g ∈ Gal L) (he : eps l g = 1) : g ∈ FramedDeformation.CyclotomicTowerGroup l L := by
  refine Subgroup.mem_inf.2 ⟨hg, Subgroup.mem_iInf.2 fun n => PolarisedDeformation.df3.mem_cyc_iff.2 ?_⟩
  rw [PolarisedDeformation.df3.kap, MonoidHom.comp_apply, MonoidHom.comp_apply]
  have e : MulSemiringAction.toRingAut G Qb g = g.toRingEquiv := rfl
  rw [e, cyc_one he, map_one]

theorem big {L : Fld} {c : G} {R' S : Rep m (Ol l)} (hS : DeRhamReciprocity.Spans (DeRhamReciprocity.RegularElements L R') (gen S)) :
    Submodule.span (Ql l) ((fun h => (rq L c S h).toBlocks₁₁) '' FramedDeformation.RegSet L (rq L c R')) = ⊤ := by
  unfold DeRhamReciprocity.Spans at hS
  rw [eq_top_iff, ← hS]
  refine Submodule.span_mono ?_
  rintro _ ⟨g, ⟨⟨hg, he⟩, hs⟩, rfl⟩
  refine ⟨g, ⟨mem_hinf_of_eps_eq_one hg he, ?_⟩, ?_⟩
  · simp only [rq]; rw [GrA.rr_toBlocks11_of_mem _ hg]; exact hs
  · simp only [rq]; rw [GrA.rr_toBlocks11_of_mem _ hg]

theorem offP {L : Fld} {c : G} {R R' : Rep m (Ol l)} {B : Finset ℕ}
    (hM : ∀ P : Ideal Zb, P.IsMaximal → (l : Zb) ∉ P → DeRhamReciprocity.MonEq L P R R' ∧ DeRhamReciprocity.IsPotentiallyGenericAt L P R') :
    FramedDeformation.InertiallyConjugateAwayFromEll L B (rq L c R) (rq L c R') := by
  intro P hP _ hl
  obtain ⟨⟨N, X, fN, hX⟩, hG⟩ := hM P hP hl
  refine ⟨⟨X, N, fN, fun g hg => ?_⟩, fun N' fN' Y hY => hG N' Y fN' fun g hg => ?_⟩
  · simp only [rq]; rw [GrA.rr_toBlocks11_of_mem _ hg.1.2, GrA.rr_toBlocks11_of_mem _ hg.1.2]
    calc (gen R g).val * X.val = (gen R g * X).val := rfl
      _ = (X * gen R' g).val := by rw [hX g hg, inv_mul_cancel_right]
  · have h1 := hY g hg
    simp only [rq] at h1
    rwa [GrA.rr_toBlocks11_of_mem _ hg.1.2] at h1

lemma res_c {c : G} (hc : c * c = 1) (j : Qb →+* Ql l) (γ : PadicHodge.Γ l) :
    PadicHodge.res (j.comp (c : Qb →+* Qb)) γ = c * PadicHodge.res j γ * c := by
  apply AlgEquiv.ext; intro x
  apply (j.comp (c : Qb →+* Qb)).injective
  rw [PadicHodge.res_spec]
  have e : ∀ y, (c : Qb →+* Qb) y = c y := fun _ => rfl
  simp only [RingHom.comp_apply, AlgEquiv.mul_apply, e]
  rw [← PadicHodge.res_spec j γ (c x), ← AlgEquiv.mul_apply c c, hc, AlgEquiv.one_apply]

lemma pull_c {c : G} (hc : c * c = 1) (j : Qb →+* Ql l) (R : Rep m (Ol l)) :
    PadicHodge.localPullbackRep (j.comp (c : Qb →+* Qb)) R = PadicHodge.localPullbackRep j (cjR c R) := by
  funext γ
  show gen R _ = gen R _
  rw [res_c hc]

theorem relAt {c : G} {R R' : Rep m (Ol l)} (hc : c * c = 1) (hrel : DeRhamReciprocity.IsConnectedOverP R' R) {P : Ideal Zb}
    (hP : P.IsMaximal) (hl : (l : Zb) ∈ P) : FramedDeformation.RelAt P R R' ∧ FramedDeformation.RelAt P (cjR c R) (cjR c R') := by
  obtain ⟨j, hj⟩ := LarsenPink.exists_ind hP hl
  refine ⟨⟨j, hj, hrel P j hP hl hj⟩, ⟨j, hj, ?_⟩⟩
  have hl' : (l : Zb) ∈ c⁻¹ • P := by rw [Ideal.mem_inv_pointwise_smul_iff, natCast_smul]; exact hl
  have h := hrel (c⁻¹ • P) (j.comp (c : Qb →+* Qb)) (WeilDeligneTheory.smul_max hP _) hl' (LarsenPink.Ind.comp hj c)
  rwa [pull_c hc, pull_c hc] at h

end NormFunctor.GaloisPointApproximation₂

end
end
section

open CharactersWithLocalConditions AutomorphyLiftingStatement PolarisedDeformation

theorem NormFunctor.C.grExM : NormFunctor.C.GrEx := by
  intro l _ m L B R R' c hm hL hB hc hR hR' hred hspan hU hM
  obtain ⟨E₁, f₁, hE₁⟩ := FramedDeformation.CyclotomicConjugationRationality.rat_holds l m L R hL.1.fd hR ⟨B, fun P hP hO => (hU P hP hO).1⟩
  obtain ⟨E₂, f₂, hE₂⟩ := FramedDeformation.CyclotomicConjugationRationality.rat_holds l m L R' hL.1.fd hR' ⟨B, fun P hP hO => (hU P hP hO).2⟩
  have hy := NormFunctor.GaloisPointConjugation.hyp hL hc hR
  have hy' := NormFunctor.GaloisPointConjugation.hyp hL hc hR'
  refine ⟨NormFunctor.GaloisPointConjugation.rq L c R, NormFunctor.GaloisPointConjugation.rq L c R', ?_, NormFunctor.GaloisPointApproximation₂.offP hM, fun g hg => NormFunctor.GrA.rr_toBlocks11_of_mem _ hg,
    fun g hg => NormFunctor.GrA.rr_toBlocks11_of_mem _ hg, fun g hg => ⟨NormFunctor.GrA.rr_toBlocks22_of_mem _ hg, NormFunctor.GrA.rr_toBlocks22_of_mem _ hg⟩,
    NormFunctor.GaloisPointConjugation.isRep_conjugate hL hc hR, NormFunctor.GaloisPointConjugation.isRep_conjugate hL hc hR', fun hrel P hP hl => NormFunctor.GaloisPointApproximation₂.relAt hy.cc hrel hP hl⟩
  exact {
    pos := hm
    fd := hL
    ell := hB
    gh := NormFunctor.GrA.gHom hy L rfl
    gh' := NormFunctor.GrA.gHom hy' L rfl
    sym := fun h => h.elim
    rat := ⟨E₁ ⊔ E₂, inferInstance, fun g hg => ⟨(LocalLiftingRing.OE _).one_mem, fun i j =>
      ⟨NormFunctor.GaloisPointConjugation.entries_mem_integers_of_entries_mem hL hc hR (fun g hg i j => (le_sup_left : E₁ ≤ E₁ ⊔ E₂) (hE₁ g hg i j)) g hg i j,
        NormFunctor.GaloisPointConjugation.entries_mem_integers_of_entries_mem hL hc hR' (fun g hg i j => (le_sup_right : E₂ ≤ E₁ ⊔ E₂) (hE₂ g hg i j)) g hg i j⟩⟩⟩
    cont := NormFunctor.GaloisPointApproximation₂.cont hL hc hR hR'
    cong := NormFunctor.GaloisPointConjugation.cong hL hc hR hred
    unr := fun P hP hO g hg =>
      ⟨NormFunctor.GaloisPointConjugation.unr hL hc hR (fun P hP hO => (hU P hP hO).1) hP hO g hg,
        NormFunctor.GaloisPointConjugation.unr hL hc hR' (fun P hP hO => (hU P hP hO).2) hP hO g hg⟩
    big := NormFunctor.GaloisPointApproximation₂.big hspan.1
    big' := NormFunctor.GaloisPointApproximation₂.big hspan.2 }
end
section

open NumberField IsDedekindDomain
open AdelicSymplecticBasics (Pl Fv)
open AutomorphicRepresentationsGL (Cusp)
open ArithmeticGroupCohomology (GLa GLq rationalToAdelicGL₅ localComponentGL prodGL IsLev)
set_option linter.unusedVariables false

noncomputable section
namespace NormFunctor.SphericalLevelExistence
variable {L : CharactersWithLocalConditions.Fld} [NumberField L]
set_option linter.unusedSectionVars false

def PlacesOverPrimes₂ (L : CharactersWithLocalConditions.Fld) [NumberField L] (B : Finset ℕ) : Set (Pl L) :=
  {w | ∃ p ∈ B, p.Prime ∧ (p : 𝓞 L) ∈ w.asIdeal}

theorem fin_over (p : ℕ) (hp : p.Prime) : {w : Pl L | (p : 𝓞 L) ∈ w.asIdeal}.Finite := by
  have h0 : Ideal.span {(p : 𝓞 L)} ≠ 0 := by
    rw [Ne, Ideal.zero_eq_bot, Ideal.span_singleton_eq_bot]
    exact_mod_cast hp.ne_zero
  refine (Ideal.finite_factors h0).subset fun w hw => ?_
  simpa [Ideal.dvd_span_singleton] using hw

theorem finite_SB (B : Finset ℕ) : (PlacesOverPrimes₂ L B).Finite := by
  have : PlacesOverPrimes₂ L B = ⋃ p ∈ B.filter Nat.Prime, {w : Pl L | (p : 𝓞 L) ∈ w.asIdeal} := by
    ext w; simp [PlacesOverPrimes₂, and_assoc]
  rw [this]
  exact Set.Finite.biUnion (Finset.finite_toSet _) fun p hp => fin_over p (Finset.mem_filter.1 hp).2

theorem natCast_mem_iff_of_liesOver₂ {w : Pl L} {P : Ideal CharactersWithLocalConditions.Zb} (h : TameTaylorWilesSystems.Ov w P) (n : ℕ) : (n : CharactersWithLocalConditions.Zb) ∈ P ↔ (n : 𝓞 L) ∈ w.asIdeal := by
  rw [← h.2, Ideal.mem_comap, map_natCast]

theorem off_iff (B : Finset ℕ) {w : Pl L} {P : Ideal CharactersWithLocalConditions.Zb} (h : TameTaylorWilesSystems.Ov w P) : AutomorphyLiftingStatement.Off B P ↔ w ∉ PlacesOverPrimes₂ L B := by
  simp only [AutomorphyLiftingStatement.Off, PlacesOverPrimes₂, Set.mem_ofPred_eq, not_exists, not_and, natCast_mem_iff_of_liesOver₂ h]

theorem pt_v {w : Pl L} {P : Ideal CharactersWithLocalConditions.Zb} (h : TameTaylorWilesSystems.Ov w P) (hP : P.IsMaximal) : (PolarisedDeformation.pt L P hP).v = w :=
  HeightOneSpectrum.ext h.2

theorem sph_at {m : ℕ} {π : Cusp L (Fin m)} {w : Pl L} {P : Ideal CharactersWithLocalConditions.Zb} (h : TameTaylorWilesSystems.Ov w P) (hs : PolarisedDeformation.Sph π P) :
    (π.loc w).Sph := by
  obtain ⟨hP, hs⟩ := hs
  rwa [pt_v h hP] at hs


theorem ex_k {m : ℕ} (π : Cusp L (Fin m)) (p : ℕ) (hp : p.Prime) (w : Pl L) :
    ∃ k : ℕ, (∃ y : (π.loc w).Y, y ≠ 0 ∧ ∀ g ∈ UnitaryTraceFormula.PrincipalCongruenceSubgroup₆ w m k, (π.loc w).π g y = y) ∧
      ∀ g ∈ UnitaryTraceFormula.PrincipalCongruenceSubgroup₆ w m k, ∀ i j,
        Valued.v (g.val i j - (1 : Matrix (Fin m) (Fin m) (Fv L w)) i j) ≤ Valued.v ((p : Fv L w) ^ 2) := by
  obtain ⟨⟨hsm, hirr⟩, -⟩ := (LocalHarmonicAnalysis.locAll.1 L m π w).1
  have := hirr.1
  obtain ⟨y, hy⟩ := exists_ne (0 : (π.loc w).Y)
  have hn : {h | (π.loc w).π h y = y} ∈ nhds (1 : GL (Fin m) (Fv L w)) :=
    (hsm y).mem_nhds (by simp)
  obtain ⟨k1, hk1⟩ := SymplecticTransfer.exists_principalCongruenceSubgroupGL hn
  have hq : (SymplecticTransfer.qv w)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (SymplecticTransfer.one_lt_residueCard₇ w)
  have hpos : 0 < ‖(p : Fv L w) ^ 2‖ := norm_pos_iff.2 (pow_ne_zero _ (Nat.cast_ne_zero.2 hp.ne_zero))
  obtain ⟨k2, hk2⟩ := exists_pow_lt_of_lt_one hpos hq
  refine ⟨max k1 k2, ⟨y, hy, fun g hg => ?_⟩, fun g hg i j => ?_⟩
  · rw [UnitaryTraceFormula.UltrametricIntegralMatrices.Km_eq_principalCongruenceSubgroupGL] at hg
    exact hk1 g (SymplecticTransfer.principalCongruenceSubgroupGL_anti (le_max_left _ _) hg)
  · rw [UnitaryTraceFormula.UltrametricIntegralMatrices.Km_eq_principalCongruenceSubgroupGL] at hg
    have h1 := (SymplecticTransfer.mem_principalCongruenceSubgroupGL.1 (SymplecticTransfer.principalCongruenceSubgroupGL_anti (le_max_right k1 k2) hg)).1 i j
    have h2 : ‖(g.val - 1) i j‖ ≤ ‖(p : Fv L w) ^ 2‖ :=
      h1.trans hk2.le
    rw [Matrix.sub_apply] at h2
    exact (Valued.toNormedField.norm_le_iff).1 h2

theorem ex_over_p {p : ℕ} (hp : p.Prime) : ∃ w : Pl L, (p : 𝓞 L) ∈ w.asIdeal := by
  have hM : (Ideal.span {(p : ℤ)}).IsMaximal :=
    PrincipalIdealRing.isMaximal_of_irreducible (Nat.prime_iff_prime_int.1 hp).irreducible
  obtain ⟨P, hP, hPc⟩ := CompatibilityTheory.Ideal.exists_ideal_over_maximal_of_isIntegral (S := 𝓞 L) (Ideal.span {(p : ℤ)})
    (by rw [(RingHom.injective_iff_ker_eq_bot _).1 (FaithfulSMul.algebraMap_injective ℤ (𝓞 L))]; exact bot_le)
  refine ⟨⟨P, hP.isPrime, Ring.ne_bot_of_isMaximal_of_not_isField hP (RingOfIntegers.not_isField L)⟩, ?_⟩
  have : (p : ℤ) ∈ P.comap (algebraMap ℤ (𝓞 L)) := hPc ▸ Ideal.mem_span_singleton_self _
  simpa using this

theorem not_both {p l : ℕ} (hp : p.Prime) (hl : l.Prime) (h : p ≠ l) {w : Pl L} (hw : (p : 𝓞 L) ∈ w.asIdeal) :
    (l : 𝓞 L) ∉ w.asIdeal := by
  intro hl'
  have hc : IsCoprime (p : ℤ) (l : ℤ) := Nat.isCoprime_iff_coprime.2 ((Nat.coprime_primes hp hl).2 h)
  obtain ⟨a, b, hab⟩ := hc.map (Int.castRingHom (𝓞 L))
  simp only [eq_intCast, Int.cast_natCast] at hab
  apply w.isPrime.ne_top
  rw [Ideal.eq_top_iff_one, ← hab]
  exact Ideal.add_mem _ (Ideal.mul_mem_left _ _ hw) (Ideal.mul_mem_left _ _ hl')

theorem Km_zero_eq_integralGL (w : Pl L) (m : ℕ) : UnitaryTraceFormula.PrincipalCongruenceSubgroup₆ w m 0 = SymplecticTransfer.IntegralGLSubgroup w (Fin m) := by
  rw [UnitaryTraceFormula.UltrametricIntegralMatrices.Km_eq_principalCongruenceSubgroupGL, SymplecticTransfer.principalCongruenceSubgroupGL_zero]

theorem congruenceSubgroup_antitone {w : Pl L} {m a b : ℕ} (h : a ≤ b) : UnitaryTraceFormula.PrincipalCongruenceSubgroup₆ w m b ≤ UnitaryTraceFormula.PrincipalCongruenceSubgroup₆ w m a := by
  rw [UnitaryTraceFormula.UltrametricIntegralMatrices.Km_eq_principalCongruenceSubgroupGL, UnitaryTraceFormula.UltrametricIntegralMatrices.Km_eq_principalCongruenceSubgroupGL]; exact SymplecticTransfer.principalCongruenceSubgroupGL_anti h

theorem natCast_mem_conjPlace_iff [IsCMField L] (w : Pl L) (p : ℕ) : (p : 𝓞 L) ∈ (UnitaryLift.cP w).asIdeal ↔ (p : 𝓞 L) ∈ w.asIdeal := by
  show IsCMField.ringOfIntegersComplexConj L (p : 𝓞 L) ∈ w.asIdeal ↔ _
  rw [map_natCast]

theorem cP_mem_SB_iff [IsCMField L] (B : Finset ℕ) (w : Pl L) : UnitaryLift.cP w ∈ PlacesOverPrimes₂ L B ↔ w ∈ PlacesOverPrimes₂ L B := by
  simp only [PlacesOverPrimes₂, Set.mem_ofPred_eq, natCast_mem_conjPlace_iff]

section lev
variable {m : ℕ} (l p : ℕ) (B : Finset ℕ) (π : Cusp L (Fin m)) (hp : p.Prime)
def kk (w : Pl L) : ℕ := Classical.choose (ex_k π p hp w)
theorem congruenceDepth_spec (w : Pl L) : (∃ y : (π.loc w).Y, y ≠ 0 ∧ ∀ g ∈ UnitaryTraceFormula.PrincipalCongruenceSubgroup₆ w m (kk p π hp w), (π.loc w).π g y = y) ∧
    ∀ g ∈ UnitaryTraceFormula.PrincipalCongruenceSubgroup₆ w m (kk p π hp w), ∀ i j,
      Valued.v (g.val i j - (1 : Matrix (Fin m) (Fin m) (Fv L w)) i j) ≤ Valued.v ((p : Fv L w) ^ 2) :=
  Classical.choose_spec (ex_k π p hp w)
variable [IsCMField L]
open Classical in
def k0 (w : Pl L) : ℕ := if w ∈ PlacesOverPrimes₂ L B then max (kk p π hp w) (kk p π hp (UnitaryLift.cP w)) else 0
open Classical in
def PrincipalLevelAwayFromPrime : NormFunctor.LvJ L m := fun w => if w ∈ UnitaryTraceFormula.ovP L l then SymplecticTransfer.IntegralGLSubgroup w (Fin m) else UnitaryTraceFormula.PrincipalCongruenceSubgroup₆ w m (k0 p B π hp w)
variable {l p B π hp}

theorem level_conjugatePlace_eq (w : Pl L) : k0 p B π hp (UnitaryLift.cP w) = k0 p B π hp w := by
  unfold k0
  rw [cP_mem_SB_iff, show UnitaryLift.cP (UnitaryLift.cP w) = w from AutomorphyLiftingStatement.cPl_cPl w, max_comm]

theorem k0_off {w : Pl L} (h : w ∉ PlacesOverPrimes₂ L B) : k0 p B π hp w = 0 := by simp [k0, h]

theorem k0_ge {w : Pl L} (h : w ∈ PlacesOverPrimes₂ L B) : kk p π hp w ≤ k0 p B π hp w := by
  simp only [k0, h, if_true]; exact le_max_left _ _

theorem isLev_principalLevelAwayFromPrime : IsLev (PrincipalLevelAwayFromPrime l p B π hp) := by
  refine ⟨fun w => ?_, ?_⟩
  · unfold PrincipalLevelAwayFromPrime; split_ifs
    · exact ⟨SymplecticTransfer.integralGLSubgroup_open, le_rfl⟩
    · rw [UnitaryTraceFormula.UltrametricIntegralMatrices.Km_eq_principalCongruenceSubgroupGL]; exact ⟨SymplecticTransfer.principalCongruenceSubgroupGL_open _, SymplecticTransfer.principalCongruenceSubgroupGL_le₄ _⟩
  · refine (finite_SB (L := L) B).subset fun w hw => ?_
    by_contra h
    exact hw (by simp [PrincipalLevelAwayFromPrime, k0_off h, Km_zero_eq_integralGL])

theorem neat_prodGL_JJ (hl : l.Prime) (hpl : p ≠ l) (hpB : p ∈ B) : ArithmeticGroupCohomology.IsTorsionFreeLevel (rationalToAdelicGL₅ L m) (prodGL (PrincipalLevelAwayFromPrime l p B π hp)) := by
  intro g γ hg hγ
  obtain ⟨w, hw⟩ := ex_over_p (L := L) hp
  have hwl : w ∉ UnitaryTraceFormula.ovP L l := not_both hp hl hpl hw
  have hJ : PrincipalLevelAwayFromPrime l p B π hp w = UnitaryTraceFormula.PrincipalCongruenceSubgroup₆ w m (k0 p B π hp w) := by simp [PrincipalLevelAwayFromPrime, hwl]
  have hmem : localComponentGL w (g⁻¹ * rationalToAdelicGL₅ L m γ * g) ∈ PrincipalLevelAwayFromPrime l p B π hp w := by
    simp only [prodGL, Subgroup.mem_iInf, Subgroup.mem_comap] at hg; exact hg w
  rw [hJ] at hmem
  replace hmem := congruenceSubgroup_antitone (k0_ge (show w ∈ PlacesOverPrimes₂ L B from ⟨p, hpB, hp, hw⟩)) hmem
  have hx : (localComponentGL w g)⁻¹ * localComponentGL w (rationalToAdelicGL₅ L m γ) * localComponentGL w g = localComponentGL w (g⁻¹ * rationalToAdelicGL₅ L m γ * g) := by
    simp only [map_mul, map_inv]
  have hfin : IsOfFinOrder (localComponentGL w (g⁻¹ * rationalToAdelicGL₅ L m γ * g)) := by
    have := MonoidHom.isOfFinOrder ((MulAut.conj (localComponentGL w g)⁻¹).toMonoidHom.comp ((localComponentGL w).comp (rationalToAdelicGL₅ L m))) hγ
    rw [← hx]; simpa [MulAut.conj_apply] using this
  have h1 := UnitaryCusps.UnitarySymmetricSpace₂.congruenceTorsionFree_holds₃ L (Fin m) w p _ hp hw ((congruenceDepth_spec p π hp w).2 _ hmem) hfin
  rw [← hx] at h1
  have h2 : localComponentGL w (rationalToAdelicGL₅ L m γ) = 1 := by
    have := congrArg (fun x => localComponentGL w g * x * (localComponentGL w g)⁻¹) h1
    simpa [mul_assoc] using this
  refine Units.ext (Matrix.ext fun i j => ?_)
  have h3 := congrArg (fun x : GL (Fin m) (Fv L w) => x.val i j) h2
  change AdelicSymplecticBasics.toV w (γ.val i j) = (1 : Matrix (Fin m) (Fin m) (Fv L w)) i j at h3
  apply (AdelicSymplecticBasics.toV w).injective
  rw [h3, Units.val_one, Matrix.one_apply, Matrix.one_apply]
  split_ifs <;> simp

theorem fixJ_JJ_of_sph (hsph : ∀ P : Ideal CharactersWithLocalConditions.Zb, P.IsMaximal → AutomorphyLiftingStatement.Off B P ∨ (l : CharactersWithLocalConditions.Zb) ∈ P → PolarisedDeformation.Sph π P) :
    NormFunctor.HasLocalFixedVectors π (PrincipalLevelAwayFromPrime l p B π hp) := by
  intro w
  obtain ⟨P, hPm, hPw⟩ := WeilDeligneTheory.exists_over L w
  have hov : TameTaylorWilesSystems.Ov w P := ⟨hPm, hPw⟩
  by_cases h1 : w ∈ UnitaryTraceFormula.ovP L l
  · obtain ⟨y, hy, hk⟩ := sph_at hov (hsph P hPm (Or.inr ((natCast_mem_iff_of_liesOver₂ hov l).2 h1)))
    exact ⟨y, hy, fun z hz => hk z (by simpa [PrincipalLevelAwayFromPrime, h1] using hz)⟩
  by_cases h2 : w ∈ PlacesOverPrimes₂ L B
  · obtain ⟨y, hy, hk⟩ := (congruenceDepth_spec p π hp w).1
    refine ⟨y, hy, fun z hz => hk z (congruenceSubgroup_antitone (k0_ge h2) ?_)⟩
    simpa [PrincipalLevelAwayFromPrime, h1] using hz
  · obtain ⟨y, hy, hk⟩ := sph_at hov (hsph P hPm (Or.inl ((off_iff B hov).2 h2)))
    exact ⟨y, hy, fun z hz => hk z (by simpa [PrincipalLevelAwayFromPrime, h1, k0_off h2, Km_zero_eq_integralGL] using hz)⟩

theorem sphP_of_fixJ_JJ [Fact l.Prime] {π₁ : Cusp L (Fin m)} (h : NormFunctor.HasLocalFixedVectors π₁ (PrincipalLevelAwayFromPrime l p B π hp)) : DeRhamReciprocity.IsSphericalOverP l π₁ := by
  intro P hP hl
  refine ⟨hP, ?_⟩
  have hw : (PolarisedDeformation.pt L P hP).v ∈ UnitaryTraceFormula.ovP L l := (natCast_mem_iff_of_liesOver₂ (w := (PolarisedDeformation.pt L P hP).v) (P := P) ⟨hP, rfl⟩ l).1 hl
  have key : ∀ w : Pl L, w ∈ UnitaryTraceFormula.ovP L l → (π₁.loc w).Sph := fun w hw' => by
    obtain ⟨y, hy, hk⟩ := h w
    exact ⟨y, hy, fun z hz => hk z (by simpa [PrincipalLevelAwayFromPrime, hw'] using hz)⟩
  exact key _ hw

end lev

theorem levEx : NormFunctor.C.LevEx := by
  intro L _ _ m l _ ι hm π B hlB ⟨p, hpB, hp, hpl⟩ hsph
  have hl : l.Prime := Fact.out
  refine ⟨PrincipalLevelAwayFromPrime l p B π hp, (finite_SB B).toFinset, ⟨isLev_principalLevelAwayFromPrime, neat_prodGL_JJ hl hpl hpB, fun w hw => ?_, fun w hw => ?_⟩,
    fixJ_JJ_of_sph hsph, fun w P h => ?_, fun w hw => by simp [PrincipalLevelAwayFromPrime, hw],
    ⟨k0 p B π hp, level_conjugatePlace_eq, fun w hw => by simp [PrincipalLevelAwayFromPrime, hw]⟩, fun π₁ h => sphP_of_fixJ_JJ h⟩
  · have : w ∉ PlacesOverPrimes₂ L B := by simpa using hw
    simp [PrincipalLevelAwayFromPrime, k0_off this, Km_zero_eq_integralGL]
  · have : w ∈ PlacesOverPrimes₂ L B := ⟨l, hlB, hl, hw⟩
    simpa using this
  · rw [off_iff B h]; simp
end NormFunctor.SphericalLevelExistence
end
end
section

open scoped Matrix Classical NumberField Pointwise
open CharactersWithLocalConditions LocalLiftingRing IsLocalRing NumberField Filter MvPolynomial
open AutomorphyLiftingStatement hiding Pl
open PolarisedDeformation hiding IsAttachedIntegerExponent hp hf Rg Known Out Res
open AutomorphyLifting.E (IsAttachedHalfExponent hf)
open AdelicSymplecticBasics (Pl Fv)
open AutomorphicRepresentationsGL (Cusp)
open ArithmeticGroupCohomology (Level GLa GLq rationalToAdelicGL₅ localToAdelicGL localComponentGL prodGL IsLev)
open FramedDeformation (Trc HasRepresentativeNear TaylorWilesPrimes CyclotomicTowerGroup BlockMatrix₃ GlobalLiftingData BlockLocalCondition OPt)
set_option linter.unusedVariables false

noncomputable section
namespace NormFunctor.ConjugateBoxCondition
variable {p n : ℕ} [Fact p.Prime]

theorem gal_anti {k k' : Fld} (h : k ≤ k') : Gal k' ≤ Gal k := IntermediateField.fixingSubgroup_le h

theorem mem_gal {k : Fld} {g : G} : g ∈ Gal k ↔ ∀ x ∈ k, g x = x :=
  IntermediateField.mem_fixingSubgroup_iff k g

theorem isRep_mono {H H' : Subgroup G} {R : Rep n (Ol p)} (h : H' ≤ H) (r : IsRep H R) : IsRep H' R :=
  ⟨fun a ha b hb => r.1 a (h ha) b (h hb), r.2.mono fun _ hx => h hx⟩

theorem unram_mono {K L : Fld} {P : Ideal Zb} {R : Rep n (Ol p)} (h : Gal L ≤ Gal K) (u : Unram K P R) :
    Unram L P R := fun g hg => u g (Subgroup.mem_inf.2 ⟨(Subgroup.mem_inf.1 hg).1, h (Subgroup.mem_inf.1 hg).2⟩)

theorem monEq_mono {K L : Fld} {P : Ideal Zb} {R R' : Rep n (Ol p)} (h : Gal L ≤ Gal K) (u : DeRhamReciprocity.MonEq K P R R') :
    DeRhamReciprocity.MonEq L P R R' := by
  obtain ⟨N, X, fN, hX⟩ := u
  refine ⟨N, X, fN, fun g hg => hX g ?_⟩
  obtain ⟨⟨a, b⟩, c⟩ := hg
  exact ⟨⟨a, h b⟩, c⟩

theorem generic_mono₂ {K L : Fld} {P : Ideal Zb} {R : Rep n (Ol p)} (fL : FiniteDimensional ℚ L) (h : K ≤ L)
    (u : DeRhamReciprocity.IsPotentiallyGenericAt K P R) : DeRhamReciprocity.IsPotentiallyGenericAt L P R := by
  intro N T fN hT
  refine u (N ⊔ L) T inferInstance fun g hg => hT g ?_
  obtain ⟨⟨a, _⟩, c⟩ := hg
  exact ⟨⟨a, gal_anti le_sup_right c⟩, gal_anti le_sup_left c⟩

theorem img_sub {K L : Fld} {U R' : Rep n (Ol p)}
    (keep : ∀ g ∈ Gal K, ∃ h ∈ Gal L, eps p h = eps p g ∧ U h = U g ∧ R' h = R' g) :
    (fun g => (gen U g).val) '' DeRhamReciprocity.RegularElements K R' ⊆ (fun g => (gen U g).val) '' DeRhamReciprocity.RegularElements L R' := by
  rintro _ ⟨g, ⟨⟨gK, ge⟩, gs⟩, rfl⟩
  obtain ⟨h, hL, he, hU, hR'⟩ := keep g gK
  refine ⟨h, ⟨⟨hL, he.trans ge⟩, ?_⟩, ?_⟩
  · simpa [gen, hR'] using gs
  · simp [gen, hU]

theorem span_of_forall_exists_eq {K L : Fld} {R R' : Rep n (Ol p)}
    (keep : ∀ g ∈ Gal K, ∃ h ∈ Gal L, eps p h = eps p g ∧ R h = R g ∧ R' h = R' g)
    (s : DeRhamReciprocity.RegularElementsSpan₂ K R R') : DeRhamReciprocity.RegularElementsSpan₂ L R R' := by
  refine ⟨top_le_iff.1 (s.1 ▸ Submodule.span_mono (img_sub keep)), top_le_iff.1 (s.2 ▸ Submodule.span_mono
    (img_sub fun g hg => ?_))⟩
  obtain ⟨h, a, b, _, d⟩ := keep g hg
  exact ⟨h, a, b, d, d⟩

theorem conj_ex : ∃ c : G, GreenbergWilesCohomology.Conj c := by
  obtain ⟨φ⟩ : Nonempty (Qb →+* ℂ) := ⟨(IsAlgClosed.lift : Qb →ₐ[ℚ] ℂ).toRingHom⟩
  obtain ⟨c, hc⟩ := CharactersWithLocalConditions.exists_conj φ
  exact ⟨c, φ, hc⟩

theorem conj_sq {c : G} (hc : GreenbergWilesCohomology.Conj c) : c * c = 1 := by
  obtain ⟨φ, hφ⟩ := hc
  ext x
  apply φ.injective
  rw [AlgEquiv.mul_apply, hφ, hφ]
  simp

theorem conj_inv {c : G} (hc : GreenbergWilesCohomology.Conj c) : c⁻¹ = c := inv_eq_of_mul_eq_one_right (conj_sq hc)

theorem conj_not_mem_gal_imaginaryQuadratic {E₀ : Fld} {c : G} (iq : ImaginaryQuadratic E₀) (hc : GreenbergWilesCohomology.Conj c) : c ∉ Gal E₀ := by
  intro hE
  obtain ⟨d, δ, hd, hδ, rfl⟩ := iq
  have e : c δ = δ := mem_gal.1 hE δ (IntermediateField.mem_adjoin_simple_self ℚ δ)
  obtain ⟨φ, hφ⟩ := hc
  have h1 := hφ δ
  rw [e] at h1
  have him : (φ δ).im = 0 := Complex.conj_eq_iff_im.1 h1.symm
  have h2 : (φ δ) ^ 2 = -(d : ℂ) := by rw [← map_pow, hδ]; simp
  have h3 := congrArg Complex.re h2
  rw [pow_two, Complex.mul_re, him] at h3
  simp at h3
  have : (0 : ℝ) < d := by exact_mod_cast hd
  nlinarith [mul_self_nonneg (φ δ).re]

theorem mem_gal_of_mem_gal_kp {L L' : Fld} (hL : Fd L) (hL' : Fd L') (le : L ≤ L') {h : G} (h1 : h ∈ Gal (kp L'))
    (h2 : h ∈ Gal L) : h ∈ Gal L' := by
  by_contra hn
  obtain ⟨c, hc⟩ := conj_ex
  have e := gal_anti le (hL'.1.two h h1 c (PolarisedDeformation.kb.conj_mem hc) hn (hL'.1.cx c hc))
  exact hL.1.cx c hc (by simpa using mul_mem (inv_mem h2) e)

theorem disjoint_of_disjoint_realSubfield {L L' Y : Fld} (hL : Fd L) (hL' : Fd L') (le : L ≤ L') (hLY : L ≤ Y)
    (d : LinearlyDisjointFromGalois (kp L) (kp L') Y) : LinearlyDisjointFromGalois L L' Y := by
  intro g hg
  obtain ⟨h, hh, e⟩ := d g (gal_anti hL.1.le hg)
  refine ⟨h, mem_gal_of_mem_gal_kp hL hL' le hh ?_, e⟩
  simpa using mul_mem hg (inv_mem (gal_anti hLY e))

theorem spl_of {L E₀ : Fld} {P : Ideal Zb} (hL : Fd L) (iq : ImaginaryQuadratic E₀) (hE : E₀ ≤ L) (hD : Dec P ≤ Gal E₀) :
    PolarisedDeformation.Spl L P := by
  intro g hg
  by_contra gL
  obtain ⟨c, hc⟩ := conj_ex
  have e := gal_anti hE (hL.1.two g (Subgroup.mem_inf.1 hg).2 c (PolarisedDeformation.kb.conj_mem hc) gL (hL.1.cx c hc))
  exact conj_not_mem_gal_imaginaryQuadratic iq hc (by simpa using mul_mem (inv_mem (hD (Subgroup.mem_inf.1 hg).1)) e)

theorem norm_conj {L : Fld} {c : G} (hL : Fd L) (hc : GreenbergWilesCohomology.Conj c) {g : G} (hg : g ∈ Gal L) :
    c * g * c⁻¹ ∈ Gal L := by
  have cm := PolarisedDeformation.kb.conj_mem (K := L) hc
  have h1 : c * g ∉ Gal L := fun e => hL.1.cx c hc (by simpa using mul_mem e (inv_mem hg))
  have h2 : c⁻¹ ∉ Gal L := fun e => hL.1.cx c hc (by simpa using inv_mem e)
  exact hL.1.two _ (mul_mem cm (gal_anti hL.1.le hg)) _ (inv_mem cm) h1 h2

theorem conj_cancel {c : G} (hc : GreenbergWilesCohomology.Conj c) (g : G) : c * (c * g * c⁻¹) * c⁻¹ = g := by
  rw [conj_inv hc]
  calc c * (c * g * c) * c = (c * c) * g * (c * c) := by simp only [mul_assoc]
    _ = g := by rw [conj_sq hc, one_mul, mul_one]

theorem norm_iff {L : Fld} {c : G} (hL : Fd L) (hc : GreenbergWilesCohomology.Conj c) (g : G) :
    g ∈ Gal L ↔ c * g * c⁻¹ ∈ Gal L :=
  ⟨norm_conj hL hc, fun h => by simpa [conj_cancel hc] using norm_conj hL hc h⟩

theorem box_conjugate {L : Fld} {c : G} {lo hi : ℤ} {R' : Rep n (Ol p)} (tr : (FramedDeformation.crystallineBoxCondition p n lo hi).Tr) (hL : Fd L)
    (hc : GreenbergWilesCohomology.Conj c) (hb : ∀ P : Ideal Zb, P.IsMaximal → (p : Zb) ∈ P → AutomorphyLifting.X.IsCrystallineWeightsIn n lo hi L P R')
    (P : Ideal Zb) (hP : P.IsMaximal) (hp : (p : Zb) ∈ P) : AutomorphyLifting.X.IsCrystallineWeightsIn n lo hi L P (NormFunctor.cjR c R') := by
  have mx : (c • P).IsMaximal := Ideal.map_isMaximal_of_equiv (MulSemiringAction.toRingEquiv G Zb c)
  have fix : c • (p : Zb) = p := map_natCast (MulSemiringAction.toRingHom G Zb c) p
  have hp' : (p : Zb) ∈ c • P := fix ▸ Ideal.smul_mem_pointwise_smul c _ _ hp
  have := tr c L L (c • P) R' (NormFunctor.cjR c R') hL.1.fd hL.1.fd (norm_iff hL hc)
    (fun g _ => by
      simp only [NormFunctor.cjR]; congr 1
      have := conj_cancel hc g; rwa [conj_inv hc] at this ⊢) (hb _ mx hp')
  rwa [smul_smul, conj_sq hc, one_smul] at this

theorem box_of_deRham_weights_bounded {k : Fld} {P : Ideal Zb} {R : Rep n (Ol p)} {μ : HodgeTateWeightFamily p} {A lo hi : ℤ}
    (hA : ∀ j, ∀ x ∈ μ j, |x| ≤ A) (h1 : lo ≤ -A) (h2 : A ≤ hi)
    (cr : PadicHodge.D.cris n p k P R ∧ ∃ M : HodgeTateWeightFamily p, PadicHodge.D.dR n p k P R M ∧
      ∀ j, Induces j P → ∀ x ∈ M j, (∃ y ∈ μ j, y ≤ x) ∧ ∃ y ∈ μ j, x ≤ y) : AutomorphyLifting.X.IsCrystallineWeightsIn n lo hi k P R := by
  obtain ⟨c, M, d, hM⟩ := cr
  refine ⟨c, M, d, fun j hj x hx => ?_⟩
  obtain ⟨⟨y, hy, e⟩, ⟨z, hz, f⟩⟩ := hM j hj x hx
  have a := abs_le.1 (hA j y hy)
  have b := abs_le.1 (hA j z hz)
  constructor <;> linarith [a.1, b.2]

end NormFunctor.ConjugateBoxCondition
end
end
section

open scoped Matrix Classical NumberField Pointwise
open CharactersWithLocalConditions LocalLiftingRing IsLocalRing NumberField
open AutomorphyLiftingStatement hiding Pl
open PolarisedDeformation hiding IsAttachedIntegerExponent hp hf Rg Known Out Res
open AutomorphyLifting.E (IsAttachedHalfExponent hf)
open AdelicSymplecticBasics (Pl Fv)
open AutomorphicRepresentationsGL (Cusp)
open FramedDeformation (CyclotomicTowerGroup)
set_option linter.unusedVariables false

noncomputable section
namespace NormFunctor
namespace C
def LiftPhi : Prop := ∀ (p n : ℕ) [Fact p.Prime] (ι : Ql p ≃+* ℂ) (K Y : Fld) [NumberField K] (μ : HodgeTateWeightFamily p)
  (R R' : Rep n (Ol p)) (π' : Cusp K (Fin n)) (B₀ : Finset ℕ) (Z₀ : Fld)
  (Φ : ∀ (L' : Fld) [NumberField L'], Cusp L' (Fin n) → Prop), 1 < n → Fd K → DeRhamReciprocity.IsAvoidField K Y → IsRep (Gal K) R →
  AutomorphyLifting.UnrAe K R → DeRhamReciprocity.Aut K ι (hf n) μ R' π' → DeRhamReciprocity.IsSphericalOverP p π' → DeRhamReciprocity.ResiduallyCongruentWithPairings False K (hf n) R R' → DeRhamReciprocity.RegularElementsSpan₂ K R R' →
  (∀ P : Ideal Zb, P.IsMaximal → (p : Zb) ∉ P → DeRhamReciprocity.MonEq K P R R' ∧ DeRhamReciprocity.IsPotentiallyGenericAt K P R') → DeRhamReciprocity.IsConnectedOverP R' R →
  FiniteDimensional ℚ Z₀ →
  (∀ A : ℕ, ∃ lo hi : ℤ, lo ≤ hi ∧ ∀ (L' : Fld) [NumberField L'] [IsCMField L'] (E₀ : Fld) (B : Finset ℕ) (π₁ : Cusp L' (Fin n))
    (wt : (L' →+* ℂ) → Fin n → ℤ) (S : Finset (Pl L')), K ≤ L' → B₀ ⊆ B → p ∈ B → (∃ b ∈ B, b.Prime ∧ b ≠ p ∧ b ∉ B₀) →
    DeRhamReciprocity.Aut L' ι (hf n) μ R' π₁ → (∀ P : Ideal Zb, P.IsMaximal → Off B P ∨ (p : Zb) ∈ P → Sph π₁ P) → π₁.Wt wt →
    (∀ τ i, |wt τ i| ≤ A) → Submodule.span (Ql p) ((fun g => (gen R' g).val) '' CyclotomicTowerGroup p L') = ⊤ →
    (∀ P : Ideal Zb, P.IsMaximal → ¬ Off B P → AutomorphyLiftingStatement.loc (kp L') P ≤ Gal L' ⊓ Gal Z₀) →
    (∀ w P, TameTaylorWilesSystems.Ov w P → (Off B P ↔ w ∉ S)) → AdmissibleFieldData p n L' E₀ S →
    (∀ w ∉ S, ∀ P, TameTaylorWilesSystems.Ov w P → UnitarySimilitudeShimura.HasFrobeniusCharpoly ι L' P R' (UnitaryTraceFormula.NormalizedHeckePolynomial n w (AutomorphicTensorProduct.sat (π₁.loc w)))) →
    ∃ J : LvJ L' n, IsHyperspecialOutsideLevel p J S ∧ HasLocalFixedVectors π₁ J ∧ DegreeShiftingLocalGlobal₂ ι wt J S E₀ (torBox p n lo hi) R' ∧
      ∀ π : Cusp L' (Fin n), π.Wt wt → HasLocalFixedVectors π J → Φ L' π) →
  ∃ (L : Fld) (_ : NumberField L) (π : Cusp L (Fin n)), DeRhamReciprocity.Ext K L Y ∧ DeRhamReciprocity.IsAttachedToUnitaryCuspForm False L ι (hf n) μ R π ∧ Φ L π
end C
end NormFunctor
end
end
section

open scoped Matrix Classical NumberField Pointwise
open CharactersWithLocalConditions LocalLiftingRing IsLocalRing NumberField Filter MvPolynomial
open AutomorphyLiftingStatement hiding Pl
open PolarisedDeformation hiding IsAttachedIntegerExponent hp hf Rg Known Out Res
open AutomorphyLifting.E (IsAttachedHalfExponent hf)
open AdelicSymplecticBasics (Pl Fv)
open AutomorphicRepresentationsGL (Cusp)
open ArithmeticGroupCohomology (Level GLa GLq rationalToAdelicGL₅ localToAdelicGL localComponentGL prodGL IsLev)
open FramedDeformation (Trc HasRepresentativeNear TaylorWilesPrimes CyclotomicTowerGroup BlockMatrix₃ GlobalLiftingData BlockLocalCondition OPt)
set_option linter.unusedVariables false

noncomputable section
namespace NormFunctor
section gl
variable {L : Fld} [NumberField L] {m l : ℕ} {J : LvJ L m} [Fact l.Prime] {E : Cf l} [IsCMField L]
def DegreeShiftingLevelCharpoly {S : Finset (Pl L)} {d q n : ℕ} (W : levelArithmeticSubgroup l J →* Matrix (Fin d) (Fin d) (OE E)) (θ' : IxS m S → OE E)
    (T : Finset (Ideal Zb)) (𝒯 : TorsionLocalCondition l (Fin m)) (R' : Rep m (Ol l)) (N₁ cg : ℕ) (ε' : ℝ → ℝ) (Kf : ℝ → ℕ → ℕ)
    (Cw : Set (Pl L)) (b : ℕ) (Q : TaylorWilesPrimes q) (Y : TaylorWilesLevelData E L m q n (GLa L m) (levelAwayFromPrime l J) (sphericalHeckeMultiset m S)) {s : ℕ} (g : MvPolynomial Y.I (OE E))
    (𝔍 : Fin (s + 1) → Ideal Y.T₁) : Prop :=
  ‖(l : Ql l)‖ ^ cg ≤ ‖((aeval (θ' ∘ Y.inj) g : OE E) : Ql l)‖ ∧
    (∀ f ∈ (Ideal.span {rename Sum.inl g} * ∏ i, 𝔍 i) ^ N₁, ∀ j, AnnihilatesLatticeCohomology Y.a₁ (arithmeticSubgroupEmbedding l J) W (IntegersModPrimePow E b) j f) ∧
    ∀ (i : Fin (s + 1)) (ε : ℝ) (K K' : ℕ) (E' : Cf l) (hE : E ≤ E') (x : Y.T₁ →+* Trc E' K)
      (t δ : Fin q × Fin m → OE E'), 0 < ε → Kf ε K' ≤ K → K ≤ b → FiniteDimensional ℚ_[l] E' →
      𝔍 i ≤ RingHom.ker x → (∀ o, x (C o) = mkT E' K (incO hE o)) → (∀ z, IsUnit (t z)) →
      (∀ z, x (X (Sum.inr (Sum.inl z))) = mkT E' K (δ z)) →
      (∀ z : Fin q × Fin m, x (X (Sum.inr (Sum.inr z))) = mkT E' K (∏ a ∈ TameTaylorWilesSystems.firstS m (z.2.val + 1), t (z.1, a))) →
      (∀ a, HasRepresentativeNear (ε' ε) (x (X (Sum.inl a))) (θ' (Y.inj a))) → (∀ z, ‖(δ z : Ql l) - 1‖ ≤ ε' ε) →
      (∀ z : Fin q × Fin m, ‖((elementarySymmetricValue (fun a => t (z.1, a)) (z.2.val + 1) : OE E') : Ql l) - θ' (Y.sph z)‖ ≤ ε' ε) →
      ∃ ρ : G → Matrix (Fin m) (Fin m) (Trc E' K'),
        TorsionRepOfLevel L T R' 𝒯 Q ε (fun z => mkT E' K' (t z)) (fun z => mkT E' K' (δ z)) ρ ∧
        ∀ a P φ, (Y.inj a).1.1 ∈ Cw → TameTaylorWilesSystems.Ov (Y.inj a).1.1 P → IsFrob L P φ →
          Cmn (((-1) ^ ((Y.inj a).2.val + 1) * (Ideal.absNorm (Y.inj a).1.1.asIdeal : Trc E' K) ^
            (((Y.inj a).2.val + 1) * (Y.inj a).2.val / 2)) * x (X (Sum.inl a)))
            ((ρ φ⁻¹).charpoly.coeff (m - ((Y.inj a).2.val + 1)))
def DegreeShiftingWithHeckePolynomials (ι : Ql l ≃+* ℂ) (wt : (L →+* ℂ) → Fin m → ℤ) (J : LvJ L m) (S : Finset (Pl L)) (E₀ : Fld)
    (𝒯 : TorsionLocalCondition l (Fin m)) (R' : Rep m (Ol l)) : Prop :=
  ∀ (M : Fld) (u : ℕ) (h : Fin u → G) (δ₀ : ℝ), FiniteDimensional ℚ M → GalOver (kp L) M → L ≤ M →
  (∀ g ∈ Gal M, ∀ i j, ‖((gen R' g).val - 1) i j‖ < 1) → (∀ i, h i ∈ CyclotomicTowerGroup l L) → 0 < δ₀ →
  ∃ (E₂ : Cf l) (h' : Fin u → G) (Kn : ℕ → Fld) (c₀ : ℕ), FiniteDimensional ℚ_[l] E₂ ∧
    (∀ i, h' i ∈ CyclotomicTowerGroup l L ∧ (h i)⁻¹ * h' i ∈ Gal M) ∧ (∀ n, FiniteDimensional ℚ (Kn n)) ∧
    (∀ n, ∀ g ∈ Gal L, ∀ g' ∈ Gal L, g * g' * g⁻¹ * g'⁻¹ ∈ Gal (Kn n)) ∧
  ∀ c ≥ c₀, ∀ E : Cf l, E₂ ≤ E → FiniteDimensional ℚ_[l] E → (∀ g ∈ Gal L, ∀ i j, (gen R' g).val i j ∈ OE E) →
  ∀ (V : Type) [AddCommGroup V] [Module ℂ V] (ρC : Representation ℂ (GLq L m) V) (d : ℕ)
    (W : levelArithmeticSubgroup l J →* Matrix (Fin d) (Fin d) (OE E)) (θ' : IxS m S → OE E) (T : Finset (Ideal Zb)) (q : ℕ) (ιq : Fin q → Fin u),
    AutomorphicCohomology.IsWt wt ρC → LatOf ι ρC W → (∀ x, IsHeckeEigenvalueOfRep R' x.1.1 (x.2.val + 1) (θ' x)) →
    (∀ w P, TameTaylorWilesSystems.Ov w P → (GreenbergWilesCohomology.Out (kp L) T P ↔ w ∉ S)) →
  ∃ (s N₁ cg : ℕ) (ε' : ℝ → ℝ) (Kf : ℝ → ℕ → ℕ), (∀ ε > 0, 0 < ε' ε) ∧
  ∀ (n b : ℕ) (Q : TaylorWilesPrimes q) (Y : TaylorWilesLevelData E L m q n (GLa L m) (levelAwayFromPrime l J) (sphericalHeckeMultiset m S)), b ≤ n → Q.Ok l n (kp L) L T →
    (∀ i, Dec (Q.P i) ≤ Gal L ∧ (h' (ιq i))⁻¹ * Q.φ i ∈ Gal M ⊓ Gal (Kn n) ∧ δ₀ ≤ ‖(gen R' (Q.φ i)).val.charpoly.discr‖) →
    TwOf Y Q (placesOverSplitPrimes E₀ L) →
  ∃ (g : MvPolynomial Y.I (OE E)) (𝔍 : Fin (s + 1) → Ideal Y.T₁), DegreeShiftingLevelCharpoly W θ' T 𝒯 R' N₁ cg ε' Kf (heckeComparisonPlaces₂ l c E₀ L ∪ Set.range fun i => UnitaryLift.cP (Y.w i)) b Q Y g 𝔍
end gl
def DegreeShiftingLocalGlobalCharpoly : Prop := ∀ m A : ℕ, ∃ lo hi : ℤ, lo ≤ hi ∧ ∀ (L : Fld) [NumberField L] [IsCMField L] (l : ℕ) [Fact l.Prime]
  (ι : Ql l ≃+* ℂ) (wt : (L →+* ℂ) → Fin m → ℤ) (J : LvJ L m) (S : Finset (Pl L)) (E₀ : Fld) (R' : Rep m (Ol l))
  (π' : Cusp L (Fin m)), 1 < m → (∀ z : Qb, z ^ l = 1 → z ∈ L) → (∀ τ i, |wt τ i| ≤ A) → AdmissibleFieldData l m L E₀ S → IsHyperspecialOutsideLevel l J S →
  (∀ w ∈ UnitaryTraceFormula.ovP L l, J w = SymplecticTransfer.IntegralGLSubgroup w (Fin m)) → π'.Wt wt → IsUnitaryConjSelfDual π' → IsAttachedHalfExponent π' ι (hf m) R' →
  Submodule.span (Ql l) ((fun g => (gen R' g).val) '' CyclotomicTowerGroup l L) = ⊤ →
  IsPrincipalCongruenceLevel l J → (∀ w, ∃ y : (π'.loc w).Y, y ≠ 0 ∧ ∀ z ∈ J w, (π'.loc w).π z y = y) →
  (∀ w ∉ S, ∀ P, TameTaylorWilesSystems.Ov w P → UnitarySimilitudeShimura.HasFrobeniusCharpoly ι L P R' (UnitaryTraceFormula.NormalizedHeckePolynomial m w (AutomorphicTensorProduct.sat (π'.loc w)))) → DegreeShiftingWithHeckePolynomials ι wt J S E₀ (torBox l m lo hi) R'
namespace C
def DegreeShiftingWeakening : Prop := DegreeShiftingLocalGlobalCharpoly → DegreeShiftingLocalGlobal
def GalStepC : Prop := ∀ (L : Fld) [NumberField L] [IsCMField L] (m l : ℕ) [Fact l.Prime] (E : Cf l)
  (D : GlobalLiftingData l E m) (R' : Rep m (Ol l)) (𝒯 : TorsionLocalCondition l (Fin m)) (C₀ : BlockLocalCondition l m) (J : LvJ L m) (S : Finset (Pl L)) (d q s N₁ cg : ℕ)
  (W : levelArithmeticSubgroup l J →* Matrix (Fin d) (Fin d) (OE E)) (θ' : IxS m S → OE E) (ε' : ℝ → ℝ) (Kf : ℝ → ℕ → ℕ) (b : ℕ → ℕ)
  (Q : ℕ → TaylorWilesPrimes q) (Y : ∀ n, TaylorWilesLevelData E L m q n (GLa L m) (levelAwayFromPrime l J) (sphericalHeckeMultiset m S)) (g : ∀ n, MvPolynomial (Y n).I (OE E))
  (𝔍 : ∀ n, Fin (s + 1) → Ideal (Y n).T₁) (Iw : Set (Pl L)) (Cw : ℕ → Set (Pl L)) (U : Ultrafilter ℕ) (δ₀ : ℝ) (y' : (∀ n, (Y n).PP) →+* OE E)
  (Dn : ℕ → Set G) (ix : ∀ n, G → (Y n).PP) (ixc : ∀ n, G → ℕ → (Y n).PP),
  D.Ok → ¬ D.pol → D.L = L → D.F = kp L → (∀ g ∈ Gal L, (D.R' g).toBlocks₁₁.map ((↑) : OE E → Ql l) = (gen R' g).val) →
  TrT 𝒯 → LimitClosureCondition (bothBlocksCondition 𝒯) C₀ False D.F D.L (fun g => D.a g) →
  (∀ y : Pt D.R₀, y ∈ V D.R₀ D.J ↔ ∀ P : D.T, (l : Zb) ∈ P.1 → C₀ D.L P.1 fun g => (D.ρ (Sum.inl P) g).map y) →
  (U : Filter ℕ) ≤ atTop → Tendsto b atTop atTop → (∀ ε > 0, 0 < ε' ε) → 0 < δ₀ → (∀ x, IsHeckeEigenvalueOfRep R' x.1.1 (x.2.val + 1) (θ' x)) →
  (∀ n, (Q n).Ok l n D.F D.L D.T ∧ TwOf (Y n) (Q n) Iw ∧ DegreeShiftingLevelCharpoly W θ' D.T 𝒯 R' N₁ cg ε' Kf (Cw n) (b n) (Q n) (Y n) (g n) (𝔍 n) ∧
    ∀ i, l ^ n ∣ Ideal.absNorm ((Y n).w i).asIdeal - 1 ∧ IsFrob L ((Q n).P i) ((Q n).φ i) ∧
      δ₀ ≤ ‖(gen R' ((Q n).φ i)).val.charpoly.discr‖) →
  (∀ f, Tendsto (fun n => ((aeval θ' ((Y n).β (f n)) : OE E) : Ql l)) (U : Filter ℕ) (nhds (y' f : Ql l))) →
  (∀ n, ∀ γ ∈ Dn n, ∃ (w : Pl L) (P : Ideal Zb) (a : Fin m → (Y n).I), w ∈ Cw n ∧ TameTaylorWilesSystems.Ov w P ∧ IsFrob L P γ⁻¹ ∧
    (∀ k, ((Y n).inj (a k)).1.1 = w ∧ ((Y n).inj (a k)).2 = k) ∧ (∀ k : Fin m, k.val = 0 → ix n γ = X (Sum.inl (a k))) ∧
    (∀ k : Fin m, ixc n γ (m - (k.val + 1)) =
      (-1) ^ (k.val + 1) * (Ideal.absNorm w.asIdeal : (Y n).PP) ^ ((k.val + 1) * k.val / 2) * X (Sum.inl (a k))) ∧
    ixc n γ m = 1 ∧ ∀ i > m, ixc n γ i = 0) →
  (∀ n, Nonempty (Y n).I) →
  ∀ ε > (0 : ℝ), ∃ ε₁ > (0 : ℝ), ∀ z : (∀ n, (Y n).PP) →+* Ql l, (∀ o : OE E, z (constantLevelPolyPiHom Y (MvPowerSeries.C o)) = o) →
    (∀ f, y' f = 0 → ‖z f‖ ≤ ε₁) → z (fun n => (Y n).up (g n)) ≠ 0 ∧ ∀ i, TorPt Y U (fun n => 𝔍 n i) z →
      ∃ y : PolarisedDeformation.Pt D.R₀, ChangeOfWeight.GalPtY D U (fun _ : Fin 1 => 1) Q Dn ε (fun i _ => z (constantLevelPolyPiHom Y (etaVariable E i)))
        (fun γ => z fun n => ix n (γ n)) (fun γ i => z fun n => ixc n (γ n) i) y
end C
end NormFunctor
end
end
section

open scoped Matrix Classical NumberField Pointwise
open CharactersWithLocalConditions LocalLiftingRing IsLocalRing NumberField Filter MvPolynomial
open AutomorphyLiftingStatement hiding Pl
open PolarisedDeformation hiding IsAttachedIntegerExponent hp hf Rg Known Out Res
open AutomorphyLifting.E (IsAttachedHalfExponent hf)
open AdelicSymplecticBasics (Pl Fv)
open AutomorphicRepresentationsGL (Cusp)
open ArithmeticGroupCohomology (Level GLa GLq rationalToAdelicGL₅ localToAdelicGL localComponentGL prodGL IsLev)
open FramedDeformation (Trc HasRepresentativeNear TaylorWilesPrimes CyclotomicTowerGroup BlockMatrix₃ GlobalLiftingData BlockLocalCondition OPt)
set_option linter.unusedVariables false

noncomputable section
namespace NormFunctor
section gl
variable {L : Fld} [NumberField L] {m l : ℕ} {J : LvJ L m} [Fact l.Prime] {E : Cf l} [IsCMField L]
def LocalGlobalAtLevel {S : Finset (Pl L)} {q n : ℕ} (θ' : IxS m S → OE E)
    (T : Finset (Ideal Zb)) (𝒯 : TorsionLocalCondition l (Fin m)) (R' : Rep m (Ol l)) (ε' : ℝ → ℝ) (Kf : ℝ → ℕ → ℕ)
    (Cw : Set (Pl L)) (b : ℕ) (Q : TaylorWilesPrimes q) (Y : TaylorWilesLevelData E L m q n (GLa L m) (levelAwayFromPrime l J) (sphericalHeckeMultiset m S)) {s : ℕ}
    (𝔍 : Fin (s + 1) → Ideal Y.T₁) : Prop :=
    ∀ (i : Fin (s + 1)) (ε : ℝ) (K K' : ℕ) (E' : Cf l) (hE : E ≤ E') (x : Y.T₁ →+* Trc E' K)
      (t δ : Fin q × Fin m → OE E'), 0 < ε → Kf ε K' ≤ K → K ≤ b → FiniteDimensional ℚ_[l] E' →
      𝔍 i ≤ RingHom.ker x → (∀ o, x (C o) = mkT E' K (incO hE o)) → (∀ z, IsUnit (t z)) →
      (∀ z, x (X (Sum.inr (Sum.inl z))) = mkT E' K (δ z)) →
      (∀ z : Fin q × Fin m, x (X (Sum.inr (Sum.inr z))) = mkT E' K (∏ a ∈ TameTaylorWilesSystems.firstS m (z.2.val + 1), t (z.1, a))) →
      (∀ a, HasRepresentativeNear (ε' ε) (x (X (Sum.inl a))) (θ' (Y.inj a))) → (∀ z, ‖(δ z : Ql l) - 1‖ ≤ ε' ε) →
      (∀ z : Fin q × Fin m, ‖((elementarySymmetricValue (fun a => t (z.1, a)) (z.2.val + 1) : OE E') : Ql l) - θ' (Y.sph z)‖ ≤ ε' ε) →
      ∃ ρ : G → Matrix (Fin m) (Fin m) (Trc E' K'),
        TorsionRepOfLevel L T R' 𝒯 Q ε (fun z => mkT E' K' (t z)) (fun z => mkT E' K' (δ z)) ρ ∧
        ∀ a P φ, (Y.inj a).1.1 ∈ Cw → TameTaylorWilesSystems.Ov (Y.inj a).1.1 P → IsFrob L P φ →
          Cmn (((-1) ^ ((Y.inj a).2.val + 1) * (Ideal.absNorm (Y.inj a).1.1.asIdeal : Trc E' K) ^
            (((Y.inj a).2.val + 1) * (Y.inj a).2.val / 2)) * x (X (Sum.inl a)))
            ((ρ φ⁻¹).charpoly.coeff (m - ((Y.inj a).2.val + 1)))
end gl
namespace C
def GalStepD : Prop := ∀ (L : Fld) [NumberField L] [IsCMField L] (m l : ℕ) [Fact l.Prime] (E : Cf l)
  (D : GlobalLiftingData l E m) (R' : Rep m (Ol l)) (𝒯 : TorsionLocalCondition l (Fin m)) (C₀ : BlockLocalCondition l m) (J : LvJ L m) (S : Finset (Pl L)) (q s : ℕ)
  (θ' : IxS m S → OE E) (ε' : ℝ → ℝ) (Kf : ℝ → ℕ → ℕ) (b : ℕ → ℕ)
  (Q : ℕ → TaylorWilesPrimes q) (Y : ∀ n, TaylorWilesLevelData E L m q n (GLa L m) (levelAwayFromPrime l J) (sphericalHeckeMultiset m S))
  (𝔍 : ∀ n, Fin (s + 1) → Ideal (Y n).T₁) (Iw : Set (Pl L)) (Cw : ℕ → Set (Pl L)) (U : Ultrafilter ℕ) (δ₀ : ℝ)
  (Dn : ℕ → Set G) (ix : ∀ n, G → (Y n).PP) (ixc : ∀ n, G → ℕ → (Y n).PP),
  D.Ok → ¬ D.pol → D.L = L → D.F = kp L → (∀ g ∈ Gal L, (D.R' g).toBlocks₁₁.map ((↑) : OE E → Ql l) = (gen R' g).val) →
  TrT 𝒯 → LimitClosureCondition (bothBlocksCondition 𝒯) C₀ False D.F D.L (fun g => D.a g) →
  (∀ y : Pt D.R₀, y ∈ V D.R₀ D.J ↔ ∀ P : D.T, (l : Zb) ∈ P.1 → C₀ D.L P.1 fun g => (D.ρ (Sum.inl P) g).map y) →
  (U : Filter ℕ) ≤ atTop → Tendsto b atTop atTop →
  (∀ n, (Q n).Ok l n D.F D.L D.T ∧ TwOf (Y n) (Q n) Iw ∧ LocalGlobalAtLevel θ' D.T 𝒯 R' ε' Kf (Cw n) (b n) (Q n) (Y n) (𝔍 n) ∧
    ∀ i, l ^ n ∣ Ideal.absNorm ((Y n).w i).asIdeal - 1 ∧ IsFrob L ((Q n).P i) ((Q n).φ i) ∧
      δ₀ ≤ ‖(gen R' ((Q n).φ i)).val.charpoly.discr‖) →
  (∀ n, ∀ γ ∈ Dn n, ∃ (w : Pl L) (P : Ideal Zb) (a : Fin m → (Y n).I), w ∈ Cw n ∧ TameTaylorWilesSystems.Ov w P ∧ IsFrob L P γ⁻¹ ∧
    (∀ k, ((Y n).inj (a k)).1.1 = w ∧ ((Y n).inj (a k)).2 = k) ∧ (∀ k : Fin m, k.val = 0 → ix n γ = X (Sum.inl (a k))) ∧
    (∀ k : Fin m, ixc n γ (m - (k.val + 1)) =
      (-1) ^ (k.val + 1) * (Ideal.absNorm w.asIdeal : (Y n).PP) ^ ((k.val + 1) * k.val / 2) * X (Sum.inl (a k))) ∧
    ixc n γ m = 1 ∧ ∀ i > m, ixc n γ i = 0) →
  (∀ n, Nonempty (Y n).I) →
  ∀ (ε : ℝ) (K₀ : ℕ), 0 < ε → ε < 1 → ε ≤ ‖(l : Ql l)‖ ^ K₀ → ‖(l : Ql l)‖ ^ K₀ < δ₀ → 0 ≤ ε' ε →
  ∀ z : (∀ n, (Y n).PP) →+* Ql l, (∀ o : OE E, z (constantLevelPolyPiHom Y (MvPowerSeries.C o)) = o) →
    (∀ f, (∀ᶠ n in (U : Filter ℕ), f n = 0) → z f = 0) →
    (∀ a : ∀ n, (Y n).I, ∀ᶠ n in (U : Filter ℕ), ‖z (fun n => X (Sum.inl (a n))) - θ' ((Y n).inj (a n))‖ ≤ ε' ε) →
    (∀ v, ∀ᶠ n in (U : Filter ℕ), ‖z (fun n => X (Sum.inr v)) - θ' ((Y n).sph v)‖ ≤ ε' ε) →
    (∀ i, ‖z (constantLevelPolyPiHom Y (etaVariable E i))‖ ≤ ε' ε) → ∀ i, TorPt Y U (fun n => 𝔍 n i) z →
      ∃ y : PolarisedDeformation.Pt D.R₀, ChangeOfWeight.GalPtY D U (fun _ : Fin 1 => 1) Q Dn ε (fun i _ => z (constantLevelPolyPiHom Y (etaVariable E i)))
        (fun γ => z fun n => ix n (γ n)) (fun γ i => z fun n => ixc n (γ n) i) y
end C
end NormFunctor
end
end
section

open scoped Matrix Classical NumberField
open CharactersWithLocalConditions LocalLiftingRing IsLocalRing NumberField Filter MvPolynomial
open AutomorphyLiftingStatement hiding Pl
open PolarisedDeformation hiding IsAttachedIntegerExponent hp hf Rg Known Out Res
open AdelicSymplecticBasics (Pl Fv)
open ArithmeticGroupCohomology (GLa)
open FramedDeformation (Trc HasRepresentativeNear TaylorWilesPrimes)

noncomputable section
namespace NormFunctor.DegreeShiftingLevelRestriction
variable {L : Fld} [NumberField L] {m l : ℕ} {J : LvJ L m} [Fact l.Prime] {E : Cf l}

theorem degreeShiftingLevel_of_charpoly {S : Finset (Pl L)} {d q n : ℕ} (hm : 0 < m) (W : levelArithmeticSubgroup l J →* Matrix (Fin d) (Fin d) (OE E))
    (θ' : IxS m S → OE E) (T : Finset (Ideal Zb)) (𝒯 : TorsionLocalCondition l (Fin m)) (R' : Rep m (Ol l)) (N₁ cg : ℕ)
    (ε' : ℝ → ℝ) (Kf : ℝ → ℕ → ℕ) (Cw Cw' : Set (Pl L)) (b : ℕ) (Q : TaylorWilesPrimes q)
    (Y : TaylorWilesLevelData E L m q n (GLa L m) (levelAwayFromPrime l J) (sphericalHeckeMultiset m S)) {s : ℕ} (g : MvPolynomial Y.I (OE E))
    (𝔍 : Fin (s + 1) → Ideal Y.T₁) (hsub : Cw ⊆ Cw') (h : DegreeShiftingLevelCharpoly W θ' T 𝒯 R' N₁ cg ε' Kf Cw' b Q Y g 𝔍) :
    DegreeShiftingLevel W θ' T 𝒯 R' N₁ cg ε' Kf Cw b Q Y g 𝔍 := by
  refine ⟨h.1, h.2.1, fun i ε K K' E' hE x t δ h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 => ?_⟩
  obtain ⟨ρ, hρ, hc⟩ := h.2.2 i ε K K' E' hE x t δ h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12
  refine ⟨ρ, hρ, fun a P φ hw h0 hov hfr => ?_⟩
  have hC := hc a P φ (hsub hw) hov hfr
  rw [h0] at hC
  simp only [zero_add, pow_one, mul_zero, Nat.zero_div, pow_zero, mul_one, neg_one_mul] at hC
  obtain ⟨o, e1, e2⟩ := hC
  have : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
  refine ⟨-o, ?_, ?_⟩
  · rw [map_neg, e1, neg_neg]
  · rw [map_neg, e2, Matrix.trace_eq_neg_charpoly_coeff, Fintype.card_fin]

end NormFunctor.DegreeShiftingLevelRestriction

end
end
