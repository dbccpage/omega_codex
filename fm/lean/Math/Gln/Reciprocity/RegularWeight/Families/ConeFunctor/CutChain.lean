import Gln.Reciprocity.RegularWeight.Families.GaloisDeformations.BlockDiagonalConjugation
import Gln.Reciprocity.RegularWeight.Families.GaloisDeformations.WeightStages
import Gln.Reciprocity.RegularWeight.Families.ChangeOfWeight.CoefficientFunctor
import Gln.Reciprocity.RegularWeight.Families.ConeFunctor.ExactSequence
import Gln.Reciprocity.RegularWeight.Families.Patching.HeckeActionTransfer
section

open scoped Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing PolarisedDeformation FramedDeformation IsLocalRing

noncomputable section
namespace ChangeOfWeight
namespace GaloisPointGluing

theorem pt_apply {l : ℕ} [Fact l.Prime] {E : Cf l} {A : CompleteNoetherianLocalAlgebra E} (y : OPt A) (c : A.R) :
    OPt.pt y c = ((y c : OE E) : Ql l) := rfl

section
variable {l : ℕ} [Fact l.Prime] {E : Cf l} {m q k : ℕ} {D : GlobalLiftingData l E m} {U : Ultrafilter ℕ}
  {A' : CompleteNoetherianLocalAlgebra E} {Δ Tp : Type} [Monoid Δ] [One Tp] (F : FixedWeightSetting E m q k D U A'.R Δ Tp)

theorem alg_O {Dn : ℕ → Set G} (z : F.𝒜.𝔇.Tr l →+* Ql l) (ξ : OPt F.Z.R) (hL : F.HeckeGaloisLinkedPlain Dn z (OPt.pt ξ))
    (o : OE E) : z (F.𝒜.𝔇.alg l (algebraMap (OE E) A'.R o)) = (o : Ql l) := by
  have h1 : algebraMap (OE E) A'.R o = F.sA (algebraMap (OE E) F.S.R o) := (F.sA.commutes o).symm
  rw [h1, hL.2, pt_apply, F.sZ.commutes, ξ.commutes]
  rfl

theorem alg_O' {Dn : ℕ → Set G} (z z' : F.𝒜.𝔇.Tr l →+* Ql l) (ξ : OPt F.Z.R) (hL : F.HeckeGaloisLinkedPlain Dn z (OPt.pt ξ))
    (hA : F.HeckeValuesAgree z z') (o : OE E) : z' (F.𝒜.𝔇.alg l (algebraMap (OE E) A'.R o)) = (o : Ql l) := by
  have h1 : algebraMap (OE E) A'.R o = F.sA (algebraMap (OE E) F.S.R o) := (F.sA.commutes o).symm
  rw [h1, hA.2, ← h1]
  exact alg_O F z ξ hL o

def zPt (z : F.𝒜.𝔇.Tr l →+* Ql l) (hz : ∀ o : OE E, z (F.𝒜.𝔇.alg l (algebraMap (OE E) A'.R o)) = (o : Ql l)) :
    A'.R →ₐ[OE E] Ql l :=
  { toRingHom := z.comp (F.𝒜.𝔇.alg l), commutes' := fun o => hz o }

def ePt {B : CompleteNoetherianLocalAlgebra E} (ξE : OPt B) (aE : A'.R →+* B.R)
    (hO : ∀ o : OE E, aE (algebraMap (OE E) A'.R o) = algebraMap (OE E) B.R o) : A'.R →ₐ[OE E] Ql l :=
  { toRingHom := (algebraMap (OE E) (Ql l)).comp ((ξE : B.R →+* OE E).comp aE),
    commutes' := fun o => by
      show algebraMap (OE E) (Ql l) (ξE (aE (algebraMap (OE E) A'.R o))) = algebraMap (OE E) (Ql l) o
      rw [hO, ξE.commutes]
      rfl }
end

end GaloisPointGluing
end ChangeOfWeight
end
end
section

open scoped Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing PolarisedDeformation FramedDeformation IsLocalRing

noncomputable section
namespace ChangeOfWeight
namespace GaloisPointGluing

section
variable {l : ℕ} [Fact l.Prime] {E : Cf l} {m q k : ℕ} {D : GlobalLiftingData l E m} {U : Ultrafilter ℕ}
  {A' : CompleteNoetherianLocalAlgebra E} {Δ Tp : Type} [Monoid Δ] [One Tp] {F : FixedWeightSetting E m q k D U A'.R Δ Tp} {r : ℕ}

theorem chainStep_new (ex : Fin k → ℕ) (Q : ℕ → TaylorWilesPrimes q) (Dn : ℕ → Set G) (X : WeightStepData F r) (a₀ : OPt F.A₀) (δ : ℕ)
    (hW : (X.W ex Q Dn a₀).Ok) (hJ : X.PlainStepCompatibility a₀ δ)
    (hkz : ∀ (x : A'.R) (M : ProfiniteCoefficientModule A'.R Δ), (∀ v : M.X, x • v = 0) → ∀ j (v : X.𝒦.K j M),
      F.𝒜.𝔇.alg l x • v = 0)
    (ξ : OPt F.Z.R) (ξE : OPt X.𝓔) (hg : ξE.comp X.g' = ξ) (hf : ξE.comp X.f' = X.dg 0)
    (z z' : F.𝒜.𝔇.Tr l →+* Ql l) (hL : F.HeckeGaloisLinkedPlain Dn z (OPt.pt ξ))
    (hU : ∀ t, z (F.𝒜.𝔇.utT l t) = ((X.dg 0 (X.bR t) : OE E) : Ql l))
    (hA : F.HeckeValuesAgree z z') (hU' : ∀ t, z' (F.𝒜.𝔇.utT l t) = z (F.𝒜.𝔇.utT l t))
    (hy : z' (F.𝒜.𝔇.alg l X.yA) = OPt.pt ξE (X.aE X.yA))
    (hG : Good X.𝒦 X.L.V₀ (RingHom.ker z') δ) :
    (X.W ex Q Dn a₀).HeckeGaloisLinked z' (OPt.pt ξE) := by
  refine ⟨fun x => ?_, fun s => ?_, fun a => ?_⟩
  · show z' (F.𝒜.Th x.1.1 x.2) = OPt.pt ξE ((((F.Z.r x.1.1).map X.g').toBlocks₁₁.charpoly).coeff x.2)
    rw [hA.1, hL.1 x.1.1 x.1.2 x.2, pt_apply, pt_apply, ← hg, AlgHom.comp_apply]
    exact congrArg (fun o : OE E => (o : Ql l))
      (congrArg ξE (map_coeff_charpoly_upperLeftBlock (X.g' : F.Z.R.R →+* X.𝓔.R) (F.Z.r x.1.1) x.2))
  · show z' (F.𝒜.𝔇.utT l s) = OPt.pt ξE (X.f' (X.bR s))
    rw [hU', hU, pt_apply, ← hf]
    rfl
  · have hO := alg_O' F z z' ξ hL hA
    have haO : ∀ o : OE E, X.aE (algebraMap (OE E) A'.R o) = algebraMap (OE E) X.𝓔.R o := hW.aO
    have heq := pts_eq (zPt F z' hO) (ePt ξE X.aE haO) _ ?_ hW.adjoin_dense₂
    · exact congrArg (fun φ : A'.R →ₐ[OE E] Ql l => φ a) heq
    intro s hs
    simp only [Set.mem_union, Set.mem_range, Set.mem_singleton_iff] at hs
    rcases hs with (⟨ib, rfl⟩ | ⟨i, rfl⟩) | rfl
    · show z' (F.𝒜.𝔇.alg l (F.𝒜.η ib.1 ib.2)) = ((ξE (X.aE (F.𝒜.η ib.1 ib.2)) : OE E) : Ql l)
      rw [← hJ.sη, hA.2, hL.2, hJ.sE, pt_apply, ← hg]
      rfl
    · show z' (F.𝒜.𝔇.alg l (X.L.σ i)) = ((ξE (X.aE (X.L.σ i)) : OE E) : Ql l)
      have h0 := zero_of_good X.𝒦 X.L.V₀ z' δ hG (F.𝒜.𝔇.alg l (X.L.σ i - X.L.e₀ i))
        (hkz _ _ (v0_kill X.L i))
      rw [map_sub, map_sub, sub_eq_zero] at h0
      have hec : X.L.e₀ i = algebraMap (OE E) A'.R (X.dg 0 (X.σR i)) := by
        have := hW.ec 0 i
        rw [if_pos rfl] at this
        exact this
      have haσ : X.aE (X.L.σ i) = X.f' (X.σR i) := hW.aσ i
      rw [h0, hec, hO, haσ, ← AlgHom.comp_apply, hf]
    · exact hy
end

end GaloisPointGluing
end ChangeOfWeight
end
end
section

open scoped Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing PolarisedDeformation FramedDeformation IsLocalRing

noncomputable section
namespace ChangeOfWeight
namespace GaloisPointGluing

section
variable {l : ℕ} [Fact l.Prime] {E : Cf l} {m q k : ℕ} {D : GlobalLiftingData l E m} {U : Ultrafilter ℕ}
  {A' : CompleteNoetherianLocalAlgebra E} {Δ Tp : Type} [Monoid Δ] [One Tp] {F : FixedWeightSetting E m q k D U A'.R Δ Tp} {r : ℕ}

theorem slope (ex : Fin k → ℕ) (Q : ℕ → TaylorWilesPrimes q) (Dn : ℕ → Set G) (X : WeightStepData F r) (a₀ : OPt F.A₀) (δ : ℕ)
    (hW : (X.W ex Q Dn a₀).Ok) (hJ : X.PlainStepCompatibility a₀ δ) (ξE : OPt X.𝓔) (hf : ξE.comp X.f' = X.dg 0)
    (z : F.𝒜.𝔇.Tr l →+* Ql l) (hU : ∀ t, z (F.𝒜.𝔇.utT l t) = ((X.dg 0 (X.bR t) : OE E) : Ql l)) :
    z (F.𝒜.𝔇.utT l X.t) / ((X.uc : OE E) : Ql l) - 1 = OPt.pt ξE (X.aE X.yA) ∧
      ‖z (F.𝒜.𝔇.utT l X.t) / ((X.uc : OE E) : Ql l) - 1‖ < 1 := by
  have haO : ∀ o : OE E, X.aE (algebraMap (OE E) A'.R o) = algebraMap (OE E) X.𝓔.R o := hW.aO
  have hu : X.u = algebraMap (OE E) A'.R X.uc * (1 + X.yA) ∧ X.uc ≠ 0 := hW.hu
  have haU : X.aE X.u = X.f' (X.bR X.t) := hW.aU
  have huc : ((X.uc : OE E) : Ql l) ≠ 0 := by
    intro h
    exact hu.2 (Subtype.ext h)
  have e1 : (X.dg 0 (X.bR X.t) : OE E) = X.uc * (1 + ξE (X.aE X.yA)) := by
    rw [← hf, AlgHom.comp_apply, ← haU, hu.1, map_mul, map_add, map_one, haO, map_mul, map_add, map_one,
      ξE.commutes]
    rfl
  have e2 : z (F.𝒜.𝔇.utT l X.t) / ((X.uc : OE E) : Ql l) - 1 = OPt.pt ξE (X.aE X.yA) := by
    rw [hU, e1, pt_apply]
    push_cast
    field_simp
    ring
  refine ⟨e2, ?_⟩
  rw [e2]
  exact LocalLiftingRing.pt_lt (ePt ξE X.aE haO) hJ.ym

theorem wStep (hC : T.ConcreteWeightStep) : T.WStepP := by
  intro l _ E m q k D U ex Q Dn A' Δ Tp _ _ F r δ X c₀ hc a ε₀ a₀ ξ z hH hJ hξ hN hL hU hG
  have hW := hH.ok
  obtain ⟨ξE, hg, hf⟩ := glue (X.W ex Q Dn a₀) hW 0 ξ hξ
  have hy0 : z (F.𝒜.𝔇.alg l X.yA) = 0 := zero_of_good F.𝒜.𝒦 (X.Vp 0) z δ hG _ hJ.ky
  have hO := alg_O F z ξ hL
  obtain ⟨hw, hnorm⟩ := slope ex Q Dn X a₀ δ hW hJ ξE hf z hU
  obtain ⟨z', hA, hU', hy', hG'⟩ := hJ.pcF z hy0 hnorm hG hO
  have hG'' : Good X.𝒦 X.L.V₀ (RingHom.ker z') δ := by
    have := (hJ.lat 0 (RingHom.ker z')).1 hG'
    rwa [if_pos rfl] at this
  have hLk := chainStep_new ex Q Dn X a₀ δ hW hJ hH.kz ξ ξE hg hf z z' hL hU hA hU' (hy'.trans hw) hG''
  have hcN : 4 * F.b + 4 ≤ X.c ∧ X.c ≤ F.N ∧ 6 * F.b + 6 ≤ F.N := hW.cN
  have hDg : ξE ∈ (X.W ex Q Dn a₀).DiagonalGaloisPoints 0 (X.W ex Q Dn a₀).c := by
    refine mem_Dg_of_sub_mem_spanAlgebraMapPow (X.W ex Q Dn a₀) hW 0 X.c hcN.2.1 (by omega) ξE hf hJ.dgN ?_
    intro y a' ha
    have h1 : ξE (X.g' y) = ξ y := by rw [← hg]; rfl
    show ξE (X.g' y) - a₀ a' ∈ spanAlgebraMapPow F.ϖ X.c (OE E)
    rw [h1]
    refine hN y a' ?_
    rw [← hJ.xg]
    exact ha
  obtain ⟨ξ₁, z₁, hD1, hLk1, hG1⟩ := hC E m q k D U ex Q Dn A' Δ Tp X.Wt X.Vw X.J X.Ref (fun _ => 0) r
    (X.W ex Q Dn a₀) δ z' ξE c₀ hc a ε₀ hH hDg hLk hG''
  have hGy : Good X.𝒦 (X.Vy 1) (RingHom.ker z₁) δ := by
    refine (hJ.lat 1 (RingHom.ker z₁)).2 ?_
    rw [if_neg (by decide)]
    exact hG1
  obtain ⟨zz, hA2, hU2, hG2⟩ := hJ.pcB z₁ hGy
  have hf1 : ξ₁.comp X.f' = X.dg 1 := hD1.1
  have hpush : X.g'.comp F.Z.f = X.f'.comp X.ιR := hW.push
  refine ⟨ξ₁.comp X.g', zz, ?_, ?_, ⟨fun γ hγ i => ?_, fun s => ?_⟩, fun t => ?_, hG2⟩
  · apply AlgHom.ext
    intro x
    have h1 : X.g' (F.Z.f x) = X.f' (X.ιR x) := AlgHom.congr_fun hpush x
    have h2 : ξ₁ (X.f' (X.ιR x)) = X.dg 1 (X.ιR x) := AlgHom.congr_fun hf1 (X.ιR x)
    show ξ₁ (X.g' (F.Z.f x)) = X.dg 1 (X.ιR x)
    rw [h1, h2]
  · intro y a' ha
    refine hD1.2 (X.g' y) a' ?_
    show Ideal.Quotient.mk _ a' = F.jΛ (X.xΛ (X.g' y))
    rw [ha, ← hJ.xg]
    rfl
  · rw [hA2.1]
    have := hLk1.1 (⟨γ, hγ⟩, i)
    refine this.trans ?_
    show ((ξ₁ ((((F.Z.r γ).map X.g').toBlocks₁₁.charpoly).coeff i) : OE E) : Ql l) =
      ((ξ₁ (X.g' (((F.Z.r γ).toBlocks₁₁.charpoly).coeff i)) : OE E) : Ql l)
    exact congrArg (fun o : OE E => (o : Ql l))
      (congrArg ξ₁ (map_coeff_charpoly_upperLeftBlock (X.g' : F.Z.R.R →+* X.𝓔.R) (F.Z.r γ) i).symm)
  · rw [hA2.2]
    have := hLk1.2.2 (F.sA s)
    refine this.trans ?_
    have hsE := hJ.sE s
    show ((ξ₁ (X.aE (F.sA s)) : OE E) : Ql l) = ((ξ₁ (X.g' (F.sZ s)) : OE E) : Ql l)
    rw [hsE]
  · rw [hU2]
    have := hLk1.2.1 t
    refine this.trans ?_
    show ((ξ₁ (X.f' (X.bR t)) : OE E) : Ql l) = _
    rw [← hf1]
    rfl
end

end GaloisPointGluing
end ChangeOfWeight
end
end
section

open scoped Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing PolarisedDeformation FramedDeformation IsLocalRing

noncomputable section
namespace ChangeOfWeight
namespace GaloisPointGluing

theorem localizedLength_eq_zero_iff {T : Type} [CommRing T] (𝔭 : Ideal T) [𝔭.IsPrime] (M : Type) [AddCommGroup M] [Module T M] :
    lgP 𝔭 M = 0 ↔ ∀ x : M, ∃ u, u ∉ 𝔭 ∧ u • x = 0 := by
  unfold lgP
  rw [Module.length_eq_zero_iff, LocalizedModule.subsingleton_iff]
  constructor
  · intro h x
    obtain ⟨u, hu, hx⟩ := h x
    exact ⟨u, hu, hx⟩
  · intro h x
    obtain ⟨u, hu, hx⟩ := h x
    exact ⟨u, hu, hx⟩

theorem localizedLength_eq_zero_of_le {T : Type} [CommRing T] {𝔭 𝔮 : Ideal T} [𝔭.IsPrime] [𝔮.IsPrime] (h : 𝔭 ≤ 𝔮) (M : Type)
    [AddCommGroup M] [Module T M] (hM : lgP 𝔮 M = 0) : lgP 𝔭 M = 0 := by
  rw [localizedLength_eq_zero_iff] at hM ⊢
  intro x
  obtain ⟨u, hu, hx⟩ := hM x
  exact ⟨u, fun hu' => hu (h hu'), hx⟩

theorem sup_of_chi {T : Type} [CommRing T] {Ob : Type 1} (𝒦 : DeltaFunctor T Ob) (a : Ob) (P : Ideal T) [P.IsPrime]
    (hc : 𝒦.chi P a ≠ 0) : 𝒦.Sup P a := by
  by_contra h
  apply hc
  unfold DeltaFunctor.chi alternatingLength
  apply Finset.sum_eq_zero
  intro k _
  have hk : lgP P (𝒦.K k a) = 0 := by
    by_contra h'
    exact h ⟨k, h'⟩
  rw [hk]
  simp

theorem sup_mono {T : Type} [CommRing T] {Ob : Type 1} (𝒦 : DeltaFunctor T Ob) (a : Ob) {P Q : Ideal T} [P.IsPrime]
    [Q.IsPrime] (h : P ≤ Q) (hs : 𝒦.Sup P a) : 𝒦.Sup Q a := by
  obtain ⟨j, hj⟩ := hs
  exact ⟨j, fun h0 => hj (localizedLength_eq_zero_of_le h _ h0)⟩

theorem spanAlgebraMapPow_antitone {l : ℕ} [Fact l.Prime] {E : Cf l} (ϖ : OE E) {c c' : ℕ} (h : c ≤ c') :
    spanAlgebraMapPow ϖ c' (OE E) ≤ spanAlgebraMapPow ϖ c (OE E) := by
  unfold spanAlgebraMapPow
  rw [Ideal.span_singleton_le_span_singleton]
  exact pow_dvd_pow _ h

section
variable {l : ℕ} [Fact l.Prime] {E : Cf l} {m q k : ℕ} {D : GlobalLiftingData l E m} {U : Ultrafilter ℕ}
  {A' : CompleteNoetherianLocalAlgebra E} {Δ Tp : Type} [Monoid Δ] [One Tp]

theorem near_mono (F : FixedWeightSetting E m q k D U A'.R Δ Tp) {a : OPt F.A₀} {c c' : ℕ} (h : c ≤ c') {ξ : OPt F.Z.R}
    (hN : F.Near a c' ξ) : F.Near a c ξ :=
  fun r a' ha => spanAlgebraMapPow_antitone _ h (hN r a' ha)

def DiagonalPointCondition (F : FixedWeightSetting E m q k D U A'.R Δ Tp) (Dn : ℕ → Set G) (V : ProfiniteCoefficientModule A'.R Δ) (δ c : ℕ) (a₀ : OPt F.A₀)
    (y : OPt D.R₀) (uv : Tp → Ql l) : Prop :=
  ∃ (ξ : OPt F.Z.R) (z : F.𝒜.𝔇.Tr l →+* Ql l), ξ.comp F.Z.f = y ∧ F.Near a₀ c ξ ∧ F.HeckeGaloisLinkedPlain Dn z (OPt.pt ξ) ∧
    (∀ t, z (F.𝒜.𝔇.utT l t) = uv t) ∧ Good F.𝒜.𝒦 V (RingHom.ker z) δ

theorem diagonalPointCondition_of_reflTransGen (F : FixedWeightSetting E m q k D U A'.R Δ Tp) (Dn : ℕ → Set G) (V : ProfiniteCoefficientModule A'.R Δ) (δ c : ℕ) (a₀ : OPt F.A₀)
    (y : OPt D.R₀) (Sw : (Tp → Ql l) → (Tp → Ql l) → Prop) (hS : F.MovesPreserveGood V Sw δ) {u u' : Tp → Ql l}
    (h : Relation.ReflTransGen Sw u u') (hs : DiagonalPointCondition F Dn V δ c a₀ y u) : DiagonalPointCondition F Dn V δ c a₀ y u' := by
  induction h with
  | refl => exact hs
  | tail _ hbc ih =>
    obtain ⟨ξ, z, h1, h2, h3, h4, h5⟩ := ih
    have hz : (fun t => z (F.𝒜.𝔇.utT l t)) = _ := funext h4
    obtain ⟨z', hA, hU, hG⟩ := hS z _ (by rw [hz]; exact hbc) (alg_O F z ξ h3) h5
    exact ⟨ξ, z', h1, h2, ⟨fun γ hγ i => by rw [hA.1]; exact h3.1 γ hγ i,
      fun s => by rw [hA.2]; exact h3.2 s⟩, hU, hG⟩

theorem diagonalPointCondition_weight_change (hW : T.WStepP) (ex : Fin k → ℕ) (Q : ℕ → TaylorWilesPrimes q) (Dn : ℕ → Set G)
    (F : FixedWeightSetting E m q k D U A'.R Δ Tp) (r δ : ℕ) (X : WeightStepData F r) (c₀ : G)
    (hc : ∀ g ∈ Gal D.L, c₀ * g * c₀⁻¹ ∈ Gal D.L) (a : (ℕ → G) → OE E) (ε₀ : ℝ) (a₀ : OPt F.A₀)
    (hH : (X.W ex Q Dn a₀).Hyp δ c₀ hc a ε₀) (hJ : X.PlainStepCompatibility a₀ δ)
    (hs : DiagonalPointCondition F Dn (X.Vp 0) δ X.c a₀ ((X.dg 0).comp X.ιR) (fun t => ((X.dg 0 (X.bR t) : OE E) : Ql l))) :
    DiagonalPointCondition F Dn (X.Vp 1) δ (X.c - F.b) a₀ ((X.dg 1).comp X.ιR) (fun t => ((X.dg 1 (X.bR t) : OE E) : Ql l)) := by
  obtain ⟨ξ, z, h1, h2, h3, h4, h5⟩ := hs
  obtain ⟨ξ', z', g1, g2, g3, g4, g5⟩ := hW ex Q Dn F r δ X c₀ hc a ε₀ a₀ ξ z hH hJ h1 h2 h3 h4 h5
  exact ⟨ξ', z', g1, g2, g3, g4, g5⟩
end

end GaloisPointGluing
end ChangeOfWeight
end
end
section

open scoped Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing PolarisedDeformation FramedDeformation IsLocalRing

noncomputable section
namespace ChangeOfWeight

theorem wStepPHolds (h : ChangeOfWeight.T.ConcreteWeightStep) : ChangeOfWeight.T.WStepP := GaloisPointGluing.wStep h

theorem cutChain_of_moves (hM : ChangeOfWeight.T.PlainMove) (hE : ChangeOfWeight.T.PlainEnd) (hW : ChangeOfWeight.T.WStepP) : ChangeOfWeight.T.P2C := by
  intro l _ E m q k D U ex Q Dn A' Δ Tp _ _ F r δ Ks X Sw c₀ hc a ε₀ a₀ a₁ Js Je cs ce d gs ge zs ξs ξR
    hOs hAs hChs hGs hcs hId hSt hJun hOe hce hAe hNR hChR
  obtain ⟨P, hP, hPle, hPd, hPf, hPc⟩ := hGs
  have hSup : F.𝒜.𝒦.Sup P ((X 0).Vp 0) := GaloisPointGluing.sup_of_chi _ _ P hPc
  obtain ⟨ξ₁, z₁, e1, e2, e3, e4⟩ := hM (F.upd ((X 0).Vp 0) Js cs d gs) δ c₀ hc a ε₀ zs ξs a₀
    (((X 0).dg 0).comp (X 0).ιR) a₀ hOs hAs hChs P hP hPle hSup hPd
  have hG1 : Good F.𝒜.𝒦 ((X 0).Vp 0) (RingHom.ker z₁) δ := ⟨P, hP, e4, hPd, hPf, hPc⟩
  have hN1 : F.Near a₀ (X 0).c ξ₁ := GaloisPointGluing.near_mono F hcs e2
  have hS0 : GaloisPointGluing.DiagonalPointCondition F Dn ((X 0).Vp 0) δ (X 0).c a₀ (((X 0).dg 0).comp (X 0).ιR)
      (fun t => (((X 0).dg 0 ((X 0).bR t) : OE E) : Ql l)) :=
    GaloisPointGluing.diagonalPointCondition_of_reflTransGen F Dn _ δ _ a₀ _ (Sw 0) (hSt 0).2.2 (hId ξ₁ z₁ e1 hN1 e3 hG1)
      ⟨ξ₁, z₁, e1, hN1, e3, fun _ => rfl, hG1⟩
  have key : ∀ i : Fin (Ks + 1), GaloisPointGluing.DiagonalPointCondition F Dn ((X i).Vp 0) δ (X i).c a₀ (((X i).dg 0).comp (X i).ιR)
      (fun t => (((X i).dg 0 ((X i).bR t) : OE E) : Ql l)) := by
    intro i
    induction i using Fin.induction with
    | zero => exact hS0
    | succ s ih =>
      obtain ⟨j1, j2, j3, j4⟩ := hJun s
      have h1 := GaloisPointGluing.diagonalPointCondition_weight_change hW ex Q Dn F r δ (X s.castSucc) c₀ hc a ε₀ a₀ (hSt _).1 (hSt _).2.1 ih
      rw [j1, j2] at h1
      obtain ⟨ξ, z, g1, g2, g3, g4, g5⟩ :=
        GaloisPointGluing.diagonalPointCondition_of_reflTransGen F Dn _ δ _ a₀ _ (Sw s.succ) (hSt s.succ).2.2 j4 h1
      exact ⟨ξ, z, g1, GaloisPointGluing.near_mono F j3 g2, g3, g4, g5⟩
  obtain ⟨ξ, z, g1, g2, g3, g4, g5⟩ := GaloisPointGluing.diagonalPointCondition_weight_change hW ex Q Dn F r δ (X (Fin.last Ks)) c₀ hc a ε₀ a₀
    (hSt _).1 (hSt _).2.1 (key _)
  obtain ⟨P', hP', hP'le, hP'd, -, hP'c⟩ := g5
  have hSupP : F.𝒜.𝒦.Sup P' ((X (Fin.last Ks)).Vp 1) := GaloisPointGluing.sup_of_chi _ _ P' hP'c
  have hSupz : F.𝒜.𝒦.Sup (RingHom.ker z) ((X (Fin.last Ks)).Vp 1) := GaloisPointGluing.sup_mono _ _ hP'le hSupP
  have hAt := hAe ξ z g1 (GaloisPointGluing.near_mono F hce g2) g3 g4 hSupz
  have hCh : Chain F.ϖ ce F.N Je d (F.jΛ.comp (F.xΛ.comp F.Z.f)) (ξ.comp F.Z.f, a₀) (ξR.comp F.Z.f, a₁) := by
    rw [g1]
    exact hChR
  obtain ⟨zR, k1, k2⟩ := hE (F.upd ((X (Fin.last Ks)).Vp 1) Je ce d ge) δ c₀ hc a ε₀ z ξ a₀ ξR a₁ hOe hAt hNR
    hCh P' hP' hP'le hSupP hP'd
  exact ⟨P', hP', zR, hSupP, fun hg => hAt.gne (RingHom.mem_ker.1 (hP'le hg)), k2, k1⟩

end ChangeOfWeight
end
end
section

open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing PolarisedDeformation FramedDeformation FramedDeformation.GlobalPatchedRing FramedDeformation.PatchedFullnessStatements

noncomputable section
namespace ChangeOfWeight
namespace HeckeComponentSurjection
section
variable {l : ℕ} [Fact l.Prime] {E : Cf l} {m q k : ℕ} {D : GlobalLiftingData l E m} {U : Ultrafilter ℕ} {ex : Fin k → ℕ}
  {Q : ℕ → TaylorWilesPrimes q} {Dn : ℕ → Set G} {A' : CompleteNoetherianLocalAlgebra E} {Δ Tp : Type} [Monoid Δ] [One Tp] {Wt : Type}
  {V : Wt → ProfiniteCoefficientModule A'.R Δ} {J : Wt → Ideal D.R₀.R} {Ref : Wt → Pt D.R₀ → (Tp → Ql l) → Prop}
  {x₀ : (ℕ → G) → Ql l} {r : ℕ} (W : OneParameterSetting E m q k D U ex Q Dn A'.R Δ Tp Wt V J Ref x₀ r)

theorem lUnitTr : IsUnit (W.𝒜.𝔇.alg l ((l : ℕ) : A'.R)) := by
  rw [map_natCast]
  have h := IsLocalization.Away.algebraMap_isUnit (S := W.𝒜.𝔇.Tr l) ((l : ℕ) : ∀ n, W.𝒜.𝔇.H n)
  simpa using h

def psiTr : Localization.Away ((l : ℕ) : A'.R) →+* W.𝒜.𝔇.Tr l :=
  IsLocalization.Away.lift ((l : ℕ) : A'.R) (lUnitTr W)

theorem psiTr_alg (a : A'.R) : psiTr W (algebraMap A'.R _ a) = W.𝒜.𝔇.alg l a := by
  unfold psiTr
  rw [IsLocalization.Away.lift, IsLocalization.lift_eq]

theorem finITr (hfinA : ∀ N, FinDat W.𝒜.𝔇 W.𝒜.t W.𝒜.u l N → ∀ j, IsFiniteAfterInvertingP (W.𝒜.𝔇.alg l) l (W.𝒜.𝒦.K j N))
    (u : ℕ) (a : Fin u → A'.R) (ha : ∀ i, a i ∈ W.L.Adm) : ∃ I, IsFiniteKilledBy W.𝒜.𝒦 I (W.L.Dp u a) := by
  classical
  set Tr := W.𝒜.𝔇.Tr l
  set N := W.L.Dp u a
  have hRn : IsNoetherianRing (Localization.Away ((l : ℕ) : A'.R)) :=
    IsLocalization.isNoetherianRing (Submonoid.powers ((l : ℕ) : A'.R)) _ inferInstance
  letI : Algebra (Localization.Away ((l : ℕ) : A'.R)) Tr := (psiTr W).toAlgebra
  letI mR : ∀ j, Module (Localization.Away ((l : ℕ) : A'.R)) (W.𝒜.𝒦.K j N) :=
    fun j => Module.compHom _ (psiTr W)
  haveI tR : ∀ j, IsScalarTower (Localization.Away ((l : ℕ) : A'.R)) Tr (W.𝒜.𝒦.K j N) :=
    fun j => ⟨fun r x v => mul_smul (psiTr W r) x v⟩
  have hfinK : ∀ j, Module.Finite (Localization.Away ((l : ℕ) : A'.R)) (W.𝒜.𝒦.K j N) := by
    intro j
    obtain ⟨sF, hsF⟩ := hfinA _ (W.L.finD u a ha) j
    refine ⟨⟨sF, ?_⟩⟩
    rw [eq_top_iff]
    intro v _
    obtain ⟨M, c, hcN⟩ := hsF v
    have key : (algebraMap A'.R (Localization.Away ((l : ℕ) : A'.R)) (((l : ℕ) : A'.R) ^ M)) • v ∈
        Submodule.span (Localization.Away ((l : ℕ) : A'.R)) (↑sF : Set (W.𝒜.𝒦.K j N)) := by
      have h1 : (algebraMap A'.R (Localization.Away ((l : ℕ) : A'.R)) (((l : ℕ) : A'.R) ^ M)) • v =
          ∑ y ∈ sF, (algebraMap A'.R (Localization.Away ((l : ℕ) : A'.R)) (c y)) • y := by
        show psiTr W (algebraMap A'.R _ (((l : ℕ) : A'.R) ^ M)) • v =
          ∑ y ∈ sF, psiTr W (algebraMap A'.R _ (c y)) • y
        simp only [psiTr_alg, map_pow, map_natCast]
        exact hcN
      rw [h1]
      exact Submodule.sum_mem _ (fun y hy => Submodule.smul_mem _ _ (Submodule.subset_span hy))
    have hu' : IsUnit (algebraMap A'.R (Localization.Away ((l : ℕ) : A'.R)) (((l : ℕ) : A'.R) ^ M)) := by
      rw [map_pow]; exact (IsLocalization.Away.algebraMap_isUnit _).pow M
    obtain ⟨w, hw⟩ := hu'
    rw [← hw] at key
    have h2 := Submodule.smul_mem _ ((w⁻¹ : (Localization.Away ((l : ℕ) : A'.R))ˣ) :
      Localization.Away ((l : ℕ) : A'.R)) key
    rwa [← mul_smul, Units.inv_mul, one_smul] at h2
  let Pm := ∀ j : Fin (W.𝒜.𝒦.D + 1), W.𝒜.𝒦.K j N
  have hfinQ : Module.Finite (Localization.Away ((l : ℕ) : A'.R)) (Tr ⧸ Module.annihilator Tr Pm) :=
    GaloisRingLocalization.fin_quot_ann (Localization.Away ((l : ℕ) : A'.R)) Tr Pm
  have hnoeth : IsNoetherianRing (Tr ⧸ Module.annihilator Tr Pm) :=
    isNoetherian_of_tower (Localization.Away ((l : ℕ) : A'.R)) inferInstance
  have hk1 : ∀ f ∈ Module.annihilator Tr Pm, ∀ j (v : W.𝒜.𝒦.K j N), f • v = 0 := by
    intro f hf j v
    by_cases hj : j ≤ W.𝒜.𝒦.D
    · let x : Pm := (Pi.single (⟨j, Nat.lt_succ_of_le hj⟩ : Fin (W.𝒜.𝒦.D + 1)) v :
          ∀ j : Fin (W.𝒜.𝒦.D + 1), W.𝒜.𝒦.K j N)
      have h := (Module.mem_annihilator.mp hf) x
      have h3 : f • v = (f • x) ⟨j, Nat.lt_succ_of_le hj⟩ := by
        show f • v = f • (Pi.single (⟨j, Nat.lt_succ_of_le hj⟩ : Fin (W.𝒜.𝒦.D + 1)) v :
          ∀ j : Fin (W.𝒜.𝒦.D + 1), W.𝒜.𝒦.K j N) ⟨j, Nat.lt_succ_of_le hj⟩
        rw [Pi.single_eq_same]
      rw [h3, h]; rfl
    · haveI := W.𝒜.𝒦.top j N (by omega); exact Subsingleton.elim _ _
  exact ⟨Module.annihilator Tr Pm, hnoeth, fun j => ⟨Module.Finite.of_restrictScalars_finite
      (Localization.Away ((l : ℕ) : A'.R)) Tr _, fun f hf => hk1 f hf j⟩⟩

end
end HeckeComponentSurjection
end ChangeOfWeight
end
end
section

open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing PolarisedDeformation FramedDeformation FramedDeformation.GlobalPatchedRing FramedDeformation.PatchedFullnessStatements

noncomputable section
namespace ChangeOfWeight
namespace HeckeComponentSurjection
section
variable {l : ℕ} [Fact l.Prime] {E : Cf l} {m q k : ℕ} {D : GlobalLiftingData l E m} {U : Ultrafilter ℕ} {ex : Fin k → ℕ}
  {Q : ℕ → TaylorWilesPrimes q} {Dn : ℕ → Set G} {A' : CompleteNoetherianLocalAlgebra E} {Δ Tp : Type} [Monoid Δ] [One Tp] {Wt : Type}
  {V : Wt → ProfiniteCoefficientModule A'.R Δ} {J : Wt → Ideal D.R₀.R} {Ref : Wt → Pt D.R₀ → (Tp → Ql l) → Prop}
  {x₀ : (ℕ → G) → Ql l} {r : ℕ} (W : OneParameterSetting E m q k D U ex Q Dn A'.R Δ Tp Wt V J Ref x₀ r)

theorem cutChain (hfinA : ∀ N, FinDat W.𝒜.𝔇 W.𝒜.t W.𝒜.u l N → ∀ j, IsFiniteAfterInvertingP (W.𝒜.𝔇.alg l) l (W.𝒜.𝒦.K j N))
    (hmul : ∀ (x : A'.R) a c, ProfiniteCoefficientModule.IsCokernelOfSmul x a c → W.𝒜.𝒦.SesX (W.𝒜.𝔇.alg l x) a c ∧
      ∀ j (v : W.𝒜.𝒦.K j c), W.𝒜.𝔇.alg l x • v = 0)
    (a : Fin r → A'.R) (ha : ∀ i, a i ∈ W.L.Adm) (P : Ideal (W.𝒜.𝔇.Tr l)) [P.IsPrime] (t : ℕ) (ht : t ≤ r)
    (hsup : W.𝒜.𝒦.Sup P (W.L.Dp t (GaloisRingLocalization.pre a t ht)))
    (hx : ∀ i : Fin r, t ≤ (i : ℕ) → W.𝒜.𝔇.alg l (W.L.σ i - a i) ∈ P) :
    W.𝒜.𝒦.Sup P (W.L.Dp r a) := by
  have key : ∀ n (hn : n ≤ r), t ≤ n → W.𝒜.𝒦.Sup P (W.L.Dp n (GaloisRingLocalization.pre a n hn)) := by
    intro n
    induction n with
    | zero => intro hn htn; obtain rfl : t = 0 := by omega
              exact hsup
    | succ n ih =>
      intro hn htn
      rcases Nat.eq_or_lt_of_le htn with h | h
      · subst h; exact hsup
      · have hnr : n < r := by omega
        have hs := ih hnr.le (by omega)
        have hadm : ∀ i, GaloisRingLocalization.pre a (n + 1) hn i ∈ W.L.Adm := fun i => ha _
        have hR := W.L.fibR n hnr (GaloisRingLocalization.pre a (n + 1) hn) hadm
        have hinit : Fin.init (GaloisRingLocalization.pre a (n + 1) hn) = GaloisRingLocalization.pre a n hnr.le := funext fun i => rfl
        have hlast : GaloisRingLocalization.pre a (n + 1) hn (Fin.last n) = a ⟨n, hnr⟩ := rfl
        rw [hinit, hlast] at hR
        obtain ⟨I, hI⟩ := finITr W hfinA n (GaloisRingLocalization.pre a n hnr.le) fun i => ha _
        exact GaloisRingLocalization.cut_sup W.𝒜.𝒦 I _ _ _ P hI (hmul _ _ _ hR).1 (hx ⟨n, hnr⟩ (by simp; omega)) hs
  have := key r le_rfl ht
  have he : GaloisRingLocalization.pre a r le_rfl = a := funext fun i => rfl
  rwa [he] at this

end
end HeckeComponentSurjection
end ChangeOfWeight
end
end
section

namespace ChangeOfWeight

theorem piConeHolds : T.PiCone := fun _ _ _ _ _ _ _ 𝔇 t u M => ConeExactSequence.coneEx 𝔇 t u M

end ChangeOfWeight
end
