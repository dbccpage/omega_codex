import Gln.Reciprocity.RegularWeight.Families.GaloisDeformations.UnramifiedTaylorWilesBlock
import Gln.Reciprocity.RegularWeight.LocalFields.Units.PrincipalUnits
import Gln.Functoriality.SmallRank.GaloisRepresentations.LocalLiftingRings.Statement
import Gln.Functoriality.SmallRank.NumberFields.CharactersWithLocalConditions.InertiaLifting
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.DeformationPaths.BlockConjugation
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.IwahoriPatching.LocalBound
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.DeformationPaths.GlobalDataStatements
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.DeformationPaths.FiniteOrbits
import Gln.Reciprocity.RegularWeight.GaloisCohomology.CentralExtensions.GaloisFixedElement
section

open scoped Matrix Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing PolarisedDeformation IsLocalRing NumberField

noncomputable section
namespace FramedDeformation.SecondBlockModPower
open FramedDeformation.MatrixEntryMembership

variable {l : ℕ} [Fact l.Prime] {E : Cf l} {m : ℕ}

theorem eq_zero_of_mem_pow {A : CompleteNoetherianLocalAlgebra E} {x : A.R} (h : ∀ K : ℕ, x ∈ maximalIdeal A.R ^ K) : x = 0 := by
  have e := Ideal.iInf_pow_eq_bot_of_isLocalRing (maximalIdeal A.R) (maximalIdeal.isMaximal A.R).ne_top
  have hx : x ∈ ⨅ i : ℕ, maximalIdeal A.R ^ i := (Submodule.mem_iInf _).2 h
  rw [e] at hx
  exact hx

theorem lowerRightBlock_mul {A : Type} [CommRing A] (M N : FramedDeformation.BlockMatrix₃ m A) (h : M.toBlocks₂₁ = 0) :
    (M * N).toBlocks₂₂ = M.toBlocks₂₂ * N.toBlocks₂₂ := by
  ext a b
  have h' : ∀ c, M (Sum.inr a) (Sum.inl c) = 0 := fun c => congrFun (congrFun h a) c
  change (M * N) (Sum.inr a) (Sum.inr b) = ∑ c, M (Sum.inr a) (Sum.inr c) * N (Sum.inr c) (Sum.inr b)
  rw [Matrix.mul_apply, Fintype.sum_sum_type]
  simp [h']

theorem sub_one_inr_inr {A : Type} [CommRing A] (M : FramedDeformation.BlockMatrix₃ m A) (a b : Fin m) :
    (M - 1) (Sum.inr a) (Sum.inr b) = (M.toBlocks₂₂ - 1) a b := by
  by_cases e : a = b <;> simp [Matrix.one_apply, e, Matrix.toBlocks₂₂]

def lowerBlockModMaximalPow (A : CompleteNoetherianLocalAlgebra E) (K : ℕ) (M : FramedDeformation.BlockMatrix₃ m A.R) : Matrix (Fin m) (Fin m) (A.R ⧸ maximalIdeal A.R ^ K) :=
  M.toBlocks₂₂.map (Ideal.Quotient.mk _)
def reducedBlockUnit (A : CompleteNoetherianLocalAlgebra E) (K : ℕ) (M : FramedDeformation.BlockMatrix₃ m A.R) : (Matrix (Fin m) (Fin m) (A.R ⧸ maximalIdeal A.R ^ K))ˣ :=
  if h : IsUnit (lowerBlockModMaximalPow A K M) then h.unit else 1

theorem reducedBlockUnit_val {A : CompleteNoetherianLocalAlgebra E} {K : ℕ} {M : FramedDeformation.BlockMatrix₃ m A.R} (h : IsUnit (lowerBlockModMaximalPow A K M)) :
    ((reducedBlockUnit A K M : (Matrix (Fin m) (Fin m) (A.R ⧸ maximalIdeal A.R ^ K))ˣ) : Matrix _ _ _) = lowerBlockModMaximalPow A K M := by
  rw [reducedBlockUnit, dif_pos h]
  rfl

theorem reducedBlockUnit_one {A : CompleteNoetherianLocalAlgebra E} {K : ℕ} {M : FramedDeformation.BlockMatrix₃ m A.R} (h : lowerBlockModMaximalPow A K M = 1) : reducedBlockUnit A K M = 1 := by
  have hu : IsUnit (lowerBlockModMaximalPow A K M) := by rw [h]; exact isUnit_one
  exact Units.ext (by rw [reducedBlockUnit_val hu, h, Units.val_one])

theorem map_eq_one {A : CompleteNoetherianLocalAlgebra E} {K : ℕ} (X : Matrix (Fin m) (Fin m) A.R)
    (h : EntIn (maximalIdeal A.R) K (X - 1)) : X.map (Ideal.Quotient.mk (maximalIdeal A.R ^ K)) = 1 := by
  ext a b
  have e1 := Ideal.Quotient.eq.2 (h a b)
  rw [Matrix.map_apply, e1]
  by_cases e : a = b <;> simp [Matrix.one_apply, e]

theorem ent_of_bar {A : CompleteNoetherianLocalAlgebra E} {K : ℕ} {M : FramedDeformation.BlockMatrix₃ m A.R} (h : lowerBlockModMaximalPow A K M = 1) :
    EntIn (maximalIdeal A.R) K (M.toBlocks₂₂ - 1) := by
  intro a b
  have e1 := congrFun (congrFun h a) b
  rw [lowerBlockModMaximalPow, Matrix.map_apply] at e1
  rw [Matrix.sub_apply]
  apply Ideal.Quotient.eq.1
  rw [e1]
  by_cases e : a = b <;> simp [Matrix.one_apply, e]

theorem lowerBlockModMaximalPow_mul {A : CompleteNoetherianLocalAlgebra E} {K : ℕ} (M N : FramedDeformation.BlockMatrix₃ m A.R) (h : M.toBlocks₂₁ = 0) :
    lowerBlockModMaximalPow A K (M * N) = lowerBlockModMaximalPow A K M * lowerBlockModMaximalPow A K N := by
  rw [lowerBlockModMaximalPow, lowerRightBlock_mul M N h, Matrix.map_mul]
  rfl

end FramedDeformation.SecondBlockModPower
end
end
section

open scoped Matrix Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing PolarisedDeformation IsLocalRing NumberField Filter

noncomputable section
namespace FramedDeformation.TaylorWilesInertiaSecondBlock
open FramedDeformation.MatrixEntryMembership FramedDeformation.SecondBlockModPower

variable {l : ℕ} [Fact l.Prime] {E : Cf l} {m : ℕ}

theorem mem_gal_of_mem_inertia_of_split {D : GlobalLiftingData l E m} {P : Ideal Zb} (hsp : AutomorphyLiftingStatement.loc D.F P ≤ Gal D.L) {g : G}
    (hg : g ∈ Ine P ⊓ Gal D.F) : g ∈ Gal D.L := by
  obtain ⟨hI, hF⟩ := Subgroup.mem_inf.mp hg
  exact hsp (Subgroup.mem_inf.mpr ⟨CharactersWithLocalConditions.Ine_le_Dec _ hI, hF⟩)

theorem lowerRightBlock_sub_one_mem_maximalIdeal {D : GlobalLiftingData l E m} (hD : D.Ok) {A : CompleteNoetherianLocalAlgebra E} {r : G → FramedDeformation.BlockMatrix₃ m A.R}
    (hr : IsContinuousLift D.pol D.L D.a D.R' (Gal D.F) A r) {P : Ideal Zb} (hmax : P.IsMaximal)
    (hout : GreenbergWilesCohomology.Out D.F D.T P) {g : G} (hg : g ∈ Ine P ⊓ Gal D.F) :
    EntIn (maximalIdeal A.R) 1 ((r g).toBlocks₂₂ - 1) := by
  have hu : D.R' g = 1 := hD.unr P hmax hout (fun i => i.elim0) g hg
  intro a b
  have h := hr.red g (Subgroup.mem_inf.mp hg).2 (Sum.inr a) (Sum.inr b)
  rw [hu] at h
  have e2 : algebraMap (OE E) A.R ((1 : FramedDeformation.BlockMatrix₃ m (OE E)) (Sum.inr a) (Sum.inr b)) =
      (1 : FramedDeformation.BlockMatrix₃ m A.R) (Sum.inr a) (Sum.inr b) := by
    exact congrFun (congrFun (Matrix.map_one (algebraMap (OE E) A.R) (map_zero _) (map_one _)) (Sum.inr a))
      (Sum.inr b)
  rw [e2] at h
  rw [pow_one, ← sub_one_inr_inr]
  exact h

theorem lowerRightBlock_sub_one_mem_maximalIdeal_pow {D : GlobalLiftingData l E m} (hD : D.Ok) {A : CompleteNoetherianLocalAlgebra E} {r : G → FramedDeformation.BlockMatrix₃ m A.R}
    (hr : IsContinuousLift D.pol D.L D.a D.R' (Gal D.F) A r) {P : Ideal Zb} {τ : G} (hmax : P.IsMaximal)
    (hout : GreenbergWilesCohomology.Out D.F D.T P) (hsp : AutomorphyLiftingStatement.loc D.F P ≤ Gal D.L) (ht : TameGen l D.F P τ)
    (hτ : (r τ).toBlocks₂₂ = 1) (K : ℕ) :
    ∀ g ∈ Ine P ⊓ Gal D.F, EntIn (maximalIdeal A.R) K ((r g).toBlocks₂₂ - 1) := by
  have hl : ((l : ℕ) : A.R) ∈ maximalIdeal A.R := by
    have h := A.lam (l : OE E) LocalLiftingRing.norm_natCast_coefficientRing_lt_one
    simpa using h
  have hU : ∀ g ∈ Ine P ⊓ Gal D.F, lowerBlockModMaximalPow A K (r g) ^ (l ^ K) = 1 := fun g hg => by
    rw [lowerBlockModMaximalPow, ← RingHom.mapMatrix_apply, ← map_pow, RingHom.mapMatrix_apply]
    apply map_eq_one
    have h := iter hl (lowerRightBlock_sub_one_mem_maximalIdeal hD hr hmax hout hg) K
    rw [add_sub_cancel] at h
    exact entIn_mono (Nat.le_succ K) h
  have he : 1 ≤ l ^ K := Nat.one_le_pow _ _ (Fact.out : l.Prime).pos
  have hunit : ∀ g ∈ Ine P ⊓ Gal D.F, IsUnit (lowerBlockModMaximalPow A K (r g)) := fun g hg => by
    have h1 : lowerBlockModMaximalPow A K (r g) * lowerBlockModMaximalPow A K (r g) ^ (l ^ K - 1) = 1 := by
      rw [← pow_succ', Nat.sub_add_cancel he, hU g hg]
    have h2 : lowerBlockModMaximalPow A K (r g) ^ (l ^ K - 1) * lowerBlockModMaximalPow A K (r g) = 1 := by
      rw [← pow_succ, Nat.sub_add_cancel he, hU g hg]
    exact ⟨⟨_, _, h1, h2⟩, rfl⟩
  have hom : IsHom (Ine P ⊓ Gal D.F) (fun g => reducedBlockUnit A K (r g)) := by
    intro g hg h hh
    apply Units.ext
    simp only [Units.val_mul]
    rw [reducedBlockUnit_val (hunit _ (Subgroup.mul_mem _ hg hh)), reducedBlockUnit_val (hunit g hg), reducedBlockUnit_val (hunit h hh),
      hr.gh.hom g (Subgroup.mem_inf.mp hg).2 h (Subgroup.mem_inf.mp hh).2]
    exact lowerBlockModMaximalPow_mul _ _ (hr.gh.ev g (Subgroup.mem_inf.mp hg).2 (mem_gal_of_mem_inertia_of_split hsp hg)).2
  have hsm : LocalLiftingRing.Sm (Ine P ⊓ Gal D.F) (fun g => reducedBlockUnit A K (r g)) := by
    obtain ⟨N, hN, hc⟩ := hr.cont K
    refine ⟨N, hN, fun g hg hgN => reducedBlockUnit_one (map_eq_one _ fun a b => ?_)⟩
    rw [← sub_one_inr_inr]
    exact hc g (Subgroup.mem_inf.mp hg).2 hgN _ _
  have hpw : ∀ g ∈ Ine P ⊓ Gal D.F, ∃ a : ℕ, (fun g => reducedBlockUnit A K (r g)) g ^ l ^ a = 1 :=
    fun g hg => ⟨K, Units.ext (by rw [Units.val_pow_eq_pow_val, reducedBlockUnit_val (hunit g hg), hU g hg, Units.val_one])⟩
  have hτ1 : reducedBlockUnit A K (r τ) = 1 := reducedBlockUnit_one (by simp [lowerBlockModMaximalPow, hτ])
  intro g hg
  have h := ht.2 _ (fun g => reducedBlockUnit A K (r g)) hom hsm hpw g hg
  simp only [hτ1, Subgroup.zpowers_one_eq_bot, Subgroup.mem_bot] at h
  apply ent_of_bar
  rw [← reducedBlockUnit_val (hunit g hg), h, Units.val_one]

theorem lowerRightBlock_eq_one_on_inertia {D : GlobalLiftingData l E m} (hD : D.Ok) {A : CompleteNoetherianLocalAlgebra E} {r : G → FramedDeformation.BlockMatrix₃ m A.R}
    (hr : IsContinuousLift D.pol D.L D.a D.R' (Gal D.F) A r) {P : Ideal Zb} {τ : G} (hmax : P.IsMaximal)
    (hout : GreenbergWilesCohomology.Out D.F D.T P) (hsp : AutomorphyLiftingStatement.loc D.F P ≤ Gal D.L) (ht : TameGen l D.F P τ)
    (hτ : (r τ).toBlocks₂₂ = 1) {g : G} (hg : g ∈ Ine P ⊓ Gal D.F) : (r g).toBlocks₂₂ = 1 := by
  ext a b
  apply sub_eq_zero.1
  apply eq_zero_of_mem_pow (A := A)
  intro K
  have hb := lowerRightBlock_sub_one_mem_maximalIdeal_pow hD hr hmax hout hsp ht hτ K g hg a b
  simpa using hb

end FramedDeformation.TaylorWilesInertiaSecondBlock
end
end
section

open scoped Matrix Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing PolarisedDeformation IsLocalRing NumberField Filter FramedDeformation FramedDeformation.GlobalPatchedRing

noncomputable section

theorem ChangeOfWeight.rawQcHolds : ChangeOfWeight.T.RawSecondBlockUnramified := by
  intro l _ E m q k D U ex Q W hD hp hQ i h hh
  ext a b
  have hn : (fun n => W.r n (h n) (Sum.inr a) (Sum.inr b)) =
      fun n => (1 : Matrix (Fin m) (Fin m) (W.Rn n).R) a b := by
    funext n
    have e := FramedDeformation.TaylorWilesInertiaSecondBlock.lowerRightBlock_eq_one_on_inertia hD (W.glb n).1.lift ((hQ n).max i) ((hQ n).out i)
      (((hQ n).split i).trans inf_le_left) ((hQ n).tame i) (((W.glb n).1.tw i).2 hp) (hh n)
    exact congrFun (congrFun e a) b
  change W.L (fun n => W.r n (h n) (Sum.inr a) (Sum.inr b)) = (1 : Matrix (Fin m) (Fin m) W.R.R) a b
  rw [hn]
  by_cases e : a = b
  · subst e
    simp only [Matrix.one_apply_eq]
    exact map_one W.L
  · simp only [Matrix.one_apply_ne e]
    exact map_zero W.L

end

end
section

open scoped Matrix Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing PolarisedDeformation IsLocalRing NumberField Filter

noncomputable section
namespace FramedDeformation
namespace TwC1
open ChainPointScalars ChainFirstLink ChainSecondLink ChainThirdLink

variable {l : ℕ} [Fact l.Prime] {E : Cf l} {m : ℕ}

def firstMiddlePointComponents (D : GlobalLiftingData l E m) (y₀ : OPt D.R₀) (r : G → BlockMatrix₃ m (OE E)) : FramedPlace D.F D.T → G → BlockMatrix₃ m (OE E) :=
  Sum.elim (fun P g => (D.ρ (Sum.inl P) g).map y₀) (fun _ => r)

theorem inl_off {D : GlobalLiftingData l E m} {P : D.T} (h : (l : Zb) ∉ P.1) :
    ∀ P' : D.T, (Sum.inl P : FramedPlace D.F D.T) = Sum.inl P' → (l : Zb) ∉ P'.1 := fun P' e => by
  rw [← Sum.inl.inj e]; exact h

theorem inr_off {D : GlobalLiftingData l E m} (v : InfinitePlace D.F) :
    ∀ P' : D.T, (Sum.inr v : FramedPlace D.F D.T) = Sum.inl P' → (l : Zb) ∉ P'.1 := fun _ e => by cases e

theorem congr_one_mod_pow_at_finite_places {D : GlobalLiftingData l E m} {ϖ : OE E} {c N : ℕ} {r : G → BlockMatrix₃ m (OE E)} {A Λ : CompleteNoetherianLocalAlgebra E}
    {j : Λ.R →ₐ[OE E] A.R ⧸ spanAlgebraMapPow ϖ N A.R} {a₀ a₁ : OPt A} {rt : G → BlockMatrix₃ m Λ.R} {y₀ y₁ : OPt D.R₀}
    {Rp : CompleteNoetherianLocalAlgebra E} {ρ : D.PlacesAboveResidueChar₂ → G → BlockMatrix₃ m Rp.R} {f : Rp.R →ₐ[OE E] D.R₀.R} {Jp : Ideal Rp.R}
    (hD : D.Ok) (hdvd : ϖ ^ c ∣ ϖ ^ N) (hP : FiniteRingPathData D ϖ N r A Λ j a₀ a₁ rt)
    (hrt : ∀ P : D.T, ∀ g ∈ AutomorphyLiftingStatement.loc D.F P.1, rt g = 1)
    (hy₀ : ∀ v, (∀ P : D.T, v = Sum.inl P → (l : Zb) ∉ P.1) → ∀ g ∈ dgp D.F D.T D.c v,
      (D.ρ v g).map y₀ = D.R' g)
    (hL : D.AtL Rp ρ f)
    (hBex : ∃ (B : CompleteNoetherianLocalAlgebra E) (φ : Rp.R →ₐ[OE E] B.R) (b b' : OPt B), IsDomain B.R ∧ Jp ≤ RingHom.ker φ ∧
      (∀ P, OneMod (AutomorphyLiftingStatement.loc D.L P.1.1) (spanAlgebraMapPow ϖ c B.R) fun g => (ρ P g).map φ) ∧
      b.comp φ = y₀.comp f ∧ b'.comp φ = y₁.comp f)
    (P : D.T) (g : G) (hg : g ∈ AutomorphyLiftingStatement.loc D.F P.1) (i i' : Fin m ⊕ Fin m) :
    ((D.ρ (Sum.inl P) g).map y₀) i i' - (1 : BlockMatrix₃ m (OE E)) i i' ∈ spanAlgebraMapPow ϖ c (OE E) := by
  by_cases h : (l : Zb) ∈ P.1
  · obtain ⟨B, φB, b, b', -, -, hOne, hb, -⟩ := hBex
    have hg' : g ∈ AutomorphyLiftingStatement.loc D.L P.1 := by rw [← loc_eq D hD P.1 P.2]; exact hg
    have h5 := map_mem_spanAlgebraMapPow₂ b (hOne ⟨P, h⟩ g hg' i i')
    rw [Matrix.sub_apply, map_sub, alg_one] at h5
    have e : (D.ρ (Sum.inl P) g).map y₀ = ((ρ ⟨P, h⟩ g).map φB).map b := by
      rw [← map_comp', hb, map_comp', hL.2 ⟨P, h⟩ g hg']
    rw [e]; exact h5
  · rw [hy₀ (Sum.inl P) (inl_off h) g hg]
    exact spanAlgebraMapPow_le_of_dvd hdvd (one_cong hP (decompositionGroup_le_gal₄ D.F D.T D.c (Sum.inl P) hg) (hrt P g hg) i i').1

theorem link1Y (hB : ChainStatements.ConstantLift) (hC : ChainStatements.LiftSpecialisesIntegral) (hE : ChainStatements.FamLink) (hF : ChainStatements.RealFam)
    (hG : ChainStatements.DiscDom)
    {D : GlobalLiftingData l E m} {ϖ x : OE E} {c N : ℕ} {r : G → BlockMatrix₃ m (OE E)} {A Λ : CompleteNoetherianLocalAlgebra E} {t : A.R}
    {j : Λ.R →ₐ[OE E] A.R ⧸ spanAlgebraMapPow ϖ N A.R} {a₀ a₁ : OPt A} {rt : G → BlockMatrix₃ m Λ.R}
    {x₀ : D.R₀.R →ₐ[OE E] Λ.R} {y₀ : OPt D.R₀} {Rp : CompleteNoetherianLocalAlgebra E} {ρ : D.PlacesAboveResidueChar₂ → G → BlockMatrix₃ m Rp.R}
    {f : Rp.R →ₐ[OE E] D.R₀.R} {Jp : Ideal Rp.R}
    (hD : D.Ok) (hU : Unif ϖ) (hx : x ≠ 0) (hdiv : ϖ ^ c * x ∣ ϖ ^ N) (hA : IsDisc A t)
    (h0 : a₀ t = x) (h1 : a₁ t = 0) (hP : FiniteRingPathData D ϖ N r A Λ j a₀ a₁ rt)
    (hrt : ∀ P : D.T, ∀ g ∈ AutomorphyLiftingStatement.loc D.F P.1, rt g = 1)
    (hx₀ : ∀ v, ∀ g ∈ dgp D.F D.T D.c v, (D.ρ v g).map x₀ = rt g)
    (hy₀ : ∀ v, (∀ P : D.T, v = Sum.inl P → (l : Zb) ∉ P.1) → ∀ g ∈ dgp D.F D.T D.c v,
      (D.ρ v g).map y₀ = D.R' g)
    (hw : ∀ P : D.T, ∀ g ∈ AutomorphyLiftingStatement.loc D.F P.1, ∀ i i',
      ((D.ρ (Sum.inl P) g).map y₀) i i' - (1 : BlockMatrix₃ m (OE E)) i i' ∈ spanAlgebraMapPow ϖ c (OE E))
    (hL : D.AtL Rp ρ f) (hJ : D.J = Jp.map f) (hJ0 : Jp ≤ RingHom.ker (y₀.comp f)) :
    ∃ y : OPt D.R₀, (∀ v, ∀ g ∈ dgp D.F D.T D.c v, (D.ρ v g).map y = firstMiddlePointComponents D y₀ r v g) ∧
      Link ϖ c N D.J (j.comp x₀) (y₀, a₀) (y, a₁) := by
  have fd := hD.fd
  have hdvd : ϖ ^ c ∣ ϖ ^ N := dvd_of_mul_right_dvd hdiv
  choose σR hσR using fun v => hF l E m D ϖ x c N r A Λ t j a₀ a₁ rt v hD hU hx hdiv hA h0 h1 hP
  let σ : FramedPlace D.F D.T → G → BlockMatrix₃ m A.R :=
    Sum.elim (fun P g => ((D.ρ (Sum.inl P) g).map y₀).map (algebraMap (OE E) A.R)) σR
  have hLft : ∀ v, IsContinuousLift D.pol D.L D.a D.R' (dgp D.F D.T D.c v) A (σ v) := by
    rintro (P | v)
    · exact hB l E m D.pol D.L D.a D.R' _ _ A fd
        (hC l E m D.pol D.L D.a D.R' _ D.R₀ (D.ρ (Sum.inl P)) y₀ fd (hD.locR.1 (Sum.inl P)))
    · exact (hσR v).1
  obtain ⟨φ₁, hφ₁, -⟩ := hD.locR.2 A σ hLft
  refine ⟨a₁.comp φ₁, fun v g hg => ?_, ?_⟩
  · rw [map_comp', hφ₁ v g hg]
    cases v with
    | inl P => exact map_alg_pt _ _
    | inr v => exact ((hσR v).2.2 g hg).2
  have := hE l E m D ϖ c N A Λ A j rt x₀ Rp ρ f Jp (AlgHom.id _ _)
    ((Algebra.ofId _ A.R).comp (y₀.comp f)) σ a₀ a₁ y₀ (a₁.comp φ₁) hD hU hdvd hL hJ
    (hG l E A t fd hA) (l_ne_of_pt a₀) ?_ hLft hx₀ ?_ ?_ ?_
  · simpa using this
  · intro w hw'
    have h2 := hJ0 hw'
    simp only [RingHom.mem_ker, AlgHom.comp_apply] at h2 ⊢
    rw [h2, map_zero]
  · intro P g hg
    rw [map_comp', map_comp', hL.2 P g hg]
    rfl
  · rintro (P | v) g hg i i' s hs
    · obtain ⟨-, -, k2, -⟩ := one_cong hP (decompositionGroup_le_gal₄ _ _ _ _ hg) (hrt P g hg) i i'
      have := sub_mem (algebraMap_mem_spanAlgebraMapPow (R := A.R) (hw P g hg i i')) (spanAlgebraMapPow_le_of_dvd hdvd (k2 s hs))
      rw [map_sub, one_alg, sub_sub_sub_cancel_right] at this
      simpa [σ] using this
    · exact (hσR v).2.1 g hg i i' s hs
  · intro v g hg
    refine ⟨?_, by rw [map_comp', hφ₁ v g hg]⟩
    cases v with
    | inl P => exact (map_alg_pt _ _).symm
    | inr v => exact (hy₀ (Sum.inr v) (inr_off v) g hg).trans ((hσR v).2.2 g hg).1.symm

end TwC1
end FramedDeformation
end
end
section

open scoped Matrix Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing PolarisedDeformation IsLocalRing NumberField Filter

noncomputable section
namespace FramedDeformation
namespace TwC2
open ChainPointScalars ChainFirstLink ChainSecondLink ChainThirdLink TwC1

variable {l : ℕ} [Fact l.Prime] {E : Cf l} {m : ℕ}

def secondMiddlePointComponents (D : GlobalLiftingData l E m) (y₀ : OPt D.R₀) (r : G → BlockMatrix₃ m (OE E)) (τ : D.T → G → BlockMatrix₃ m (OE E)) :
    FramedPlace D.F D.T → G → BlockMatrix₃ m (OE E) :=
  Sum.elim (fun P => if (l : Zb) ∈ P.1 then fun g => (D.ρ (Sum.inl P) g).map y₀ else τ P) (fun _ => r)

theorem link2Y (hB : ChainStatements.ConstantLift) (hC : ChainStatements.LiftSpecialisesIntegral) (hE : ChainStatements.FamLink) (hG : ChainStatements.DiscDom)
    {D : GlobalLiftingData l E m} {ϖ x : OE E} {c N : ℕ} {r : G → BlockMatrix₃ m (OE E)} {A Λ : CompleteNoetherianLocalAlgebra E} {t : A.R}
    {j : Λ.R →ₐ[OE E] A.R ⧸ spanAlgebraMapPow ϖ N A.R} {a₀ a₁ : OPt A} {rt : G → BlockMatrix₃ m Λ.R}
    {x₀ : D.R₀.R →ₐ[OE E] Λ.R} {y₀ : OPt D.R₀} {Rp : CompleteNoetherianLocalAlgebra E} {ρ : D.PlacesAboveResidueChar₂ → G → BlockMatrix₃ m Rp.R}
    {f : Rp.R →ₐ[OE E] D.R₀.R} {Jp : Ideal Rp.R} (σA : D.T → G → BlockMatrix₃ m A.R)
    (hD : D.Ok) (hU : Unif ϖ) (hdiv : ϖ ^ c * x ∣ ϖ ^ N) (hA : IsDisc A t)
    (hP : FiniteRingPathData D ϖ N r A Λ j a₀ a₁ rt)
    (hrt : ∀ P : D.T, ∀ g ∈ AutomorphyLiftingStatement.loc D.F P.1, rt g = 1)
    (hx₀ : ∀ v, ∀ g ∈ dgp D.F D.T D.c v, (D.ρ v g).map x₀ = rt g)
    (hy₀ : ∀ v, (∀ P : D.T, v = Sum.inl P → (l : Zb) ∉ P.1) → ∀ g ∈ dgp D.F D.T D.c v,
      (D.ρ v g).map y₀ = D.R' g)
    (hw : ∀ P : D.T, ∀ g ∈ AutomorphyLiftingStatement.loc D.F P.1, ∀ i i',
      ((D.ρ (Sum.inl P) g).map y₀) i i' - (1 : BlockMatrix₃ m (OE E)) i i' ∈ spanAlgebraMapPow ϖ c (OE E))
    (hL : D.AtL Rp ρ f) (hJ : D.J = Jp.map f) (hJ0 : Jp ≤ RingHom.ker (y₀.comp f))
    (hoff : ∀ P : D.T, (l : Zb) ∉ P.1 → IsContinuousLift D.pol D.L D.a D.R' (AutomorphyLiftingStatement.loc D.F P.1) A (σA P) ∧
      OneMod (AutomorphyLiftingStatement.loc D.F P.1) (Ideal.span {algebraMap _ A.R (ϖ ^ c * x)}) (σA P) ∧
      ∀ g ∈ AutomorphyLiftingStatement.loc D.F P.1, (σA P g).map a₁ = D.R' g)
    (y : OPt D.R₀) (hy : ∀ v, ∀ g ∈ dgp D.F D.T D.c v, (D.ρ v g).map y = firstMiddlePointComponents D y₀ r v g) :
    ∃ y' : OPt D.R₀, (∀ v, ∀ g ∈ dgp D.F D.T D.c v,
        (D.ρ v g).map y' = secondMiddlePointComponents D y₀ r (fun P g => (σA P g).map a₀) v g) ∧
      Link ϖ c N D.J (j.comp x₀) (y, a₁) (y', a₁) := by
  have fd := hD.fd
  have hdvd : ϖ ^ c ∣ ϖ ^ N := dvd_of_mul_right_dvd hdiv
  let σ : FramedPlace D.F D.T → G → BlockMatrix₃ m A.R :=
    Sum.elim (fun P => if (l : Zb) ∈ P.1 then
        fun g => ((D.ρ (Sum.inl P) g).map y₀).map (algebraMap (OE E) A.R) else σA P)
      (fun _ g => (r g).map (algebraMap (OE E) A.R))
  have hLft : ∀ v, IsContinuousLift D.pol D.L D.a D.R' (dgp D.F D.T D.c v) A (σ v) := by
    rintro (P | v)
    · by_cases h : (l : Zb) ∈ P.1
      · simp only [σ, Sum.elim_inl, if_pos h]
        exact hB l E m D.pol D.L D.a D.R' _ _ A fd
          (hC l E m D.pol D.L D.a D.R' _ D.R₀ (D.ρ (Sum.inl P)) y₀ fd (hD.locR.1 (Sum.inl P)))
      · simp only [σ, Sum.elim_inl, if_neg h]
        exact (hoff P h).1
    · exact hB l E m D.pol D.L D.a D.R' r _ A fd (isIntegralLift_mono hP.liftR (decompositionGroup_le_gal₄ _ _ _ _))
  obtain ⟨φ₂, hφ₂, -⟩ := hD.locR.2 A σ hLft
  let e : A.R →ₐ[OE E] A.R := (Algebra.ofId _ A.R).comp a₁
  have e1 : a₁.comp e = a₁ := by ext w; simp [e]
  have e2 : a₀.comp e = a₁ := by ext w; simp [e]
  refine ⟨a₀.comp φ₂, fun v g hg => ?_, ?_⟩
  · rw [map_comp', hφ₂ v g hg]
    cases v with
    | inl P =>
      by_cases h : (l : Zb) ∈ P.1
      · simp only [σ, secondMiddlePointComponents, Sum.elim_inl, if_pos h]; exact map_alg_pt _ _
      · simp only [σ, secondMiddlePointComponents, Sum.elim_inl, if_neg h]
    | inr v => exact map_alg_pt _ _
  have := hE l E m D ϖ c N A Λ A j rt x₀ Rp ρ f Jp e
    ((Algebra.ofId _ A.R).comp (y₀.comp f)) σ a₁ a₀ y (a₀.comp φ₂) hD hU hdvd hL hJ
    (hG l E A t fd hA) (l_ne_of_pt a₀) ?_ hLft hx₀ ?_ ?_ ?_
  · rwa [e1, e2] at this
  · intro w hw'
    have h2 := hJ0 hw'
    simp only [RingHom.mem_ker, AlgHom.comp_apply] at h2 ⊢
    rw [h2, map_zero]
  · intro P g hg
    rw [map_comp', map_comp', hL.2 P g hg]
    simp only [σ, Sum.elim_inl, if_pos P.2]
    rfl
  · rintro (P | v) g hg i i' s hs
    · obtain ⟨-, -, -, k3⟩ := one_cong hP (decompositionGroup_le_gal₄ _ _ _ _ hg) (hrt P g hg) i i'
      by_cases h : (l : Zb) ∈ P.1
      · have := algebraMap_mem_spanAlgebraMapPow (R := A.R) (sub_mem (hw P g hg i i') (spanAlgebraMapPow_le_of_dvd hdvd (k3 s hs)))
        rw [sub_sub_sub_cancel_right, map_sub] at this
        simpa [σ, e, if_pos h] using this
      · have h5 := mem_spanAlgebraMapPow_of_mem_span ((hoff P h).2.1 g hg i i')
        have h6 := spanAlgebraMapPow_le_of_dvd hdvd (algebraMap_mem_spanAlgebraMapPow (R := A.R) (k3 s hs))
        have := sub_mem h5 h6
        rw [map_sub, one_alg, Matrix.sub_apply, sub_sub_sub_cancel_right] at this
        simpa [σ, e, if_neg h] using this
    · have := algebraMap_mem_spanAlgebraMapPow (R := A.R) (hP.ends g (decompositionGroup_le_gal₄ _ _ _ _ hg) i i' s hs).2
      rw [map_sub] at this
      exact spanAlgebraMapPow_le_of_dvd hdvd (by simpa [σ, e] using this)
  · intro v g hg
    refine ⟨?_, by rw [map_comp', hφ₂ v g hg]⟩
    rw [hy v g hg]
    cases v with
    | inl P =>
      by_cases h : (l : Zb) ∈ P.1
      · simp only [σ, firstMiddlePointComponents, Sum.elim_inl, if_pos h]; exact (map_alg_pt _ _).symm
      · simp only [σ, firstMiddlePointComponents, Sum.elim_inl, if_neg h]
        rw [hy₀ (Sum.inl P) (inl_off h) g hg]; exact ((hoff P h).2.2 g hg).symm
    | inr v => exact (map_alg_pt _ _).symm

end TwC2
end FramedDeformation
end
end
section

open scoped Matrix Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing PolarisedDeformation IsLocalRing NumberField Filter

noncomputable section
namespace FramedDeformation
namespace TwC3
open ChainPointScalars ChainFirstLink ChainSecondLink ChainThirdLink TwC1 TwC2

variable {l : ℕ} [Fact l.Prime] {E : Cf l} {m : ℕ}

theorem link3Y (hA' : ChainStatements.MapPreservesLift) (hB : ChainStatements.ConstantLift) (hC : ChainStatements.LiftSpecialisesIntegral) (hE : ChainStatements.FamLink)
    (hH : ChainStatements.PowerSeriesCompleteLocalDomain) (hI : ChainStatements.OffLin) (hK : ChainStatements.PtMax) (h2 : T.LinPath)
    {D : GlobalLiftingData l E m} {ϖ x : OE E} {c N : ℕ} {r : G → BlockMatrix₃ m (OE E)} {A Λ : CompleteNoetherianLocalAlgebra E} {t : A.R}
    {j : Λ.R →ₐ[OE E] A.R ⧸ spanAlgebraMapPow ϖ N A.R} {a₀ a₁ : OPt A} {rt : G → BlockMatrix₃ m Λ.R}
    {x₀ : D.R₀.R →ₐ[OE E] Λ.R} {y₀ y₁ : OPt D.R₀} {Rp : CompleteNoetherianLocalAlgebra E} {ρ : D.PlacesAboveResidueChar₂ → G → BlockMatrix₃ m Rp.R}
    {f : Rp.R →ₐ[OE E] D.R₀.R} {Jp : Ideal Rp.R} (σA : D.T → G → BlockMatrix₃ m A.R)
    (hD : D.Ok) (hU : Unif ϖ) (hx : x ≠ 0) (hdiv : ϖ ^ c * x ∣ ϖ ^ N) (hA : IsDisc A t)
    (h0 : a₀ t = x) (hP : FiniteRingPathData D ϖ N r A Λ j a₀ a₁ rt)
    (hrt : ∀ P : D.T, ∀ g ∈ AutomorphyLiftingStatement.loc D.F P.1, rt g = 1)
    (hx₀ : ∀ v, ∀ g ∈ dgp D.F D.T D.c v, (D.ρ v g).map x₀ = rt g)
    (hy₁ : ∀ v, ∀ g ∈ dgp D.F D.T D.c v, (D.ρ v g).map y₁ = r g)
    (hL : D.AtL Rp ρ f) (hJ : D.J = Jp.map f)
    (hBex : ∃ (B : CompleteNoetherianLocalAlgebra E) (φ : Rp.R →ₐ[OE E] B.R) (b b' : OPt B), IsDomain B.R ∧ Jp ≤ RingHom.ker φ ∧
      (∀ P, OneMod (AutomorphyLiftingStatement.loc D.L P.1.1) (spanAlgebraMapPow ϖ c B.R) fun g => (ρ P g).map φ) ∧
      b.comp φ = y₀.comp f ∧ b'.comp φ = y₁.comp f)
    (hoff : ∀ P : D.T, (l : Zb) ∉ P.1 → IsContinuousLift D.pol D.L D.a D.R' (AutomorphyLiftingStatement.loc D.F P.1) A (σA P) ∧
      OneMod (AutomorphyLiftingStatement.loc D.F P.1) (Ideal.span {algebraMap _ A.R (ϖ ^ c * x)}) (σA P) ∧
      ∀ g ∈ Ine P.1 ⊓ Gal D.F, (σA P g).map a₀ = r g)
    (y : OPt D.R₀)
    (hy : ∀ v, ∀ g ∈ dgp D.F D.T D.c v, (D.ρ v g).map y = secondMiddlePointComponents D y₀ r (fun P g => (σA P g).map a₀) v g) :
    Link ϖ c N D.J (j.comp x₀) (y, a₁) (y₁, a₁) := by
  have fd := hD.fd
  have hdvd : ϖ ^ c ∣ ϖ ^ N := dvd_of_mul_right_dvd hdiv
  obtain ⟨B, φB, b, b', hBd, hJB, hOne, hb, hb'⟩ := hBex
  obtain ⟨B', ι, s, hB'd, hs, hpt⟩ := hH l E B fd hBd
  have hxn : ‖(x : Ql l)‖ < 1 := by
    have := hK l E A a₀ t (hA.mem 0); rwa [h0] at this
  obtain ⟨b₀, hb₀, hb₀s⟩ := hpt b 0 (by simp)
  obtain ⟨b₁, hb₁, hb₁s⟩ := hpt b' x hxn
  choose σO hσO using fun (P : D.T) (h : (l : Zb) ∉ P.1) =>
    hI l E m D.pol D.L D.F P.1 D.a D.R' r (fun g => (σA P g).map a₀) B' s x (ϖ ^ c) h2 fd
      hD.cm.tr.1 (hD.reps.1 P.1 P.2) (hD.split P.1 P.2) hxn hx hs (isIntegralLift_mono hP.liftR inf_le_right)
      (hC l E m D.pol D.L D.a D.R' _ A (σA P) a₀ fd (hoff P h).1)
      (fun g hg i i' => by
        rw [Matrix.sub_apply]
        exact mem_span_of_mem_spanAlgebraMapPow hdiv (one_cong hP (decompositionGroup_le_gal₄ D.F D.T D.c (Sum.inl P) hg) (hrt P g hg) i i').2.1)
      (fun g hg i i' => by
        have := span_pt a₀ ((hoff P h).2.1 g hg i i')
        rwa [Matrix.sub_apply, map_sub, alg_one] at this)
      (fun g hg => ((hoff P h).2.2 g hg).symm)
  let σ : FramedPlace D.F D.T → G → BlockMatrix₃ m B'.R :=
    Sum.elim (fun P => if h : (l : Zb) ∈ P.1 then fun g => (ρ ⟨P, h⟩ g).map (ι.comp φB) else σO P h)
      (fun _ g => (r g).map (algebraMap (OE E) B'.R))
  have hlocL : ∀ P : D.T, ∀ g ∈ dgp D.F D.T D.c (Sum.inl P), g ∈ AutomorphyLiftingStatement.loc D.L P.1 := fun P g hg => by
    rw [← loc_eq D hD P.1 P.2]; exact hg
  have hLft : ∀ v, IsContinuousLift D.pol D.L D.a D.R' (dgp D.F D.T D.c v) B' (σ v) := by
    rintro (P | v)
    · by_cases h : (l : Zb) ∈ P.1
      · simp only [σ, Sum.elim_inl, dif_pos h]
        show IsContinuousLift D.pol D.L D.a D.R' (AutomorphyLiftingStatement.loc D.F P.1) B' _
        rw [loc_eq D hD P.1 P.2]
        exact hA' l E m D.pol D.L D.a D.R' _ Rp B' (ρ ⟨P, h⟩) (ι.comp φB) (hL.1.1 ⟨P, h⟩)
      · simp only [σ, Sum.elim_inl, dif_neg h]
        exact (hσO P h).1
    · exact hB l E m D.pol D.L D.a D.R' r _ B' fd (isIntegralLift_mono hP.liftR (decompositionGroup_le_gal₄ _ _ _ _))
  let e : A.R →ₐ[OE E] B'.R := (Algebra.ofId _ B'.R).comp a₁
  have e1 : b₀.comp e = a₁ := by ext w; simp [e]
  have e2 : b₁.comp e = a₁ := by ext w; simp [e]
  have := hE l E m D ϖ c N A Λ B' j rt x₀ Rp ρ f Jp e (ι.comp φB) σ b₀ b₁ y y₁ hD hU hdvd hL hJ
    hB'd (l_ne_of_pt b₀) ?_ hLft hx₀ ?_ ?_ ?_
  · rwa [e1, e2] at this
  · intro w hw
    have h3 := hJB hw
    simp only [RingHom.mem_ker, AlgHom.comp_apply] at h3 ⊢
    rw [h3, map_zero]
  · intro P g hg
    simp only [σ, Sum.elim_inl, dif_pos P.2]
  · rintro (P | v) g hg i i' s' hs'
    · obtain ⟨-, -, -, k3⟩ := one_cong hP (decompositionGroup_le_gal₄ _ _ _ _ hg) (hrt P g hg) i i'
      have h6 := spanAlgebraMapPow_le_of_dvd (R := B'.R) hdvd (algebraMap_mem_spanAlgebraMapPow (k3 s' hs'))
      rw [map_sub, one_alg] at h6
      by_cases h : (l : Zb) ∈ P.1
      · have h5 := map_mem_spanAlgebraMapPow₂ ι (hOne ⟨P, h⟩ g (hlocL P g hg) i i')
        rw [Matrix.sub_apply, map_sub, alg_one] at h5
        have := sub_mem h5 h6
        rw [sub_sub_sub_cancel_right] at this
        simpa [σ, e, dif_pos h] using this
      · have h5 : (σO P h g - 1) i i' ∈ spanAlgebraMapPow ϖ c B'.R := by
          unfold spanAlgebraMapPow; rw [← map_pow]; exact (hσO P h).2.1 g hg i i'
        rw [Matrix.sub_apply] at h5
        have := sub_mem h5 h6
        rw [sub_sub_sub_cancel_right] at this
        simpa [σ, e, dif_neg h] using this
    · have := algebraMap_mem_spanAlgebraMapPow (R := B'.R) (hP.ends g (decompositionGroup_le_gal₄ _ _ _ _ hg) i i' s' hs').2
      rw [map_sub] at this
      exact spanAlgebraMapPow_le_of_dvd hdvd (by simpa [σ, e] using this)
  · intro v g hg
    rw [hy v g hg, hy₁ v g hg]
    cases v with
    | inl P =>
      by_cases h : (l : Zb) ∈ P.1
      · simp only [σ, secondMiddlePointComponents, Sum.elim_inl, if_pos h, dif_pos h]
        rw [← map_comp', ← map_comp', ← AlgHom.comp_assoc, ← AlgHom.comp_assoc, hb₀, hb₁, hb, hb',
          map_comp', map_comp', hL.2 ⟨P, h⟩ g (hlocL P g hg)]
        exact ⟨rfl, (hy₁ (Sum.inl P) g hg).symm⟩
      · simp only [σ, secondMiddlePointComponents, Sum.elim_inl, if_neg h, dif_neg h]
        exact ⟨((hσO P h).2.2 b₀).1 hb₀s g hg |>.symm, (((hσO P h).2.2 b₁).2 hb₁s g hg).symm⟩
    | inr v => exact ⟨(map_alg_pt _ _).symm, (map_alg_pt _ _).symm⟩

end TwC3
end FramedDeformation
end
end
section

open scoped Matrix Classical Pointwise
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing Matrix FramedDeformation.GradedHomFromPairing FramedDeformation.GradedHomCyclotomicCharacter FramedDeformation.GradedHomRationality FramedDeformation.GradedHomContinuity
open PolarisedDeformation hiding IsAttachedIntegerExponent hp hf Rg Known Out Res
open AutomorphyLifting.E (IsAttachedHalfExponent hf)
open AutomorphicRepresentationsGL (Cusp)

noncomputable section
namespace FramedDeformation.ResidualBlockTrivial

theorem res_small {l : ℕ} [Fact l.Prime] {m : ℕ} (A : Matrix (Fin m) (Fin m) (Ol l))
    (h : A.map (IsLocalRing.residue (Ol l)) = 1) : ∀ i j, ‖(A.map (fo l) - 1) i j‖ < 1 := by
  intro i j
  have e : (A.map (fo l) - 1) i j = (((A - 1) i j : Ol l) : Ql l) := by
    simp only [Matrix.sub_apply, Matrix.map_apply, Matrix.one_apply]
    split_ifs <;> simp [fo]
  rw [e]
  apply FramedDeformation.GradedHomSubringEntries.res_zero'
  have := congrFun (congrFun h i) j
  simp only [Matrix.map_apply, Matrix.one_apply] at this
  simp only [Matrix.sub_apply, Matrix.one_apply, map_sub]
  rw [this]; split_ifs <;> simp

theorem smul_transpose_inv_eq_conj {l : ℕ} [Fact l.Prime] {m : ℕ} {H K : Subgroup G} {c : G} {r : Rep m (Ol l)}
    {X : GL (Fin m) (Ol l)} (Hh : Hyp H K c (rho r) (bq l m) (pairingMatrix₂ X) (yq X)) {g : G} (hg : g ∈ K) :
    bq l m g • (rho r g⁻¹)ᵀ = ((X⁻¹).val * (r (c * g * c)).val * X.val).map (fo l) := by
  rw [Matrix.map_mul, Matrix.map_mul]
  show _ = yq X * rho r (c * g * c) * pairingMatrix₂ X
  have h1 := Hh.pairingCondition g hg
  have h2 : (rho r g)ᵀ * (rho r g⁻¹)ᵀ = 1 := by rw [← Matrix.transpose_mul, self_inv Hh hg, Matrix.transpose_one]
  calc bq l m g • (rho r g⁻¹)ᵀ = yq X * (bq l m g • pairingMatrix₂ X) * (rho r g⁻¹)ᵀ := by
        rw [Matrix.mul_smul, Hh.yx, Matrix.smul_mul, Matrix.one_mul]
    _ = yq X * rho r (c * g * c) * pairingMatrix₂ X := by
        rw [← h1, Matrix.mul_assoc (yq X), Matrix.mul_assoc (rho r (c * g * c) * pairingMatrix₂ X), h2, Matrix.mul_one,
          ← Matrix.mul_assoc]

theorem fromBlocks_zero_sub_one {m : ℕ} {A : Type} [CommRing A] (P Q : Matrix (Fin m) (Fin m) A) :
    Matrix.fromBlocks P 0 0 Q - 1 = Matrix.fromBlocks (P - 1) 0 0 (Q - 1) := by
  ext (i | i) (j | j) <;> simp [Matrix.one_apply]

theorem norm_sub_one_lt_one_on_decomposition {l : ℕ} [Fact l.Prime] {m : ℕ} {K : Fld} [NumberField K] {ι : Ql l ≃+* ℂ}
    {wt : (K →+* ℂ) → Fin m → ℤ} {π : Cusp K (Fin m)} {r : Rep m (Ol l)} {B : Finset ℕ} {U : Set (Ideal Zb)}
    (hR : FramedDeformation.IwahoriSelfPatching.Ready K ι wt π r B U) {c : G} {X : GL (Fin m) (Ol l)} (hc : GreenbergWilesCohomology.Conj c) (hX : IsSymmetricPerfectPairing K c r X)
    {P : Ideal Zb} (hP : P.IsMaximal) (ho : ¬ Off B P) (hU : P ∉ U) :
    ∀ g ∈ loc K P, ∀ s u, ‖(rT K c r X g - 1) s u‖ < 1 := by
  intro g hg s u
  have hcm : CM (kp K) K := hR.seed.bf.fd.1
  have Hh := hyp (m := m) hcm hR.seed.attachedInitial.1 hc hX
  have gK : g ∈ Gal K := hg.2
  have hred : ∀ P' : Ideal Zb, P'.IsMaximal → ¬ Off B P' → P' ∉ U → ∀ g ∈ loc K P',
      (r g).val.map (IsLocalRing.residue (Ol l)) = 1 := fun P' a b d g hg => by
    rw [← red_val, hR.triv P' a b d g hg]; rfl
  have hgP : g • P = P := hg.1
  have hcP : c * g * c ∈ loc K (c • P) := by
    refine ⟨?_, conj_mem_subgroup Hh gK⟩
    show (c * g * c) • (c • P) = c • P
    rw [smul_smul, mul_assoc, Hh.cc, mul_one, mul_smul, hgP]
  have hcPm : (c • P).IsMaximal := Ideal.map_isMaximal_of_equiv (MulSemiringAction.toRingEquiv G Zb c)
  have hcPo : ¬ Off B (c • P) := fun h => ho (by
    have := PlacesAwayLemmas.off_smul h c; rwa [smul_smul, Hh.cc, one_smul] at this)
  have hcPU : c • P ∉ U := fun h => hU (by
    have := hR.inv _ h c Hh.cH; rwa [smul_smul, Hh.cc, one_smul] at this)
  rw [rT, gradedHom_of_mem _ gK, dg, fromBlocks_zero_sub_one]
  rcases s with s | s <;> rcases u with u | u
  · rw [Matrix.fromBlocks_apply₁₁]; exact res_small _ (hred P hP ho hU g hg) s u
  · simp
  · simp
  · rw [Matrix.fromBlocks_apply₂₂, smul_transpose_inv_eq_conj Hh gK]
    refine res_small _ ?_ s u
    rw [Matrix.map_mul, Matrix.map_mul, hred _ hcPm hcPo hcPU _ hcP, Matrix.mul_one, ← Matrix.map_mul]
    simp

end FramedDeformation.ResidualBlockTrivial
end
end
section

open scoped Matrix Classical Pointwise
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing Matrix FramedDeformation.GradedHomFromPairing FramedDeformation.GradedHomCyclotomicCharacter FramedDeformation.GradedHomRationality FramedDeformation.GradedHomContinuity
open PolarisedDeformation hiding IsAttachedIntegerExponent hp hf Rg Known Out Res
open AutomorphyLifting.E (IsAttachedHalfExponent hf)
open AutomorphicRepresentationsGL (Cusp)

noncomputable section
namespace FramedDeformation.ZGlMc

theorem iwahori_patching_auxiliary_holds : ZGlSt.GradedModelExists := by
  intro l _ m K _ ι wt π r B U E₁ hR hE₁
  have fd : Fd K := hR.seed.bf.fd
  have hcm : CM (kp K) K := fd.1
  have hpos : 0 < m := lt_trans Nat.zero_lt_one hR.seed.one
  obtain ⟨c, X, hc, hX⟩ := hR.pairingCondition
  have hPr := GlobalPolarisedPair.pair_of hR hc hX
  have hinf : ∀ h ∈ CyclotomicTowerGroup l K, h ∈ Gal K := fun h hh => (Subgroup.mem_inf.1 hh).1
  have hGK : Gal K ≤ Gal (kp K) := Gal_anti (IntegralLiftCongruence.plusSubfield_le_self₃ K)
  have blk : ∀ g ∈ Gal K, (rT K c r X g).toBlocks₁₁ = (gen r g).val := fun g hg => rr_upperLeft_block g hg
  obtain ⟨h₀, hh₀⟩ : (RegularSemisimpleElements K r).Nonempty := by
    by_contra hne
    rw [Set.not_nonempty_iff_eq_empty] at hne
    have hb := hR.big
    rw [hne, Set.image_empty, Submodule.span_empty] at hb
    have h1 : (1 : Matrix (Fin m) (Fin m) (Ql l)) ∈ (⊥ : Submodule (Ql l) _) := hb ▸ Submodule.mem_top
    have e : (1 : Matrix (Fin m) (Fin m) (Ql l)) = 0 := (Submodule.mem_bot _).1 h1
    have := congrArg (fun M : Matrix (Fin m) (Fin m) (Ql l) => M ⟨0, hpos⟩ ⟨0, hpos⟩) e
    simp at this
  obtain ⟨EL, fEL, hEL⟩ := FramedDeformation.KernelBoundLargeness.largeAll l K fd
  have hx1 : (l : Ql l) ∈ E₁ ⊔ EL := (E₁ ⊔ EL).natCast_mem l
  have hx0 : (l : Ql l) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : l.Prime).ne_zero
  obtain ⟨E, -, -, -, a', -, r', hE, fE, -, -, -, -, ha', -, hr', heig⟩ := FramedDeformation.SeparableRootField.eX_holds l m True K B _ _ _ K 1
    (fun _ => h₀) (l : Ql l) (E₁ ⊔ EL) hPr Relation.ReflTransGen.refl (fun _ => hh₀.1) inferInstance hx1 hx0
    (FramedDeformation.PlacesAwayLemmas.norm_l_lt l) (fun _ => by rw [blk h₀ (hinf h₀ hh₀.1)]; exact FramedDeformation.LpPiA.discr_ne hpos _ hh₀.2)
  have blk' : ∀ g ∈ Gal K, (r' g).toBlocks₁₁.map ((↑) : OE E → Ql l) = (gen r g).val := by
    intro g hg
    rw [← blk g hg]
    ext i j
    simp [Matrix.toBlocks₁₁, IntegralLiftCongruence.coe_entry hr' (hGK hg)]
  refine ⟨E, a', r', le_sup_left.trans hE, fE,
    (IntegralLiftCongruence.isIntegralLift_pair_of_agr hPr (fun g _ => Iff.rfl) le_rfl ha' hr' hr').1,
    fun P hm ho g hg => IntegralLiftCongruence.eq_one_of hr' hg.2 (hPr.unr P hm ho g hg).2, ?_, ?_, blk', ?_, ?_, ?_,
    h₀, hinf h₀ hh₀.1, heig 0⟩
  · intro v c' hc' hv
    apply Subtype.val_injective
    show ((a' c' : OE E) : Ql l) = ((1 : OE E) : Ql l)
    rw [ha' _ hc']; simpa using hPr.sym trivial _ (GlobalDataDescent.conj_of hv)
  · intro g hg
    rw [ha' g (hGK hg), aa_of_mem _ hg, bq_eq_eps_inv_pow, ← mul_pow, eps_inv_mul, one_pow]
  · intro P hm ho hU g hg s u
    have e : (((r' g - 1) s u : OE E) : Ql l) = (rT K c r X g - 1) s u := by
      simp only [Matrix.sub_apply, Matrix.one_apply]
      rw [← IntegralLiftCongruence.coe_entry hr' (hGK hg.2)]
      split_ifs <;> simp
    rw [e]
    exact ResidualBlockTrivial.norm_sub_one_lt_one_on_decomposition hR hc hX hm ho hU g hg s u
  · exact fun P _ _ j hj a ha => hE ((le_sup_right : EL ≤ E₁ ⊔ EL) (hEL P j hj a ha))
  · refine eq_top_iff.2 (hR.big ▸ Submodule.span_mono ?_)
    rintro _ ⟨h, hh, rfl⟩
    exact ⟨h, hinf h hh.1, (blk' h (hinf h hh.1)).symm⟩

end FramedDeformation.ZGlMc
end
end
