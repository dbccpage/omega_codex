import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.TangentBound.Statements
import Gln.ForMathlib.Compatibility.MemLp
import Gln.Functoriality.SmallRank.Algebra.PatchingAlgebra.Defs
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.TorsionLimits.LocalStatements
import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.CrystallineFrobenius.Statement
import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.TateSen.ResiduesAndInertia
import Gln.Functoriality.SmallRank.GaloisRepresentations.LocalLiftingRings.Statement
import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.CrystallineCharacters.DecompositionGroups
import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.PeriodModules.Defs
import Gln.Reciprocity.RegularWeight.GaloisCohomology.PoitouTate.CohomologyModPrimePower
import Gln.Functoriality.SmallRank.ClassFieldTheory.LocallyAlgebraic.CharacterPeriods
import Mathlib.Analysis.Normed.Unbundled.SpectralNorm
import Gln.Functoriality.SmallRank.GaloisRepresentations.LiftingAnyWeight.UnipotentDimension
section

open scoped Matrix
open PadicHodge

namespace PeriodModule
namespace DeRhamBoxCongruence
noncomputable section
variable {p : ℕ} [Fact p.Prime]

theorem isRepL_congr {n : ℕ} (H : Subgroup (Γ p)) {ρ ρ' : LRep p n} (hρ : ∀ g ∈ H, ρ g = ρ' g)
    (h : IsRepL H ρ) : IsRepL H ρ' := by
  obtain ⟨hO, hm, hc⟩ := h
  refine ⟨hO, fun a ha b hb => ?_, hc.congr fun g hg => ?_⟩
  · rw [← hρ _ (mul_mem ha hb), ← hρ a ha, ← hρ b hb]; exact hm a ha b hb
  · show (ρ' g).val = (ρ g).val
    rw [hρ g hg]

theorem isTauDeRham_congr {n : ℕ} (H : Subgroup (Γ p)) {ρ ρ' : LRep p n} (hρ : ∀ g ∈ H, ρ g = ρ' g) (δ : Γ p) (a b : ℤ)
    (h : PhiModuleTheory.T.IsTauDeRham H ρ δ a b) : PhiModuleTheory.T.IsTauDeRham H ρ' δ a b := by
  obtain ⟨hR, w, hw, U, M, hU, hM⟩ := h
  refine ⟨isRepL_congr H hρ hR, w, hw, U ⊓ H, M, ?_, fun g hg => ?_⟩
  · rw [Subgroup.coe_inf]; exact hU.inter hR.1
  · rw [← hρ g hg.2]; exact hM g hg.1

theorem mL_eq_toL_of_eqOn {E' : PadicCoeffField p} {m : ℕ} (H : Subgroup (Γ p)) (V : Γ p → Matrix (Fin m) (Fin m) (OE E'))
    (W : Γ p → GL (Fin m) (OE E')) (h : ∀ g ∈ H, V g = (W g).val) : ∀ g ∈ H, mL V g = toL W g := by
  intro g hg
  have hu : IsUnit (V g).det := by
    rw [h g hg, ← Matrix.GeneralLinearGroup.val_det_apply]; exact Units.isUnit _
  unfold mL
  rw [dif_pos hu]
  ext a b
  simp [toL, h g hg]

end
end DeRhamBoxCongruence
end PeriodModule
end
section

open scoped Matrix Classical
open PadicHodge

namespace PeriodModule
namespace BlockMatrixUnitFamily
noncomputable section
variable {p : ℕ} [Fact p.Prime]
variable {R : Type} [CommRing R] [Algebra ℤ_[p] R] {m : ℕ} (H : Subgroup (Γ p)) (V : Γ p → Matrix (Fin m) (Fin m) R)

def glF (g : Γ p) : GL (Fin m) R :=
  if h : IsUnit (V g).det then Matrix.GeneralLinearGroup.mk'' (V g) h else 1

omit [Algebra ℤ_[p] R] in
theorem det_unit (hV : Rp H V) (g : Γ p) (hg : g ∈ H) : IsUnit (V g).det := by
  have e := hV.mul g hg g⁻¹ (inv_mem hg)
  rw [mul_inv_cancel, hV.one] at e
  have e2 := congrArg Matrix.det e
  rw [Matrix.det_one, Matrix.det_mul] at e2
  exact IsUnit.of_mul_eq_one _ e2.symm

omit [Algebra ℤ_[p] R] in
theorem toGL_val_of_mem (hV : Rp H V) (g : Γ p) (hg : g ∈ H) : (glF V g).val = V g := by
  unfold glF
  rw [dif_pos (det_unit H V hV g hg)]
  rfl

omit [Algebra ℤ_[p] R] in
theorem hom (hV : Rp H V) : BreuilKisin.Hom H (glF V) := fun a ha b hb =>
  Units.ext (by
    rw [Units.val_mul, toGL_val_of_mem H V hV _ (mul_mem ha hb), toGL_val_of_mem H V hV a ha, toGL_val_of_mem H V hV b hb]
    exact hV.mul a ha b hb)

omit [Algebra ℤ_[p] R] in
theorem cts (hV : Rp H V) : BreuilKisin.IsPadicContinuousAtOne H (glF V) := fun k =>
  (hV.cts k).imp fun U hU => ⟨hU.1, fun g hg gH a b => by rw [toGL_val_of_mem H V hV g gH]; exact hU.2 g hg gH a b⟩

theorem eq_specialization_of_map {E' : PadicCoeffField p} (x : R →ₐ[ℤ_[p]] OE E') (hV : Rp H V) (W : Γ p → Matrix (Fin m) (Fin m) (OE E'))
    (hW : ∀ g ∈ H, W g = (V g).map x) : ∀ g ∈ H, mL W g = PhiModuleTheory.T.spc x (glF V) g := fun g hg =>
  DeRhamBoxCongruence.mL_eq_toL_of_eqOn H W (fun g => Matrix.GeneralLinearGroup.map x.toRingHom (glF V g)) (fun g hg => by
    refine Matrix.ext fun a b => ?_
    rw [hW g hg]
    show x (V g a b) = x.toRingHom ((glF V g).val a b)
    rw [toGL_val_of_mem H V hV g hg]
    rfl) g hg

def bkM {E : PadicCoeffField p} (X : Γ p → GL (Fin m) (OE E)) (Y : Γ p → Matrix (Fin m) (Fin m) (OE E)) : LRep p (m + m) :=
  mL fun h => Matrix.reindex finSumFinEquiv finSumFinEquiv (Matrix.fromBlocks (X h).val (Y h) 0 (X h).val)

theorem blockMatrix_val {E : PadicCoeffField p} (X : Γ p → GL (Fin m) (OE E)) (Y : Γ p → Matrix (Fin m) (Fin m) (OE E)) (h : Γ p) :
    (bkM X Y h).val = Matrix.reindex finSumFinEquiv finSumFinEquiv
      (Matrix.fromBlocks ((X h).val.map (OE E).val) ((Y h).map (OE E).val) 0 ((X h).val.map (OE E).val)) := by
  have hu : IsUnit (Matrix.reindex finSumFinEquiv finSumFinEquiv
      (Matrix.fromBlocks (X h).val (Y h) 0 (X h).val)).det := by
    rw [Matrix.det_reindex_self, Matrix.det_fromBlocks_zero₂₁, ← Matrix.GeneralLinearGroup.val_det_apply]
    exact (Units.isUnit _).mul (Units.isUnit _)
  unfold bkM mL
  rw [dif_pos hu]
  change (Matrix.reindex finSumFinEquiv finSumFinEquiv (Matrix.fromBlocks (X h).val (Y h) 0 (X h).val)).map
    (OE E).val = _
  rw [Matrix.reindex_apply, Matrix.reindex_apply, ← Matrix.submatrix_map, Matrix.fromBlocks_map, Matrix.map_zero _ rfl]

end
end BlockMatrixUnitFamily
end PeriodModule
end
section

open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing

namespace PeriodModule
namespace TangentFinrankBound

theorem finrank_le_sum {K W : Type} [Field K] [AddCommGroup W] [Module K W] {ι : Type} [Fintype ι]
    (V : ι → Type) [∀ i, AddCommGroup (V i)] [∀ i, Module K (V i)] (L : ∀ i, W →ₗ[K] V i) (b : ι → ℕ)
    (hinj : ∀ w, (∀ i, L i w = 0) → w = 0)
    (hb : ∀ i (n : ℕ) (w : Fin n → W), LinearIndependent K (L i ∘ w) → n ≤ b i) :
    Module.finrank K W ≤ ∑ i, b i := by
  by_cases hW : Module.Finite K W
  · have hM : ∀ i, Module.finrank K (LinearMap.range (L i)) ≤ b i := by
      intro i
      let B := Module.finBasis K (LinearMap.range (L i))
      have hpre : ∀ k, ∃ w, L i w = (B k : V i) := fun k => (B k).2
      choose w hw using hpre
      have hli : LinearIndependent K (L i ∘ w) := by
        have h0 := B.linearIndependent.map' (LinearMap.range (L i)).subtype (Submodule.ker_subtype _)
        have he : L i ∘ w = (LinearMap.range (L i)).subtype ∘ B := funext fun k => by simp [hw]
        rw [he]
        exact h0
      simpa using hb i _ w hli
    let F : W →ₗ[K] (∀ i, LinearMap.range (L i)) := LinearMap.pi fun i => (L i).rangeRestrict
    have hF : Function.Injective F := by
      rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
      intro w hw
      apply hinj
      intro i
      have := congrFun hw i
      simpa [F, Subtype.ext_iff] using this
    calc Module.finrank K W ≤ Module.finrank K (∀ i, LinearMap.range (L i)) :=
          LinearMap.finrank_le_finrank_of_injective hF
      _ = ∑ i, Module.finrank K (LinearMap.range (L i)) := Module.finrank_pi_fintype K
      _ ≤ ∑ i, b i := Finset.sum_le_sum fun i _ => hM i
  · rw [Module.finrank_of_not_finite hW]
    exact Nat.zero_le _

theorem finrank_le_ker_add {K T : Type} [Field K] [AddCommGroup T] [Module K T] {r : ℕ}
    (φ : T →ₗ[K] (Fin r → K)) : Module.finrank K T ≤ Module.finrank K (LinearMap.ker φ) + r := by
  by_cases hf : Module.Finite K T
  · have hrk := LinearMap.finrank_range_add_finrank_ker φ
    have hr : Module.finrank K (LinearMap.range φ) ≤ r := (Submodule.finrank_le _).trans (by simp)
    omega
  · rw [Module.finrank_of_not_finite hf]
    exact Nat.zero_le _

theorem finrank_le_add {K V : Type} [Field K] [AddCommGroup V] [Module K V] (T W : Submodule K V) {r : ℕ}
    (f : Fin r → V →ₗ[K] K) (hW : ∀ D ∈ T, (∀ l, f l D = 0) → D ∈ W) :
    Module.finrank K T ≤ Module.finrank K ↥(T ⊓ W) + r := by
  by_cases hf : Module.Finite K T
  · have : Module.Finite K ↥(T ⊓ W) := Submodule.finiteDimensional_of_le inf_le_left
    let φ : T →ₗ[K] (Fin r → K) := LinearMap.pi fun l => (f l).comp T.subtype
    let g : LinearMap.ker φ →ₗ[K] ↥(T ⊓ W) := LinearMap.codRestrict (T ⊓ W) (T.subtype ∘ₗ (LinearMap.ker φ).subtype)
      (fun x => ⟨x.1.2, hW _ x.1.2 fun l => congrFun (LinearMap.mem_ker.1 x.2) l⟩)
    have hg : Function.Injective g := by
      intro x y hxy
      have h := congrArg Subtype.val hxy
      exact Subtype.ext (Subtype.ext h)
    calc Module.finrank K T ≤ Module.finrank K (LinearMap.ker φ) + r := finrank_le_ker_add φ
      _ ≤ Module.finrank K ↥(T ⊓ W) + r := Nat.add_le_add_right (LinearMap.finrank_le_finrank_of_injective hg) _
  · rw [Module.finrank_of_not_finite hf]
    exact Nat.zero_le _

section
variable {l : ℕ} [Fact l.Prime] {E : Cf l} (A : CompleteNoetherianLocalAlgebra E)

theorem tan_anti {I I' : Ideal A.R} (h : I ≤ I') (y : PolarisedDeformation.Pt A) : PolarisedDeformation.Tan A I' y ≤ PolarisedDeformation.Tan A I y :=
  fun _ hD => ⟨hD.1, fun a ha => hD.2 a (h ha)⟩

theorem tan_one {I : Ideal A.R} {y : PolarisedDeformation.Pt A} {D : A.R →ₗ[OE E] Ql l} (hD : D ∈ PolarisedDeformation.Tan A I y) : D 1 = 0 := by
  have h := hD.1 1 1
  simp only [mul_one, map_one, one_mul] at h
  have h2 : D 1 + D 1 = D 1 := h.symm
  simpa using h2

theorem tan_alg {I : Ideal A.R} {y : PolarisedDeformation.Pt A} {D : A.R →ₗ[OE E] Ql l} (hD : D ∈ PolarisedDeformation.Tan A I y) (o : OE E) :
    D (algebraMap (OE E) A.R o) = 0 := by
  rw [Algebra.algebraMap_eq_smul_one, D.map_smul, tan_one A hD, smul_zero]

theorem tan_fix {I : Ideal A.R} {y : PolarisedDeformation.Pt A} {r : ℕ} (σ : Fin r → A.R) (y₀ : A.R →ₐ[OE E] OE E)
    {D : A.R →ₗ[OE E] Ql l}
    (hD : D ∈ PolarisedDeformation.Tan A (I ⊔ Ideal.span (Set.range fun k => σ k - algebraMap (OE E) A.R (y₀ (σ k)))) y) (k : Fin r) :
    D (σ k) = 0 := by
  have h := hD.2 _ (Ideal.mem_sup_right (Ideal.subset_span (Set.mem_range_self k)))
  rw [map_sub, tan_alg A hD, sub_zero] at h
  exact h
end

end TangentFinrankBound
end PeriodModule
end
section

open scoped Matrix Classical
open PadicHodge CharactersWithLocalConditions AutomorphyLiftingStatement

namespace PeriodModule
noncomputable section

theorem stepLoc (p : ℕ) [Fact p.Prime] (h1 : DiagonalTangentBound p) (h2 : PeriodIdealVanishing p) : StepLoc p := by
  intro E _ m g c ι₀ _ Rs k P j ρ η r σ ϖ IsB kB IsA lo hi d ρ₀ η₀ wt ew hk hInd hBig hc hϖ hρm hρ1 hρK hρc hηm hηK hηc
    hUnr hDet hρ0 hη0 hBase
  set J₁ : Ideal Rs.R := ⨆ i, PeriodPointIdeal Rs k (P i) (j i) (ρ i) (η i) g (kB i) (IsA i) (lo i) (hi i) with hJ₁
  let Lc : ∀ i, (Rs.R →ₗ[LocalLiftingRing.OE E] Qp p) →ₗ[Qp p]
      ((loc k (P i) → Matrix (Fin m) (Fin m) (Qp p)) × (Fin m → loc k (P i) → Qp p)) := fun i =>
    { toFun := fun D => ((fun h : loc k (P i) => (ρ i h).map D),
        (fun (l : Fin m) (h : loc k (P i)) => D ((η i (l.val + 1) h : Rs.Rˣ) : Rs.R)))
      map_add' := fun D D' => by ext <;> simp [Matrix.map_apply]
      map_smul' := fun a D => by ext <;> simp [Matrix.map_apply] }
  have core : ∀ s (W : Type) [AddCommGroup W] [Module (Qp p) W] (ι : W →ₗ[Qp p] (Rs.R →ₗ[LocalLiftingRing.OE E] Qp p)),
      Function.Injective ι → (∀ w, ι w ∈ PolarisedDeformation.Tan Rs J₁ ((Algebra.ofId (LocalLiftingRing.OE E) (Qp p)).comp (d s))) →
      (∀ w l, ι w (σ l) = 0) →
      Module.finrank (Qp p) W ≤ Fintype.card ι₀ * m ^ 2 + ∑ i, (localGaloisComap (j i) k (P i)).index * (m * (m - 1) / 2) := by
    intro s W _ _ ι hι hT hσ
    have hsum := TangentFinrankBound.finrank_le_sum _ (fun i => (Lc i).comp ι)
      (fun i => m ^ 2 + (localGaloisComap (j i) k (P i)).index * (m * (m - 1) / 2)) ?_ ?_
    · simpa [Finset.sum_add_distrib] using hsum
    · intro w hw
      apply hι
      rw [map_zero]
      refine hDet s (ι w) (fun a b => (hT w).1 a b) ?_ (hσ w) ?_
      · intro i h hh a b
        have h0 := congrFun (congrFun (congrFun (congrArg Prod.fst (hw i)) ⟨h, hh⟩) a) b
        simpa [Lc, Matrix.map_apply] using h0
      · intro i l hl1 hlm h hh
        have h0 := congrFun (congrFun (congrArg Prod.snd (hw i)) ⟨l - 1, by omega⟩) ⟨h, hh⟩
        have hl : l - 1 + 1 = l := by omega
        simpa [Lc, hl] using h0
    · intro i n w hli
      have hTi : ∀ x, ι (w x) ∈ PolarisedDeformation.Tan Rs (PeriodPointIdeal Rs k (P i) (j i) (ρ i) (η i) g (kB i) (IsA i) (lo i) (hi i))
          ((Algebra.ofId (LocalLiftingRing.OE E) (Qp p)).comp (d s)) := fun x =>
        TangentFinrankBound.tan_anti Rs (le_iSup (fun i => PeriodPointIdeal Rs k (P i) (j i) (ρ i) (η i) g (kB i) (IsA i) (lo i) (hi i)) i) _ (hT (w x))
      obtain ⟨b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15⟩ := hBase s i
      have hK2 := h1 E m g c Rs k (P i) (j i) (ρ i) (η i) r σ ϖ (IsB i) (kB i) (IsA i) (lo i) (hi i) (d s) (ρ₀ s i) (η₀ s i)
        (wt s i) (ew s i) (Fin n) (fun x => ⟨ι (w x), hTi x⟩) (hInd i) hk (hBig i) hϖ hc (hρm i) (hρ1 i) (hρK i)
        (hρc i) (hηm i) (hηK i) (hηc i) (fun D hD hX l' h hh => hUnr s D (fun a b => hD.1 a b) hX i l' h hh)
        (hρ0 s i) (hη0 s i) b1 b2 b3 b4 b5 b6 b7 b9 b10 b8 b11 b12 b13 b14 b15
        (fun x l => hσ (w x) l) hli
      simpa using hK2
  refine ⟨J₁, fun s => ?_, fun s => ?_, ?_⟩
  · show Module.finrank _ (PolarisedDeformation.Tan Rs J₁ ((Algebra.ofId (LocalLiftingRing.OE E) (Qp p)).comp (d s))) ≤ _
    let ev : Fin r → (Rs.R →ₗ[LocalLiftingRing.OE E] Qp p) →ₗ[Qp p] Qp p := fun l =>
      { toFun := fun D => D (σ l), map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
    have hrk := TangentFinrankBound.finrank_le_add (PolarisedDeformation.Tan Rs J₁ ((Algebra.ofId (LocalLiftingRing.OE E) (Qp p)).comp (d s)))
      (⨅ l, LinearMap.ker (ev l)) ev
      (fun D _ h => (Submodule.mem_iInf _).2 fun l => LinearMap.mem_ker.2 (h l))
    have hk := core s ↥(PolarisedDeformation.Tan Rs J₁ ((Algebra.ofId (LocalLiftingRing.OE E) (Qp p)).comp (d s)) ⊓ ⨅ l, LinearMap.ker (ev l))
      (Submodule.subtype _) Subtype.val_injective (fun w => (Submodule.mem_inf.1 w.2).1)
      (fun w l => LinearMap.mem_ker.1 ((Submodule.mem_iInf _).1 (Submodule.mem_inf.1 w.2).2 l))
    exact hrk.trans (Nat.add_le_add_right hk r)
  · show Module.finrank _ (PolarisedDeformation.Tan Rs _ ((Algebra.ofId (LocalLiftingRing.OE E) (Qp p)).comp (d s))) ≤ _
    exact core s (PolarisedDeformation.Tan Rs (J₁ ⊔ Ideal.span (Set.range fun l => σ l - algebraMap (LocalLiftingRing.OE E) Rs.R (d s (σ l))))
      ((Algebra.ofId (LocalLiftingRing.OE E) (Qp p)).comp (d s))) (Submodule.subtype _) Subtype.val_injective
      (fun w => TangentFinrankBound.tan_anti Rs le_sup_left _ w.2) (fun w l => TangentFinrankBound.tan_fix Rs σ (d s) w.2 l)
  · intro B f hB hy
    exact iSup_le fun i => h2 E m Rs B k (P i) (j i) (ρ i) (η i) g (kB i) (IsA i) (lo i) (hi i) f hB
      (fun b hb => (hy b hb).imp fun y hy' => ⟨hy'.1, hy'.2 i⟩)

end
end PeriodModule
end
section

open scoped Matrix Classical
open PadicHodge

set_option linter.unusedVariables false
noncomputable section
namespace PeriodModule
namespace MatrixUnitVectors
variable {p : ℕ} [Fact p.Prime]

def slotBasisVector {J : Type} {s N : ℕ} (j : J × Fin s × Fin N) (i : Fin s) : Fin N → Qp p :=
  if i = j.2.1 then Pi.single j.2.2 1 else 0

theorem sum_smul_slotBasisVector {J : Type} {s N : ℕ} (j : J × Fin s × Fin N) (y : Fin s → ℤ_[p]) :
    ∑ i, y i • (slotBasisVector j i : Fin N → Qp p) = (algebraMap ℤ_[p] (Qp p) (y j.2.1)) • Pi.single j.2.2 1 := by
  simp only [slotBasisVector, smul_ite, smul_zero]
  rw [Finset.sum_ite_eq' Finset.univ j.2.1 (fun i => y i • (Pi.single j.2.2 1 : Fin N → Qp p))]
  simp [algebraMap_smul]

theorem entry_rel {J : Type} {s N : ℕ} {M : Matrix (Fin N) (Fin N) (Qp p)} (q : Qp p) (j : J × Fin s × Fin N)
    (y : Fin s → ℤ_[p]) (r : Fin N) :
    (q • M *ᵥ ∑ i, y i • (slotBasisVector j i : Fin N → Qp p)) r = q * (algebraMap ℤ_[p] (Qp p) (y j.2.1) * M r j.2.2) := by
  rw [sum_smul_slotBasisVector]
  simp only [Matrix.mulVec_smul, Matrix.mulVec_single_one, Pi.smul_apply, Matrix.col_apply, smul_eq_mul]

theorem entryV {N s : ℕ} (q : Qp p) (M : Matrix (Fin N) (Fin N) (Qp p)) (y : Fin s → ℤ_[p])
    (x : Fin s → Fin N → Qp p) (l : Fin N) :
    (q • M *ᵥ ∑ i, y i • x i) l = ∑ i, ∑ t, algebraMap ℤ_[p] (Qp p) (y i) * q * M l t * x i t := by
  simp only [Matrix.mulVec, dotProduct, Finset.sum_apply, Pi.smul_apply]
  simp only [Algebra.smul_def, smul_eq_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun t _ => by
    simp only [Algebra.algebraMap_self, RingHom.id_apply]; ring

theorem norm_sum_monomial_smul_mulVec_le {H : Subgroup (Γ p)} {N : ℕ} {J : Type} [Fintype J] (σ : J → LRep p N) (b : J → ℕ → Qp p)
    (ρ : LRep p N) (a : ℕ → Qp p) (m : ℕ)
    (hr : ∀ (S : Finset (Γ p × (ℕ →₀ ℕ))) (y : Γ p × (ℕ →₀ ℕ) → Qp p), (∀ z ∈ S, z.1 ∈ H ∧ ‖y z‖ ≤ 1) →
      (∀ j, ∑ z ∈ S, (y z * Classicality.monomialValue₃ (b j) z.2) • (σ j z.1).val = 0) →
        ∀ s t, ‖(∑ z ∈ S, (y z * Classicality.monomialValue₃ a z.2) • (ρ z.1).val) s t‖ ≤ ‖(p : Qp p)‖ ^ m)
    {s : ℕ} (x : Fin s → Fin N → Qp p) (hx : ∀ i l, ‖x i l‖ ≤ 1)
    (c : Γ p × (ℕ →₀ ℕ) →₀ (Fin s → ℤ_[p])) (hc : ∀ z ∈ c.support, z.1 ∈ H)
    (h0 : ∀ j : J × Fin s × Fin N, (c.sum fun z y => (z.2.prod fun e k => b j.1 e ^ k) • (σ j.1 z.1).val *ᵥ
      ∑ i, y i • (slotBasisVector j i : Fin N → Qp p)) = 0) :
    ∀ l, ‖(c.sum fun z y => (z.2.prod fun e k => a e ^ k) • (ρ z.1).val *ᵥ ∑ i, y i • x i) l‖ ≤ ‖(p : Qp p)‖ ^ m := by
  intro l
  have hM : ∀ i, ∀ r t, ‖(∑ z ∈ c.support, (algebraMap ℤ_[p] (Qp p) (c z i) * Classicality.monomialValue₃ a z.2) • (ρ z.1).val) r t‖ ≤
      ‖(p : Qp p)‖ ^ m := by
    intro i
    refine hr c.support (fun z => algebraMap ℤ_[p] (Qp p) (c z i))
      (fun z hz => ⟨hc z hz, by rw [norm_algebraMap_padicInt₆]; exact PadicInt.norm_le_one _⟩) (fun j => ?_)
    ext r t
    have e := congrFun (h0 (j, i, t)) r
    simp only [Finsupp.sum, Finset.sum_apply, entry_rel, Pi.zero_apply] at e
    simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Matrix.zero_apply]
    rw [← e]
    refine Finset.sum_congr rfl fun z _ => ?_
    simp only [Classicality.monomialValue₃]; ring
  have eq : (c.sum fun z y => (z.2.prod fun e k => a e ^ k) • (ρ z.1).val *ᵥ ∑ i, y i • x i) l =
      ∑ i, ∑ t, (∑ z ∈ c.support, (algebraMap ℤ_[p] (Qp p) (c z i) * Classicality.monomialValue₃ a z.2) • (ρ z.1).val) l t * x i t := by
    rw [Finsupp.sum, Finset.sum_apply]
    simp only [entryV]
    simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun t _ => Finset.sum_congr rfl fun z _ => by simp only [Classicality.monomialValue₃] <;> ring
  rw [eq]
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (by positivity) fun i _ => ?_
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (by positivity) fun t _ => ?_
  rw [norm_mul]
  exact (mul_le_mul (hM i l t) (hx i t) (norm_nonneg _) (by positivity)).trans (by rw [mul_one])

end MatrixUnitVectors
end PeriodModule
end
end
section

open scoped Matrix Classical
open PadicHodge

set_option linter.unusedVariables false
noncomputable section
namespace PeriodModule
namespace DeterminantDeRhamWeights
variable {p : ℕ} [Fact p.Prime]

def prodZeroEmbedding : Γ p ↪ Γ p × (ℕ →₀ ℕ) := ⟨fun g => (g, 0), fun _ _ h => (Prod.ext_iff.1 h).1⟩

@[simp] theorem prodZeroEmbedding_apply (g : Γ p) : prodZeroEmbedding g = (g, 0) := rfl

theorem norm_sum_mulVec_le {H : Subgroup (Γ p)} {N : ℕ} {J : Type} [Fintype J] (σ : J → LRep p N) (b : J → ℕ → Qp p)
    (ρ : LRep p N) (a : ℕ → Qp p) (m : ℕ)
    (hr : ∀ (S : Finset (Γ p × (ℕ →₀ ℕ))) (y : Γ p × (ℕ →₀ ℕ) → Qp p), (∀ z ∈ S, z.1 ∈ H ∧ ‖y z‖ ≤ 1) →
      (∀ j, ∑ z ∈ S, (y z * Classicality.monomialValue₃ (b j) z.2) • (σ j z.1).val = 0) →
        ∀ s t, ‖(∑ z ∈ S, (y z * Classicality.monomialValue₃ a z.2) • (ρ z.1).val) s t‖ ≤ ‖(p : Qp p)‖ ^ m)
    {s : ℕ} (x : Fin s → Fin N → Qp p) (hx : ∀ i l, ‖x i l‖ ≤ 1)
    (c : Γ p →₀ (Fin s → ℤ_[p])) (hc : ∀ g ∈ c.support, g ∈ H)
    (h0 : ∀ j : J × Fin s × Fin N, (c.sum fun g y => (σ j.1 g).val *ᵥ
      ∑ i, y i • (MatrixUnitVectors.slotBasisVector j i : Fin N → Qp p)) = 0) :
    ∀ l, ‖(c.sum fun g y => (ρ g).val *ᵥ ∑ i, y i • x i) l‖ ≤ ‖(p : Qp p)‖ ^ m := by
  have k := MatrixUnitVectors.norm_sum_monomial_smul_mulVec_le σ b ρ a m hr x hx (Finsupp.embDomain prodZeroEmbedding c) (fun z hz => by
    rw [Finsupp.support_embDomain, Finset.mem_map] at hz
    obtain ⟨g, hg, rfl⟩ := hz
    exact hc g hg) (fun j => by
      rw [Finsupp.sum_embDomain]
      simpa [Finsupp.prod_zero_index] using h0 j)
  intro l
  have := k l
  rw [Finsupp.sum_embDomain] at this
  simpa [Finsupp.prod_zero_index] using this

def detCharacter₂ {N : ℕ} (ρ : LRep p N) : LRep p 1 := dgL fun _ g => Matrix.GeneralLinearGroup.det (ρ g)

theorem detCharacter_val {N : ℕ} (ρ : LRep p N) (g : Γ p) :
    (detCharacter₂ ρ g).val = Matrix.diagonal fun _ => (ρ g).val.det := by
  simp [detCharacter₂, dgL, Matrix.GeneralLinearGroup.val_det_apply]

theorem detCharacter_val_zero_zero {N : ℕ} (ρ : LRep p N) (g : Γ p) : (detCharacter₂ ρ g).val 0 0 = (ρ g).val.det := by
  simp [detCharacter_val]

theorem isRep_detCharacter₂ {N : ℕ} {H : Subgroup (Γ p)} {ρ : LRep p N} (h : IsRepL H ρ) : IsRepL H (detCharacter₂ ρ) := by
  refine ⟨h.1, fun a ha b hb => Units.ext ?_, ?_⟩
  · rw [Units.val_mul, detCharacter_val, detCharacter_val, detCharacter_val, h.2.1 a ha b hb, Units.val_mul, Matrix.det_mul,
      Matrix.diagonal_mul_diagonal]
  · have : (fun g => (detCharacter₂ ρ g).val) = fun g => Matrix.diagonal fun _ : Fin 1 => (ρ g).val.det :=
      funext (detCharacter_val ρ)
    rw [this]
    exact ((continuous_pi fun _ => continuous_id.matrix_det).matrix_diagonal).comp_continuousOn h.2.2

theorem norm_det_le {N : ℕ} (M : Matrix (Fin N) (Fin N) (Qp p)) (h : ∀ i j, ‖M i j‖ ≤ 1) : ‖M.det‖ ≤ 1 := by
  rw [Matrix.det_apply]
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg zero_le_one fun σ _ => ?_
  have hp : ‖∏ i, M (σ i) i‖ ≤ 1 := by
    rw [norm_prod]
    exact Finset.prod_le_one₀ (fun _ _ => norm_nonneg _) fun i _ => h _ _
  rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with e | e <;> rw [e]
  · rwa [one_smul]
  · rwa [Units.neg_smul, one_smul, norm_neg]

theorem isIntegralRep_detCharacter {N : ℕ} {H : Subgroup (Γ p)} {ρ : LRep p N} (h : IsIntegralRepOn H ρ) : IsIntegralRepOn H (detCharacter₂ ρ) := fun g hg i j => by
  rw [detCharacter_val]; fin_cases i; fin_cases j
  simpa using norm_det_le _ (h g hg)

theorem crystalline_of_frobeniusMatrix {n : ℕ} {H : Subgroup (Γ p)} {χ : LRep p n} {f : ℕ} {A : Matrix (Fin n) (Fin n) (Qp p)}
    (hr : IsRepL H χ) (h : EichlerShimuraIwahori.HasFrobeniusMatrix H χ f A) : Crys H χ := by
  obtain ⟨W, hW, -⟩ := h
  exact ⟨hr, W, hW⟩

theorem det_map_embedding_eq {N : ℕ} (δ : Γ p) (M : Matrix (Fin N) (Fin N) (Qp p)) :
    (M.map fun x => G.fD p (δ⁻¹ x)).det = G.fD p (δ⁻¹ M.det) := by
  exact (RingHom.map_det ((G.fD p).comp (δ⁻¹ : Γ p).toRingEquiv.toRingHom) M).symm

theorem det_map_hom {R S : Type} [CommRing R] [CommRing S] {N : ℕ} (f : R →+* S) (M : Matrix (Fin N) (Fin N) R) :
    (M.map f).det = f M.det := (RingHom.map_det f M).symm

theorem zpow_finset_sum {G : Type} [CommGroup G] (a : G) {ι : Type} (s : Finset ι) (f : ι → ℤ) :
    a ^ (∑ i ∈ s, f i) = ∏ i ∈ s, a ^ f i := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih => rw [Finset.sum_insert hi, Finset.prod_insert hi, zpow_add, ih]

theorem deRhamBasis_det {N : ℕ} {ρ : LRep p N} {δ : Γ p} {w : Fin N → ℤ} (h : PhiModuleTheory.T.DBs ρ δ w) :
    PhiModuleTheory.T.DBs (detCharacter₂ ρ) δ ![∑ l, w l] := by
  obtain ⟨U, M, hU, hM⟩ := h
  let d := Matrix.GeneralLinearGroup.det M
  refine ⟨U, ⟨Matrix.diagonal fun _ => (d : BdRPlus p), Matrix.diagonal fun _ => ((d⁻¹ : (BdRPlus p)ˣ) : BdRPlus p),
    by simp [Matrix.diagonal_mul_diagonal], by simp [Matrix.diagonal_mul_diagonal]⟩, hU, fun g hg => ?_⟩
  have key := congrArg Matrix.det (hM g hg)
  rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_diagonal, det_map_embedding_eq, det_map_hom,
    ← map_prod] at key
  ext i j; fin_cases i; fin_cases j
  simp only [detCharacter_val, Matrix.diagonal_map (map_zero _), Matrix.diagonal_mul_diagonal, Matrix.diagonal_apply_eq,
    Matrix.GeneralLinearGroup.val_det_apply, d]
  have e1 : ((epsL g ^ ((![∑ l, w l] : Fin 1 → ℤ) 0) : (Qp p)ˣ) : Qp p) = ∏ l, ((epsL g ^ w l : (Qp p)ˣ) : Qp p) := by
    rw [Matrix.cons_val_zero, zpow_finset_sum, Units.coe_prod]
  convert key using 2
  rw [Matrix.diagonal_map (f := fun x => G.fD p (δ⁻¹ x)) (by simp)]
  simp only [Matrix.diagonal_mul_diagonal, Matrix.diagonal_apply_eq]
  rw [← e1]; rfl

end DeterminantDeRhamWeights
end PeriodModule
end
end
section

open scoped Matrix Classical
open PadicHodge

set_option linter.unusedVariables false
noncomputable section
namespace PeriodModule
namespace DeterminantGroupRingRelation
variable {p : ℕ} [Fact p.Prime]
open DeterminantDeRhamWeights

theorem relG {H : Subgroup (Γ p)} {N : ℕ} {J : Type} [Fintype J] (σ : J → LRep p N) (b : J → ℕ → Qp p)
    (ρ : LRep p N) (a : ℕ → Qp p) (m : ℕ)
    (hr : ∀ (S : Finset (Γ p × (ℕ →₀ ℕ))) (y : Γ p × (ℕ →₀ ℕ) → Qp p), (∀ z ∈ S, z.1 ∈ H ∧ ‖y z‖ ≤ 1) →
      (∀ j, ∑ z ∈ S, (y z * Classicality.monomialValue₃ (b j) z.2) • (σ j z.1).val = 0) →
        ∀ s t, ‖(∑ z ∈ S, (y z * Classicality.monomialValue₃ a z.2) • (ρ z.1).val) s t‖ ≤ ‖(p : Qp p)‖ ^ m) :
    ∀ (S : Finset (Γ p)) (y : Γ p → Qp p), (∀ g ∈ S, g ∈ H ∧ ‖y g‖ ≤ 1) →
      (∀ j, ∑ g ∈ S, y g • (σ j g).val = 0) → ∀ s t, ‖(∑ g ∈ S, y g • (ρ g).val) s t‖ ≤ ‖(p : Qp p)‖ ^ m := by
  intro S y hy h0
  have e : ∀ (τ : LRep p N) (v : ℕ → Qp p),
      ∑ z ∈ S.map prodZeroEmbedding, (y z.1 * Classicality.monomialValue₃ v z.2) • (τ z.1).val = ∑ g ∈ S, y g • (τ g).val := by
    intro τ v; rw [Finset.sum_map]; simp [Classicality.monomialValue₃, Finsupp.prod_zero_index]
  have := hr (S.map prodZeroEmbedding) (fun z => y z.1)
    (fun z hz => by obtain ⟨g, hg, rfl⟩ := Finset.mem_map.1 hz; exact hy g hg) (fun j => by rw [e]; exact h0 j)
  rwa [e] at this

theorem norm_sum_det_le_of_relation {H : Subgroup (Γ p)} {N : ℕ} {J : Type} [Fintype J] (σ : J → LRep p N) (b : J → ℕ → Qp p)
    (ρ : LRep p N) (a : ℕ → Qp p) (m : ℕ)
    (hr : ∀ (S : Finset (Γ p × (ℕ →₀ ℕ))) (y : Γ p × (ℕ →₀ ℕ) → Qp p), (∀ z ∈ S, z.1 ∈ H ∧ ‖y z‖ ≤ 1) →
      (∀ j, ∑ z ∈ S, y z * Classicality.monomialValue₃ (b j) z.2 * (σ j z.1).val.det = 0) →
        ‖∑ z ∈ S, y z * Classicality.monomialValue₃ a z.2 * (ρ z.1).val.det‖ ≤ ‖(p : Qp p)‖ ^ m) :
    ∀ (S : Finset (Γ p)) (y : Γ p → Qp p), (∀ g ∈ S, g ∈ H ∧ ‖y g‖ ≤ 1) →
      (∀ j, ∑ g ∈ S, y g • (detCharacter₂ (σ j) g).val = 0) →
        ∀ s t, ‖(∑ g ∈ S, y g • (detCharacter₂ ρ g).val) s t‖ ≤ ‖(p : Qp p)‖ ^ m := by
  intro S y hy h0 s t
  obtain rfl : s = 0 := Subsingleton.elim _ _
  obtain rfl : t = 0 := Subsingleton.elim _ _
  have e : ∀ (τ : LRep p N) (v : ℕ → Qp p),
      ∑ z ∈ S.map prodZeroEmbedding, y z.1 * Classicality.monomialValue₃ v z.2 * (τ z.1).val.det = (∑ g ∈ S, y g • (detCharacter₂ τ g).val) 0 0 := by
    intro τ v; rw [Finset.sum_map]; simp [Classicality.monomialValue₃, Finsupp.prod_zero_index, Matrix.sum_apply, detCharacter_val_zero_zero]
  rw [← e ρ a]
  exact hr (S.map prodZeroEmbedding) (fun z => y z.1)
    (fun z hz => by obtain ⟨g, hg, rfl⟩ := Finset.mem_map.1 hz; exact hy g hg)
    (fun j => by rw [e, h0 j]; rfl)

theorem multiset_map_vec_single (x : ℤ) : (Finset.univ.val.map ![x] : Multiset ℤ) = {x} := by simp

end DeterminantGroupRingRelation
end PeriodModule
end
end
section

open scoped Matrix Classical
open PadicHodge

set_option linter.unusedVariables false
noncomputable section
namespace PeriodModule
namespace DeterminantRelationCoefficients
variable {p : ℕ} [Fact p.Prime]

def coefD (N : ℕ) (c0 : Qp p) (b : ℕ → Qp p) : ℕ → Qp p := fun e => if e = 0 then c0 * b 0 else if e = 1 then b N else 0
def endpointExponent (N : ℕ) (z : ℕ →₀ ℕ) : ℕ →₀ ℕ := Finsupp.single 0 (z 0) + Finsupp.single N (z 1)
def signFactor (c0 : Qp p) (z : ℕ →₀ ℕ) : Qp p := if ∀ e ∈ z.support, e ≤ 1 then c0 ^ (z 0) else 0

theorem monomial_endpointExponent (N : ℕ) (b : ℕ → Qp p) (z : ℕ →₀ ℕ) : Classicality.monomialValue₃ b (endpointExponent N z) = b 0 ^ z 0 * b N ^ z 1 := by
  unfold Classicality.monomialValue₃ endpointExponent
  rw [Finsupp.prod_add_index' (fun _ => pow_zero _) (fun _ _ _ => pow_add _ _ _),
    Finsupp.prod_single_index (h := fun i k => b i ^ k) (pow_zero _),
    Finsupp.prod_single_index (h := fun i k => b i ^ k) (pow_zero _)]

theorem monomial_eq_signFactor_mul (N : ℕ) (c0 : Qp p) (b : ℕ → Qp p) (z : ℕ →₀ ℕ) :
    Classicality.monomialValue₃ (coefD N c0 b) z = signFactor c0 z * Classicality.monomialValue₃ b (endpointExponent N z) := by
  rw [monomial_endpointExponent]
  unfold signFactor Classicality.monomialValue₃
  split_ifs with h
  · have hs : z.support ⊆ {0, 1} := fun e he => by
      have := h e he
      interval_cases e <;> simp
    rw [Finsupp.prod_of_support_subset z hs _ (fun _ _ => pow_zero _)]
    simp [coefD, mul_pow]; ring
  · simp only [not_forall, not_le] at h
    obtain ⟨e, he, h1⟩ := h
    rw [zero_mul]
    refine Finset.prod_eq_zero he ?_
    have h2 : e ≠ 0 := by omega
    have h3 : e ≠ 1 := by omega
    simp only [coefD, h2, h3, if_false]
    exact zero_pow (Finsupp.mem_support_iff.1 he)

theorem norm_signFactor_le_one {c0 : Qp p} (hc : ‖c0‖ ≤ 1) (z : ℕ →₀ ℕ) : ‖signFactor c0 z‖ ≤ 1 := by
  unfold signFactor; split_ifs
  · rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) hc
  · simp

def phD (N : ℕ) (z : Γ p × (ℕ →₀ ℕ)) : Γ p × (ℕ →₀ ℕ) := (z.1, endpointExponent N z.2)

theorem sum_monomial_eq_sum_image (N : ℕ) (c0 : Qp p) (S : Finset (Γ p × (ℕ →₀ ℕ))) (y : Γ p × (ℕ →₀ ℕ) → Qp p) (v : ℕ → Qp p)
    (F : Γ p → Qp p) : ∑ z ∈ S, y z * Classicality.monomialValue₃ (coefD N c0 v) z.2 * F z.1 =
      ∑ z' ∈ S.image (phD N), (∑ z ∈ S with phD N z = z', y z * signFactor c0 z.2) * Classicality.monomialValue₃ v z'.2 * F z'.1 := by
  have e1 : ∀ z ∈ S, y z * Classicality.monomialValue₃ (coefD N c0 v) z.2 * F z.1 =
      (y z * signFactor c0 z.2) * (Classicality.monomialValue₃ v (phD N z).2 * F (phD N z).1) := fun z _ => by
    rw [monomial_eq_signFactor_mul]; simp only [phD]; ring
  rw [Finset.sum_congr rfl e1, ← Finset.sum_fiberwise_of_maps_to (g := phD N) (t := S.image (phD N))
    (fun z hz => Finset.mem_image_of_mem _ hz)]
  refine Finset.sum_congr rfl fun z' _ => ?_
  rw [Finset.sum_mul, Finset.sum_mul]
  refine Finset.sum_congr rfl fun z hz => ?_
  rw [(Finset.mem_filter.1 hz).2]; ring

theorem detRel {H : Subgroup (Γ p)} {N : ℕ} {J : Type} [Fintype J] (σ : J → LRep p N) (b : J → ℕ → Qp p)
    (ρ : LRep p N) (a : ℕ → Qp p) (m : ℕ) {c0 : Qp p} (hc0 : ‖c0‖ ≤ 1)
    (hr : ∀ (S : Finset (Γ p × (ℕ →₀ ℕ))) (y : Γ p × (ℕ →₀ ℕ) → Qp p), (∀ z ∈ S, z.1 ∈ H ∧ ‖y z‖ ≤ 1) →
      (∀ j, ∑ z ∈ S, y z * Classicality.monomialValue₃ (b j) z.2 * (σ j z.1).val.det = 0) →
        ‖∑ z ∈ S, y z * Classicality.monomialValue₃ a z.2 * (ρ z.1).val.det‖ ≤ ‖(p : Qp p)‖ ^ m) :
    ∀ (S : Finset (Γ p × (ℕ →₀ ℕ))) (y : Γ p × (ℕ →₀ ℕ) → Qp p), (∀ z ∈ S, z.1 ∈ H ∧ ‖y z‖ ≤ 1) →
      (∀ j, ∑ z ∈ S, (y z * Classicality.monomialValue₃ (coefD N c0 (b j)) z.2) • (DeterminantDeRhamWeights.detCharacter₂ (σ j) z.1).val = 0) →
        ∀ s t, ‖(∑ z ∈ S, (y z * Classicality.monomialValue₃ (coefD N c0 a) z.2) • (DeterminantDeRhamWeights.detCharacter₂ ρ z.1).val) s t‖ ≤
          ‖(p : Qp p)‖ ^ m := by
  intro S y hS h0 s t
  obtain rfl : s = 0 := Subsingleton.elim _ _
  obtain rfl : t = 0 := Subsingleton.elim _ _
  have ent : ∀ (τ : LRep p N) (v : ℕ → Qp p),
      (∑ z ∈ S, (y z * Classicality.monomialValue₃ (coefD N c0 v) z.2) • (DeterminantDeRhamWeights.detCharacter₂ τ z.1).val) 0 0 =
        ∑ z ∈ S, y z * Classicality.monomialValue₃ (coefD N c0 v) z.2 * (τ z.1).val.det := by
    intro τ v
    simp [Matrix.sum_apply, DeterminantDeRhamWeights.detCharacter_val_zero_zero]
  rw [ent, sum_monomial_eq_sum_image N c0 S y a (fun g => (ρ g).val.det)]
  refine hr _ _ (fun z' hz' => ?_) (fun j => ?_)
  · obtain ⟨z, hz, rfl⟩ := Finset.mem_image.1 hz'
    refine ⟨(hS z hz).1, ?_⟩
    refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg zero_le_one fun x hx => ?_
    rw [norm_mul]
    exact mul_le_one₀ (hS x (Finset.mem_filter.1 hx).1).2 (norm_nonneg _) (norm_signFactor_le_one hc0 _)
  · rw [← sum_monomial_eq_sum_image N c0 S y (b j) (fun g => (σ j g).val.det), ← ent]
    rw [h0 j]; rfl

end DeterminantRelationCoefficients
end PeriodModule
end
end
section

open scoped Matrix Classical
open PadicHodge Polynomial

set_option linter.unusedVariables false
noncomputable section
namespace PeriodModule
namespace DeterminantWeightBound
variable {p : ℕ} [Fact p.Prime]

theorem norm_unitVector_le_one {J : Type} {s N : ℕ} (j : J × Fin s × Fin N) (i : Fin s) (l : Fin N) :
    ‖(MatrixUnitVectors.slotBasisVector j i : Fin N → Qp p) l‖ ≤ 1 := by
  unfold MatrixUnitVectors.slotBasisVector
  split_ifs
  · rw [Pi.single_apply]; split_ifs <;> simp
  · simp

theorem wt_of (hD : PhiModuleTheory.T.DeRhamBasisLaws p) {H : Subgroup (Γ p)} {n : ℕ} {σ : LRep p n} (hr : IsRepL H σ)
    {w : Γ p → Fin n → ℤ} (hw : ∀ δ, PhiModuleTheory.T.DBs σ δ (w δ)) {S : Set ℤ} (hS : ∀ δ l, w δ l ∈ S) : PerfectRingCohomology.Wt H σ S := by
  intro γ i hi
  have hh := (hD.hb n σ γ (w γ) (hw γ)).has hr
  rw [← hh i] at hi
  obtain ⟨l, -, rfl⟩ := Multiset.mem_map.1 (Multiset.count_ne_zero.1 hi)
  exact hS γ l

theorem sum_bd {N : ℕ} {lo hi : ℤ} (w : Fin N → ℤ) (h : ∀ l, lo ≤ w l ∧ w l ≤ hi) :
    ∑ l, w l ∈ Set.Icc ((N : ℤ) * lo) (N * hi) := by
  constructor
  · have := Finset.sum_le_sum fun l (_ : l ∈ Finset.univ) => (h l).1
    simpa using this
  · have := Finset.sum_le_sum fun l (_ : l ∈ Finset.univ) => (h l).2
    simpa using this

theorem kilC_coefD_iff_linear_relation (hL : EichlerShimuraIwahori.Laws p) {H : Subgroup (Γ p)} {f : ℕ} (hH : IsOpen (H : Set (Γ p))) (hf : EichlerShimuraIwahori.ResidueFieldDegreeDivides H f)
    {χ : LRep p 1} {d : Qp p} (hF : EichlerShimuraIwahori.HasFrobeniusMatrix H χ f (Matrix.scalar (Fin 1) d)) (N : ℕ) (c0 : Qp p) (v : ℕ → Qp p) :
    EichlerShimuraIwahori.ScalarFrobeniusSumKills H χ f 2 (DeterminantRelationCoefficients.coefD N c0 v) ↔ c0 * v 0 + v N * d = 0 := by
  rw [hL.poly, hL.iff 1 H χ f _ _ hH hf hF]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, DeterminantRelationCoefficients.coefD, if_true, one_ne_zero, if_false,
    map_add, aeval_monomial, pow_zero, pow_one, mul_one]
  constructor
  · intro h
    have := congrFun (congrFun h 0) 0
    simpa [Matrix.scalar_apply, Matrix.algebraMap_eq_diagonal, mul_comm] using this
  · intro h
    ext i j
    fin_cases i; fin_cases j
    simpa [Matrix.scalar_apply, Matrix.algebraMap_eq_diagonal, mul_comm] using h

end DeterminantWeightBound
end PeriodModule
end
end
section

open scoped Matrix Classical
open PadicHodge

set_option linter.unusedVariables false
noncomputable section
namespace PeriodModule
namespace GroupRingRelationBound
variable {p : ℕ} [Fact p.Prime]

theorem relations_as_finset_sums {H : Subgroup (Γ p)} {N : ℕ} {ρ : LRep p N} {a : ℕ → Qp p} {Φ : LRep p N → (ℕ → Qp p) → Prop}
    (h : Classicality.IsRelationLimit H ρ a Φ) (m : ℕ) : ∃ (J : Type) (_ : Fintype J) (σ : J → LRep p N) (b : J → ℕ → Qp p),
      (∀ j, Φ (σ j) (b j)) ∧ ∀ (S : Finset (Γ p × (ℕ →₀ ℕ))) (y : Γ p × (ℕ →₀ ℕ) → Qp p),
      (∀ z ∈ S, z.1 ∈ H ∧ ‖y z‖ ≤ 1) →
      ((∀ j, ∑ z ∈ S, (y z * Classicality.monomialValue₃ (b j) z.2) • (σ j z.1).val = 0) →
        ∀ s t, ‖(∑ z ∈ S, (y z * Classicality.monomialValue₃ a z.2) • (ρ z.1).val) s t‖ ≤ ‖(p : Qp p)‖ ^ m) ∧
      ((∀ j, ∑ z ∈ S, y z * Classicality.monomialValue₃ (b j) z.2 * (σ j z.1).val.det = 0) →
        ‖∑ z ∈ S, y z * Classicality.monomialValue₃ a z.2 * (ρ z.1).val.det‖ ≤ ‖(p : Qp p)‖ ^ m) := by
  obtain ⟨J, hJ, σ, b, hΦ, hr⟩ := h m
  refine ⟨J, hJ, σ, b, hΦ, fun S y hS => ?_⟩
  let c : Γ p × (ℕ →₀ ℕ) →₀ Qp p := Finsupp.onFinset S (fun z => if z ∈ S then y z else 0)
    (fun z hz => by by_contra h'; simp [h'] at hz)
  have key : ∀ {M : Type} [AddCommMonoid M] (F : Γ p × (ℕ →₀ ℕ) → Qp p → M), (∀ z, F z 0 = 0) →
      c.sum F = ∑ z ∈ S, F z (y z) := by
    intro M _ F hF
    rw [Finsupp.onFinset_sum _ hF]
    exact Finset.sum_congr rfl fun z hz => by simp [hz]
  have hc : ∀ z ∈ c.support, z.1 ∈ H ∧ ‖c z‖ ≤ 1 := by
    intro z hz
    have hz' : z ∈ S := Finsupp.support_onFinset_subset hz
    simpa [c, hz'] using hS z hz'
  obtain ⟨h1, h2⟩ := hr c hc
  refine ⟨fun e => ?_, fun e => ?_⟩
  · have := h1 (fun j => by rw [key _ (fun z => by simp)]; exact e j)
    rwa [key _ (fun z => by simp)] at this
  · have := h2 (fun j => by rw [key _ (fun z => by simp)]; exact e j)
    rwa [key _ (fun z => by simp)] at this

theorem sameEmbedding_quotient_out (H : Subgroup (Γ p)) (δ : Γ p) :
    Classicality.SameFixedFieldEmbedding H δ (Quotient.out (QuotientGroup.mk δ : Γ p ⧸ H)) := by
  intro a ha
  have hm : δ⁻¹ * Quotient.out (QuotientGroup.mk δ : Γ p ⧸ H) ∈ H :=
    QuotientGroup.eq.1 (QuotientGroup.out_eq' _).symm
  have e : Quotient.out (QuotientGroup.mk δ : Γ p ⧸ H) = δ * (δ⁻¹ * Quotient.out (QuotientGroup.mk δ : Γ p ⧸ H)) := by
    group
  rw [e, AlgEquiv.mul_apply, ha _ hm]

theorem wBound {H : Subgroup (Γ p)} (hH : IsOpen (H : Set (Γ p))) {N : ℕ} (W : Γ p → Fin N → ℤ)
    (hW : ∀ δ δ', Classicality.SameFixedFieldEmbedding H δ δ' → W δ = W δ') : ∃ lo hi : ℤ, lo ≤ hi ∧ ∀ δ l, lo ≤ W δ l ∧ W δ l ≤ hi := by
  have := H.quotient_finite_of_isOpen hH
  let F : (Γ p ⧸ H) × Fin N → ℤ := fun q => W (Quotient.out q.1) q.2
  have hf : (Set.range F).Finite := Set.finite_range F
  obtain ⟨lo, hlo⟩ := hf.bddBelow
  obtain ⟨hi, hhi⟩ := hf.bddAbove
  have e : ∀ δ l, W δ l = F (QuotientGroup.mk δ, l) := fun δ l => by
    simp only [F]; rw [hW _ _ (sameEmbedding_quotient_out H δ)]
  refine ⟨lo, max lo hi, le_max_left _ _, fun δ l => ⟨?_, ?_⟩⟩
  · rw [e]; exact hlo ⟨_, rfl⟩
  · rw [e]; exact (hhi ⟨_, rfl⟩).trans (le_max_right _ _)

end GroupRingRelationBound
end PeriodModule
end
end
section

open scoped Matrix Classical
open PadicHodge

set_option linter.unusedVariables false
noncomputable section
namespace PeriodModule
namespace WeightCountPermutation
variable {p : ℕ} [Fact p.Prime]

section
variable {β : Type} [DecidableEq β] {N : ℕ} (W : Fin N → β) (M : Multiset β)

theorem count_sum (hW : Function.Injective W) (hM : ∀ x ∈ M, x ∈ Finset.univ.image W) :
    ∑ l, M.count (W l) = M.card := by
  rw [← Multiset.toFinset_sum_count_eq, ← Finset.sum_image (f := fun x => M.count x) (fun a _ b _ h => hW h)]
  refine (Finset.sum_subset (fun x hx => hM x (Multiset.mem_toFinset.1 hx)) fun x _ hx => ?_).symm
  exact Multiset.count_eq_zero.2 fun h => hx (Multiset.mem_toFinset.2 h)

theorem eq_of_count (hW : Function.Injective W) (hM : ∀ x ∈ M, x ∈ Finset.univ.image W)
    (h1 : ∀ l, M.count (W l) = 1) : M = Finset.univ.val.map W := by
  ext x
  by_cases hx : ∃ l, W l = x
  · obtain ⟨l, rfl⟩ := hx
    rw [h1, Multiset.count_map_eq_count' W _ hW, Multiset.count_eq_one_of_mem Finset.univ.nodup (Finset.mem_univ l)]
  · simp only [not_exists] at hx
    rw [Multiset.count_eq_zero.2 fun h => ?_, Multiset.count_eq_zero.2 fun h => ?_]
    · obtain ⟨l, -, e⟩ := Multiset.mem_map.1 h; exact hx l e
    · obtain ⟨l, -, e⟩ := Finset.mem_image.1 (hM x h); exact hx l e
end

theorem sum_count {N : ℕ} (W : Fin N → ℤ) (M : Multiset ℤ) (hW : Function.Injective W)
    (hM : ∀ x ∈ M, x ∈ Finset.univ.image W) : M.sum = ∑ l, (M.count (W l) : ℤ) * W l := by
  rw [Finset.sum_multiset_count, ← Finset.sum_image (f := fun x => (M.count x : ℤ) * x) (fun a _ b _ h => hW h)]
  simp only [nsmul_eq_mul]
  refine Finset.sum_subset (fun x hx => hM x (Multiset.mem_toFinset.1 hx)) fun x _ hx => ?_
  rw [Multiset.count_eq_zero.2 fun h => hx (Multiset.mem_toFinset.2 h)]; simp

theorem prod_count {N : ℕ} (α : Fin N → Qp p) (M : Multiset (Qp p)) (hα : Function.Injective α)
    (hM : ∀ x ∈ M, x ∈ Finset.univ.image α) : M.prod = ∏ l, α l ^ M.count (α l) := by
  rw [Finset.prod_multiset_count, ← Finset.prod_image (f := fun x => x ^ M.count x) (fun a _ b _ h => hα h)]
  refine Finset.prod_subset (fun x hx => hM x (Multiset.mem_toFinset.1 hx)) fun x _ hx => ?_
  rw [Multiset.count_eq_zero.2 fun h => hx (Multiset.mem_toFinset.2 h)]; simp

theorem perm_of {n : ℕ} (w v : Fin n → ℤ) (hv : Function.Injective v)
    (h : Finset.univ.val.map w = Finset.univ.val.map v) : ∃ π : Fin n ≃ Fin n, w ∘ π = v := by
  have ex : ∀ l, ∃ l', w l' = v l := fun l => by
    have : v l ∈ Finset.univ.val.map w := h ▸ Multiset.mem_map_of_mem v (Finset.mem_univ l)
    obtain ⟨l', -, e⟩ := Multiset.mem_map.1 this
    exact ⟨l', e⟩
  choose f hf using ex
  have inj : Function.Injective f := fun a b e => hv (by rw [← hf a, ← hf b, e])
  exact ⟨Equiv.ofBijective f (Finite.injective_iff_bijective.1 inj), funext hf⟩

theorem mul_sub_perm {R : Type} [CommRing R] {n : ℕ} (X Y : Matrix (Fin n) (Fin n) R) (π : Fin n ≃ Fin n) :
    X * Y.submatrix (Equiv.refl _) π = (X * Y).submatrix (Equiv.refl _) π := by
  ext i j; simp [Matrix.mul_apply]

theorem deRhamBasis_comp_equiv {n : ℕ} {ρ : LRep p n} {δ : Γ p} {w : Fin n → ℤ} (π : Fin n ≃ Fin n) (h : PhiModuleTheory.T.DBs ρ δ w) :
    PhiModuleTheory.T.DBs ρ δ (w ∘ π) := by
  obtain ⟨U, M, hU, hM⟩ := h
  refine ⟨U, ⟨M.val.submatrix (Equiv.refl _) π, M⁻¹.val.submatrix π (Equiv.refl _), ?_, ?_⟩, hU, fun g hg => ?_⟩
  · rw [Matrix.submatrix_mul_equiv, Units.mul_inv]; simp
  · rw [Matrix.submatrix_mul_equiv, Units.inv_mul, Matrix.submatrix_one_equiv]
  · change (ρ g).val.map (fun x => G.fD p (δ⁻¹ x)) * (M.val.submatrix (Equiv.refl _) π).map (σDp g) *
      Matrix.diagonal ((fun l => G.fD p ((epsL g ^ w l : (Qp p)ˣ) : Qp p)) ∘ π) = M.val.submatrix (Equiv.refl _) π
    rw [← Matrix.submatrix_map, ← Matrix.submatrix_diagonal_equiv, mul_assoc, Matrix.submatrix_mul_equiv,
      mul_sub_perm, ← mul_assoc, hM g hg]

end WeightCountPermutation
end PeriodModule
end
end
section

open PadicHodge

namespace PeriodModule
namespace UniformizerPowerApproximation
noncomputable section
variable {p : ℕ} [Fact p.Prime]

theorem unifQ (E : PadicCoeffField p) [FiniteDimensional ℚ_[p] E] : ∃ ϖ : Qp p, ϖ ∈ E ∧ ϖ ≠ 0 ∧ ‖ϖ‖ < 1 ∧
    ∀ x ∈ E, ‖x‖ < 1 → ∃ y ∈ E, ‖y‖ ≤ 1 ∧ x = ϖ * y := by
  obtain ⟨ϖ, h0, h1, h2⟩ := LocalLiftingRing.unif (l := p) (E := E) inferInstance
  refine ⟨(ϖ : Qp p), (Subring.mem_inf.1 ϖ.2).1, h0, h1, fun x hx hn => ?_⟩
  have hm : x ∈ LocalLiftingRing.OE E := Subring.mem_inf.2 ⟨hx, AutomorphyLiftingStatement.mem_padicClosureIntegers_iff_norm_le_one₂.2 hn.le⟩
  obtain ⟨c, hc⟩ := h2 ⟨x, hm⟩ hn
  refine ⟨(c : Qp p), (Subring.mem_inf.1 c.2).1, AutomorphyLiftingStatement.mem_padicClosureIntegers_iff_norm_le_one₂.1 (Subring.mem_inf.1 c.2).2, ?_⟩
  have := congrArg (fun z : LocalLiftingRing.OE E => (z : Qp p)) hc
  simpa using this

theorem int_pow {E : PadicCoeffField p} {ϖ : Qp p} (hϖ : ϖ ≠ 0)
    (hd : ∀ x ∈ E, ‖x‖ < 1 → ∃ y ∈ E, ‖y‖ ≤ 1 ∧ x = ϖ * y) :
    ∀ n : ℕ, ∀ x ∈ E, ‖x‖ ≤ 1 → ‖ϖ‖ ^ n < ‖x‖ → ∃ m : ℕ, ‖x‖ = ‖ϖ‖ ^ m := by
  intro n
  induction n with
  | zero => intro x _ h1 h2; rw [pow_zero] at h2; exact absurd h1 (not_le.2 h2)
  | succ n ih =>
    intro x hx h1 h2
    rcases h1.lt_or_eq with h3 | h3
    · obtain ⟨y, hy, hy1, rfl⟩ := hd x hx h3
      have hn : 0 < ‖ϖ‖ := norm_pos_iff.2 hϖ
      rw [norm_mul, pow_succ, mul_comm] at h2
      obtain ⟨m, hm⟩ := ih y hy hy1 (lt_of_mul_lt_mul_left h2 hn.le)
      exact ⟨m + 1, by rw [norm_mul, hm, pow_succ, mul_comm]⟩
    · exact ⟨0, by rw [h3, pow_zero]⟩

theorem exists_norm_eq_uniformiser_zpow {E : PadicCoeffField p} {ϖ : Qp p} (hϖ : ϖ ≠ 0) (h1 : ‖ϖ‖ < 1)
    (hd : ∀ x ∈ E, ‖x‖ < 1 → ∃ y ∈ E, ‖y‖ ≤ 1 ∧ x = ϖ * y) {x : Qp p} (hx : x ∈ E) (h0 : x ≠ 0) :
    ∃ k : ℤ, ‖x‖ = ‖ϖ‖ ^ k := by
  have hI : ∀ y ∈ E, y ≠ 0 → ‖y‖ ≤ 1 → ∃ m : ℕ, ‖y‖ = ‖ϖ‖ ^ m := fun y hy hy0 hy1 => by
    obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one (norm_pos_iff.2 hy0) h1
    exact int_pow hϖ hd n y hy hy1 hn
  rcases le_or_gt ‖x‖ 1 with hx1 | hx1
  · obtain ⟨m, hm⟩ := hI x hx h0 hx1
    exact ⟨m, by rw [hm, zpow_natCast]⟩
  · have hi : x⁻¹ ∈ E := inv_mem hx
    obtain ⟨m, hm⟩ := hI x⁻¹ hi (inv_ne_zero h0) (by rw [norm_inv]; exact (inv_lt_one_of_one_lt₀ hx1).le)
    refine ⟨-(m : ℤ), ?_⟩
    rw [norm_inv] at hm
    rw [zpow_neg, zpow_natCast, ← hm, inv_inv]

theorem exists_norm_pow_eq_norm_p_zpow {A : Qp p} (hA : A ≠ 0) : ∃ (e : ℕ) (a : ℤ), 0 < e ∧ ‖A‖ ^ e = ‖(p : Qp p)‖ ^ a := by
  have := IntermediateField.adjoin.finiteDimensional (K := ℚ_[p]) (Algebra.IsIntegral.isIntegral A)
  obtain ⟨ϖ, -, h0, h1, hd⟩ := unifQ (IntermediateField.adjoin ℚ_[p] {A})
  obtain ⟨k, hk⟩ := exists_norm_eq_uniformiser_zpow h0 h1 hd (IntermediateField.mem_adjoin_simple_self ℚ_[p] A) hA
  have hp0 : (p : Qp p) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  obtain ⟨e, he⟩ := exists_norm_eq_uniformiser_zpow h0 h1 hd (IntermediateField.natCast_mem _ p) hp0
  have hn : 0 < ‖ϖ‖ := norm_pos_iff.2 h0
  have e0 : 0 < e := by
    by_contra hc
    have : ‖(p : Qp p)‖ ≥ 1 := by
      rw [he]; exact one_le_zpow_of_nonpos₀ hn h1.le (not_lt.1 hc)
    exact absurd PrincipalUnitRoots.norm_p_lt_one₃ (not_lt.2 this)
  refine ⟨e.toNat, k, by omega, ?_⟩
  rw [hk, he, ← zpow_natCast, ← zpow_mul, ← zpow_mul, Int.toNat_of_nonneg e0.le, mul_comm]

theorem le_sum {ι : Type} [DecidableEq ι] (s : Finset ι) (v : ι → Qp p)
    (h : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → v i ≠ 0 → ‖v i‖ ≠ ‖v j‖) : ∀ i ∈ s, ‖v i‖ ≤ ‖∑ k ∈ s, v k‖ := by
  induction s using Finset.induction_on with
  | empty => intro i hi; simp at hi
  | insert a s ha ih =>
    have ih' := ih fun i hi j hj hij => h i (Finset.mem_insert_of_mem hi) j (Finset.mem_insert_of_mem hj) hij
    rw [Finset.sum_insert ha]
    by_cases hv : v a = 0
    · rw [hv, zero_add]
      intro i hi
      rcases Finset.mem_insert.1 hi with rfl | hi
      · rw [hv, norm_zero]; exact norm_nonneg _
      · exact ih' i hi
    have hne : ‖v a‖ ≠ ‖∑ k ∈ s, v k‖ := by
      intro he
      rcases s.eq_empty_or_nonempty with hs | hs
      · rw [hs, Finset.sum_empty, norm_zero] at he; exact hv (norm_eq_zero.1 he)
      obtain ⟨j, hj, hj'⟩ := IsUltrametricDist.exists_norm_finsetSum_le_of_nonempty hs v
      have := le_antisymm hj' (ih' j hj)
      exact h a (Finset.mem_insert_self a s) j (Finset.mem_insert_of_mem hj) (fun e => ha (e ▸ hj)) hv
        (he.trans this)
    rw [IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm hne]
    intro i hi
    rcases Finset.mem_insert.1 hi with rfl | hi
    · exact le_max_left _ _
    · exact (ih' i hi).trans (le_max_right _ _)

theorem pow_near {a b : Qp p} (ha : ‖a‖ ≤ 1) (hb : ‖b‖ ≤ 1) (h : ‖a - b‖ < 1) (n : ℕ) : ‖a ^ n - b ^ n‖ < 1 := by
  rw [← Commute.geom_sum₂_mul (Commute.all a b) n, norm_mul]
  have : ‖∑ i ∈ Finset.range n, a ^ i * b ^ (n - 1 - i)‖ ≤ 1 :=
    IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg zero_le_one fun i _ => by
      rw [norm_mul, norm_pow, norm_pow]
      exact mul_le_one₀ (pow_le_one₀ (norm_nonneg _) ha) (by positivity) (pow_le_one₀ (norm_nonneg _) hb)
  calc _ ≤ 1 * ‖a - b‖ := mul_le_mul_of_nonneg_right this (norm_nonneg _)
    _ < 1 := by rw [one_mul]; exact h

end
end UniformizerPowerApproximation
end PeriodModule
end
section

open scoped TensorProduct Matrix
open PadicHodge

namespace PeriodModule
namespace CharacterPeriodGaloisAction
noncomputable section
variable {p : ℕ} [Fact p.Prime]

def gB (τ : Γ p) : EichlerShimuraIwahori.BQ p →+* EichlerShimuraIwahori.BQ p :=
  (Algebra.TensorProduct.map (τ.toAlgHom.restrictScalars ℤ_[p]) (AlgHom.id ℤ_[p] (Bcris p))).toRingHom

theorem gB_tmul_eq_galois_tmul (τ : Γ p) (a : Qp p) (b : Bcris p) : gB τ (a ⊗ₜ b) = τ a ⊗ₜ b := by
  simp [gB, Algebra.TensorProduct.map_tmul]

theorem gB_algebraMap (τ : Γ p) (a : Qp p) : gB τ (algebraMap (Qp p) (EichlerShimuraIwahori.BQ p) a) = algebraMap (Qp p) (EichlerShimuraIwahori.BQ p) (τ a) := by
  rw [Algebra.TensorProduct.algebraMap_apply, Algebra.TensorProduct.algebraMap_apply]
  simp [gB_tmul_eq_galois_tmul]

theorem gB_tmap_comm (τ : Γ p) (u : Bcris p →ₐ[ℤ_[p]] Bcris p) (x : EichlerShimuraIwahori.BQ p) : gB τ (algClosureTensorMap u x) = algClosureTensorMap u (gB τ x) := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | tmul a b => simp [algClosureTensorMap, gB_tmul_eq_galois_tmul, Algebra.TensorProduct.map_tmul]
  | add x y hx hy => rw [map_add, map_add, hx, hy, map_add, map_add]

theorem gB_cmap_comm (τ : Γ p) (u : Bcris p →ₐ[ℤ_[p]] Bcris p) (x : EichlerShimuraIwahori.BQ p) :
    gB τ (coeffTensorMap (Qp p) u x) = coeffTensorMap (Qp p) u (gB τ x) := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | tmul a b => simp [coeffTensorMap, gB_tmul_eq_galois_tmul, Algebra.TensorProduct.map_tmul]
  | add x y hx hy => rw [map_add, map_add, hx, hy, map_add, map_add]

end
end CharacterPeriodGaloisAction
end PeriodModule

namespace PeriodModule
namespace CharacterPeriodGaloisAction
noncomputable section
variable {p : ℕ} [Fact p.Prime]

theorem act_map_galois_comm (τ : Γ p) {n : ℕ} (ρ : LRep p n) (g : Γ p) (hτ : ∀ i j, τ ((ρ g).val i j) = (ρ g).val i j)
    (W : Matrix (Fin n) (Fin n) (EichlerShimuraIwahori.BQ p)) :
    act σB ρ g (W.map (gB τ)) = (act σB ρ g W).map (gB τ) := by
  ext i j
  simp only [act, Matrix.mul_apply, Matrix.map_apply, map_sum, map_mul, gB_algebraMap, gB_tmap_comm, hτ]

theorem frobenius_iterate_galoisAction (τ : Γ p) (f : ℕ) (x : EichlerShimuraIwahori.BQ p) :
    (coeffTensorMap (Qp p) (φB (p := p)))^[f] (gB τ x) = gB τ ((coeffTensorMap (Qp p) (φB (p := p)))^[f] x) := by
  induction f generalizing x with
  | zero => rfl
  | succ f ih => rw [Function.iterate_succ_apply, Function.iterate_succ_apply, ← gB_cmap_comm, ih]

theorem frobeniusMatrix_map_galois (τ : Γ p) {n : ℕ} {H : Subgroup (Γ p)} {ρ : LRep p n} {f : ℕ} {A : Matrix (Fin n) (Fin n) (Qp p)}
    (hτ : ∀ g ∈ H, ∀ i j, τ ((ρ g).val i j) = (ρ g).val i j) (h : EichlerShimuraIwahori.HasFrobeniusMatrix H ρ f A) : EichlerShimuraIwahori.HasFrobeniusMatrix H ρ f (A.map τ) := by
  obtain ⟨W, hW, hφ⟩ := h
  refine ⟨Matrix.GeneralLinearGroup.map (gB τ) W, fun g hg => ?_, ?_⟩
  · change act σB ρ g (W.val.map (gB τ)) = W.val.map (gB τ)
    rw [act_map_galois_comm τ ρ g (hτ g hg), hW g hg]
  · change (W.val.map (gB τ)).map _ = W.val.map (gB τ) * _
    have e := congrArg (fun M => M.map (gB τ)) hφ
    ext i j
    have e2 := congrFun (congrFun e i) j
    simp only [Matrix.map_apply, Matrix.mul_apply, map_sum, map_mul, gB_algebraMap] at e2 ⊢
    rw [frobenius_iterate_galoisAction, e2]

end
end CharacterPeriodGaloisAction
end PeriodModule

namespace PeriodModule
namespace CharacterPeriodGaloisAction
noncomputable section
variable {p : ℕ} [Fact p.Prime]

theorem gl_one_entry_ne_zero (X : GL (Fin 1) (Qp p)) : X.val 0 0 ≠ 0 := by
  intro h0
  have hd : IsUnit (X.val.det) := by rw [← Matrix.GeneralLinearGroup.val_det_apply]; exact Units.isUnit _
  rw [Matrix.det_fin_one, h0] at hd
  exact not_isUnit_zero hd

theorem frobenius_eigenvalue_mem_field (hL : EichlerShimuraIwahori.Laws p) {E : PadicCoeffField p} {H : Subgroup (Γ p)} (hH : IsOpen (H : Set (Γ p))) {f : ℕ}
    (hf : EichlerShimuraIwahori.ResidueFieldDegreeDivides H f) {ψ : Γ p → (OE E)ˣ} {x : Qp p} (hx : EichlerShimuraIwahori.HasFrobeniusMatrix H (chL ψ) f (Matrix.scalar (Fin 1) x)) : x ∈ E := by
  have : IsGalois ℚ_[p] (Qp p) := IsAlgClosure.isGalois _ _
  rw [← InfiniteGalois.fixedField_fixingSubgroup E, IntermediateField.mem_fixedField_iff]
  intro τ hτ
  have hfix : ∀ y ∈ E, τ y = y := fun y hy => (IntermediateField.mem_fixingSubgroup_iff E τ).1 hτ y hy
  have h2 := frobeniusMatrix_map_galois τ (fun g _ i j => by
    rw [CharacterGroupOperations.charRep_val, Subsingleton.elim i j, Matrix.diagonal_apply_eq]
    exact hfix _ (ψ g : OE E).2.1) hx
  obtain ⟨X, hX⟩ := hL.uniq 1 H _ f _ _ hH hf hx h2
  have e := congrFun (congrFun hX 0) 0
  simp only [Matrix.mul_apply, Fin.sum_univ_one, Matrix.map_apply, Matrix.scalar_apply,
    Matrix.diagonal_apply_eq] at e
  exact (mul_right_cancel₀ (gl_one_entry_ne_zero X) (e.trans (mul_comm _ _)))

end
end CharacterPeriodGaloisAction
end PeriodModule
end
section

open scoped NumberField Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement WeilDeligneTheory WeilDeligneTheory.F ClassFieldsTheory ClassFieldsTheory.LT PadicHodge Filter Topology
set_option linter.unusedSectionVars false

namespace PeriodModule
namespace CrystallineCharacterOverBase
noncomputable section
variable {l : ℕ} [Fact l.Prime]

theorem exists_char_deRham_weight_over_base (hD : PhiModuleTheory.T.DeRhamBasisLaws l) (E : PadicCoeffField l) [FiniteDimensional ℚ_[l] E] (H : Subgroup (Γ l))
    (hH : IsOpen (H : Set (Γ l))) (hB : Big H E) : ∃ M : ℕ, 0 < M ∧ ∀ δ₀ : Γ l, ∃ ψ : Γ l → (PadicHodge.OE E)ˣ,
    Crys H (chL ψ) ∧ Rp H (fun h => Matrix.diagonal fun _ : Fin 1 => ((ψ h : (PadicHodge.OE E)ˣ) : PadicHodge.OE E)) ∧
    (∀ h ∈ H, (l : PadicHodge.OE E) ^ 2 ∣ ((ψ h : (PadicHodge.OE E)ˣ) : PadicHodge.OE E) - 1) ∧
    ∀ δ, PhiModuleTheory.T.DBs (chL ψ) δ ![if (∀ a : Qp l, (∀ h ∈ H, h a = a) → δ a = δ₀ a) then (M : ℤ) else 0] := by
  obtain ⟨x, j, e, h, rfl⟩ := OpenSubgroupDecompositionGroup.setup H hH
  obtain ⟨π, ψ, f, w, c, rc, -, -, w2⟩ := LocalCoefficients.Gal.lt_char h
  have rc' := OpenSubgroupDecompositionGroup.lubinTate_eq_reciprocity_on_inertia rc
  have o := ClassFieldsTheory.LA.opH h
  obtain ⟨n, npos, hn⟩ := CrystallineCharacterPower.expo o c (pow_pos (norm_p_padicComplex_pos (p := l)) 2)
  refine ⟨n, npos, fun δ₀ => ⟨(CrystallineCharacterPower.chi h c hB δ₀)⁻¹ ^ n, ?_, ?_, ?_, fun δ => ?_⟩⟩
  · exact IntegralUnitCharacter.crys_pow _ o _
      ⟨CharacterGroupOperations.isRepL_inv _ _ (CrystallineCharacterPower.chi_rep h c hB δ₀), CrystallineCharacterPower.chi_adm h c hB δ₀ w w2⟩ n
  · refine IntegralUnitCharacter.isContinuousRep_of_continuous_char _ o _ (by simp [CrystallineCharacterPower.chi_one h c hB δ₀]) (fun a ha b hb => by
      simp only [Pi.pow_apply, Pi.inv_apply, CrystallineCharacterPower.chi_mul h c hB δ₀ ha hb, mul_inv, mul_pow]) fun k => ?_
    obtain ⟨U, uo, hu⟩ := CrystallineCharacterPower.near o c (pow_pos (norm_p_padicComplex_pos (p := l)) k)
    refine ⟨U, uo, fun g hg gH => ?_⟩
    have y1 := (CrystallineCharacterPower.chi_hf h c hB δ₀ g gH).2
    rw [PrescribedWeightCharacter.character_inv_pow_val h c hB δ₀ n gH]
    refine (IntegralUnitCharacter.nrm_pow (by rw [norm_inv, y1, inv_one]) n).trans ?_
    rw [IntegralUnitCharacter.nrm_inv y1, PrescribedWeightCharacter.gal_sub]
    exact (hu g hg).2.le
  · intro g gH
    have y1 := (CrystallineCharacterPower.chi_hf h c hB δ₀ g gH).2
    refine (p_pow_dvd_integers_iff_norm_le E 2 _).2 ?_
    push_cast
    rw [PrescribedWeightCharacter.character_inv_pow_val h c hB δ₀ n gH, inv_pow, IntegralUnitCharacter.nrm_inv (by rw [norm_pow, y1, one_pow]), ← map_pow, PrescribedWeightCharacter.gal_sub]
    exact (hn g gH).le
  · have := IntegralUnitCharacter.deRhamBasis_char_pow _ δ _ (CharacterGroupOperations.deRhamBasis_char_inv _ δ _ (CrystallineCharacterPower.dbs_chi_weight_ite h c hB hD δ₀ w w2 rc' δ)) n
    convert this using 3
    by_cases k : ∀ u, (δ⁻¹ * δ₀) (e u) = e u
    · rw [if_pos ((PrescribedWeightCharacter.cond_iff h δ₀ δ).2 k), if_pos k]; ring
    · rw [if_neg (fun a => k ((PrescribedWeightCharacter.cond_iff h δ₀ δ).1 a)), if_neg k]; ring


end
end CrystallineCharacterOverBase
end PeriodModule
end
section

open scoped NumberField Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement WeilDeligneTheory WeilDeligneTheory.F ClassFieldsTheory ClassFieldsTheory.LT PadicHodge Filter Topology
set_option linter.unusedSectionVars false

namespace PeriodModule
namespace SingleWeightCrystallineCharacter
noncomputable section
variable {l : ℕ} [Fact l.Prime]

theorem exists_crystalline_char_weight_one (hD : PhiModuleTheory.T.DeRhamBasisLaws l) (E : PadicCoeffField l) [FiniteDimensional ℚ_[l] E] (H : Subgroup (Γ l))
    (hH : IsOpen (H : Set (Γ l))) (hB : Big H E) (δ₀ : Γ l) : ∃ ψ : Γ l → (PadicHodge.OE E)ˣ,
    Crys H (chL ψ) ∧ Rp H (fun h => Matrix.diagonal fun _ : Fin 1 => ((ψ h : (PadicHodge.OE E)ˣ) : PadicHodge.OE E)) ∧
    ∀ δ, PhiModuleTheory.T.DBs (chL ψ) δ ![if (∀ a : Qp l, (∀ h ∈ H, h a = a) → δ a = δ₀ a) then (1 : ℤ) else 0] := by
  obtain ⟨x, j, e, h, rfl⟩ := OpenSubgroupDecompositionGroup.setup H hH
  obtain ⟨π, ψ, f, w, c, rc, -, -, w2⟩ := LocalCoefficients.Gal.lt_char h
  have rc' := OpenSubgroupDecompositionGroup.lubinTate_eq_reciprocity_on_inertia rc
  have o := ClassFieldsTheory.LA.opH h
  refine ⟨(CrystallineCharacterPower.chi h c hB δ₀)⁻¹ ^ (1 : ℕ), ?_, ?_, fun δ => ?_⟩
  · exact IntegralUnitCharacter.crys_pow _ o _
      ⟨CharacterGroupOperations.isRepL_inv _ _ (CrystallineCharacterPower.chi_rep h c hB δ₀), CrystallineCharacterPower.chi_adm h c hB δ₀ w w2⟩ 1
  · refine IntegralUnitCharacter.isContinuousRep_of_continuous_char _ o _ (by simp [CrystallineCharacterPower.chi_one h c hB δ₀]) (fun a ha b hb => by
      simp only [Pi.pow_apply, Pi.inv_apply, CrystallineCharacterPower.chi_mul h c hB δ₀ ha hb, mul_inv, mul_pow]) fun k => ?_
    obtain ⟨U, uo, hu⟩ := CrystallineCharacterPower.near o c (pow_pos (norm_p_padicComplex_pos (p := l)) k)
    refine ⟨U, uo, fun g hg gH => ?_⟩
    have y1 := (CrystallineCharacterPower.chi_hf h c hB δ₀ g gH).2
    rw [PrescribedWeightCharacter.character_inv_pow_val h c hB δ₀ 1 gH]
    refine (IntegralUnitCharacter.nrm_pow (by rw [norm_inv, y1, inv_one]) 1).trans ?_
    rw [IntegralUnitCharacter.nrm_inv y1, PrescribedWeightCharacter.gal_sub]
    exact (hu g hg).2.le
  · have := IntegralUnitCharacter.deRhamBasis_char_pow _ δ _ (CharacterGroupOperations.deRhamBasis_char_inv _ δ _ (CrystallineCharacterPower.dbs_chi_weight_ite h c hB hD δ₀ w w2 rc' δ)) 1
    convert this using 3
    by_cases k : ∀ u, (δ⁻¹ * δ₀) (e u) = e u
    · rw [if_pos ((PrescribedWeightCharacter.cond_iff h δ₀ δ).2 k), if_pos k]; ring
    · rw [if_neg (fun a => k ((PrescribedWeightCharacter.cond_iff h δ₀ δ).1 a)), if_neg k]; ring

end
end SingleWeightCrystallineCharacter
end PeriodModule
end
section

open scoped Classical

namespace PeriodModule
namespace WeightPartialSums

theorem multiset_eq_of_add_eq_add {m m' : ℕ} (x y : Fin m → ℤ) (u v : Fin m' → ℤ) (hx : ∀ l l', x l < u l') (hy : ∀ l l', y l < v l')
    (h : Finset.univ.val.map x + Finset.univ.val.map u = Finset.univ.val.map y + Finset.univ.val.map v) :
    Finset.univ.val.map x = Finset.univ.val.map y := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp
  have hne : (Finset.univ : Finset (Fin m)).Nonempty := ⟨⟨0, hm⟩, Finset.mem_univ _⟩
  set a := Finset.univ.sup' hne x with ha_def
  have ha : ∀ l, x l ≤ a := fun l => Finset.le_sup' x (Finset.mem_univ l)
  obtain ⟨l₀, -, hl₀⟩ := Finset.exists_mem_eq_sup' hne x
  have hT : ∀ l', a < u l' := fun l' => by rw [ha_def, hl₀]; exact hx l₀ l'
  have key := congrArg (Multiset.filter (· ≤ a)) h
  rw [Multiset.filter_add, Multiset.filter_add] at key
  have e1 : Multiset.filter (· ≤ a) (Finset.univ.val.map x) = Finset.univ.val.map x :=
    Multiset.filter_eq_self.2 fun z hz => by
      obtain ⟨l, -, rfl⟩ := Multiset.mem_map.1 hz; exact ha l
  have e2 : Multiset.filter (· ≤ a) (Finset.univ.val.map u) = 0 :=
    Multiset.filter_eq_nil.2 fun z hz => by
      obtain ⟨l, -, rfl⟩ := Multiset.mem_map.1 hz; exact not_le.2 (hT l)
  rw [e1, e2, add_zero] at key
  have e3 : Multiset.filter (· ≤ a) (Finset.univ.val.map v) = 0 := by
    by_contra hc
    obtain ⟨z, hz⟩ := Multiset.exists_mem_of_ne_zero hc
    obtain ⟨hz1, hz2⟩ := Multiset.mem_filter.1 hz
    obtain ⟨l', -, rfl⟩ := Multiset.mem_map.1 hz1
    have e4 : Multiset.filter (· ≤ a) (Finset.univ.val.map y) = Finset.univ.val.map y :=
      Multiset.filter_eq_self.2 fun z hz => by
        obtain ⟨l, -, rfl⟩ := Multiset.mem_map.1 hz; exact le_trans (hy l l').le hz2
    have := congrArg Multiset.card key
    rw [e4, Multiset.card_add] at this
    simp only [Multiset.card_map, Finset.card_val, Finset.card_univ, Fintype.card_fin] at this
    have : 0 < Multiset.card (Multiset.filter (· ≤ a) (Finset.univ.val.map v)) :=
      Multiset.card_pos.2 hc
    omega
  rw [e3, add_zero] at key
  rw [key]
  refine Multiset.eq_of_le_of_card_le (Multiset.filter_le _ _) ?_
  have := congrArg Multiset.card key
  simp only [Multiset.card_map, Finset.card_val, Finset.card_univ, Fintype.card_fin] at this
  rw [← this]; simp

theorem sum_small (R I S : Finset ℤ) (hS : S ⊆ R) (hc : S.card = I.card)
    (hsm : ∀ z ∈ I, ∀ z' ∈ R, z' ∉ I → z < z') : ∑ z ∈ I, z ≤ ∑ z ∈ S, z := by
  rw [← Finset.sum_inter_add_sum_sdiff I S, ← Finset.sum_inter_add_sum_sdiff S I, Finset.inter_comm]
  have hcd : (S \ I).card = (I \ S).card := by
    have h1 := Finset.card_inter_add_card_sdiff I S
    have h2 := Finset.card_inter_add_card_sdiff S I
    rw [Finset.inter_comm] at h2
    omega
  rcases (I \ S).eq_empty_or_nonempty with he | hne
  · have h0 : S \ I = ∅ := by rw [← Finset.card_eq_zero, hcd, he, Finset.card_empty]
    rw [he, h0]
  set c := (I \ S).max' hne
  have hc1 : ∀ z ∈ I \ S, z ≤ c := fun z hz => Finset.le_max' _ z hz
  have hc2 : ∀ z ∈ S \ I, c ≤ z := fun z hz => by
    have hm := Finset.max'_mem _ hne
    rw [Finset.mem_sdiff] at hz hm
    exact (hsm c hm.1 z (hS hz.1) hz.2).le
  have s1 := Finset.sum_le_card_nsmul (I \ S) (fun z => z) c hc1
  have s2 := Finset.card_nsmul_le_sum (S \ I) (fun z => z) c hc2
  rw [hcd] at s2
  linarith

theorem sw_eq_sum_image_of_injective {m : ℕ} (v : Fin m → ℤ) (hv : Function.Injective v) (i : ℕ) :
    partialWeightSum v i = ∑ z ∈ (Finset.univ.filter fun l : Fin m => l.val < i).image v, z := by
  rw [Finset.sum_image (fun a _ b _ e => hv e), Finset.sum_filter]; rfl

theorem partialSum_le_of_strictMono {m : ℕ} {wt v : Fin m → ℤ} (hw : StrictMono wt)
    (hv : Finset.univ.val.map v = Finset.univ.val.map wt) (i : ℕ) : partialWeightSum wt i ≤ partialWeightSum v i := by
  have hnd : (Finset.univ.val.map v).Nodup := by
    rw [hv]; exact Multiset.Nodup.map hw.injective Finset.univ.nodup
  have vi : Function.Injective v := fun a b e =>
    Multiset.inj_on_of_nodup_map hnd a (Finset.mem_def.1 (Finset.mem_univ a)) b (Finset.mem_def.1 (Finset.mem_univ b)) e
  rw [sw_eq_sum_image_of_injective v vi, sw_eq_sum_image_of_injective wt hw.injective]
  refine sum_small (Finset.univ.image wt) _ _ ?_ ?_ ?_
  · intro z hz
    obtain ⟨l, -, rfl⟩ := Finset.mem_image.1 hz
    have : v l ∈ Finset.univ.val.map wt := hv ▸ Multiset.mem_map_of_mem v (Finset.mem_univ l)
    obtain ⟨t, -, ht⟩ := Multiset.mem_map.1 this
    exact Finset.mem_image.2 ⟨t, Finset.mem_univ _, ht⟩
  · rw [Finset.card_image_of_injective _ vi, Finset.card_image_of_injective _ hw.injective]
  · intro z hz z' hz' hn
    obtain ⟨t, ht, rfl⟩ := Finset.mem_image.1 hz
    obtain ⟨t', -, rfl⟩ := Finset.mem_image.1 hz'
    have h1 : t.val < i := (Finset.mem_filter.1 ht).2
    have h2 : ¬ t'.val < i := fun h =>
      hn (Finset.mem_image.2 ⟨t', Finset.mem_filter.2 ⟨Finset.mem_univ _, h⟩, rfl⟩)
    exact hw (show t < t' from Fin.lt_def.2 (by omega))

theorem partialSum_succ₂ {m : ℕ} (v : Fin m → ℤ) (l : Fin m) : partialWeightSum v (l.val + 1) = partialWeightSum v l.val + v l := by
  unfold partialWeightSum
  rw [← sub_eq_iff_eq_add', ← Finset.sum_sub_distrib]
  rw [Finset.sum_eq_single l]
  · simp
  · intro b _ hb
    have : b.val ≠ l.val := fun h => hb (Fin.ext h)
    split_ifs <;> first | (exfalso; omega) | simp
  · simp

theorem partialSum_zero₂ {m : ℕ} (v : Fin m → ℤ) : partialWeightSum v 0 = 0 := by simp [partialWeightSum]

theorem eq_of_partialSum_le {m : ℕ} {wt v : Fin m → ℤ} (hw : StrictMono wt)
    (hv : Finset.univ.val.map v = Finset.univ.val.map wt)
    (h : ∀ i, 1 ≤ i → i ≤ m → partialWeightSum v i ≤ partialWeightSum wt i) : v = wt := by
  have e : ∀ i, i ≤ m → partialWeightSum v i = partialWeightSum wt i := fun i hi => by
    rcases Nat.eq_zero_or_pos i with rfl | hp
    · rw [partialSum_zero₂, partialSum_zero₂]
    · exact le_antisymm (h i hp hi) (partialSum_le_of_strictMono hw hv i)
  funext l
  have a := partialSum_succ₂ v l
  have b := partialSum_succ₂ wt l
  rw [e _ (Nat.succ_le_of_lt l.isLt), e _ l.isLt.le] at a
  linarith

end WeightPartialSums
end PeriodModule
end
section

open scoped TensorProduct Matrix
open PadicHodge

namespace PeriodModule
namespace PeriodIntertwinerTransport
noncomputable section
variable {p : ℕ} [Fact p.Prime] {A : Type} [CommRing A] [Algebra ℤ_[p] A]

theorem frobenius_scalar (a : A) : BreuilKisin.fB (p := p) A (BreuilKisin.aB A a) = BreuilKisin.aB A a := by
  simp [BreuilKisin.aB, BreuilKisin.fB, Mor.morphism_map_toBmax, Mor.morphism_map_coeff, mφ]

theorem galoisAction_scalar (h : Γ p) (a : A) : BreuilKisin.gB (p := p) A h (BreuilKisin.aB A a) = BreuilKisin.aB A a := by
  simp [BreuilKisin.aB, BreuilKisin.gB, Mor.morphism_map_toBmax, Mor.morphism_map_coeff, mσ]

theorem iota_aB (a : A) (b : BmaxPlusWithCoefficients p A) : iota p A (BreuilKisin.aB A a * b) = coeffAinfToBdRPlus p A (aR p A a) * iota p A b := by
  unfold iota
  split_ifs with h
  · rw [map_mul]
    congr 1
    exact h.choose_spec.1 _
  · simp

theorem iota_lin {ι : Type} [Fintype ι] (a : ι → A) (b : ι → BmaxPlusWithCoefficients p A) :
    iota p A (∑ j, BreuilKisin.aB A (a j) * b j) = ∑ j, coeffAinfToBdRPlus p A (aR p A (a j)) * iota p A (b j) := by
  unfold iota
  split_ifs with h
  · rw [map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_mul]
    congr 1
    exact h.choose_spec.1 _
  · simp

section per
variable {ι : Type} [Fintype ι] {E : PadicCoeffField p} [FiniteDimensional ℚ_[p] E]

theorem per_mul {H : Subgroup (Γ p)} {V V' : Γ p → Matrix ι ι A} {o : OE E →ₐ[ℤ_[p]] A} {g : ℕ}
    {k : Sg E → ℕ} {x : ι → BmaxPlusWithCoefficients p A} (M : Matrix ι ι A) (hVM : ∀ h ∈ H, V' h * M = M * V h)
    (hx : Per H V o g k x) : Per H V' o g k (M.map (BreuilKisin.aB A) *ᵥ x) := by
  obtain ⟨h1, h2, h3⟩ := hx
  refine ⟨fun i => ?_, fun h hh => ?_, fun σ i => ?_⟩
  · simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, map_sum, map_mul, frobenius_scalar, h1, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by ring
  · have e : (fun i => BreuilKisin.gB A h ((M.map (BreuilKisin.aB A) *ᵥ x) i)) = M.map (BreuilKisin.aB A) *ᵥ fun i => BreuilKisin.gB A h (x i) := by
      funext i
      simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, map_sum, map_mul, galoisAction_scalar]
    rw [e, Matrix.mulVec_mulVec, ← Matrix.map_mul, hVM h hh, Matrix.map_mul, ← Matrix.mulVec_mulVec, h2 h hh,
      Matrix.mulVec_smul]
  · simp only [Matrix.mulVec, dotProduct, Matrix.map_apply]
    rw [iota_lin, Finset.mul_sum]
    refine Finset.dvd_sum fun j _ => ?_
    rw [mul_left_comm]
    exact Dvd.dvd.mul_left (h3 σ j) _

theorem mulVec_ne [DecidableEq ι] (M N : Matrix ι ι A) (e : ℕ) (hNM : N * M = ((p : A) ^ e) • (1 : Matrix ι ι A))
    {x : ι → BmaxPlusWithCoefficients p A} (hx : x ≠ 0) : M.map (BreuilKisin.aB A) *ᵥ x ≠ 0 := by
  intro h0
  apply hx
  have h1 := congrArg (fun v => N.map (BreuilKisin.aB A) *ᵥ v) h0
  simp only [Matrix.mulVec_mulVec, ← Matrix.map_mul, hNM, Matrix.mulVec_zero] at h1
  rw [Matrix.smul_one_eq_diagonal, Matrix.diagonal_map (map_zero _)] at h1
  funext i
  have h2 := congrFun h1 i
  rw [Matrix.mulVec_diagonal, map_pow, map_natCast] at h2
  exact ((PadicHodge.isUnit_p_bmaxPlus (p := p) (A := A)).pow e).mul_right_eq_zero.1 h2

end per

end
end PeriodIntertwinerTransport
end PeriodModule
end
section

open scoped Matrix

namespace PeriodModule
namespace BlockUnitConjugation
noncomputable section

variable {K : Type} [CommRing K] {m : ℕ}

theorem blk_mul (M β : Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) K) (h12 : β.toBlocks₁₂ = 0)
    (h21 : β.toBlocks₂₁ = 0) :
    (M * β).toBlocks₁₁ = M.toBlocks₁₁ * β.toBlocks₁₁ ∧ (M * β).toBlocks₂₂ = M.toBlocks₂₂ * β.toBlocks₂₂ ∧
    (β * M).toBlocks₁₁ = β.toBlocks₁₁ * M.toBlocks₁₁ ∧ (β * M).toBlocks₂₂ = β.toBlocks₂₂ * M.toBlocks₂₂ := by
  have e12 : ∀ i j, β (Sum.inl i) (Sum.inr j) = 0 := fun i j => congrFun (congrFun h12 i) j
  have e21 : ∀ i j, β (Sum.inr i) (Sum.inl j) = 0 := fun i j => congrFun (congrFun h21 i) j
  refine ⟨?_, ?_, ?_, ?_⟩ <;> ext i j <;>
    simp [Matrix.toBlocks₁₁, Matrix.toBlocks₂₂, Matrix.mul_apply, Fintype.sum_sum_type, e12, e21]

theorem blk_unit {β : Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) K} (hu : IsUnit β) (h12 : β.toBlocks₁₂ = 0)
    (h21 : β.toBlocks₂₁ = 0) : IsUnit β.toBlocks₁₁ ∧ IsUnit β.toBlocks₂₂ := by
  have e : β = Matrix.fromBlocks β.toBlocks₁₁ 0 0 β.toBlocks₂₂ := by
    conv_lhs => rw [← Matrix.fromBlocks_toBlocks β]
    rw [h12, h21]
  rw [Matrix.isUnit_iff_isUnit_det, e, Matrix.det_fromBlocks_zero₂₁] at hu
  exact ⟨(Matrix.isUnit_iff_isUnit_det _).2 (isUnit_of_mul_isUnit_left hu),
    (Matrix.isUnit_iff_isUnit_det _).2 (isUnit_of_mul_isUnit_right hu)⟩

theorem blk_u (b : Bool) {β : Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) K} (hu : IsUnit β) (h12 : β.toBlocks₁₂ = 0)
    (h21 : β.toBlocks₂₁ = 0) : IsUnit (if b then β.toBlocks₁₁ else β.toBlocks₂₂) := by
  cases b
  · exact (blk_unit hu h12 h21).2
  · exact (blk_unit hu h12 h21).1

theorem blk_c (b : Bool) {R : Type} (M : Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) R) (f g : R → K)
    (β : Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) K) (h12 : β.toBlocks₁₂ = 0) (h21 : β.toBlocks₂₁ = 0)
    (h : M.map f * β = β * M.map g) :
    (if b then M.toBlocks₁₁ else M.toBlocks₂₂).map f * (if b then β.toBlocks₁₁ else β.toBlocks₂₂) =
      (if b then β.toBlocks₁₁ else β.toBlocks₂₂) * (if b then M.toBlocks₁₁ else M.toBlocks₂₂).map g := by
  obtain ⟨a1, a2, -, -⟩ := blk_mul (M.map f) β h12 h21
  obtain ⟨-, -, c1, c2⟩ := blk_mul (M.map g) β h12 h21
  cases b
  · exact a2.symm.trans ((congrArg Matrix.toBlocks₂₂ h).trans c2)
  · exact a1.symm.trans ((congrArg Matrix.toBlocks₁₁ h).trans c1)

theorem exists_gl_intertwiner {O R L : Type} [CommRing O] [CommRing R] [CommRing L] [Algebra O R] [Algebra O L]
    (φ ψ : R →ₐ[O] L) (Z : GL (Fin m) O) {ι : Type} (S : Set ι) (Pm Bm : ι → Matrix (Fin m) (Fin m) R)
    (b' : Matrix (Fin m) (Fin m) L) (hb : IsUnit b')
    (hP : ∀ h ∈ S, Pm h = (Z⁻¹ : GL (Fin m) O).val.map (algebraMap O R) * Bm h * Z.val.map (algebraMap O R))
    (hB : ∀ h ∈ S, (Bm h).map φ * b' = b' * (Bm h).map ψ) :
    ∃ β : GL (Fin m) L, ∀ h ∈ S, (Pm h).map φ * β.val = β.val * (Pm h).map ψ := by
  have hm : ∀ (χ : R →ₐ[O] L) (M : Matrix (Fin m) (Fin m) O),
      (M.map (algebraMap O R)).map χ = M.map (algebraMap O L) := by
    intro χ M; ext i j; simp
  set Zi := (Z⁻¹ : GL (Fin m) O).val.map (algebraMap O L)
  set Zk := Z.val.map (algebraMap O L)
  have hZ : Zk * Zi = 1 := by
    rw [← Matrix.map_mul]
    have : Z.val * (Z⁻¹ : GL (Fin m) O).val = 1 := by rw [← Units.val_mul, mul_inv_cancel, Units.val_one]
    rw [this]; simp
  have hZ' : Zi * Zk = 1 := by
    rw [← Matrix.map_mul]
    have : (Z⁻¹ : GL (Fin m) O).val * Z.val = 1 := by rw [← Units.val_mul, inv_mul_cancel, Units.val_one]
    rw [this]; simp
  have hU : IsUnit (Zi * b' * Zk) :=
    ((IsUnit.mul ⟨⟨Zi, Zk, hZ', hZ⟩, rfl⟩ hb).mul ⟨⟨Zk, Zi, hZ, hZ'⟩, rfl⟩)
  have key : ∀ A B : Matrix (Fin m) (Fin m) L, Zi * A * Zk * (Zi * B * Zk) = Zi * (A * B) * Zk := by
    intro A B
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc Zk Zi, hZ, Matrix.one_mul]
  refine ⟨hU.unit, fun h hh => ?_⟩
  rw [IsUnit.unit_spec, hP h hh, Matrix.map_mul, Matrix.map_mul, Matrix.map_mul, Matrix.map_mul, hm, hm, hm, hm,
    key, key, hB h hh]

end
end BlockUnitConjugation
end PeriodModule
end
section

open scoped NumberField Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement WeilDeligneTheory WeilDeligneTheory.F ClassFieldsTheory ClassFieldsTheory.LT ClassFieldsTheory.LA PadicHodge Filter Topology
set_option linter.unusedSectionVars false

noncomputable section
namespace PeriodModule
namespace UnitValueSurjectivity
variable {l : ℕ} [Fact l.Prime] {x : Pt} {j : Qb →+* Ql l} {e : x.K →+* Ql l}

theorem mem_range (h : T.Emb x j e) {a : Qp l} (ha : ∀ g ∈ localGaloisComap j x.k x.P, g a = a) : ∃ u, e u = a := by
  have : IsGalois ℚ_[l] (Qp l) := IsAlgClosure.isGalois _ _
  let M : IntermediateField ℚ_[l] (Ql l) := e.fieldRange.toIntermediateField (rng h.2.1)
  have hM : a ∈ IntermediateField.fixedField M.fixingSubgroup := by
    rw [IntermediateField.mem_fixedField_iff]
    intro σ hσ
    refine ha σ ((mem_decompositionSubgroup_iff_fixes h).2 fun u => ?_)
    exact (IntermediateField.mem_fixingSubgroup_iff M σ).1 hσ (e u) ⟨u, rfl⟩
  rw [InfiniteGalois.fixedField_fixingSubgroup M] at hM
  obtain ⟨u, hu⟩ := hM
  exact ⟨u, hu⟩

theorem val_one (h : T.Emb x j e) {u : x.K} (hu : ‖e u‖ = 1) : Valued.v u = 1 := by
  have u0 : u ≠ 0 := by rintro rfl; simp at hu
  have h1 : Valued.v u ≤ 1 := le_of h.2.1 hu.le
  have h2 : Valued.v u⁻¹ ≤ 1 := le_of h.2.1 (by rw [map_inv₀, norm_inv, hu, inv_one])
  rw [map_inv₀] at h2
  have v0 : Valued.v u ≠ 0 := by simpa using u0
  exact le_antisymm h1 ((inv_le_one₀ (zero_lt_iff.2 v0)).1 h2)

theorem exists_inertia_map_eq_unit (h : T.Emb x j e) {ψ : Γ l → x.K}
    (rc : ∀ γ (w : x.W), (w : G) = res j γ → (w : G) ∈ WeilDeligneTheory.LocalInertiaGroup x.k x.P → ψ γ = weilReciprocityMap x w) {a : Qp l}
    (ha : ∀ g ∈ localGaloisComap j x.k x.P, g a = a) (h1 : ‖a‖ = 1) :
    ∃ γ ∈ localGaloisComap j x.k x.P, Deg γ 0 0 ∧ e (ψ γ) = a := by
  obtain ⟨u, rfl⟩ := mem_range h ha
  obtain ⟨γ, w, hw, hI, hr⟩ := exists_inertia_reciprocity_eq_unit ClassFieldsTheory.classFieldTheory_of_reciprocity h (val_one h h1)
  have mI : res j γ ∈ WeilDeligneTheory.LocalInertiaGroup x.k x.P := hw ▸ hI
  refine ⟨γ, WeilDeligneTheory.localInertiaGroup_le_loc mI, ((PadicHodge.trans l).ine x.P j γ h.1).1 (WeilDeligneTheory.mem_inertia_of_mem_localInertiaGroup mI), ?_⟩
  rw [rc γ w hw hI, hr]

end UnitValueSurjectivity
end PeriodModule

end
end
section

open PadicHodge Polynomial

namespace PeriodModule
namespace DegreeNormPowers
noncomputable section
variable {p : ℕ} [Fact p.Prime]
open PrincipalUnitRoots

theorem norm_p_ne_one : ‖(p : Qp p)‖ ≠ 1 := norm_p_lt_one₃.ne

theorem nrm_deg {z : Qp p} (hz : z ≠ 0) : ∃ k : ℤ, ‖z‖ ^ (minpoly ℚ_[p] z).natDegree = ‖(p : Qp p)‖ ^ k := by
  have hi : IsIntegral ℚ_[p] z := Algebra.IsIntegral.isIntegral z
  have h0 := minpoly.coeff_zero_ne_zero hi hz
  have hd : 0 < (minpoly ℚ_[p] z).natDegree := minpoly.natDegree_pos hi
  have e := spectralNorm.spectralNorm_eq_norm_coeff_zero_rpow (K := ℚ_[p]) (L := Qp p) z
  change ‖z‖ = _ at e
  refine ⟨((minpoly ℚ_[p] z).coeff 0).valuation, ?_⟩
  rw [e, ← Real.rpow_natCast, ← Real.rpow_mul (norm_nonneg _), one_div,
    inv_mul_cancel₀ (by exact_mod_cast hd.ne'), Real.rpow_one, Padic.norm_eq_zpow_neg_valuation h0,
    norm_natCast_padicAlgClosure, Padic.norm_p, inv_zpow']

theorem geom (w : Qp p) (r : ℕ) : (1 + w) ^ r - 1 = w * ∑ i ∈ Finset.range r, (1 + w) ^ i := by
  rw [← mul_geom_sum, add_sub_cancel_left]

theorem sum_near {w : Qp p} (hw : ‖w‖ ≤ 1) (r : ℕ) : ‖∑ i ∈ Finset.range r, (1 + w) ^ i - r‖ ≤ ‖w‖ := by
  have e : ∑ i ∈ Finset.range r, (1 + w) ^ i - r = ∑ i ∈ Finset.range r, ((1 + w) ^ i - 1) := by
    rw [Finset.sum_sub_distrib]; simp
  rw [e]
  have h1 : ‖1 + w‖ ≤ 1 := nrm_le (by rw [add_sub_cancel_left]; exact hw)
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (norm_nonneg _) fun i _ => ?_
  have := IntegralUnitCharacter.nrm_pow h1 i
  rwa [add_sub_cancel_left] at this

theorem norm_one_add_pow_sub_one_of_lt_norm_natCast {w : Qp p} {r : ℕ} (hw : ‖w‖ < ‖(r : Qp p)‖) : ‖(1 + w) ^ r - 1‖ = ‖(r : Qp p)‖ * ‖w‖ := by
  rw [geom, norm_mul, mul_comm]
  congr 1
  have hs := sum_near (hw.le.trans (nat_le r)) r
  have e : ∑ i ∈ Finset.range r, (1 + w) ^ i = (r : Qp p) + (∑ i ∈ Finset.range r, (1 + w) ^ i - r) := by ring
  rw [e, IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm (hs.trans_lt hw).ne', max_eq_left (hs.trans hw.le)]

theorem norm_one_add_pow_prime_pow_sub_one {w : Qp p} (hw : ‖w‖ < ‖(p : Qp p)‖) (v : ℕ) : ‖(1 + w) ^ p ^ v - 1‖ = ‖(p : Qp p)‖ ^ v * ‖w‖ := by
  induction v with
  | zero => simp
  | succ v ih =>
    have lt : ‖(1 + w) ^ p ^ v - 1‖ < ‖(p : Qp p)‖ := by
      rw [ih]; exact (mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) norm_p_lt_one₃.le)).trans_lt hw
    have := norm_one_add_pow_sub_one_of_lt_norm_natCast (p := p) (r := p) lt
    rw [add_sub_cancel, ih] at this
    rw [pow_succ, pow_mul, this]; ring

theorem nrm_cop {r : ℕ} (hr : ¬ p ∣ r) : ‖(r : Qp p)‖ = 1 := by
  rw [norm_natCast_padicAlgClosure]
  refine le_antisymm ?_ (not_lt.1 fun h => hr (Padic.norm_natCast_lt_one_iff.1 h))
  rw [← norm_natCast_padicAlgClosure]; exact nat_le r

theorem norm_one_add_pow_sub_one {w : Qp p} (hw : ‖w‖ < ‖(p : Qp p)‖) (m : ℕ) : ‖(1 + w) ^ m - 1‖ = ‖(m : Qp p)‖ * ‖w‖ := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp
  obtain ⟨v, r, hr, rfl⟩ := Nat.exists_eq_pow_mul_and_not_dvd hm.ne' p (Fact.out : p.Prime).ne_one
  have h1 := norm_one_add_pow_prime_pow_sub_one hw v
  have lt : ‖(1 + w) ^ p ^ v - 1‖ < ‖(r : Qp p)‖ := by
    rw [h1, nrm_cop hr]
    exact (mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) norm_p_lt_one₃.le)).trans_lt (hw.trans norm_p_lt_one₃)
  have := norm_one_add_pow_sub_one_of_lt_norm_natCast lt
  rw [add_sub_cancel, h1, nrm_cop hr, one_mul] at this
  rw [pow_mul, this, Nat.cast_mul, norm_mul, nrm_cop hr, mul_one, Nat.cast_pow, norm_pow]

theorem norm_one_add_zpow_sub_one {w : Qp p} (hw : ‖w‖ < ‖(p : Qp p)‖) (m : ℤ) : ‖(1 + w) ^ m - 1‖ = ‖(m : Qp p)‖ * ‖w‖ := by
  have h1 : ‖1 + w‖ = 1 := nrm_eq (by rw [add_sub_cancel_left]; exact hw.trans norm_p_lt_one₃)
  rcases Int.eq_nat_or_neg m with ⟨n, rfl | rfl⟩
  · rw [zpow_natCast, Int.cast_natCast]; exact norm_one_add_pow_sub_one hw n
  · rw [zpow_neg, zpow_natCast, IntegralUnitCharacter.nrm_inv (by rw [norm_pow, h1, one_pow]), Int.cast_neg, norm_neg,
      Int.cast_natCast]
    exact norm_one_add_pow_sub_one hw n

end
end DegreeNormPowers
end PeriodModule
end
section

open PadicHodge Polynomial

namespace PeriodModule
namespace PrincipalUnitProducts
noncomputable section
variable {p : ℕ} [Fact p.Prime]
open PrincipalUnitRoots DegreeNormPowers

theorem mul_one_near {a B : Qp p} (hB : ‖B‖ < 1) (h : ‖a‖ ≠ ‖B‖) :
    ‖(1 + a) * (1 + B) - 1‖ = max ‖a‖ ‖B‖ := by
  have e : (1 + a) * (1 + B) - 1 = (a + B) + a * B := by ring
  have h1 := IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm h
  have h2 : ‖a * B‖ < ‖a + B‖ := by
    rw [h1, norm_mul]
    rcases (norm_nonneg a).eq_or_lt with h0 | h0
    · rw [← h0, zero_mul]; rw [← h0] at h; exact lt_max_of_lt_right ((norm_nonneg B).lt_of_ne h)
    · exact lt_max_of_lt_left (mul_lt_of_lt_one_right h0 hB)
  rw [e, IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm h2.ne', max_eq_left h2.le, h1]

theorem prod_near {α : Type} [DecidableEq α] (w : α → Qp p) (h1 : ∀ x, ‖w x‖ < 1)
    (hd : ∀ x y, x ≠ y → ‖w x‖ = ‖w y‖ → w x = 0) (s : Finset α) :
    (∀ x ∈ s, ‖w x‖ ≤ ‖∏ x ∈ s, (1 + w x) - 1‖) ∧
      (∏ x ∈ s, (1 + w x) - 1 = 0 ∨ ∃ x₀ ∈ s, ‖∏ x ∈ s, (1 + w x) - 1‖ = ‖w x₀‖) := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    obtain ⟨ib, ie⟩ := ih
    have eP : ∏ x ∈ insert a s, (1 + w x) = (1 + w a) * (1 + (∏ x ∈ s, (1 + w x) - 1)) := by
      rw [Finset.prod_insert ha, add_sub_cancel]
    have hB : ‖∏ x ∈ s, (1 + w x) - 1‖ < 1 := by
      rcases ie with h | ⟨x₀, _, h⟩
      · rw [h, norm_zero]; exact zero_lt_one
      · rw [h]; exact h1 x₀
    rw [eP]
    by_cases hq : ‖w a‖ = ‖∏ x ∈ s, (1 + w x) - 1‖
    · have wa : w a = 0 := by
        rcases ie with h | ⟨x₀, hx₀, h⟩
        · rw [h, norm_zero] at hq; exact norm_eq_zero.1 hq
        · exact hd a x₀ (fun e => ha (e ▸ hx₀)) (hq.trans h)
      rw [wa, add_zero, one_mul, add_sub_cancel]
      refine ⟨fun x hx => ?_, ?_⟩
      · rcases Finset.mem_insert.1 hx with rfl | hx
        · rw [wa, norm_zero]; exact norm_nonneg _
        · exact ib x hx
      · rcases ie with h | ⟨x₀, hx₀, h⟩
        · exact Or.inl h
        · exact Or.inr ⟨x₀, Finset.mem_insert_of_mem hx₀, h⟩
    · rw [mul_one_near hB hq]
      refine ⟨fun x hx => ?_, ?_⟩
      · rcases Finset.mem_insert.1 hx with rfl | hx
        · exact le_max_left _ _
        · exact (ib x hx).trans (le_max_right _ _)
      · rcases le_total ‖∏ x ∈ s, (1 + w x) - 1‖ ‖w a‖ with hl | hl
        · exact Or.inr ⟨a, Finset.mem_insert_self _ _, max_eq_left hl⟩
        · rw [max_eq_right hl]
          rcases ie with h | ⟨x₀, hx₀, h⟩
          · exfalso; rw [h, norm_zero] at hl hq; exact hq (le_antisymm hl (norm_nonneg _))
          · exact Or.inr ⟨x₀, Finset.mem_insert_of_mem hx₀, h⟩

theorem nrm_int {m : ℤ} (hm : m ≠ 0) : ∃ v : ℕ, ‖(m : Qp p)‖ = ‖(p : Qp p)‖ ^ v := by
  obtain ⟨v, r, hr, e⟩ := Nat.exists_eq_pow_mul_and_not_dvd (Int.natAbs_ne_zero.2 hm) p (Fact.out : p.Prime).ne_one
  have h : ‖(m : Qp p)‖ = ‖((m.natAbs : ℕ) : Qp p)‖ := by
    rcases Int.natAbs_eq m with h | h
    · conv_lhs => rw [h]
      rw [Int.cast_natCast]
    · conv_lhs => rw [h]
      rw [Int.cast_neg, norm_neg, Int.cast_natCast]
  refine ⟨v, ?_⟩
  rw [h, e, Nat.cast_mul, norm_mul, nrm_cop hr, mul_one, Nat.cast_pow, norm_pow]

end
end PrincipalUnitProducts
end PeriodModule
end
section

open PadicHodge Polynomial

namespace PeriodModule
namespace GenericElementsExistence
noncomputable section
variable {p : ℕ} [Fact p.Prime]
open PrincipalUnitRoots DegreeNormPowers PrincipalUnitProducts

theorem exists_gen (n D c : ℕ) : ∃ cc : Fin n → Qp p, (∀ x, ‖cc x - 1‖ ≤ ‖(p : Qp p)‖ ^ (c + 2)) ∧
    ∀ (E : PadicCoeffField p), FiniteDimensional ℚ_[p] E → Module.finrank ℚ_[p] E ≤ D →
      ∀ m : Fin n → ℤ, m ≠ 0 → ∏ x, cc x ^ m x ∉ E := by
  obtain ⟨Q, hQn, hQ⟩ := Nat.exists_infinite_primes (n + D + 1)
  obtain ⟨ϖ, hϖ⟩ := IsAlgClosed.exists_pow_nat_eq (p : Qp p) hQ.pos
  have nϖ : ‖ϖ‖ ^ Q = ‖(p : Qp p)‖ := by rw [← norm_pow, hϖ]
  have ϖ1 : ‖ϖ‖ ≤ 1 := by
    by_contra h; rw [not_le] at h
    have := one_lt_pow₀ h hQ.ne_zero
    rw [nϖ] at this; exact absurd PrincipalUnitRoots.norm_p_lt_one₃ (not_lt.2 this.le)
  have ϖ0 : 0 < ‖ϖ‖ := by
    rcases (norm_nonneg ϖ).eq_or_lt with h | h
    · rw [← h, zero_pow hQ.ne_zero] at nϖ; exact absurd nϖ.symm PrincipalUnitRoots.norm_p_pos₃.ne'
    · exact h
  set y : Fin n → Qp p := fun x => (p : Qp p) ^ (c + 2) * ϖ ^ (x.val + 1) with hy
  have ny : ∀ x, ‖y x‖ = ‖(p : Qp p)‖ ^ (c + 2) * ‖ϖ‖ ^ (x.val + 1) := fun x => by
    simp only [hy, norm_mul, norm_pow]
  have ny1 : ∀ x, ‖y x‖ ≤ ‖(p : Qp p)‖ ^ (c + 2) := fun x => by
    rw [ny]; exact mul_le_of_le_one_right (pow_nonneg (norm_nonneg _) _) (pow_le_one₀ (norm_nonneg _) ϖ1)
  have pc : ‖(p : Qp p)‖ ^ (c + 2) < ‖(p : Qp p)‖ :=
    (pow_lt_pow_right_of_lt_one₀ PrincipalUnitRoots.norm_p_pos₃ PrincipalUnitRoots.norm_p_lt_one₃ (by omega : 1 < c + 2)).trans_eq (pow_one _)
  have nyp : ∀ x, ‖y x‖ < ‖(p : Qp p)‖ := fun x => (ny1 x).trans_lt pc
  have y0 : ∀ x, 0 < ‖y x‖ := fun x => by rw [ny]; exact mul_pos (pow_pos PrincipalUnitRoots.norm_p_pos₃ _) (pow_pos ϖ0 _)
  have yQ : ∀ x, ‖y x‖ ^ Q = ‖(p : Qp p)‖ ^ (Q * (c + 2) + (x.val + 1)) := fun x => by
    rw [ny, mul_pow, ← pow_mul, ← pow_mul, mul_comm (x.val + 1) Q, pow_mul ‖ϖ‖ Q, nϖ]; ring
  refine ⟨fun x => 1 + y x, fun x => by rw [add_sub_cancel_left]; exact ny1 x, fun E _ hE m hm hmem => ?_⟩
  set w : Fin n → Qp p := fun x => (1 + y x) ^ m x - 1 with hw
  have nw : ∀ x, ‖w x‖ = ‖(m x : Qp p)‖ * ‖y x‖ := fun x => norm_one_add_zpow_sub_one (nyp x) (m x)
  have w0 : ∀ x, m x = 0 → w x = 0 := fun x h => by simp only [hw, h, zpow_zero, sub_self]
  have wQ : ∀ x, m x ≠ 0 → ∃ k : ℕ, ‖w x‖ ^ Q = ‖(p : Qp p)‖ ^ (Q * k + (x.val + 1)) := fun x h => by
    obtain ⟨v, hv⟩ := nrm_int (p := p) h
    refine ⟨v + (c + 2), ?_⟩
    rw [nw, hv, mul_pow, yQ, ← pow_mul, ← pow_add]
    congr 1; ring
  have w1 : ∀ x, ‖w x‖ < 1 := fun x => by
    by_cases h : m x = 0
    · rw [w0 x h, norm_zero]; exact zero_lt_one
    · obtain ⟨v, hv⟩ := nrm_int (p := p) h
      rw [nw, hv]
      exact (mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) PrincipalUnitRoots.norm_p_lt_one₃.le)).trans_lt
        ((nyp x).trans PrincipalUnitRoots.norm_p_lt_one₃)
  have hd : ∀ x x', x ≠ x' → ‖w x‖ = ‖w x'‖ → w x = 0 := fun x x' hne he => by
    by_cases h0 : m x = 0
    · exact w0 x h0
    by_cases h0' : m x' = 0
    · rw [w0 x' h0', norm_zero] at he; exact norm_eq_zero.1 he
    exfalso
    obtain ⟨k, hk⟩ := wQ x h0
    obtain ⟨k', hk'⟩ := wQ x' h0'
    rw [he, hk'] at hk
    have e0 := pow_right_injective₀ PrincipalUnitRoots.norm_p_pos₃ norm_p_ne_one hk
    have hx : x.val + 1 < Q := by have := x.isLt; omega
    have hx' : x'.val + 1 < Q := by have := x'.isLt; omega
    have e1 : (x'.val + 1 + Q * k') % Q = (x.val + 1 + Q * k) % Q := by
      rw [add_comm (x'.val + 1), add_comm (x.val + 1)]; exact congrArg (· % Q) e0
    rw [Nat.add_mul_mod_self_left, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hx, Nat.mod_eq_of_lt hx'] at e1
    exact hne (Fin.ext (by omega))
  have hp := prod_near w w1 hd Finset.univ
  have eprod : ∏ x, (1 + w x) = ∏ x, (1 + y x) ^ m x := Finset.prod_congr rfl fun x _ => by simp only [hw]; ring
  rw [eprod] at hp
  obtain ⟨x₁, hx₁⟩ := Function.ne_iff.1 hm
  have pw1 : 0 < ‖w x₁‖ := by
    obtain ⟨v, hv⟩ := nrm_int (p := p) hx₁; rw [nw, hv]; exact mul_pos (pow_pos PrincipalUnitRoots.norm_p_pos₃ _) (y0 x₁)
  have W0 : ∏ x, (1 + y x) ^ m x - 1 ≠ 0 := fun h => by
    have := hp.1 x₁ (Finset.mem_univ _); rw [h, norm_zero] at this; linarith
  obtain ⟨x₀, -, hx₀⟩ := hp.2.resolve_left W0
  have m0 : m x₀ ≠ 0 := fun h => W0 (norm_eq_zero.1 (by rw [hx₀, w0 x₀ h, norm_zero]))
  obtain ⟨k, hk⟩ := wQ x₀ m0
  rw [← hx₀] at hk
  have hWE : ∏ x, (1 + y x) ^ m x - 1 ∈ E := sub_mem hmem (one_mem E)
  obtain ⟨j, hj⟩ := nrm_deg W0
  have dpos : 0 < (minpoly ℚ_[p] (∏ x, (1 + y x) ^ m x - 1)).natDegree :=
    minpoly.natDegree_pos (Algebra.IsIntegral.isIntegral _)
  have dle : (minpoly ℚ_[p] (∏ x, (1 + y x) ^ m x - 1)).natDegree ≤ D := by
    have := minpoly.natDegree_le (A := ℚ_[p]) (⟨_, hWE⟩ : E)
    rw [IntermediateField.minpoly_eq] at this
    exact this.trans hE
  set dW := (minpoly ℚ_[p] (∏ x, (1 + y x) ^ m x - 1)).natDegree
  have e1 : ‖(p : Qp p)‖ ^ (((Q * k + (x₀.val + 1)) * dW : ℕ) : ℤ) = ‖(p : Qp p)‖ ^ (j * Q) := by
    rw [zpow_natCast, pow_mul, ← hk, ← pow_mul, mul_comm Q dW, pow_mul, hj, zpow_mul, zpow_natCast]
  have e2 := zpow_right_injective₀ PrincipalUnitRoots.norm_p_pos₃ norm_p_ne_one e1
  have e3 : (((x₀.val + 1) * dW : ℕ) : ℤ) = Q * (j - k * dW) := by
    push_cast at e2 ⊢; linear_combination e2
  have hdvd : Q ∣ (x₀.val + 1) * dW := Int.natCast_dvd_natCast.1 ⟨_, e3⟩
  rcases (Nat.Prime.dvd_mul hQ).1 hdvd with h | h
  · have := Nat.le_of_dvd (Nat.succ_pos _) h; have := x₀.isLt; omega
  · have := Nat.le_of_dvd dpos h; omega

end
end GenericElementsExistence
end PeriodModule
end
section

open scoped Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing

noncomputable section
namespace PeriodModule.RegularWeightCount

theorem card_lt {m : ℕ} {μ : Fin m → ℤ} (hμ : Function.Injective μ) :
    2 * (Finset.univ.filter fun q : Fin m × Fin m => μ q.1 < μ q.2).card = m * (m - 1) := by
  set A := Finset.univ.filter fun q : Fin m × Fin m => μ q.1 < μ q.2
  set B := Finset.univ.filter fun q : Fin m × Fin m => μ q.2 < μ q.1
  set D := Finset.univ.filter fun q : Fin m × Fin m => q.1 ≠ q.2
  have hAB : A.card = B.card := Finset.card_bij (fun q _ => q.swap) (by simp [A, B])
    (fun a _ b _ e => by simpa using e) (fun b hb => ⟨b.swap, by simpa [A, B] using hb, by simp⟩)
  have hU : A ∪ B = D := by
    ext q
    simp only [A, B, D, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro (h | h) e <;> rw [e] at h <;> exact lt_irrefl _ h
    · intro h
      rcases lt_or_gt_of_ne (fun e => h (hμ e)) with h' | h'
      · exact Or.inl h'
      · exact Or.inr h'
  have hd : Disjoint A B := Finset.disjoint_filter.2 fun q _ h h' => lt_asymm h h'
  have hD : D.card = m * (m - 1) := by
    have e : D = (Finset.univ : Finset (Fin m × Fin m)) \ (Finset.univ.image fun i : Fin m => (i, i)) := by
      ext q; simp [D]; constructor
      · intro h i e; exact h (by rw [← e])
      · intro h e; exact h q.2 (Prod.ext e.symm rfl)
    rw [e, Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_prod, Fintype.card_fin,
      Finset.card_image_of_injective _ (fun a b h => by simpa using congrArg Prod.fst h), Finset.card_univ,
      Fintype.card_fin, Nat.mul_sub_one]
  rw [← hD, ← hU, Finset.card_union_of_disjoint hd, ← hAB, two_mul]

theorem inv_inj {m : ℕ} {μ : Fin m → ℤ} (hμ : Function.Injective μ) :
    PerfectRingCohomology.inv (Finset.univ.val.map μ) = m * (m - 1) / 2 := by
  rw [AutomorphyLifting.X.RegularTypeLocalLiftingData.inv_fin, ← card_lt hμ, Nat.mul_div_cancel_left _ (by norm_num)]

theorem finsum_const_mem {α : Type} (S : Set α) (c : ℕ) : ∑ᶠ (a) (_ : a ∈ S), c = S.ncard * c := by
  by_cases hS : S.Finite
  · rw [finsum_mem_eq_finite_toFinset_sum _ hS, Finset.sum_const, smul_eq_mul, Set.ncard_eq_toFinset_card S hS]
  · rw [Set.Infinite.ncard hS, zero_mul]
    by_cases hc : c = 0
    · simp [hc]
    · apply finsum_mem_eq_zero_of_infinite
      simpa [Function.support_const hc] using hS

theorem dm_sub_sq_eq_of_distinct_weights {l : ℕ} [Fact l.Prime] {m : ℕ} {k : Fld} {P : Ideal Zb} {h : HodgeTateWeightFamily l}
    (hh : ∀ j' : Qb →+* Ql l, Induces j' P → ∃ μ : Fin m → ℤ, Function.Injective μ ∧ h j' = Finset.univ.val.map μ) :
    PerfectRingCohomology.dm m k P h - m ^ 2 = PerfectRingCohomology.deg l k P * (m * (m - 1) / 2) := by
  unfold PerfectRingCohomology.dm PerfectRingCohomology.deg
  have e : ∑ᶠ (τ : k →+* Ql l) (_ : τ ∈ PerfectRingCohomology.Emb l k P), PerfectRingCohomology.inv (h (PerfectRingCohomology.ext k P τ)) =
      ∑ᶠ (τ : k →+* Ql l) (_ : τ ∈ PerfectRingCohomology.Emb l k P), m * (m - 1) / 2 :=
    finsum_mem_congr rfl fun τ hτ => by
      have hs := Classical.epsilon_spec (p := fun j : Qb →+* Ql l => Induces j P ∧ ∀ a : k, j a = τ a) hτ
      obtain ⟨μ, hμ, e⟩ := hh _ hs.1
      unfold PerfectRingCohomology.ext
      rw [e, inv_inj hμ]
  rw [e, finsum_const_mem]
  omega

end PeriodModule.RegularWeightCount

end
end
