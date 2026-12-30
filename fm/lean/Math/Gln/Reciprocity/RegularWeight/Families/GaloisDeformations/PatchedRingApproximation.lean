import Gln.Reciprocity.RegularWeight.GaloisRepresentations.FramedDeformations.PointGluing
import Gln.Functoriality.SmallRank.NumberFields.CharactersWithLocalConditions.InertiaLifting
import Gln.Reciprocity.RegularWeight.Statements.WeightChange.FullComponents
section

open scoped Matrix Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Filter FramedDeformation FramedDeformation.GlobalPatchedRing FramedDeformation.GlobalPatchedRing.PatchedFramingProof

noncomputable section
namespace ChangeOfWeight.PatchedRingApproximation
variable {l : ℕ} [Fact l.Prime] {E : Cf l} {m q k : ℕ} {D : GlobalLiftingData l E m} {U : Ultrafilter ℕ}
  {ex : Fin k → ℕ} {Q : ℕ → TaylorWilesPrimes q}

theorem nearPt (W : Raw D U ex Q) (hD : D.Ok) (S : Set G) (hS : S ⊆ Gal D.L)
    (n : ℕ) (g : G) (hg : g ∈ Gal D.L) (hgc : g ∈ closure S) :
    ∃ g' ∈ S, ∀ i j, W.r n g' i j - W.r n g i j ∈ maximalIdeal (W.Rn n).R ^ n := by
  obtain ⟨N, hN, hc⟩ := (W.glb n).1.lift.cont n
  have ho : IsOpen ((fun x => g⁻¹ * x) ⁻¹' (Gal N : Set G)) := (isOpen_Gal N).preimage (continuous_const_mul _)
  have h1 : g ∈ (fun x => g⁻¹ * x) ⁻¹' (Gal N : Set G) := by
    simp only [Set.mem_preimage, inv_mul_cancel]; exact (Gal N).one_mem
  obtain ⟨g', hg'1, hg'2⟩ := mem_closure_iff.1 hgc _ ho h1
  refine ⟨g', hg'2, fun i j => ?_⟩
  have hL : g⁻¹ * g' ∈ Gal D.L := (Gal D.L).mul_mem ((Gal D.L).inv_mem hg) (hS hg'2)
  have e : W.r n g' = W.r n g * W.r n (g⁻¹ * g') := by
    rw [← (W.glb n).1.lift.gh.hom _ (mem_gal_base_of_mem_gal hD hg) _ (mem_gal_base_of_mem_gal hD hL), mul_inv_cancel_left]
  have e2 : W.r n g' - W.r n g = W.r n g * (W.r n (g⁻¹ * g') - 1) := by rw [e, mul_sub, mul_one]
  have := congrFun (congrFun e2 i) j
  rw [Matrix.sub_apply] at this
  rw [this, Matrix.mul_apply]
  exact Ideal.sum_mem _ fun c _ => Ideal.mul_mem_left _ _ (hc _ (mem_gal_base_of_mem_gal hD hL) hg'1 c j)

theorem patchedRing_pointwise_approx (W : Raw D U ex Q) (hD : D.Ok) (hU : (U : Filter ℕ) ≤ atTop) : PatchedClosureApproximation W.pat := by
  intro Dn γ hDn hγ
  choose γ' h1 h2 using fun n => nearPt W hD (Dn n) (hDn n).1 n (γ n) (hγ n) (hDn n).2
  refine ⟨γ', h1, ?_⟩
  ext i j
  show W.L (fun n => W.r n (γ' n) i j) = W.L (fun n => W.r n (γ n) i j)
  rw [← sub_eq_zero, ← map_sub]
  refine L_zero W _ fun K => ?_
  filter_upwards [hU (Filter.Ici_mem_atTop K)] with n hn
  exact Ideal.pow_le_pow_right hn (h2 n i j)

end ChangeOfWeight.PatchedRingApproximation

namespace ChangeOfWeight
theorem raw_pointwise_approx_holds : ChangeOfWeight.T.PatchedRingHasApproximation := fun _ _ _ _ _ _ _ _ _ _ W hD hU => ChangeOfWeight.PatchedRingApproximation.patchedRing_pointwise_approx W hD hU
end ChangeOfWeight
end

end
section

open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing PolarisedDeformation IsLocalRing

noncomputable section
namespace ChangeOfWeight.ZariskiDensePoints
variable {l : ℕ} [Fact l.Prime] {E : Cf l}

def IsZariskiDensePoints (A : CompleteNoetherianLocalAlgebra E) (Pr : Pt A → Prop) : Prop := ∀ x : A.R, x ≠ 0 → ∃ w : Pt A, w x ≠ 0 ∧ Pr w

theorem eq_zero_of_isZariskiDensePoints {A : CompleteNoetherianLocalAlgebra E} {Pr : Pt A → Prop} (hD : IsZariskiDensePoints A Pr) {b : A.R}
    (h : ∀ w, Pr w → w b = 0) : b = 0 := by
  by_contra hb
  obtain ⟨w, hw, hp⟩ := hD b hb
  exact hw (h w hp)

theorem eq_of_isZariskiDensePoints {A : CompleteNoetherianLocalAlgebra E} {Pr : Pt A → Prop} (hD : IsZariskiDensePoints A Pr) {a b : A.R}
    (h : ∀ w : Pt A, Pr w → w a = w b) : a = b :=
  sub_eq_zero.1 (eq_zero_of_isZariskiDensePoints hD fun w hw => by rw [map_sub, h w hw, sub_self])

theorem exists_point_of_isZariskiDensePoints {A : CompleteNoetherianLocalAlgebra E} {Pr : Pt A → Prop} (hD : IsZariskiDensePoints A Pr) [Nontrivial A.R] : ∃ w, Pr w := by
  obtain ⟨w, -, hw⟩ := hD 1 one_ne_zero
  exact ⟨w, hw⟩

theorem ptGlueD (fd : FiniteDimensional ℚ_[l] E) (R Ω : CompleteNoetherianLocalAlgebra E) (I : Type) (y : I → R.R) (v : I → Ω.R)
    (Pr : Pt Ω → Prop) (hd : IsDomain Ω.R) (hD : IsZariskiDensePoints Ω Pr)
    (hgen : ∀ (r : R.R) (K : ℕ), ∃ a ∈ Algebra.adjoin (OE E) (Set.range y), r - a ∈ maximalIdeal R.R ^ K)
    (hpt : ∀ w : Pt Ω, Pr w → ∃ ψ : Pt R, ∀ i, ψ (y i) = w (v i)) :
    ∃ ψ : R.R →ₐ[OE E] Ω.R, (∀ i, ψ (y i) = v i) ∧
      ∀ (w : Pt Ω) (ψ' : Pt R), (∀ i, ψ' (y i) = w (v i)) → w.comp ψ = ψ' := by
  classical
  obtain ⟨n, s, hs⟩ := Submodule.fg_iff_exists_fin_generating_family.1
    (maximalIdeal R.R).fg_of_isNoetherianRing
  choose a ha1 ha2 using fun k => hgen (s k) 2
  choose F hF using fun k => FramedDeformation.DenseSurjectionCriterion.fin_adj y (ha1 k)
  let T : Finset I := Finset.univ.biUnion F
  choose c hc using fun i => R.res (y i)
  obtain ⟨w0, hw0⟩ := exists_point_of_isZariskiDensePoints hD
  obtain ⟨ψ0, hψ0⟩ := hpt w0 hw0
  have hv : ∀ i, v i - algebraMap (OE E) Ω.R (c i) ∈ maximalIdeal Ω.R := fun i => by
    refine FramedDeformation.DenseSurjectionCriterion.small_mem Ω w0 ?_
    have e : w0 (v i - algebraMap (OE E) Ω.R (c i)) = ψ0 (y i - algebraMap (OE E) R.R (c i)) := by
      rw [map_sub, map_sub, AlgHom.commutes, AlgHom.commutes, hψ0 i]
    rw [e]; exact LocalLiftingRing.pt_lt ψ0 (hc i)
  obtain ⟨S, z, hz, hS⟩ := LocalLiftingRing.A.ps_UP fd {i // i ∈ T}
  obtain ⟨Φ, hΦ⟩ := (hS R).2 (fun j => y j - algebraMap (OE E) R.R (c j)) (fun j => hc j)
  obtain ⟨Φ', hΦ'⟩ := (hS Ω).2 (fun j => v j - algebraMap (OE E) Ω.R (c j)) (fun j => hv j)
  have hsurj : Function.Surjective Φ := by
    refine FramedDeformation.DenseSurjectionCriterion.surj_of R S Φ s hs fun k => ⟨a k, ?_, ha2 k⟩
    refine (Algebra.adjoin_le ?_) (hF k)
    rintro _ ⟨i, hi, rfl⟩
    have hT : i ∈ T := Finset.mem_biUnion.2 ⟨k, Finset.mem_univ _, hi⟩
    refine ⟨z ⟨i, hT⟩ + algebraMap (OE E) S.R (c i), ?_⟩
    change Φ (z ⟨i, hT⟩ + algebraMap (OE E) S.R (c i)) = y i
    rw [map_add, hΦ, AlgHom.commutes, sub_add_cancel]
  have key : ∀ (w : Pt Ω) (ψ' : Pt R), (∀ i, ψ' (y i) = w (v i)) → w.comp Φ' = ψ'.comp Φ :=
    fun w ψ' h => FramedDeformation.DenseSurjectionCriterion.point_ext_of_generators fd S z (fun A => (hS A).1) _ _ fun j => by
      simp only [AlgHom.comp_apply, hΦ, hΦ', map_sub, AlgHom.commutes, h]
  have hker : ∀ b, Φ b = 0 → Φ' b = 0 := fun b hb =>
    eq_zero_of_isZariskiDensePoints hD fun w hw => by
      obtain ⟨ψ', h'⟩ := hpt w hw
      have := AlgHom.congr_fun (key w ψ' h') b
      simp only [AlgHom.comp_apply, hb, map_zero] at this
      exact this
  obtain ⟨ψ, hψ⟩ := FramedDeformation.UltrafilterLimit.descend Φ Φ' hsurj hker
  have hcomp : ∀ (w : Pt Ω) (ψ' : Pt R), (∀ i, ψ' (y i) = w (v i)) → w.comp ψ = ψ' :=
    fun w ψ' h => AlgHom.ext fun r => by
      obtain ⟨b, rfl⟩ := hsurj r
      have := AlgHom.congr_fun (key w ψ' h) b
      simp only [AlgHom.comp_apply] at this ⊢
      rw [hψ]; exact this
  refine ⟨ψ, fun i => ?_, hcomp⟩
  refine eq_of_isZariskiDensePoints hD fun w hw => ?_
  obtain ⟨ψ', h'⟩ := hpt w hw
  have := AlgHom.congr_fun (hcomp w ψ' h') (y i)
  simp only [AlgHom.comp_apply] at this
  rw [this, h' i]

end ChangeOfWeight.ZariskiDensePoints
end
end
section

open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing PolarisedDeformation IsLocalRing
open scoped TensorProduct

noncomputable section
namespace ChangeOfWeight.ZariskiDensePoints
variable {l : ℕ} [Fact l.Prime] {E : Cf l}

def psMap (B : CompleteNoetherianLocalAlgebra E) (n : ℕ) (w : Pt B) :
    MvPowerSeries (Fin n) B.R →ₐ[OE E] MvPowerSeries (Fin n) (Ql l) :=
  { toRingHom := MvPowerSeries.map (w : B.R →+* Ql l)
    commutes' := fun o => by
      change MvPowerSeries.map (w : B.R →+* Ql l) (algebraMap (OE E) (MvPowerSeries (Fin n) B.R) o) =
        algebraMap (OE E) (MvPowerSeries (Fin n) (Ql l)) o
      rw [MvPowerSeries.algebraMap_apply, MvPowerSeries.algebraMap_apply, MvPowerSeries.map_C]
      simp }

theorem zariskiDense_powerSeries (fd : FiniteDimensional ℚ_[l] E) (B : CompleteNoetherianLocalAlgebra E) (n : ℕ) (Pr : Pt B → Prop) (hD : IsZariskiDensePoints B Pr) :
    IsZariskiDensePoints (FramedDeformation.PowerSeriesExtension.psC B n) (fun W => Pr (W.comp (FramedDeformation.PowerSeriesExtension.powerSeriesConstants B n))) := by
  intro f hf
  let f' : MvPowerSeries (Fin n) B.R := f
  obtain ⟨d, hd⟩ : ∃ d, MvPowerSeries.coeff d f' ≠ 0 := by
    by_contra h
    push Not at h
    exact hf (MvPowerSeries.ext fun d => (h d).trans (map_zero _).symm)
  obtain ⟨w, hw, hPw⟩ := hD _ hd
  let Φ : Ql l ⊗[OE E] (FramedDeformation.PowerSeriesExtension.psC B n).R →ₐ[Ql l] MvPowerSeries (Fin n) (Ql l) :=
    Algebra.TensorProduct.lift (Algebra.ofId _ _) (psMap B n w) fun _ _ => Commute.all _ _
  have : IsDomain (MvPowerSeries (Fin n) (Ql l)) := NoZeroDivisors.to_isDomain _
  have hP := RingHom.ker_isPrime Φ
  have hΦ : ∀ a r, Φ (a ⊗ₜ r) = algebraMap (Ql l) _ a * psMap B n w r := fun a r => by
    simp only [Φ, Algebra.TensorProduct.lift_tmul]; rfl
  have hc : (1 : Ql l) ⊗ₜ[OE E] f ∉ RingHom.ker Φ := fun h => by
    rw [RingHom.mem_ker, hΦ, map_one, one_mul] at h
    have := congrArg (MvPowerSeries.coeff d) h
    simp [psMap] at this
    exact hw this
  obtain ⟨x, hx1, hx2⟩ := (LocalLiftingRing.dens l E _ fd).2 _ hP _ hc
  have hbar : ∀ a r, LocalLiftingRing.bar x (a ⊗ₜ r) = a * x r := fun a r => by simp [LocalLiftingRing.bar]
  refine ⟨x, ?_, ?_⟩
  · rw [hbar, one_mul] at hx2; exact hx2
  · have e : x.comp (FramedDeformation.PowerSeriesExtension.powerSeriesConstants B n) = w := AlgHom.ext fun b => by
      have hm : (1 : Ql l) ⊗ₜ[OE E] (FramedDeformation.PowerSeriesExtension.powerSeriesConstants B n b) - (w b) ⊗ₜ[OE E] (1 : (FramedDeformation.PowerSeriesExtension.psC B n).R) ∈
          RingHom.ker Φ := by
        rw [RingHom.mem_ker, map_sub, hΦ, hΦ]
        change algebraMap (Ql l) (MvPowerSeries (Fin n) (Ql l)) 1 *
            MvPowerSeries.map (w : B.R →+* Ql l) (MvPowerSeries.C b) -
          algebraMap (Ql l) (MvPowerSeries (Fin n) (Ql l)) (w b) * MvPowerSeries.map (w : B.R →+* Ql l) 1 = 0
        rw [MvPowerSeries.map_C, map_one, map_one, one_mul, mul_one, MvPowerSeries.algebraMap_apply]
        simp
      have := hx1 hm
      rw [RingHom.mem_ker, map_sub, hbar, hbar, one_mul, map_one, mul_one, sub_eq_zero] at this
      exact this
    show Pr (x.comp (FramedDeformation.PowerSeriesExtension.powerSeriesConstants B n))
    rw [e]; exact hPw

end ChangeOfWeight.ZariskiDensePoints
end
end
section

open IsLocalRing CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing PolarisedDeformation FramedDeformation.PowerSeriesExtension

noncomputable section
namespace ChangeOfWeight.ZariskiDensePoints
variable {l : ℕ} [Fact l.Prime] {E : Cf l}

theorem copDomC (B : CompleteNoetherianLocalAlgebra E) (z : FramedDeformation.OPt B) (ι : Type) [Fintype ι] (D : ℕ) (hB : IsDomain B.R)
    (hD : (D + 1 : ℕ) ≤ quotientKrullDim B ⊥) :
    IsDomain (psC B (Fintype.card ι)).R ∧ Function.Injective (powerSeriesConstants B (Fintype.card ι)) ∧
    (D + Fintype.card ι + 1 : ℕ) ≤ quotientKrullDim (psC B (Fintype.card ι)) ⊥ ∧
    (∀ i, (MvPowerSeries.X (Fintype.equivFin ι i) : (psC B (Fintype.card ι)).R) ∈
      maximalIdeal (psC B (Fintype.card ι)).R) ∧
    (yC B (Fintype.card ι) z).comp (powerSeriesConstants B _) = z ∧
    (∀ i, yC B (Fintype.card ι) z (MvPowerSeries.X (Fintype.equivFin ι i)) = 0) ∧
    RingHom.ker (yC B (Fintype.card ι) z) ≤ (RingHom.ker z).map (powerSeriesConstants B (Fintype.card ι)) ⊔
      Ideal.span (Set.range fun i => (MvPowerSeries.X (Fintype.equivFin ι i) : (psC B (Fintype.card ι)).R)) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · change IsDomain (MvPowerSeries (Fin (Fintype.card ι)) B.R)
    exact NoZeroDivisors.to_isDomain _
  · intro a b h
    have := congrArg (MvPowerSeries.constantCoeff (σ := Fin (Fintype.card ι)) (R := B.R)) h
    change MvPowerSeries.constantCoeff (MvPowerSeries.C a) =
      MvPowerSeries.constantCoeff (MvPowerSeries.C b) at this
    simpa using this
  · unfold quotientKrullDim at hD ⊢
    rw [ringKrullDim_eq_of_ringEquiv (RingEquiv.quotientBot _)] at hD ⊢
    change _ ≤ ringKrullDim (MvPowerSeries (Fin (Fintype.card ι)) B.R)
    refine le_trans ?_ (ringKrullDim_add_le_mvPowerSeries B.R _)
    rw [Nat.add_right_comm, Nat.cast_add]
    gcongr
  · intro i; exact LocalLiftingRing.A.mem_max.2 (by simp)
  · refine AlgHom.ext fun b => ?_; change z (MvPowerSeries.constantCoeff (MvPowerSeries.C b)) = z b; simp
  · intro i; change z (MvPowerSeries.constantCoeff (MvPowerSeries.X _)) = 0; simp
  · intro (f : MvPowerSeries (Fin (Fintype.card ι)) B.R) hf
    have hf' : MvPowerSeries.constantCoeff f ∈ RingHom.ker z := hf
    have e : f = (show MvPowerSeries (Fin (Fintype.card ι)) B.R from
        powerSeriesConstants B (Fintype.card ι) (MvPowerSeries.constantCoeff f)) +
        (f - MvPowerSeries.C (MvPowerSeries.constantCoeff f)) := by
      change f = MvPowerSeries.C _ + _; ring
    rw [e]
    exact Ideal.add_mem _ (Ideal.mem_sup_left (Ideal.mem_map_of_mem _ hf'))
      (Ideal.mem_sup_right (xx_le_span_range_X B _ (Fintype.equivFin ι) (LocalLiftingRing.A.sub_constantCoeff_mem_variableIdeal f)))

end ChangeOfWeight.ZariskiDensePoints
end
end
section

open scoped Matrix Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing PolarisedDeformation IsLocalRing NumberField Filter FramedDeformation FramedDeformation.GlobalPatchedRing FramedDeformation.PatchedFullnessStatements FramedDeformation.NearPointGluing

noncomputable section
namespace ChangeOfWeight.ZariskiDensePoints
variable {l : ℕ} [Fact l.Prime] {E : Cf l}

theorem nearMul {κ : Type} [Fintype κ] [DecidableEq κ] {A B : Matrix κ κ (Ql l)}
    (hA : ∀ i j, ‖(A - 1) i j‖ < 1) (hB : ∀ i j, ‖(B - 1) i j‖ < 1) (i j : κ) : ‖(A * B - 1) i j‖ < 1 := by
  have hb : ∀ k j, ‖B k j‖ ≤ 1 := fun k j => by
    have e : B k j = (B - 1) k j + (1 : Matrix κ κ (Ql l)) k j := by simp
    rw [e]
    refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le (hB k j).le ?_)
    rw [Matrix.one_apply]; split_ifs <;> simp
  have e : (A * B - 1) i j = ∑ k, (A - 1) i k * B k j + (B - 1) i j := by
    have : A * B - 1 = (A - 1) * B + (B - 1) := by rw [Matrix.sub_mul, Matrix.one_mul]; abel
    rw [this, Matrix.add_apply, Matrix.mul_apply]
  rw [e]
  refine lt_of_le_of_lt (IsUltrametricDist.norm_add_le_max _ _) (max_lt ?_ (hB i j))
  rcases (Finset.univ : Finset κ).eq_empty_or_nonempty with h | h
  · simp [h]
  · obtain ⟨k, -, hk⟩ := IsUltrametricDist.exists_norm_finsetSum_le_of_nonempty h fun k => (A - 1) i k * B k j
    refine lt_of_le_of_lt hk ?_
    rw [norm_mul]
    calc ‖(A - 1) i k‖ * ‖B k j‖ ≤ ‖(A - 1) i k‖ * 1 := mul_le_mul_of_nonneg_left (hb k j) (norm_nonneg _)
      _ < 1 := by rw [mul_one]; exact hA i k

theorem glueW {m q k : ℕ} (D : GlobalLiftingData l E m) (U : Ultrafilter ℕ) (ex : Fin k → ℕ) (Q : ℕ → TaylorWilesPrimes q) (Z : PatchedRingCoordinates D q k)
    (c₀ : G) (h : ∀ g ∈ Gal D.L, c₀ * g * c₀⁻¹ ∈ Gal D.L) (a : (ℕ → G) → OE E) (ξ₀ : OPt Z.R) (ε : ℝ)
    (B' Ω : CompleteNoetherianLocalAlgebra E) (j : B'.R →ₐ[OE E] Ω.R) (ρ : GaloisSequenceSubgroup₂ D → BlockMatrix₃ m B'.R) (ρc : BlockMatrix₃ m B'.R) (g g' : BlockMatrix₃ m Ω.R)
    (α : FramedPlace D.F D.T → BlockMatrix₃ m Ω.R) (ηv : Fin q → Fin k → B'.R) (Xv : GaloisSequenceSubgroup₂ D → B'.R)
    (hD : D.Ok) (hA : Z.A U) (hC : Z.C U ex Q) (hle : Gal D.L ≤ Gal D.F) (hF : c₀ ∈ Gal D.F) (hn : c₀ ∉ Gal D.L)
    (hsq : c₀ * c₀ = 1) (ha1 : D.pol → D.a c₀ = 1) (ha : ∀ γ, IsUltrafilterLimit U (fun n => D.a (γ n)) (a γ))
    (hR : RigAt D.pol (thC D c₀ h) (fun γ => a γ.1) (tP Z ξ₀) (valueAtConstant Z c₀ ξ₀) ε)
    (hρ : GRep D.pol (thC D c₀ h) (fun γ => algebraMap _ B'.R (a γ.1)) ρ ρc)
    (hnr : ∀ w : Pt B', (∀ γ, Nr ε ((ρ γ).map w) (tP Z ξ₀ γ)) ∧ Nr ε (ρc.map w) (valueAtConstant Z c₀ ξ₀))
    (htr : ∀ γ, (ρ γ).toBlocks₁₁.trace = Xv γ) (hg : IsIdentityComponentMultiplierOne D.pol g) (e1 : g * g' = 1)
    (hgm : ∀ i j, (g - 1) i j ∈ maximalIdeal Ω.R)
    (hα : ∀ v, IsIdentityComponentMultiplierOne D.pol (α v) ∧ ∀ i j, (α v - 1) i j ∈ maximalIdeal Ω.R)
    (W : Pt Ω) (ψ : Pt Z.R) (a1 : ∀ v, (Z.α v).map ψ = 1) (a2 : ∀ i b, ψ (Z.η i b) = W (j (ηv i b)))
    (a4 : ∀ γ, IsSequenceInSubgroup (Gal D.F) γ → Nr ε ((Z.r γ).map ψ) ((Z.r γ).map ξ₀))
    (a5 : ∀ γ : GaloisSequenceSubgroup₂ D, ψ (Z.r γ.1).toBlocks₁₁.trace = W (j (Xv γ))) :
    ∃ (ψ' : Pt Z.R) (K : BlockMatrix₃ m (Ql l)), (∀ γ : GaloisSequenceSubgroup₂ D, (Z.r γ.1).map ψ' = (g * (ρ γ).map j * g').map W) ∧
      (Z.r (cst c₀)).map ψ' = (g * ρc.map j * g').map W ∧ (∀ v, (Z.α v).map ψ' = (α v).map W) ∧
      (∀ i b, ψ' (Z.η i b) = W (j (ηv i b))) ∧ IsIdentityComponentMultiplierOne D.pol K ∧ (∀ i j, ‖(K - 1) i j‖ < 1) ∧
      ∀ γ, IsSequenceInSubgroup (Gal D.F) γ → (Z.r γ).map ψ' * K = K * (Z.r γ).map ψ := by
  have iF : ∀ γ : GaloisSequenceSubgroup₂ D, IsSequenceInSubgroup (Gal D.F) γ.1 := fun γ n => hle (γ.2 n trivial)
  have cF : IsSequenceInSubgroup (Gal D.F) (cst c₀) := fun _ => hF
  have G1 := patchedRingMapShape_holds l E m q k D U Z c₀ h a (Ql l) ψ (fun γ => (a γ.1 : Ql l)) hA hle hF hn hsq ha1 ha
    fun _ => rfl
  have G2 := blockRep_map (W.comp j : B'.R →+* Ql l) hρ
  simp only [RingHom.coe_coe, AlgHom.commutes] at G2
  obtain ⟨κ, k1, k2, k3, k4⟩ := hR _ _ _ _ G1 G2 (fun γ => ⟨a4 _ (iF γ), (hnr (W.comp j)).1 γ⟩) (a4 _ cF)
    (hnr (W.comp j)).2 fun γ => by
      refine (tr_map (ψ : Z.R.R →+* Ql l) _).trans ((a5 γ).trans ?_)
      rw [← htr]; exact (tr_map (W.comp j : B'.R →+* Ql l) _).symm
  have uk := unit_near k2
  obtain ⟨ψ₁, b1, b2, b3⟩ := hC.frm ψ κ (fun _ => 1) k1 k2 fun _ => ⟨identityComponent_one, by simp⟩
  have n1 := near_pt hD.fd W hgm
  have n2 := fun v => near_pt hD.fd W (hα v).2
  have z1 : IsIdentityComponentMultiplierOne D.pol (g.map W) := identityComponent_map_block (W : Ω.R →+* Ql l) hg
  have z2 : ∀ v, IsIdentityComponentMultiplierOne D.pol ((α v).map W) := fun v => identityComponent_map_block (W : Ω.R →+* Ql l) (hα v).1
  obtain ⟨ψ₂, c1, c2, c3⟩ := hC.frm ψ₁ (g.map W) (fun v => (α v).map W) z1 n1 fun v => ⟨z2 v, n2 v⟩
  have e1' : g.map W * g'.map W = 1 := by
    rw [← Matrix.map_mul, e1]; exact Matrix.map_one _ (map_zero W) (map_one W)
  have fin : ∀ γ (X : BlockMatrix₃ m B'.R), IsSequenceInSubgroup (Gal D.F) γ → X.map (W.comp j) * κ = κ * (Z.r γ).map ψ →
      (Z.r γ).map ψ₂ = (g * X.map j * g').map W := fun γ X hγ hX => by
    have s1 : (Z.r γ).map ψ₁ = X.map (W.comp j) := uk.mul_right_cancel ((b1 γ hγ).trans hX.symm)
    rw [Matrix.map_mul, Matrix.map_mul, show (X.map j).map W = X.map (W.comp j) from rfl, ← s1, ← c1 γ hγ,
      Matrix.mul_assoc, e1', Matrix.mul_one]
  refine ⟨ψ₂, g.map W * κ, fun γ => fin _ _ (iF γ) (k3 γ), fin _ _ cF k4, c2, fun i b => by rw [c3, b3, a2],
    identityComponent_mul z1 k1, nearMul n1 k2, fun γ hγ => ?_⟩
  rw [← Matrix.mul_assoc, c1 γ hγ, Matrix.mul_assoc, b1 γ hγ, Matrix.mul_assoc]

end ChangeOfWeight.ZariskiDensePoints
end
end
