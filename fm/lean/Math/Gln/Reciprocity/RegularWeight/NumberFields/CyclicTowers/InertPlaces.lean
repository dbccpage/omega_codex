import Gln.Functoriality.SmallRank.AutomorphicForms.TowerBaseChange.PrincipalSeriesQuadraticStep
import Gln.Functoriality.SmallRank.NumberFields.PlacesInExtensions.CyclicPrimeDegree
import Gln.Functoriality.SmallRank.ClassFieldTheory.CyclicExtensions.PrescribedQuadraticCharacter
import Gln.Functoriality.SmallRank.NumberFields.Towers.CMFields
import Gln.Functoriality.SmallRank.GaloisRepresentations.SingleFactorLifting.LocalExactness
import Gln.Functoriality.SmallRank.NumberFields.QuadraticCMExtensions.Existence
import Gln.Functoriality.SmallRank.NumberFields.QuadraticCMExtensions.SplitAndUnramifiedPlaces
import Gln.Functoriality.SmallRank.ClassFieldTheory.CyclicExtensions.LocalComponents
import Gln.Functoriality.SmallRank.AutomorphicForms.QuadraticInduction.CharacterLPolynomials
import Gln.Functoriality.SmallRank.LFunctions.EpsilonFactors.MackeyDecomposition
import Gln.Functoriality.SmallRank.ClassFieldTheory.HeckeCharacters.Parameters
import Gln.Functoriality.SmallRank.LFunctions.GammaFactors.ClassScalarProduct
section

open CharactersWithLocalConditions AutomorphyLiftingStatement NumberField IsDedekindDomain
open scoped Classical Pointwise
open AutomorphicRepresentationsGL (CycExt incl)

noncomputable section
namespace DeRhamReciprocity.W
namespace InertUnramifiedPlaces
open PolarisedDeformation

variable {k k' : Fld} [NumberField k] [NumberField k'] {d : ℕ} {s : G} {σ : k' ≃+* k'} {η : AutomorphicRepresentationsGL.Hecke k}

theorem set_single (C : CycExt k k' d s σ η) {v : AutomorphicTensorProduct.Pl k} {w : AutomorphicTensorProduct.Pl k'} (hv : BaseChangeAndInduction.ov C.le v = {w}) :
    {w' | AutomorphicTensorProduct.und C.le w' = v} = {w} := by
  ext w'
  simp only [Set.mem_setOf_eq, Set.mem_singleton_iff]
  rw [← AutomorphicTensorProduct.mem_placesOver₅, hv, Finset.mem_singleton]

theorem unr_single (C : CycExt k k' d s σ η) {v : AutomorphicTensorProduct.Pl k} {w : AutomorphicTensorProduct.Pl k'} (hv : BaseChangeAndInduction.ov C.le v = {w}) :
    AutomorphicTensorProduct.UnrIn C.le v ↔ AutomorphicTensorProduct.fd C.le w = k.relfinrank k' := by
  unfold AutomorphicTensorProduct.UnrIn
  rw [set_single C hv, finsum_mem_singleton]

theorem absNorm_conjugatePlace {K : Fld} [NumberField K] [IsCMField K] (u : AutomorphicTensorProduct.Pl K) :
    Ideal.absNorm (AutomorphicTensorProduct.cv u).asIdeal = Ideal.absNorm u.asIdeal := by
  have := AutomorphicTensorProduct.qv_conjPlace_eq u
  unfold SymplecticTransfer.qv at this
  exact_mod_cast this

theorem not_splitIn_and_unrIn_conjugate [IsCMField k] [IsCMField k'] (C : CycExt k k' d s σ η) (hd : d.Prime) {v : AutomorphicTensorProduct.Pl k}
    (hn : ¬ AutomorphicTensorProduct.SplitIn C.le v) (hu : AutomorphicTensorProduct.UnrIn C.le v) :
    ¬ AutomorphicTensorProduct.SplitIn C.le (AutomorphicTensorProduct.cv v) ∧ AutomorphicTensorProduct.UnrIn C.le (AutomorphicTensorProduct.cv v) := by
  obtain ⟨w, hw⟩ := (BaseChangeAndInduction.not_splitIn_iff_placesOver_eq_singleton AutomorphicTensorProduct.places C hd v).1 hn
  have hw' := AutomorphicTensorProduct.ov_conjPlace_eq_singleton C hw
  refine ⟨(BaseChangeAndInduction.not_splitIn_iff_placesOver_eq_singleton AutomorphicTensorProduct.places C hd _).2 ⟨_, hw'⟩, (unr_single C hw').2 ?_⟩
  rw [← (unr_single C hw).1 hu]
  unfold AutomorphicTensorProduct.fd
  rw [AutomorphicTensorProduct.placeBelow_conjPlace, absNorm_conjugatePlace, absNorm_conjugatePlace]

theorem at_P (C : CycExt k k' d s σ η) (hd : d.Prime) {P : Ideal Zb} (hP : P.IsMaximal)
    (hn : ¬ AutomorphicTensorProduct.SplitIn C.le (pt k P hP).v) (hu : AutomorphicTensorProduct.UnrIn C.le (pt k P hP).v) :
    Ine P ⊓ Gal k ≤ Gal k' ∧ (∀ g ∈ Gal k, ∃ h ∈ Gal k', h⁻¹ * g ∈ loc k P) ∧
      GaloisComparison.qq k' P = GaloisComparison.qq k P ^ d := by
  haveI := hP
  have : Fact d.Prime := ⟨hd⟩
  refine ⟨BaseChangeAndInduction.Q.inertia_inf_le_of_unramifiedIn C.le hu rfl, ?_, ?_⟩
  · obtain ⟨ξ, hξ, -⟩ := C.hom
    have hg : ∃ x ∈ loc k P, x ∉ Gal k' := by
      by_contra hc
      push_neg at hc
      apply hn
      refine (PolarisedDeformation.ke.splitIn_iff k k' P hP C.le).2 fun g hg y hy => ?_
      obtain ⟨hD, hyk⟩ := Subgroup.mem_inf.1 hy
      have e1 : g * (g⁻¹ * y * g) * g⁻¹ = y := by group
      have hD' : g⁻¹ * y * g ∈ Dec P := (PolarisedDeformation.ke.dec_conj g (g⁻¹ * y * g) P).1 (by rw [e1]; exact hD)
      have h1 : g⁻¹ * y * g ∈ loc k P :=
        Subgroup.mem_inf.2 ⟨hD', mul_mem (mul_mem (inv_mem hg) hyk) hg⟩
      have := (BaseChangeAndInduction.Q.galOver C).2 g hg _ (hc _ h1)
      rwa [e1] at this
    obtain ⟨x, hx, hx'⟩ := hg
    have xk : x ∈ Gal k := (Subgroup.mem_inf.1 hx).2
    intro g gk
    have a0 : Multiplicative.toAdd (ξ ⟨x, xk⟩) ≠ 0 := fun e =>
      hx' ((hξ ⟨x, xk⟩).1 (by rw [← ofAdd_toAdd (ξ _), e]; rfl))
    have e : ξ ⟨x, xk⟩ ^ (Multiplicative.toAdd (ξ ⟨g, gk⟩) * (Multiplicative.toAdd (ξ ⟨x, xk⟩))⁻¹).val =
        ξ ⟨g, gk⟩ := by
      apply Multiplicative.toAdd.injective
      rw [toAdd_pow, nsmul_eq_mul, ZMod.natCast_zmod_val, mul_assoc, inv_mul_cancel₀ a0, mul_one]
    set i := (Multiplicative.toAdd (ξ ⟨g, gk⟩) * (Multiplicative.toAdd (ξ ⟨x, xk⟩))⁻¹).val
    refine ⟨g * (x ^ i)⁻¹, ?_, ?_⟩
    · have := (hξ (⟨g, gk⟩ * ((⟨x, xk⟩ : Gal k) ^ i)⁻¹)).1 (by rw [map_mul, map_inv, map_pow, e, mul_inv_cancel])
      simpa using this
    · have e2 : (g * (x ^ i)⁻¹)⁻¹ * g = x ^ i := by group
      rw [e2]
      exact (loc k P).pow_mem hx i
  · rw [PolarisedDeformation.b6b.residueCard_eq_pow_fd C.le hP]
    obtain ⟨w, hw⟩ := (BaseChangeAndInduction.not_splitIn_iff_placesOver_eq_singleton AutomorphicTensorProduct.places C hd _).1 hn
    have hw0 : (pt k' P hP).v = w := by
      have := AutomorphicTensorProduct.mem_placesOver₅.2 (PolarisedDeformation.ke.under_place_point_of_le k k' P hP C.le)
      rw [hw] at this
      exact Finset.mem_singleton.1 this
    rw [hw0, (unr_single C hw).1 hu, AutomorphicTensorProduct.relfinrank_cyc C hd]

end InertUnramifiedPlaces
end DeRhamReciprocity.W
end
end
section

open CharactersWithLocalConditions AutomorphyLiftingStatement NumberField IsDedekindDomain
open scoped Classical Pointwise
open AutomorphicRepresentationsGL (CycExt incl)

noncomputable section
namespace DeRhamReciprocity.W
namespace InertPlacesCyclicStep
open PolarisedDeformation

theorem main (ℓ : ℕ) (L Y : Fld) (S : Finset ℕ) (hℓ : ℓ.Prime) (hL : Fd L) (fY : FiniteDimensional ℚ Y)
    (leY : L ≤ Y) (gY : GalOver (kp L) Y) (hS : ∀ P : Ideal Zb, P.IsMaximal → ¬ Off S P → Spl L P) :
    ∃ L', Step ℓ L L' ∧ LinearlyDisjointFromGalois L L' Y ∧ ∀ P : Ideal Zb, P.IsMaximal → ¬ Off S P →
      Ine P ⊓ Gal L ≤ Gal L' ∧ (∀ g ∈ Gal L, ∃ h ∈ Gal L', h⁻¹ * g ∈ loc L P) ∧
        GaloisComparison.qq L' P = GaloisComparison.qq L P ^ ℓ := by
  haveI := hL.1.fd
  haveI := CharactersWithLocalConditions.nf L
  obtain ⟨cmL, uL⟩ := fd_cm L hL
  have : Fact ℓ.Prime := ⟨hℓ⟩
  obtain ⟨B₁, hB₁⟩ := CharactersWithLocalConditions.exists_places L (S.filter Nat.Prime) (fun p hp => (Finset.mem_filter.1 hp).2)
  let f : AutomorphicTensorProduct.Pl L → AutomorphicTensorProduct.Pl L := fun v => Classical.epsilon fun w => w = v ∨ w = AutomorphicTensorProduct.cv v
  have f_mem : ∀ v, f v = v ∨ f v = AutomorphicTensorProduct.cv v := fun v =>
    Classical.epsilon_spec (p := fun w => w = v ∨ w = AutomorphicTensorProduct.cv v) ⟨v, Or.inl rfl⟩
  have integral_graded_convolution : ∀ v, f (AutomorphicTensorProduct.cv v) = f v := fun v => by
    show Classical.epsilon _ = Classical.epsilon _
    congr 1
    funext w
    rw [AutomorphicTensorProduct.conjPlace_conjPlace₂]
    exact propext or_comm
  let R := B₁.filter fun v => f v = v
  have hsplit : ∀ v ∈ B₁, AutomorphicTensorProduct.Split v := fun v hv => by
    obtain ⟨p, hp, hpv⟩ := (hB₁ v).1 hv
    have hP := (WeilDeligneTheory.ptV L v).max
    have e : (pt L (WeilDeligneTheory.ptV L v).P hP).v = v := HeightOneSpectrum.ext (WeilDeligneTheory.ptV L v).ov
    have off : ¬ Off S (WeilDeligneTheory.ptV L v).P := fun o => o p (Finset.mem_filter.1 hp).1 (Finset.mem_filter.1 hp).2
      ((CharactersWithLocalConditions.nat_mem_under L _ p).1 (by rw [← e] at hpv; exact hpv))
    rw [← e]
    exact (PolarisedDeformation.ke.spl_iff L _ hP).1 (hS _ hP off)
  have cvB : ∀ v ∈ B₁, AutomorphicTensorProduct.cv v ∈ B₁ := fun v hv => by
    obtain ⟨p, hp, hpv⟩ := (hB₁ v).1 hv
    refine (hB₁ _).2 ⟨p, hp, ?_⟩
    rw [AutomorphicTensorProduct.conjPlace_asIdeal_eq_comap, Ideal.mem_comap, map_natCast]
    exact hpv
  have cvR : ∀ v ∈ R, AutomorphicTensorProduct.cv v ∉ R := fun v hv c' => by
    have a := (Finset.mem_filter.1 hv).2
    have b := (Finset.mem_filter.1 c').2
    rw [integral_graded_convolution, a] at b
    exact hsplit v (Finset.mem_filter.1 hv).1 b.symm
  let c : ℂ := Complex.exp (2 * Real.pi * Complex.I / ℓ)
  have pr : IsPrimitiveRoot c ℓ := Complex.isPrimitiveRoot_exp ℓ hℓ.ne_zero
  let z : AutomorphicTensorProduct.Pl L → ℂ := fun u =>
    Classical.choose (BaseChangeAndInduction.QuadraticCharacterInduction.exists_q (WeilDeligneTheory.ptV L u) (c := c) (Complex.exp_ne_zero _))
  have hz : ∀ u, ((SymplecticTransfer.qv (WeilDeligneTheory.ptV L u).v : ℝ) : ℂ) ^ (-(z u)) = c := fun u =>
    Classical.choose_spec (BaseChangeAndInduction.QuadraticCharacterInduction.exists_q (WeilDeligneTheory.ptV L u) (c := c) (Complex.exp_ne_zero _))
  have pw : ∀ u, (BaseChangeAndInduction.nu (WeilDeligneTheory.ptV L u) (z u)) ^ ℓ = 1 := fun u => by
    have pr' := pr
    rw [← hz u] at pr'
    exact MonoidHom.ext fun a => Units.ext (by
      show (((BaseChangeAndInduction.nu (WeilDeligneTheory.ptV L u) (z u) a) ^ ℓ : ℂˣ) : ℂ) = 1
      rw [Units.val_pow_eq_pow_val, BaseChangeAndInduction.QuadraticCharacterInduction.nu_apply, ← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul, zpow_natCast,
        pr'.pow_eq_one, one_zpow])
  have n1 : ∀ u, BaseChangeAndInduction.nu (WeilDeligneTheory.ptV L u) (z u) ≠ 1 := fun u c' => by
    have pr' := pr
    rw [← hz u] at pr'
    exact pr'.ne_one hℓ.one_lt (BaseChangeAndInduction.QuadraticCharacterInduction.nu_eq_one.1 c')
  let η : ∀ u : AutomorphicTensorProduct.Pl L, BaseChangeAndInduction.Chr (WeilDeligneTheory.ptV L u) := fun u => if u ∈ R then BaseChangeAndInduction.nu (WeilDeligneTheory.ptV L u) (z u) else 1
  have ηR : ∀ u ∈ R, η u = BaseChangeAndInduction.nu (WeilDeligneTheory.ptV L u) (z u) := fun u h => if_pos h
  have gYL : GalOver L Y := ⟨leY, fun g hg h hh => gY.2 g (Gal_anti hL.1.le hg) h hh⟩
  obtain ⟨L', _, _, s, σ, ξ, C, ok, dj, hξ⟩ := AutomorphicTensorProduct.grunwaldWangPrimeDegreeSplit_holds L ℓ Y R η uL hℓ fY gYL fun w hw => by
    rw [ηR w hw]
    exact ⟨BaseChangeAndInduction.nu_cont _, pw w, fun _ => ⟨hsplit w (Finset.mem_filter.1 hw).1, cvR w hw⟩⟩
  have atR : ∀ v ∈ R, ¬ AutomorphicTensorProduct.SplitIn C.le v ∧ AutomorphicTensorProduct.UnrIn C.le v := fun v hv => by
    have l1 : BaseChangeAndInduction.lch ξ v = BaseChangeAndInduction.nu _ (z v) := (hξ v hv).trans (ηR v hv)
    refine ⟨fun c' => n1 v (by rw [← l1]; exact (BaseChangeAndInduction.splitIn_iff AutomorphicTensorProduct.places C hℓ v).1 c'), ?_⟩
    exact (AutomorphicTensorProduct.places L L' ℓ s σ ξ C hℓ v).2.2.2.1.2
      ((ClassFieldsTheory.D.cond_zero (AutomorphicRepresentationsGL.Hecke.loc_cont ξ _)).2 (BaseChangeAndInduction.QuadraticCharacterInduction.unr_iff.1 ⟨z v, l1⟩))
  refine ⟨L', PolarisedDeformation.step_of_cyc C hℓ ok hL, dj, fun P hP off => ?_⟩
  let v : AutomorphicTensorProduct.Pl L := (pt L P hP).v
  have vB : v ∈ B₁ := by
    obtain ⟨p, hpS, hpp, hpP⟩ : ∃ p ∈ S, p.Prime ∧ (p : Zb) ∈ P := by
      by_contra h
      push_neg at h
      exact off fun p hp pp => h p hp pp
    exact (hB₁ _).2 ⟨p, Finset.mem_filter.2 ⟨hpS, hpp⟩, (CharactersWithLocalConditions.nat_mem_under L P p).2 hpP⟩
  have key : ¬ AutomorphicTensorProduct.SplitIn C.le v ∧ AutomorphicTensorProduct.UnrIn C.le v := by
    rcases f_mem v with e | e
    · exact atR _ (Finset.mem_filter.2 ⟨vB, e⟩)
    · have m : AutomorphicTensorProduct.cv v ∈ R := Finset.mem_filter.2 ⟨cvB _ vB, by rw [integral_graded_convolution, e]⟩
      obtain ⟨a, b⟩ := atR _ m
      have := InertUnramifiedPlaces.not_splitIn_and_unrIn_conjugate C hℓ a b
      rwa [AutomorphicTensorProduct.conjPlace_conjPlace₂] at this
  exact InertUnramifiedPlaces.at_P C hℓ hP key.1 key.2

end InertPlacesCyclicStep
end DeRhamReciprocity.W
end
end
