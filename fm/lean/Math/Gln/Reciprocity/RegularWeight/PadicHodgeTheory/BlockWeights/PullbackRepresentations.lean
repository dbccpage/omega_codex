import Gln.Functoriality.SmallRank.PadicHodgeTheory.AdmissibleRepresentations.UnramifiedCrystalline
import Gln.Functoriality.SmallRank.PadicHodgeTheory.TameInertiaWeights.EmbeddingsKrasner
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.RankTwoBlocks.WeightIndependence
import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.BlockWeights.ProductInductionLaws
section

open scoped Matrix Kronecker
open CharactersWithLocalConditions AutomorphyLiftingStatement

noncomputable section
namespace DeRhamReciprocity.F
namespace PullbackCrystallineWeights

variable {p : ℕ} [Fact p.Prime]

theorem res_gal (j : Qb →+* PadicHodge.Qp p) (γ g : PadicHodge.Γ p) :
    PadicHodge.res ((γ : PadicHodge.Qp p →+* PadicHodge.Qp p).comp j) g = PadicHodge.res j (γ⁻¹ * g * γ) :=
  AlgEquiv.ext fun x => ((γ : PadicHodge.Qp p →+* PadicHodge.Qp p).comp j).injective (by
    have h := PadicHodge.res_spec ((γ : PadicHodge.Qp p →+* PadicHodge.Qp p).comp j) g x
    rw [h, RingHom.comp_apply, RingHom.comp_apply, PadicHodge.res_spec]
    simp [AlgEquiv.mul_apply])

theorem crys_at (hL : PadicHodge.T.HodgeTateDeRhamProperties p) {m : ℕ} {k : Fld} {P : Ideal Zb} {j : Qb →+* PadicHodge.Qp p}
    {ρ : Rep m (Ol p)} (c : PadicHodge.cris m p k P ρ) (hj : PadicHodge.Ind j P) {H : Subgroup (PadicHodge.Γ p)}
    (o : IsOpen (H : Set (PadicHodge.Γ p))) (le : H ≤ PadicHodge.localGaloisComap j k P) : PadicHodge.Crys H (PadicHodge.localPullbackRep j ρ) :=
  (hL.res m _ H (PadicHodge.localPullbackRep j ρ) (PadicHodge.localPullbackRep j ρ) 1 1 o (fun g hg => by simpa using le hg)
    (fun g _ => by simp)).1 (c.2 j hj)

theorem ht_at (hL : PadicHodge.T.HodgeTateDeRhamProperties p) {m : ℕ} {k : Fld} {P : Ideal Zb} {j : Qb →+* PadicHodge.Qp p}
    {ρ : Rep m (Ol p)} {M : (Qb →+* PadicHodge.Qp p) → Multiset ℤ} (d : PadicHodge.deRhamWithHodgeTateWeights m p k P ρ M) (hj : PadicHodge.Ind j P)
    {H : Subgroup (PadicHodge.Γ p)} (o : IsOpen (H : Set (PadicHodge.Γ p))) (le : H ≤ PadicHodge.localGaloisComap j k P) (γ : PadicHodge.Γ p) :
    PadicHodge.HasHT H (PadicHodge.localPullbackRep j ρ) γ (M ((γ : PadicHodge.Qp p →+* PadicHodge.Qp p).comp j)) := by
  have hj' := LarsenPink.Ind.gal hj γ
  obtain ⟨dr, ht⟩ := d.2 _ hj'
  have R := hL.res m (PadicHodge.localGaloisComap ((γ : PadicHodge.Qp p →+* PadicHodge.Qp p).comp j) k P) H
    (PadicHodge.localPullbackRep ((γ : PadicHodge.Qp p →+* PadicHodge.Qp p).comp j) ρ) (PadicHodge.localPullbackRep j ρ) 1 γ⁻¹ o (fun g hg => by
      refine (LarsenPink.mem_localGaloisSubgroup_iff hj').2 ?_
      rw [res_gal]
      have e : γ⁻¹ * (γ⁻¹⁻¹ * g * γ⁻¹) * γ = g := by group
      rw [e]; exact (LarsenPink.mem_localGaloisSubgroup_iff hj).1 (le hg)) (fun g _ => by
      simp only [PadicHodge.localPullbackRep, res_gal, inv_one, one_mul, mul_one]
      congr 2; group)
  exact ((R.2.2.2.1 (hL.hodgeTateOfDeRham _ _ _ dr)).2 γ _).1 (by rw [mul_inv_cancel]; exact ht)

theorem cast_law (hL : PadicHodge.T.HodgeTateDeRhamProperties p) {a b : ℕ} (h : a = b) {H : Subgroup (PadicHodge.Γ p)} (o : IsOpen (H : Set (PadicHodge.Γ p)))
    (τ : PadicHodge.LRep p a) (ρ : PadicHodge.LRep p b)
    (e : ∀ g ∈ H, (ρ g).val = Matrix.reindex (finCongr h) (finCongr h) (τ g).val) :
    (PadicHodge.Crys H τ → PadicHodge.Crys H ρ) ∧ (PadicHodge.IsHodgeTateLocal H τ → ∀ γ M, PadicHodge.HasHT H τ γ M → PadicHodge.HasHT H ρ γ M) := by
  subst h
  have R := hL.res a H H τ ρ 1 1 o (fun g hg => by simpa using hg)
    (fun g hg => Units.ext (by simpa using e g hg))
  exact ⟨R.1, fun ht γ M hM => ((R.2.2.2.1 ht).2 γ M).1 (by simpa using hM)⟩

end PullbackCrystallineWeights
end DeRhamReciprocity.F
end
end
section

open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial
open AutomorphicRepresentationsGL (Cusp)

noncomputable section
namespace DeRhamReciprocity.F
namespace TensorBlockClusters
open PolarisedDeformation hiding IsAttachedIntegerExponent hp hf Rg Known Out Res HasCongruentHeckePolynomials
open InducedTensorData InducedTensorStatements₂ InducedCharacterWeights PotentiallyCrystallineClusters

theorem blkW_holds : TensorConjugateToCrystallineBlockSum := by
  intro p n _ ι K Y e μ r b d W hn hI hW hpc P j hP hp hj
  have hL := PadicHodge.local_admissibility_laws p
  obtain ⟨k₀, le₀, fd₀, c₀⟩ := (d.pcr P hP hp).1
  have dr := (d.pcr P hP hp).2
  have hjs : ∀ i, PadicHodge.Ind (j.comp (d.σ' i : Qb →+* Qb)) ((d.σ' i)⁻¹ • P) := fun i => LarsenPink.Ind.comp hj _
  have pc := fun i => d.potCrystallineCharacter _ (PadicHodge.Ind.max (hjs i)) (LarsenPink.Ind.mem (hjs i))
  choose k₁ le₁ fd₁ c₁ using fun i => (pc i).1
  obtain ⟨kM, leM, fdM, -⟩ := (d.potCrystallineCharacter P hP hp).1
  let H₁ : Subgroup (PadicHodge.Γ p) := ⨅ i, PadicHodge.localGaloisComap (j.comp (d.σ' i : Qb →+* Qb)) (k₁ i) ((d.σ' i)⁻¹ • P)
  have o₁ : IsOpen (H₁ : Set (PadicHodge.Γ p)) := by
    rw [Subgroup.coe_iInf]
    exact isOpen_iInter_of_finite fun i => by
      have := fd₁ i
      exact LarsenPink.isOpen_localGaloisSubgroup (hjs i) (k₁ i)
  have := fd₀
  have := fdM
  refine ⟨PadicHodge.localGaloisComap j k₀ P ⊓ PadicHodge.localGaloisComap j kM P ⊓ H₁, 1, fun i => KroneckerTwistIntegrality.rho j r d.θ' (d.σ' i),
    ((LarsenPink.isOpen_localGaloisSubgroup hj k₀).inter (LarsenPink.isOpen_localGaloisSubgroup hj kM)).inter o₁, fun g hg => ?_, fun g hg => ?_,
    fun H o le i => ?_⟩
  · exact (LarsenPink.mem_localGaloisSubgroup_iff hj).2 (Gal_anti le₀ ((LarsenPink.mem_localGaloisSubgroup_iff hj).1 hg.1.1))
  · rw [Units.val_one, inv_one, Units.val_one, one_mul, mul_one]
    exact KroneckerTwistIntegrality.blk_eq j r W hI d.galL' (fun i => (d.mem' i).1) d.reps' g
      (Gal_anti leM ((LarsenPink.mem_localGaloisSubgroup_iff hj).1 hg.1.2))
  · have lr : H ≤ PadicHodge.localGaloisComap j k₀ P := fun g hg => (le hg).1.1
    have lrL : H ≤ PadicHodge.localGaloisComap j d.L P := fun g hg => (LarsenPink.mem_localGaloisSubgroup_iff hj).2 (Gal_anti le₀ ((LarsenPink.mem_localGaloisSubgroup_iff hj).1 (lr hg)))
    have lri : H ≤ PadicHodge.localGaloisComap (j.comp (d.σ' i : Qb →+* Qb)) (k₁ i) ((d.σ' i)⁻¹ • P) := fun g hg =>
      Subgroup.mem_iInf.1 (le hg).2 i
    have lrM : H ≤ PadicHodge.localGaloisComap (j.comp (d.σ' i : Qb →+* Qb)) d.M' ((d.σ' i)⁻¹ • P) := fun g hg =>
      (LarsenPink.mem_localGaloisSubgroup_iff (hjs i)).2 (Gal_anti (le₁ i) ((LarsenPink.mem_localGaloisSubgroup_iff (hjs i)).1 (lri hg)))
    have cr := PullbackCrystallineWeights.crys_at hL c₀ hj o lr
    have cri := PullbackCrystallineWeights.crys_at hL (c₁ i) (hjs i) o lri
    have T := hL.tens n 1 H _ _ (KroneckerTwistIntegrality.tau j r d.θ' (d.σ' i)) fun g _ => KroneckerTwistIntegrality.tau_kron j r d.θ' (d.σ' i) g
    have h₁ := hL.hodgeTateOfDeRham _ _ _ (hL.cris_dR _ _ _ cr)
    have h₂ := hL.hodgeTateOfDeRham _ _ _ (hL.cris_dR _ _ _ cri)
    have X := PullbackCrystallineWeights.cast_law hL (Nat.mul_one n) o (KroneckerTwistIntegrality.tau j r d.θ' (d.σ' i)) (KroneckerTwistIntegrality.rho j r d.θ' (d.σ' i))
      fun g _ => KroneckerTwistIntegrality.rho_val j r d.θ' (d.σ' i) g
    refine ⟨X.1 (T.1 cr cri), KroneckerTwistIntegrality.integral_local_rho H j r d.θ' (d.σ' i), fun γ => ?_⟩
    have a₁ := PullbackCrystallineWeights.ht_at hL dr hj o lrL γ
    have a₂ := PullbackCrystallineWeights.ht_at hL (pc i).2 (hjs i) o lrM γ
    exact X.2 (T.2.2 h₁ h₂).1 γ _ ((T.2.2 h₁ h₂).2 γ _ _ a₁ a₂)

end TensorBlockClusters
end DeRhamReciprocity.F

end
end
