import Gln.Reciprocity.RegularWeight.AutomorphicForms.TaylorWilesLevel.DeepLevelOperators
import Gln.Reciprocity.RegularWeight.Statements.LocalGlobalCompatibility.HeckeRingsGaloisPoints
import Gln.Reciprocity.RegularWeight.PadicGroups.Parahorics.TaylorWilesParahoric
import Gln.Reciprocity.RegularWeight.AutomorphicForms.QuasiSplitUnitary.SphericalOperators
import Gln.Reciprocity.RegularWeight.HeckeAlgebras.CosetSums.UOperators
import Gln.Reciprocity.RegularWeight.HeckeAlgebras.SatakeMaps.LocalHeckeOperators
import Gln.Reciprocity.RegularWeight.AutomorphicForms.BoundaryFaces.OrbitDecomposition
import Gln.Functoriality.SmallRank.TraceFormula.OrbitalIntegrals.MatrixIntegrality
import Gln.Functoriality.SmallRank.RealGroups.SymmetricSpaces.GroupActions
import Gln.Functoriality.SmallRank.AutomorphicForms.UnitaryU22.Defs
import Gln.Functoriality.SmallRank.Adeles.AdelicGroups.LocalField
section
open NumberField MvPolynomial
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open CharactersWithLocalConditions WeilDeligneTheory
open AutomorphyLiftingStatement hiding Pl
set_option linter.unusedVariables false
open scoped Classical
noncomputable section
namespace WeightedShifting
namespace DeepLevelFlagStatements
def FlagStabiliserKilledByPower : Prop := ∀ n B : ℕ, ∃ e : ℕ, ∀ (F : Fld) [NumberField F] [IsCMField F] (p : ℕ) [Fact p.Prime] (q M k : ℕ)
  (S : Finset (Pl F)) (m m' : Pl F → ℕ) (w : Fin q → Pl F) (ϖ u : ∀ i, (Fv F (w i))ˣ) (Pq : Fin q → Ideal Zb) (φ τ : Fin q → G)
  (a : (levelTaylorWiles p n q M S w).Act (HeckeRingGLTaylorWiles p n q (addTaylorWilesPlaces S w))) (Γ : Subgroup (ArithmeticGroupCohomology.GLq F n)) (Fl : Finset (Submodule F (Fin n → F)))
  (A' : (hyperspecialAwayLevel p n (addTaylorWilesPlaces S w)).Act (HeckeRingGLAwayS p n (addTaylorWilesPlaces S w))) (I₃ : Ideal (HeckeRingGLAwayS p n (addTaylorWilesPlaces S w))),
  (∀ v ∈ S, cP v ∈ S) → IsTaylorWilesData S M w ϖ u Pq φ τ → IsHeckeActionGLTaylorWiles ϖ u a → IsSphG p A' → cong n S m' ≤ Γ → Γ ≤ cong n S m →
  (∀ i, m' (w i) = 1 ∧ m' (cP (w i)) = 1) → KillsFaceCohomology A' m' k B I₃ →
  Fl.Nonempty → (∀ W ∈ Fl, W ≠ ⊤ ∧ W ≠ ⊥) → (∀ W ∈ Fl, ∀ W' ∈ Fl, W ≤ W' ∨ W' ≤ W) → ∀ j ≤ B,
  Kills ((I₃.map (rename Sum.inl) : Ideal (HeckeRingGLTaylorWiles p n q (addTaylorWilesPlaces S w))) ^ e) (groupCohomology (Rep.res (IntegralDuality.subspaceFamilyStabilizer ((IntegralDuality.stdRep F (Fin n)).comp Γ.subtype) ↑Fl).subtype
      (AutomorphicCohomology.coefficientModule a (1 : Representation (Ol p) Γ (Ok p k)) ((ArithmeticGroupCohomology.rationalToAdelicGL₅ F n).comp Γ.subtype))) j)
def NormalSubgroupPowerAnnihilation : Prop := ∀ (F : Fld) [NumberField F] (n : ℕ) (Λ T N : Type) [CommRing Λ] [CommRing T] [Algebra Λ T]
  [AddCommGroup N] [Module Λ N] (L : ArithmeticGroupCohomology.Level Λ (ArithmeticGroupCohomology.GLa F n)) (a : L.Act T) (Γ C : Subgroup (ArithmeticGroupCohomology.GLq F n)) (I : Ideal T) (j : ℕ),
  Γ ≤ C → (Γ.subgroupOf C).Normal →
  (∀ b ≤ j, Kills I (AutomorphicCohomology.coefficientCohomology a (1 : Representation Λ Γ N) ((ArithmeticGroupCohomology.rationalToAdelicGL₅ F n).comp Γ.subtype) b)) →
  Kills (I ^ (j + 1)) (AutomorphicCohomology.coefficientCohomology a (1 : Representation Λ C N) ((ArithmeticGroupCohomology.rationalToAdelicGL₅ F n).comp C.subtype) j)
end DeepLevelFlagStatements
end WeightedShifting
end
end
section
open NumberField MvPolynomial
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open CharactersWithLocalConditions WeilDeligneTheory
open AutomorphyLiftingStatement hiding Pl
set_option linter.unusedVariables false
open scoped Classical
noncomputable section
namespace WeightedShifting
namespace KillingProductQuotient
theorem killProdX {T M : Type} [CommRing T] [AddCommGroup M] [Module T M] (P : Submodule T M) (A B C : Ideal T) (a b : ℕ)
    (hI : ∀ t ∈ (A * B) ^ a, ∀ z ∈ P, t • z = 0) (hB : ∀ t ∈ (A * C) ^ b, ∀ z : M, t • z ∈ P) :
    ∀ t ∈ (A * B * C) ^ (a + b), ∀ z : M, t • z = 0 := by
  have hle : (A * B * C) ^ (a + b) ≤ Module.annihilator T M := by
    calc (A * B * C) ^ (a + b) = (A * B * C) ^ a * (A * B * C) ^ b := pow_add _ _ _
      _ ≤ (A * B) ^ a * (A * C) ^ b :=
          Ideal.mul_mono (Ideal.pow_right_mono Ideal.mul_le_left a)
            (Ideal.pow_right_mono ((mul_right_comm A B C).le.trans Ideal.mul_le_left) b)
      _ ≤ Module.annihilator T M := Ideal.mul_le.2 fun r hr s hs =>
          Module.mem_annihilator.2 fun z => by rw [mul_smul]; exact hI r hr _ (hB s hs z)
  intro t ht z
  exact Module.mem_annihilator.1 (hle ht) z
theorem intoOfQuot {T M : Type} [CommRing T] [AddCommGroup M] [Module T M] (P : Submodule T M) (I : Ideal T)
    (h : ∀ t ∈ I, ∀ x : M ⧸ P, t • x = 0) : ∀ t ∈ I, ∀ z : M, t • z ∈ P := by
  intro t ht z
  have := h t ht (Submodule.Quotient.mk z)
  rwa [← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero] at this
theorem killsMono {T M : Type} [CommRing T] [AddCommGroup M] [Module T M] (I J : Ideal T) (h : J ≤ I)
    (hk : ∀ t ∈ I, ∀ z : M, t • z = 0) : ∀ t ∈ J, ∀ z : M, t • z = 0 := fun t ht z => hk t (h ht) z
theorem congEq {F : Fld} [NumberField F] [IsCMField F] (n : ℕ) (S : Finset (Pl F)) (m m' : Pl F → ℕ)
    (h : ∀ v ∈ S, m v = m' v) : cong n S m = cong n S m' := by
  unfold cong
  refine iInf_congr fun v => iInf_congr fun hv => ?_
  rw [h v hv]
end KillingProductQuotient
end WeightedShifting
end
end
section
open NumberField MvPolynomial
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open CharactersWithLocalConditions WeilDeligneTheory
open AutomorphyLiftingStatement hiding Pl
set_option linter.unusedVariables false
open scoped Classical
noncomputable section
namespace WeightedShifting
namespace DeepLevelAssembly
theorem deepX_of_flagStabiliserKilledByPower (n : ℕ) (hI : DeepLevelInteriorClasses n) (hB : IntegralDuality.BdK) (hF : DeepLevelFlagStatements.FlagStabiliserKilledByPower) (hN : DeepLevelFlagStatements.NormalSubgroupPowerAnnihilation) : DeepLevelAllClasses n := by
  intro d B q
  obtain ⟨N₁, h₁⟩ := hI d B q
  obtain ⟨e, he⟩ := hF n B
  refine ⟨(N₁ + e * 2 ^ n) * (B + 1), ?_⟩
  intro E F _ _ p _ ι E₀ S hE hd hb hBs hS hp m₀ hm₀ e' w ϖ u Pq φ τ htw
  obtain ⟨bad, hbad⟩ := h₁ E F p ι E₀ S hE hd hb hBs hS hp m₀ hm₀ e' w ϖ u Pq φ τ htw
  refine ⟨bad, ?_⟩
  intro ℓ hℓ hnb hsp k m hm hk a ha
  have h₃ := hbad ℓ hℓ hnb hsp k m hm hk a ha
  beta_reduce at h₃ ⊢
  obtain ⟨Γ, m', J, hJ, x, hΓ, hnorm, hcong, hmm, hoff, hxu, hx⟩ := h₃
  have hcS : ∀ v ∈ S, cP v ∈ S := fun v hv => (hS v hv).2
  refine ⟨fun v => if v ∈ S then m' v else 1, J, hJ, x, ?_, ?_, hxu, ?_⟩
  · intro v hv
    have hvS : v ∈ S := hp hv
    simp only [if_pos hvS]
    exact (hk v hv).trans (hmm v)
  · intro v hv
    by_cases hvS : v ∈ S
    · simp only [if_pos hvS, hoff v hv]
    · simp only [if_neg hvS]
  · intro A' I₃ hA' hFK j hj
    have hcong' : cong n S (fun v => if v ∈ S then m' v else 1) ≤ Γ := by
      rw [KillingProductQuotient.congEq n S _ m' (fun v hv => if_pos hv)]; exact hcong
    have hw1 : ∀ i, (fun v => if v ∈ S then m' v else 1) (w i) = 1 ∧
        (fun v => if v ∈ S then m' v else 1) (cP (w i)) = 1 := by
      intro i
      have h1 : w i ∉ S := (htw.off i).1
      have h2 : cP (w i) ∉ S := fun h => h1 (by have h3 := hcS _ h; rwa [UnitaryLift.conjPlace_conjPlace₆] at h3)
      exact ⟨if_neg h1, if_neg h2⟩
    have hall : ∀ b ≤ B, Kills ((genericElementIdeal p n q (addTaylorWilesPlaces S w) ℓ * (scaledVanishingIdeal x).map (satakeTaylorWiles p n q (addTaylorWilesPlaces S w) w 0) *
        I₃.map (rename Sum.inl)) ^ (N₁ + e * 2 ^ n)) (TaylorWilesLevelCohomology a Γ k b) := by
      intro b hb'
      have hbd := (hB (↥F) (↥Γ) (Fin n → ↥F) (HeckeRingGLTaylorWiles p n q (addTaylorWilesPlaces S w)) ((IntegralDuality.stdRep F (Fin n)).comp Γ.subtype) (IntegralDuality.InvariantSubspaceFamily.prop _)
        (AutomorphicCohomology.coefficientModule a (1 : Representation (Ol p) Γ (Ok p k)) ((ArithmeticGroupCohomology.rationalToAdelicGL₅ F n).comp Γ.subtype))
        ((I₃.map (rename Sum.inl) : Ideal (HeckeRingGLTaylorWiles p n q (addTaylorWilesPlaces S w))) ^ e) n b
        (fun W _ => (Submodule.finrank_le W).trans (by simp))
        (fun Fl hne hW hch jj hjj => he F p q (p ^ e') k S m _ w ϖ u Pq φ τ a Γ Fl A' I₃ hcS htw ha hA' hcong' hΓ hw1 hFK
          hne (fun W hWF => ⟨(hW W hWF).1, (hW W hWF).2⟩) hch jj (hjj.trans hb'))).2
      have hin := KillingProductQuotient.intoOfQuot _ _ hbd
      refine KillingProductQuotient.killProdX _ _ _ _ N₁ (e * 2 ^ n) (hx b hb') ?_
      intro t ht z
      refine hin t ?_ z
      rw [← pow_mul]
      exact Ideal.pow_right_mono (Ideal.mul_le.2 fun r _ s hs => Ideal.mul_mem_left _ r hs) _ ht
    have hfin := hN F n (Ol p) (HeckeRingGLTaylorWiles p n q (addTaylorWilesPlaces S w)) (Ok p k) (levelTaylorWiles p n q (p ^ e') S w) a Γ (cong n S m) ((genericElementIdeal p n q (addTaylorWilesPlaces S w) ℓ * (scaledVanishingIdeal x).map (satakeTaylorWiles p n q (addTaylorWilesPlaces S w) w 0) *
        I₃.map (rename Sum.inl)) ^ (N₁ + e * 2 ^ n)) j hΓ hnorm
      (fun b hb => hall b (hb.trans hj))
    intro t ht z
    refine hfin t ?_ z
    rw [← pow_mul]
    exact Ideal.pow_le_pow_right (Nat.mul_le_mul_left _ (Nat.succ_le_succ hj) : (N₁ + e * 2 ^ n) * (j + 1) ≤ (N₁ + e * 2 ^ n) * (B + 1)) ht
end DeepLevelAssembly
end WeightedShifting
end
end
section
open NumberField MvPolynomial
open AdelicSymplecticBasics (Pl Fv)
set_option linter.unusedVariables false
open scoped Classical
noncomputable section
namespace WeightedShifting
namespace NilpotentKillingAssembly
theorem normalSubgroupPowerAnnihilation_of_hochschildSerre (hN : HochschildSerreIdealPower) : DeepLevelFlagStatements.NormalSubgroupPowerAnnihilation := by
  intro F _ n Λ T N _ _ _ _ _ L a Γ C I j hle hnorm hk
  have key : ∀ b ≤ j, Kills I (groupCohomology (Rep.res (Γ.subgroupOf C).subtype
      (AutomorphicCohomology.coefficientModule a (1 : Representation Λ C N) ((ArithmeticGroupCohomology.rationalToAdelicGL₅ F n).comp C.subtype))) b) := by
    intro b hb t ht x
    let e := groupCohomology.mapIso
      (B := Rep.res (Γ.subgroupOf C).subtype (AutomorphicCohomology.coefficientModule a (1 : Representation Λ C N) ((ArithmeticGroupCohomology.rationalToAdelicGL₅ F n).comp C.subtype)))
      (A := AutomorphicCohomology.coefficientModule a (1 : Representation Λ Γ N) ((ArithmeticGroupCohomology.rationalToAdelicGL₅ F n).comp Γ.subtype))
      (Subgroup.subgroupOfEquivOfLe hle) (LinearEquiv.refl T _) (fun g => LinearMap.ext fun f => rfl) b
    have h1 : t • e.toLinearEquiv x = 0 := hk b hb t ht (e.toLinearEquiv x)
    have h2 := congrArg e.toLinearEquiv.symm h1
    rwa [map_smul, LinearEquiv.symm_apply_apply, map_zero] at h2
  have := hnorm
  exact hN T C (Γ.subgroupOf C) _ I j key
end NilpotentKillingAssembly
end WeightedShifting
end
end
section
set_option linter.unusedVariables false
namespace WeightedShifting
theorem deepXOf_holds (hF : DeepLevelFlagStatements.FlagStabiliserKilledByPower) : DeepXOf :=
  fun hI hB hN _ _ _ n hn => DeepLevelAssembly.deepX_of_flagStabiliserKilledByPower n (hI n hn) hB hF (NilpotentKillingAssembly.normalSubgroupPowerAnnihilation_of_hochschildSerre hN)
end WeightedShifting
end
section
open NumberField MvPolynomial
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open CharactersWithLocalConditions WeilDeligneTheory
open AutomorphyLiftingStatement hiding Pl
open ArithmeticGroupCohomology (Level GLa GLq rationalToAdelicGL₅ localToAdelicGL prodGL dbl)
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
open scoped Classical
noncomputable section
namespace WeightedShifting
namespace TwistOnHeckeGenerators
theorem kill_twist {S 𝒢 Γ N σ : Type} [CommRing S] [Group 𝒢] [Group Γ] [AddCommGroup N] [Module S N]
    (L : Level S 𝒢) (a : L.Act (MvPolynomial σ S)) (ν : 𝒢 →* Sˣ) (hK : ∀ u ∈ L.K, ν u = 1)
    (ι : Γ →* 𝒢) (hΓ : ∀ γ (x : N), ((ν (ι γ) : Sˣ) : S) • x = x)
    (f : MvPolynomial σ S →ₐ[S] MvPolynomial σ S)
    (hgen : ∀ x, AutomorphicCohomology.CharacterTwistCohomology.twist ν⁻¹ (a.op (X x)) - a.op (f (X x)) ∈ L.ideal) (I : Ideal (MvPolynomial σ S)) (q : ℕ)
    (hkill : Kills I (AutomorphicCohomology.coefficientCohomology a (1 : Representation S Γ N) ι q)) :
    Kills (I.map f) (AutomorphicCohomology.coefficientCohomology a (1 : Representation S Γ N) ι q) := by
  obtain ⟨a', hco, hiso⟩ := AutomorphicCohomology.twChar_holds S (MvPolynomial σ S) 𝒢 Γ N L a ν hK
  obtain ⟨E⟩ := hiso 1 1 ι (fun γ x => by
    change x = ((ν (ι γ) : Sˣ) : S) • x
    exact (hΓ γ x).symm) q
  have hop : ∀ t, a'.op t = AutomorphicCohomology.CharacterTwistCohomology.twist ν⁻¹ (a.op t) := fun t => by
    apply MonoidAlgebra.coeff_injective
    ext g
    rw [AutomorphicCohomology.CharacterTwistCohomology.twist_coeff, hco, MonoidHom.inv_apply]
  have hall := TwistedSumCongruence.cong_poly a' a f (fun x => by rw [hop]; exact hgen x)
  obtain ⟨e, he⟩ := AutomorphicCohomology.resAct_holds S (MvPolynomial σ S) (MvPolynomial σ S) 𝒢 Γ N L a' a 1 ι q
  have hk' : ∀ t ∈ I, ∀ x, t • x = (0 : AutomorphicCohomology.coefficientCohomology a' (1 : Representation S Γ N) ι q) :=
    fun t ht x => by
      apply E.symm.injective
      rw [map_smul, map_zero]
      exact hkill t ht _
  have hle : I.map f ≤ Module.annihilator (MvPolynomial σ S) (AutomorphicCohomology.coefficientCohomology a (1 : Representation S Γ N) ι q) := by
    rw [Ideal.map_le_iff_le_comap]
    intro t ht
    rw [Ideal.mem_comap, Module.mem_annihilator]
    intro y
    obtain ⟨x, rfl⟩ := e.surjective y
    rw [← he t _ (hall t) x, hk' t ht x, map_zero]
  intro t ht y
  exact Module.mem_annihilator.1 (hle ht) y
theorem gen_of {S 𝒢 σ : Type} [CommRing S] [Group 𝒢] (L : Level S 𝒢) (a : L.Act (MvPolynomial σ S))
    (ν : 𝒢 →* Sˣ) (hK : ∀ u ∈ L.K, ν u = 1) (f : MvPolynomial σ S →ₐ[S] MvPolynomial σ S) (x : σ)
    (D : MonoidAlgebra S 𝒢) (c : S) (h1 : a.op (X x) - D ∈ L.ideal)
    (hD : AutomorphicCohomology.CharacterTwistCohomology.twist ν⁻¹ D = algebraMap S _ c * D) (hf : f (X x) = C c * X x) :
    AutomorphicCohomology.CharacterTwistCohomology.twist ν⁻¹ (a.op (X x)) - a.op (f (X x)) ∈ L.ideal := by
  have hKi : ∀ u ∈ L.K, ν⁻¹ u = 1 := fun u hu => by simp [hK u hu]
  have h2 : AutomorphicCohomology.CharacterTwistCohomology.twist ν⁻¹ (a.op (X x)) - AutomorphicCohomology.CharacterTwistCohomology.twist ν⁻¹ D ∈ L.ideal := by
    rw [← map_sub]; exact AutomorphicCohomology.CharacterTwistCohomology.twist_ideal _ ν⁻¹ hKi h1
  have h4 := a.mul (C c) (X x)
  have h5 : (a.op (C c) - algebraMap S _ c) * a.op (X x) ∈ L.ideal :=
    a.mem (X x) _ (by have := a.alg c; rwa [MvPolynomial.algebraMap_eq] at this)
  have h6 : algebraMap S _ c * (a.op (X x) - D) ∈ L.ideal := Ideal.mul_mem_left _ _ h1
  rw [hf]
  convert sub_mem (sub_mem (sub_mem h2 h4) h5) h6 using 1
  rw [hD]
  noncomm_ring
theorem dbl_gen {S 𝒢 H : Type} [CommRing S] [Group 𝒢] [Group H] (ν : 𝒢 →* Sˣ) (j : H →* 𝒢) (Kw : Subgroup H)
    (hKw : ∀ h ∈ Kw, ν (j h) = 1) (δ : H) (c : Sˣ) (hc : ν (j δ) = c⁻¹) :
    AutomorphicCohomology.CharacterTwistCohomology.twist ν⁻¹ (dbl S j Kw δ) = algebraMap S _ (c : S) * dbl S j Kw δ := by
  rw [HeckeDoubleCosetTwist.dbl_twist j Kw ν⁻¹ (fun h hh => by simp [hKw h hh]) δ, Algebra.smul_def, MonoidHom.inv_apply, hc,
    inv_inv]
theorem single_gen {S 𝒢 : Type} [CommRing S] [Group 𝒢] (ν : 𝒢 →* Sˣ) (g : 𝒢) (hg : ν g = 1) :
    AutomorphicCohomology.CharacterTwistCohomology.twist ν⁻¹ (MonoidAlgebra.single g (1 : S)) = algebraMap S _ (1 : S) * MonoidAlgebra.single g (1 : S) := by
  rw [AutomorphicCohomology.CharacterTwistCohomology.twist_single, MonoidHom.inv_apply, hg]; simp
end TwistOnHeckeGenerators
end WeightedShifting
end
end
section
open NumberField MvPolynomial
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open CharactersWithLocalConditions WeilDeligneTheory
open AutomorphyLiftingStatement hiding Pl
open ArithmeticGroupCohomology (Level GLa GLq rationalToAdelicGL₅ localToAdelicGL prodGL dbl)
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
open scoped Classical
noncomputable section
namespace WeightedShifting
namespace LocalComponentRatio
variable {F : Fld} [NumberField F]
theorem cmp_loc_self {n : ℕ} (v : Pl F) (g : GL (Fin n) (Fv F v)) : ArithmeticGroupCohomology.localComponentGL v (localToAdelicGL v g) = g := by
  apply Units.ext
  apply Matrix.ext
  intro a b
  change AutomorphicRepresentationsGL.ev v (AutomorphicRepresentationsGL.upd v ((1 : Matrix (Fin n) (Fin n) (AutomorphicRepresentationsGL.FiniteAdeles₄ F)) a b) (g.val a b)) = g.val a b
  exact AutomorphicRepresentationsGL.ev_update_self _ _ _
theorem cmp_loc_ne {n : ℕ} {u v : Pl F} (h : u ≠ v) (g : GL (Fin n) (Fv F v)) : ArithmeticGroupCohomology.localComponentGL u (localToAdelicGL v g) = 1 := by
  apply Units.ext
  apply Matrix.ext
  intro a b
  change AutomorphicRepresentationsGL.ev u (AutomorphicRepresentationsGL.upd v ((1 : Matrix (Fin n) (Fin n) (AutomorphicRepresentationsGL.FiniteAdeles₄ F)) a b) (g.val a b)) = (1 : Matrix (Fin n) (Fin n) (Fv F u)) a b
  rw [AutomorphicRepresentationsGL.ev_update_ne h]
  by_cases hab : a = b
  · subst hab; simp
  · simp [hab]
theorem congruenceSubgroup_le_of_le (v : Pl F) (n : ℕ) {a b : ℕ} (h : a ≤ b) : UnitaryTraceFormula.PrincipalCongruenceSubgroup₆ v n b ≤ UnitaryTraceFormula.PrincipalCongruenceSubgroup₆ v n a := by
  apply Subgroup.closure_mono
  intro g hg
  refine ⟨hg.1, fun i j => (hg.2 i j).trans ?_⟩
  exact pow_le_pow_of_le_one (inv_nonneg.2 (SymplecticTransfer.residueCard_pos₃ v).le) (inv_le_one_of_one_le₀ (SymplecticTransfer.one_lt_residueCard₇ v).le) h
theorem congruenceSubgroup_le_integralGL (v : Pl F) (n b : ℕ) : UnitaryTraceFormula.PrincipalCongruenceSubgroup₆ v n b ≤ SymplecticTransfer.IntegralGLSubgroup v (Fin n) := (Subgroup.closure_le _).2 fun g hg => hg.1
theorem diagonalPowerOnSet_eq_dg {n : ℕ} (v : Pl F) (ϖ : (Fv F v)ˣ) (T : Finset (Fin n)) :
    TameTaylorWilesSystems.diagonalPowerOnSet ϖ T = SymplecticTransfer.dg fun i => ϖ ^ (if i ∈ T then (1 : ℤ) else 0) := by
  apply Units.ext
  simp only [TameTaylorWilesSystems.diagonalPowerOnSet, TameTaylorWilesSystems.uniformiserDiagonal₂, SymplecticTransfer.diagonalGL_val]
theorem tk_eq_diagonal_uniformizer_pow {n : ℕ} (v : Pl F) (k : ℕ) :
    UnitaryTraceFormula.tk v n k = SymplecticTransfer.dg fun i : Fin n => SymplecticTransfer.unif v ^ (if (i : ℕ) < k then (1 : ℤ) else 0) := rfl
theorem diagonalPowerOnSet_firstS {n : ℕ} (v : Pl F) (ϖ : (Fv F v)ˣ) (k : ℕ) : TameTaylorWilesSystems.diagonalPowerOnSet ϖ (TameTaylorWilesSystems.firstS n k) =
    UnitaryTraceFormula.tk v n k * SymplecticTransfer.dg (fun i : Fin n => (ϖ * (SymplecticTransfer.unif v)⁻¹) ^ (if (i : ℕ) < k then (1 : ℤ) else 0)) := by
  rw [diagonalPowerOnSet_eq_dg, tk_eq_diagonal_uniformizer_pow, ← SymplecticTransfer.diagonalGL_mul₂]
  congr 1
  funext i
  simp only [Pi.mul_apply, TameTaylorWilesSystems.firstS, Finset.mem_filter, Finset.mem_univ, true_and]
  rw [← mul_zpow, mul_left_comm, mul_inv_cancel, mul_one]
theorem norm_one_of {v : Pl F} {x : Fv F v} (h : Valued.v x = 1) : ‖x‖ = 1 := by
  have h' : Valued.v x = WithZero.exp (0 : ℤ) := by rw [h]; rfl
  rw [SymplecticTransfer.norm_of_val v h', zpow_zero]
theorem dg_zpow_mem_integralGL {n : ℕ} {v : Pl F} (u : (Fv F v)ˣ) (hu : Valued.v (u : Fv F v) = 1) (e : Fin n → ℤ) :
    SymplecticTransfer.dg (fun i => u ^ e i) ∈ SymplecticTransfer.IntegralGLSubgroup v (Fin n) := by
  rw [SymplecticTransfer.diagonal_mem_integralGL_iff]
  intro i
  rw [Units.val_zpow_eq_zpow_val, norm_zpow, norm_one_of hu, one_zpow]
theorem diagonalPowerOnSet_mem_integralGL {n : ℕ} {v : Pl F} (u : (Fv F v)ˣ) (hu : Valued.v (u : Fv F v) = 1) (T : Finset (Fin n)) :
    TameTaylorWilesSystems.diagonalPowerOnSet u T ∈ SymplecticTransfer.IntegralGLSubgroup v (Fin n) := by
  rw [diagonalPowerOnSet_eq_dg]; exact dg_zpow_mem_integralGL u hu _
theorem ratio_val {v : Pl F} (ϖ : (Fv F v)ˣ) (hϖ : TameTaylorWilesSystems.Unif ϖ) :
    Valued.v (((ϖ * (SymplecticTransfer.unif v)⁻¹ : (Fv F v)ˣ)) : Fv F v) = 1 := by
  rw [Units.val_mul, Units.val_inv_eq_inv_val, map_mul, map_inv₀, AutomorphicCohomology.IwahoriRadicalMembership.val_unif]
  unfold TameTaylorWilesSystems.Unif at hϖ
  rw [hϖ, mul_inv_cancel₀ WithZero.exp_ne_zero]
theorem first_mem {n : ℕ} {v : Pl F} (ϖ : (Fv F v)ˣ) (hϖ : TameTaylorWilesSystems.Unif ϖ) (k : ℕ) :
    (UnitaryTraceFormula.tk v n k)⁻¹ * TameTaylorWilesSystems.diagonalPowerOnSet ϖ (TameTaylorWilesSystems.firstS n k) ∈ SymplecticTransfer.IntegralGLSubgroup v (Fin n) := by
  rw [diagonalPowerOnSet_firstS, inv_mul_cancel_left]
  exact dg_zpow_mem_integralGL _ (ratio_val ϖ hϖ) _
end LocalComponentRatio
end WeightedShifting
end
end
section
open NumberField MvPolynomial
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open CharactersWithLocalConditions WeilDeligneTheory
open AutomorphyLiftingStatement hiding Pl
open ArithmeticGroupCohomology (Level GLa GLq rationalToAdelicGL₅ localToAdelicGL prodGL dbl)
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
open scoped Classical
noncomputable section
namespace WeightedShifting
namespace TaylorWilesLevelTwist
theorem levelTaylorWiles_le {F : Fld} [NumberField F] [IsCMField F] (p : ℕ) [Fact p.Prime] (n q M : ℕ) (S : Finset (Pl F))
    (w : Fin q → Pl F) : (levelTaylorWiles p n q M S w).K ≤ (hyperspecialAwayLevel p n S).K := by
  intro g hg
  simp only [levelTaylorWiles, hyperspecialAwayLevel, ArithmeticGroupCohomology.Level.triv, ArithmeticGroupCohomology.prodGL, Subgroup.mem_iInf, Subgroup.mem_comap] at hg ⊢
  intro v
  have h := hg v
  split_ifs at h ⊢ with h1 h2
  · exact Subgroup.mem_top _
  · exact ParahoricBlockLemmas.iwahoriPowerSubgroup_le₃ M h
  · exact h
theorem twQ_of : TwQ := by
  intro F _ _ p _ n q M k j S m w ϖ uu Pq φ τ c a Γ I hS htw hsph htc hΓ hkill
  obtain ⟨ν, hK, hKw, hcong, htk⟩ := htc
  have hsub : S ⊆ addTaylorWilesPlaces S w := fun x hx => Finset.mem_union_left _ (Finset.mem_union_left _ hx)
  have hKQ : ∀ g ∈ (levelTaylorWiles p n q M S w).K, ν g = 1 := fun g hg => hK g (levelTaylorWiles_le p n q M S w hg)
  refine TwistOnHeckeGenerators.kill_twist _ a ν hKQ ((rationalToAdelicGL₅ F n).comp Γ.subtype) (fun γ x => hcong _ (hΓ γ.2) x) _ ?_ I j hkill
  obtain ⟨hs1, hs2, hs3, hs4⟩ := hsph
  rintro (x | z | z | z)
  · have hx : x.1.1 ∉ S := fun h => x.1.2.1 (hsub h)
    refine TwistOnHeckeGenerators.gen_of _ a ν hKQ _ _ _
      ((c x.1.1 ^ (if x.2.2 then ((x.2.1 : ℕ) : ℤ) else -((x.2.1 : ℕ) : ℤ)) : (Ol p)ˣ) : Ol p) (hs1 x)
      (TwistOnHeckeGenerators.dbl_gen ν _ _ (fun h hh => hKw _ hx h hh) _ _ ?_) (by simp [heckeOperatorScaling])
    have h1 := htk ⟨⟨x.1.1, hx, x.1.2.2⟩, x.2⟩
    rw [zpow_neg] at h1
    exact h1
  · have hw : w z.1 ∉ S := (htw.off z.1).1
    refine TwistOnHeckeGenerators.gen_of _ a ν hKQ _ _ _ 1 (hs2 z)
      (TwistOnHeckeGenerators.single_gen ν _ (hKw _ hw _ (LocalComponentRatio.diagonalPowerOnSet_mem_integralGL (uu z.1) (htw.auxiliaryLocalDatum₂ z.1).unit _))) (by simp [heckeOperatorScaling])
  · have hw : w z.1 ∉ S := (htw.off z.1).1
    have hne : cP (w z.1) ≠ w z.1 := (htw.off z.1).2.1
    refine TwistOnHeckeGenerators.gen_of _ a ν hKQ _ _ _ ((c (w z.1) ^ ((z.2 : ℕ) + 1) : (Ol p)ˣ) : Ol p) (hs3 z)
      (TwistOnHeckeGenerators.dbl_gen ν _ _ (fun h hh => hKw _ hw h (ParahoricBlockLemmas.iwahoriPowerSubgroup_le₃ M hh)) _ _ ?_) (by simp [heckeOperatorScaling])
    have h1 : ν (localToAdelicGL (w z.1) (UnitaryTraceFormula.tk (w z.1) n ((z.2 : ℕ) + 1))) = c (w z.1) ^ (-(((z.2 : ℕ) + 1 : ℕ) : ℤ)) :=
      htk ⟨⟨w z.1, hw, hne⟩, ⟨(z.2 : ℕ) + 1, by omega⟩, true⟩
    have e : TameTaylorWilesSystems.diagonalPowerOnSet (ϖ z.1) (TameTaylorWilesSystems.firstS n ((z.2 : ℕ) + 1)) = UnitaryTraceFormula.tk (w z.1) n ((z.2 : ℕ) + 1) *
        ((UnitaryTraceFormula.tk (w z.1) n ((z.2 : ℕ) + 1))⁻¹ * TameTaylorWilesSystems.diagonalPowerOnSet (ϖ z.1) (TameTaylorWilesSystems.firstS n ((z.2 : ℕ) + 1))) :=
      (mul_inv_cancel_left _ _).symm
    rw [e, map_mul, map_mul, hKw _ hw _ (LocalComponentRatio.first_mem _ (htw.auxiliaryLocalDatum₂ z.1).unif _), mul_one, h1, zpow_neg,
      zpow_natCast]
  · have hcw : cP (w z.1) ∉ S := fun h => (htw.off z.1).1 (by have := hS _ h; rwa [UnitaryLift.conjPlace_conjPlace₆] at this)
    have hcne : cP (cP (w z.1)) ≠ cP (w z.1) := by rw [UnitaryLift.conjPlace_conjPlace₆]; exact (htw.off z.1).2.1.symm
    refine TwistOnHeckeGenerators.gen_of _ a ν hKQ _ _ _ ((c (cP (w z.1)) ^ (z.2 : ℕ) : (Ol p)ˣ) : Ol p) (hs4 z)
      (TwistOnHeckeGenerators.dbl_gen ν _ _ (fun h hh => hKw _ hcw h hh) _ _ ?_) (by simp [heckeOperatorScaling])
    have h1 : ν (localToAdelicGL (cP (w z.1)) (UnitaryTraceFormula.tk (cP (w z.1)) n (z.2 : ℕ))) = c (cP (w z.1)) ^ (-((z.2 : ℕ) : ℤ)) :=
      htk ⟨⟨cP (w z.1), hcw, hcne⟩, z.2, true⟩
    rw [h1, zpow_neg, zpow_natCast]
end TaylorWilesLevelTwist
end WeightedShifting
end
end
section
open NumberField MvPolynomial
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open CharactersWithLocalConditions WeilDeligneTheory
open AutomorphyLiftingStatement hiding Pl
open ArithmeticGroupCohomology (Level GLa GLq rationalToAdelicGL₅ localToAdelicGL prodGL dbl)
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
open scoped Classical
noncomputable section
namespace WeightedShifting
namespace CharacterComponentRemoval
variable {F : Fld} [NumberField F] [IsCMField F] (p : ℕ) [Fact p.Prime] (n : ℕ)
def removeLocalComponent (ν : GLa F n →* (Ol p)ˣ) (v : Pl F) : GLa F n →* (Ol p)ˣ :=
  ν * (ν.comp ((localToAdelicGL v).comp (ArithmeticGroupCohomology.localComponentGL v)))⁻¹
theorem kil_locGL_of_ne (ν : GLa F n →* (Ol p)ˣ) {v x : Pl F} (h : x ≠ v) (g : GL (Fin n) (Fv F x)) :
    removeLocalComponent p n ν v (localToAdelicGL x g) = ν (localToAdelicGL x g) := by
  simp only [removeLocalComponent, MonoidHom.mul_apply, MonoidHom.inv_apply, MonoidHom.comp_apply, LocalComponentRatio.cmp_loc_ne h.symm, map_one,
    inv_one, mul_one]
def Good (k : ℕ) (ν : GLa F n →* (Ol p)ˣ) (S₁ : Finset (Pl F)) (P : GLq F n → Prop) : Prop :=
  (∀ g ∈ (hyperspecialAwayLevel p n S₁).K, ν g = 1) ∧ (∀ v ∉ S₁, ∀ h ∈ SymplecticTransfer.IntegralGLSubgroup v (Fin n), ν (localToAdelicGL v h) = 1) ∧
  ∀ γ, P γ → ∀ x : Ok p k, ((ν (rationalToAdelicGL₅ F n γ) : (Ol p)ˣ) : Ol p) • x = x
theorem good_mono {k : ℕ} {ν : GLa F n →* (Ol p)ˣ} {S₁ : Finset (Pl F)} {P Q : GLq F n → Prop} (hPQ : ∀ γ, Q γ → P γ)
    (h : Good p n k ν S₁ P) : Good p n k ν S₁ Q :=
  ⟨h.1, h.2.1, fun γ hγ => h.2.2 γ (hPQ γ hγ)⟩
theorem step (k : ℕ) (ν : GLa F n →* (Ol p)ˣ) (S₁ : Finset (Pl F)) (P : GLq F n → Prop) (v : Pl F)
    (hg : Good p n k ν S₁ P) :
    ∃ ν' : GLa F n →* (Ol p)ˣ, Good p n k ν' (insert v S₁) (fun γ => P γ ∧ ArithmeticGroupCohomology.localComponentGL v (rationalToAdelicGL₅ F n γ) ∈ SymplecticTransfer.IntegralGLSubgroup v (Fin n)) ∧
      ∀ x, x ≠ v → ∀ g : GL (Fin n) (Fv F x), ν' (localToAdelicGL x g) = ν (localToAdelicGL x g) := by
  obtain ⟨h1, h2, h3⟩ := hg
  by_cases hv : v ∈ S₁
  · refine ⟨ν, ⟨?_, ?_, fun γ hγ => h3 γ hγ.1⟩, fun _ _ _ => rfl⟩
    · rwa [Finset.insert_eq_of_mem hv]
    · rwa [Finset.insert_eq_of_mem hv]
  · refine ⟨removeLocalComponent p n ν v, ⟨?_, ?_, ?_⟩, fun x hx g => kil_locGL_of_ne p n ν hx g⟩
    · intro g hg
      have hg0 : g * (localToAdelicGL v (ArithmeticGroupCohomology.localComponentGL v g))⁻¹ ∈ (hyperspecialAwayLevel p n S₁).K := by
        simp only [hyperspecialAwayLevel, ArithmeticGroupCohomology.Level.triv, ArithmeticGroupCohomology.prodGL, Subgroup.mem_iInf, Subgroup.mem_comap] at hg ⊢
        intro x
        by_cases hx : x = v
        · subst hx
          rw [map_mul, map_inv, LocalComponentRatio.cmp_loc_self, mul_inv_cancel]
          exact Subgroup.one_mem _
        · have h := hg x
          rw [map_mul, map_inv, LocalComponentRatio.cmp_loc_ne hx, inv_one, mul_one]
          simp only [Finset.mem_insert, hx, false_or] at h
          exact h
      have h := h1 _ hg0
      rw [map_mul, map_inv] at h
      simpa only [removeLocalComponent, MonoidHom.mul_apply, MonoidHom.inv_apply, MonoidHom.comp_apply] using h
    · intro x hx h hh
      have hxv : x ≠ v := fun e => hx (e ▸ Finset.mem_insert_self _ _)
      rw [kil_locGL_of_ne p n ν hxv]
      exact h2 x (fun e => hx (Finset.mem_insert_of_mem e)) h hh
    · intro γ hγ x
      simp only [removeLocalComponent, MonoidHom.mul_apply, MonoidHom.inv_apply, MonoidHom.comp_apply, h2 v hv _ hγ.2, inv_one, mul_one]
      exact h3 γ hγ.1 x
theorem multi (k : ℕ) (ν : GLa F n →* (Ol p)ˣ) (S₁ : Finset (Pl F)) (P : GLq F n → Prop) (hg : Good p n k ν S₁ P)
    (T : Finset (Pl F)) :
    ∃ ν' : GLa F n →* (Ol p)ˣ, Good p n k ν' (T ∪ S₁)
      (fun γ => P γ ∧ ∀ v ∈ T, ArithmeticGroupCohomology.localComponentGL v (rationalToAdelicGL₅ F n γ) ∈ SymplecticTransfer.IntegralGLSubgroup v (Fin n)) ∧
      ∀ x ∉ T, ∀ g : GL (Fin n) (Fv F x), ν' (localToAdelicGL x g) = ν (localToAdelicGL x g) := by
  induction T using Finset.induction_on with
  | empty =>
    refine ⟨ν, ?_, fun _ _ _ => rfl⟩
    rw [Finset.empty_union]
    exact good_mono p n (fun γ hγ => hγ.1) hg
  | insert a T ha ih =>
    obtain ⟨ν₁, hg₁, hv₁⟩ := ih
    obtain ⟨ν₂, hg₂, hv₂⟩ := step p n k ν₁ _ _ a hg₁
    refine ⟨ν₂, ?_, fun x hx g => ?_⟩
    · rw [Finset.insert_union]
      exact good_mono p n (fun γ hγ => ⟨⟨hγ.1, fun v hv => hγ.2 v (Finset.mem_insert_of_mem hv)⟩,
        hγ.2 a (Finset.mem_insert_self _ _)⟩) hg₂
    · rw [hv₂ x (fun e => hx (e ▸ Finset.mem_insert_self _ _)), hv₁ x (fun e => hx (Finset.mem_insert_of_mem e))]
theorem cong_sub {S S' : Finset (Pl F)} {m m' : Pl F → ℕ} (hS : S ⊆ S') (hm : ∀ v ∈ S, m v ≤ m' v) {γ : GLq F n}
    (h : γ ∈ cong n S' m') : γ ∈ cong n S m ∧ ∀ v ∈ S', ArithmeticGroupCohomology.localComponentGL v (rationalToAdelicGL₅ F n γ) ∈ SymplecticTransfer.IntegralGLSubgroup v (Fin n) := by
  simp only [cong, Subgroup.mem_iInf, Subgroup.mem_comap, MonoidHom.comp_apply] at h ⊢
  exact ⟨fun v hv => LocalComponentRatio.congruenceSubgroup_le_of_le v n (hm v hv) (h v (hS hv)), fun v hv => LocalComponentRatio.congruenceSubgroup_le_integralGL v n _ (h v hv)⟩
end CharacterComponentRemoval
end WeightedShifting
end
end
section
open NumberField MvPolynomial
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open CharactersWithLocalConditions WeilDeligneTheory
open AutomorphyLiftingStatement hiding Pl
open ArithmeticGroupCohomology (Level GLa GLq rationalToAdelicGL₅ localToAdelicGL prodGL dbl)
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
open scoped Classical
noncomputable section
namespace WeightedShifting
namespace SphericalOperatorTwist
variable {F : Fld} [NumberField F] [IsCMField F] (p : ℕ) [Fact p.Prime]
def twC (n : ℕ) (S₁ : Finset (Pl F)) (c : Pl F → (Ol p)ˣ) : HeckeRingGLAwayS p n S₁ →ₐ[Ol p] HeckeRingGLAwayS p n S₁ :=
  aeval fun x => C ((c x.1.1 ^ (if x.2.2 then ((x.2.1 : ℕ) : ℤ) else -((x.2.1 : ℕ) : ℤ)) : (Ol p)ˣ) : Ol p) * X x
theorem twC_twC_inv (n : ℕ) (S₁ : Finset (Pl F)) (c : Pl F → (Ol p)ˣ) (t : HeckeRingGLAwayS p n S₁) :
    twC p n S₁ c (twC p n S₁ c⁻¹ t) = t := by
  have e : (twC p n S₁ c).comp (twC p n S₁ c⁻¹) = AlgHom.id _ _ := by
    apply MvPolynomial.algHom_ext
    intro x
    simp only [AlgHom.comp_apply, AlgHom.id_apply, twC, aeval_X, map_mul, aeval_C, algebraMap_eq]
    rw [← mul_assoc, ← C_mul, ← Units.val_mul, Pi.inv_apply, inv_zpow, inv_mul_cancel, Units.val_one, C_1, one_mul]
  exact AlgHom.congr_fun e t
theorem heckeOperatorScaling_rename_inl (n q : ℕ) (S₁ : Finset (Pl F)) (w : Fin q → Pl F) (c : Pl F → (Ol p)ˣ) (t : HeckeRingGLAwayS p n S₁) :
    heckeOperatorScaling p n q S₁ w c (rename Sum.inl t) = rename Sum.inl (twC p n S₁ c t) := by
  have e : (heckeOperatorScaling p n q S₁ w c).comp (rename Sum.inl) = (rename Sum.inl).comp (twC p n S₁ c) := by
    apply MvPolynomial.algHom_ext
    intro x
    simp [heckeOperatorScaling, twC]
  exact AlgHom.congr_fun e t
theorem twF_of : TwF := by
  intro F _ _ p _ n q k B S m m' w c A' I hmm hsph htc hface
  obtain ⟨ν, hK, hKw, hcong, htk⟩ := htc
  have hsub : S ⊆ addTaylorWilesPlaces S w := fun x hx => Finset.mem_union_left _ (Finset.mem_union_left _ hx)
  obtain ⟨ν', ⟨g1, g2, g3⟩, hval⟩ := CharacterComponentRemoval.multi p n k ν S (· ∈ cong n S m) ⟨hK, hKw, hcong⟩ (addTaylorWilesPlaces S w)
  rw [Finset.union_eq_left.2 hsub] at g1 g2
  refine ⟨I.map (twC p n (addTaylorWilesPlaces S w) c⁻¹), ?_, ?_⟩
  · intro σ hσ hσ' qq hqq
    refine TwistOnHeckeGenerators.kill_twist _ A' ν'⁻¹ (fun g hg => by simp [g1 g hg])
      ((rationalToAdelicGL₅ F n).comp (cong n (addTaylorWilesPlaces S w) m' ⊓ AutomorphicCohomology.standardParabolic F n σ).subtype) ?_ _ ?_ I qq (hface σ hσ hσ' qq hqq)
    · intro γ x
      have hc := CharacterComponentRemoval.cong_sub n hsub hmm (Subgroup.mem_inf.1 γ.2).1
      have h := congrArg (fun y => (((ν' (rationalToAdelicGL₅ F n γ.1))⁻¹ : (Ol p)ˣ) : Ol p) • y) (g3 γ.1 hc x)
      simp only [smul_smul, ← Units.val_mul, inv_mul_cancel, Units.val_one, one_smul] at h
      rw [MonoidHom.inv_apply]
      exact h.symm
    · intro x
      have hx : x.1.1 ∉ addTaylorWilesPlaces S w := x.1.2.1
      have hxS : x.1.1 ∉ S := fun h => hx (hsub h)
      refine TwistOnHeckeGenerators.gen_of _ A' ν'⁻¹ (fun g hg => by simp [g1 g hg]) _ x _
        (((c⁻¹) x.1.1 ^ (if x.2.2 then ((x.2.1 : ℕ) : ℤ) else -((x.2.1 : ℕ) : ℤ)) : (Ol p)ˣ) : Ol p) (hsph x)
        (TwistOnHeckeGenerators.dbl_gen ν'⁻¹ _ _ (fun h hh => by simp [g2 _ hx h hh]) _ _ ?_) (by simp only [twC, aeval_X])
      rw [MonoidHom.inv_apply, hval _ hx, htk ⟨⟨x.1.1, hxS, x.1.2.2⟩, x.2⟩, Pi.inv_apply, inv_zpow']
  · rw [Ideal.map_le_iff_le_comap]
    intro t ht
    rw [Ideal.mem_comap]
    have e : rename Sum.inl t = heckeOperatorScaling p n q (addTaylorWilesPlaces S w) w c (rename Sum.inl (twC p n (addTaylorWilesPlaces S w) c⁻¹ t)) := by
      rw [heckeOperatorScaling_rename_inl, twC_twC_inv]
    rw [e]
    exact Ideal.mem_map_of_mem _ (Ideal.mem_map_of_mem _ (Ideal.mem_map_of_mem _ ht))
end SphericalOperatorTwist
end WeightedShifting
end
end
section
namespace WeightedShifting
theorem twQ_holds : TwQ := TaylorWilesLevelTwist.twQ_of
theorem twF_holds : TwF := SphericalOperatorTwist.twF_of
end WeightedShifting
end
section
open scoped Classical
open NumberField MvPolynomial
open AdelicSymplecticBasics (Pl Fv)
open CharactersWithLocalConditions WeilDeligneTheory
open AutomorphyLiftingStatement hiding Pl
open ArithmeticGroupCohomology (Level GLa localToAdelicGL localComponentGL prodGL dbl)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace WeightedShifting
namespace AuxiliaryPlaceOperators
open LocalHeckeOperators
variable {F : Fld} [NumberField F] [IsCMField F]

def jS (n : ℕ) (S : Finset (Pl F)) : ∀ u : Pl F, Subgroup (GL (Fin n) (Fv F u)) :=
  fun u => if u ∈ S then ⊤ else SymplecticTransfer.IntegralGLSubgroup u (Fin n)

theorem jS_eq_Kx_of_notMem {n q : ℕ} {S : Finset (Pl F)} {w : Fin q → Pl F} (hS : ∀ i, w i ∉ S) (i : Fin q) :
    jS n S (w i) = TameTaylorWilesSystems.Kx (w i) n := by
  simp only [jS, if_neg (hS i)]; exact NormFunctor.LocalComponentCommutation.integralGL_eq_Kx _ _

theorem lev_eq (p : ℕ) [Fact p.Prime] (n q M : ℕ) (S : Finset (Pl F)) {w : Fin q → Pl F} (hw : Function.Injective w)
    (hS : ∀ i, w i ∉ S) :
    (NormFunctor.LocalProductEmbedding.productLevelFactors hw (jS n S) (jS_eq_Kx_of_notMem hS)).lev (NormFunctor.IwahoriPowerSubgroupPi w n M) = (levelTaylorWiles p n q M S w).K := by
  ext g
  show g ∈ prodGL (jS n S) ⊓ _ ↔ g ∈ prodGL _
  rw [Subgroup.mem_inf, Subgroup.mem_comap, mem_prod, mem_prod, NormFunctor.AntitoneHeckeRelation.pi_mem]
  constructor
  · rintro ⟨h1, h2⟩ v
    by_cases hv : v ∈ S
    · simp [hv]
    by_cases e : ∃ i, w i = v
    · obtain ⟨i, rfl⟩ := e
      simp only [if_neg hv, if_pos (⟨i, rfl⟩ : ∃ i', w i' = w i)]
      exact h2 i
    · have := h1 v
      simp only [jS, if_neg hv] at this
      simp only [if_neg hv, if_neg e]; exact this
  · intro h
    refine ⟨fun v => ?_, fun i => ?_⟩
    · by_cases hv : v ∈ S
      · simp [jS, hv]
      by_cases e : ∃ i, w i = v
      · obtain ⟨i, rfl⟩ := e
        have := h (w i)
        simp only [if_neg hv, if_pos (⟨i, rfl⟩ : ∃ i', w i' = w i)] at this
        rw [jS_eq_Kx_of_notMem hS]
        exact NormFunctor.HeckeFixedSubmoduleBasics.iwahori_le_maximalCompact₃ (NormFunctor.HeckeFixedSubmoduleBasics.iwahoriPowerSubgroup_le_iwahori₂ this)
      · have := h v
        simp only [if_neg hv, if_neg e] at this
        simp only [jS, if_neg hv]; exact this
    · have := h (w i)
      simp only [if_neg (hS i), if_pos (⟨i, rfl⟩ : ∃ i', w i' = w i)] at this
      exact this
end AuxiliaryPlaceOperators
end WeightedShifting

namespace WeightedShifting
namespace AuxiliaryPlaceOperators
open LocalHeckeOperators
variable {F : Fld} [NumberField F] [IsCMField F]

def oW (p : ℕ) [Fact p.Prime] (n q M : ℕ) (w : Fin q → Pl F) (ϖ u : ∀ i, (Fv F (w i))ˣ) :
    (Fin q × Fin n) ⊕ (Fin q × Fin n) → MonoidAlgebra (Ol p) (GLa F n) :=
  Sum.elim (fun z => MonoidAlgebra.single (localToAdelicGL (w z.1) (TameTaylorWilesSystems.diagonalPowerOnSet (u z.1) {z.2})) 1)
    (fun z => dbl (Ol p) (localToAdelicGL (w z.1)) (NormFunctor.IwahoriPowerSubgroup (v := w z.1) n M) (TameTaylorWilesSystems.diagonalPowerOnSet (ϖ z.1) (TameTaylorWilesSystems.firstS n ((z.2 : ℕ) + 1))))

theorem taylorWiles_operators (p : ℕ) [Fact p.Prime] (n q M : ℕ) (S : Finset (Pl F)) {w : Fin q → Pl F} (ϖ u : ∀ i, (Fv F (w i))ˣ)
    (hw : Function.Injective w) (hS : ∀ i, w i ∉ S) (htw : ∀ i, NormFunctor.TaylorWilesLocalData₂ (v := w i) M (ϖ i) (u i)) :
    (∀ x, oW p n q M w ϖ u x ∈ (levelTaylorWiles p n q M S w).hecke) ∧
    ∀ x y, oW p n q M w ϖ u x * oW p n q M w ϖ u y - oW p n q M w ϖ u y * oW p n q M w ϖ u x ∈ (levelTaylorWiles p n q M S w).ideal := by
  rcases Nat.eq_zero_or_pos n with rfl | hm
  · exact ⟨fun x => by rcases x with z | z <;> exact z.2.elim0, fun x => by rcases x with z | z <;> exact z.2.elim0⟩
  set D := NormFunctor.LocalProductEmbedding.productLevelFactors hw (jS n S) (jS_eq_Kx_of_notMem hS)
  have hSK : ∀ v ∉ S, jS n S v = SymplecticTransfer.IntegralGLSubgroup v (Fin n) := fun v hv => if_neg hv
  obtain ⟨a, hs⟩ := NormFunctor.DiamondCommutation₃.sysOne hw (jS n S) (jS_eq_Kx_of_notMem hS) hSK (I := Empty) Empty.elim (fun x => x.elim) (Ol p) htw hm
    (fun z => (UOperatorCosetSums.zs (M := M) z.1 (TameTaylorWilesSystems.diagonalPowerOnSet (ϖ z.1) (TameTaylorWilesSystems.firstS n (z.2.val + 1)))).val.map D.j)
    (fun z => UOperatorCosetSums.dc_iwahoriPowerSubgroupPi_zs hw (jS n S) (jS_eq_Kx_of_notMem hS) z.1 _)
  have e : Level.triv (Ol p) (D.lev (NormFunctor.IwahoriPowerSubgroupPi w n M)) = levelTaylorWiles p n q M S w := by
    rw [lev_eq p n q M S hw hS]; rfl
  rw [← e]
  have ev : ∀ x, a.op (X (Sum.inr x)) - oW p n q M w ϖ u x ∈ (Level.triv (Ol p) (D.lev (NormFunctor.IwahoriPowerSubgroupPi w n M))).ideal := by
    intro x
    have := hs (Sum.inr x)
    rcases x with z | z
    · convert this using 2
      simp only [oW, Sum.elim_inl, Sum.elim_inr, NormFunctor.opS, Multiset.map_singleton, Multiset.sum_singleton]
      show _ = MonoidAlgebra.single (NormFunctor.LocalProductEmbedding.localProductEmbeddingGL hw (Pi.mulSingle z.1 _)) 1
      rw [NormFunctor.LocalProductEmbedding.localProductEmbedding_mulSingle]; rfl
    · convert this using 2
      simp only [oW, Sum.elim_inr]
      exact (UOperatorCosetSums.operator_diamond_aux hw (jS n S) (jS_eq_Kx_of_notMem hS) (Ol p) z.1 _).symm
  have hk : ∀ x, oW p n q M w ϖ u x ∈ (Level.triv (Ol p) (D.lev (NormFunctor.IwahoriPowerSubgroupPi w n M))).hecke := fun x => by
    have := sub_mem (a.mem (X (Sum.inr x))) (ideal_hecke _ (ev x))
    rwa [sub_sub_cancel] at this
  refine ⟨hk, fun x y => ?_⟩
  have c : a.op (X (Sum.inr x)) * a.op (X (Sum.inr y)) - a.op (X (Sum.inr y)) * a.op (X (Sum.inr x)) ∈
      (Level.triv (Ol p) (D.lev (NormFunctor.IwahoriPowerSubgroupPi w n M))).ideal := by
    have h1 := a.mul (X (Sum.inr x)) (X (Sum.inr y))
    have h2 := a.mul (X (Sum.inr y)) (X (Sum.inr x))
    rw [mul_comm (X (Sum.inr y))] at h2
    have := sub_mem h2 h1
    rwa [sub_sub_sub_cancel_left] at this
  exact comm_congr _ (a.mem _) (a.mem _) c (ev x) (ev y)
end AuxiliaryPlaceOperators
end WeightedShifting
end
end
section
open scoped Classical
open NumberField MvPolynomial
open AdelicSymplecticBasics (Pl Fv)
open CharactersWithLocalConditions WeilDeligneTheory
open AutomorphyLiftingStatement hiding Pl
open ArithmeticGroupCohomology (Level GLa localToAdelicGL localComponentGL prodGL dbl)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace WeightedShifting
namespace LocalOperatorRestriction
open LocalHeckeOperators PlaceHeckeIdeal
variable {F : Fld} [NumberField F] [IsCMField F]

abbrev PlacesOffSAndW (S : Finset (Pl F)) {q : ℕ} (w : Fin q → Pl F) : Type := {v : Pl F // v ∉ S ∧ ∀ i, w i ≠ v}

theorem res_q (p : ℕ) [Fact p.Prime] (n q M : ℕ) (S : Finset (Pl F)) (w : Fin q → Pl F) (v : PlacesOffSAndW S w) :
    (levelTaylorWiles p n q M S w).res (localToAdelicGL v.1) = Level.triv (Ol p) (SymplecticTransfer.IntegralGLSubgroup v.1 (Fin n)) := by
  have he : ¬ ∃ i, w i = v.1 := fun ⟨i, h⟩ => v.2.2 i h
  refine level_eq _ _ (Subgroup.ext fun x => ?_) fun k => rfl
  show localToAdelicGL v.1 x ∈ prodGL _ ↔ _
  constructor
  · intro h
    have := mem_prod.1 h v.1
    simpa [cmp_loc, v.2.1, he] using this
  · intro h
    refine loc_mem (J := fun u => if u ∈ S then ⊤ else if ∃ i, w i = u then NormFunctor.IwahoriPowerSubgroup (v := u) n M else SymplecticTransfer.IntegralGLSubgroup u (Fin n)) ?_
    simpa [v.2.1, he] using h

def opV (p : ℕ) [Fact p.Prime] (n : ℕ) (S : Finset (Pl F)) {q : ℕ} (w : Fin q → Pl F)
    (x : Σ v : PlacesOffSAndW S w, GL (Fin n) (Fv F v.1)) : MonoidAlgebra (Ol p) (GLa F n) :=
  dbl (Ol p) (localToAdelicGL x.1.1) (SymplecticTransfer.IntegralGLSubgroup x.1.1 (Fin n)) x.2

theorem operator_mem_hecke_and_commutator_mem_ideal (p : ℕ) [Fact p.Prime] (n q M : ℕ) (S : Finset (Pl F)) (w : Fin q → Pl F)
    (x y : Σ v : PlacesOffSAndW S w, GL (Fin n) (Fv F v.1)) (hx : ∀ i j, i ≠ j → x.2.val i j = 0)
    (hy : ∀ i j, i ≠ j → y.2.val i j = 0) :
    opV p n S w x ∈ (levelTaylorWiles p n q M S w).hecke ∧
    opV p n S w x * opV p n S w y - opV p n S w y * opV p n S w x ∈ (levelTaylorWiles p n q M S w).ideal := by
  obtain ⟨v, δ⟩ := x
  obtain ⟨v', δ'⟩ := y
  have pl := fun (u : PlacesOffSAndW S w) (d d' : GL (Fin n) (Fv F u.1)) (hd : ∀ i j, i ≠ j → d.val i j = 0)
      (hd' : ∀ i j, i ≠ j → d'.val i j = 0) =>
    PlaceHeckeIdeal.place (levelTaylorWiles p n q M S w) u.1 (localToAdelicGL u.1) (fun x hx => fac u.1 x hx) (res_q p n q M S w u) d d' hd hd'
  refine ⟨(pl v δ δ hx hx).1, ?_⟩
  by_cases e : v = v'
  · subst e
    exact (pl v δ δ' hx hy).2
  · have e' : v.1 ≠ v'.1 := fun h => e (Subtype.ext h)
    show dbl (Ol p) (localToAdelicGL v.1) _ _ * dbl (Ol p) (localToAdelicGL v'.1) _ _ -
      dbl (Ol p) (localToAdelicGL v'.1) _ _ * dbl (Ol p) (localToAdelicGL v.1) _ _ ∈ _
    rw [dbl_map _ _ _ (orb_fin v.1 _ hx), dbl_map _ _ _ (orb_fin v'.1 _ hy),
      mapDomain_mul_mapDomain_comm₂ _ _ (fun a c => loc_comm (Ne.symm e') a c), sub_self]
    exact zero_mem _

def LocAt {p : ℕ} [Fact p.Prime] {n : ℕ} (v : Pl F) (t : MonoidAlgebra (Ol p) (GLa F n)) : Prop :=
  ∃ t₀ : MonoidAlgebra (Ol p) (GL (Fin n) (Fv F v)), t = MonoidAlgebra.mapDomain (localToAdelicGL v) t₀

theorem locAt_comm {p : ℕ} [Fact p.Prime] {n : ℕ} {v v' : Pl F} (e : v ≠ v') {t t' : MonoidAlgebra (Ol p) (GLa F n)} (h : LocAt v t)
    (h' : LocAt v' t') : t * t' - t' * t = 0 := by
  obtain ⟨t₀, rfl⟩ := h
  obtain ⟨t₀', rfl⟩ := h'
  rw [mapDomain_mul_mapDomain_comm₂ _ _ (fun a c => loc_comm (Ne.symm e) a c), sub_self]

theorem locAt_opV_of_diagonal {p : ℕ} [Fact p.Prime] {n q : ℕ} {S : Finset (Pl F)} {w : Fin q → Pl F}
    (x : Σ v : PlacesOffSAndW S w, GL (Fin n) (Fv F v.1)) (hx : ∀ i j, i ≠ j → x.2.val i j = 0) : LocAt x.1.1 (opV p n S w x) :=
  ⟨_, dbl_map _ _ _ (orb_fin x.1.1 _ hx)⟩

theorem locAt_oW {p : ℕ} [Fact p.Prime] {n q M : ℕ} {w : Fin q → Pl F} (ϖ u : ∀ i, (Fv F (w i))ˣ)
    (x : (Fin q × Fin n) ⊕ (Fin q × Fin n)) :
    LocAt (w (Sum.elim Prod.fst Prod.fst x)) (AuxiliaryPlaceOperators.oW p n q M w ϖ u x) := by
  rcases x with z | z
  · exact ⟨MonoidAlgebra.single _ 1, (MonoidAlgebra.mapDomain_single).symm⟩
  · exact ⟨_, dbl_map _ _ _ (UOperatorCosetSums.finite_orbit_iwahoriPowerSubgroup (M := M) (w z.1) _)⟩
end LocalOperatorRestriction
end WeightedShifting
end
end
section
open scoped Classical
open NumberField MvPolynomial
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open CharactersWithLocalConditions WeilDeligneTheory
open AutomorphyLiftingStatement hiding Pl
open ArithmeticGroupCohomology (Level GLa localToAdelicGL localComponentGL prodGL dbl)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace WeightedShifting
namespace OperatorGenerationAction
open LocalHeckeOperators PlaceHeckeIdeal AuxiliaryPlaceOperators LocalOperatorRestriction
variable {F : Fld} [NumberField F] [IsCMField F]

theorem gen_ops (p : ℕ) [Fact p.Prime] (n q M : ℕ) (S : Finset (Pl F)) {w : Fin q → Pl F} (ϖ u : ∀ i, (Fv F (w i))ˣ)
    (hw : Function.Injective w) (hS : ∀ i, w i ∉ S) (htw : ∀ i, NormFunctor.TaylorWilesLocalData₂ (v := w i) M (ϖ i) (u i)) {I : Type}
    (kind : I → (Σ v : PlacesOffSAndW S w, GL (Fin n) (Fv F v.1)) ⊕ ((Fin q × Fin n) ⊕ (Fin q × Fin n)))
    (hd : ∀ i x, kind i = Sum.inl x → ∀ a b, a ≠ b → x.2.val a b = 0) :
    (∀ i, Sum.elim (opV p n S w) (oW p n q M w ϖ u) (kind i) ∈ (levelTaylorWiles p n q M S w).hecke) ∧
    ∀ i j, Sum.elim (opV p n S w) (oW p n q M w ϖ u) (kind i) * Sum.elim (opV p n S w) (oW p n q M w ϖ u) (kind j) -
      Sum.elim (opV p n S w) (oW p n q M w ϖ u) (kind j) * Sum.elim (opV p n S w) (oW p n q M w ϖ u) (kind i) ∈
        (levelTaylorWiles p n q M S w).ideal := by
  have W := taylorWiles_operators p n q M S ϖ u hw hS htw
  refine ⟨fun i => ?_, fun i j => ?_⟩
  · rcases hi : kind i with x | x
    · exact (operator_mem_hecke_and_commutator_mem_ideal p n q M S w x x (hd i x hi) (hd i x hi)).1
    · exact W.1 x
  · rcases hi : kind i with x | x <;> rcases hj : kind j with y | y <;> simp only [Sum.elim_inl, Sum.elim_inr]
    · exact (operator_mem_hecke_and_commutator_mem_ideal p n q M S w x y (hd i x hi) (hd j y hj)).2
    · rw [locAt_comm (x.1.2.2 _).symm (locAt_opV_of_diagonal x (hd i x hi)) (locAt_oW ϖ u y)]; exact zero_mem _
    · rw [locAt_comm (y.1.2.2 _) (locAt_oW ϖ u x) (locAt_opV_of_diagonal y (hd j y hj))]; exact zero_mem _
    · exact W.2 x y
end OperatorGenerationAction
end WeightedShifting

namespace WeightedShifting
namespace OperatorGenerationAction
open LocalHeckeOperators PlaceHeckeIdeal AuxiliaryPlaceOperators LocalOperatorRestriction
variable {F : Fld} [NumberField F] [IsCMField F]

theorem act_q (p : ℕ) [Fact p.Prime] (n q M : ℕ) (S : Finset (Pl F)) (w : Fin q → Pl F) (ϖ u : ∀ i, (Fv F (w i))ˣ)
    (Pq : Fin q → Ideal Zb) (φ τ : Fin q → G) (hc : ∀ v ∈ S, cP v ∈ S) (ht : IsTaylorWilesData S M w ϖ u Pq φ τ) :
    ∃ a : (levelTaylorWiles p n q M S w).Act (HeckeRingGLTaylorWiles p n q (addTaylorWilesPlaces S w)), IsHeckeActionGLTaylorWiles ϖ u a := by
  have hS : ∀ i, w i ∉ S := fun i => (ht.off i).1
  have vS : ∀ x : IxG n (addTaylorWilesPlaces S w), x.1.1 ∉ S ∧ ∀ i, w i ≠ x.1.1 := fun x => by
    have h := x.1.2.1
    simp only [addTaylorWilesPlaces, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and, not_or, not_exists] at h
    exact ⟨h.1.1, h.1.2⟩
  have vC : ∀ i : Fin q, cP (w i) ∉ S ∧ ∀ j, w j ≠ cP (w i) := fun i =>
    ⟨fun h => hS i (by simpa [AutomorphyLiftingStatement.cPl_cPl] using hc _ h), fun j e => (ht.off i).2.2 ⟨j, e⟩⟩
  let kind : IxG n (addTaylorWilesPlaces S w) ⊕ (Fin q × Fin n) ⊕ (Fin q × Fin n) ⊕ (Fin q × Fin (n + 1)) →
      (Σ v : PlacesOffSAndW S w, GL (Fin n) (Fv F v.1)) ⊕ ((Fin q × Fin n) ⊕ (Fin q × Fin n)) :=
    Sum.elim (fun x => Sum.inl ⟨⟨x.1.1, vS x⟩, tb x.1.1 n (x.2.1 : ℕ) x.2.2⟩)
      (Sum.elim (fun z => Sum.inr (Sum.inl z)) (Sum.elim (fun z => Sum.inr (Sum.inr z))
        fun z => Sum.inl ⟨⟨cP (w z.1), vC z.1⟩, UnitaryTraceFormula.tk (cP (w z.1)) n z.2⟩))
  have hd : ∀ i x, kind i = Sum.inl x → ∀ a b, a ≠ b → x.2.val a b = 0 := by
    intro i x hi
    rcases i with y | z | z | z <;> simp only [kind, Sum.elim_inl, Sum.elim_inr, reduceCtorEq, Sum.inl.injEq] at hi <;>
      subst hi
    · exact signedMinusculeDiagonal_apply_of_ne _ _ _
    · exact minusculeDiagonal_apply_of_ne _ _
  obtain ⟨mem, comm⟩ := gen_ops p n q M S ϖ u ht.inj hS ht.auxiliaryLocalDatum₂ kind hd
  obtain ⟨a, -, ha⟩ := (ArithmeticGroupCohomology.actMk (Ol p) (GLa F n) _ (levelTaylorWiles p n q M S w)).1 _ mem comm
  refine ⟨a, fun x => ?_, fun z => ?_, fun z => ?_, fun z => ?_⟩ <;>
    (rw [ha]; convert zero_mem (levelTaylorWiles p n q M S w).ideal using 1; exact sub_eq_zero.2 rfl)
end OperatorGenerationAction
end WeightedShifting
end
end
section
open AdelicSymplecticBasics (Pl)
noncomputable section
namespace WeightedShifting
theorem glTaylorWilesActionExists_holds : GLTaylorWilesActionExists := fun _ _ _ p _ n q M S w ϖ u Pq φ τ hc ht =>
  OperatorGenerationAction.act_q p n q M S w ϖ u Pq φ τ hc ht
end WeightedShifting
end
end
section
open NumberField MvPolynomial
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open CharactersWithLocalConditions WeilDeligneTheory
open AutomorphyLiftingStatement hiding Pl
set_option linter.unusedVariables false
open scoped Classical
noncomputable section
namespace WeightedShifting
namespace StabiliserLevelStatements
abbrev flagStabiliserIn {F : Fld} [NumberField F] {n : ℕ} (Γ : Subgroup (ArithmeticGroupCohomology.GLq F n)) (Fl : Finset (Submodule F (Fin n → F))) :
    Subgroup Γ :=
  IntegralDuality.subspaceFamilyStabilizer ((IntegralDuality.stdRep F (Fin n)).comp Γ.subtype) ↑Fl
abbrev flagStabiliserToAdelic {F : Fld} [NumberField F] {n : ℕ} (Γ : Subgroup (ArithmeticGroupCohomology.GLq F n)) (Fl : Finset (Submodule F (Fin n → F))) :
    flagStabiliserIn Γ Fl →* ArithmeticGroupCohomology.GLa F n :=
  ((ArithmeticGroupCohomology.rationalToAdelicGL₅ F n).comp Γ.subtype).comp (flagStabiliserIn Γ Fl).subtype
def IsProjQ {F : Fld} [NumberField F] {n : ℕ} (Q : Finset (Pl F)) (e : ArithmeticGroupCohomology.GLa F n →* ArithmeticGroupCohomology.GLa F n) : Prop :=
  (∀ g v, ArithmeticGroupCohomology.localComponentGL v (e g) = if v ∈ Q then ArithmeticGroupCohomology.localComponentGL v g else 1) ∧ (∀ g, e (e g) = e g) ∧
    (∀ g h, e h = 1 → e g * h = h * e g)
def OperatorsSupportedOffAuxiliaryPlaces : Prop := ∀ (F : Fld) [NumberField F] [IsCMField F] (p : ℕ) [Fact p.Prime] (n q M : ℕ) (S : Finset (Pl F))
  (w : Fin q → Pl F) (ϖ u : ∀ i, (Fv F (w i))ˣ) (a : (levelTaylorWiles p n q M S w).Act (HeckeRingGLTaylorWiles p n q (addTaylorWilesPlaces S w)))
  (A' : (hyperspecialAwayLevel p n (addTaylorWilesPlaces S w)).Act (HeckeRingGLAwayS p n (addTaylorWilesPlaces S w))) (e : ArithmeticGroupCohomology.GLa F n →* ArithmeticGroupCohomology.GLa F n),
  IsProjQ (addTaylorWilesPlaces S w \ S) e → IsHeckeActionGLTaylorWiles ϖ u a → IsSphG p A' → ∀ t : HeckeRingGLAwayS p n (addTaylorWilesPlaces S w),
  ∃ z : MonoidAlgebra (Ol p) (ArithmeticGroupCohomology.GLa F n), (∀ g ∈ z.coeff.support, e g = 1) ∧
    a.op (rename Sum.inl t) - z ∈ (levelTaylorWiles p n q M S w).ideal ∧ A'.op t - z ∈ (hyperspecialAwayLevel p n (addTaylorWilesPlaces S w)).ideal
def LevelPairAndProjection : Prop := ∀ (F : Fld) [NumberField F] [IsCMField F] (p : ℕ) [Fact p.Prime] (n q M : ℕ) (S : Finset (Pl F))
  (w : Fin q → Pl F) (e : ArithmeticGroupCohomology.GLa F n →* ArithmeticGroupCohomology.GLa F n), IsProjQ (addTaylorWilesPlaces S w \ S) e →
  (∀ g ∈ (levelTaylorWiles p n q M S w).K, e g ∈ (levelTaylorWiles p n q M S w).K) ∧
    ∀ g, g ∈ (hyperspecialAwayLevel p n (addTaylorWilesPlaces S w)).K ↔ (e g)⁻¹ * g ∈ (levelTaylorWiles p n q M S w).K
def CosetStabiliserKilledByPower : Prop := ∀ (F : Fld) [NumberField F] [IsCMField F] (p : ℕ) [Fact p.Prime] (n q M k B : ℕ) (S : Finset (Pl F))
  (m m' : Pl F → ℕ) (w : Fin q → Pl F) (ϖ u : ∀ i, (Fv F (w i))ˣ) (Pq : Fin q → Ideal Zb) (φ τ : Fin q → G)
  (Γ : Subgroup (ArithmeticGroupCohomology.GLq F n)) (Fl : Finset (Submodule F (Fin n → F)))
  (A' : (hyperspecialAwayLevel p n (addTaylorWilesPlaces S w)).Act (HeckeRingGLAwayS p n (addTaylorWilesPlaces S w))) (I₃ : Ideal (HeckeRingGLAwayS p n (addTaylorWilesPlaces S w))) (e : ArithmeticGroupCohomology.GLa F n →* ArithmeticGroupCohomology.GLa F n)
  (x : ArithmeticGroupCohomology.GLa F n),
  (∀ v ∈ S, cP v ∈ S) → IsTaylorWilesData S M w ϖ u Pq φ τ → IsSphG p A' → cong n S m' ≤ Γ → Γ ≤ cong n S m →
  (∀ i, m' (w i) = 1 ∧ m' (cP (w i)) = 1) → KillsFaceCohomology A' m' k B I₃ →
  Fl.Nonempty → (∀ W ∈ Fl, W ≠ ⊤ ∧ W ≠ ⊥) → (∀ W ∈ Fl, ∀ W' ∈ Fl, W ≤ W' ∨ W' ≤ W) →
  IsProjQ (addTaylorWilesPlaces S w \ S) e → e x = x → ∀ j ≤ B, ∀ t ∈ I₃ ^ (B + 1),
  ∀ y : AutomorphicCohomology.coefficientCohomology A' ((1 : Representation (Ol p) (flagStabiliserIn Γ Fl) (Ok p k)).comp
      (componentConjugateStabiliser (flagStabiliserToAdelic Γ Fl) e (levelTaylorWiles p n q M S w).K x).subtype)
      ((flagStabiliserToAdelic Γ Fl).comp (componentConjugateStabiliser (flagStabiliserToAdelic Γ Fl) e (levelTaylorWiles p n q M S w).K x).subtype) j, t • y = 0
def PrincipalCongruenceLeKOne : Prop := ∀ (F : Type) [Field F] [NumberField F] (v : Pl F) (n M : ℕ), UnitaryTraceFormula.PrincipalCongruenceSubgroup₆ v n 1 ≤ NormFunctor.IwahoriPowerSubgroup (v := v) n M
end StabiliserLevelStatements
end WeightedShifting
end
end
section
open NumberField MvPolynomial
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open CharactersWithLocalConditions WeilDeligneTheory
open AutomorphyLiftingStatement hiding Pl
set_option linter.unusedVariables false
open scoped Classical
noncomputable section
namespace WeightedShifting
namespace GeometricKillingProduct
open StabiliserLevelStatements
theorem memProd {F : Fld} [NumberField F] {n : ℕ} (J : ∀ v : Pl F, Subgroup (GL (Fin n) (Fv F v))) (g : ArithmeticGroupCohomology.GLa F n) :
    g ∈ ArithmeticGroupCohomology.prodGL J ↔ ∀ v, ArithmeticGroupCohomology.localComponentGL v g ∈ J v := by
  simp [ArithmeticGroupCohomology.prodGL, Subgroup.mem_iInf]
theorem glExt {F : Fld} [NumberField F] {n : ℕ} {g h : ArithmeticGroupCohomology.GLa F n} (H : ∀ v, ArithmeticGroupCohomology.localComponentGL v g = ArithmeticGroupCohomology.localComponentGL v h) : g = h := by
  apply Units.ext
  apply Matrix.ext
  intro i j
  apply AutomorphicRepresentationsGL.ext_ev
  intro v
  have := congrArg (fun x : GL (Fin n) (Fv F v) => (x : Matrix (Fin n) (Fin n) (Fv F v)) i j) (H v)
  simpa [ArithmeticGroupCohomology.localComponentGL] using this
theorem levelPairAndProjection_holds : LevelPairAndProjection := by
  intro F _ _ p _ n q M S w e hP
  obtain ⟨h1, -, -⟩ := hP
  refine ⟨fun g hg => ?_, fun g => ?_⟩
  · simp only [levelTaylorWiles, ArithmeticGroupCohomology.Level.triv, memProd] at hg ⊢
    intro v
    rw [h1]
    by_cases hv : v ∈ addTaylorWilesPlaces S w \ S
    · rw [if_pos hv]; exact hg v
    · rw [if_neg hv]; exact Subgroup.one_mem _
  · simp only [levelTaylorWiles, hyperspecialAwayLevel, ArithmeticGroupCohomology.Level.triv, memProd, map_mul, map_inv, h1]
    constructor
    · intro hg v
      have := hg v
      by_cases hv : v ∈ addTaylorWilesPlaces S w \ S
      · simp [hv]
      · simp only [hv, if_false, inv_one, one_mul]
        by_cases hS : v ∈ S
        · simp [hS]
        · have hA : v ∉ addTaylorWilesPlaces S w := fun h => hv (Finset.mem_sdiff.2 ⟨h, hS⟩)
          have hw : ¬ ∃ i, w i = v := fun ⟨i, hi⟩ => hA (by simp [addTaylorWilesPlaces, ← hi])
          simpa [hS, hw, hA] using this
    · intro hg v
      have := hg v
      by_cases hA : v ∈ addTaylorWilesPlaces S w
      · simp [hA]
      · have hS : v ∉ S := fun h => hA (by simp [addTaylorWilesPlaces, h])
        have hv : v ∉ addTaylorWilesPlaces S w \ S := fun h => hA (Finset.mem_sdiff.1 h).1
        have hw : ¬ ∃ i, w i = v := fun ⟨i, hi⟩ => hA (by simp [addTaylorWilesPlaces, ← hi])
        simpa [hS, hw, hA, hv] using this
end GeometricKillingProduct
end WeightedShifting
end
end
section
open NumberField MvPolynomial
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open CharactersWithLocalConditions WeilDeligneTheory
open AutomorphyLiftingStatement hiding Pl
set_option linter.unusedVariables false
open scoped Classical
noncomputable section
namespace WeightedShifting
namespace OffSupportOperators
open StabiliserLevelStatements
def Off {Λ 𝒢 : Type} [CommRing Λ] [Group 𝒢] (e : 𝒢 →* 𝒢) (z : MonoidAlgebra Λ 𝒢) : Prop := ∀ g ∈ z.coeff.support, e g = 1
variable {Λ 𝒢 : Type} [CommRing Λ] [Group 𝒢] (e : 𝒢 →* 𝒢)
theorem off_zero : Off e (0 : MonoidAlgebra Λ 𝒢) := by
  intro g hg; simp at hg
theorem off_add {x y : MonoidAlgebra Λ 𝒢} (hx : Off e x) (hy : Off e y) : Off e (x + y) := by
  intro g hg
  rw [MonoidAlgebra.coeff_add] at hg
  rcases Finset.mem_union.1 (Finsupp.support_add hg) with h | h
  · exact hx g h
  · exact hy g h
theorem off_mul {x y : MonoidAlgebra Λ 𝒢} (hx : Off e x) (hy : Off e y) : Off e (x * y) := by
  intro g hg
  obtain ⟨a, ha, b, hb, rfl⟩ := Finset.mem_mul.1 (MonoidAlgebra.support_coeff_mul_subset x y hg)
  rw [map_mul, hx a ha, hy b hb, one_mul]
theorem off_single {g : 𝒢} (c : Λ) (hg : e g = 1) : Off e (MonoidAlgebra.single g c) := by
  intro h hh
  rw [MonoidAlgebra.coeff_single] at hh
  rw [Finset.mem_singleton.1 (Finsupp.support_single_subset hh)]
  exact hg
theorem off_alg (c : Λ) : Off e (algebraMap Λ (MonoidAlgebra Λ 𝒢) c) := by
  rw [MonoidAlgebra.coe_algebraMap]
  exact off_single e _ (map_one e)
theorem off_dbl {H : Type} [Group H] (j : H →* 𝒢) (Kw : Subgroup H) (δ : H) (hj : ∀ h, e (j h) = 1) :
    Off e (ArithmeticGroupCohomology.dbl Λ j Kw δ) := by
  unfold ArithmeticGroupCohomology.dbl
  exact finsum_mem_induction (Off e) (off_zero e) (fun x y hx hy => off_add e hx hy)
    (fun h _ => off_single e _ (hj _))
theorem op_add {T : Type} [CommRing T] [Algebra Λ T] {L : ArithmeticGroupCohomology.Level Λ 𝒢} (a : L.Act T) {s t : T}
    {z₁ z₂ : MonoidAlgebra Λ 𝒢} (h₁ : a.op s - z₁ ∈ L.ideal) (h₂ : a.op t - z₂ ∈ L.ideal) :
    a.op (s + t) - (z₁ + z₂) ∈ L.ideal := by
  have := add_mem (add_mem (a.add s t) h₁) h₂
  convert this using 1; abel
theorem op_mul {T : Type} [CommRing T] [Algebra Λ T] {L : ArithmeticGroupCohomology.Level Λ 𝒢} (a : L.Act T) {s t : T}
    {z₁ z₂ : MonoidAlgebra Λ 𝒢} (h₁ : a.op s - z₁ ∈ L.ideal) (h₂ : a.op t - z₂ ∈ L.ideal) :
    a.op (s * t) - z₁ * z₂ ∈ L.ideal := by
  have := add_mem (add_mem (a.mul s t) (a.mem t _ h₁)) (L.ideal.mul_mem_left z₁ h₂)
  convert this using 1; noncomm_ring
end OffSupportOperators
end WeightedShifting
end
end
section
open NumberField MvPolynomial
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open CharactersWithLocalConditions WeilDeligneTheory
open AutomorphyLiftingStatement hiding Pl
set_option linter.unusedVariables false
open scoped Classical
noncomputable section
namespace WeightedShifting
namespace OffSupportVanishing
open StabiliserLevelStatements OffSupportOperators
theorem cmpLocNe {F : Fld} [NumberField F] {n : ℕ} {v u : Pl F} (h : u ≠ v) (x : GL (Fin n) (Fv F v)) :
    ArithmeticGroupCohomology.localComponentGL u (ArithmeticGroupCohomology.localToAdelicGL v x) = 1 :=
  Units.ext (Matrix.ext fun a b => (AutomorphicRepresentationsGL.ev_update_ne h _ _).trans (by simp [Matrix.one_apply, apply_ite (AutomorphicRepresentationsGL.ev u)]))
theorem eLoc {F : Fld} [NumberField F] {n : ℕ} {Q : Finset (Pl F)} {e : ArithmeticGroupCohomology.GLa F n →* ArithmeticGroupCohomology.GLa F n} (hP : IsProjQ Q e)
    {v : Pl F} (hv : v ∉ Q) (x : GL (Fin n) (Fv F v)) : e (ArithmeticGroupCohomology.localToAdelicGL v x) = 1 :=
  GeometricKillingProduct.glExt fun u => by
    rw [hP.1, map_one]
    split_ifs with hu
    · exact cmpLocNe (fun h => hv (by rw [← h]; exact hu)) x
    · rfl
theorem offZ : OperatorsSupportedOffAuxiliaryPlaces := by
  intro F _ _ p _ n q M S w ϖ u a A' e hP hQ hG t
  induction t using MvPolynomial.induction_on with
  | C c =>
    exact ⟨algebraMap _ _ c, off_alg e c, by simpa [MvPolynomial.algebraMap_eq] using a.alg c,
      by simpa [MvPolynomial.algebraMap_eq] using A'.alg c⟩
  | add s t hs ht =>
    obtain ⟨z₁, o₁, a₁, b₁⟩ := hs
    obtain ⟨z₂, o₂, a₂, b₂⟩ := ht
    exact ⟨z₁ + z₂, off_add e o₁ o₂, by rw [map_add]; exact op_add a a₁ a₂, op_add A' b₁ b₂⟩
  | mul_X s x hs =>
    obtain ⟨z₁, o₁, a₁, b₁⟩ := hs
    refine ⟨z₁ * ArithmeticGroupCohomology.dbl (Ol p) (ArithmeticGroupCohomology.localToAdelicGL x.1.1) (SymplecticTransfer.IntegralGLSubgroup x.1.1 (Fin n))
      (if x.2.2 then UnitaryTraceFormula.tk x.1.1 n x.2.1 else (UnitaryTraceFormula.tk x.1.1 n x.2.1)⁻¹),
      off_mul e o₁ (off_dbl e _ _ _ fun h => eLoc hP ?_ h), ?_, op_mul A' b₁ (hG x)⟩
    · exact fun h => x.1.2.1 (Finset.mem_sdiff.1 h).1
    · rw [map_mul, rename_X]; exact op_mul a a₁ (hQ.1 x)
end OffSupportVanishing
end WeightedShifting
end
end
section
open NumberField MvPolynomial
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open CharactersWithLocalConditions WeilDeligneTheory
open AutomorphyLiftingStatement hiding Pl
set_option linter.unusedVariables false
open scoped Classical
noncomputable section
namespace WeightedShifting
namespace TranslatedFlagStabiliser
open StabiliserLevelStatements
variable {F : Fld} [NumberField F] {n : ℕ}
theorem memStabF {Γ' V : Type} [Group Γ'] [AddCommGroup V] [Module F V] (σ : Representation F Γ' V)
    (Fs : Set (Submodule F V)) (γ : Γ') : γ ∈ IntegralDuality.subspaceFamilyStabilizer σ Fs ↔ ∀ W ∈ Fs, ∀ v, σ γ v ∈ W ↔ v ∈ W := Iff.rfl
theorem stdInv (g : ArithmeticGroupCohomology.GLq F n) (u : Fin n → F) : IntegralDuality.stdRep F (Fin n) g (IntegralDuality.stdRep F (Fin n) g⁻¹ u) = u := by
  rw [← Module.End.mul_apply, ← map_mul, mul_inv_cancel, map_one, Module.End.one_apply]
theorem stdInv' (g : ArithmeticGroupCohomology.GLq F n) (u : Fin n → F) : IntegralDuality.stdRep F (Fin n) g⁻¹ (IntegralDuality.stdRep F (Fin n) g u) = u := by
  rw [← Module.End.mul_apply, ← map_mul, inv_mul_cancel, map_one, Module.End.one_apply]
theorem memMap (g : ArithmeticGroupCohomology.GLq F n) (W : Submodule F (Fin n → F)) (v : Fin n → F) :
    v ∈ W.map (IntegralDuality.stdRep F (Fin n) g⁻¹) ↔ IntegralDuality.stdRep F (Fin n) g v ∈ W := by
  constructor
  · rintro ⟨u, hu, rfl⟩
    rwa [stdInv]
  · intro h
    exact ⟨_, h, stdInv' g v⟩
abbrev flT (g : ArithmeticGroupCohomology.GLq F n) (Fl : Finset (Submodule F (Fin n → F))) : Finset (Submodule F (Fin n → F)) :=
  Fl.image fun W => W.map (IntegralDuality.stdRep F (Fin n) g⁻¹)
theorem flT_nonempty_proper_chain (g : ArithmeticGroupCohomology.GLq F n) {Fl : Finset (Submodule F (Fin n → F))} (hne : Fl.Nonempty)
    (hpr : ∀ W ∈ Fl, W ≠ ⊤ ∧ W ≠ ⊥) (hch : ∀ W ∈ Fl, ∀ W' ∈ Fl, W ≤ W' ∨ W' ≤ W) :
    (flT g Fl).Nonempty ∧ (∀ W ∈ flT g Fl, W ≠ ⊤ ∧ W ≠ ⊥) ∧ (∀ W ∈ flT g Fl, ∀ W' ∈ flT g Fl, W ≤ W' ∨ W' ≤ W) := by
  refine ⟨hne.image _, ?_, ?_⟩
  · intro W' hW'
    obtain ⟨W, hW, rfl⟩ := Finset.mem_image.1 hW'
    refine ⟨fun h => (hpr W hW).1 ?_, fun h => (hpr W hW).2 ?_⟩
    · rw [eq_top_iff]
      intro u _
      have : IntegralDuality.stdRep F (Fin n) g⁻¹ u ∈ W.map (IntegralDuality.stdRep F (Fin n) g⁻¹) := by rw [h]; trivial
      rwa [memMap, stdInv] at this
    · rw [eq_bot_iff]
      intro u hu
      have h1 : IntegralDuality.stdRep F (Fin n) g⁻¹ u ∈ W.map (IntegralDuality.stdRep F (Fin n) g⁻¹) := ⟨u, hu, rfl⟩
      rw [h, Submodule.mem_bot] at h1
      rw [Submodule.mem_bot, ← stdInv g u, h1, map_zero]
  · intro W₁ h₁ W₂ h₂
    obtain ⟨V₁, hV₁, rfl⟩ := Finset.mem_image.1 h₁
    obtain ⟨V₂, hV₂, rfl⟩ := Finset.mem_image.1 h₂
    rcases hch V₁ hV₁ V₂ hV₂ with h | h
    · exact Or.inl (Submodule.map_mono h)
    · exact Or.inr (Submodule.map_mono h)
theorem flagIff (γ g : ArithmeticGroupCohomology.GLq F n) (W : Submodule F (Fin n → F)) :
    (∀ v, IntegralDuality.stdRep F (Fin n) (g⁻¹ * γ * g) v ∈ W.map (IntegralDuality.stdRep F (Fin n) g⁻¹) ↔ v ∈ W.map (IntegralDuality.stdRep F (Fin n) g⁻¹)) ↔
      ∀ u, IntegralDuality.stdRep F (Fin n) γ u ∈ W ↔ u ∈ W := by
  have key : ∀ v, IntegralDuality.stdRep F (Fin n) g (IntegralDuality.stdRep F (Fin n) (g⁻¹ * γ * g) v) =
      IntegralDuality.stdRep F (Fin n) γ (IntegralDuality.stdRep F (Fin n) g v) := by
    intro v
    rw [← Module.End.mul_apply, ← map_mul, ← Module.End.mul_apply, ← map_mul]
    congr 2; group
  simp only [memMap]
  constructor
  · intro h u
    have := h (IntegralDuality.stdRep F (Fin n) g⁻¹ u)
    rwa [key, stdInv] at this
  · intro h v
    rw [key]
    exact h _
theorem kIff (K : Subgroup (ArithmeticGroupCohomology.GLa F n)) (e : ArithmeticGroupCohomology.GLa F n →* ArithmeticGroupCohomology.GLa F n) (x : ArithmeticGroupCohomology.GLa F n) (g γ : ArithmeticGroupCohomology.GLq F n)
    (hgx : x⁻¹ * e (ArithmeticGroupCohomology.rationalToAdelicGL₅ F n g) ∈ K) :
    e (ArithmeticGroupCohomology.rationalToAdelicGL₅ F n (g⁻¹ * γ * g)) ∈ K ↔ x⁻¹ * e (ArithmeticGroupCohomology.rationalToAdelicGL₅ F n γ) * x ∈ K := by
  have h : e (ArithmeticGroupCohomology.rationalToAdelicGL₅ F n (g⁻¹ * γ * g)) =
      (x⁻¹ * e (ArithmeticGroupCohomology.rationalToAdelicGL₅ F n g))⁻¹ * (x⁻¹ * e (ArithmeticGroupCohomology.rationalToAdelicGL₅ F n γ) * x) * (x⁻¹ * e (ArithmeticGroupCohomology.rationalToAdelicGL₅ F n g)) := by
    simp only [map_mul, map_inv]; group
  rw [h, Subgroup.mul_mem_cancel_right K hgx, Subgroup.mul_mem_cancel_left K (inv_mem hgx)]
theorem mem_map_flagStabiliser_level_iff (Γ : Subgroup (ArithmeticGroupCohomology.GLq F n)) (Fl : Finset (Submodule F (Fin n → F))) (K : Subgroup (ArithmeticGroupCohomology.GLa F n))
    (e : ArithmeticGroupCohomology.GLa F n →* ArithmeticGroupCohomology.GLa F n) (x : ArithmeticGroupCohomology.GLa F n) (γ : ArithmeticGroupCohomology.GLq F n) :
    γ ∈ ((componentConjugateStabiliser (flagStabiliserToAdelic Γ Fl) e K x).map (flagStabiliserIn Γ Fl).subtype).map Γ.subtype ↔
      γ ∈ Γ ∧ (∀ W ∈ Fl, ∀ u, IntegralDuality.stdRep F (Fin n) γ u ∈ W ↔ u ∈ W) ∧ x⁻¹ * e (ArithmeticGroupCohomology.rationalToAdelicGL₅ F n γ) * x ∈ K := by
  constructor
  · rintro ⟨a, ⟨b, hb, rfl⟩, rfl⟩
    refine ⟨b.1.2, b.2, ?_⟩
    simpa [componentConjugateStabiliser, flagStabiliserToAdelic] using hb
  · rintro ⟨h1, h2, h3⟩
    exact ⟨⟨γ, h1⟩, ⟨⟨⟨γ, h1⟩, h2⟩, by simpa [componentConjugateStabiliser, flagStabiliserToAdelic] using h3, rfl⟩, rfl⟩
theorem mem_map_stabF_iff (Γ₁ : Subgroup (ArithmeticGroupCohomology.GLq F n)) (Fs : Finset (Submodule F (Fin n → F))) (c : ArithmeticGroupCohomology.GLq F n) :
    c ∈ (IntegralDuality.subspaceFamilyStabilizer ((IntegralDuality.stdRep F (Fin n)).comp Γ₁.subtype) ↑Fs).map Γ₁.subtype ↔
      c ∈ Γ₁ ∧ ∀ W ∈ Fs, ∀ v, IntegralDuality.stdRep F (Fin n) c v ∈ W ↔ v ∈ W := by
  constructor
  · rintro ⟨b, hb, rfl⟩
    exact ⟨b.2, hb⟩
  · rintro ⟨h1, h2⟩
    exact ⟨⟨c, h1⟩, h2, rfl⟩
theorem stabEq (Γ : Subgroup (ArithmeticGroupCohomology.GLq F n)) (Fl : Finset (Submodule F (Fin n → F))) (K : Subgroup (ArithmeticGroupCohomology.GLa F n))
    (e : ArithmeticGroupCohomology.GLa F n →* ArithmeticGroupCohomology.GLa F n) (x : ArithmeticGroupCohomology.GLa F n) (g : ArithmeticGroupCohomology.GLq F n) (hg : g ∈ Γ)
    (hgx : x⁻¹ * e (ArithmeticGroupCohomology.rationalToAdelicGL₅ F n g) ∈ K) :
    ((componentConjugateStabiliser (flagStabiliserToAdelic Γ Fl) e K x).map (flagStabiliserIn Γ Fl).subtype).map Γ.subtype =
      ((IntegralDuality.subspaceFamilyStabilizer ((IntegralDuality.stdRep F (Fin n)).comp (Γ ⊓ K.comap (e.comp (ArithmeticGroupCohomology.rationalToAdelicGL₅ F n))).subtype) ↑(flT g Fl)).map
        (Γ ⊓ K.comap (e.comp (ArithmeticGroupCohomology.rationalToAdelicGL₅ F n))).subtype).map (MulAut.conj g).toMonoidHom := by
  ext γ
  rw [mem_map_flagStabiliser_level_iff, Subgroup.mem_map_equiv, mem_map_stabF_iff, MulAut.conj_symm_apply, Subgroup.mem_inf, Subgroup.mem_comap,
    MonoidHom.coe_comp, Function.comp_apply, kIff K e x g γ hgx, Finset.forall_mem_image]
  simp only [flagIff]
  have hΓ : g⁻¹ * γ * g ∈ Γ ↔ γ ∈ Γ := by
    constructor
    · intro h
      have := Γ.mul_mem (Γ.mul_mem hg h) (Γ.inv_mem hg)
      simpa [mul_assoc] using this
    · intro h
      exact Γ.mul_mem (Γ.mul_mem (Γ.inv_mem hg) h) hg
  rw [hΓ]
  tauto
end TranslatedFlagStabiliser
end WeightedShifting
end
end
section
open NumberField MvPolynomial
set_option linter.unusedVariables false
open scoped Classical
noncomputable section
namespace WeightedShifting
namespace KillingTransfer
theorem killTr {Λ T 𝒢 G₁ G₂ N : Type} [CommRing Λ] [CommRing T] [Algebra Λ T] [Group 𝒢] [Group G₁] [Group G₂]
    [AddCommGroup N] [Module Λ N] {L : ArithmeticGroupCohomology.Level Λ 𝒢} (a : L.Act T) (ρ₁ : Representation Λ G₁ N)
    (ρ₂ : Representation Λ G₂ N) (ι₁ : G₁ →* 𝒢) (ι₂ : G₂ →* 𝒢) (φ : G₁ ≃* G₂) (hι : ∀ g, ι₂ (φ g) = ι₁ g)
    (hρ : ∀ g, ρ₂ (φ g) = ρ₁ g) (j : ℕ) (t : T) (H : ∀ y : AutomorphicCohomology.coefficientCohomology a ρ₂ ι₂ j, t • y = 0) :
    ∀ y : AutomorphicCohomology.coefficientCohomology a ρ₁ ι₁ j, t • y = 0 := by
  intro y
  let E := groupCohomology.mapIso (B := AutomorphicCohomology.coefficientModule a ρ₁ ι₁) (A := AutomorphicCohomology.coefficientModule a ρ₂ ι₂) φ (LinearEquiv.refl T _)
    (fun g => LinearMap.ext fun (f : ArithmeticGroupCohomology.Fn a N) => ArithmeticGroupCohomology.Fn.ext (a := a) fun x => by
      show ρ₁ g (f.val ((ι₁ g)⁻¹ * x)) = ρ₂ (φ g) (f.val ((ι₂ (φ g))⁻¹ * x))
      rw [hι, hρ]) j
  have h1 := H (E.toLinearEquiv y)
  have h2 := congrArg E.toLinearEquiv.symm h1
  rwa [map_smul, LinearEquiv.symm_apply_apply, map_zero] at h2
end KillingTransfer
end WeightedShifting
end
end
section
open NumberField
open AdelicSymplecticBasics (Pl Fv)
set_option linter.unusedVariables false
open scoped Classical
noncomputable section
namespace WeightedShifting
namespace PrincipalCongruenceInclusion
theorem kmKone : StabiliserLevelStatements.PrincipalCongruenceLeKOne := by
  intro F _ _ v n M g hg
  rw [UnitaryTraceFormula.UltrametricIntegralMatrices.Km_eq_principalCongruenceSubgroupGL] at hg
  have hc := SymplecticTransfer.mem_principalCongruenceSubgroupGL.1 hg
  have hI := SymplecticTransfer.mem_integralGLSubgroup.1 (SymplecticTransfer.mem_principalCongruenceSubgroupGL_iff.1 hg).1
  have hq : (SymplecticTransfer.qv v)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (SymplecticTransfer.one_lt_residueCard₇ v)
  have hoff : ∀ a b, a ≠ b → ‖g.val a b‖ < 1 := by
    intro a b hab
    have := hc.1 a b
    simp only [Matrix.sub_apply, Matrix.one_apply, hab, if_false, sub_zero, pow_one] at this
    exact lt_of_le_of_lt this hq
  have hdia : ∀ a, ‖g.val a a - 1‖ < 1 := by
    intro a
    have := hc.1 a a
    simp only [Matrix.sub_apply, Matrix.one_apply_eq, pow_one] at this
    exact lt_of_le_of_lt this hq
  have hnlt : ∀ x : Fv F v, ‖x‖ < 1 → Valued.v x < 1 := fun x h => by
    rwa [← ArithmeticGroupCohomology.HeightProductBounds.absF_coe_eq_norm, NNReal.coe_lt_one, ArithmeticGroupCohomology.HeightQuadraticForm.absF_lt_one_iff] at h
  have hnle : ∀ x : Fv F v, ‖x‖ ≤ 1 → Valued.v x ≤ 1 := fun x h => (ArithmeticGroupCohomology.HeightProductBounds.norm_le_one_iff v x).1 h
  have hIw : g ∈ TameTaylorWilesSystems.IwahoriSubgroup₃ v n := Subgroup.subset_closure
    ⟨fun i j => ⟨hnle _ (hI.1 i j), hnle _ (hI.2 i j)⟩,
      fun i j hij => hnlt _ (hoff i j (fun h => by subst h; exact lt_irrefl _ hij))⟩
  exact ⟨hIw, Subgroup.subset_closure ⟨hIw, fun i => ⟨1, map_one _, by rw [one_pow]; exact hnlt _ (hdia i)⟩⟩⟩
end PrincipalCongruenceInclusion
end WeightedShifting
end
end
