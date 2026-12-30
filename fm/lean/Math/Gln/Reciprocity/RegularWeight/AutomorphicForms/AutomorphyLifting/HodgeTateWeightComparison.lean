import Gln.Reciprocity.RegularWeight.GaloisRepresentations.GaloisPoints.PointIdeals
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.AutomorphyLifting.CrystallineLifting
import Gln.Reciprocity.RegularWeight.AutomorphicForms.BaseChange.Defs
import Gln.Functoriality.SmallRank.AutomorphicForms.Ramanujan.Main
import Gln.Functoriality.SmallRank.GaloisRepresentations.Basics.ArchimedeanWeights
import Gln.Functoriality.SmallRank.AutomorphicForms.TotallyRealFunctoriality.CharacterParameters
import Gln.Functoriality.SmallRank.PadicGroups.LocalLanglands.MainTheorems
import Gln.Functoriality.SmallRank.GaloisRepresentations.FontaineMazurCompatibleSystems.StableLattice
import Gln.Functoriality.SmallRank.AutomorphicForms.UnitarityOfLifts.SatakeTwists
import Gln.Functoriality.SmallRank.AutomorphicForms.LocalComponents.UnitaryTwists
import Gln.Reciprocity.RegularWeight.AutomorphicForms.AutomorphyLifting.CMFieldStatements
import Gln.Functoriality.SmallRank.GaloisRepresentations.Basics.FrobeniusEigenvalues
import Gln.Functoriality.SmallRank.ClassFieldTheory.Reciprocity.Chebotarev
import Gln.Functoriality.SmallRank.ClassFieldTheory.ArtinMap.ReciprocityStatements
import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.CrystallineRings.LiftingStatements
section

open scoped Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement NumberField
open AutomorphicRepresentationsGL (Cusp)
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

noncomputable section
namespace NormFunctor.HodgeTateWeightDictionary
variable {l : ℕ} [Fact l.Prime] {m : ℕ}

theorem mem_mu {L : Fld} [NumberField L] (hm : 0 < m) {ι : Ql l ≃+* ℂ} {μ : LocalLiftingRing.HodgeTateWeightFamily l} {R' : Rep m (Ol l)}
    {π' : Cusp L (Fin m)} (A : DeRhamReciprocity.Aut L ι (AutomorphyLifting.E.hf m) μ R' π') {wt : (L →+* ℂ) → Fin m → ℤ} (hw : π'.Wt wt)
    (j : Qb →+* Ql l) {x : ℤ} (hx : x ∈ μ j) :
    ∃ i : Fin m, x = wt (PolarisedDeformation.rsC L (ι.toRingHom.comp j)) i + ((m : ℤ) - 1) - ((i : ℕ) : ℤ) := by
  have h := A.inf j
  rw [(hw _).2] at h
  have hx' : ((AutomorphyLifting.E.hf m : ℤ) : ℂ) / 2 - (x : ℂ) ∈ (μ j).map fun a : ℤ => ((AutomorphyLifting.E.hf m : ℤ) : ℂ) / 2 - (a : ℂ) :=
    Multiset.mem_map_of_mem _ hx
  rw [← h] at hx'
  obtain ⟨i, -, hi⟩ := Multiset.mem_map.1 hx'
  refine ⟨i, ?_⟩
  have e : ((AutomorphyLifting.E.hf m : ℤ) : ℂ) = (m : ℂ) - 1 := by
    simp only [AutomorphyLifting.E.hf]; push_cast [Nat.cast_sub (show 1 ≤ m by omega)]; ring
  rw [e] at hi
  simp only [AutomorphicRepresentationsGL.rhoB] at hi
  have : (x : ℂ) = ((wt (PolarisedDeformation.rsC L (ι.toRingHom.comp j)) i + ((m : ℤ) - 1) - ((i : ℕ) : ℤ) : ℤ) : ℂ) := by
    push_cast; linear_combination hi
  exact_mod_cast this

theorem mem_wt {L : Fld} [NumberField L] (hm : 0 < m) {ι : Ql l ≃+* ℂ} {μ : LocalLiftingRing.HodgeTateWeightFamily l} {R' : Rep m (Ol l)}
    {π' : Cusp L (Fin m)} (A : DeRhamReciprocity.Aut L ι (AutomorphyLifting.E.hf m) μ R' π') {wt : (L →+* ℂ) → Fin m → ℤ} (hw : π'.Wt wt)
    (τ : L →+* ℂ) (i : Fin m) : ∃ j, ∃ a ∈ μ j, wt τ i = a - ((m : ℤ) - 1) + ((i : ℕ) : ℤ) := by
  obtain ⟨j, hj⟩ := FramedDeformation.CrystallineLiftingExtension.ext_j ι τ
  have h := A.inf j
  rw [hj, (hw τ).2] at h
  have hi : -((wt τ i : ℂ) + AutomorphicRepresentationsGL.rhoB m i) ∈ Finset.univ.val.map fun i : Fin m => -((wt τ i : ℂ) + AutomorphicRepresentationsGL.rhoB m i) :=
    Multiset.mem_map_of_mem _ (Finset.mem_univ_val i)
  rw [h] at hi
  obtain ⟨a, ha, e1⟩ := Multiset.mem_map.1 hi
  refine ⟨j, a, ha, ?_⟩
  have e : ((AutomorphyLifting.E.hf m : ℤ) : ℂ) = (m : ℂ) - 1 := by
    simp only [AutomorphyLifting.E.hf]; push_cast [Nat.cast_sub (show 1 ≤ m by omega)]; ring
  rw [e] at e1
  simp only [AutomorphicRepresentationsGL.rhoB] at e1
  have : (wt τ i : ℂ) = ((a - ((m : ℤ) - 1) + ((i : ℕ) : ℤ) : ℤ) : ℂ) := by
    push_cast; linear_combination e1
  exact_mod_cast this

theorem bound (hm : 1 < m) (ι : Ql l ≃+* ℂ) (μ : LocalLiftingRing.HodgeTateWeightFamily l) : ∃ A₀ : ℕ, ∀ (L : Fld) [NumberField L] [IsCMField L]
    (R' : Rep m (Ol l)) (π' : Cusp L (Fin m)), DeRhamReciprocity.Aut L ι (AutomorphyLifting.E.hf m) μ R' π' → ∀ j, ∀ x ∈ μ j, |x| ≤ A₀ := by
  by_cases h : ∃ (L : Fld) (_ : NumberField L) (_ : IsCMField L) (R' : Rep m (Ol l)) (π' : Cusp L (Fin m)),
      DeRhamReciprocity.Aut L ι (AutomorphyLifting.E.hf m) μ R' π'
  · obtain ⟨L₀, _, _, R₀, π₀, A₀⟩ := h
    obtain ⟨wt, hw⟩ := FramedDeformation.CrystallineLiftingExtension.ra hm ι A₀
    let M : ℕ := Finset.univ.sup fun q : (L₀ →+* ℂ) × Fin m => (wt q.1 q.2).natAbs
    refine ⟨M + m, fun L _ _ R' π' _ j x hx => ?_⟩
    obtain ⟨i, hi⟩ := mem_mu (by omega) A₀ hw j hx
    have h1 : (wt (PolarisedDeformation.rsC L₀ (ι.toRingHom.comp j)) i).natAbs ≤ M :=
      Finset.le_sup (f := fun q : (L₀ →+* ℂ) × Fin m => (wt q.1 q.2).natAbs) (Finset.mem_univ (_, i))
    have h2 := i.2
    rw [hi, abs_le]
    constructor <;> omega
  · exact ⟨0, fun L i1 i2 R' π' hA => absurd ⟨L, i1, i2, R', π', hA⟩ h⟩

theorem wt_bound {L : Fld} [NumberField L] (hm : 0 < m) {ι : Ql l ≃+* ℂ} {μ : LocalLiftingRing.HodgeTateWeightFamily l} {R' : Rep m (Ol l)}
    {π' : Cusp L (Fin m)} (A : DeRhamReciprocity.Aut L ι (AutomorphyLifting.E.hf m) μ R' π') {wt : (L →+* ℂ) → Fin m → ℤ} (hw : π'.Wt wt)
    {A₀ : ℕ} (hA : ∀ j, ∀ x ∈ μ j, |x| ≤ A₀) (τ : L →+* ℂ) (i : Fin m) : |wt τ i| ≤ ((A₀ + m : ℕ) : ℤ) := by
  obtain ⟨j, a, ha, e⟩ := mem_wt hm A hw τ i
  have h1 := abs_le.1 (hA j a ha)
  have h2 := i.2
  rw [e, abs_le]
  push_cast
  constructor <;> omega
end NormFunctor.HodgeTateWeightDictionary
end
end
section
open scoped NumberField Classical
open NumberField
set_option linter.unusedVariables false
noncomputable section
namespace NormFunctor.InfinitesimalCharacterTwist
open RegularReciprocity RegularReciprocity.World
open DworkFamily.St (Fld Qb)
variable {L : Fld} [NumberField L] {m : ℕ}

theorem inf_tw (u : AutomorphicRepresentationsGL.Cusp L (Fin m)) (t : ℝ) (τ : L →+* ℂ) :
    (u.twAbs t).inf τ = (u.inf τ).map (· + (t : ℂ)) := by
  have W := AutomorphicRepresentationsGL.GaloisRepresentationBasics.wtOps (TotallyRealFunctoriality.CentralCharacterParameters.bas LocalLanglandsCorrespondence.Top.localLanglands_supercuspidal)
  rw [AutomorphicRepresentationsGL.GaloisRepresentationBasics.inf_eq, AutomorphicRepresentationsGL.GaloisRepresentationBasics.inf_eq, ((W L m u).1 τ).2.2.2.2.1 (t : ℂ)]
  simp only [AutomorphicRepresentationsGL.pz, Multiset.map_map, Function.comp_def]
  exact Multiset.map_congr rfl fun b _ => by ring

theorem mem_inf {u : AutomorphicRepresentationsGL.Cusp L (Fin m)} {x : ℝ} {a : (L →+* ℂ) → Fin m → ℤ} (ha : (u.twAbs x).Wt a) (τ : L →+* ℂ)
    {z : ℂ} (hz : z ∈ u.inf τ) : ∃ i : Fin m, z = -((a τ i : ℂ) + AutomorphicRepresentationsGL.rhoB m i) - x := by
  have h1 : z + x ∈ (u.twAbs x).inf τ := by rw [inf_tw]; exact Multiset.mem_map_of_mem _ hz
  rw [(ha τ).2] at h1
  obtain ⟨i, -, hi⟩ := Multiset.mem_map.1 h1
  exact ⟨i, by linear_combination -hi⟩

theorem two_x [IsCMField L] {u : AutomorphicRepresentationsGL.Cusp L (Fin m)} (hm : 0 < m) (hu : u.Unitary) {x : ℝ}
    {a : (L →+* ℂ) → Fin m → ℤ} (ha : (u.twAbs x).Wt a) : ∃ N : ℤ, 2 * x = N := by
  obtain ⟨τ⟩ : Nonempty (L →+* ℂ) := inferInstance
  let U' : AutomorphicRepresentationsGL.UC L := ⟨⟨m, u⟩, hm, hu⟩
  have T := CyclicBaseChange.Top.pInf L (Or.inr inferInstance) U' ⟨τ, fun p hp q hq => by
    obtain ⟨z, hz, rfl⟩ := Multiset.mem_map.1 hp
    obtain ⟨z', hz', rfl⟩ := Multiset.mem_map.1 hq
    obtain ⟨i, rfl⟩ := mem_inf ha τ hz
    obtain ⟨j, rfl⟩ := mem_inf ha τ hz'
    refine ⟨a τ j - a τ i + i - j, ?_⟩
    simp [AutomorphicRepresentationsGL.rhoB]
    ring⟩
  let i₀ : Fin m := ⟨0, hm⟩
  have h0 : -((a τ i₀ : ℂ) + AutomorphicRepresentationsGL.rhoB m i₀) ∈ (u.twAbs x).inf τ := by
    rw [(ha τ).2]; exact Multiset.mem_map_of_mem _ (Finset.mem_univ_val i₀)
  rw [inf_tw] at h0
  obtain ⟨z₀, hz₀, e₀⟩ := Multiset.mem_map.1 h0
  rw [AutomorphicRepresentationsGL.GaloisRepresentationBasics.inf_eq] at hz₀
  obtain ⟨b, hb, e₁⟩ := Multiset.mem_map.1 hz₀
  have re0 := RegularReciprocity.TensorDualLaws.exps T τ b hb
  have f0 := congrArg Complex.re e₀
  have f1 := congrArg Complex.re e₁
  simp [AutomorphicRepresentationsGL.rhoB, i₀] at f0 f1
  refine ⟨-(2 * a τ i₀) - ((m : ℤ) - 1) - b.1, ?_⟩
  push_cast
  simp only [i₀] at *
  linarith

theorem alg_of {u : AutomorphicRepresentationsGL.Cusp L (Fin m)} (hm : 0 < m) (hu : u.Unitary) {x : ℝ} {N : ℤ} (hN : 2 * x = N)
    {a : (L →+* ℂ) → Fin m → ℤ} (ha : (u.twAbs x).Wt a) :
    Alg (W := W0) {ofUnitaryCuspForm u hm hu} ((m : ℤ) - 1 - N) := by
  intro j z hz
  rw [isobaricInfinityType, Multiset.singleton_bind] at hz
  change z ∈ u.inf _ at hz
  obtain ⟨i, rfl⟩ := mem_inf ha _ hz
  have hx : (x : ℂ) = N / 2 := by
    have := congrArg (fun r : ℝ => (r : ℂ)) hN
    push_cast at this
    linear_combination this / 2
  refine ⟨a (j.comp (algebraMap L Qb)) i + m - 1 - i, ?_⟩
  rw [hx]
  simp only [AutomorphicRepresentationsGL.rhoB]
  push_cast
  ring

theorem reg_of {u : AutomorphicRepresentationsGL.Cusp L (Fin m)} (hm : 0 < m) (hu : u.Unitary) {x : ℝ}
    {a : (L →+* ℂ) → Fin m → ℤ} (ha : (u.twAbs x).Wt a) : Reg (W := W0) {ofUnitaryCuspForm u hm hu} := by
  intro j
  rw [isobaricInfinityType, Multiset.singleton_bind]
  change (u.inf _).Nodup
  set τ := j.comp (algebraMap L Qb)
  have h := ha τ
  have e : (u.inf τ).map (· + (x : ℂ)) = Finset.univ.val.map fun i => -((a τ i : ℂ) + AutomorphicRepresentationsGL.rhoB m i) := by
    rw [← inf_tw, h.2]
  refine Multiset.Nodup.of_map (· + (x : ℂ)) ?_
  rw [e]
  refine Multiset.Nodup.map (fun i i' hii => ?_) Finset.univ.nodup
  have e2 : (a τ i : ℂ) - (i : ℕ) = (a τ i' : ℂ) - (i' : ℕ) := by
    simp only [AutomorphicRepresentationsGL.rhoB] at hii
    linear_combination -hii
  have e3 : a τ i - ((i : ℕ) : ℤ) = a τ i' - ((i' : ℕ) : ℤ) := by exact_mod_cast e2
  rcases lt_trichotomy i i' with c | c | c
  · have := h.1 c.le
    have : (i : ℕ) < i' := c
    omega
  · exact c
  · have := h.1 c.le
    have : (i' : ℕ) < i := c
    omega
end NormFunctor.InfinitesimalCharacterTwist
end
end
section
open scoped NumberField Classical Polynomial Matrix
open NumberField Polynomial
set_option linter.unusedVariables false
noncomputable section
namespace NormFunctor.SemisimpleLiftConjugate
open RegularReciprocity RegularReciprocity.World
open DworkFamily.St (Fld Qb Zb)
variable {l m : ℕ} [Fact l.Prime] {L : Fld} {ρ : DworkFamily.St.Rep l m} {R : AutomorphyLiftingStatement.Rep m (AutomorphyLiftingStatement.Ol l)} {X : GL (Fin m) (AutomorphyLiftingStatement.Ql l)}

theorem conj_vec (hX : ∀ g ∈ CharactersWithLocalConditions.Gal L, AutomorphyLiftingStatement.gen R g = X * ρ g * X⁻¹) {g : CharactersWithLocalConditions.G} (hg : g ∈ CharactersWithLocalConditions.Gal L)
    (v : Fin m → AutomorphyLiftingStatement.Ql l) : (AutomorphyLiftingStatement.gen R g).val *ᵥ (X.val *ᵥ v) = X.val *ᵥ ((ρ g).val *ᵥ v) := by
  rw [hX g hg, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
  simp only [Units.val_mul, Matrix.mul_assoc, Units.inv_mul, Matrix.mul_one]

theorem semisimple_integral_conj (hs : RegularReciprocity.St.IsSemisimpleOver L ρ) (hX : ∀ g ∈ CharactersWithLocalConditions.Gal L, AutomorphyLiftingStatement.gen R g = X * ρ g * X⁻¹) :
    AutomorphicRepresentationsGL.IsSemisimpleOn₂ (CharactersWithLocalConditions.Gal L) (AutomorphyLiftingStatement.gen R) := by
  intro V hV
  let e : (Fin m → AutomorphyLiftingStatement.Ql l) ≃ₗ[AutomorphyLiftingStatement.Ql l] (Fin m → AutomorphyLiftingStatement.Ql l) :=
    LinearEquiv.ofLinearMap (Matrix.toLin' X.val) (Matrix.toLin' (X⁻¹).val)
      (by rw [← Matrix.toLin'_mul, ← Units.val_mul, mul_inv_cancel, Units.val_one, Matrix.toLin'_one])
      (by rw [← Matrix.toLin'_mul, ← Units.val_mul, inv_mul_cancel, Units.val_one, Matrix.toLin'_one])
  have he : ∀ v, e v = X.val *ᵥ v := fun v => rfl
  obtain ⟨W₀, hW, hc⟩ := hs (V.comap (e : (Fin m → AutomorphyLiftingStatement.Ql l) →ₗ[AutomorphyLiftingStatement.Ql l] (Fin m → AutomorphyLiftingStatement.Ql l))) fun g hg v hv => by
    show e _ ∈ V
    rw [he, ← conj_vec hX hg]
    exact hV g hg _ hv
  refine ⟨W₀.map (e : (Fin m → AutomorphyLiftingStatement.Ql l) →ₗ[AutomorphyLiftingStatement.Ql l] (Fin m → AutomorphyLiftingStatement.Ql l)), fun g hg v hv => ?_, ?_⟩
  · obtain ⟨w, hw, rfl⟩ := Submodule.mem_map.1 hv
    refine Submodule.mem_map.2 ⟨(ρ g).val *ᵥ w, hW g hg w hw, ?_⟩
    exact (conj_vec hX hg w).symm
  · have := (Submodule.orderIsoMapComap e).isCompl hc
    rwa [Submodule.orderIsoMapComap_apply, Submodule.orderIsoMapComap_apply,
      Submodule.map_comap_eq_of_surjective e.surjective] at this

theorem prime_mem (P : Ideal Zb) (hP : P.IsMaximal) (n : ℕ) (hn : (n : Zb) ∈ P) (h0 : n ≠ 0) :
    ∃ q : ℕ, q.Prime ∧ q ∣ n ∧ (q : Zb) ∈ P := by
  induction n using Nat.recOnMul with
  | zero => exact absurd rfl h0
  | one => exact absurd ((Ideal.eq_top_iff_one P).2 (by simpa using hn)) hP.ne_top
  | prime q hq => exact ⟨q, hq, dvd_rfl, hn⟩
  | mul a b ha hb =>
    rw [Nat.cast_mul] at hn
    rcases hP.isPrime.mem_or_mem hn with h | h
    · obtain ⟨q, hq, hd, hm⟩ := ha h (left_ne_zero_of_mul h0)
      exact ⟨q, hq, hd.mul_right b, hm⟩
    · obtain ⟨q, hq, hd, hm⟩ := hb h (right_ne_zero_of_mul h0)
      exact ⟨q, hq, hd.mul_left a, hm⟩

theorem sph_off [NumberField L] {u : AutomorphicRepresentationsGL.Cusp L (Fin m)} (hm : 0 < m) : ∃ B : Finset ℕ, ∀ P : Ideal Zb,
    ∀ hP : P.IsMaximal, AutomorphyLiftingStatement.Off B P → (u.loc (WeilDeligneTheory.ptP L inferInstance P hP).v).Sph := by
  have hfin := Filter.eventually_cofinite.1 (BaseChangeAndInduction.UnitarityOfLifts.glob_sph BaseChangeAndInduction.Main.glob (AutomorphicTensorProduct.cf u hm))
  refine ⟨hfin.toFinset.biUnion fun v => (Ideal.absNorm v.asIdeal).primeFactors, fun P hP hO => ?_⟩
  by_contra hns
  have hv : (WeilDeligneTheory.ptP L inferInstance P hP).v ∈ hfin.toFinset := hfin.mem_toFinset.2 hns
  have hmem : ((Ideal.absNorm (WeilDeligneTheory.ptP L inferInstance P hP).v.asIdeal : ℕ) : Zb) ∈ P := by
    have := Ideal.absNorm_mem (WeilDeligneTheory.ptP L inferInstance P hP).v.asIdeal
    have h3 : algebraMap (𝓞 L) Zb (Ideal.absNorm (WeilDeligneTheory.ptP L inferInstance P hP).v.asIdeal : 𝓞 L) ∈ P := this
    rwa [map_natCast] at h3
  have hne : Ideal.absNorm (WeilDeligneTheory.ptP L inferInstance P hP).v.asIdeal ≠ 0 := by
    rw [Ne, Ideal.absNorm_eq_zero_iff]
    exact (WeilDeligneTheory.ptP L inferInstance P hP).v.ne_bot
  obtain ⟨q, hq, hqd, hqP⟩ := prime_mem P hP _ hmem hne
  exact hO q (Finset.mem_biUnion.2 ⟨_, hv, Nat.mem_primeFactors.2 ⟨hq, hqd, hne⟩⟩) hq hqP

theorem residueCard_eq_natCast [NumberField L] (P : Ideal Zb) (hP : P.IsMaximal) :
    SymplecticTransfer.qv (WeilDeligneTheory.ptP L inferInstance P hP).v = (DworkFamily.St.qN L P : ℝ) := by
  rw [SymplecticTransfer.qv, Ideal.absNorm_apply, Submodule.cardQuot_apply]
  rfl

theorem cpow_id (q : ℕ) (hq : q ≠ 0) (hm : 0 < m) (x : ℝ) (N : ℤ) (hN : 2 * x = N) :
    (q : ℂ) ^ ((((m - 1 : ℕ) : ℤ) : ℂ) / 2) * (q : ℂ) ^ (-(x : ℂ)) =
      ((Real.sqrt q : ℝ) : ℂ) ^ ((m : ℤ) - 1 - N) := by
  have hx : (x : ℂ) = N / 2 := by
    have := congrArg (fun r : ℝ => (r : ℂ)) hN
    push_cast at this
    linear_combination this / 2
  have hs : ((Real.sqrt q : ℝ) : ℂ) = (q : ℂ) ^ ((1 / 2 : ℝ) : ℂ) := by
    rw [Real.sqrt_eq_rpow, Complex.ofReal_cpow (Nat.cast_nonneg _)]
    push_cast; rfl
  rw [← Complex.cpow_add _ _ (Nat.cast_ne_zero.2 hq), hs, ← Complex.cpow_int_mul, hx]
  congr 1
  rw [Nat.cast_sub (by omega : 1 ≤ m)]
  push_cast
  ring
end NormFunctor.SemisimpleLiftConjugate
end
end
section
open scoped NumberField Classical Polynomial
open NumberField Polynomial
set_option linter.unusedVariables false
noncomputable section
namespace NormFunctor.GaM
open RegularReciprocity RegularReciprocity.World
open DworkFamily.St (Fld Qb Zb)

theorem attached_twistAbsDet_of_conj {L : Fld} [NumberField L] {m l : ℕ} [Fact l.Prime] (ι : AutomorphyLiftingStatement.Ql l ≃+* ℂ) {u : AutomorphicRepresentationsGL.Cusp L (Fin m)}
    (hm : 0 < m) (hu : u.Unitary) {x : ℝ} {N : ℤ} (hN : 2 * x = N) {ρ : DworkFamily.St.Rep l m} {R : AutomorphyLiftingStatement.Rep m (AutomorphyLiftingStatement.Ol l)}
    {X : GL (Fin m) (AutomorphyLiftingStatement.Ql l)} (hρ : DworkFamily.St.IsRep L ρ) (hunr : RegularReciprocity.St.IsUnramifiedAlmostEverywhere L ρ)
    (hmt : FrobeniusSatakeMatch ι {ofUnitaryCuspForm u hm hu} ((m : ℤ) - 1 - N) ρ) (hX : ∀ g ∈ CharactersWithLocalConditions.Gal L, AutomorphyLiftingStatement.gen R g = X * ρ g * X⁻¹) :
    AutomorphyLifting.E.IsAttachedHalfExponent (u.twAbs x) ι (AutomorphyLifting.E.hf m) R := by
  refine ⟨DworkFamily.SatakeParameterLemmas.lift_rep hρ hX, ?_⟩
  obtain ⟨B₁, h₁⟩ := SemisimpleLiftConjugate.sph_off (u := u) hm
  obtain ⟨B₂, h₂⟩ := hunr
  obtain ⟨B₃, h₃⟩ := hmt
  refine ⟨B₁ ∪ B₂ ∪ B₃, fun P hP hO => ?_⟩
  have o₁ : AutomorphyLiftingStatement.Off B₁ P := fun p hp => hO p (by simp [hp])
  have o₂ : DworkFamily.St.Off B₂ P := fun p hp => hO p (by simp [hp])
  have o₃ : DworkFamily.St.Off B₃ P := fun p hp => hO p (by simp [hp])
  have s := h₁ P hP o₁
  obtain ⟨s', hs⟩ := BaseChangeAndInduction.UnitarityOfLifts.sat_twAbs BaseChangeAndInduction.Main.glob CyclicBaseChange.Top.inn.exp u hm hu _ s x
  refine ⟨⟨hP, s'⟩, DworkFamily.SatakeParameterLemmas.frobCharpoly_integral_lift ι hX (h₂ P hP o₂) fun φ hφ => ?_⟩
  rw [h₃ P hP o₃ φ hφ, Polynomial.map_map]
  have hid : ι.toRingHom.comp ι.symm.toRingHom = RingHom.id _ := by ext z; simp
  rw [hid, Polynomial.map_id]
  have hsat : satI (W := W0) {ofUnitaryCuspForm u hm hu} P = AutomorphicTensorProduct.sat (u.loc (WeilDeligneTheory.ptP L inferInstance P hP).v) := by
    simp only [satI, Multiset.singleton_bind]
    show (if hP : P.IsMaximal then _ else 0) = _
    rw [dif_pos hP]; rfl
  have hq : DworkFamily.St.qN L P ≠ 0 := by
    have := SymplecticTransfer.residueCard_pos₃ (WeilDeligneTheory.ptP L inferInstance P hP).v
    rw [SemisimpleLiftConjugate.residueCard_eq_natCast] at this
    exact_mod_cast this.ne'
  have key := SemisimpleLiftConjugate.cpow_id (m := m) _ hq hm x N hN
  rw [hsat, AutomorphyLifting.E.hp]
  change _ = ((AutomorphicTensorProduct.sat ((u.twAbs x).loc (WeilDeligneTheory.ptP L inferInstance P hP).v)).map _).prod
  rw [hs, Multiset.map_map]
  congr 1
  refine Multiset.map_congr rfl fun z _ => ?_
  simp only [Function.comp]
  have e1 : ((SymplecticTransfer.qv (WeilDeligneTheory.ptP L inferInstance P hP).v : ℝ) : ℂ) ^ (-(x : ℂ)) = (DworkFamily.St.qN L P : ℂ) ^ (-(x : ℂ)) := by
    rw [SemisimpleLiftConjugate.residueCard_eq_natCast]; norm_cast
  have e2 : (GaloisComparison.qq L P : ℂ) ^ (((AutomorphyLifting.E.hf m : ℤ) : ℂ) / 2) *
      (z * ((SymplecticTransfer.qv (WeilDeligneTheory.ptP L inferInstance P hP).v : ℝ) : ℂ) ^ (-(x : ℂ))) =
      (DworkFamily.St.qN L P : ℂ) ^ ((((m - 1 : ℕ) : ℤ) : ℂ) / 2) * (DworkFamily.St.qN L P : ℂ) ^ (-(x : ℂ)) * z := by
    rw [e1]
    show (DworkFamily.St.qN L P : ℂ) ^ ((((m - 1 : ℕ) : ℤ) : ℂ) / 2) * _ = _
    ring
  rw [← key]
  exact congrArg (fun c => Polynomial.X - Polynomial.C c) e2.symm
end NormFunctor.GaM

namespace NormFunctor
open RegularReciprocity
theorem C.galAeM (h : RegularReciprocity.W0.GaloisRepOfForms False) : NormFunctor.GalAe := by
  intro L _ _ m l _ ι hm π hra
  obtain ⟨a, ha⟩ := hra
  obtain ⟨x, u, hu, rfl⟩ := BaseChangeAndInduction.CuspFormLocalComponents₂.exists_unitary_twAbs π hm
  obtain ⟨N, hN⟩ := InfinitesimalCharacterTwist.two_x hm hu ha
  obtain ⟨ρ, hρ, hss, hunr, hmt⟩ := h L ⟨inferInstance, Or.inr inferInstance⟩ l ι (ofUnitaryCuspForm u hm hu) ((m : ℤ) - 1 - N) m
    rfl (InfinitesimalCharacterTwist.alg_of hm hu hN ha) (InfinitesimalCharacterTwist.reg_of hm hu ha) fun f => f.elim
  obtain ⟨X, R, hX⟩ := DworkFamily.T.lat l m L inferInstance ρ hρ
  exact ⟨R, SemisimpleLiftConjugate.semisimple_integral_conj hss hX, GaM.attached_twistAbsDet_of_conj ι hm hu hN hρ hunr hmt hX⟩
end NormFunctor
end
end
section

open scoped NumberField Classical
open NumberField
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

noncomputable section
namespace NormFunctor.TemperedUnitaryTwist
variable {L : DworkFamily.St.Fld} [NumberField L] {m : ℕ}

theorem temp [IsCMField L] {u : AutomorphicRepresentationsGL.Cusp L (Fin m)} (hm : 0 < m) (hu : u.Unitary) {x : ℝ}
    {a : (L →+* ℂ) → Fin m → ℤ} (τ : L →+* ℂ)
    (hmem : ∀ z ∈ u.inf τ, ∃ i : Fin m, z = -((a τ i : ℂ) + AutomorphicRepresentationsGL.rhoB m i) - x) :
    TotallyRealAndCMFunctoriality.Tempered (⟨⟨m, u⟩, hm, hu⟩ : AutomorphicRepresentationsGL.UC L) :=
  CyclicBaseChange.Top.pInf L (Or.inr inferInstance) _ ⟨τ, fun p hp q hq => by
    obtain ⟨z, hz, rfl⟩ := Multiset.mem_map.1 hp
    obtain ⟨z', hz', rfl⟩ := Multiset.mem_map.1 hq
    obtain ⟨i, rfl⟩ := hmem z hz
    obtain ⟨j, rfl⟩ := hmem z' hz'
    refine ⟨a τ j - a τ i + i - j, ?_⟩
    simp [AutomorphicRepresentationsGL.rhoB]
    ring⟩

theorem re_sum {u : AutomorphicRepresentationsGL.Cusp L (Fin m)} (hm : 0 < m) (hu : u.Unitary) (T : TotallyRealAndCMFunctoriality.Tempered (⟨⟨m, u⟩, hm, hu⟩ : AutomorphicRepresentationsGL.UC L))
    (τ : L →+* ℂ) : ((u.inf τ).sum + (u.inf (AutomorphicRepresentationsGL.GaloisRepresentationBasics.conjugateEmbedding₄ τ)).sum).re = 0 := by
  have E := RegularReciprocity.TensorDualLaws.exps T τ
  change ∀ b ∈ u.parameterAtEmbedding τ, b.2.re = 0 at E
  rw [AutomorphicRepresentationsGL.GaloisRepresentationBasics.inf_eq, AutomorphicRepresentationsGL.GaloisRepresentationBasics.inf_eq, AutomorphicRepresentationsGL.GaloisRepresentationBasics.embeddingParam_conj]
  simp only [AutomorphicRepresentationsGL.pz, Multiset.map_map, Function.comp_def, ← Multiset.sum_map_add]
  have hre : ∀ s : Multiset ℂ, s.sum.re = (s.map Complex.re).sum := fun s =>
    map_multiset_sum Complex.reAddGroupHom s
  rw [hre, Multiset.map_map]
  refine Multiset.sum_eq_zero fun r hr => ?_
  obtain ⟨b, hb, rfl⟩ := Multiset.mem_map.1 hr
  have := E b hb
  simp [this]
  ring

theorem uni [IsCMField L] (hm : 0 < m) {π π' : AutomorphicRepresentationsGL.Cusp L (Fin m)} (hu' : π'.Unitary) {wt : (L →+* ℂ) → Fin m → ℤ}
    (hw : π.Wt wt) (hw' : π'.Wt wt) : π.Unitary := by
  obtain ⟨x, u, hu, rfl⟩ := BaseChangeAndInduction.CuspFormLocalComponents₂.exists_unitary_twAbs π hm
  obtain ⟨τ⟩ : Nonempty (L →+* ℂ) := inferInstance
  have T := temp hm hu τ fun z hz => NormFunctor.InfinitesimalCharacterTwist.mem_inf hw τ hz
  have T' := temp (x := 0) (a := wt) hm hu' τ fun z hz => by
    rw [(hw' τ).2] at hz
    obtain ⟨i, -, rfl⟩ := Multiset.mem_map.1 hz
    exact ⟨i, by simp⟩
  have e : ∀ σ, π'.inf σ = (u.inf σ).map (· + (x : ℂ)) := fun σ => by
    rw [← NormFunctor.InfinitesimalCharacterTwist.inf_tw, (hw σ).2, (hw' σ).2]
  have hc : ∀ σ, Multiset.card (u.inf σ) = m := fun σ => by
    have := congrArg Multiset.card (e σ)
    rw [Multiset.card_map, (hw' σ).2, Multiset.card_map] at this
    simpa using this.symm
  have s1 := re_sum hm hu T τ
  have s2 := re_sum hm hu' T' τ
  rw [e, e, Multiset.sum_map_add, Multiset.sum_map_add] at s2
  simp only [Multiset.map_const', Multiset.sum_replicate, hc, nsmul_eq_mul] at s2
  have hx : (x : ℝ) = 0 := by
    have : ((u.inf τ).sum + (u.inf (AutomorphicRepresentationsGL.GaloisRepresentationBasics.conjugateEmbedding₄ τ)).sum).re + 2 * m * x = 0 := by
      rw [← s2]; simp; ring
    rw [s1] at this
    have hm' : (0 : ℝ) < m := by exact_mod_cast hm
    nlinarith
  subst hx
  simpa [BaseChangeAndInduction.CuspFormLocalComponents₂.twAbs_zero] using hu
end NormFunctor.TemperedUnitaryTwist
end
end
section

open scoped Classical
open CharactersWithLocalConditions NumberField
open AutomorphyLiftingStatement hiding Pl
open AdelicSymplecticBasics (Pl)
open AutomorphicRepresentationsGL (Cusp)
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

noncomputable section
namespace NormFunctor.AutomorphyLiftingRepresentations
variable {l : ℕ} [Fact l.Prime] {m : ℕ} {L : Fld} [NumberField L]

theorem semisimple_of_irreducible₅ {R : Rep m (Ql l)} (h : Irr (Gal L) R) : AutomorphicRepresentationsGL.IsSemisimpleOn₂ (Gal L) R := fun V hV => by
  rcases h V hV with rfl | rfl
  · exact ⟨⊤, fun _ _ _ _ => Submodule.mem_top, isCompl_bot_top⟩
  · refine ⟨⊥, fun g _ v hv => ?_, isCompl_top_bot⟩
    rw [(Submodule.mem_bot _).1 hv, Matrix.mulVec_zero]
    exact Submodule.zero_mem _

theorem isRepQ_gen_of_isRep {R : Rep m (Ol l)} (h : IsRep (Gal L) R) : AutomorphicRepresentationsGL.IsRepQ (Gal L) (gen R) :=
  ⟨fun a ha b hb => by simp only [gen, h.1 a ha b hb, map_mul], h.2⟩

theorem unram_gen {P : Ideal Zb} {R : Rep m (Ol l)} (h : Unram L P R) : Unram L P (gen R) :=
  fun g hg => by simp only [gen, h g hg, map_one]

def tt (π' : Cusp L (Fin m)) (P : Ideal Zb) : Multiset ℂ :=
  if hP : P.IsMaximal then (AutomorphicTensorProduct.sat (π'.loc (PolarisedDeformation.pt L P hP).v)).map fun α =>
    (GaloisComparison.qq L P : ℂ) ^ (((AutomorphyLifting.E.hf m : ℤ) : ℂ) / 2) * α else 0

theorem poly_tt (π' : Cusp L (Fin m)) (P : Ideal Zb) (hP : P.IsMaximal) :
    AutomorphicRepresentationsGL.polyOf (tt π' P) = AutomorphyLifting.E.hp π' (AutomorphyLifting.E.hf m) P hP := by
  simp only [tt, dif_pos hP, AutomorphicRepresentationsGL.polyOf, Multiset.map_map, AutomorphyLifting.E.hp]
  rfl

theorem qv_eq_qq_of_ov {w : Pl L} {P : Ideal Zb} (hov : TameTaylorWilesSystems.Ov w P) : ((SymplecticTransfer.qv w : ℝ) : ℂ) = (GaloisComparison.qq L P : ℂ) := by
  have := NormFunctor.SemisimpleLiftConjugate.residueCard_eq_natCast (L := L) P hov.1
  rw [NormFunctor.SphericalLevelExistence.pt_v hov hov.1] at this
  refine (congrArg (fun r : ℝ => (r : ℂ)) this).trans ?_
  push_cast
  rfl

theorem hp_eq (hm : 0 < m) (π' : Cusp L (Fin m)) {w : Pl L} {P : Ideal Zb} (hov : TameTaylorWilesSystems.Ov w P) :
    UnitaryTraceFormula.NormalizedHeckePolynomial m w (AutomorphicTensorProduct.sat (π'.loc w)) = AutomorphyLifting.E.hp π' (AutomorphyLifting.E.hf m) P hov.1 := by
  rw [AutomorphyLifting.E.hp, NormFunctor.SphericalLevelExistence.pt_v hov hov.1, UnitaryTraceFormula.NormalizedHeckePolynomial]
  congr 1
  refine Multiset.map_congr rfl fun α _ => ?_
  have e2 : ((m : ℂ) - 1) / 2 = ((AutomorphyLifting.E.hf m : ℤ) : ℂ) / 2 := by
    simp only [AutomorphyLifting.E.hf]; push_cast [Nat.cast_sub (show 1 ≤ m by omega)]; ring
  rw [qv_eq_qq_of_ov hov, e2]

theorem hasFr_of_att {ι : Ql l ≃+* ℂ} {π' : Cusp L (Fin m)} {R' : Rep m (Ol l)}
    (h : AutomorphyLifting.E.IsAttachedHalfExponent π' ι (AutomorphyLifting.E.hf m) R') : AutomorphicRepresentationsGL.HasFr L ι (gen R') (tt π') := by
  obtain ⟨-, B, hB⟩ := h
  refine ⟨B, fun P hP hO => ?_⟩
  obtain ⟨-, hf⟩ := hB P hP hO
  exact ⟨unram_gen hf.1, fun φ hφ => by rw [poly_tt _ P hP]; exact hf.2 φ hφ⟩

theorem hasFr_r (hm : 0 < m) {ι : Ql l ≃+* ℂ} {π' : Cusp L (Fin m)} {R' r : Rep m (Ol l)}
    (hatt : AutomorphyLifting.E.IsAttachedHalfExponent π' ι (AutomorphyLifting.E.hf m) R')
    (hfr : ∀ (w : Pl L) (v : UnitarySimilitudeShimura.Over L w), w ∉ UnitaryTraceFormula.ovP L l → (π'.loc w).Sph →
      UnitarySimilitudeShimura.HasFrobeniusCharpoly ι L v.P r (UnitaryTraceFormula.NormalizedHeckePolynomial m w (AutomorphicTensorProduct.sat (π'.loc w)))) : AutomorphicRepresentationsGL.HasFr L ι (gen r) (tt π') := by
  obtain ⟨-, B, hB⟩ := hatt
  refine ⟨insert l B, fun P hP hO => ?_⟩
  have hO' : AutomorphyLiftingStatement.Off B P := fun p hp => hO p (Finset.mem_insert_of_mem hp)
  have hl : (l : Zb) ∉ P := hO l (Finset.mem_insert_self _ _) Fact.out
  obtain ⟨hsph, -⟩ := hB P hP hO'
  let w : Pl L := (PolarisedDeformation.pt L P hP).v
  have hov : TameTaylorWilesSystems.Ov w P := ⟨hP, rfl⟩
  have hw : w ∉ UnitaryTraceFormula.ovP L l := fun h => hl ((NormFunctor.SphericalLevelExistence.natCast_mem_iff_of_liesOver₂ hov l).2 h)
  have := hfr w ⟨P, hP, hov.2.symm⟩ hw (NormFunctor.SphericalLevelExistence.sph_at hov hsph)
  exact ⟨unram_gen this.1, fun φ hφ => by rw [poly_tt _ P hP, ← hp_eq hm π' hov]; exact this.2 φ hφ⟩

theorem frob (hG : UnitaryTraceFormula.WeakGaloisRepresentationsOfCuspForms) (hm : 1 < m) [IsCMField L] {ι : Ql l ≃+* ℂ} {μ : LocalLiftingRing.HodgeTateWeightFamily l} {R' : Rep m (Ol l)}
    {π' : Cusp L (Fin m)} (A : DeRhamReciprocity.Aut L ι (AutomorphyLifting.E.hf m) μ R' π') (hI : Irr (Gal L) (gen R')) :
    ∀ w P, TameTaylorWilesSystems.Ov w P → (l : Zb) ∉ P → PolarisedDeformation.Sph π' P → UnitarySimilitudeShimura.HasFrobeniusCharpoly ι L P R' (UnitaryTraceFormula.NormalizedHeckePolynomial m w (AutomorphicTensorProduct.sat (π'.loc w))) := by
  have hRA : π'.IsRegularAlgebraicConjSelfDual := by
    refine ⟨FramedDeformation.CrystallineLiftingExtension.ra hm ι A, ?_⟩
    obtain ⟨_, h⟩ := A.conjSelfDual₂.2
    exact h
  obtain ⟨r, hr, hss, -, hfr⟩ := hG L l ι m π' (by omega) hRA
  have hc : CharactersWithLocalConditions.Chebotarev := WeilDeligneTheory.chebotarev ClassFieldsTheory.chebotarev_holds₂
  obtain ⟨X, hX⟩ := AutomorphicRepresentationsGL.GaloisRepresentationBasics.brauerNesbitt_semisimple_of_chebotarev hc m l L ι (gen r) (gen R') (tt π') inferInstance (isRepQ_gen_of_isRep hr) (isRepQ_gen_of_isRep A.att.1) hss
    (semisimple_of_irreducible₅ hI) (hasFr_r (by omega) A.att hfr) (hasFr_of_att A.att)
  intro w P hov hl hsph
  have hw : w ∉ UnitaryTraceFormula.ovP L l := fun h => hl ((NormFunctor.SphericalLevelExistence.natCast_mem_iff_of_liesOver₂ hov l).2 h)
  have := hfr w ⟨P, hov.1, hov.2.symm⟩ hw (NormFunctor.SphericalLevelExistence.sph_at hov hsph)
  exact DworkFamily.SatakeParameterLemmas.frobCharpoly_integral_lift ι hX (unram_gen this.1) this.2
end NormFunctor.AutomorphyLiftingRepresentations
end
end
section

set_option linter.unusedVariables false

namespace NormFunctor
theorem C.levExM : NormFunctor.C.LevEx := NormFunctor.SphericalLevelExistence.levEx

theorem C.autWtM : NormFunctor.C.AutWt := by
  intro hG l _ m ι μ hm
  obtain ⟨A₀, hA₀⟩ := NormFunctor.HodgeTateWeightDictionary.bound hm ι μ
  refine ⟨A₀ + m, fun L _ _ R' π' A hI => ?_⟩
  have hb : ∀ j, ∀ x ∈ μ j, |x| ≤ A₀ := hA₀ L R' π' A
  obtain ⟨wt, hw⟩ := FramedDeformation.CrystallineLiftingExtension.ra hm ι A
  refine ⟨fun j x hx => (hb j x hx).trans (by push_cast; omega), wt, hw,
    fun τ i => NormFunctor.HodgeTateWeightDictionary.wt_bound (by omega) A hw hb τ i, NormFunctor.AutomorphyLiftingRepresentations.frob hG hm A hI,
    fun π R hπ hR => ⟨NormFunctor.TemperedUnitaryTwist.uni (by omega) A.conjSelfDual₂.1 hπ hw, fun h => h.elim, hR, A.reg, fun j => ?_⟩⟩
  rw [(hπ _).2, ← (hw _).2]
  exact A.inf j
end NormFunctor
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

attribute [local instance 2000] PadicHodge.instAlgebraPadicIntAinf PadicHodge.instCommRingBdR PadicHodge.instAlgebraBdRpBdR PadicHodge.instAlgebraPadicIntBdR PadicHodge.instAlgebraAinfPBdRp PadicHodge.instIsLocalizationBdRpDeRhamSubmonoidBdR
noncomputable section
namespace NormFunctor.C

theorem automorphy_lifting_crystalline (T : Prop) (hP : NormFunctor.C.POneC) (hD : NormFunctor.DegreeShiftingLocalGlobal) (h1 : NormFunctor.C.PreFld) (h2 : NormFunctor.C.FldUp) (h3 : NormFunctor.C.GrEx)
    (h4 : NormFunctor.C.LevEx) (h5 : NormFunctor.C.AutWt) (h6 : NormFunctor.C.CrystallineBoxClosure) (a1 : FramedDeformation.CrystallineBox.AlgBox) (a2 : FramedDeformation.T.BoxLaw) (a3 : FramedDeformation.T.CrystallineLinks)
    (b1 : DeRhamReciprocity.BcX) (b2 : DeRhamReciprocity.FrattiniAvoidFieldKeepsJointImage) (b3 : DeRhamReciprocity.AvoidFieldsAndWitnesses) (b4 : DeRhamReciprocity.CrystallineOverP₂) (b5 : DeRhamReciprocity.PotentiallyCrystallineLaws) (g : UnitaryTraceFormula.WeakGaloisRepresentationsOfCuspForms) :
    DeRhamReciprocity.AutomorphyLiftingStatement₂ DeRhamReciprocity.potCrystallineLocalTheory False T := by
  intro p n _ ι K Y _ μ R R' π' n1 fK mu av rep unr aut sph pol cg span off rel geo
  have sphK : DeRhamReciprocity.IsSphericalOverP p π' := sph trivial
  change DeRhamReciprocity.IsConnectedOverP R' R at rel
  obtain ⟨_, cmK, _⟩ := aut.conjSelfDual₂
  have irrK : Irr (Gal K) (gen R') := FramedDeformation.IrreducibleOfSpan.irr_of_span (S := DeRhamReciprocity.RegularElements K R') (fun x hx => hx.1.1) span.2
  obtain ⟨A, hA⟩ := h5 g p n ι μ n1
  obtain ⟨Aμ, -⟩ := hA K R' π' aut irrK
  obtain ⟨lo, hi, lohi, hDS⟩ := hD n A
  obtain ⟨BR, hBR⟩ := unr
  obtain ⟨repR', BA, hBA⟩ := aut.att
  set B : Finset ℕ := insert p (insert (if p = 2 then 3 else 2)
    ((Finset.range ((2 * n + 1) ^ 2 + 1)).filter Nat.Prime ∪ BR ∪ BA)) with hB
  have pB : p ∈ B := Finset.mem_insert_self _ _
  have smallB : ∀ q ≤ (2 * n + 1) ^ 2, q.Prime → q ∈ B := fun q hq pq =>
    Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_union_left _ (Finset.mem_union_left _
      (Finset.mem_filter.2 ⟨Finset.mem_range.2 (by omega), pq⟩))))
  have otherB : ∃ q ∈ B, q.Prime ∧ q ≠ p :=
    ⟨if p = 2 then 3 else 2, Finset.mem_insert_of_mem (Finset.mem_insert_self _ _),
      by split_ifs <;> norm_num, by split_ifs with h <;> omega⟩
  have offR : ∀ P : Ideal Zb, P.IsMaximal → Off B P → Unram K P R := fun P hP o =>
    hBR P hP fun q hq pr => o q (by simp [hB, hq]) pr
  have offA : ∀ P : Ideal Zb, ∀ hP : P.IsMaximal, Off B P → _ := fun P hP o =>
    hBA P hP fun q hq pr => o q (by simp [hB, hq]) pr
  obtain ⟨Y₁, av1, YY1, keep⟩ := b2 p K Bool (fun _ => n) (fun b => if b then R else R') Y fK
    (fun b => by cases b <;> simpa using ‹_›) av.fin
  obtain ⟨L, E₀, k₀, ext1, -, base, rk, decE, k₀le, k₀2, deck⟩ := h1 K Y₁ B p (2 * n + 2) Fact.out fK av1
  have fL : Fd L := ext1.fd
  have KL : K ≤ L := b3.2.2.2.1 K L Y₁ ext1
  have : FiniteDimensional ℚ L := fL.1.fd
  have : NumberField L := @NumberField.mk _ _ inferInstance fL.1.fd
  have gLK : Gal L ≤ Gal K := NormFunctor.ConjugateBoxCondition.gal_anti KL
  have keepL : ∀ x ∈ Gal K, ∃ h ∈ Gal L, eps p h = eps p x ∧ R h = R x ∧ R' h = R' x := fun x hx => by
    obtain ⟨h, hh, he, -, hρ⟩ := keep L KL inferInstance ext1.disj x hx
    exact ⟨h, hh, he, by simpa using hρ true, by simpa using hρ false⟩
  have spanL := NormFunctor.ConjugateBoxCondition.span_of_forall_exists_eq keepL span
  have irrL : Irr (Gal L) (gen R') := FramedDeformation.IrreducibleOfSpan.irr_of_span (S := DeRhamReciprocity.RegularElements L R') (fun x hx => hx.1.1) spanL.2
  obtain ⟨πL, autL, sphLL⟩ := b1 p n ι K L (AutomorphyLifting.E.hf n) μ R' π' (by omega) fK fL KL aut irrL
  have boxCrystallineQuotientExists_holds : ∀ P : Ideal Zb, P.IsMaximal → (p : Zb) ∈ P → AutomorphyLifting.X.IsCrystallineWeightsIn n (min lo (-A)) (max hi A) L P R' :=
    fun P hP hp => NormFunctor.ConjugateBoxCondition.box_of_deRham_weights_bounded (A := (A : ℤ)) Aμ (min_le_right _ _) (le_max_right _ _)
      (b4 p n ι L μ R' πL n1 fL autL irrL P hP hp (sphLL P hP (sphK P hP hp)))
  obtain ⟨c, hc⟩ := NormFunctor.ConjugateBoxCondition.conj_ex
  obtain ⟨r, r', pr, offp, er, er', blk, repS, repS', relA⟩ := h3 p n L B R R' c (by omega) fL pB hc
    (NormFunctor.ConjugateBoxCondition.isRep_mono gLK rep) (NormFunctor.ConjugateBoxCondition.isRep_mono gLK repR') (fun x hx => cg.1 x (gLK hx)) spanL
    (fun P hP o => ⟨NormFunctor.ConjugateBoxCondition.unram_mono gLK (offR P hP o), NormFunctor.ConjugateBoxCondition.unram_mono gLK (offA P hP o).2.1⟩)
    (fun P hP hp => ⟨NormFunctor.ConjugateBoxCondition.monEq_mono gLK (off P hP hp).1, NormFunctor.ConjugateBoxCondition.generic_mono₂ fL.1.fd KL (off P hP hp).2⟩)
  have lohi' : min lo (-A) ≤ max hi A := (min_le_left _ _).trans (lohi.trans (le_max_left _ _))
  obtain ⟨-, tr, -⟩ := a2 p n (min lo (-A)) (max hi A) lohi'
  obtain ⟨trT, inv0, clos⟩ := h6 a1 a2 p n lo hi (min lo (-A)) (max hi A) lohi (min_le_left _ _) (le_max_left _ _)
  obtain ⟨tp, atp, tpb⟩ := a3 p n False L 1 r r' R R' (NormFunctor.cjR c R) (NormFunctor.cjR c R') (min lo (-A)) (max hi A) fL
    (by omega) (fun P hP hp => NormFunctor.ConjugateBoxCondition.spl_of fL base.iq base.le (decE P hP fun o => o p pB Fact.out hp))
    pr.gh pr.gh' er er' blk (NormFunctor.ConjugateBoxCondition.isRep_mono gLK rep) (NormFunctor.ConjugateBoxCondition.isRep_mono gLK repR') repS repS'
    (fun x hx => ⟨cg.1 x (gLK hx), cg.1 _ (gLK (by simpa [NormFunctor.ConjugateBoxCondition.conj_inv hc] using NormFunctor.ConjugateBoxCondition.norm_conj fL hc hx))⟩)
    lohi' (fun h => h.elim)
    (fun P hP hp => ⟨(relA rel P hP hp).1, boxCrystallineQuotientExists_holds P hP hp, fun _ => ⟨(relA rel P hP hp).2,
      NormFunctor.ConjugateBoxCondition.box_conjugate tr fL hc boxCrystallineQuotientExists_holds P hP hp⟩⟩)
  have := av1.fin
  obtain ⟨Y₂, av2, le2⟩ := b3.1 L (Y₁ ⊔ L) fL inferInstance
  have Y12 : Y₁ ≤ Y₂ := le_sup_left.trans le2
  obtain ⟨L', _, π, tw, fL', dj, att, hΦ⟩ := hP p n ι L B 1 r r' R R' ((FramedDeformation.crystallineBoxCondition p n (min lo (-A)) (max hi A)).up2)
    (NormFunctor.torBox p n lo hi) tp Y₂ ⊥ E₀
    (fun L' _ π => (∀ R₁, IsAttachedHalfExponent π ι (hf n) R₁ → DeRhamReciprocity.IsAttachedToUnitaryCuspForm False L' ι (hf n) μ R₁ π) ∧ DeRhamReciprocity.IsSphericalOverP p π)
    pr offp er er' (NormFunctor.ConjugateBoxCondition.isRep_mono gLK rep) inv0 (by simpa using atp) (fun L' tw f => by simpa using (tpb L' tw f).1)
    av2.fin av2.gal inferInstance base.iq base.le trT (fun L' tw f => clos (kp L') L' 1 f.1.fd inf_le_left) (by
      intro L' _ _ tw fL' spanL' dj' splB
      have LL' : L ≤ L' := FramedDeformation.TowerRegularityDescent.le_of_fieldTower tw
      have KL' : K ≤ L' := KL.trans LL'
      have irrL' : Irr (Gal L') (gen R') :=
        FramedDeformation.IrreducibleOfSpan.irr_of_span (S := CyclotomicTowerGroup p L') (fun x hx => (Subgroup.mem_inf.1 hx).1) spanL'
      obtain ⟨π₂, aut2, sph2⟩ := b1 p n ι K L' (AutomorphyLifting.E.hf n) μ R' π' (by omega) fK fL' KL' aut irrL'
      obtain ⟨-, wt, wtπ, wtA, frob, autB⟩ := hA L' R' π₂ aut2 irrL'
      obtain ⟨J, S, good, fix, hS, hJ, prin, sphAll⟩ := h4 L' n p ι (by omega) π₂ B pB otherB
        (fun P hP h => sph2 P hP (h.elim (fun o => (offA P hP o).1) (fun hp => sphK P hP hp)))
      have fok := h2 L L' E₀ k₀ B p n S Fact.out pB smallB fL LL' fL' base rk decE k₀le k₀2 deck hS
      have mat : ∀ w ∉ S, ∀ P, TameTaylorWilesSystems.Ov w P → UnitarySimilitudeShimura.HasFrobeniusCharpoly ι L' P R' (UnitaryTraceFormula.NormalizedHeckePolynomial n w (AutomorphicTensorProduct.sat (π₂.loc w))) :=
        fun w hw P ov => frob w P ov (((hS w P ov).2 hw) p pB Fact.out)
          (sph2 P ov.1 (offA P ov.1 ((hS w P ov).2 hw)).1)
      have ds := hDS L' p ι wt J S E₀ R' π₂ n1 (fun z hz => KL' (mu z (by rw [mul_comm, pow_mul, hz, one_pow]))) wtA fok good hJ wtπ aut2.conjSelfDual₂ aut2.att spanL' prin fix mat
      exact ⟨wt, π₂, J, S, ⟨wtπ, good, fix, NormFunctor.ConjugateBoxCondition.isRep_mono (NormFunctor.ConjugateBoxCondition.gal_anti KL') repR', mat⟩, hS, ds,
        fun π wtπ' fixπ => ⟨fun R₁ att₁ => autB π R₁ wtπ' att₁, sphAll π fixπ⟩⟩)
  have LL' : L ≤ L' := FramedDeformation.TowerRegularityDescent.le_of_fieldTower tw
  have e2 : DeRhamReciprocity.Ext L L' Y₂ := b3.2.2.1 L L' Y₂ fL tw (NormFunctor.ConjugateBoxCondition.disjoint_of_disjoint_realSubfield fL fL' LL' av2.le dj)
  have e3 := b3.2.1 K L L' Y₁ Y₂ ext1 e2 Y12
  exact ⟨L', inferInstance, π, ⟨e3.fd, e3.chain, b3.2.2.2.2.1 K L' Y Y₁ e3.disj YY1⟩, hΦ.1 R att,
    fun _ => hΦ.2⟩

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

attribute [local instance 2000] PadicHodge.instAlgebraPadicIntAinf PadicHodge.instCommRingBdR PadicHodge.instAlgebraBdRpBdR PadicHodge.instAlgebraPadicIntBdR PadicHodge.instAlgebraAinfPBdRp PadicHodge.instIsLocalizationBdRpDeRhamSubmonoidBdR
noncomputable section
namespace NormFunctor.C

theorem liftPhiM (hP : NormFunctor.C.POneC) (h1 : NormFunctor.C.PreFld) (h2 : NormFunctor.C.FldUp) (h3 : NormFunctor.C.GrEx) (h5 : NormFunctor.C.AutWt)
    (h6 : NormFunctor.C.CrystallineBoxClosure) (a1 : FramedDeformation.CrystallineBox.AlgBox) (a2 : FramedDeformation.T.BoxLaw) (a3 : FramedDeformation.T.CrystallineLinks)
    (b1 : DeRhamReciprocity.BcX) (b2 : DeRhamReciprocity.FrattiniAvoidFieldKeepsJointImage) (b3 : DeRhamReciprocity.AvoidFieldsAndWitnesses) (b4 : DeRhamReciprocity.CrystallineOverP₂) (g : UnitaryTraceFormula.WeakGaloisRepresentationsOfCuspForms) :
    NormFunctor.C.LiftPhi := by
  intro p n _ ι K Y _ μ R R' π' B₀ Z₀ Φ n1 fK av rep unr aut sphK cg span off rel fZ hH
  change DeRhamReciprocity.IsConnectedOverP R' R at rel
  obtain ⟨_, cmK, _⟩ := aut.conjSelfDual₂
  have irrK : Irr (Gal K) (gen R') := FramedDeformation.IrreducibleOfSpan.irr_of_span (S := DeRhamReciprocity.RegularElements K R') (fun x hx => hx.1.1) span.2
  obtain ⟨A, hA⟩ := h5 g p n ι μ n1
  obtain ⟨Aμ, -⟩ := hA K R' π' aut irrK
  obtain ⟨lo, hi, lohi, hDS⟩ := hH A
  obtain ⟨q, hq0, hq⟩ := Nat.exists_infinite_primes (B₀.sup id + p + 1)
  obtain ⟨BR, hBR⟩ := unr
  obtain ⟨repR', BA, hBA⟩ := aut.att
  set B : Finset ℕ := insert p (insert q
    ((Finset.range ((2 * n + 1) ^ 2 + 1)).filter Nat.Prime ∪ BR ∪ BA ∪ B₀)) with hB
  have pB : p ∈ B := Finset.mem_insert_self _ _
  have smallB : ∀ x ≤ (2 * n + 1) ^ 2, x.Prime → x ∈ B := fun x hx px =>
    Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_union_left _ (Finset.mem_union_left _
      (Finset.mem_union_left _ (Finset.mem_filter.2 ⟨Finset.mem_range.2 (by omega), px⟩)))))
  have qp : q ≠ p := by omega
  have qB₀ : q ∉ B₀ := fun h => by
    have := Finset.le_sup (f := id) h
    simp only [id] at this; omega
  have B0B : B₀ ⊆ B := fun x hx => by simp [hB, hx]
  have auxB : ∃ b ∈ B, b.Prime ∧ b ≠ p ∧ b ∉ B₀ := ⟨q, by simp [hB], hq, qp, qB₀⟩
  have offR : ∀ P : Ideal Zb, P.IsMaximal → Off B P → Unram K P R := fun P hP o =>
    hBR P hP fun q hq pr => o q (by simp [hB, hq]) pr
  have offA : ∀ P : Ideal Zb, ∀ hP : P.IsMaximal, Off B P → _ := fun P hP o =>
    hBA P hP fun q hq pr => o q (by simp [hB, hq]) pr
  obtain ⟨Y₁, av1, YY1, keep⟩ := b2 p K Bool (fun _ => n) (fun b => if b then R else R') Y fK
    (fun b => by cases b <;> simpa using ‹_›) av.fin
  obtain ⟨L, E₀, k₀, ext1, -, base, rk, decE, k₀le, k₀2, deck⟩ := h1 K Y₁ B p (2 * n + 2) Fact.out fK av1
  have fL : Fd L := ext1.fd
  have KL : K ≤ L := b3.2.2.2.1 K L Y₁ ext1
  have : FiniteDimensional ℚ L := fL.1.fd
  have : NumberField L := @NumberField.mk _ _ inferInstance fL.1.fd
  have gLK : Gal L ≤ Gal K := NormFunctor.ConjugateBoxCondition.gal_anti KL
  have keepL : ∀ x ∈ Gal K, ∃ h ∈ Gal L, eps p h = eps p x ∧ R h = R x ∧ R' h = R' x := fun x hx => by
    obtain ⟨h, hh, he, -, hρ⟩ := keep L KL inferInstance ext1.disj x hx
    exact ⟨h, hh, he, by simpa using hρ true, by simpa using hρ false⟩
  have spanL := NormFunctor.ConjugateBoxCondition.span_of_forall_exists_eq keepL span
  have irrL : Irr (Gal L) (gen R') := FramedDeformation.IrreducibleOfSpan.irr_of_span (S := DeRhamReciprocity.RegularElements L R') (fun x hx => hx.1.1) spanL.2
  obtain ⟨πL, autL, sphLL⟩ := b1 p n ι K L (AutomorphyLifting.E.hf n) μ R' π' (by omega) fK fL KL aut irrL
  have boxCrystallineQuotientExists_holds : ∀ P : Ideal Zb, P.IsMaximal → (p : Zb) ∈ P → AutomorphyLifting.X.IsCrystallineWeightsIn n (min lo (-A)) (max hi A) L P R' :=
    fun P hP hp => NormFunctor.ConjugateBoxCondition.box_of_deRham_weights_bounded (A := (A : ℤ)) Aμ (min_le_right _ _) (le_max_right _ _)
      (b4 p n ι L μ R' πL n1 fL autL irrL P hP hp (sphLL P hP (sphK P hP hp)))
  obtain ⟨c, hc⟩ := NormFunctor.ConjugateBoxCondition.conj_ex
  obtain ⟨r, r', pr, offp, er, er', blk, repS, repS', relA⟩ := h3 p n L B R R' c (by omega) fL pB hc
    (NormFunctor.ConjugateBoxCondition.isRep_mono gLK rep) (NormFunctor.ConjugateBoxCondition.isRep_mono gLK repR') (fun x hx => cg.1 x (gLK hx)) spanL
    (fun P hP o => ⟨NormFunctor.ConjugateBoxCondition.unram_mono gLK (offR P hP o), NormFunctor.ConjugateBoxCondition.unram_mono gLK (offA P hP o).2.1⟩)
    (fun P hP hp => ⟨NormFunctor.ConjugateBoxCondition.monEq_mono gLK (off P hP hp).1, NormFunctor.ConjugateBoxCondition.generic_mono₂ fL.1.fd KL (off P hP hp).2⟩)
  have lohi' : min lo (-A) ≤ max hi A := (min_le_left _ _).trans (lohi.trans (le_max_left _ _))
  obtain ⟨-, tr, -⟩ := a2 p n (min lo (-A)) (max hi A) lohi'
  obtain ⟨trT, inv0, clos⟩ := h6 a1 a2 p n lo hi (min lo (-A)) (max hi A) lohi (min_le_left _ _) (le_max_left _ _)
  obtain ⟨tp, atp, tpb⟩ := a3 p n False L 1 r r' R R' (NormFunctor.cjR c R) (NormFunctor.cjR c R') (min lo (-A)) (max hi A) fL
    (by omega) (fun P hP hp => NormFunctor.ConjugateBoxCondition.spl_of fL base.iq base.le (decE P hP fun o => o p pB Fact.out hp))
    pr.gh pr.gh' er er' blk (NormFunctor.ConjugateBoxCondition.isRep_mono gLK rep) (NormFunctor.ConjugateBoxCondition.isRep_mono gLK repR') repS repS'
    (fun x hx => ⟨cg.1 x (gLK hx), cg.1 _ (gLK (by simpa [NormFunctor.ConjugateBoxCondition.conj_inv hc] using NormFunctor.ConjugateBoxCondition.norm_conj fL hc hx))⟩)
    lohi' (fun h => h.elim)
    (fun P hP hp => ⟨(relA rel P hP hp).1, boxCrystallineQuotientExists_holds P hP hp, fun _ => ⟨(relA rel P hP hp).2,
      NormFunctor.ConjugateBoxCondition.box_conjugate tr fL hc boxCrystallineQuotientExists_holds P hP hp⟩⟩)
  have := av1.fin
  obtain ⟨Y₂, av2, le2⟩ := b3.1 L (Y₁ ⊔ L) fL inferInstance
  have Y12 : Y₁ ≤ Y₂ := le_sup_left.trans le2
  obtain ⟨L', _, π, tw, fL', dj, att, hΦ⟩ := hP p n ι L B 1 r r' R R' ((FramedDeformation.crystallineBoxCondition p n (min lo (-A)) (max hi A)).up2)
    (NormFunctor.torBox p n lo hi) tp Y₂ Z₀ E₀
    (fun L' _ π => (∀ R₁, IsAttachedHalfExponent π ι (hf n) R₁ → DeRhamReciprocity.IsAttachedToUnitaryCuspForm False L' ι (hf n) μ R₁ π) ∧ Φ L' π)
    pr offp er er' (NormFunctor.ConjugateBoxCondition.isRep_mono gLK rep) inv0 (by simpa using atp) (fun L' tw f => by simpa using (tpb L' tw f).1)
    av2.fin av2.gal fZ base.iq base.le trT (fun L' tw f => clos (kp L') L' 1 f.1.fd inf_le_left) (by
      intro L' _ _ tw fL' spanL' dj' splB
      have LL' : L ≤ L' := FramedDeformation.TowerRegularityDescent.le_of_fieldTower tw
      have KL' : K ≤ L' := KL.trans LL'
      have irrL' : Irr (Gal L') (gen R') :=
        FramedDeformation.IrreducibleOfSpan.irr_of_span (S := CyclotomicTowerGroup p L') (fun x hx => (Subgroup.mem_inf.1 hx).1) spanL'
      obtain ⟨π₂, aut2, sph2⟩ := b1 p n ι K L' (AutomorphyLifting.E.hf n) μ R' π' (by omega) fK fL' KL' aut irrL'
      obtain ⟨-, wt, wtπ, wtA, frob, autB⟩ := hA L' R' π₂ aut2 irrL'
      set S : Finset (Pl L') := (NormFunctor.SphericalLevelExistence.finite_SB (L := L') B).toFinset with hSdef
      have hS : ∀ w P, TameTaylorWilesSystems.Ov w P → (Off B P ↔ w ∉ S) := fun w P h => by
        rw [NormFunctor.SphericalLevelExistence.off_iff B h]; simp [hSdef]
      have sphB : ∀ P : Ideal Zb, P.IsMaximal → Off B P ∨ (p : Zb) ∈ P → Sph π₂ P :=
        fun P hP h => sph2 P hP (h.elim (fun o => (offA P hP o).1) (fun hp => sphK P hP hp))
      have fok := h2 L L' E₀ k₀ B p n S Fact.out pB smallB fL LL' fL' base rk decE k₀le k₀2 deck hS
      have mat : ∀ w ∉ S, ∀ P, TameTaylorWilesSystems.Ov w P → UnitarySimilitudeShimura.HasFrobeniusCharpoly ι L' P R' (UnitaryTraceFormula.NormalizedHeckePolynomial n w (AutomorphicTensorProduct.sat (π₂.loc w))) :=
        fun w hw P ov => frob w P ov (((hS w P ov).2 hw) p pB Fact.out)
          (sph2 P ov.1 (offA P ov.1 ((hS w P ov).2 hw)).1)
      obtain ⟨J, good, fix, ds, hJΦ⟩ := hDS L' E₀ B π₂ wt S KL' B0B pB auxB aut2 sphB wtπ wtA spanL' splB hS fok mat
      exact ⟨wt, π₂, J, S, ⟨wtπ, good, fix, NormFunctor.ConjugateBoxCondition.isRep_mono (NormFunctor.ConjugateBoxCondition.gal_anti KL') repR', mat⟩, hS, ds,
        fun π wtπ' fixπ => ⟨fun R₁ att₁ => autB π R₁ wtπ' att₁, hJΦ π wtπ' fixπ⟩⟩)
  have LL' : L ≤ L' := FramedDeformation.TowerRegularityDescent.le_of_fieldTower tw
  have e2 : DeRhamReciprocity.Ext L L' Y₂ := b3.2.2.1 L L' Y₂ fL tw (NormFunctor.ConjugateBoxCondition.disjoint_of_disjoint_realSubfield fL fL' LL' av2.le dj)
  have e3 := b3.2.1 K L L' Y₁ Y₂ ext1 e2 Y12
  exact ⟨L', inferInstance, π, ⟨e3.fd, e3.chain, b3.2.2.2.2.1 K L' Y Y₁ e3.disj YY1⟩, hΦ.1 R att,
    hΦ.2⟩

end NormFunctor.C
end
end
