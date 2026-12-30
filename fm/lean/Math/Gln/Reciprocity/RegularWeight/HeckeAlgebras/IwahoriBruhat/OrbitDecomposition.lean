import Gln.Reciprocity.RegularWeight.AutomorphicForms.SiegelParabolic.LatticeRestriction
import Gln.Reciprocity.RegularWeight.AutomorphicForms.CohomologyVanishing.CompletedIntegers
import Gln.Reciprocity.RegularWeight.AutomorphicForms.UnitaryLevels.CharacterTwist
import Gln.Reciprocity.RegularWeight.HeckeAlgebras.IwahoriBruhat.MonomialMatrices
section

open Classicality.OrbitFunctionStatements

noncomputable section
namespace IntegralDuality
namespace OrbitDecomposition₂

section
variable {Nn UA H Ω : Type} [Group Nn] [Group UA] [Group H] [MulAction UA Ω] [MulAction H Ω]

@[instance_reducible]
def act (ι : Nn →* UA) (K : Subgroup H) (hc : ∀ (u : UA) (x : H) (z : Ω), u • x • z = x • u • z) :
    MulAction (Nn × K) Ω where
  smul p z := ι p.1 • ((p.2 : H) • z)
  one_smul z := by
    show ι 1 • (((1 : K) : H) • z) = z
    simp
  mul_smul p q z := by
    show ι (p.1 * q.1) • (((p.2 * q.2 : K) : H) • z) = ι p.1 • ((p.2 : H) • (ι q.1 • ((q.2 : H) • z)))
    rw [map_mul, Subgroup.coe_mul, mul_smul, mul_smul, hc (ι q.1) (p.2 : H)]
end

section
variable {Nn H Ω : Type} [Group Nn] [Group H] {K : Subgroup H} [MulAction (Nn × K) Ω]

def rep (x : MulAction.orbitRel.Quotient (Nn × K) Ω) : Ω := Quotient.out x

def orb (Nn : Type) [Group Nn] (K : Subgroup H) [MulAction (Nn × K) Ω] (z : Ω) :
    MulAction.orbitRel.Quotient (Nn × K) Ω :=
  Quotient.mk'' z

theorem orb_smul_rep (p : Nn × K) (x : MulAction.orbitRel.Quotient (Nn × K) Ω) : orb Nn K (p • rep x) = x := by
  have h : orb Nn K (p • rep x) = orb Nn K (rep x) := by
    apply Quotient.sound'
    rw [MulAction.orbitRel_apply]
    exact ⟨p, rfl⟩
  rw [h]
  exact Quotient.out_eq' x

theorem exists_rep (z : Ω) : ∃ p : Nn × K, p • rep (orb Nn K z) = z := by
  have h := Quotient.mk_out' (s₁ := MulAction.orbitRel (Nn × K) Ω) z
  rw [MulAction.orbitRel_apply] at h
  obtain ⟨p, hp⟩ := h
  refine ⟨p⁻¹, ?_⟩
  rw [inv_smul_eq_iff]
  exact hp.symm
end

section
variable {Λc Nn UA H Ω : Type} [CommRing Λc] [Group Nn] [Group UA] [Group H] [MulAction UA Ω] [MulAction H Ω]
  {K : Subgroup H} [MulAction (Nn × K) Ω] (ι : Nn →* UA) (W : Rep.{0} Λc K)
  (hs : ∀ (p : Nn × K) (z : Ω), p • z = ι p.1 • ((p.2 : H) • z))
  (hc : ∀ (u : UA) (x : H) (z : Ω), u • x • z = x • u • z)

def ext (ψ : MulAction.orbitRel.Quotient (Nn × K) Ω → Nn → W.V) (z : Ω) : W.V :=
  W.ρ (Classical.choose (exists_rep (Nn := Nn) (K := K) z)).2
    (ψ (orb Nn K z) (Classical.choose (exists_rep (Nn := Nn) (K := K) z)).1)

variable {ι W}
variable (ψ : MulAction.orbitRel.Quotient (Nn × K) Ω → Nn → W.V)
  (hψ : ∀ x g (c : Nn) (k : K), ι c • rep x = (k : H) • rep x → ψ x (g * c) = W.ρ k (ψ x g))
include hs hc hψ

theorem ext_wd (x : MulAction.orbitRel.Quotient (Nn × K) Ω) (p p' : Nn × K) (h : p • rep x = p' • rep x) :
    W.ρ p.2 (ψ x p.1) = W.ρ p'.2 (ψ x p'.1) := by
  have h1 : (p'⁻¹ * p) • rep x = rep x := by rw [mul_smul, h, inv_smul_smul]
  rw [hs] at h1
  set q := p'⁻¹ * p with hq
  have h2 : ι q.1 • rep x = ((q.2⁻¹ : K) : H) • rep x := by
    calc ι q.1 • rep x = ((q.2⁻¹ : K) : H) • ((q.2 : K) : H) • ι q.1 • rep x := by
          rw [smul_smul, ← Subgroup.coe_mul, inv_mul_cancel]; simp
      _ = ((q.2⁻¹ : K) : H) • rep x := by rw [← hc, h1]
  have h3 := hψ x p'.1 q.1 q.2⁻¹ h2
  have e1 : p'.1 * q.1 = p.1 := by simp [hq]
  rw [e1] at h3
  rw [h3, ← Module.End.mul_apply, ← map_mul]
  congr 2
  simp [hq]

theorem ext_spec (p : Nn × K) (x : MulAction.orbitRel.Quotient (Nn × K) Ω) :
    ext W ψ (p • rep x) = W.ρ p.2 (ψ x p.1) := by
  unfold ext
  have hx := orb_smul_rep p x
  have spec := Classical.choose_spec (exists_rep (Nn := Nn) (K := K) (p • rep x))
  generalize Classical.choose (exists_rep (Nn := Nn) (K := K) (p • rep x)) = q at spec ⊢
  rw [hx] at spec ⊢
  exact ext_wd hs hc ψ hψ x q p spec

theorem ext_smul (k : K) (z : Ω) : ext W ψ ((k : H) • z) = W.ρ k (ext W ψ z) := by
  obtain ⟨p, hp⟩ := exists_rep (Nn := Nn) (K := K) z
  generalize orb Nn K z = x at hp
  subst hp
  have e : (k : H) • p • rep x = ((p.1, k * p.2) : Nn × K) • rep x := by
    rw [hs, hs, Subgroup.coe_mul, mul_smul]
    exact (hc _ _ _).symm
  rw [e, ext_spec hs hc ψ hψ, ext_spec hs hc ψ hψ, map_mul, Module.End.mul_apply]

theorem ext_rep (x : MulAction.orbitRel.Quotient (Nn × K) Ω) (g : Nn) : ext W ψ (ι g • rep x) = ψ x g := by
  have e : ι g • rep x = ((g, 1) : Nn × K) • rep x := by rw [hs]; simp
  rw [e, ext_spec hs hc ψ hψ]
  simp

end
end OrbitDecomposition₂


theorem orbDec_of : Classicality.OrbitFunctionStatements.OrbDec := by
  intro Λc Nn UA H Ω i1 i2 i3 i4 i5 i6 ι K Ul W hUA hc hd
  let _ := OrbitDecomposition₂.act ι K hc
  have hs : ∀ (p : Nn × K) (z : Ω), p • z = ι p.1 • ((p.2 : H) • z) := fun _ _ => rfl
  refine ⟨MulAction.orbitRel.Quotient (Nn × K) Ω, OrbitDecomposition₂.rep, ?_, ?_, ?_⟩
  · intro φ hφ h0
    have hφ' : ∀ (k : K) z, φ ((k : H) • z) = W.ρ k (φ z) := hφ
    funext z
    obtain ⟨p, hp⟩ := OrbitDecomposition₂.exists_rep (Nn := Nn) (K := K) z
    generalize OrbitDecomposition₂.orb Nn K z = x at hp
    subst hp
    rw [hs, hc, hφ', h0, map_zero]
    rfl
  · intro ψ hψ
    refine ⟨OrbitDecomposition₂.ext W ψ, ?_, OrbitDecomposition₂.ext_rep hs hc ψ hψ⟩
    exact OrbitDecomposition₂.ext_smul hs hc ψ hψ
  · intro ψ hψ
    have hψ2 : ∀ x g (c : Nn) (k : K), ι c • OrbitDecomposition₂.rep x = (k : H) • OrbitDecomposition₂.rep x →
        ψ x (g * c) = W.ρ k (ψ x g) := fun x g c k h =>
      hψ x g c 1 k (one_mem Ul) (by rw [one_smul]; exact h)
    refine ⟨OrbitDecomposition₂.ext W ψ, AddSubgroup.mem_inf.mpr ⟨OrbitDecomposition₂.ext_smul hs hc ψ hψ2, ?_⟩,
      OrbitDecomposition₂.ext_rep hs hc ψ hψ2⟩
    intro u hu z
    obtain ⟨p, hp⟩ := OrbitDecomposition₂.exists_rep (Nn := Nn) (K := K) z
    generalize OrbitDecomposition₂.orb Nn K z = x at hp
    subst hp
    obtain ⟨γ, k', hk⟩ := hd (OrbitDecomposition₂.rep x) u
    have e : u • p • OrbitDecomposition₂.rep x = ((p.1 * γ, p.2 * k') : Nn × K) • OrbitDecomposition₂.rep x := by
      calc u • p • OrbitDecomposition₂.rep x = ι p.1 • u • (p.2 : H) • OrbitDecomposition₂.rep x := by
            rw [hs, ← mul_smul, hUA u, mul_smul]
        _ = ι p.1 • (p.2 : H) • u • OrbitDecomposition₂.rep x := by rw [hc u]
        _ = ι p.1 • (p.2 : H) • ι γ • (k' : H) • OrbitDecomposition₂.rep x := by rw [hk]
        _ = ι p.1 • ι γ • (p.2 : H) • (k' : H) • OrbitDecomposition₂.rep x := by rw [← hc (ι γ)]
        _ = ((p.1 * γ, p.2 * k') : Nn × K) • OrbitDecomposition₂.rep x := by
            rw [hs]; simp only [map_mul, Subgroup.coe_mul, mul_smul]
    have hk2 : ι γ • OrbitDecomposition₂.rep x = u • ((k'⁻¹ : K) : H) • OrbitDecomposition₂.rep x := by
      rw [hc u, hk, ← hc (ι γ), smul_smul, ← Subgroup.coe_mul, inv_mul_cancel]
      simp
    have h3 := hψ x p.1 γ u k'⁻¹ hu hk2
    rw [e, OrbitDecomposition₂.ext_spec hs hc ψ hψ2, OrbitDecomposition₂.ext_spec hs hc ψ hψ2]
    show W.ρ (p.2 * k') (ψ x (p.1 * γ)) = W.ρ p.2 (ψ x p.1)
    rw [h3, ← Module.End.mul_apply, ← map_mul, mul_inv_cancel_right]

end IntegralDuality

end

end
section
open NumberField Matrix
open AdelicSymplecticBasics (Pl Fv)
open CharactersWithLocalConditions (Fld)
open IwahoriModel (Rank)
open IwahoriModel.VH (UUa UUq rationalToAdelicUnitary₂ unitaryLocalComponent unitaryProductLevel₂ siegel)
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
open scoped Classical
noncomputable section
namespace IntegralDuality
namespace BlockOrbitGeneration
open WeightedShifting.SiegelUnipotentShape WeightedShifting.SiegelUnipotentPower

section gen
variable [Rank] {A : Type} [CommRing A] [StarRing A]
theorem blk_one (pr : siegel A →* GL (Fin Rank.r) A) (hpr : WeightedShifting.IsSiegelProjection pr) (x : siegel A) (hx : pr x = 1) :
    (UnitaryLift.mat x.1).toBlocks₁₁ = 1 := by
  ext i j
  simp only [toBlocks₁₁, of_apply]
  rw [← hpr x i j, hx]; rfl
theorem mat_eq (pr : siegel A →* GL (Fin Rank.r) A) (hpr : WeightedShifting.IsSiegelProjection pr) (x : siegel A) (hx : pr x = 1) :
    UnitaryLift.mat x.1 = fromBlocks 1 (UnitaryLift.mat x.1).toBlocks₁₂ 0 1 := by
  have h11 := blk_one pr hpr x hx
  have h21 : (UnitaryLift.mat x.1).toBlocks₂₁ = 0 := x.2
  obtain ⟨h22, -⟩ := unip_shape x.1 h21 h11
  conv_lhs => rw [← fromBlocks_toBlocks (UnitaryLift.mat x.1)]
  rw [h11, h21, h22]
theorem ker_comm (pr : siegel A →* GL (Fin Rank.r) A) (hpr : WeightedShifting.IsSiegelProjection pr) (u v : pr.ker) : u * v = v * u := by
  apply Subtype.ext; apply Subtype.ext; apply Subtype.ext; apply Units.ext
  show UnitaryLift.mat u.1.1 * UnitaryLift.mat v.1.1 = UnitaryLift.mat v.1.1 * UnitaryLift.mat u.1.1
  rw [mat_eq pr hpr u.1 u.2, mat_eq pr hpr v.1 v.2, fromBlocks_multiply, fromBlocks_multiply]
  simp only [Matrix.one_mul, Matrix.mul_one, Matrix.zero_mul, Matrix.mul_zero, add_zero, zero_add]
  rw [add_comm]
end gen

section glob
variable [Rank] {L : Fld} [NumberField L] [IsCMField L]
theorem siegelProjection_rational_eq_one (π : siegel L →* GL (Fin Rank.r) L) (prA : siegel (AutomorphicRepresentationsGL.FiniteAdeles₄ L) →* GL (Fin Rank.r) (AutomorphicRepresentationsGL.FiniteAdeles₄ L))
    (hπ : WeightedShifting.IsSiegelProjection π) (isSiegelProjectionA : WeightedShifting.IsSiegelProjection prA) (γ : siegel L) (hγ : π γ = 1) : prA (Classicality.siegelRationalToAdelic L γ) = 1 := by
  apply Units.ext
  refine Matrix.ext fun i j => ?_
  rw [isSiegelProjectionA]
  show ((UnitaryLift.mat γ.1).map (algebraMap L (AutomorphicRepresentationsGL.FiniteAdeles₄ L))) (.inl i) (.inl j) = _
  rw [Matrix.map_apply, ← hπ γ i j, hγ, Units.val_one, Units.val_one, Matrix.one_apply, Matrix.one_apply]
  split_ifs <;> simp
def iota (π : siegel L →* GL (Fin Rank.r) L) (prA : siegel (AutomorphicRepresentationsGL.FiniteAdeles₄ L) →* GL (Fin Rank.r) (AutomorphicRepresentationsGL.FiniteAdeles₄ L))
    (hπ : WeightedShifting.IsSiegelProjection π) (isSiegelProjectionA : WeightedShifting.IsSiegelProjection prA) : π.ker →* prA.ker :=
  ((Classicality.siegelRationalToAdelic L).comp π.ker.subtype).codRestrict prA.ker fun γ => siegelProjection_rational_eq_one π prA hπ isSiegelProjectionA γ.1 γ.2
theorem prodUnitary_le_levelGroup (l : ℕ) (S : Finset (Pl L)) (Jt : AutomorphicCohomology.LocalLevelFamily L) : unitaryProductLevel₂ Jt ≤ Classicality.hU l S Jt := by
  intro g hg
  simp only [Classicality.hU, unitaryProductLevel₂, Subgroup.mem_iInf, Subgroup.mem_comap] at hg ⊢
  intro w
  split_ifs
  · exact hg w
  · exact Subgroup.mem_top _
theorem orb (π : siegel L →* GL (Fin Rank.r) L) (prA : siegel (AutomorphicRepresentationsGL.FiniteAdeles₄ L) →* GL (Fin Rank.r) (AutomorphicRepresentationsGL.FiniteAdeles₄ L))
    (hπ : WeightedShifting.IsSiegelProjection π) (isSiegelProjectionA : WeightedShifting.IsSiegelProjection prA) (l : ℕ) (S : Finset (Pl L)) (Jt : AutomorphicCohomology.LocalLevelFamily L) (hJ : ArithmeticGroupCohomology.IsLev Jt)
    (z : Classicality.OpenSiegelOrbit (Classicality.hU l S Jt)) (u : prA.ker) : ∃ γ : π.ker, ∃ k : Classicality.OrbitFunctionStatements.UnitaryLevelSubgroup l S Jt,
      u • z = iota π prA hπ isSiegelProjectionA γ • ((k : Classicality.hU l S Jt) • z) := by
  have h21 : (UnitaryLift.mat u.1.1).toBlocks₂₁ = 0 := u.1.2
  obtain ⟨B, hB, hmem⟩ := StrongApproximationModLevel.dense_lev Jt hJ z.1 u.1.1 h21 (blk_one prA isSiegelProjectionA u.1 u.2)
  have hsg : UnitaryLift.nH ⟨B, hB⟩ ∈ siegel L := by
    show (UnitaryLift.mat (UnitaryLift.nH ⟨B, hB⟩)).toBlocks₂₁ = 0
    exact toBlocks_fromBlocks₂₁ (1 : Matrix (Fin Rank.r) (Fin Rank.r) L) B 0 1
  have hπ1 : π ⟨UnitaryLift.nH ⟨B, hB⟩, hsg⟩ = 1 := by
    apply Units.ext
    refine Matrix.ext fun i j => ?_
    rw [hπ]
    show (fromBlocks 1 B 0 1 : Matrix (UnitaryLift.EvenUnitaryIndex Rank.r) (UnitaryLift.EvenUnitaryIndex Rank.r) L) (.inl i) (.inl j) = _
    rw [fromBlocks_apply₁₁]; rfl
  refine ⟨⟨⟨UnitaryLift.nH ⟨B, hB⟩, hsg⟩, hπ1⟩,
    ⟨⟨(z.1⁻¹ * ((rationalToAdelicUnitary₂ L (UnitaryLift.nH ⟨B, hB⟩))⁻¹ * u.1.1) * z.1)⁻¹, prodUnitary_le_levelGroup l S Jt (inv_mem hmem)⟩,
      Subgroup.mem_subgroupOf.2 (inv_mem hmem)⟩, ?_⟩
  apply Subtype.ext
  show u.1.1 * z.1 = rationalToAdelicUnitary₂ L (UnitaryLift.nH ⟨B, hB⟩) * (z.1 * (z.1⁻¹ * ((rationalToAdelicUnitary₂ L (UnitaryLift.nH ⟨B, hB⟩))⁻¹ * u.1.1) * z.1)⁻¹⁻¹)
  group
end glob
end BlockOrbitGeneration
theorem orbHypC_of : Classicality.OrbitFunctionStatements.OrbHypC := by
  intro _ L _ _ l q _ U Λ Λ₂ S Jl Jt 𝒬t 𝒬₂ twistedPlaceIndex ix₂ O E _ _ _ _ Lc pv κ 𝒢 hr hun hloc hdbl hUd hGd hlev hix
  obtain ⟨S₀, -, hshp⟩ := hlev.shp
  exact ⟨BlockOrbitGeneration.iota 𝒢.π 𝒢.prA 𝒢.hπ 𝒢.isSiegelProjectionA, fun γ => rfl, BlockOrbitGeneration.ker_comm 𝒢.prA 𝒢.isSiegelProjectionA,
    BlockOrbitGeneration.orb 𝒢.π 𝒢.prA 𝒢.hπ 𝒢.isSiegelProjectionA l S Jt hshp.lev⟩
end IntegralDuality
end
end
section

open Matrix
open NormFunctor.MonomialFactorization (IwahoriPowerDiagonalSubgroup HasDiagonalPowersModMaximal StandardIwahori)
open IntegralDuality.UnitaryBlockComponents
open scoped Classical

noncomputable section
namespace IntegralDuality
namespace BlockReindexInvolution
variable {F Γ : Type} [Field F] [LinearOrderedCommGroupWithZero Γ] {w : Valuation F Γ} {m : ℕ}

theorem eB_inl_val (a : Fin m) : ((eB m (Sum.inl a)) : ℕ) = a := by simp [eB]
theorem eB_inr_val (a : Fin m) : ((eB m (Sum.inr a)) : ℕ) = m + a := by simp [eB, add_comm]

theorem reindex_mem_iwahoriOrder_iff (X : Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) F) :
    reindex (eB m) (eB m) X ∈ TameTaylorWilesSystems.ParahoricHeckeTheory.Rb w (fun i : Fin (2 * m) => i.val) ↔
      (∀ s t, w (X s t) ≤ 1) ∧ ∀ s t, ((eB m t) : ℕ) < eB m s → w (X s t) < 1 := by
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨fun s t => by simpa using h1 (eB m s) (eB m t), fun s t h => by simpa using h2 (eB m s) (eB m t) h⟩
  · rintro ⟨h1, h2⟩
    refine ⟨fun i j => by simpa using h1 ((eB m).symm i) ((eB m).symm j), fun i j h => ?_⟩
    have := h2 ((eB m).symm i) ((eB m).symm j) (by simpa using h)
    simpa using this

theorem diag_congr_pow_iff_of_reindex {M : ℕ} (g : GL (Fin (2 * m)) F) (X : Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) F)
    (h : g.val = reindex (eB m) (eB m) X) :
    HasDiagonalPowersModMaximal w M g ↔ ∀ s, ∃ y : F, w y = 1 ∧ w (X s s - y ^ M) < 1 := by
  constructor
  · intro d s
    simpa [h] using d (eB m s)
  · intro d i
    simpa [h] using d ((eB m).symm i)

theorem det_eq (X : Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) F) :
    (reindex (eB m) (eB m) X).det = X.det := det_reindex_self _ _

theorem mem_diagPowIwahori_iff {a M : ℕ} {g : GL (Fin a) F} : g ∈ IwahoriPowerDiagonalSubgroup w a M ↔
    (g.val ∈ TameTaylorWilesSystems.ParahoricHeckeTheory.Rb w (fun i : Fin a => i.val) ∧ w g.val.det = 1) ∧ HasDiagonalPowersModMaximal w M g := Iff.rfl

theorem blk_iff {M : ℕ} (x y : GL (Fin m) F) : blk (x, y) ∈ IwahoriPowerDiagonalSubgroup w (2 * m) M ↔ x ∈ IwahoriPowerDiagonalSubgroup w m M ∧ y ∈ IwahoriPowerDiagonalSubgroup w m M := by
  simp only [mem_diagPowIwahori_iff, diag_congr_pow_iff_of_reindex _ _ (blk_val (x, y)), reindex_mem_iwahoriOrder_iff, det_eq, blk_val, det_fromBlocks_zero₂₁, map_mul]
  constructor
  · rintro ⟨⟨⟨h1, h2⟩, hd⟩, d⟩
    have dx : w x.val.det ≤ 1 := TameTaylorWilesSystems.ParahoricHeckeTheory.det_le fun i j => by simpa using h1 (Sum.inl i) (Sum.inl j)
    have dy : w y.val.det ≤ 1 := TameTaylorWilesSystems.ParahoricHeckeTheory.det_le fun i j => by simpa using h1 (Sum.inr i) (Sum.inr j)
    refine ⟨⟨⟨⟨fun i j => by simpa using h1 (Sum.inl i) (Sum.inl j), fun i j h => by
        simpa using h2 (Sum.inl i) (Sum.inl j) (by simpa [eB_inl_val] using h)⟩, TameTaylorWilesSystems.ParahoricHeckeTheory.eq_one_of_mul dx dy hd⟩,
      fun i => by simpa using d (Sum.inl i)⟩,
      ⟨⟨⟨fun i j => by simpa using h1 (Sum.inr i) (Sum.inr j), fun i j h => by
        simpa using h2 (Sum.inr i) (Sum.inr j) (by simpa [eB_inr_val] using h)⟩,
        TameTaylorWilesSystems.ParahoricHeckeTheory.eq_one_of_mul dy dx (by rw [mul_comm]; exact hd)⟩, fun i => by simpa using d (Sum.inr i)⟩⟩
  · rintro ⟨⟨⟨⟨x1, x2⟩, xd⟩, dx⟩, ⟨⟨⟨y1, y2⟩, yd⟩, dy⟩⟩
    refine ⟨⟨⟨fun s t => ?_, fun s t h => ?_⟩, by rw [xd, yd, mul_one]⟩, fun s => ?_⟩
    · rcases s with a | a <;> rcases t with b | b <;> simp [x1, y1]
    · rcases s with a | a <;> rcases t with b | b
      · exact by simpa using x2 a b (by simpa [eB_inl_val] using h)
      · simp
      · simp
      · exact by simpa using y2 a b (by simpa [eB_inr_val] using h)
    · rcases s with a | a
      · simpa using dx a
      · simpa using dy a


section th
variable {F F' Γ : Type} [Field F] [Field F'] [LinearOrderedCommGroupWithZero Γ] {m : ℕ}

def reverseTransposeMap (c : F →+* F') (A : Matrix (Fin m) (Fin m) F) : Matrix (Fin m) (Fin m) F' :=
  ((A.map c).submatrix Fin.revPerm Fin.revPerm)ᵀ

theorem reverseTransposeMap_mul (c : F →+* F') (A B : Matrix (Fin m) (Fin m) F) : reverseTransposeMap c (A * B) = reverseTransposeMap c B * reverseTransposeMap c A := by
  simp only [reverseTransposeMap, Matrix.map_mul]
  rw [← submatrix_mul_equiv _ _ _ Fin.revPerm _, transpose_mul]

theorem reverseTransposeMap_one (c : F →+* F') : reverseTransposeMap c (1 : Matrix (Fin m) (Fin m) F) = 1 := by
  simp [reverseTransposeMap]

theorem eq_reverseTransposeMap_inv (c : F →+* F') (y : GL (Fin m) F) : thM c y = reverseTransposeMap c y⁻¹.val := by
  ext a b; simp [thM, reverseTransposeMap]

theorem det_reverseTransposeMap (c : F →+* F') (A : Matrix (Fin m) (Fin m) F) : (reverseTransposeMap c A).det = c A.det := by
  rw [reverseTransposeMap, det_transpose, det_submatrix_equiv_self, RingHom.map_det]; rfl

theorem th_mem {v : Valuation F Γ} {v' : Valuation F' Γ} {c : F →+* F'} (hc : ∀ x, v' (c x) = v x) {M : ℕ}
    {y : GL (Fin m) F} {y' : GL (Fin m) F'} (e : y'.val = thM c y) (hy : y ∈ IwahoriPowerDiagonalSubgroup v m M) : y' ∈ IwahoriPowerDiagonalSubgroup v' m M := by
  have hz := (IwahoriPowerDiagonalSubgroup v m M).inv_mem hy
  rw [mem_diagPowIwahori_iff] at hz ⊢
  obtain ⟨⟨⟨z1, z2⟩, zd⟩, dz⟩ := hz
  refine ⟨⟨⟨fun a b => ?_, fun a b h => ?_⟩, by rw [e, eq_reverseTransposeMap_inv, det_reverseTransposeMap, hc, zd]⟩, fun a => ?_⟩
  · rw [e, eq_reverseTransposeMap_inv]; simp only [reverseTransposeMap, transpose_apply, submatrix_apply, map_apply, hc]; exact z1 _ _
  · rw [e, eq_reverseTransposeMap_inv]; simp only [reverseTransposeMap, transpose_apply, submatrix_apply, map_apply, hc]
    refine z2 _ _ ?_
    dsimp only at h ⊢
    simp only [Fin.revPerm_apply, Fin.val_rev]; omega
  · obtain ⟨t, ht, et⟩ := dz (Fin.rev a)
    refine ⟨c t, by rw [hc, ht], ?_⟩
    have : y'.val a a = c (y⁻¹.val (Fin.rev a) (Fin.rev a)) := by rw [e, eq_reverseTransposeMap_inv]; simp [reverseTransposeMap]
    rw [this, ← map_pow, ← map_sub, hc]; exact et

theorem th_back (c : F ≃+* F') (y : GL (Fin m) F) (y' : GL (Fin m) F') (e : y'.val = thM (c : F →+* F') y) :
    y.val = thM (c.symm : F' →+* F) y' := by
  have hi : y'⁻¹.val = reverseTransposeMap (c : F →+* F') y.val := by
    have h1 : reverseTransposeMap (c : F →+* F') y.val * y'.val = 1 := by
      rw [e, eq_reverseTransposeMap_inv, ← reverseTransposeMap_mul, Units.inv_mul, reverseTransposeMap_one]
    calc y'⁻¹.val = (reverseTransposeMap (c : F →+* F') y.val * y'.val) * y'⁻¹.val := by rw [h1, Matrix.one_mul]
      _ = _ := by rw [Matrix.mul_assoc, ← Units.val_mul, mul_inv_cancel, Units.val_one, Matrix.mul_one]
  ext a b
  simp [thM, hi, reverseTransposeMap]

theorem th_iff {v : Valuation F Γ} {v' : Valuation F' Γ} (c : F ≃+* F') (hc : ∀ x, v' (c x) = v x) {M : ℕ}
    (y : GL (Fin m) F) (y' : GL (Fin m) F') (e : y'.val = thM (c : F →+* F') y) : y' ∈ IwahoriPowerDiagonalSubgroup v' m M ↔ y ∈ IwahoriPowerDiagonalSubgroup v m M := by
  refine ⟨fun h => th_mem (c := (c.symm : F' →+* F)) (fun x => ?_) (th_back c y y' e) h, th_mem hc e⟩
  have := hc (c.symm x)
  simp only [RingEquiv.apply_symm_apply] at this
  simp [this]

end th

end BlockReindexInvolution
end IntegralDuality
end
end
section

open Matrix
open NormFunctor.MonomialFactorization (IwahoriPowerDiagonalSubgroup HasDiagonalPowersModMaximal StandardIwahori)
open IntegralDuality.UnitaryBlockComponents
open IntegralDuality.BlockReindexInvolution
open scoped Classical

noncomputable section
namespace IntegralDuality
namespace BlockUnipotentConjugation
variable {F Γ : Type} [Field F] [LinearOrderedCommGroupWithZero Γ] {w : Valuation F Γ} {m : ℕ}

theorem rmul (A B : Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) F) :
    reindex (eB m) (eB m) A * reindex (eB m) (eB m) B = reindex (eB m) (eB m) (A * B) := by
  simp only [reindex_apply, submatrix_mul_equiv]

theorem mul_lt {n : Type} [Fintype n] {A B : Matrix n n F} (i j : n) (ha : ∀ i j, w (A i j) ≤ 1)
    (hb : ∀ i j, w (B i j) < 1) : w ((A * B) i j) < 1 := by
  rw [Matrix.mul_apply]
  exact w.map_sum_lt one_ne_zero fun k _ => by rw [map_mul]; exact TameTaylorWilesSystems.ParahoricHeckeTheory.mul_lt_r (ha _ _) (hb _ _)
theorem lt_mul {n : Type} [Fintype n] {A B : Matrix n n F} (i j : n) (ha : ∀ i j, w (A i j) < 1)
    (hb : ∀ i j, w (B i j) ≤ 1) : w ((A * B) i j) < 1 := by
  rw [Matrix.mul_apply]
  exact w.map_sum_lt one_ne_zero fun k _ => by rw [map_mul]; exact TameTaylorWilesSystems.ParahoricHeckeTheory.mul_lt_l (ha _ _) (hb _ _)
theorem mul_le {n : Type} [Fintype n] {A B : Matrix n n F} (i j : n) (ha : ∀ i j, w (A i j) ≤ 1)
    (hb : ∀ i j, w (B i j) ≤ 1) : w ((A * B) i j) ≤ 1 := by
  rw [Matrix.mul_apply]
  exact w.map_sum_le fun k _ => by rw [map_mul]; exact mul_le_one' (ha _ _) (hb _ _)

theorem one_le {n : Type} [DecidableEq n] (i j : n) : w ((1 : Matrix n n F) i j) ≤ 1 := by
  by_cases h : i = j <;> simp [one_apply, h]

theorem low_mem {M : ℕ} {g : GL (Fin (2 * m)) F} (hg : g ∈ LowerBlockUnipotentMaximalIdeal w m) : g ∈ IwahoriPowerDiagonalSubgroup w (2 * m) M := by
  obtain ⟨C, hC, e⟩ := hg
  rw [mem_diagPowIwahori_iff, diag_congr_pow_iff_of_reindex _ _ e, e, reindex_mem_iwahoriOrder_iff, det_eq, det_fromBlocks_zero₁₂]
  refine ⟨⟨⟨fun s t => ?_, fun s t h => ?_⟩, by simp⟩, fun s => ⟨1, by simp, ?_⟩⟩
  · rcases s with a | a <;> rcases t with b | b <;> simp [one_le, (hC _ _).le]
  · rcases s with a | a <;> rcases t with b | b
    · have : a ≠ b := fun e => by subst e; exact lt_irrefl _ h
      simp [one_apply, this]
    · simp
    · simpa using hC a b
    · have : a ≠ b := fun e => by subst e; exact lt_irrefl _ h
      simp [one_apply, this]
  · rcases s with a | a <;> simp

theorem up_mem {M : ℕ} {g : GL (Fin (2 * m)) F} (hg : g ∈ Nup w m) : g ∈ IwahoriPowerDiagonalSubgroup w (2 * m) M := by
  obtain ⟨B, hB, e⟩ := hg
  rw [mem_diagPowIwahori_iff, diag_congr_pow_iff_of_reindex _ _ e, e, reindex_mem_iwahoriOrder_iff, det_eq, det_fromBlocks_zero₂₁]
  refine ⟨⟨⟨fun s t => ?_, fun s t h => ?_⟩, by simp⟩, fun s => ⟨1, by simp, ?_⟩⟩
  · rcases s with a | a <;> rcases t with b | b <;> simp [one_le, hB]
  · rcases s with a | a <;> rcases t with b | b
    · have : a ≠ b := fun e => by subst e; exact lt_irrefl _ h
      simp [one_apply, this]
    · rw [eB_inl_val, eB_inr_val] at h; omega
    · simp
    · have : a ≠ b := fun e => by subst e; exact lt_irrefl _ h
      simp [one_apply, this]
  · rcases s with a | a <;> simp

theorem blk_inv (x y : GL (Fin m) F) :
    ((blk (x, y))⁻¹).val = reindex (eB m) (eB m) (fromBlocks x⁻¹.val 0 0 y⁻¹.val) := by
  rw [← map_inv, blk_val]; rfl

theorem valuation_entry_le_one_and_inv_of_mem {x : GL (Fin m) F} (hx : x ∈ TameTaylorWilesSystems.ParahoricHeckeTheory.ParahoricUnitGroup w (fun _ : Fin m => 0)) :
    (∀ i j, w (x.val i j) ≤ 1) ∧ ∀ i j, w (x⁻¹.val i j) ≤ 1 :=
  ⟨fun i j => ((TameTaylorWilesSystems.ParahoricHeckeTheory.mem_Pb'.1 hx).1 i j).1, fun i j => ((TameTaylorWilesSystems.ParahoricHeckeTheory.mem_Pb'.1 hx).1 i j).2⟩

theorem conj_low {x y : GL (Fin m) F} (hx : x ∈ TameTaylorWilesSystems.ParahoricHeckeTheory.ParahoricUnitGroup w (fun _ : Fin m => 0))
    (hy : y ∈ TameTaylorWilesSystems.ParahoricHeckeTheory.ParahoricUnitGroup w (fun _ : Fin m => 0)) {n : GL (Fin (2 * m)) F} (hn : n ∈ LowerBlockUnipotentMaximalIdeal w m) :
    (blk (x, y))⁻¹ * n * blk (x, y) ∈ LowerBlockUnipotentMaximalIdeal w m := by
  obtain ⟨C, hC, e⟩ := hn
  refine ⟨y⁻¹.val * C * x.val, fun i j => lt_mul i j (fun i j => mul_lt i j (valuation_entry_le_one_and_inv_of_mem hy).2 hC) (valuation_entry_le_one_and_inv_of_mem hx).1, ?_⟩
  rw [Units.val_mul, Units.val_mul, blk_inv, e, blk_val, rmul, rmul]
  congr 1
  simp [fromBlocks_multiply, Matrix.mul_assoc]

theorem conj_up {x y : GL (Fin m) F} (hx : x ∈ TameTaylorWilesSystems.ParahoricHeckeTheory.ParahoricUnitGroup w (fun _ : Fin m => 0))
    (hy : y ∈ TameTaylorWilesSystems.ParahoricHeckeTheory.ParahoricUnitGroup w (fun _ : Fin m => 0)) {n : GL (Fin (2 * m)) F} (hn : n ∈ Nup w m) :
    (blk (x, y))⁻¹ * n * blk (x, y) ∈ Nup w m := by
  obtain ⟨B, hB, e⟩ := hn
  refine ⟨x⁻¹.val * B * y.val, fun i j => mul_le i j (fun i j => mul_le i j (valuation_entry_le_one_and_inv_of_mem hx).2 hB) (valuation_entry_le_one_and_inv_of_mem hy).1, ?_⟩
  rw [Units.val_mul, Units.val_mul, blk_inv, e, blk_val, rmul, rmul]
  congr 1
  simp [fromBlocks_multiply, Matrix.mul_assoc]

end BlockUnipotentConjugation
end IntegralDuality
end
end
section

open Matrix
open NormFunctor.MonomialFactorization (IwahoriPowerDiagonalSubgroup HasDiagonalPowersModMaximal StandardIwahori)
open IntegralDuality.UnitaryBlockComponents
open IntegralDuality.BlockReindexInvolution IntegralDuality.BlockUnipotentConjugation
open scoped Classical

noncomputable section
namespace IntegralDuality
namespace SchurComplementFactorization
variable {F Γ : Type} [Field F] [LinearOrderedCommGroupWithZero Γ] {v : Valuation F Γ} {m : ℕ}

theorem det_unit {A : Matrix (Fin m) (Fin m) F} (h1 : ∀ i j, v (A i j) ≤ 1) (h2 : ∀ i j, j < i → v (A i j) < 1)
    (h3 : ∀ i, v (A i i) = 1) : v A.det = 1 := by
  let U : Matrix (Fin m) (Fin m) F := Matrix.of fun i j => if j < i then 0 else A i j
  have hU : v (A.det - U.det) < 1 := by
    refine TameTaylorWilesSystems.ParahoricHeckeTheory.det_congr h1 (fun i j => ?_) fun i j => ?_
    · simp only [U, of_apply]; split_ifs
      · simp
      · exact h1 i j
    · simp only [U, of_apply]; split_ifs with h
      · simpa using h2 i j h
      · simp
  have hd : U.det = ∏ i, A i i := by
    rw [det_of_isUpperTriangular (fun i j (h : j < i) => by simp [U, h])]
    simp [U]
  have h4 : v U.det = 1 := by rw [hd, map_prod]; exact Finset.prod_eq_one fun i _ => h3 i
  rw [← h4]
  exact Valuation.map_eq_of_sub_lt _ (by rw [h4]; exact hU)

theorem schur (A B C D Ai : Matrix (Fin m) (Fin m) F) (h1 : A * Ai = 1) (h2 : Ai * A = 1) :
    fromBlocks A B C D = fromBlocks 1 0 (C * Ai) 1 * fromBlocks A 0 0 (D - C * Ai * B) * fromBlocks 1 (Ai * B) 0 1 := by
  simp only [fromBlocks_multiply, Matrix.mul_one, Matrix.one_mul, Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add]
  congr 1
  · rw [← Matrix.mul_assoc, h1, Matrix.one_mul]
  · rw [Matrix.mul_assoc, h2, Matrix.mul_one]
  · rw [Matrix.mul_assoc C Ai A, h2, Matrix.mul_one, ← Matrix.mul_assoc, add_sub_cancel]

def lowerBlockUnipotent₄ (L : Matrix (Fin m) (Fin m) F) : GL (Fin (2 * m)) F :=
  ⟨reindex (eB m) (eB m) (fromBlocks 1 0 L 1), reindex (eB m) (eB m) (fromBlocks 1 0 (-L) 1),
    by rw [rmul]; simp [fromBlocks_multiply], by rw [rmul]; simp [fromBlocks_multiply]⟩
def upperBlockUnipotent₂ (U : Matrix (Fin m) (Fin m) F) : GL (Fin (2 * m)) F :=
  ⟨reindex (eB m) (eB m) (fromBlocks 1 U 0 1), reindex (eB m) (eB m) (fromBlocks 1 (-U) 0 1),
    by rw [rmul]; simp [fromBlocks_multiply], by rw [rmul]; simp [fromBlocks_multiply]⟩

theorem exists_lower_mul_blockDiag_mul_upper {M : ℕ} (k : GL (Fin (2 * m)) F) (hk : k ∈ IwahoriPowerDiagonalSubgroup v (2 * m) M) :
    ∃ n₁ ∈ LowerBlockUnipotentMaximalIdeal v m, ∃ x ∈ IwahoriPowerDiagonalSubgroup v m M, ∃ y ∈ IwahoriPowerDiagonalSubgroup v m M, ∃ n₂ ∈ Nup v m, k = n₁ * blk (x, y) * n₂ := by
  let X : Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) F := k.val.submatrix (eB m) (eB m)
  have eX : k.val = reindex (eB m) (eB m) X := by ext i j; simp [X]
  have hk' := hk
  rw [mem_diagPowIwahori_iff, eX, reindex_mem_iwahoriOrder_iff] at hk'
  obtain ⟨⟨⟨k1, k2⟩, kd⟩, -⟩ := hk'
  set A := X.toBlocks₁₁
  set B := X.toBlocks₁₂
  set C := X.toBlocks₂₁
  set D := X.toBlocks₂₂
  have hX : X = fromBlocks A B C D := (fromBlocks_toBlocks X).symm
  have hA1 : ∀ i j, v (A i j) ≤ 1 := fun i j => k1 _ _
  have hB1 : ∀ i j, v (B i j) ≤ 1 := fun i j => k1 _ _
  have hC : ∀ i j, v (C i j) < 1 := fun i j => k2 _ _ (by rw [eB_inl_val, eB_inr_val]; omega)
  have hA2 : ∀ i j, j < i → v (A i j) < 1 := fun i j h => k2 _ _ (by rw [eB_inl_val, eB_inl_val]; exact h)
  have hA3 : ∀ i, v (A i i) = 1 := fun i => by
    have := NormFunctor.MonomialFactorization.diag_unit hk.1 (eB m (Sum.inl i))
    rw [eX] at this; simpa [A, X, toBlocks₁₁] using this
  have dA := det_unit hA1 hA2 hA3
  have uA : IsUnit A.det := Ne.isUnit fun e => by rw [e, map_zero] at dA; exact zero_ne_one dA
  let xA : GL (Fin m) F := nonsingInvUnit A uA
  have pA : xA ∈ TameTaylorWilesSystems.ParahoricHeckeTheory.ParahoricUnitGroup v (fun _ : Fin m => 0) := ⟨⟨hA1, fun i j h => absurd h (lt_irrefl 0)⟩, dA⟩
  have iA := (valuation_entry_le_one_and_inv_of_mem pA).2
  have h1 : A * A⁻¹ = 1 := mul_nonsing_inv A uA
  have h2 : A⁻¹ * A = 1 := nonsing_inv_mul A uA
  have hS := schur A B C D A⁻¹ h1 h2
  have dS : IsUnit (D - C * A⁻¹ * B).det := by
    have := congrArg Matrix.det hS
    rw [← hX, det_mul, det_mul, det_fromBlocks_zero₁₂, det_fromBlocks_zero₂₁, det_fromBlocks_zero₂₁] at this
    simp only [det_one, one_mul, mul_one] at this
    have e2 : X.det = k.val.det := by rw [eX, det_eq]
    have u : IsUnit k.val.det := k.isUnit.map Matrix.detMonoidHom
    rw [← e2, this] at u
    exact isUnit_of_mul_isUnit_right u
  let yS : GL (Fin m) F := nonsingInvUnit _ dS
  have e : k = lowerBlockUnipotent₄ (C * A⁻¹) * blk (xA, yS) * upperBlockUnipotent₂ (A⁻¹ * B) := by
    refine Units.ext ?_
    rw [Units.val_mul, Units.val_mul, blk_val, eX]
    change _ = reindex (eB m) (eB m) _ * _ * reindex (eB m) (eB m) _
    rw [rmul, rmul, hX, hS]; rfl
  have n1 : lowerBlockUnipotent₄ (C * A⁻¹) ∈ LowerBlockUnipotentMaximalIdeal v m := ⟨_, fun i j => lt_mul i j hC iA, rfl⟩
  have n2 : upperBlockUnipotent₂ (A⁻¹ * B) ∈ Nup v m := ⟨_, fun i j => mul_le i j iA hB1, rfl⟩
  have hb : blk (xA, yS) ∈ IwahoriPowerDiagonalSubgroup v (2 * m) M := by
    have : blk (xA, yS) = (lowerBlockUnipotent₄ (C * A⁻¹))⁻¹ * k * (upperBlockUnipotent₂ (A⁻¹ * B))⁻¹ := by rw [e]; group
    rw [this]
    exact (IwahoriPowerDiagonalSubgroup v _ M).mul_mem ((IwahoriPowerDiagonalSubgroup v _ M).mul_mem ((IwahoriPowerDiagonalSubgroup v _ M).inv_mem (low_mem n1)) hk) ((IwahoriPowerDiagonalSubgroup v _ M).inv_mem (up_mem n2))
  rw [blk_iff] at hb
  exact ⟨_, n1, xA, hb.1, yS, hb.2, _, n2, e⟩

end SchurComplementFactorization
end IntegralDuality
end
end
section

open IntegralDuality.UnitaryBlockComponents

noncomputable section
namespace IntegralDuality

theorem blkMem : BlkMem := fun _ _ _ _ v _ _ x y => BlockReindexInvolution.blk_iff (w := v) x y

theorem thMem : ThMem := fun _ _ _ _ _ _ _ _ c hc _ _ y y' e => BlockReindexInvolution.th_iff c hc y y' e

theorem nMem : UnipotentBlocksNormalised := fun _ _ _ _ _ _ _ =>
  ⟨fun _ hn => BlockUnipotentConjugation.low_mem hn, fun _ hn => BlockUnipotentConjugation.up_mem hn,
    fun _ hx _ hy => ⟨fun _ hn => BlockUnipotentConjugation.conj_low hx hy hn, fun _ hn => BlockUnipotentConjugation.conj_up hx hy hn⟩⟩

theorem facDq : IwahoriBlockFactorisation := fun _ _ _ _ _ _ _ k hk => SchurComplementFactorization.exists_lower_mul_blockDiag_mul_upper k hk

end IntegralDuality

end
end
section
noncomputable section
namespace IntegralDuality

theorem unitaryComponentConjPlace_holds : UnitaryBlockComponents.UnitaryComponentConjPlace := by
  intro _ L _ _ x w u h i j
  exact BlockSwapUnitary.cmpUU_val_eq_conj_inv_rev x w u h i j

theorem uUext : UnitaryBlockComponents.UnitaryAdelicExt := by
  intro _ L _ _ x y h
  exact BlockSwapUnitary.ext_of_forall_component_eq x y h

end IntegralDuality

end
end
section

open Matrix
open NormFunctor.MonomialFactorization (IwahoriPowerDiagonalSubgroup)
open TameTaylorWilesSystems.ParahoricHeckeTheory (ParahoricUnitGroup)
open IntegralDuality.UnitaryBlockComponents (blk Nup)
open scoped Classical

noncomputable section
namespace IntegralDuality
namespace LeviWeylRepresentatives
variable {F : Type} [Field F]

def pmU {n : ℕ} (σ : Equiv.Perm (Fin n)) : GL (Fin n) F :=
  ⟨σ⁻¹.permMatrix F, σ.permMatrix F, by rw [← Matrix.permMatrix_mul]; simp, by rw [← Matrix.permMatrix_mul]; simp⟩

def PreservesTwoBlocks (m : ℕ) (σ : Equiv.Perm (Fin (2 * m))) : Prop := ∀ i, ((σ i : ℕ) < m ↔ (i : ℕ) < m)

def IsMinimalLeviCosetReps (m : ℕ) (C : Finset (Equiv.Perm (Fin (2 * m)))) : Prop :=
  (∀ σ, ∃! c, c ∈ C ∧ PreservesTwoBlocks m (σ * c⁻¹)) ∧
    ∀ c ∈ C, ∀ i j : Fin (2 * m), ((i : ℕ) < m ↔ (j : ℕ) < m) → i < j → c⁻¹ i < c⁻¹ j

variable {G : Type} [Group G]
def IsLeftTransversalIn (K K₁ : Subgroup G) (Y : Finset G) : Prop := (∀ k ∈ K, ∃! y, y ∈ Y ∧ y⁻¹ * k ∈ K₁) ∧ ∀ y ∈ Y, y ∈ K

def DcS (K₁ : Subgroup G) (g : G) (Y : Finset G) : Prop :=
  (∀ z ∈ Y, ∃ c ∈ K₁, ∃ c' ∈ K₁, z = c * g * c') ∧ ∀ c ∈ K₁, ∃! z, z ∈ Y ∧ z⁻¹ * (c * g) ∈ K₁
end LeviWeylRepresentatives

open LeviWeylRepresentatives in
def BruhatParabolicProperty : Prop := ∀ (F Γ : Type) [Field F] [LinearOrderedCommGroupWithZero Γ] (v : Valuation F Γ) (m M : ℕ) (R : Finset F),
  (∀ r ∈ R, v r ≤ 1) → (∀ x, v x ≤ 1 → ∃! r, r ∈ R ∧ v (x - r) < 1) →
  (∃ C, IsMinimalLeviCosetReps m C) ∧
  ∀ (C : Finset (Equiv.Perm (Fin (2 * m)))) (YK : Finset (GL (Fin (2 * m)) F)) (Ya Yb : Finset (GL (Fin m) F))
    (Yc : Equiv.Perm (Fin (2 * m)) → Finset (GL (Fin (2 * m)) F)), IsMinimalLeviCosetReps m C →
    IsLeftTransversalIn (ParahoricUnitGroup v fun _ : Fin (2 * m) => 0) (IwahoriPowerDiagonalSubgroup v (2 * m) M) YK → IsLeftTransversalIn (ParahoricUnitGroup v fun _ : Fin m => 0) (IwahoriPowerDiagonalSubgroup v m M) Ya →
    IsLeftTransversalIn (ParahoricUnitGroup v fun _ : Fin m => 0) (IwahoriPowerDiagonalSubgroup v m M) Yb → (∀ c ∈ C, DcS (IwahoriPowerDiagonalSubgroup v (2 * m) M) (pmU c) (Yc c)) →
    ∀ (V : Type) [AddCommGroup V], (∀ x : V, R.card • x = x) → ∀ Φ : GL (Fin (2 * m)) F → V,
      (∀ u, ∀ k ∈ IwahoriPowerDiagonalSubgroup v (2 * m) M, Φ (u * k) = Φ u) → (∀ u, ∀ n ∈ Nup v m, Φ (n * u) = Φ u) →
      ∑ y ∈ YK, Φ y = ∑ a ∈ Ya, ∑ b ∈ Yb, ∑ c ∈ C, ∑ h ∈ Yc c, Φ (blk (a, b) * h)
end IntegralDuality
end
end
