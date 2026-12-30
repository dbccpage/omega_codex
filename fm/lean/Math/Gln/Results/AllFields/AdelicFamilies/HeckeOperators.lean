import Gln.Results.AllFields.ClassicalForms.Steps
import Gln.Results.AllFields.AdelicFamilies.OperatorsUV
import Gln.Results.AllFields.MaassForms.IwasawaDecomposition
import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.Examples.RankTwoLemmas

set_option autoImplicit false

open NumberField IsDedekindDomain Filter Matrix
open Matrix.GeneralLinearGroup (upperRightHom)
open scoped Classical nonZeroDivisors

noncomputable section
attribute [-instance] AutomorphicRepresentationsGL.instFintypeRP AutomorphicRepresentationsGL.instFintypeCP
namespace MainClauses.ArithmeticGeometry.Congruence
open RamanujanSelberg (G Pl Ad blockScalarDiagonal finitePlaceEmbedding KO Unif q Sat)
open AutomorphicRepresentation (Rep InfiniteAdeleSpace FiniteAdeleRingOf jArch finiteAdelicInclusion rt)
open FlathDecomposition (RealPlace realPlaceEmbedding₂)
open GeneralLinearForms.MainStatements₂ (HasLevel)
open GeneralLinearForms.MainStatements₂.Classical2 (two)
open GeneralLinearForms.Examples₂ (opU opV)
open Fam
open Eigen.Level (pr infiniteComponent)

variable {F : Type} [Field F] [NumberField F]

namespace Op
variable {n : ℕ} {𝔫 : Ideal (𝓞 F)} {χ : Ideal (𝓞 F) →* ℂ} {k : RealPlace F → ℤ} {f : Ideals F → Pt F → ℂ} {η : (Ad F)ˣ →* ℂ} {v : Pl F} {ϖ : (v.adicCompletion F)ˣ}

theorem commute {y : G F n} (h : GeneralLinearGroup.map (pr v) y = 1) (x) : y * finitePlaceEmbedding v x = finitePlaceEmbedding v x * y := by
  have a : GeneralLinearGroup.map infiniteComponent (y * finitePlaceEmbedding v x) = GeneralLinearGroup.map infiniteComponent (finitePlaceEmbedding v x * y) := by
    rw [map_mul, map_mul, Eigen.Level.map_inf, mul_one, one_mul]
  have c (w) : GeneralLinearGroup.map (pr w) (y * finitePlaceEmbedding v x) = GeneralLinearGroup.map (pr w) (finitePlaceEmbedding v x * y) := by
    rw [map_mul, map_mul]
    by_cases e : w = v
    · subst e
      rw [h, mul_one, one_mul]
    · rw [Eigen.Level.map_ne e, mul_one, one_mul]
  exact Units.ext (Matrix.ext fun i j => Eigen.Level.ad_ext (congrArg (·.val i j) a) fun w => congrArg (·.val i j) (c w))

theorem orbit_sum {Γ : Type} [Group Γ] {H : Subgroup Γ} {u : Γ → ℂ} (hu : ∀ x ∈ H, ∀ y, u (y * x) = u y) (t : Γ ⧸ H) (κ : H) :
    ∑ᶠ h ∈ MulAction.orbit H t, u h.out = ∑ᶠ h ∈ MulAction.orbit H t, u (κ.1 * h.out) := by
  have out (x : Γ) : u (x : Γ ⧸ H).out = u x := by
    obtain ⟨y, hy⟩ := QuotientGroup.mk_out_eq_mul H x
    rw [hy, hu _ y.2]
  have e (h : Γ ⧸ H) : κ • h = ((κ.1 * h.out : Γ) : Γ ⧸ H) := congrArg (κ • ·) (QuotientGroup.out_eq' h).symm
  conv_lhs => rw [← MulAction.smul_orbit κ, ← Set.image_smul, finsum_mem_image (MulAction.injective κ).injOn]
  exact finsum_mem_congr rfl fun h _ => by rw [e, out]
theorem hecke_fixed {φ : G F n → ℂ} (hφ : ∀ x ∈ KO v n, ∀ g, φ (g * finitePlaceEmbedding v x) = φ g) (t) (κ : KO v n) (g) : RamanujanSelberg.hecke v t φ (g * finitePlaceEmbedding v κ.1) = RamanujanSelberg.hecke v t φ g :=
  ((orbit_sum (u := fun y => φ (g * finitePlaceEmbedding v y)) (fun x m y => by rw [map_mul, ← mul_assoc, hφ x m]) _ κ).trans
    (finsum_mem_congr rfl fun h _ => by rw [map_mul, mul_assoc])).symm

variable {φ : G F 2 → ℂ}

theorem spherical (l : HasLevel v (multiplicity v.asIdeal 𝔫) φ) (off : ¬v.asIdeal ∣ 𝔫) : ∀ x ∈ KO v 2, ∀ g, φ (g * finitePlaceEmbedding v x) = φ g := fun x m => l x m fun a c _ => by
  rw [multiplicity_eq_zero_of_not_dvd off, pow_zero, Valued.toNormedField.norm_le_one_iff]
  exact sub_mem ((RamanujanSelberg.HeckeSumCosetOrbit.mem_integralGeneralLinearAt_iff v).1 m a c).1 ((RamanujanSelberg.HeckeSumCosetOrbit.mem_integralGeneralLinearAt_iff v).1 (one_mem _) a c).1

theorem hecke_level {N : Ideals F} (fix : Fixed N φ) (hφ : ∀ x ∈ KO v 2, ∀ g, φ (g * finitePlaceEmbedding v x) = φ g) (t) : Fixed N (RamanujanSelberg.hecke v t φ) := fun κ p g => by
  have m : GeneralLinearGroup.map (at' v) κ ∈ KO v 2 := (RamanujanSelberg.HeckeSumCosetOrbit.mem_integralGeneralLinearAt_iff v).2 fun i j => ⟨in_one.1 (p.entries i j) v, in_one.1 (p.inv_one.entries i j) v⟩
  have one : GeneralLinearGroup.map (pr v) (finiteAdelicInclusion κ * finitePlaceEmbedding v (GeneralLinearGroup.map (at' v) κ)⁻¹) = 1 := by
    rw [map_mul, Eigen.Level.map_same, map_projection_eq_map_finitePart, fin_jAf, mul_inv_cancel]
  rw [← hecke_fixed hφ t ⟨_, inv_mem m⟩]
  refine finsum_mem_congr rfl fun h _ => ?_
  rw [mul_assoc g, mul_assoc g, commute one, ← mul_assoc, ← mul_assoc, hφ _ (inv_mem m), fix κ p]

theorem eigen_iff (b : Basic F 2) (g : Geometry F k) (c : Cosets F) (C : Character 𝔫 χ η) (inv : Invariant φ) (o : OpenLevel φ) (cen : HasCharacter η φ) (A : Adelises 𝔫 k f φ)
    (z : ∀ 𝔞, ∀ p ∉ upper, f 𝔞 p = 0) (off : ¬v.asIdeal ∣ 𝔫) (u : Unif v ϖ) (x : ℂ) : hecke χ f v = x • f ↔ ∀ y, opU v ϖ φ y + opV v ϖ φ y = √(q v) * x * φ y := by
  refine ⟨fun h y => ?_, fun h => hecke_of g A z fun t s p => by rw [← read_U b C.2.1 inv o A u χ t p, ← read_V b C cen A off u t p, h]⟩
  obtain ⟨N, hN⟩ := exists_ideal C.2.1
  have fix := (fixed_iff b hN φ).2 ⟨o, A.1⟩
  have s := spherical (A.1 v) off
  have := finite_residue v
  have := Fintype.ofFinite (𝓞 F ⧸ v.asIdeal)
  obtain ⟨o', l⟩ := (fixed_iff b hN fun y => opU v ϖ φ y + opV v ϖ φ y - √(q v) * x * φ y).1 fun κ p y => by
    simp only [← GeneralLinearForms.Examples₂.RankTwoSatakeParameters.hecke_eq u s, hecke_level fix s _ κ p y, fix κ p y]
  refine sub_eq_zero.1 (congrFun (c.zero 𝔫 k η _ C.2.1 (fun γ y => ?_) o' (fun w y => ?_) ⟨l, fun 𝔞 t e s p => ?_⟩) y)
  · simp only [opU, opV, mul_assoc _ y, inv γ]
  · simp only [GeneralLinearForms.Examples₂.RankTwoSatakeParameters.heckeOperatorU_eq_finsum, opV, mul_assoc _ y, cen w, finsum_eq_sum_of_fintype, ← Finset.mul_sum]
    ring
  · obtain rfl := fractionalIdeal_iff.2 e
    simp only [read_V b C cen A off u t p, read_U b C.2.1 inv o A u χ t p, h, A.2 _ t e s p]
    simp only [lift, ite_eq_left p, Geo.slash_eq, Pi.smul_apply, Pi.zero_apply, smul_eq_mul]
    ring

theorem reflection (w : RealPlace F) : ∃ r : GL (Fin 2) (InfiniteAdeleSpace F), realPlaceEmbedding₂ w (blockScalarDiagonal 1 (-1)) = jArch r ∧ r.val 1 0 = 0 ∧ r.val 1 1 = 1 ∧ act r (0, 1) = (0, 1) ∧ ∀ w', 0 < sg r w' ↔ w' ≠ w := by
  have e : (RamanujanSelberg.emb (AutomorphicRepComparison.Z.P.iR w) (blockScalarDiagonal 1 (-1) : GL (Fin 2) ℝ)).val = !![1 + AutomorphicRepComparison.Z.P.iR w (-1 - 1), 0; 0, 1] := by
    show (1 : Matrix _ _ (InfiniteAdeleSpace F)) + ((blockScalarDiagonal 1 (-1) : GL (Fin 2) ℝ).val - 1).map (AutomorphicRepComparison.Z.P.iR w) = _
    rw [diagonal_one_val]
    ext i j : 1
    fin_cases i <;> fin_cases j <;> simp
  refine ⟨_, FlathDecomposition.Groups.jRe_eq w _, by rw [e]; rfl, by rw [e]; rfl, Geo.act_basePoint_of_mem_maximalCompact (FlathDecomposition.Groups.emb_mem _ (FlathDecomposition.Groups.iR_map_star w) ?_), fun w' => ?_⟩
  · refine mem_unitaryGroup_iff.2 ?_
    rw [diagonal_one_val]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [mul_apply, Fin.sum_univ_two]
  · rw [sg, e, det_fin_two_of, mul_one, mul_zero, sub_zero, AutomorphicRepComparison.Z.P.realPlaceInclusion_apply₂]
    by_cases c : w' = w
    · subst c
      simp
    · simp [c]

theorem sign (b : Basic F 2) (g : Geometry F k) (inv : Invariant φ) (A : Adelises 𝔫 k f φ) (z : ∀ 𝔞, ∀ p ∉ upper, f 𝔞 p = 0) {w} {e : ℂ} {t : Fˣ}
    (h : rt (realPlaceEmbedding₂ w (blockScalarDiagonal 1 (-1))) φ = e • φ) (ht : ∀ w', 0 < (mixedEmbedding F t).1 w' ↔ w' ≠ w) (𝔞) :
    slash k (f (toPrincipalIdeal (𝓞 F) F t * 𝔞)) (arch (blockScalarDiagonal 1 t)) = e • f 𝔞 := by
  funext p
  show _ = e * f 𝔞 p
  have a : (arch (blockScalarDiagonal 1 t : GL (Fin 2) F)).val = !![mixedEmbedding F t, 0; 0, 1] := by rw [arch, generalLinearGroup_map_diagonalUnit, diagonal_one_val]; rfl
  rw [Geo.slash_tri k _ (by rw [a]; rfl) (by rw [a]; rfl)]
  by_cases m : p ∈ upper
  · obtain ⟨τ, rfl⟩ := fractionalIdeal_surj 𝔞
    obtain ⟨⟨s, hs⟩, l⟩ := g.sections p m
    obtain ⟨r, er, r0, r1, fx, sr⟩ := reflection w
    have pos : Positive (arch (blockScalarDiagonal 1 t) * (s * r)) := pos_mul.2 fun w' => by
      rw [realPlaceFactor_mul_pos_iff, sr, iff_true_left (show 0 < sg s w' from (l s hs).1 w'), ← ht, sg, a, det_fin_two_of, mul_one, mul_zero, sub_zero]
    have row (j) : (arch (blockScalarDiagonal 1 t) * (s * r)).val 1 j = r.val 1 j := by
      rw [mul_val, mul_val, mul_val, a, hs]
      simp
    have y := (rightTranslate_eq_smul_iff_slice b).1 (er ▸ h) (blockScalarDiagonal 1 τ) s
    rw [slice, slice, A.2 _ τ (fractionalIdeal_iff.1 rfl) s (l s hs).1, section_value g _ m hs, ← inv (blockScalarDiagonal 1 t), rat_mul b, fi, generalLinearGroup_map_diagonalUnit, ← diagonalUnit_mul₇,
      A.2 _ _ (fractionalIdeal_iff.1 ((map_mul idealOfIdele (ιu t) τ).trans (congrArg (· * _) (fractionalIdeal_principal t)))) _ pos, lift, ite_eq_left pos, Geo.slash_tri k _ ((row 0).trans r0) ((row 1).trans r1),
      Geo.act_mul _ _ Geo.base_upper, Geo.act_mul _ _ Geo.base_upper, fx, Geo.section_act m hs] at y
    exact y
  · rw [z _ p m, z _ _ (mt (g.off _ p).1 m), mul_zero]
end Op

open Op in
theorem s_operators (b : St_basic) (g : St_geometry) (c : St_cosets) : St_operators := fun F _ _ => by
  refine ⟨linear, fun 𝔫 χ k η f φ C inv o cen A z => ⟨fun v x off => ⟨?_, fun a ne s => ?_⟩, fun w e t _ => sign (b F 2 two_pos) (g F k) inv A z⟩⟩
  · obtain ⟨α, β, rfl, p, e⟩ := GeneralLinearForms.Examples₂.exists_two x (χ v.asIdeal)
    obtain ⟨ϖ, u⟩ := exists_unif v
    have I {ϖ} (u : Unif v ϖ) := eigen_iff (b F 2 two_pos) (g F k) (c F) C inv o cen A z off u (α + β)
    rw [show two (α + β) (χ v.asIdeal) = {α, β} from e, GeneralLinearForms.Examples₂.s_cos F v φ α β, p]
    exact ⟨fun h => ⟨spherical (A.1 v) off, fun ϖ u y => ⟨(I u).1 h y, central C cen off u y⟩⟩, fun h => (I u).2 fun y => (h.2 ϖ u y).1⟩
  · obtain ⟨α, β, rfl⟩ := Multiset.card_eq_two.1 s.1
    obtain ⟨ϖ, u⟩ := exists_unif v
    obtain ⟨y, hy⟩ := Function.ne_iff.1 ne
    exact (((GeneralLinearForms.Examples₂.s_two _ _).2 α β).2 ⟨(Multiset.sum_pair α β).symm,
      mul_right_cancel₀ hy ((((GeneralLinearForms.Examples₂.s_cos F v φ α β).1 s).2 ϖ u y).2.symm.trans (central C cen off u y))⟩).symm

end MainClauses.ArithmeticGeometry.Congruence
