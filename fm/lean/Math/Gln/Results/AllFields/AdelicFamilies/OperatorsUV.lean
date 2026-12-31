import Gln.Results.AllFields.ClassicalForms.Steps
import Gln.Results.AllFields.AdelicFamilies.Values
import Gln.Results.AllFields.MaassForms.HyperbolicAction

set_option autoImplicit false

open NumberField IsDedekindDomain Filter Matrix
open Matrix.GeneralLinearGroup (upperRightHom)
open scoped Classical nonZeroDivisors

noncomputable section
attribute [-instance] AutomorphicRepresentationsGL.instFintypeRP AutomorphicRepresentationsGL.instFintypeCP
namespace MainClauses.ArithmeticGeometry.Congruence.Op
open RamanujanSelberg (G Pl Ad blockScalarDiagonal finitePlaceEmbedding KO Unif q Sat)
open AutomorphicRepresentation (Rep InfiniteAdeleSpace FiniteAdeleRingOf jArch finiteAdelicInclusion rt)
open FlathDecomposition (RealPlace realPlaceEmbedding₂)
open GeneralLinearForms.MainStatements₂ (HasLevel)
open GeneralLinearForms.MainStatements₂.Classical2 (two)
open GeneralLinearForms.Examples₂ (opU opV)
open Fam

variable {F : Type} [Field F] [NumberField F]

section
variable {A B : Type} [CommRing A] [CommRing B]
theorem upper_val (x : A) : (upperRightHom x).val = !![1, x; 0, 1] := rfl
theorem upper_map (f : A →+* B) (x : A) : GeneralLinearGroup.map f (upperRightHom x) = upperRightHom (f x) := Units.ext (by
  show (upperRightHom x).val.map f = _
  rw [upper_val, upper_val]
  ext i j; fin_cases i <;> fin_cases j <;> simp)
theorem upper_diagonal_mul_upper_diagonal (x y : A) (s t : Aˣ) : upperRightHom x * (blockScalarDiagonal 1 s * (upperRightHom y * blockScalarDiagonal 1 t)) = upperRightHom (x + s.val * y) * blockScalarDiagonal 1 (s * t) := Units.ext (by
  simp only [Units.val_mul, upper_val, diagonal_one_val, mul_fin_two]
  ext i j; fin_cases i <;> fin_cases j <;> simp [add_comm])
theorem diagonalGL_one_eq_diagonal_mul (t : Aˣ) : RankTwoForms.Statement.diagonalGL 1 t = blockScalarDiagonal 1 t⁻¹ * blockScalarDiagonal 2 t := Units.ext (by
  rw [Units.val_mul, diagonal_one_val, diagonal_two_val, mul_fin_two]
  ext i j; fin_cases i <;> fin_cases j <;> simp [RankTwoForms.Statement.diagonalGL])
end

theorem adelicLevel_upper {𝔫 𝔞 : Ideals F} (h : Integral 𝔫) {x : FiniteAdeleRingOf F} (hx : MemIdealClosure 𝔞 x) : AdelicLinks 𝔫 1 𝔞 𝔞 (upperRightHom x) := by
  have d : GeneralLinearGroup.det (upperRightHom x) = 1 := Units.ext (by rw [GeneralLinearGroup.val_det_apply, upper_val, det_fin_two_of]; simp)
  refine ⟨h, .one, MemIdealClosure.one.cast, hx.cast, MemIdealClosure.zero, MemIdealClosure.one, MemIdealClosure.zero.of_eq (sub_self _).symm, ?_⟩
  rw [d]; ideal_eq

theorem jFin_eq (b : Basic F 2) (v : Pl F) (x : GL (Fin 2) (v.adicCompletion F)) : finitePlaceEmbedding v x = finiteAdelicInclusion (fin (finitePlaceEmbedding v x)) := by
  have e := split b (finitePlaceEmbedding v x)
  rw [b.parts.2.2.2.1, map_one, one_mul] at e
  exact e.symm
theorem jFin_one (b : Basic F 2) (v : Pl F) (u : (v.adicCompletion F)ˣ) : (finitePlaceEmbedding v (blockScalarDiagonal 1 u) : G F 2) = finiteAdelicInclusion (blockScalarDiagonal 1 (loc v u)) := by
  have e : finitePlaceEmbedding v (blockScalarDiagonal 1 u) = (blockScalarDiagonal 1 (zf (loc v u)) : G F 2) := by
    rw [GeneralLinearForms.Examples₂.RankTwoSatakeParameters.dia_one_eq_diagonalGL, GeneralLinearForms.Examples₂.RankTwoSatakeParameters.dia_one_eq_diagonalGL, Eigen.Level.j_diag, map_one]; rfl
  rw [jFin_eq b, e, fin, generalLinearGroup_map_diagonalUnit]; rfl
theorem jFin_upper (b : Basic F 2) (v : Pl F) (x : v.adicCompletion F) : finitePlaceEmbedding v (upperRightHom x) = finiteAdelicInclusion (upperRightHom (sn (RankTwoForms.Statement.adeleAt v x))) := by
  rw [jFin_eq b, Eigen.Level.j_upper, fin, upper_map]

abbrev Quo (𝔞 : Ideals F) (v : Pl F) : Type := 𝔞.val.coeToSubmodule ⧸ (𝔞 * prime v).val.coeToSubmodule.submoduleOf 𝔞.val.coeToSubmodule

theorem in_int (x : 𝓞 F) : MemIdealClosure 1 (ι (x : F)) := mem_iff.1 ((FractionalIdeal.mem_one_iff _).2 ⟨x, rfl⟩)
theorem prime_integral (v : Pl F) : Integral (prime v) := integral_of rfl
theorem in_single (v : Pl F) (x : 𝓞 F) : MemIdealClosure (prime v) (sn (RankTwoForms.Statement.adeleAt v (algebraMap (𝓞 F) _ x)) - ι (x : F)) := fun w => by
  show Valued.v (Eigen.Level.pr w (RankTwoForms.Statement.adeleAt v _) - at' w (ι (x : F))) ≤ _
  by_cases e : w = v
  · subst e
    rw [Eigen.Level.proj_adeleAt_self, show at' w (ι (x : F)) = algebraMap (𝓞 F) _ x from rfl, sub_self, map_zero]
    exact zero_le
  · rw [Eigen.Level.proj_adeleAt_of_ne e, zero_sub, Valuation.map_neg, show ct w (prime v) = 0 from FractionalIdeal.count_maximal_coprime F w (Ne.symm e), neg_zero, WithZero.exp_zero]
    exact in_one.1 (in_int x) w

theorem exists_bijection (v : Pl F) (t : (FiniteAdeleRingOf F)ˣ) : ∃ e : 𝓞 F ⧸ v.asIdeal → Quo (idealOfIdele t) v, e.Bijective ∧
    ∀ c, MemIdealClosure (idealOfIdele t * prime v) (ι (e c).out.1 + t.val * ι (c.out : F)) := by
  have inv : MemIdealClosure (idealOfIdele t)⁻¹ t⁻¹.val := (MemIdealClosure.self _).cast
  have h1 (c c' : 𝓞 F) : Ideal.Quotient.mk v.asIdeal c = Ideal.Quotient.mk _ c' ↔ MemIdealClosure (idealOfIdele t * prime v) (t.val * ι (c : F) - t.val * ι (c' : F)) := by
    have e : c - c' ∈ v.asIdeal ↔ ((c - c' : 𝓞 F) : F) ∈ (prime v).val :=
      ⟨FractionalIdeal.mem_coeIdeal_of_mem _, fun h => by
        obtain ⟨x, m, e⟩ := (FractionalIdeal.mem_coeIdeal _).1 h
        exact RingOfIntegers.coe_injective e ▸ m⟩
    rw [Ideal.Quotient.eq, e, mem_iff, ← mul_sub, ← map_sub]
    exact ⟨fun h => (MemIdealClosure.self t).mul h, fun h => (inv.mul h).cast.of_eq (Units.inv_mul_cancel_left t _)⟩
  have h2 (β β' : (idealOfIdele t).val.coeToSubmodule) : (Submodule.Quotient.mk β : Quo (idealOfIdele t) v) = Submodule.Quotient.mk β' ↔ MemIdealClosure (idealOfIdele t * prime v) (ι β.1 - ι β'.1) := by
    rw [Submodule.Quotient.eq, ← map_sub, ← mem_iff]; rfl
  have ex (c : 𝓞 F ⧸ v.asIdeal) : ∃ β : Quo (idealOfIdele t) v, MemIdealClosure (idealOfIdele t * prime v) (ι β.out.1 + t.val * ι (c.out : F)) := by
    obtain ⟨m, hm⟩ := approx (idealOfIdele t * prime v) (-(t.val * ι (c.out : F)))
    have i : MemIdealClosure (idealOfIdele t) (ι m.val) := ((MemIdealClosure.drop (prime_integral v) hm.cast).sub ((MemIdealClosure.self t).mul (in_int c.out)).cast).of_eq (by ring)
    exact ⟨Submodule.Quotient.mk ⟨m.val, mem_iff.2 i⟩, (((h2 _ ⟨m.val, mem_iff.2 i⟩).1 (Quotient.out_eq _)).add hm).of_eq (by ring)⟩
  choose e he using ex
  refine ⟨e, ⟨fun c c' x => ?_, fun β => ?_⟩, he⟩
  · have p := he c
    rw [x] at p
    exact (Quotient.out_eq c).symm.trans (((h1 _ _).2 ((p.sub (he c')).of_eq (by ring))).trans (Quotient.out_eq c'))
  · obtain ⟨m, hm⟩ := approx (prime v) (-(t⁻¹.val * ι β.out.1))
    have i : MemIdealClosure 1 (ι m.val) := ((hm.int (prime_integral v)).sub (inv.mul (mem_iff.1 β.out.2)).cast).of_eq (by ring)
    obtain ⟨c, hc⟩ := (FractionalIdeal.mem_one_iff _).1 (mem_iff.2 i)
    refine ⟨Ideal.Quotient.mk _ c, (Quotient.out_eq _).symm.trans (((h2 _ _).2 ?_).trans (Quotient.out_eq β))⟩
    refine (((he (Ideal.Quotient.mk _ c)).sub ((h1 _ c).1 (Quotient.out_eq _))).sub ((MemIdealClosure.self t).mul hm)).of_eq ?_
    rw [show (c : F) = m.val from hc]
    linear_combination -ι β.out.1 * t.mul_inv
theorem finite_residue (v : Pl F) : Finite (𝓞 F ⧸ v.asIdeal) := v.asIdeal.finiteQuotientOfFreeOfNeBot v.ne_bot
theorem finite_quo (𝔞 : Ideals F) (v : Pl F) : Finite (Quo 𝔞 v) := by
  obtain ⟨t, rfl⟩ := fractionalIdeal_surj 𝔞
  obtain ⟨e, h, -⟩ := exists_bijection v t
  have := finite_residue v
  exact Finite.of_surjective e h.2

theorem linear (χ : Ideal (𝓞 F) →* ℂ) (v : Pl F) : IsLinearMap ℂ fun f => hecke χ f v := by
  refine ⟨fun f f' => ?_, fun c f => ?_⟩ <;> funext 𝔞 p <;> have := finite_quo 𝔞 v <;> have := Fintype.ofFinite (Quo 𝔞 v)
  · simp only [hecke, Pi.add_apply, finsum_eq_sum_of_fintype, Finset.sum_add_distrib]
    ring
  · simp only [hecke, Pi.smul_apply, smul_eq_mul, finsum_eq_sum_of_fintype, ← Finset.mul_sum]
    ring

theorem root_ne (v : Pl F) : (√(q v) : ℂ) ≠ 0 :=
  Complex.ofReal_ne_zero.2 (Real.sqrt_pos.2 (Nat.cast_pos.2 (Nat.pos_of_ne_zero fun z => v.ne_bot (Ideal.absNorm_eq_zero_iff.1 z)))).ne'

variable {𝔫 : Ideal (𝓞 F)} {χ : Ideal (𝓞 F) →* ℂ} {k : RealPlace F → ℤ} {f : Ideals F → Pt F → ℂ} {φ : G F 2 → ℂ} {η : (Ad F)ˣ →* ℂ}
  {v : Pl F} {ϖ : (v.adicCompletion F)ˣ}

theorem lift_upper (u : Pt F → ℂ) (x : InfiniteAdeleSpace F) (h) : Positive (upperRightHom x) ∧ lift k u (upperRightHom x * h) = lift k (fun p => u (p + (x, 0))) h := by
  have pos : Positive (upperRightHom x) := Geo.pos_of_det (by rw [upper_val, det_fin_two_of]; simp)
  refine ⟨pos, ?_⟩
  rw [← Geo.lift_left k u pos]
  congr 1
  funext p
  rw [Geo.slash_tri k u rfl rfl, Geo.act_tri rfl rfl]
  congr 1
  refine Prod.ext (congrArg (· + x) (one_mul p.1)) (funext fun w => ?_)
  show ‖Geo.ev w 1‖ * p.2 w = p.2 w + 0
  rw [map_one, norm_one, one_mul, add_zero]

theorem read_U (b : Basic F 2) (ne : 𝔫 ≠ ⊥) (inv : Invariant φ) (o : OpenLevel φ) (A : Adelises 𝔫 k f φ) (u : Unif v ϖ) (χ : Ideal (𝓞 F) →* ℂ) (t : (FiniteAdeleRingOf F)ˣ) {h} (pos : Positive h) :
    opU v ϖ φ (jArch h * finiteAdelicInclusion (blockScalarDiagonal 1 t)) + χ v.asIdeal * lift k (f (idealOfIdele t / prime v)) h = √(q v) * lift k (hecke χ f v (idealOfIdele t)) h := by
  obtain ⟨N, hN⟩ := exists_ideal ne
  obtain ⟨e, bij, he⟩ := exists_bijection v t
  have := finite_quo (idealOfIdele t) v
  have := Fintype.ofFinite (Quo (idealOfIdele t) v)
  have i : idealOfIdele (t * loc v ϖ) = idealOfIdele t * prime v := by rw [map_mul, fractionalIdeal_loc u]
  have term (c : 𝓞 F ⧸ v.asIdeal) : φ (jArch h * finiteAdelicInclusion (blockScalarDiagonal 1 t) * finitePlaceEmbedding v (upperRightHom (algebraMap (𝓞 F) _ c.out) * RankTwoForms.Statement.diagonalGL ϖ 1)) =
      lift k (fun p => f (idealOfIdele t * prime v) (p + (mixedEmbedding F (e c).out.1, 0))) h := by
    obtain ⟨p, l⟩ := lift_upper (k := k) (f (idealOfIdele t * prime v)) (mixedEmbedding F (e c).out.1) h
    have D := AdelicLinks.diag (𝔞 := idealOfIdele t * prime v) (𝔟 := 1) (integral_of hN) _ (i.trans (div_one _).symm)
    have κ : AdelicLinks N 1 1 1 _ := (D.inv_one.mul ((adelicLevel_upper (integral_of hN) (((he c).add ((MemIdealClosure.self t).mul (in_single v c.out))).of_eq
      (y := ι (e c).out.1 + t.val * sn (RankTwoForms.Statement.adeleAt v (algebraMap (𝓞 F) _ c.out))) (by ring))).mul D)).cast
    rw [← l, ← A.2 _ _ (fractionalIdeal_iff.1 i) _ (pos_of p pos), ← (fixed_iff b hN φ).2 ⟨o, A.1⟩ _ κ (jArch (_ * h) * _), mul_assoc (jArch (_ * h)), ← map_mul, mul_inv_cancel_left,
      ← upper_diagonal_mul_upper_diagonal, ← upper_map ι, ← upper_map (mixedEmbedding F), ← GeneralLinearForms.Examples₂.RankTwoSatakeParameters.dia_one_eq_diagonalGL, map_mul (finitePlaceEmbedding v), jFin_one b, jFin_upper b, mul_assoc, ← map_mul, ← map_mul]
    exact (inv _ _).symm.trans (congrArg φ (rat_mul b _ _ _))
  rw [GeneralLinearForms.Examples₂.RankTwoSatakeParameters.heckeOperatorU_eq_finsum, finsum_congr term, finsum_comp (g := fun β : Quo (idealOfIdele t) v => lift k (fun p => f (idealOfIdele t * prime v) (p + (mixedEmbedding F β.out.1, 0))) h) e bij]
  simp only [lift, ite_eq_left pos, Geo.slash_eq, hecke, finsum_eq_sum_of_fintype, ← Finset.mul_sum]
  field_simp [root_ne v]

theorem central (C : Character 𝔫 χ η) (cen : HasCharacter η φ) (off : ¬v.asIdeal ∣ 𝔫) (u : Unif v ϖ) (g) : φ (g * finitePlaceEmbedding v (blockScalarDiagonal 2 ϖ)) = χ v.asIdeal * φ g := by
  rw [jFin_scalarDiagonal, ← scalarDiagonal_mul_comm_two, cen, ← det_jFin, (C.2.2 v).2 off ϖ u]
theorem read_V (b : Basic F 2) (C : Character 𝔫 χ η) (cen : HasCharacter η φ) (A : Adelises 𝔫 k f φ) (off : ¬v.asIdeal ∣ 𝔫) (u : Unif v ϖ) (t : (FiniteAdeleRingOf F)ˣ) {h} (pos : Positive h) :
    opV v ϖ φ (jArch h * finiteAdelicInclusion (blockScalarDiagonal 1 t)) = χ v.asIdeal * lift k (f (idealOfIdele t / prime v)) h := by
  rw [opV, diagonalGL_one_eq_diagonal_mul, map_mul, ← mul_assoc, central C cen off u, jFin_one b, mul_assoc, ← map_mul, ← diagonalUnit_mul₇,
    A.2 (idealOfIdele t / prime v) _ (fractionalIdeal_iff.1 (by rw [map_mul, map_inv, map_inv, fractionalIdeal_loc u, div_eq_mul_inv])) h pos]

theorem hecke_of (g : Geometry F k) (A : Adelises 𝔫 k f φ) (z : ∀ 𝔞, ∀ p ∉ upper, f 𝔞 p = 0) {c : ℂ}
    (H : ∀ t h, Positive h → √(q v) * lift k (hecke χ f v (idealOfIdele t)) h = √(q v) * c * φ (jArch h * finiteAdelicInclusion (blockScalarDiagonal 1 t))) : hecke χ f v = c • f := by
  funext 𝔞 p
  show _ = c * f 𝔞 p
  by_cases m : p ∈ upper
  · obtain ⟨t, rfl⟩ := fractionalIdeal_surj 𝔞
    obtain ⟨⟨s, hs⟩, l⟩ := g.sections p m
    have := H t s (l s hs).1
    rw [A.2 _ t (fractionalIdeal_iff.1 rfl) s (l s hs).1, section_value g _ m hs, section_value g _ m hs, mul_assoc] at this
    exact mul_left_cancel₀ (root_ne v) this
  · have y (𝔟) (x : InfiniteAdeleSpace F) : f 𝔟 (p + (x, 0)) = 0 := z _ _ fun n => m fun w => (n w).trans_eq (add_zero _)
    simp only [hecke, y, z _ p m, finsum_zero, mul_zero, add_zero, zero_div]

end MainClauses.ArithmeticGeometry.Congruence.Op
