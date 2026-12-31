import Gln.Results.AllFields.AdelicFamilies.AdelicLift

set_option autoImplicit false

open NumberField IsDedekindDomain Filter Matrix Topology
open scoped Classical nonZeroDivisors

noncomputable section
attribute [-instance] AutomorphicRepresentationsGL.instFintypeRP AutomorphicRepresentationsGL.instFintypeCP
namespace MainClauses.ArithmeticGeometry.Congruence.Fam
open RamanujanSelberg (G Pl Ad blockScalarDiagonal finitePlaceEmbedding KO Unif)
open AutomorphicRepresentation (InfiniteAdeleSpace FiniteAdeleRingOf jArch finiteAdelicInclusion rt)

variable {F : Type} [Field F] [NumberField F]

open GeneralLinearForms.MainStatements₂.Spectrum (infPart IsUnitary)
open FlathDecomposition (RealPlace ComplexPlace realPlaceEmbedding₂ complexPlaceAdelicEmbedding)

variable {𝔫 : Ideals F} {I : Ideal (𝓞 F)} {χ : Ideal (𝓞 F) →* ℂ} {k : RealPlace F → ℤ}

theorem exists_factor (b : Basic F 2) (g : Geometry F k) (d : St_dihedral) (hn : 𝔫.val = I) (χ : Ideal (𝓞 F) →* ℂ) (z : (Ad F)ˣ) :
    ∃ e : ℂ, ∀ f φ, Values 𝔫 k f (fun 𝔠 => χ (num 𝔠)) φ → ∀ x, φ (blockScalarDiagonal 2 z * x) = e * φ x := by
  obtain ⟨m, hm⟩ := approx (𝔫 / idealOfIdele (Units.map sn.toMonoidHom z)) (Units.map sn.toMonoidHom z)⁻¹.val
  have c : MemIdealClosure 𝔫 ((Units.map sn.toMonoidHom (Units.map (algebraMap F (Ad F)).toMonoidHom m * z)).val - 1) :=
    ((hm.mul (MemIdealClosure.self (Units.map sn.toMonoidHom z))).cast (div_mul_cancel _ _)).of_eq (by rw [sub_mul, Units.inv_mul]; rfl)
  exact ⟨_, fun f φ V x => by rw [← V.inv b d hn (blockScalarDiagonal 2 m), generalLinearGroup_map_diagonalUnit, ← mul_assoc, ← diagonalUnit_mul₇, V.centre_inf b d hn g, V.centre_fin b d hn c, ← mul_assoc]⟩

theorem norm_eq_one (hn : 𝔫.val = I) (ξ : (FiniteAdeleRingOf F)ˣ →* ℂ) (h₁ : ∀ x, ‖ξ (ιu x)‖ = 1) (h₂ : ∀ u, idealOfIdele u = 1 → MemIdealClosure 𝔫 (u.val - 1) → ξ u = 1) (c) : ‖ξ c‖ = 1 := by
  have unit (u) (hu : idealOfIdele u = 1) : ‖ξ u‖ = 1 := by
    have p (n : ℕ) : idealOfIdele (u ^ n) = 1 := by rw [map_pow, hu, one_pow]
    have (n : ℕ) : ∃ a : 𝓞 F, MemIdealClosure 𝔫 (ι (algebraMap (𝓞 F) F a) - (u ^ n).val) := by
      obtain ⟨m, hm⟩ := approx 𝔫 (u ^ n).val
      have : MemIdealClosure 1 (ι m.val) := ((hm.int (integral_of hn)).add ((MemIdealClosure.self _).cast (p n))).of_eq (sub_add_cancel _ _)
      obtain ⟨a, e⟩ := (FractionalIdeal.mem_one_iff _).1 (mem_iff.2 this)
      exact ⟨a, e.symm ▸ hm⟩
    choose a ha using this
    have := Ideal.finiteQuotientOfFreeOfNeBot I (FractionalIdeal.coeIdeal_ne_zero.1 (hn ▸ 𝔫.ne_zero))
    obtain ⟨i, j, ne, e⟩ := Finite.exists_ne_map_eq_of_infinite fun n => Ideal.Quotient.mk I (a n)
    have r : MemIdealClosure 𝔫 (ι (algebraMap (𝓞 F) F (a i - a j))) := mem_iff.1 (hn ▸ FractionalIdeal.mem_coeIdeal_of_mem _ (Ideal.Quotient.eq.1 e))
    have s : MemIdealClosure 𝔫 ((u ^ i).val - (u ^ j).val) := ((r.sub (ha i)).add (ha j)).of_eq (by rw [map_sub, map_sub]; ring)
    have t := h₂ (u ^ i * (u ^ j)⁻¹) (by rw [map_mul, map_inv, p, p, mul_inv_cancel])
      (((s.mul (MemIdealClosure.self (u ^ j)⁻¹)).cast (by rw [map_inv, p, inv_one, mul_one])).of_eq (by rw [sub_mul, Units.mul_inv, Units.val_mul]))
    have q : ‖ξ u‖ ^ i = ‖ξ u‖ ^ j := by rw [← norm_pow, ← norm_pow, ← map_pow, ← map_pow, ← inv_mul_cancel_right (u ^ i) (u ^ j), map_mul, t, one_mul]
    by_contra n
    exact ne (pow_right_injective₀ (norm_pos_iff.2 ((Group.isUnit u).map ξ).ne_zero) n q)
  have h : ClassGroup.mk F (idealOfIdele (c ^ Fintype.card (ClassGroup (𝓞 F)))) = 1 := by rw [map_pow, map_pow, pow_card_eq_one]
  obtain ⟨x, e⟩ := (FractionalIdeal.isPrincipal_iff _).1 (ClassGroup.mk_eq_one_iff.1 h)
  have x0 : x ≠ 0 := FractionalIdeal.spanSingleton_ne_zero_iff.1 (e ▸ Units.ne_zero _)
  have := unit (c ^ Fintype.card (ClassGroup (𝓞 F)) * (ιu (Units.mk0 x x0))⁻¹) (by
    rw [map_mul, map_inv, fractionalIdeal_principal, toPrincipalIdeal_eq_iff.2 e.symm, mul_inv_cancel])
  rw [← map_inv, map_mul, norm_mul, h₁, mul_one, map_pow, norm_pow] at this
  exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) Fintype.card_ne_zero).1 this

theorem norm_sign (k : RealPlace F → ℤ) (z : (Ad F)ˣ) : ‖∏ w, (SignType.sign ((fs z.val).1 w) : ℂ) ^ k w‖ = 1 := by
  rw [norm_prod]
  refine Finset.prod_eq_one fun w _ => ?_
  have : (fs z.val).1 w ≠ 0 := left_ne_zero_of_mul_eq_one (b := (fs z⁻¹.val).1 w) (by
    show (fs z.val * fs z⁻¹.val).1 w = 1
    rw [← map_mul, Units.mul_inv, map_one]; rfl)
  rcases this.lt_or_gt with h | h
  · simp [sign_neg h]
  · simp [sign_pos h]

end MainClauses.ArithmeticGeometry.Congruence.Fam

namespace MainClauses.ArithmeticGeometry.Congruence
open Fam
open RamanujanSelberg (G Ad blockScalarDiagonal)

theorem adelisation_of_steps (b : St_basic) (s : St_slices) (g : St_geometry) (r : St_group) (d : St_dihedral) (_c : St_cosets) : AdelisationStatement := fun F _ _ I χ k μ f₀ L₀ ne => by
  have b := b F 2 two_pos
  have s := s F 2 two_pos
  have g := g F k
  obtain ⟨𝔫, hn⟩ := exists_ideal L₀.level.1
  choose e he using exists_factor b g d hn χ
  obtain ⟨φ, V⟩ := exists_values b g d hn L₀
  obtain ⟨x, hx⟩ : ∃ x, φ x ≠ 0 := by
    by_contra! z
    refine ne (funext fun 𝔞 => funext fun p => ?_)
    by_cases hp : p ∈ upper
    · obtain ⟨t, ht⟩ := fractionalIdeal_surj 𝔞
      obtain ⟨y, hy⟩ := (g.sections p hp).1
      rw [← section_value g (f₀ 𝔞) hp hy, ← (V.adelises b d hn).2 𝔞 t (fractionalIdeal_iff.1 ht) y ((g.sections p hp).2 y hy).1, z]; rfl
    · exact (L₀.maass 𝔞).zero p hp
  have val {z} {c : ℂ} (h : φ (blockScalarDiagonal 2 z * x) = c * φ x) : e z = c := mul_right_cancel₀ hx ((he z _ _ V x).symm.trans h)
  let η : (Ad F)ˣ →* ℂ :=
    { toFun := e
      map_one' := val (by rw [diagonalUnit_one₆, one_mul, one_mul])
      map_mul' := fun z w => val (by rw [diagonalUnit_mul₇, mul_assoc, he z _ _ V, he w _ _ V, mul_assoc]) }
  have rat (m : Fˣ) : e (Units.map (algebraMap F (Ad F)).toMonoidHom m) = 1 := val (by rw [← generalLinearGroup_map_diagonalUnit, V.inv b d hn, one_mul])
  have part (z) : ‖e z‖ = ‖e (zf (Units.map sn.toMonoidHom z))‖ := by
    rw [val (by rw [V.centre_inf b d hn g z, he _ _ _ V, ← mul_assoc]), norm_mul, norm_sign, one_mul]
  refine ⟨η, ⟨⟨?_, fun z => (part z).trans (norm_eq_one hn (η.comp zf) (fun m => ?_) (fun u hu h => ?_) _), rat⟩, L₀.level.1,
    fun v => ⟨L₀.level.2 v, fun hv ϖ hϖ => ?_⟩⟩, fun f L => ?_⟩
  · have a := (b.smooth φ).1.1 (V.aut b d hn s g r L₀).1.finite
    have hs : Continuous (GeneralLinearGroup.scalar (Fin 2) : (Ad F)ˣ → G F 2) :=
      Continuous.units_map _ (show Continuous fun x : Ad F => Matrix.diagonal fun _ : Fin 2 => x from (continuous_pi fun _ => continuous_id).matrix_diagonal)
    have c : Continuous fun z : (Ad F)ˣ => φ (GeneralLinearGroup.scalar (Fin 2) z * x) := ((b.smooth φ).2.2.1 a.1 a.2.1).comp (hs.mul continuous_const)
    exact Eigen.Level.continuous_factor c hx fun z => by rw [RamanujanSelberg.HeckeSumCosetOrbit.scal_eq]; exact he z _ _ V x
  · exact (part (Units.map (algebraMap F (Ad F)).toMonoidHom m)).symm.trans (by rw [rat, norm_one])
  · exact val (by rw [V.centre_fin b d hn h, hu, Fam.num_one, map_one])
  · rw [det_jFin]
    exact val (by rw [V.centre_fin b d hn (loc_one hn hv hϖ), fractionalIdeal_loc hϖ, num_eq (𝔠 := prime v) rfl])
  · obtain ⟨ψ, W⟩ := exists_values b g d hn L
    exact ⟨ψ, (W.aut b d hn s g r L).1, fun z => he z f ψ W, W.adelises b d hn, (W.aut b d hn s g r L).2⟩

end MainClauses.ArithmeticGeometry.Congruence
