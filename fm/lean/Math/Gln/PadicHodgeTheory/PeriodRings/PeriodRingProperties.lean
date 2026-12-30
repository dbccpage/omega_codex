import Gln.PadicHodgeTheory.PeriodRings.InertiaInvariants
import Gln.PadicHodgeTheory.PeriodRings.PositiveSlopeSplitting
import Gln.PadicHodgeTheory.PeriodRings.LatticeSplitting

open WittVector
noncomputable section
namespace PeriodRingTheory

variable (p : ℕ) [Fact p.Prime] (O K : Type) [CommRing O] [IsDomain O]
  [IsDiscreteValuationRing O] [IsAdicComplete (IsLocalRing.maximalIdeal O) O]
  [Field K] [CharZero K] [Algebra O K] [IsFractionRing O K]
  [CharP (IsLocalRing.ResidueField O) p] [PerfectField (IsLocalRing.ResidueField O)]

local notation "𝒪" => AlgClosureIntegers O K
local notation "𝐂" => CompletedAlgebraicClosure O K
local notation "B" => BB p (AlgClosureIntegers O K) (CompletedAlgebraicClosure O K)

theorem exists_pFlat₂ : ∃ (ϖ : PreTilt 𝒪 p) (u : DeRhamPeriodRingPlus₂ p 𝒪), sharp p 𝒪 𝐂 ϖ = p ∧
    IsLog p 𝒪 (qp p 𝒪 (p : ℚ_[p])⁻¹ * iota p 𝒪 (teichmuller p ϖ)) u := by
  obtain ⟨u, ϖ, h⟩ := exists_isLogTeichmullerDivP (p := p) (R := 𝒪) 𝐂
  exact ⟨ϖ, u, sharp_eq_of_isLog 𝐂 h, h⟩

def pFlat₂ : PreTilt 𝒪 p := (exists_pFlat₂ p O K).choose

theorem sharp_pFlat₂ : sharp p 𝒪 𝐂 (pFlat₂ p O K) = p := (exists_pFlat₂ p O K).choose_spec.choose_spec.1

variable {p O K}

theorem pflat_ne_zero : pFlat₂ p O K ≠ 0 := fun h =>
  (norm_p_pos p 𝐂).ne' (by rw [← sharp_pFlat₂ p O K, h, sharp_zero, norm_zero])

theorem smul_sharp_pFlat₂ (g : GalK K) :
    g • sharp p 𝒪 𝐂 (pFlat₂ p O K) = sharp p 𝒪 𝐂 (pFlat₂ p O K) := by
  rw [sharp_pFlat₂, smul_p]

theorem sharp_kummerCocycle_pflat (g : GalK K) : sharp p 𝒪 𝐂 (kummerCocycle₄ (pFlat₂ p O K) g) = 1 :=
  sharp_kummerCocycle_eq_one_of_smul_eq pflat_ne_zero (smul_sharp_pFlat₂ g)

theorem toDeRham_log_kummerCocycle_pflat (g : GalK K) {u : DeRhamPeriodRingPlus₂ p 𝒪}
    (hu : IsLog p 𝒪 (qp p 𝒪 (p : ℚ_[p])⁻¹ * iota p 𝒪 (teichmuller p (pFlat₂ p O K))) u) :
    jB p 𝒪 𝐂 (lg p 𝒪 𝐂 (kummerCocycle₄ (pFlat₂ p O K) g)) = deRhamPlusAction p 𝒪 g u - u := by
  refine eq_sub_of_add_eq (((isLog_teichmullerLog (sharp_kummerCocycle_pflat g)).mul 𝐂 hu).unique ?_)
  convert hu.act 𝐂 g using 1
  rw [map_mul, deRhamPlusAction_padic, deRhamPlusAction_teichmuller, mul_left_comm, ← map_mul, ← map_mul]
  exact congrArg (fun x => _ * iota p 𝒪 (teichmuller p x))
    (exists_smul_eq_mul_tilt (pFlat₂ p O K) g).choose_spec.symm

variable (p O K)

def per : Per p (GalK K) B (DeRhamPeriodRingPlus₂ p 𝒪) where
  φ := fr
  a :=
    { toFun := MulSemiringAction.toRingHom (GalK K) B
      map_one' := RingHom.ext (one_smul _)
      map_mul' g h := RingHom.ext fun x => mul_smul g h x }
  b :=
    { toFun g := (deRhamPlusAction p 𝒪 g : _ →+* _)
      map_one' := by rw [map_one]; rfl
      map_mul' g h := by rw [map_mul]; rfl }
  j := jB p 𝒪 𝐂
  τ g := lg p 𝒪 𝐂 (kummerCocycle₄ (pFlat₂ p O K) g)
  u := (exists_pFlat₂ p O K).choose_spec.choose
  φ_a := fr_smul
  j_a := toDeRham_smul₂
  φ_τ g := eig_one.1 (eigenvector_teichmullerLog (norm_sharp_sub_one (sharp_kummerCocycle_pflat g)))
  j_τ g := toDeRham_log_kummerCocycle_pflat g (exists_pFlat₂ p O K).choose_spec.choose_spec.2
  τ_mul g g' := log_kummerCocycle_mul pflat_ne_zero (smul_sharp_pFlat₂ g) (smul_sharp_pFlat₂ g')
  cont_a := continuous_galois_smul_tiltCompletion
  cont_τ := continuousOn_univ.1 ((continuousOn_log_kummerCocycle pflat_ne_zero).mono fun g _ =>
    smul_sharp_pFlat₂ g)

def plus : Plus p O K B where
  toPer := per p O K
  ι := ιb p 𝒪 𝐂
  q := padicToTiltCompletion p 𝒪 𝐂
  t := tB p 𝒪 𝐂
  b_eq _ _ := rfl
  isU := ⟨_, (exists_pFlat₂ p O K).choose_spec.choose_spec.2⟩
  isT := cyclotomicPeriod_spec.2.2
  fil_eq := cyclotomicPeriod_spec.1
  φ_t := eig_one.1 cyclotomicPeriod_spec.2.1
  j_ι := toDeRham_apply_Ainf
  φ_ι := fr_ιB
  a_ι := smul_ιb
  q_coe x := toDeRham_injective₂ (((exists_padicToTiltCompletion p 𝒪 𝐂).choose_spec.2.1 x).trans
    ((qp_coe_eq_zp x).trans (toDeRham_apply_Ainf _).symm))
  cont_q := (exists_padicToTiltCompletion p 𝒪 𝐂).choose_spec.1
  j_mem := toDeRham_frobenius_mem_Bcris
  dvd _ _ _ N _ hh hx := tB_pow_dvd_of_eigenvector hh N (eig_iff.2 hx)
  cont_div := isInducing_cyclotomicPeriod_mul
  neg _ _ _ x _ := eq_zero_of_lt (R := 𝒪) (C := 𝐂) (x := x)
  zero h _ hh := exists_pow_mul_eq_of_frobenius_fixed hh
  zero_nhds h k hh := eventually_eq_pow_mul_of_frobenius_fixed hh k

theorem plus_split (d : ℕ) (M : Matrix (Fin d) (Fin d) (DeRhamPeriodRingPlus₂ p 𝒪)) (hM : M.det ≠ 0) :
    ∃ h s E, (plus p O K).IsEigen M h s E := by
  obtain ⟨N, u, hu⟩ : ∃ N, Associated M.det (jB p 𝒪 𝐂 (tB p 𝒪 𝐂) ^ N) := by
    obtain ⟨ξ, hξ, -, h⟩ := exists_uniformizer_deRhamPlus p 𝒪 𝐂
    obtain ⟨N, hN⟩ := h _ hM
    refine ⟨N, hN.symm.trans (Associated.pow_pow (Ideal.span_singleton_eq_span_singleton.1 ?_))⟩
    rw [← cyclotomicPeriod_spec.1, fil_eq_span 𝐂 hξ, pow_one]
  obtain ⟨h, a, E, G, hh, he, hG, hl⟩ := exists_split (C := 𝐂) N M ((u : DeRhamPeriodRingPlus₂ p 𝒪) • M.adjugate) (by
    rw [mul_smul_comm, Matrix.mul_adjugate, smul_smul, mul_comm, hu])
  choose E₁ he₁ hE₁ using fun i j => (he i j).exists_eq_cyclotomicPeriod_mul hh fun l hl' => by
    obtain ⟨γ, -, e⟩ := hl l hl'
    rw [mem_fil_iff_cyclotomicPeriod_pow_dvd (C := 𝐂), pow_one]
    exact ⟨(M * γ) i j, by simpa using congrFun (congrFun e i) j⟩
  obtain rfl : E = tB p 𝒪 𝐂 • Matrix.of E₁ := Matrix.ext hE₁
  have hG' : G * Matrix.of E₁ = tB p 𝒪 𝐂 ^ (N + 1) • (1 : Matrix (Fin d) (Fin d) B) := by
    refine smul_mat_cancel (period_tB_ne_zero (p := p) (R := 𝒪) (C := 𝐂)) ?_
    rw [← Matrix.mul_smul, hG, smul_smul, ← pow_succ']
  have ha : ∀ j, h ≤ a j := fun j => by
    by_contra! hj
    have := congrFun (congrFun hG' j) j
    have h0 : ∀ i, E₁ i j = 0 := fun i => (he₁ i j).eq_zero (by omega)
    simp only [Matrix.mul_apply, Matrix.of_apply, h0, mul_zero, Finset.sum_const_zero,
      Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one] at this
    exact pow_ne_zero (N + 1) period_tB_ne_zero this.symm
  refine ⟨h, fun j => a j - h, Matrix.of E₁, hh,
    fun i j => eig_nat.1 (by simpa [ha j] using he₁ i j), ⟨_, G, hG'⟩, fun l hl' => ?_⟩
  obtain ⟨γ, hγ, e⟩ := hl l hl'
  rw [Matrix.isUnit_iff_isUnit_det] at hγ
  refine ⟨(p : DeRhamPeriodRingPlus₂ p 𝒪) ^ l • γ⁻¹, ?_, smul_mat_cancel (toDeRham_t_ne_zero (C := 𝐂)) ?_⟩
  · rw [Matrix.det_smul]
    exact ((isUnit_p_deRhamPlus.pow l).pow _).mul (Matrix.isUnit_nonsing_inv_det γ hγ)
  · rw [← Matrix.mul_nonsing_inv_cancel_right γ (_ • M) hγ, ← e, mul_smul_comm, ← smul_mul_assoc,
      ← smul_mul_assoc]
    congr 1
    refine Matrix.ext fun i j => ?_
    change jB p 𝒪 𝐂 _ * (_ * jB p 𝒪 𝐂 (fr^[l] (E₁ i j))) = jB p 𝒪 𝐂 (fr^[l] (tB p 𝒪 𝐂 * E₁ i j))
    rw [iterate_map_mul, eig_nat.1 (eigenvector_cyclotomicPeriod l), map_mul, map_mul, map_pow, map_natCast]
    ring

variable {p O K}

theorem IsKummer.natDegree_mul_log_kummerCocycle {U : Subgroup (GalK K)} {ϖ : PreTilt 𝒪 p} {E : Polynomial (Ainf p 𝒪)}
    (hK : IsKummer U ϖ E) : ∃ y : B, Eig 1 1 y ∧ ∀ g ∈ Hin O U,
      E.natDegree * lg p 𝒪 𝐂 (kummerCocycle₄ ϖ g) = (plus p O K).τ g + (g • y - y) := by
  have hn : ‖sharp p 𝒪 𝐂 (ϖ ^ E.natDegree)‖ = ‖sharp p 𝒪 𝐂 (pFlat₂ p O K)‖ := by
    rw [map_pow, norm_pow, hK.norm, sharp_pFlat₂]
  obtain ⟨w, hw⟩ := dvd_of_norm_sharp_le hn.le
  rw [hw, map_mul, norm_mul, sharp_pFlat₂, mul_eq_left₀ (norm_p_pos p 𝐂).ne'] at hn
  obtain ⟨κ, hκ, hwκ⟩ := exists_kbar_near (p := p) (sharp p 𝒪 𝐂 w) hn.le
  have hκ1 : ‖sharp p 𝒪 𝐂 κ‖ = 1 := norm_sharp_kbar hκ (by
    rintro rfl
    simp [sharp_zero, hn] at hwκ)
  obtain ⟨η, rfl⟩ := dvd_of_norm_sharp_le (hn.trans hκ1.symm).le
  have hη : ‖sharp p 𝒪 𝐂 (η - 1)‖ < 1 := by
    rwa [← norm_sharp_sub_lt, ← mul_sub_one, map_mul, norm_mul, hκ1, one_mul] at hwκ
  refine ⟨_, eigenvector_teichmullerLog hη, fun g hg => ?_⟩
  have h1 := norm_sharp_sub_one (hK.sharp_kummerCocycle_eq_one_of_mem hg.1)
  have hgη : ‖sharp p 𝒪 𝐂 (g • η - 1)‖ < 1 := by
    rwa [← smul_one g, ← smul_sub, sharp_smul, norm_gal]
  have key : kummerCocycle₄ ϖ g ^ E.natDegree * η = kummerCocycle₄ (pFlat₂ p O K) g * g • η := by
    have e := congrArg (g • ·) hw
    simp only [smul_pow', smul_mul', smul_kbar hg.2 hκ] at e
    rw [smul_eq_kummerCocycle_mul ϖ, smul_eq_kummerCocycle_mul (pFlat₂ p O K)] at e
    refine mul_left_cancel₀ (mul_ne_zero (pflat_ne_zero (p := p) (O := O) (K := K))
      (show κ ≠ 0 by rintro rfl; simp [sharp_zero] at hκ1)) ?_
    rw [mul_pow, hw] at e
    linear_combination e
  have := congrArg (lg p 𝒪 𝐂) key
  rw [teichmullerLog_mul (norm_sharp_pow_sub_one h1 _) hη, teichmullerLog_pow₂ h1,
    teichmullerLog_mul (norm_sharp_sub_one (sharp_kummerCocycle_pflat g)) hgη, ← smul_teichmullerLog g hη] at this
  exact (eq_sub_of_add_eq this).trans (add_sub_assoc _ _ _)

theorem plus_ext (H : Subgroup (GalK K)) (h : ℕ) (hH : IsOpen (H : Set (GalK K)))
    (hμ : ∀ g ∈ H, ∀ ζ : 𝐂, ζ ^ p ^ 2 = 1 → g • ζ = ζ) (hh : 0 < h) :
    (plus p O K).Ext (H ⊓ inertia O K) h where
  split a c ha hc hm he hx := by
    classical
    obtain ⟨ϖ, E, hK⟩ := exists_isKummer (p := p) (O := O) H hH
    obtain ⟨y₀, hy₀, h₀⟩ := hK.natDegree_mul_log_kummerCocycle
    let c' : GalK K → B := fun g => if hg : g ∈ H ⊓ inertia O K then c ⟨g, hg⟩ else 0
    have hc' : ∀ g hg, c' g = c ⟨g, hg⟩ := fun g hg => dif_pos hg
    obtain ⟨y, α, hy, hαK, hα, e⟩ := ext hK hμ hh (a := a) (by omega) c'
      (continuousOn_iff_continuous_domRestrict.2 (hc.congr fun g => (hc' g g.2).symm))
      (fun g hg g' hg' => by
        rw [hc' g hg, hc' g' hg', hc' _ (mul_mem hg hg')]
        exact hm ⟨g, hg⟩ ⟨g', hg'⟩)
      (fun g hg => eig_nat.2 (hc' g hg ▸ he ⟨g, hg⟩))
      fun j hj => (hx j hj).imp fun x h g hg => hc' g hg ▸ h ⟨g, hg⟩
    have he0 : (E.natDegree : ℚ_[p]) ≠ 0 := Nat.cast_ne_zero.2 fun h => by
      have := hK.norm
      rw [h, pow_zero] at this
      exact (IsC.norm_p 𝒪).ne this.symm
    let r : B := padicToTiltCompletion p 𝒪 𝐂 (E.natDegree : ℚ_[p])⁻¹
    have hr : r * E.natDegree = 1 := by
      rw [← map_natCast (padicToTiltCompletion p 𝒪 𝐂), ← map_mul, inv_mul_cancel₀ he0, map_one]
    have hα' : Eig h (a - h) (α * r) := by
      simpa using hα.mul (eig_nat (a := 0).2 (by
        rw [pow_zero, one_mul]
        exact Function.iterate_fixed ((exists_padicToTiltCompletion p 𝒪 𝐂).choose_spec.2.2.1 _) h))
    have hfix : ∀ g ∈ H ⊓ inertia O K, g • (α * r) = α * r := fun g hg => by
      rw [smul_mul', smul_K0 hg.2 hαK]
      exact congrArg _ ((plus p O K).a_q g _)
    refine ⟨y + α * r * y₀, α * r, ?_, eig_iff.1 hα', hfix, fun g => ?_⟩
    · have := eig_nat.1 (show Eig h a (α * r * y₀) by simpa using hα'.mul (hy₀.of_one h))
      exact (iterate_map_add fr h _ _).trans (by rw [eig_nat.1 hy, this, mul_add])
    · change c g = g.1 • (y + α * r * y₀) - _ + _
      rw [← hc' g g.2, e g g.2, smul_add, smul_mul' g.1 _ y₀, hfix g g.2]
      linear_combination α * r * h₀ g g.2 - α * lg p 𝒪 𝐂 (kummerCocycle₄ ϖ g) * hr
  fixed a b y hab hy := (eig_iff.2 hy).eq_zero_of_fixed hH (by omega)
  not_split y α hα hy := by
    have h0 : fr α = 0 := toDeRham_injective₂ (((plus p O K).not_split hH hy).trans (map_zero _).symm)
    obtain ⟨n, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero hh.ne'
    exact hα.symm.trans ((congrArg fr^[n] h0).trans (iterate_map_zero _ n))

variable (p O K)

theorem exists_plus : ∃ (A : Type) (_ : CommRing A) (_ : TopologicalSpace A)
    (_ : IsTopologicalRing A) (_ : IsDomain A) (P : Plus p O K A),
    (∀ d (M : Matrix (Fin d) (Fin d) (DeRhamPeriodRingPlus₂ p (AlgClosureIntegers O K))), M.det ≠ 0 →
      ∃ h s E, P.IsEigen M h s E) ∧
    ∀ (H : Subgroup (GalK K)) h, IsOpen (H : Set (GalK K)) →
      (∀ g ∈ H, ∀ ζ : CompletedAlgebraicClosure O K, ζ ^ p ^ 2 = 1 → g • ζ = ζ) → 0 < h →
      P.Ext (H ⊓ inertia O K) h :=
  ⟨_, _, _, inferInstance, inferInstance, plus p O K, plus_split p O K, plus_ext⟩

end PeriodRingTheory
