import Gln.GaussianModel.RankTwo.Automorphic.Eigenforms.Oldforms

noncomputable section
namespace Automorphic.Forms
open NumberField RankTwoForms.Statement GaussianFoundations.Ideles nonZeroDivisors
open Matrix.GeneralLinearGroup (map upperRightHom)
open mixedEmbedding (mixedSpace)
open FractionalIdeal hiding map
attribute [-simp] Valued.toNormedField.norm_le_iff Valued.toNormedField.norm_le_one_iff
variable {F ι : Type} [Field F] [NumberField F] [Fintype ι] {f : Eigenform F} {𝔠 : ι → Place F} {ε : ι → Circle} {φ : GA F → ℂ} {v : Place F}

abbrev loc (v : Place F) : GL (Fin 2) F →* GAt v := map (algebraMap F _)

theorem norm_int_eq_count {a : 𝓞 F} (n : a ≠ 0) : ‖algebraMap F (v.adicCompletion F) a‖ = (pnorm v : ℝ) ^ (-count F v (Ideal.span {a})) :=
  norm_eq_zpow (by rw [valued_algebraMap, count_coe _ _ (by simpa), ← v.intValuation_if_neg n]; exact v.valuation_of_algebraMap a)

theorem norm_le_count {x : F} {I : FractionalIdeal (𝓞 F)⁰ F} (m : x ∈ I) : ‖algebraMap F (v.adicCompletion F) x‖ ≤ (pnorm v : ℝ) ^ (-count F v I) := by
  obtain rfl | n := eq_or_ne x 0
  · rw [map_zero, norm_zero]; positivity
  refine le_of_eq_of_le ?_ (zpow_le_zpow_right₀ (one_lt_pnorm' v).le
    (neg_le_neg (count_mono F v (spanSingleton_ne_zero_iff.2 n) (spanSingleton_le_iff_mem.2 m))))
  obtain ⟨a, b, -, rfl⟩ := IsFractionRing.div_surjective (𝓞 F) x
  obtain ⟨p, q⟩ : a ≠ 0 ∧ b ≠ 0 := by simpa using n
  rw [map_div₀, norm_div, norm_int_eq_count p, norm_int_eq_count q, ← zpow_sub₀ (pnorm_pos v).ne', div_eq_mul_inv, ← spanSingleton_mul_spanSingleton,
    ← spanSingleton_inv, ← coeIdeal_span_singleton, ← coeIdeal_span_singleton, count_mul, count_inv, neg_add', sub_neg_eq_add]
  all_goals simpa [spanSingleton_eq_zero_iff]

theorem count_powers (i : 𝔠.Injective) (c : ι → ℤ) (j) : count F (𝔠 j) (∏ i, ((𝔠 i).asIdeal : FractionalIdeal (𝓞 F)⁰ F) ^ c i) = c j := by
  classical
  rw [count_prod _ _ _ _ fun i _ => zpow_ne_zero _ (coeIdeal_ne_zero.2 (𝔠 i).ne_bot)]; simp [count_zpow, count_maximal, i.eq_iff]

theorem count_outside (o : ∀ i, 𝔠 i ≠ v) (c : ι → ℤ) : count F v (∏ i, ((𝔠 i).asIdeal : FractionalIdeal (𝓞 F)⁰ F) ^ c i) = 0 := by
  rw [count_prod _ _ _ _ fun i _ => zpow_ne_zero _ (coeIdeal_ne_zero.2 (𝔠 i).ne_bot)]; simp [count_zpow, count_maximal_coprime _ _ (o _)]

theorem coe_prod_ideal (I : ι → Ideal (𝓞 F)) : ((∏ i, I i : Ideal _) : FractionalIdeal (𝓞 F)⁰ F) = ∏ i, (I i : FractionalIdeal _ F) :=
  map_prod (coeIdealHom _ F) ..

theorem norm_product (i : 𝔠.Injective) {μ : 𝓞 F} (s : .span {μ} = ∏ i, (𝔠 i).asIdeal) (n : μ ≠ 0) :
    (∀ i, ‖algebraMap F ((𝔠 i).adicCompletion F) μ‖ = (pnorm (𝔠 i) : ℝ)⁻¹) ∧ ∀ v, (∀ i, 𝔠 i ≠ v) → ‖algebraMap F (v.adicCompletion F) μ‖ = 1 := by
  simp only [norm_int_eq_count n, s, coe_prod_ideal]
  refine ⟨fun j => ?_, fun v o => ?_⟩
  · have := count_powers i 1 j; simp_all
  · have := count_outside o 1; simp_all

theorem mem_localLevel_of {k : GAt v} {𝔫} (m : k ∈ localLevel v ⊤) (h : ∀ i j, ‖(k.1 - 1) i j‖ ≤ absAt v 𝔫) : k ∈ localLevel v 𝔫 :=
  mem_localLevel.2 ⟨h, fun i j => le_of_eq_of_le (by rw [mul_sub_one, k.inv_mul]; exact norm_sub_rev ..) (norm_entry_mul (mem_localLevel_top.1 m).2 h i j)⟩

theorem AtkinLehnerOldform.rational (h : AtkinLehnerOldform f 𝔠 ε .univ φ) {A : GL (Fin 2) F} {k : GA F} {c : ι → ℤ} (a : map arch k = 1)
    (s : ∀ i, Shift (c i) ((map (ev (𝔠 i)) k)⁻¹ * loc _ A)) (o : ∀ v, (∀ i, 𝔠 i ≠ v) → (map (ev v) k)⁻¹ * loc v A ∈ localLevel v f.level) (y) :
    φ (archGL ((map (mixedEmbedding F) A)⁻¹ * y)) = (∏ i, ε i ^ c i : Circle) * φ (archGL y * k) := by
  have e : map arch (map (algebraMap F (Adele F)) A) = map (mixedEmbedding F) A := Units.ext (Matrix.ext fun _ _ => arch_algebraMap _)
  have l v : map (ev v) (map (algebraMap F (Adele F)) A) = loc v A := rfl
  rw [← h.left A]
  generalize map (algebraMap F (Adele F)) A = B at e l
  rw [← h.right _ (k := (archGL y * k)⁻¹ * (B * archGL ((map (mixedEmbedding F) A)⁻¹ * y))) (by simp [a, e])
    (fun i _ => by simpa [l] using s i) fun v m => by simpa [l] using o v (by simpa using m), mul_inv_cancel_left]

theorem hecke_rational (f : Eigenform F) (o : ¬v.asIdeal ∣ f.level) {P : Fˣ} (n : ‖algebraMap F (v.adicCompletion F) P‖ = (pnorm v : ℝ)⁻¹) {r : ι → 𝓞 F}
    (b : Function.Bijective fun i => Ideal.Quotient.mk v.asIdeal (r i)) (g) :
    ∑ i : Option ι, f.φ (g * localGL v (loc v (i.elim (diagonalGL 1 P) fun i => upperRightHom (r i : F) * diagonalGL P 1))) =
      √(pnorm v : ℝ) * (f.α v + f.β v) * f.φ g := by
  have u : Valued.v (algebraMap F (v.adicCompletion F) P) = WithZero.exp (-1 : ℤ) := by
    rw [← intValuation_uniformiser v, ← v.valuation_of_algebraMap (K := F), ← valued_algebraMap]
    have := n.trans (norm_uniformiser v).symm
    exact (Valued.toNormedField.norm_le_iff.1 this.le).antisymm (Valued.toNormedField.norm_le_iff.1 this.ge)
  rw [← f.hecke v (P.map (algebraMap F _).toMonoidHom) o u, ← finsum_comp _ b, finsum_eq_sum_of_fintype, Fintype.sum_option, add_comm]
  refine congrArg₂ _ (Finset.sum_congr rfl fun i _ => ?_) (by simp [localGL_diagonal])
  have l := norm_lt_one_iff.1 ((norm_int_lt_iff v _).2 (Ideal.Quotient.eq.1 (Ideal.Quotient.mk_out (Ideal.Quotient.mk v.asIdeal (r i))).symm))
  generalize (Ideal.Quotient.mk v.asIdeal (r i)).out = a at l
  rw [← n, ← div_le_one (by rw [n]; exact inv_pos.2 (pnorm_pos v)), ← norm_div, ← absAt_eq_one o] at l
  refine .trans (congrArg _ ?_) (f.invariant _ (localGL_mem (upper_mem_localLevel l)))
  simp only [← localGL_upper, ← (atFin v).map_one, ← localGL_diagonal]
  simp only [mul_assoc, ← map_mul]
  rw [Option.elim, map_mul (loc v), map_upper, map_diagonalGL, IsScalarTower.algebraMap_apply (𝓞 F) F]
  congr 2
  simp only [RingOfIntegers.coe_eq_algebraMap, map_sub]
  generalize algebraMap F (v.adicCompletion F) = j
  simp [Units.ext_iff, mul_div_cancel₀]

theorem exists_fixed (N : Normalised f) (i : 𝔠.Injective) [Nonempty ι] {μ : 𝓞 F} (s : .span {μ} = ∏ i, (𝔠 i).asIdeal) (n : μ ≠ 0) (m : μ - 1 ∈ f.level)
    {r : (mixedSpace F)ˣ} (q : r.1 * r.1 = mixedEmbedding F μ) :
    ∃ ε φ, AtkinLehnerOldform f 𝔠 ε .univ φ ∧ f.ω (archIdele r) * ∏ i, ε i = 1 ∧ ∃ y, φ (archGL (upperRightHom y)) ≠ φ 1 := by
  classical
  have o i : ¬(𝔠 i).asIdeal ∣ f.level := fun d => (𝔠 i).asIdeal.one_notMem <| by
    rw [show (1 : 𝓞 F) = μ - (μ - 1) by ring]
    exact Ideal.sub_mem _ (Ideal.dvd_span_singleton.1 (s ▸ Finset.dvd_prod_of_mem (fun i => (𝔠 i).asIdeal) (Finset.mem_univ i))) (Ideal.le_of_dvd d m)
  choose ε e using fun i => show ∃ ε, ε ^ 2 = f.ω (primeIdele (𝔠 i)) from ⟨.exp (Complex.arg (f.ω (primeIdele (𝔠 i))) / 2), by rw [sq, ← Circle.exp_add]; simp⟩
  have u : (f.ω (archIdele r) * ∏ i, ε i) ^ 2 = 1 := by
    obtain ⟨φ, h, y, ne⟩ := exists_atkinLehnerOldform N i o e .univ
    obtain ⟨y, ne⟩ : ∃ y, φ (archGL y) ≠ 0 := by by_contra! z; exact ne (by rw [← map_one archGL, z, z])
    obtain ⟨a, b⟩ := norm_product i s n
    have l v := norm_le_absAt (v := v) m
    obtain ⟨P, p⟩ : IsUnit (μ : F) := by simpa
    simp only [RingOfIntegers.coe_eq_algebraMap, map_sub, map_one] at l p a b q
    rw [← p] at a b l q
    have := h.rational (A := diagonalGL P P) (c := fun _ => 2) (map_one _)
      (fun i => by have := a i; rw [loc]; generalize algebraMap F ((𝔠 i).adicCompletion F) = j at this; simp [Shift, Lowers, this, sq, mul_self_nonneg])
      (fun v o => by
        have a := b v o; have b := l v; rw [loc]; generalize algebraMap F (v.adicCompletion F) = j at a b
        refine mem_localLevel_of (mem_localLevel_of_det ?_ ?_) ?_ <;> simp [a, b, (absAt_pos ..).le])
      (map (mixedEmbedding F) (diagonalGL P P) * y)
    rw [inv_mul_cancel_left, mul_one, map_mul, map_diagonalGL, archGL_diagonal, h.central, ← mul_assoc, right_eq_mul₀ ne, ← Circle.coe_mul, Circle.coe_eq_one,
      show P.map (mixedEmbedding F) = r * r from Units.ext q.symm, Finset.prod_zpow] at this
    rw [← this, mul_pow, map_mul, map_mul, ← sq, mul_comm]; rfl
  obtain ⟨j⟩ := ‹Nonempty ι›
  obtain ⟨φ, h, ne⟩ := exists_atkinLehnerOldform (ε := ε * Pi.mulSingle j (f.ω (archIdele r) * ∏ i, ε i)) N i o
    (fun i => by rw [Pi.mul_apply, mul_pow, Pi.mulSingle_apply, ite_pow, u]; simp [e]) .univ
  exact ⟨_, φ, h, by simpa [Finset.prod_mul_distrib, sq, mul_assoc] using u, ne⟩

end Automorphic.Forms
