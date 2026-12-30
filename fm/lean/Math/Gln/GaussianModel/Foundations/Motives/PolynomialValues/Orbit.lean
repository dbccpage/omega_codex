import Gln.GaussianModel.Foundations.Motives.PolynomialValues.Codes
import Gln.GaussianModel.Foundations.Motives.Reductions.Liouville
import Gln.GaussianModel.Foundations.Motives.Reductions.Tower

noncomputable section
namespace GaussianFoundations.Motives
open Filter Topology MeasureTheory Places Set Values Galois
open Integers (placesOver PrimePlace locDist Acts)
open Rules (mass Within)
open scoped ENNReal
variable {L : Lin} [World L] [Sheaves L] [Places L] {D : PrimeDivisors L Nat.Primes} {Z : Flow} {C : Curve D Z} {x : Z → L.Sub Unit} {ε : ℝ}

theorem Values.locDist_le_values {A} {K K' X Y Y' : L.Sub Unit} {v a} (r : RegularPlace v) (p : 0 < a) (k : On A K') (o : On Aᶜ Y) (o' : On Aᶜ Y')
    (c : ReductionLE v a K K') (e : rk Y = rk Y') : locDist v a Y Y' * (1 - rk K') ≤
      2 * (dist (K ⊔ X) (K ⊔ Y) + (rk (K ⊔ X) - rk (redAt v a K ⊔ redAt v a X)) + dist (K' ⊔ X) (K' ⊔ Y')) := by
  have h0 := exc_sup_redAt_eq_mul (v := v) (a := a) (on_redAt o) (on_redAt o') k
  rw [sup_comm (redAt v a Y'), ← redAt_sup_indep (On.indep_compl k o')] at h0
  have h1 := excess_sup_le₂ (redAt v a Y) (redAt v a K') (redAt v a (K' ⊔ Y'))
  rw [h0, excess_eq_zero₂.2 ((redAt v a).mono (le_sup_left (a := K') (b := Y')))] at h1
  have h2 := (excess_mono₃ ((redAt v a).mono le_sup_right) le_rfl).trans (((redAt v a).excess_spec_le (K ⊔ Y) (K ⊔ X)).trans (excess_le_dist₂ ..))
  have h3 := excess_of_ge₂ (sup_le ((redAt v a).mono (le_sup_left (a := K) (b := X))) ((redAt v a).mono le_sup_right))
  have h4 := (excess_mono₃ (sup_le ((c.le r p).trans ((redAt v a).mono le_sup_left)) ((redAt v a).mono le_sup_right)) le_rfl).trans
    (((redAt v a).excess_spec_le (K' ⊔ X) (K' ⊔ Y')).trans (excess_le_dist₂ ..))
  grw [excess_triangle₄ _ (redAt v a (K ⊔ X)) (redAt v a (K' ⊔ Y')), h2, excess_triangle₄ (redAt v a (K ⊔ X)) (redAt v a K ⊔ redAt v a X), h3, h4, dist_comm, Spec.rk_eq] at h1
  rw [r.locDist_eq p, dist_eq_two_mul_excess, Spec.rk_eq, Spec.rk_eq, e]; linarith

variable [Averages L] [PrimeWeights] [Averages.Quotients L]

theorem IsCode.orbit (c : IsCode D C.frob x) (z : Z) (hε : 0 < ε) : ∃ h > 0, ∀ᶠ p in cofinite,
    placesOver D p {v | ∃ k : ℕ, ε < locDist v (h * Real.log p * D.ord p v) (x z) (x (z * C.frob (p, v) ^ k))} ≤ .ofReal ε := by
  classical
  wlog o : ∀ z, On C.sitesᶜ (x z) generalizing C
  · obtain ⟨S, cS, o⟩ := exists_on_of_continuous c.1.continuous
    obtain ⟨g, d⟩ := C.exists_copy cS
    exact this (C := C.copy g) c fun z => On.mono (o z) d.subset_compl_right
  obtain ⟨w, n, k⟩ := c.exists_values o (by positivity : 0 < ε / 10)
  obtain ⟨e, val, he⟩ := (k.and (Ioc_mem_nhdsGT (b := 0) (a := 1 / 4) (by norm_num))).exists
  obtain ⟨α, β, Pα, Pβ, cα, wi, half⟩ := C.exists_points he
  have hw : (0 : ℝ) < w := mod_cast n
  have μ : 0 < mass β := by simpa using Pβ.1.mass_pos
  have η0 : 0 < ε / 10 * (mass β / w) := by positivity
  obtain ⟨h, q, room⟩ := wi.1.3.exists_forall_le' (f := fun y => (α y - β y) * Z.exp (y * z) / 2) (by have := wi.2; fun_prop)
    fun y m => half_pos (mul_pos (sub_pos.2 (wi.3 y m)) (Z.exp_pos _))
  have pα := Pα.1.shift z
  have bK := pα.bundle_kernel_jets (pα.mass_lt n) ()
  have logs : Tendsto (fun p : Nat.Primes => h * Real.log p) cofinite atTop := ((Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).comp
    (Nat.cofinite_eq_atTop ▸ Nat.Primes.coe_nat_injective.tendsto_cofinite)).const_mul_atTop q
  refine ⟨h, q, ?_⟩
  filter_upwards [C.eventually_good, logs.eventually_gt_atTop 0,
    (logs.const_div_atTop ((ht (C.K w (Z.shift z α)) + 1) / (ε / 10 * (mass β / w)))).eventually_le_const hε] with p good deep rare
  rw [ofPred_exists, measure_iUnion_eq_iSup_accumulate]
  refine iSup_le fun N => ?_
  have uK := (C.uniformContinuous_K (w := w) wi.isOpen (by simpa using Pβ.1.mass_lt n)).continuous
  have ux := c.1.continuous
  obtain ⟨T, net⟩ := (Z.isCompact_setOf_pos_mem_Icc (Z.pos z) (Z.pos z + N * Real.log p)).elim_finite_subcover
    (fun u => {y | 2 * dist (C.K w (Z.shift y β)) (C.K w (Z.shift u β)) + dist (x y) (x u) < ε / 10 * (mass β / w)})
    (fun u => isOpen_lt (((uK.dist continuous_const).const_mul 2).add (by fun_prop)) continuous_const) fun y _ => mem_iUnion.2 ⟨y, by simpa using η0⟩
  obtain ⟨X, b, hX, val⟩ := val (insert z T) {α, β} (by simp [Pα, Pβ])
  refine le_trans (measure_mono_ae ?_) ((ENNReal.le_ofReal_iff_toReal_le (measure_ne_top _ _) hε.le).2 ((((cost_lengthBound_sup bK b).le
    (by linarith [ht_nonneg (Bdl.inf bK b), ht_nonneg (Bdl.sup bK b)])).measure_le D η0 p deep).trans rare))
  filter_upwards [C.crossing_shift good, ae_liesOver D p] with v cr r m
  obtain ⟨k, le, (bad : ε < _)⟩ := mem_accumulate.1 m
  refine ⟨_, le_rfl, ?_⟩
  obtain ⟨u, mu, near⟩ := mem_iUnion₂.1 (@net (z * C.frob (p, v) ^ k) (by
    simp only [mem_ofPred_eq, Z.pos_mul, Z.pos_pow, C.pos_frob]; exact ⟨le_add_of_nonneg_right (by positivity), by gcongr⟩))
  rw [mem_ofPred_eq] at near
  replace cr := cr k w _ _ (pα.isOpen ()) (wi.isOpen.shift z) ((Pβ.1.isShort ()).shift z) (by simpa using pα.mass_lt n) h q fun y p => by
    have := room _ (subset_tsupport β p.ne')
    rw [inv_mul_cancel_right] at this
    rw [← le_sub_iff_add_le', div_le_iff₀ (Z.exp_pos y)]; unfold Flow.shift; linarith
  rw [Flow.shift_shift] at cr
  generalize z * C.frob (p, v) ^ k = y at *
  have h1 := locDist_le_values (X := X) r.regular (mul_pos deep r.1) (C.on_K ..) (o z) (o y) cr (c.rk_eq ..)
  rw [(Pβ.1.shift y).one_sub_rank_eq_mass_div ((Pβ.1.shift y).mass_lt n) (), Rules.mass_shift] at h1
  have h2 := dist_triangle4 (C.K w (Z.shift y β) ⊔ X) (C.K w (Z.shift u β) ⊔ X) (C.K w (Z.shift u β) ⊔ x u) (C.K w (Z.shift y β) ⊔ x y)
  grw [val u (by simp [mu]) β (by simp), dist_comm (_ ⊔ x u), dist_sup_sup _ (x y), dist_sup_sup _ X (C.K w (Z.shift u β)), dist_self] at h2
  have h3 : ε / 10 * (mass α / w) ≤ ε / 10 * (2 * mass β / w) := by gcongr
  rw [mul_div_assoc] at h3
  linarith [val z (by simp) α (by simp), mul_lt_mul_of_pos_right bad (div_pos μ hw)]

end GaussianFoundations.Motives
