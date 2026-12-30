import Gln.GaussianModel.SteinbergForms.ArithmeticGroups.HasseNorm.Norm
import Gln.GaussianModel.SteinbergForms.ArithmeticGroups.HasseNorm.NormValuations
import Gln.GaussianModel.SteinbergRankThree.ArithmeticGroup.HasseSchilling.CongruentToOne
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Deriv
import Mathlib.FieldTheory.Finite.GaloisField

noncomputable section
namespace SteinbergForms.Hasse
open NumberField IsDedekindDomain Filter Topology Module TensorProduct
open GaussianFoundations.Ideles hiding ord
open scoped Pointwise
set_option linter.unusedSectionVars false

variable {F K : Type} [Field F] [NumberField F] [Field K] [NumberField K] [Algebra F K] {v : Place F} {a b : F}

variable (K) in
abbrev IsNormAt (v : Place F) (b : F) : Prop := IsNorm K (v.adicCompletion F) b

variable (K v) in
theorem exists_radius : ∃ ε > 0, ∀ b : F, ‖algebraMap F (v.adicCompletion F) b - 1‖ < ε → IsNormAt K v b := by
  have := (hasStrictDerivAt_pow (finrank F K) (1 : v.adicCompletion F)).map_nhds_eq (by simp [finrank_pos.ne'])
  obtain ⟨ε, p, h⟩ := Metric.mem_nhds_iff.1 (this.ge range_mem_map)
  exact ⟨ε, p, fun b l => have ⟨_, e⟩ := h (mem_ball_iff_norm.2 (by rwa [one_pow])); .of_pow e⟩

theorem exists_norm_near {S : Set (Place F)} (f : S.Finite) (h : ∀ v ∈ S, IsNormAt K v b) {ε : Place F → ℝ} (p : ∀ v, 0 < ε v) :
    ∃ x : K, ∀ v ∈ S, ‖algebraMap F (v.adicCompletion F) (Algebra.norm F x) - algebraMap F _ b‖ < ε v := by
  choose! t e using h
  let w := finBasis F K
  choose c s using fun v => exists_eq_sum w.span_eq (t v)
  obtain ⟨a, h⟩ := (DenseRange.piMap fun _ : Fin (finrank F K) => SteinbergRankThree.Hasse.denseRange_places (K := F)).exists_mem_open
    (f.isOpen_biInter fun v _ => isOpen_lt (f := fun y : _ → ∀ v : Place F, v.adicCompletion F => ‖Algebra.norm (v.adicCompletion F) (∑ i, y i v ⊗ₜ[F] w i) - algebraMap F _ b‖)
      (((continuous_norm_sum w).comp (by fun_prop)).sub continuous_const).norm (continuous_const (y := ε v)))
    ⟨fun i v => c v i, Set.mem_iInter₂.2 fun v m => by simpa only [Set.mem_ofPred, s, e v m, sub_self, norm_zero] using p v⟩
  refine ⟨∑ i, a i • w i, fun v m => lt_of_eq_of_lt ?_ (Set.mem_iInter₂.1 h v m)⟩
  have := norm_tmul (F := F) (1 : v.adicCompletion F) (∑ i, a i • w i)
  simp only [tmul_sum, ← smul_tmul, ← Algebra.algebraMap_eq_smul_one, one_pow, one_mul] at this
  rw [← this]; rfl

variable [IsGalois F K]

theorem IsNorm.dvd (h : IsNormAt K v b) : (deg K v : ℤ) ∣ ord v b := by
  obtain rfl | z := eq_or_ne b 0
  · simp
  obtain ⟨x, l⟩ := exists_norm_near (K := K) (b := b) (Set.finite_singleton v) (by rintro _ rfl; exact h)
    (ε := fun v => ‖algebraMap F (v.adicCompletion F) b‖) fun _ => norm_pos_iff.2 ((map_ne_zero _).2 z)
  exact ord_eq_of_lt (l v rfl) ▸ deg_dvd v x

local notation "N" => Algebra.intNorm (𝓞 F) (𝓞 K)

theorem algebraMap_intNorm (x : 𝓞 K) : algebraMap _ (𝓞 K) (N x) = ∏ g : Gal(K/F), g • x := RingOfIntegers.coe_injective <| by
  rw [map_prod]; exact (congrArg (algebraMap F K) (coe_intNorm x)).trans (Algebra.norm_eq_prod_automorphisms F _)

namespace Unramified
variable (h : Unramified K v)
include h

theorem exists_residue (u : 𝓞 F) : ∃ x, N x - u ∈ v.asIdeal := by
  classical
  obtain ⟨P, m, o⟩ := v.asIdeal.exists_maximal_ideal_liesOver_of_isIntegral (S := 𝓞 K)
  let := Ideal.Quotient.field P; let := Ideal.Quotient.field v.asIdeal
  obtain ⟨y, e⟩ := ((FiniteField.norm_surjective (𝓞 F ⧸ v.asIdeal) (𝓞 K ⧸ P)).comp Ideal.Quotient.mk_surjective) u
  obtain ⟨p, hp, q, hq, s⟩ := Ideal.isCoprime_iff_exists.1 <| IsCoprime.prod_right (x := P) (t := {g | g ∉ MulAction.stabilizer Gal(K/F) P})
    (s := fun g => g⁻¹ • P) fun g n => Ideal.isCoprime_iff_sup_eq.2 <| m.coprime_of_ne
      (Ideal.IsPrime.isMaximal inferInstance ((smul_ne_zero_iff_ne _).2 (NeZero.ne P))) fun e => (Finset.mem_filter.1 n).2 (eq_inv_smul_iff.1 e)
  refine ⟨1 + q * (y - 1), ?_⟩
  have k : Ideal.Quotient.mk P (1 + q * (y - 1)) = Ideal.Quotient.mk P y := by simp [eq_sub_of_add_eq' s, Ideal.Quotient.eq_zero_iff_mem.2 hp]
  have b : Function.Bijective (Ideal.Quotient.stabilizerHom P v.asIdeal Gal(K/F)) := ⟨(injective_iff_map_eq_one _).2 fun g e =>
    Subtype.ext (h P m o g fun x => Ideal.Quotient.eq.1 congr($e x)), Ideal.Quotient.stabilizerHom_surjective _ _ _⟩
  replace e := congrArg (algebraMap _ (𝓞 K ⧸ P)) e
  rw [Function.comp_apply, Algebra.norm_eq_prod_automorphisms, ← b.prod_comp, ← k] at e
  rw [Ideal.mem_of_liesOver P, map_sub, ← Ideal.Quotient.eq, algebraMap_intNorm, map_prod]
  refine (Fintype.prod_of_injective _ Subtype.val_injective _ _ (fun g n => ?_) fun _ => rfl).symm.trans e
  have : g • q ∈ P := Ideal.mem_inv_pointwise_smul_iff.1 (Ideal.le_of_dvd (Finset.dvd_prod_of_mem (fun g => g⁻¹ • P) (by simpa using n)) hq)
  simp [Ideal.Quotient.eq_zero_iff_mem.2 this]

theorem exists_trace : ∃ (z : 𝓞 K) (t : 𝓞 F), t ∉ v.asIdeal ∧ algebraMap _ _ t = ∑ g : Gal(K/F), g • z := by
  obtain ⟨P, m, o⟩ := v.asIdeal.exists_maximal_ideal_liesOver_of_isIntegral (S := 𝓞 K)
  by_contra! n
  refine one_ne_zero (Fintype.linearIndependent_iff.1 ((linearIndependent_monoidHom (𝓞 K) (𝓞 K ⧸ P)).comp
    (fun g : Gal(K/F) => ((Ideal.Quotient.mk P).comp (MulSemiringAction.toRingHom _ _ g)).toMonoidHom) fun g k e => mul_inv_eq_one.1 <|
      h P m o _ fun x => Ideal.Quotient.eq.1 (by simpa [mul_smul] using congr($e (k⁻¹ • x)))) (fun _ => 1) (funext fun z => ?_) 1)
  obtain ⟨t, e⟩ := Algebra.IsInvariant.isInvariant (A := 𝓞 F) (G := Gal(K/F)) (∑ g : Gal(K/F), g • z) fun g => by
    simpa only [Finset.smul_sum, smul_smul] using (Group.mulLeft_bijective g).sum_comp (· • z)
  simpa [e] using Ideal.Quotient.eq_zero_iff_mem.2 ((Ideal.mem_of_liesOver P v.asIdeal t).1 (by_contra (n z t · e)))

theorem exists_congr {u : 𝓞 F} (n : u ∉ v.asIdeal) (k : ℕ) : ∃ x, N x - u ∈ v.asIdeal ^ (k + 1) := by
  classical
  induction k with
  | zero => simpa using h.exists_residue u
  | succ k ih =>
    obtain ⟨x, m⟩ := ih
    obtain ⟨z, t, nt, e⟩ := h.exists_trace
    have step (c : 𝓞 F) : ∃ r, N (1 + algebraMap _ _ c * z) = 1 + c * t + c ^ 2 * r := by
      have (c : 𝓞 K) (S : Finset Gal(K/F)) : c ^ 2 ∣ ∏ g ∈ S, (1 + c * g • z) - (1 + c * ∑ g ∈ S, g • z) := by
        induction S using Finset.induction with
        | empty => simp
        | insert g S n ih =>
          obtain ⟨r, e⟩ := ih
          exact ⟨r * (1 + c * g • z) + g • z * ∑ g ∈ S, g • z, by rw [Finset.prod_insert n, Finset.sum_insert n, eq_add_of_sub_eq e]; generalize g • z = y; ring⟩
      have : N (1 + algebraMap _ _ c * z) - (1 + c * t) ∈ Ideal.span {c ^ 2} := by
        rw [← Ideal.comap_map_eq_self_of_faithfullyFlat (B := 𝓞 K) (Ideal.span _), Ideal.map_span, Set.image_singleton, Ideal.mem_comap, Ideal.mem_span_singleton]
        simpa [algebraMap_intNorm, e] using this (algebraMap _ _ c) .univ
      exact (Ideal.mem_span_singleton.1 this).imp fun _ => eq_add_of_sub_eq'
    obtain ⟨y, i, mi, s⟩ := v.isMaximal.exists_inv (v.isPrime.mul_notMem n nt)
    obtain ⟨r, e⟩ := step (-(N x - u) * y)
    refine ⟨x * (1 + algebraMap _ _ (-(N x - u) * y) * z), ?_⟩
    rw [map_mul, e, pow_succ]
    convert Ideal.mul_mem_mul m (add_mem mi (Ideal.mul_mem_right (y ^ 2 * r * N x - y * t) _ (Ideal.pow_le_self k.succ_ne_zero m))) using 1
    linear_combination (u - N x) * s

theorem exists_integral {u : v.adicCompletion F} (e : ‖u‖ = 1) :
    ∃ c : _ → v.adicCompletion F, (∀ i, ‖c i‖ ≤ 1) ∧ Algebra.norm (v.adicCompletion F) (∑ i, c i ⊗ₜ[F] integralBasis K i) = u := by
  have c := (isCompact_pi_infinite fun _ => isCompact_closedBall (0 : v.adicCompletion F) 1).image (continuous_norm_sum (F := F) (integralBasis K))
  simp only [mem_closedBall_zero_iff] at c
  refine c.isClosed.closure_subset (Metric.mem_closure_iff.2 fun ε p => ?_)
  obtain ⟨a, l⟩ := exists_int_near v e.le (lt_min p one_pos)
  rw [lt_min_iff] at l
  obtain ⟨k, lk⟩ := exists_pow_lt v p
  obtain ⟨x, m⟩ := h.exists_congr (u := a) (fun m => (norm_sub_lt (c := 0) l.2 (by rwa [zero_sub, norm_neg, norm_int_lt_iff])).ne (by simpa)) k
  have near := ((norm_le_pow_iff v _ k).2 (Ideal.pow_le_pow_right k.le_succ m)).trans_lt lk
  simp only [RingOfIntegers.coe_eq_algebraMap, map_sub] at near
  refine ⟨_, ⟨fun i => (RingOfIntegers.basis K).repr x i, fun i => IsUltrametricDist.norm_intCast_le_one .., ?_⟩, (dist_eq_norm ..).trans_lt (norm_sub_lt l.1 near)⟩
  have := norm_tmul (F := F) (1 : v.adicCompletion F) (x : K)
  rw [one_pow, one_mul, ← coe_intNorm] at this
  refine .trans (congrArg _ ?_) this
  conv_rhs => rw [← (RingOfIntegers.basis K).sum_repr x]
  simp only [RingOfIntegers.coe_eq_algebraMap, map_sum, map_zsmul, tmul_sum, ← smul_tmul, Int.smul_one_eq_cast, integralBasis_apply]

theorem isNorm (d : (deg K v : ℤ) ∣ ord v b) : IsNormAt K v b := by
  obtain rfl | z := eq_or_ne b 0
  · simpa using IsNorm.norm (F := F) (R := v.adicCompletion F) (0 : K)
  obtain ⟨x, x0, e⟩ := exists_ord_norm K v
  obtain ⟨k, d⟩ := d
  have n : Algebra.norm F x ^ k ≠ 0 := zpow_ne_zero _ (by simpa)
  obtain ⟨c, -, f⟩ := h.exists_integral ((norm_eq_iff (v := v) (div_ne_zero z n) 0).2 (by simp [ord_div z n, e, d, mul_comm]))
  simpa [Algebra.norm_zpow, n] using IsNorm.mul ⟨_, f⟩ (.norm (x ^ k))

end Unramified
end SteinbergForms.Hasse
