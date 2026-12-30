import Gln.GaussianModel.SteinbergForms.ArithmeticGroups.RamifiedAbsoluteValue
import Gln.GaussianModel.SteinbergForms.ArithmeticGroups.SpecialLinear
import Gln.GaussianModel.SteinbergRankThree.ArithmeticGroup.Approximation.WeakApproximation

noncomputable section

namespace SteinbergForms

open NumberField IsDedekindDomain GaussianFoundations.Ideles Filter Topology Function Inert Cyclic
open scoped commutatorElement

set_option linter.unusedSectionVars false

variable [Base] {B : Type} [DivisionRing B] [Algebra F B] [Cyclic B] {v : Place F}

instance {K : Type} [NormedField K] [Algebra F K] : IsOpenUnits (Alg B K) :=
  SteinbergRankThree.isOpenUnits_of_adjugate continuous_reducedNorm₃ Alg.continuous_adj (by simp [← isUnit_reducedNorm₂]) fun x => x.mul_adj.trans (Algebra.algebraMap_eq_smul_one _)

local notation "K" => v.adicCompletion F

theorem Alg.denseRange_local : DenseRange (of (B := B) K) := by
  refine ((coords (B := B) (R := K)).symm.surjective.denseRange.comp (.piMap fun _ => v.denseRange_algebraMap F) (map_continuous _)).mono ?_
  rintro _ ⟨c, rfl⟩
  obtain ⟨x, rfl⟩ := (basisD B).equivFun.surjective c
  exact ⟨x, ext_coord fun i => by rw [coord_of, comp_apply, coords.apply_symm_apply]; rfl⟩

namespace Ramified

variable (h : Ramified B v)
include h

theorem isCompact_norm_reducedNorm_le_one : IsCompact {x : Alg B K | ‖reducedNorm₂ x‖ ≤ 1} := by
  obtain ⟨C, k⟩ := h.bound_sums
  have c := (Alg.coords (B := B) (R := K)).toHomeomorph.isCompact_preimage.2 (isCompact_closedBall 0 C)
  refine c.of_isClosed_subset (isClosed_le (by fun_prop) (by fun_prop)) fun x m => closure_minimal ?_ c.isClosed <|
    Alg.denseRange_local.open_subset_closure_inter ((IsUltrametricDist.isOpen_closedBall 0 one_ne_zero).preimage continuous_reducedNorm₃) (mem_closedBall_zero_iff.2 m)
  rintro _ ⟨m, x, rfl⟩
  exact mem_closedBall_zero_iff.2 (k x (h.mem_sums ((absReducedNorm_eq x).trans_le (mem_closedBall_zero_iff.1 m))))

theorem isCompact_reducedNorm_eq_one : IsCompact {x : Alg B K | reducedNorm₂ x = 1} :=
  h.isCompact_norm_reducedNorm_le_one.of_isClosed_subset (isClosed_eq continuous_reducedNorm₃ continuous_const) fun _ e => ((congrArg norm e).trans norm_one).le

theorem eq_zero {x : Alg B K} (e : reducedNorm₂ x = 0) : x = 0 := by_contra fun z => by
  obtain ⟨C, k⟩ := h.isCompact_norm_reducedNorm_le_one.exists_bound_of_continuousOn Alg.coords.continuous.continuousOn
  obtain ⟨t, l⟩ := NormedField.exists_lt_norm K (C / ‖Alg.coords x‖)
  refine ((div_lt_iff₀ (by simpa)).1 l).not_ge ?_
  simpa only [map_smul, norm_smul] using k (t • x) (by simp [reducedNorm_smul₂, e])

theorem exists_int {c : M} (l : absReducedNorm v (ofM c : B) ≤ 1) : ∃ d : 𝓞 M, absReducedNorm v (ofM (d - c) : B) < 1 := by
  obtain rfl | z := eq_or_ne c 0
  · exact ⟨0, by simp⟩
  obtain ⟨a, d, u, rfl⟩ := h.exists_smul z
  have e (a : F) : absReducedNorm v (ofM (a • (d : M)) : B) = abv v a ^ n := by rw [map_smul, Algebra.smul_def, map_mul, h.int_eq u, mul_one, absReducedNorm_algebraMap]
  rw [e, pow_le_one_iff_of_nonneg ((abv v).nonneg a) n_ne_zero] at l
  obtain ⟨b, k⟩ := exists_int_near v l one_pos
  refine ⟨algebraMap _ _ b * d, ?_⟩
  rw [show ((algebraMap _ _ b * d : 𝓞 M) : M) = (b : F) • (d : M) from (Algebra.smul_def (b : F) (d : M)).symm, ← sub_smul, e]
  exact pow_lt_one₀ ((abv v).nonneg _) (by rwa [abv_apply, map_sub, norm_sub_rev]) n_ne_zero

theorem hilbert {c : M} (e : absReducedNorm v (ofM c : B) = 1) : ∃ g ∈ commutator Bˣ, absReducedNorm v (ofM c - g.1) ≤ abv v (Algebra.norm F c - 1) ^ n := by
  have s (g : Gal(M/F)) (c) : absReducedNorm v (ofM (g c) : B) = absReducedNorm v (ofM c : B) := by simp [absReducedNorm_apply, Algebra.norm_eq_of_algEquiv]
  let a (i) := ∏ j ∈ .range i, (frob ^ j) c
  choose d p using fun i => h.exists_int (c := a i) (Finset.prod_induction _ (fun c => absReducedNorm v (ofM c : B) = 1)
    (by simp +contextual) (by simp) fun j _ => (s _ c).trans e).le
  obtain ⟨θ, u⟩ := Inert.exists_sum h.pnorm d fun m => by
    simpa [a] using h.add_lt (h.int_lt_iff.2 m) ((absReducedNorm_neg _).trans_lt (p 0))
  let z := ∑ i ∈ .range n, a i * (frob ^ i) θ
  have o : absReducedNorm v (ofM z : B) = 1 := (h.eq_of_lt <| by
    rw [h.int_eq u, ← map_sub, RingOfIntegers.coe_eq_algebraMap, map_sum, ← Finset.sum_sub_distrib, map_sum]
    refine Finset.sum_induction _ (absReducedNorm v · < 1) (fun _ _ => h.add_lt) (by simp) fun i _ => ?_
    show absReducedNorm v (ofM (d i * (frob ^ i) θ - _)) < 1
    rw [← sub_mul, map_mul, map_mul, s]
    exact (mul_le_of_le_one_right (absReducedNorm_nonneg _) (absReducedNorm_int θ)).trans_lt (p i)).trans (h.int_eq u)
  have z0 : (ofM z : B) ≠ 0 := fun e => by simp [e] at o
  have k : c * frob z - z = algebraMap F M (Algebra.norm F c - 1) * θ := by
    convert Finset.sum_range_sub (fun i => a i * (frob ^ i) θ) n using 1
    · simp only [z, map_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun i _ => by simp [-AlgEquiv.coe_pow, a, Finset.prod_range_succ', pow_succ']; ring
    · rw [frob_pow_n]; simp [a, norm_eq_prod_frob, sub_mul]
  refine ⟨⁅Units.mk0 _ z0, Units.mk0 (gen : B) gen_ne_zero⁆, Subgroup.commutator_mem_commutator trivial trivial, ?_⟩
  have q : (ofM (frob z) : B) = gen * ofM z * gen⁻¹ := by rw [gen_mul, mul_inv_cancel_right₀ gen_ne_zero]
  rw [← mul_one (absReducedNorm v _), ← (s frob z).trans o, ← map_mul, sub_mul, show ⁅Units.mk0 _ z0, Units.mk0 (gen : B) gen_ne_zero⁆.1 * ofM (frob z) = ofM z by
    simp [q, commutatorElement_def, mul_assoc, gen_ne_zero, z0], ← map_mul, ← map_sub, k, map_mul, map_mul, AlgHom.commutes, absReducedNorm_algebraMap]
  exact mul_le_of_le_one_right (by positivity) (absReducedNorm_int θ)

variable (B) in
def basic : Subgroup Bˣ := commutator Bˣ ⊔ (Units.map (ofM (B := B)).toMonoidHom).range

theorem one_add {y : B} (l : absReducedNorm v y < 1) : absReducedNorm v (1 + y) = 1 := (h.eq_of_lt (x := 1) (by simpa)).trans (map_one _)

theorem improve {y : B} (z : y ≠ 0) (l : absReducedNorm v y < 1) : ∃ g ∈ basic B, absReducedNorm v (1 + y - g.1) < absReducedNorm v y := by
  obtain ⟨c, i, k⟩ := h.exists_term z
  have e := h.eq_of_lt k
  obtain rfl | o := eq_or_ne i 0
  · simp only [Fin.val_zero, pow_zero, mul_one] at k e
    refine ⟨_, Subgroup.mem_sup_right ⟨.mk0 (1 + c) fun q => ?_, rfl⟩, by simpa⟩
    simp [← e, eq_neg_of_add_eq_zero_right q] at l
  obtain ⟨ζ, u⟩ := Inert.exists_sum h.pnorm (Pi.single 0 1 - Pi.single i.1 1) (by
    rw [Pi.sub_apply, Pi.single_eq_same, Pi.single_eq_of_ne' (Fin.val_ne_zero_iff.2 o), sub_zero]; exact (isMaximal h.pnorm).isPrime.one_notMem)
  simp only [Pi.sub_apply, sub_mul, Finset.sum_sub_distrib, Pi.single_apply, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_range, i.2,
    Nat.succ_pos, ite_true, pow_zero, one_smul] at u
  replace u : absReducedNorm v (ofM (ζ - (frob ^ i.1) ζ) : B) = 1 := by
    rw [← h.int_eq u, show ((ζ - frob ^ i.1 • ζ : 𝓞 M) : M) = ζ - (frob ^ i.1) ζ from rfl]
  have d : (ζ : M) - (frob ^ i.1) ζ ≠ 0 := fun q => by rw [q] at u; simp at u
  have z0 : (ofM (ζ : M) : B) ≠ 0 := (map_ne_zero _).2 fun q => by simp [q] at d
  obtain ⟨w, p, q⟩ : ∃ w : B, absReducedNorm v w < 1 ∧ ofM (ζ : M) * w = (w + ofM c * gen ^ i.1) * ofM (ζ : M) := by
    refine ⟨ofM ((frob ^ i.1) ζ / (ζ - (frob ^ i.1) ζ)) * (ofM c * gen ^ i.1), ?_, ?_⟩
    · rw [map_mul, e, map_div₀, map_div₀, u, div_one]; exact (mul_le_of_le_one_left (absReducedNorm_nonneg _) (by
        rw [show (frob ^ i.1) ζ = (frob ^ i.1 • ζ : 𝓞 M) from rfl]; exact absReducedNorm_int _)).trans_lt l
    · simp only [add_mul, mul_assoc, gen_pow_mul]
      simp only [← mul_assoc, ← add_mul, ← map_mul, ← map_add]
      congr 2; field_simp; ring
  generalize (ofM c * gen ^ i.1 : B) = t at k e q
  have w0 : 1 + w ≠ 0 := fun q => by simpa [q] using h.one_add p
  refine ⟨⁅Units.mk0 _ z0, Units.mk0 _ w0⁆, Subgroup.mem_sup_left (Subgroup.commutator_mem_commutator trivial trivial), ?_⟩
  refine (congrArg (absReducedNorm v) ?_).trans_lt (h.add_lt k (y := t * w * (1 + w)⁻¹) (by simpa [e, h.one_add p] using mul_lt_of_lt_one_right (absReducedNorm_pos z) p))
  apply mul_right_cancel₀ w0
  simp only [commutatorElement_def, Units.val_mul, Units.val_inv_eq_inv_val, Units.val_mk0, sub_mul, add_mul, inv_mul_cancel_right₀ w0]
  rw [mul_add (ofM _), q]; simp only [add_mul, mul_inv_cancel_right₀ z0, mul_one, one_mul, mul_inv_cancel₀ z0, mul_add]; abel

theorem exists_basic {x : B} (e : absReducedNorm v x = 1) (k : ℕ) : ∃ g ∈ basic B, absReducedNorm v (x - g.1) < (GaussianFoundations.Ideles.pnorm v : ℝ)⁻¹ ^ k := by
  induction k with
  | zero =>
    obtain ⟨c, i, k⟩ := h.exists_term (x := x) (by rintro rfl; simp at e)
    have q := h.eq_of_lt k
    obtain rfl : 0 = i := h.eq_of_terms (d := c) one_ne_zero (by rw [q, e]; simp)
    exact ⟨_, Subgroup.mem_sup_right ⟨.mk0 c (by rintro rfl; simp at k), rfl⟩, by simpa [e] using k⟩
  | succ k p =>
    obtain ⟨g, m, l⟩ := p
    have := pnorm_pos v
    obtain z | z := eq_or_ne (x - g) 0
    · exact ⟨g, m, by rw [z, map_zero]; positivity⟩
    have o := l.trans_le (pow_le_one₀ (by positivity) (inv_le_one_of_one_le₀ (one_lt_pnorm' v).le))
    have u := (h.eq_of_lt (o.trans_eq e.symm)).trans e
    obtain ⟨g', m', p⟩ := h.improve (y := g.1⁻¹ * (x - g)) (by simpa) (by simpa [u])
    replace p : absReducedNorm v (x - (g * g').1) < absReducedNorm v (x - g) := by
      simpa only [← map_mul, mul_sub, mul_add, mul_one, mul_inv_cancel_left₀ g.ne_zero, add_sub_cancel, Units.val_mul] using
        mul_lt_mul_of_pos_left p (absReducedNorm_pos (v := v) g.ne_zero)
    refine ⟨_, mul_mem m m', ?_⟩
    rw [← div_lt_one (absReducedNorm_pos z), ← map_div₀, absReducedNorm_eq, norm_lt_one_iff, ← absReducedNorm_eq, map_div₀, div_le_iff₀ (absReducedNorm_pos z)] at p
    rw [pow_succ']; exact p.trans_lt (by gcongr)

theorem mem_closure {x : (Alg B K)ˣ} (e : reducedNorm₂ x.1 = 1) : x ∈ closure (commutator (Alg B K)ˣ : Set _) := by
  rw [IsOpenUnits.isOpenEmbedding_unitsVal.isEmbedding.closure_eq_preimage_closure_image]
  refine mem_closure_iff_nhds.2 fun V m => ?_
  obtain ⟨U, u, W, w, s⟩ := mem_nhds_prod_iff.1 (continuous_sub.tendsto' (x.1, 0) _ (sub_zero _) m)
  obtain ⟨ε, p, q⟩ := (Metric.nhds_basis_ball.comap _).mem_iff.1 (h.tendsto w)
  have c : Continuous fun y : Alg B K => ‖reducedNorm₂ y - 1‖ ^ n := by fun_prop
  obtain ⟨y, u, a, b⟩ := Alg.denseRange_local.mem_nhds <| inter_mem u <| inter_mem ((c.tendsto' _ 0 (by simp [e])).eventually_lt_const p) <|
    ((IsUltrametricDist.isOpen_sphere 0 one_ne_zero).preimage continuous_reducedNorm₃).mem_nhds (by simp [e])
  replace b : absReducedNorm v y = 1 := (absReducedNorm_eq y).trans (mem_sphere_zero_iff_norm.1 b)
  obtain ⟨η, p', q'⟩ := (Metric.nhds_basis_ball.comap _).eventually_iff.1 <|
    ((c.tendsto _).comp (h.tendsto.const_sub (Alg.of K y))).eventually_lt_const (u := ε) (by rwa [sub_zero])
  obtain ⟨k, l⟩ := exists_pow_lt v (lt_min one_pos (lt_min p p'))
  obtain ⟨g, m₀, k⟩ := h.exists_basic b k
  obtain ⟨k, l, l'⟩ := (lt_min_iff.1 (k.trans l)).imp_right lt_min_iff.1
  obtain ⟨g, m, _, ⟨d, rfl⟩, rfl⟩ := Subgroup.mem_sup_of_normal_left.1 m₀
  have o : baseReducedNorm g.1 = 1 := congrArg Units.val (Abelianization.commutator_subset_ker (Units.map baseReducedNorm) m)
  have o' : absReducedNorm v g.1 = 1 := by simp [absReducedNorm_apply, o]
  have r {y : B} {r} (l : absReducedNorm v y < r) : y ∈ absReducedNorm v ⁻¹' Metric.ball 0 r := by simpa [abs_of_nonneg (absReducedNorm_nonneg y)]
  obtain ⟨g', m', t⟩ := h.hilbert (c := d) (by simpa [o', b] using h.eq_of_lt (k.trans_eq b.symm))
  replace t := t.trans_lt (b := abv v _ ^ n) (c := ε) (by simpa [o, abv_apply] using q' (r l'))
  refine ⟨Alg.of K (g * g').1, ?_, Alg.unitOf K (g * g'), ?_, rfl⟩
  · simpa [mul_sub] using s (Set.mk_mem_prod u (q (r (h.add_lt l (y := g * (ofM d.1 - g'.1)) (by rwa [map_mul, o', one_mul])))))
  · exact (QuotientGroup.eq_one_iff _).1 (Abelianization.commutator_subset_ker (Abelianization.of.comp (Alg.unitOf K)) (mul_mem m m'))

theorem exists_norm_near {b : K} (e : ‖b‖ = 1) (k : ℕ) : ∃ c : M, ‖algebraMap F K (Algebra.norm F c) - b‖ ≤ (GaussianFoundations.Ideles.pnorm v : ℝ)⁻¹ ^ (k + 1) := by
  have r := inv_pos.2 (pnorm_pos v)
  have o := inv_lt_one_of_one_lt₀ (one_lt_pnorm' v)
  induction k with
  | zero =>
    obtain ⟨a, p⟩ := exists_int_near v e.le one_pos
    exact (exists_norm h.pnorm a).imp fun c q => (norm_lt_one_iff.1 (norm_sub_lt (by rwa [abv_apply, map_sub] at q) p)).trans_eq (by simp)
  | succ k p =>
    obtain ⟨c, p⟩ := p
    generalize (GaussianFoundations.Ideles.pnorm v : ℝ)⁻¹ = ρ at *
    obtain ⟨θ, u⟩ := Inert.exists_sum h.pnorm 1 (isMaximal h.pnorm).isPrime.one_notMem
    obtain ⟨T, t⟩ : ∃ T : 𝓞 F, algebraMap _ (𝓞 M) T = ∑ i ∈ .range n, frob ^ i • θ := ⟨⟨Algebra.trace F M θ, Algebra.isIntegral_trace θ.2⟩,
      RingOfIntegers.ext ((trace_eq_sum_frob θ).trans (map_sum (algebraMap (𝓞 M) M) (fun i => frob ^ i • θ) _).symm)⟩
    replace u : ‖algebraMap F K T‖ = 1 := (norm_int_le v T).antisymm (not_lt.1 ((mem_ideal v).not.1 (by simpa [t] using u)))
    have a : ‖algebraMap F K (Algebra.norm F c)‖ = 1 := by
      rw [IsUltrametricDist.norm_eq_of_add_norm_lt_max (y := -b) (lt_max_of_lt_right _), norm_neg, e]
      rw [norm_neg, e, ← sub_eq_add_neg]; exact p.trans_lt (pow_lt_one₀ r.le o k.succ_ne_zero)
    obtain ⟨y, q⟩ := mul_left_surjective₀ (mul_ne_zero (norm_pos_iff.1 (a ▸ one_pos)) (norm_pos_iff.1 (u ▸ one_pos))) (b - algebraMap F K (Algebra.norm F c))
    rw [norm_sub_rev, ← q, norm_mul, norm_mul, a, u, one_mul, one_mul] at p
    obtain ⟨s, l⟩ := exists_int_near v (p.trans (pow_le_one₀ r.le o.le)) (pow_pos r (k + 1 + 1))
    obtain ⟨w, d⟩ : s ^ 2 ∣ RingOfIntegers.norm F (1 + algebraMap _ _ s * θ) - 1 - s * T := by
      rw [← Ideal.mem_span_singleton, ← Ideal.comap_map_eq_self_of_faithfullyFlat (B := 𝓞 M) (.span {s ^ 2}), Ideal.mem_comap, Ideal.map_span,
        Set.image_singleton, Ideal.mem_span_singleton, map_sub, map_sub, map_one, map_mul, map_pow, t,
        show algebraMap _ (𝓞 M) (RingOfIntegers.norm F (1 + algebraMap _ _ s * θ)) = ∏ i ∈ .range n, (1 + algebraMap _ _ s * frob ^ i • θ) from
          RingOfIntegers.ext ((norm_eq_prod_frob _).trans (.symm ((map_prod (algebraMap (𝓞 M) M) _ _).trans (Finset.prod_congr rfl fun i _ =>
            show 1 + algebraMap F M s * (frob ^ i) θ = (frob ^ i) (1 + algebraMap F M s * θ) by rw [map_add, map_one, map_mul, AlgEquiv.commutes]))))]
      generalize n = j, algebraMap _ (𝓞 M) s = s
      induction j with
      | zero => simp
      | succ j d =>
        obtain ⟨w, d⟩ := d
        rw [Finset.prod_range_succ, Finset.sum_range_succ]
        exact ⟨w * (1 + s * frob ^ j • θ) + (∑ i ∈ .range j, frob ^ i • θ) * frob ^ j • θ, by linear_combination (1 + s * frob ^ j • θ) * d⟩
    replace d := congrArg (fun x : 𝓞 F => algebraMap F K x) d
    simp only [RingOfIntegers.coe_eq_algebraMap, map_sub, map_one, map_mul, map_pow] at d
    refine ⟨c * (1 + algebraMap _ _ s * θ : 𝓞 M), ?_⟩
    have b : ‖algebraMap F K s‖ ≤ ρ ^ (k + 1) := by
      simpa only [sub_sub_cancel] using (norm_sub_le_max _ _).trans (max_le p (l.le.trans (pow_le_pow_of_le_one r.le o.le (by omega))))
    have := (norm_sub_le_max (algebraMap F K s ^ 2 * algebraMap F K w) (algebraMap F K T * (y - algebraMap F K s))).trans (max_le (c := ρ ^ (k + 1 + 1))
      (by grw [norm_mul, norm_int_le v w, mul_one, norm_pow, b, ← pow_mul]; exact pow_le_pow_of_le_one r.le o.le (by omega)) (by rw [norm_mul, u, one_mul]; exact l.le))
    rw [← one_mul ‖_‖, ← a, ← norm_mul] at this
    convert this using 2
    rw [map_mul, map_mul, ← RingOfIntegers.coe_norm]; linear_combination algebraMap F K (Algebra.norm F c) * d + q

theorem reducedNorm_surjective : Surjective (reducedNorm₂ (B := B) (R := K)) := fun b => by
  have u {b : K} (e : ‖b‖ = 1) : b ∈ reducedNorm₂ '' {x : Alg B K | ‖reducedNorm₂ x‖ ≤ 1} :=
    (h.isCompact_norm_reducedNorm_le_one.image continuous_reducedNorm₃).isClosed.closure_subset <| Metric.mem_closure_iff.2 fun ε p => by
      obtain ⟨k, l⟩ := exists_pow_lt v (lt_min p one_pos)
      obtain ⟨c, q⟩ := h.exists_norm_near e k
      replace q := lt_min_iff.1 ((q.trans (pow_le_pow_of_le_one (by positivity) (inv_le_one_of_one_le₀ (one_lt_pnorm' v).le) k.le_succ)).trans_lt l)
      rw [← reducedNorm_ofSubfield_eq_norm (B := B), ← reducedNorm_of₂] at q
      exact ⟨_, ⟨Alg.of K (ofM c), by simpa only [sub_add_cancel] using! (IsUltrametricDist.norm_add_le_max _ _).trans (max_le q.2.le e.le), rfl⟩,
        (dist_eq_norm' ..).trans_lt q.1⟩
  obtain rfl | z := eq_or_ne b 0
  · exact ⟨0, by simp⟩
  obtain ⟨k, e⟩ := exists_norm_eq_zpow z
  obtain ⟨s, q⟩ := h.absReducedNorm_gen
  obtain ⟨y, p⟩ : ∃ y : Alg B K, ‖reducedNorm₂ y‖ = ‖b‖ := ⟨Alg.of K (gen ^ (s.1 * k)), by
    rw [← absReducedNorm_eq, map_zpow₀, q, ← zpow_mul, ← mul_assoc, Int.units_coe_mul_self, one_mul, e, h.pnorm]⟩
  obtain ⟨x, -, e⟩ := u (b := b / reducedNorm₂ y) (by rw [norm_div, p, div_self (norm_ne_zero_iff.2 z)])
  exact ⟨x * y, by rw [map_mul, e, div_mul_cancel₀ _ (by rwa [← norm_ne_zero_iff, p, norm_ne_zero_iff])]⟩

end Ramified

theorem Alg.mem_closure_commutator {x : (Alg B K)ˣ} (h : reducedNorm₂ x.1 = 1) : x ∈ closure (commutator (Alg B K)ˣ : Set _) := by
  refine (split_or_ramified B v).elim (fun ⟨ρ⟩ => subset_closure ((QuotientGroup.eq_one_iff x).1 ?_)) (·.mem_closure h)
  exact (congrArg _ (Units.ext (ρ.symm_apply_apply x).symm)).trans <| SLn.map_eq_one
    (Abelianization.of.comp ((Units.map ρ.symm.toMonoidHom).comp Matrix.SpecialLinearGroup.toGL)) ⟨ρ x, (det_algEquiv ρ x).trans h⟩

theorem reducedNorm_surjective_place₂ (v : Place F) : Surjective (reducedNorm₂ (B := B) (R := v.adicCompletion F)) :=
  (split_or_ramified B v).elim (fun ⟨ρ⟩ a => ⟨ρ.symm (.diagonal (Pi.mulSingle 0 a)), by simp [← det_algEquiv ρ]⟩) (·.reducedNorm_surjective)

end SteinbergForms
