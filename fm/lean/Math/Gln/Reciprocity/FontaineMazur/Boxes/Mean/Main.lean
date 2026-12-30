import Gln.Reciprocity.FontaineMazur.Boxes.Mean.MarkedClasses
import Gln.Reciprocity.FontaineMazur.Boxes.Mean.Recurrence
import Gln.Reciprocity.FontaineMazur.Boxes.Mean.BoundedRecurrences
import Gln.Reciprocity.FontaineMazur.Boxes.Mean.SquareRoots
import Gln.Reciprocity.FontaineMazur.Boxes.Mean.TateLattice
import Gln.Reciprocity.FontaineMazur.Boxes.Mean.TestFunctions

noncomputable section

open Filter Topology NumberField Polynomial FontaineMazurTheory.Boxes.Mean

namespace FontaineMazurTheory.Boxes.Trace

variable {Γ : Type} [Group Γ] {B : Base} {W : FrobeniusSetting Γ} (T : Trace W B) (ι : InfinitePlace B.E)

def complexPoly (q : ℕ) : ℂ[X] := ((T.poly q).map (algebraMap _ B.E)).map (B.embedding ι)

structure IsSplit (q : ℕ) : Prop where
  exists_frob : ∃ φ, W.IsFrob q φ
  mem : ∀ φ, W.IsFrob q φ → φ ∈ T.level 1
  noOppositeRoots : ∀ z, (T.complexPoly ι q).IsRoot z → (T.complexPoly ι q).IsRoot (-z) → z = 0

structure MeanSetting (a : ℕ → ℂ) : Prop where
  bounded : ∃ A, ∀ p, ‖a p‖ ≤ A
  value : ∀ {p φ}, W.IsFrob p φ → B.emb (T.value φ) ι = √p ^ T.w • a p
  stages : ∀ n, ∃ S : W.Stage, S.level ≤ T.level n ∧ S.HasVariation
  split : ∃ᶠ q in atTop, T.IsSplit ι q

variable {T ι} {a : ℕ → ℂ} {q : ℕ} {K : ℝ} {κ c : ℝ → ℂ} {𝒰 : Ultrafilter ℝ}

theorem sqrt_pow_eq_rpow (p w : ℕ) : √p ^ w = (p : ℝ) ^ (w / 2 : ℝ) := by
  rw [Real.rpow_div_two_eq_sqrt _ p.cast_nonneg, Real.rpow_natCast]

theorem sqrt_pow_sq (p w : ℕ) : ((√p ^ w : ℝ) : ℂ) ^ 2 = (p ^ w : ℕ) := by
  rw [← Complex.ofReal_pow, pow_right_comm, Real.sq_sqrt p.cast_nonneg]; simp

namespace IsSplit

variable (hq : T.IsSplit ι q)
include hq

theorem prime : q.Prime := W.prime_of_isFrob hq.exists_frob.choose_spec

theorem sqrt_ne_zero : ((√q ^ T.w : ℝ) : ℂ) ≠ 0 := by simp [hq.prime.ne_zero]

theorem natDegree_lt : (T.complexPoly ι q).natDegree < T.degree + 1 :=
  Nat.lt_succ_of_le (natDegree_map_le.trans (natDegree_map_le.trans (T.natDegree_poly hq.exists_frob.choose_spec).le))

theorem isAlgebraic {z : ℂ} (root : (T.complexPoly ι q).IsRoot z) : IsAlgebraic ℚ z := by
  let _ := (B.embedding ι).toAlgebra
  exact (isIntegral_trans (R := ℚ) (A := B.E) z
    ⟨_, (T.monic hq.exists_frob.choose_spec).map (algebraMap _ B.E), (eval_map _ _).symm.trans root⟩).isAlgebraic

end IsSplit

namespace MeanSetting

variable (h : T.MeanSetting ι a)
include h

theorem exists_stage {L : AdicRep Γ B} (le : ∀ N, ∃ n, T.level n ≤ L.kernel N) (N : ℕ) :
    ∃ S : W.Stage, S.level ≤ L.kernel N ∧ S.HasVariation :=
  let ⟨n, le⟩ := le N
  (h.stages n).imp fun _ hS => ⟨hS.1.trans le, hS.2⟩

theorem isRealVector : (T.reader T.marked).IsRealVector W ι (T.w / 2) fun _ => a :=
  ⟨h.bounded.imp fun _ le _ => le, fun _ _ _ => rfl, Submodule.subset_span ⟨T.vec,
    T.exists_bound_le_pow.imp fun _ le p φ hφ _ => ⟨T.value φ, by simp [T.algebraMap_value hφ],
      (T.norm_value_le hφ).trans (le p (W.prime_of_isFrob hφ)), by rw [h.value hφ, sqrt_pow_eq_rpow]⟩⟩⟩

theorem recurrence (hκ : IsKernel K κ) (le : ↑𝒰 ≤ (atTop : Filter ℝ))
    (lim : ∀ u, Tendsto (fun x => smoothMean κ a (x + u)) 𝒰 (𝓝 (c u))) (hq : T.IsSplit ι q) (u : ℝ) :
    ∑ j ∈ Finset.range (T.degree + 1),
      (T.complexPoly ι q).coeff j * (((√q ^ T.w : ℝ) : ℂ) ^ j * c (u + j * Real.log q)) = 0 := by
  have marked : (T.reader T.marked).weight (T.marked ⟨0, T.rank_pos⟩) ≠ 0 := by
    rw [reader_weight_eq_markWeight, markWeight, if_pos ⟨⟨0, T.rank_pos⟩, by simp⟩]
    exact mod_cast Subgroup.FiniteIndex.index_ne_zero
  have stages := h.exists_stage (L := T.rep) fun N => ⟨N + 1, by
    rw [AdicRep.kernel_eq_inf_congruence]
    exact le_inf (T.level_anti (Nat.le_add_left 1 N)) fun _ hk => (T.level_anti N.le_succ hk).1.1⟩
  have zero := h.isRealVector.tendsto_recurrence (T.isBalanced T.isBasis_marked) (T.isIntegral _) stages hq.prime
    (W.good_of_isFrob hq.exists_frob.choose_spec) hq.mem (n := T.degree + 1) (c := (T.poly q).coeff)
    (fun φ hφ f => by
      have := LinearMap.congr_fun (T.aeval_poly hφ) f
      rw [aeval_eq_sum_range, (T.monic hφ).natDegree_map, T.natDegree_poly hφ] at this
      simpa only [← map_pow, LinearMap.sum_apply, LinearMap.smul_apply, coeff_map, LinearMap.zero_apply] using this)
    hκ marked
  refine tendsto_nhds_unique (tendsto_finsetSum _ fun j _ => ((lim _).const_mul _).const_mul _)
    (((zero.comp (tendsto_atTop_add_const_right _ u tendsto_id)).mono_left le).congr fun x =>
      Finset.sum_congr rfl fun j _ => ?_)
  have : Real.exp (T.w / 2 * (j * Real.log q)) = (√q ^ T.w) ^ j := by
    rw [sqrt_pow_eq_rpow, Real.rpow_def_of_pos (mod_cast hq.prime.pos), ← Real.exp_nat_mul]
    congr 1; ring
  simp [meanSlope, this, complexPoly, Base.emb_apply, add_assoc]

theorem exists_constant (hκ : IsKernel K κ) (le : ↑𝒰 ≤ (atTop : Filter ℝ)) :
    ∃ m, ∀ u, Tendsto (fun x => smoothMean κ a (x + u)) 𝒰 (𝓝 m) := by
  obtain ⟨A, bounded⟩ := h.bounded
  obtain ⟨c, C, cont, hC, lim⟩ := exists_limit hκ bounded 𝒰
  refine ⟨c 0, fun u => eq_of_recurrences cont hC (h.split.mono fun q hq => ?_) u ▸ lim u⟩
  have ne := hq.sqrt_ne_zero
  have alg : IsAlgebraic ℚ ((√q ^ T.w : ℝ) : ℂ) := .of_pow two_pos (sqrt_pow_sq q T.w ▸ isAlgebraic_nat _)
  have sum := h.recurrence hκ le lim hq
  generalize ((√q ^ T.w : ℝ) : ℂ) = r at ne alg sum
  refine ⟨hq.prime, (T.complexPoly ι q).comp (.C r * X), ?_, fun z root => ?_, funext fun u => ?_⟩
  · exact mt (comp_C_mul_X_eq_zero_iff (mem_nonZeroDivisors_of_ne_zero ne)).1
      (((T.monic hq.exists_frob.choose_spec).map _).map _).ne_zero
  · simpa [ne] using alg.inv.mul (hq.isAlgebraic (z := r * z) (by simpa using root))
  · rw [aeval_comp, map_mul, aeval_C, aeval_X, ← Algebra.smul_def, aeval_eq_sum_range' hq.natDegree_lt]
    simpa [_root_.smul_pow, shift_pow] using sum u

theorem eq_zero_of_odd (odd : Odd T.w) (hκ : IsKernel K κ) (le : ↑𝒰 ≤ (atTop : Filter ℝ)) {m : ℂ}
    (lim : ∀ u, Tendsto (fun x => smoothMean κ a (x + u)) 𝒰 (𝓝 m)) : m = 0 := by
  obtain ⟨q, hq, no⟩ := (h.split.and_eventually (eventually_not_isSquare (E := B.E))).exists
  have sum := h.recurrence (c := fun _ => m) hκ le lim hq 0
  simp only [← mul_assoc, ← Finset.sum_mul, ← eval_eq_sum_range' hq.natDegree_lt] at sum
  refine (mul_eq_zero.1 sum).resolve_left fun root => hq.sqrt_ne_zero <| hq.noOppositeRoots _ root <|
    isRoot_neg (B.embedding ι) (d := (q ^ T.w : ℕ)) (fun ⟨y, e⟩ => no hq.prime ?_)
      (by rw [sqrt_pow_sq, map_natCast]) root
  obtain ⟨k, hk⟩ := odd
  have ne : (q : B.E) ≠ 0 := mod_cast hq.prime.ne_zero
  refine ⟨y / q ^ k, ?_⟩
  rw [div_mul_div_comm, ← e, hk, eq_div_iff (by simp [ne])]
  push_cast; ring

theorem eq_zero_of_even {β : ℕ} (even : T.w = 2 * β) (no : T.tate β ∉ T.lattice.hull.space) (hκ : IsKernel K κ)
    {I : ℂ} (ne : I ≠ 0) (const : ∀ c, Tendsto (fun x => smoothMean κ (fun _ => c) x) atTop (𝓝 (I * c)))
    (le : ↑𝒰 ≤ (atTop : Filter ℝ)) {m : ℂ} (lim : ∀ u, Tendsto (fun x => smoothMean κ a (x + u)) 𝒰 (𝓝 m)) :
    m = 0 := by
  by_contra hm
  obtain ⟨A, bounded⟩ := h.bounded
  obtain ⟨q, ⟨φ, hφ⟩, -⟩ := h.split.exists
  obtain ⟨L, R, a', real, balanced, integral, levels, marked, g, other⟩ := T.exists_tateVector no hφ (ι := ι) bounded
    (fun hφ => by rw [h.value hφ, even, pow_mul]; simp) (-m / I)
  have pos := norm_pos_iff.2 hm
  obtain ⟨ε, hε, small⟩ := real.exists_norm_lt_of_marked balanced integral (h.exists_stage levels) hκ g (half_pos pos)
  have tate := const (-m / I)
  rw [mul_div_cancel₀ _ ne] at tate
  have zero := eventually_norm_le (l := 𝒰)
    (hκ.norm_smoothMean_sub_le (a := fun p => a p + -m / I) fun p => norm_add_le_of_le (bounded p) le_rfl)
    (fun u => by
      simpa [hκ.smoothMean_add_right] using
        (lim u).add ((tate.comp (tendsto_atTop_add_const_right _ u tendsto_id)).mono_left le)) hε
  have : ‖-m‖ ≤ ‖m‖ / 2 := le_of_tendsto (tate.mono_left le).norm <| by
    filter_upwards [zero, small.filter_mono le] with x zero small
    rw [← other]
    exact (small fun g hg => by rwa [marked g hg]).le
  linarith [norm_neg m]

theorem hasMean_zero (no : ∀ β, T.w = 2 * β → T.tate β ∉ T.lattice.hull.space) : Character.HasMean a 0 := by
  obtain ⟨A, bounded⟩ := h.bounded
  refine hasMean_zero_of_smooth bounded fun D smooth compact ne => (tendsto_iff_ultrafilter _ _ _).2 fun 𝒰 le => ?_
  obtain ⟨K, hκ⟩ := exists_isKernel smooth compact
  obtain ⟨m, lim⟩ := h.exists_constant hκ le
  obtain rfl : m = 0 := by
    obtain ⟨β, even | odd⟩ := T.w.even_or_odd'
    · exact h.eq_zero_of_even even (no β even) hκ (Complex.ofReal_ne_zero.2 ne) (fun c => by
        simpa using hasMean_iff_smoothMean.1 (.const c) D smooth.continuous compact) le lim
    · exact h.eq_zero_of_odd ⟨β, odd⟩ hκ le lim
  simpa using lim 0

end MeanSetting

end FontaineMazurTheory.Boxes.Trace
