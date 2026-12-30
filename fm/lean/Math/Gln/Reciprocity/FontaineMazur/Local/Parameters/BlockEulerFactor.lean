import Gln.Reciprocity.FontaineMazur.Local.Parameters.HaarMean
import Gln.Reciprocity.FontaineMazur.Character.Trace.Basic

noncomputable section

open Filter Topology MeasureTheory Polynomial
open scoped ComplexConjugate

namespace FontaineMazurTheory.Local.Parameters

section Matrices

variable {ι : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι] {A : Matrix ι ι ℂ} {x : ℂ} {n : ℕ}

theorem eval_root_eq_zero {q : ℂ[X]} (h : aeval A q = 0) (m : x ∈ A.charpoly.roots) : q.eval x = 0 := by
  simpa [h] using spectrum.subset_polynomial_aeval A q ⟨x, Matrix.mem_spectrum_iff_isRoot_charpoly.2 (isRoot_of_mem_roots m), rfl⟩

omit [Nonempty ι] in
theorem card_roots_charpoly (A : Matrix ι ι ℂ) : A.charpoly.roots.card = Fintype.card ι := by
  rw [IsAlgClosed.card_roots_eq_natDegree, Matrix.charpoly_natDegree_eq_dim]

theorem re_trace_lt (pos : 0 < n) (h : A ^ n = 1) (ne : A ≠ 1) : A.trace.re < Fintype.card ι := by
  have unit x (m : x ∈ A.charpoly.roots) : ‖x‖ = 1 := Complex.norm_eq_one_of_pow_eq_one
    (by have := eval_root_eq_zero (A := A) (q := X ^ n - 1) (by simp [h]) m; simpa [sub_eq_zero] using this) pos.ne'
  obtain ⟨x, m, e⟩ : (0 : ℂ) ∈ (eval · (∑ i ∈ .range n, X ^ i)) '' spectrum ℂ A := by
    rw [← spectrum.map_polynomial_aeval_of_nonempty _ _ (spectrum.nonempty_of_isAlgClosed_of_finiteDimensional ℂ A), spectrum.zero_mem_iff]
    exact fun u => ne (sub_eq_zero.1 (u.mul_right_eq_zero.1 (by simp [geom_sum_mul, h])))
  replace m := (mem_roots A.charpoly_monic.ne_zero).2 (Matrix.mem_spectrum_iff_isRoot_charpoly.1 m)
  have le x m := (Complex.re_le_norm x).trans (unit x m).le
  have := Multiset.sum_lt_sum (f := Complex.re) (g := fun _ => 1) le ⟨x, m, (le x m).lt_of_ne fun k => by
    obtain rfl : x = 1 := Complex.ext k (Complex.abs_re_eq_norm.1 (by simp [k, unit x m]))
    simp [pos.ne'] at e⟩
  rw [A.trace_eq_sum_roots_charpoly]
  exact (map_multiset_sum Complex.reAddGroupHom _).trans_lt (by simpa [card_roots_charpoly] using this)

end Matrices

theorem clebschGordan_geom_sum (x : ℂ) (a b : ℕ) :
    ∑ k ∈ .range (min a b + 1), x ^ k * ∑ m ∈ .range (a + b - 2 * k + 1), x ^ m =
      (∑ m ∈ .range (a + 1), x ^ m) * ∑ m ∈ .range (b + 1), x ^ m := by
  induction a generalizing b with
  | zero => simp
  | succ a ih =>
    rcases b with _ | b; · simp
    have e k : a + 1 + (b + 1) - 2 * (k + 1) = a + b - 2 * k := by omega
    rw [Nat.succ_min_succ, Finset.sum_range_succ']
    simp only [e, pow_succ', mul_assoc, ← Finset.mul_sum, ih]
    rw [show a + 1 + (b + 1) - 2 * 0 + 1 = b + 1 + 1 + (a + 1) by omega, Finset.sum_range_add _ (b + 1 + 1),
      geom_sum_succ (n := a + 1), Finset.sum_range_succ _ (b + 1)]
    simp only [pow_add, ← Finset.mul_sum]
    ring

namespace Block

variable {Ω : Type} [Field Ω] [CharZero Ω] {p : Nat.Primes} {𝔓 : PrimeAbove Ω p} (a b : Block 𝔓) {i j : ℕ} {φ : 𝔓.group} {x : ℂ}

theorem cast_ne_zero (p : Nat.Primes) : ((p : ℕ) : ℂ) ≠ 0 := mod_cast p.2.ne_zero

theorem scale_ne_zero (m : ℕ) : a.scale m ≠ 0 := by simp [scale, p.2.ne_zero]

theorem scale_eq (m : ℕ) : a.scale m = a.scale 0 * (p : ℕ) ^ m := by
  rw [scale, scale, ← Complex.cpow_natCast, ← Complex.cpow_add _ _ (cast_ne_zero p)]; congr 1; push_cast; ring

theorem norm_scale (m : ℕ) : ‖a.scale m‖ = ((p : ℕ) : ℝ) ^ (m - a.power / 2 - a.shift.re) := by
  simp [scale, Complex.norm_natCast_cpow_of_pos p.2.pos]

theorem scale_mirror : (p : ℕ) / conj (a.mirror.scale 0) = a.scale (a.power + 1) := by
  have e (z : ℂ) : conj (((p : ℕ) : ℂ) ^ z) = (p : ℕ) ^ conj z := by
    rw [Complex.cpow_conj _ _ (by simp [Complex.natCast_arg, Real.pi_ne_zero.symm]), Complex.conj_natCast]
  rw [div_eq_iff (by simpa using a.mirror.scale_ne_zero 0), scale, scale, e, ← Complex.cpow_add _ _ (cast_ne_zero p)]
  refine (Complex.cpow_one _).symm.trans (congrArg _ ?_)
  simp [mirror, map_ofNat]; ring

theorem traceOn_eq (j φ) : a.traceOn (a.power + 1) j φ =
    (a.rep φ).trace * a.scale 0 ^ j * ∑ m ∈ .range (a.power + 1), (((p : ℕ) : ℂ) ^ j) ^ m := by
  rw [traceOn, min_self, mul_assoc, Finset.mul_sum _ _ (_ ^ j)]
  congr! 2 with m
  rw [a.scale_eq m]; ring

theorem sum_tensor (j φ) : ((a.tensor b).map fun c => c.traceOn (c.power + 1) j φ).sum =
    a.traceOn (a.power + 1) j φ * b.traceOn (b.power + 1) j φ := by
  rw [traceOn_eq, traceOn_eq, mul_mul_mul_comm, ← clebschGordan_geom_sum, Finset.mul_sum, tensor, Multiset.map_map]
  refine Finset.sum_congr (s₁ := .range _) rfl fun k m => ?_
  have le : 2 * k ≤ a.power + b.power := by have := Finset.mem_range.1 m; omega
  have e : (a.term b k).scale 0 = a.scale 0 * b.scale k := by
    rw [scale, scale, scale, ← Complex.cpow_add _ _ (cast_ne_zero p)]; congr 1; simp only [term]; push_cast [le]; ring
  rw [Function.comp_apply, traceOn_eq, e, b.scale_eq k, show ((a.term b k).rep φ).trace = _ from Matrix.trace_kronecker (a.rep φ) (b.rep φ)]
  simp only [term]; ring

theorem tensor_mirror : a.mirror.tensor b.mirror = (a.tensor b).map (·.mirror) := by
  rw [tensor, tensor, Multiset.map_map]
  exact Multiset.map_congr rfl fun k _ => congrArg (fun s => { a.term b k with shift := s })
    (show -conj a.shift + -conj b.shift = -conj (a.shift + b.shift) by rw [map_add, neg_add])

theorem isLocallyConstant : IsLocallyConstant a.rep := (IsLocallyConstant.iff_eventually_eq _).2 fun φ => by
  filter_upwards [((continuous_const_mul φ⁻¹).tendsto' φ 1 (inv_mul_cancel φ)).eventually a.smooth] with ψ e
  rw [← mul_inv_cancel_left φ ψ, map_mul, e, mul_one]

theorem trace_conj (x φ : 𝔓.group) : (a.rep (x⁻¹ * φ * x)).trace = (a.rep φ).trace := by
  rw [map_mul, Matrix.trace_mul_comm, ← map_mul, mul_inv_cancel_left]

theorem card_roots : a.roots.card = Fintype.card a.ι := by simp [roots, card_roots_charpoly]

variable [IsGalois ℚ Ω]

theorem _root_.FontaineMazurTheory.Local.Parameters.exists_forall_pow {A : 𝔓.group → Prop} (h : ∀ᶠ φ in 𝓝 1, A φ) : ∃ n > 0, ∀ φ, A (φ ^ n) := by
  obtain ⟨U, sub, isOpen, one⟩ := eventually_nhds_iff.1 h
  obtain ⟨N, le⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one isOpen one
  exact ⟨_, Nat.pos_of_ne_zero N.toSubgroup.index_ne_zero_of_finite, fun φ => sub _ (le (N.toSubgroup.pow_index_mem φ))⟩

def mean (j : ℕ) : Matrix a.ι a.ι ℂ := .of fun x y => ∫ φ, a.rep φ x y ∂𝔓.measure j

theorem integrable (f : Matrix a.ι a.ι ℂ → ℂ) (j : ℕ) : Integrable (fun φ => f (a.rep φ)) (𝔓.measure j) :=
  PrimeAbove.integrable (a.isLocallyConstant.comp f).continuous

theorem mul_mean_apply (A : Matrix a.ι a.ι ℂ) (j x y) : (A * a.mean j) x y = ∫ φ, (A * a.rep φ) x y ∂𝔓.measure j := by
  simp only [Matrix.mul_apply]
  rw [integral_finset_sum _ fun z _ => a.integrable (A x z * · z y) j]
  simp [mean, integral_const_mul]

theorem trace_mean (j : ℕ) : (a.mean j).trace = ∫ φ, (a.rep φ).trace ∂𝔓.measure j :=
  (integral_finset_sum _ fun z _ => a.integrable (· z z) j).symm

theorem rep_mul_mean (h : HasDegree i φ) (j : ℕ) : a.rep φ * a.mean j = a.mean (i + j) := by
  ext x y
  simp only [mul_mean_apply, ← map_mul]
  exact PrimeAbove.integral_mul_left h j (a.rep · x y)

theorem frobenius_pow (j : ℕ) : a.frobenius ^ (j + 1) = a.mean (j + 1) := by
  have fin : (a.rep '' {φ | HasDegree 1 φ}).Finite := a.isLocallyConstant.range_finite.subset (Set.image_subset_range ..)
  have step j : a.frobenius * a.mean j = a.mean (j + 1) := by
    have ne := ((Set.ncard_pos fin).2 (.image _ (𝔓.exists_degree 1))).ne'
    rw [frobenius, finsum_mem_eq_finite_toFinset_sum _ fin, smul_mul_assoc, Finset.sum_mul, inv_smul_eq_iff₀ (mod_cast ne),
      Nat.cast_smul_eq_nsmul, Set.ncard_eq_toFinset_card _ fin]
    refine Finset.sum_eq_card_nsmul fun A m => ?_
    obtain ⟨φ, h, rfl⟩ := fin.mem_toFinset.1 m
    rw [a.rep_mul_mean h, add_comm]
  have fixed ι (h : HasDegree 0 ι) : a.frobenius * a.rep ι = a.frobenius := by
    rw [frobenius, smul_mul_assoc, finsum_mem_mul' _ _ fin]
    congr 1
    refine finsum_mem_eq_of_bijOn (· * a.rep ι) ((fin.injOn_iff_bijOn_of_mapsTo ?_).1
      ((Group.isUnit ι).map a.rep).mul_left_injective.injOn) fun _ _ => rfl
    rintro _ ⟨φ, k, rfl⟩
    exact ⟨_, HasDegree.mul k h, map_mul ..⟩
  induction j with
  | zero =>
    ext x y
    rw [← step, mul_mean_apply, PrimeAbove.integral_congr (g := fun _ => a.frobenius x y) fun ι h => by rw [fixed ι h]]
    simp
  | succ j ih => rw [pow_succ', ih, step]

theorem root_frobenius (m : x ∈ a.frobenius.charpoly.roots) : x = 0 ∨ ‖x‖ = 1 := by
  obtain ⟨n, pos, one⟩ := exists_forall_pow a.smooth
  obtain ⟨φ, h⟩ := 𝔓.exists_degree 1
  have e : a.frobenius ^ (n + 1) = a.frobenius ^ (0 + 1) := by
    rw [frobenius_pow, frobenius_pow]; simpa only [one, one_mul] using (a.rep_mul_mean (h.pow n) 1).symm
  have := eval_root_eq_zero (q := X * (X ^ n - 1)) (by simp [mul_sub, ← pow_succ', e]) m
  exact Or.imp_right (Complex.norm_eq_one_of_pow_eq_one · pos.ne') (by simpa [sub_eq_zero] using this)

theorem norm_root (m : x ∈ a.roots) : x = 0 ∨ ‖x‖ = ‖a.scale 0‖ := by
  obtain ⟨y, k, rfl⟩ := Multiset.mem_map.1 m
  rcases a.root_frobenius k with e | e <;> simp [e]

theorem sum_roots_pow (c : ℂ) (pos : 0 < j) :
    (a.frobenius.charpoly.roots.map fun x => (c * x) ^ j).sum = c ^ j * ∫ φ, (a.rep φ).trace ∂𝔓.measure j := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_one.2 pos
  simp only [mul_pow, Multiset.sum_map_mul_left, ← Character.Linear.trace_pow, frobenius_pow, trace_mean]

theorem powerSum_eq (pos : 0 < j) : (a.roots.map (· ^ j)).sum = a.scale 0 ^ j * ∫ φ, (a.rep φ).trace ∂𝔓.measure j := by
  rw [roots, Multiset.map_map]; exact a.sum_roots_pow _ pos

theorem mul_integral (pos : 0 < j) : (1 - ((p : ℕ) : ℂ) ^ j) * ∫ φ, a.traceOn (a.power + 1) j φ ∂𝔓.measure j =
    (a.roots.map (· ^ j)).sum - (a.mirror.roots.map fun β : ℂ => ((p : ℕ) / conj β) ^ j).sum := by
  have e : a.mirror.roots.map (fun β : ℂ => ((p : ℕ) / conj β) ^ j) = a.frobenius.charpoly.roots.map fun x => (a.scale (a.power + 1) * x) ^ j := by
    refine (Multiset.map_map ..).trans (Multiset.map_congr rfl fun x m => congrArg (· ^ j) ?_)
    rw [map_mul, ← div_div, scale_mirror]
    rcases a.root_frobenius m with e | e
    · simp [e]
    · simp [← Complex.inv_eq_conj e]
  rw [e, a.sum_roots_pow _ pos, a.powerSum_eq pos, a.scale_eq (a.power + 1)]
  simp only [traceOn_eq, integral_mul_const]
  linear_combination (∫ φ, (a.rep φ).trace ∂𝔓.measure j) * a.scale 0 ^ j * mul_neg_geom_sum (((p : ℕ) : ℂ) ^ j) (a.power + 1)

end Block

end FontaineMazurTheory.Local.Parameters
