import Gln.GaussianModel.TensorProducts.FibreProduct.Rational
import Gln.GaussianModel.AllRanks.LabelsAndSlopes.SharpChainTimes
import Gln.GaussianModel.AllRanks.TestFunctions.LocalComponents
import Gln.GaussianModel.FormsAsCovers.Boundary.TriangularPlaces.FlagReduction

noncomputable section
namespace GaussianTensorProducts.Volume
open Grand Grand.𝔸 Grand.Chain Set Filter Topology Function
open Matrix hiding vec

variable {n q : ℕ} {c : Chain n} {t t' : ℝ} {x y : Fin n → 𝔸}

theorem sharp_of_pos (z : 0 < c.zp q) : c.z = 0 := (mul_eq_zero.1 (c.z_mul_fibreWeight q)).resolve_right z.ne'

theorem exists_shift (o : q ≠ 0) (z : 0 < c.zp q) : ∃ f : ℝ → ℝ, StrictMonoOn f (c.times 1) ∧ SurjOn f (c.times 1) (c.times 1) ∧
    ∀ t ∈ c.times 1, f t < t ∧ ∀ x, (q : ℚ) • x ∈ c.group 1 (f t) ↔ x ∈ c.group 1 t := by
  have : NeZero n := ⟨c.dim_ne_zero⟩
  let _ := ratField n
  have f := OverRat.isFixed c
  have s := sharp_of_pos z
  let b : (Fld n)ˣ := .mk0 q (Nat.cast_ne_zero.2 o)
  have i : IsIntegral ℤ b.1 := isIntegral_natCast q
  have eb : multGL n b = scalarGL (Nat.cast_ne_zero.2 o : (q : ℚ) ≠ 0) := Units.ext <| by
    rw [val_multGL, coe_scalarGL, Nat.cast_smul_eq_nsmul, nsmul_one]; exact map_natCast _ q
  refine ⟨_, f.strictMonoOn_shift 1 b, fun t T => ⟨_, f.shift_mem 1 b⁻¹ T, by simpa using f.shift_inv 1 b⁻¹ T⟩, fun t T =>
    ⟨(Period.shift_le 1 f s T i).lt_of_ne fun e => z.ne' ?_, fun x => by rw [← f.mem_group_shift 1 b T, eb, scalarGL_mulVec]⟩⟩
  have : c.fieldAnomaly b = c.zp q := by rw [← FormsAsCovers.Tube.anomaly_eq s o, anomaly, ← scalarGL_smul (Nat.cast_ne_zero.2 o), ← eb]; rfl
  refine tendsto_const_nhds_iff.1 (((c.tendsto_upto_atBot (φ := (multGL n b)⁻¹ • origin n - origin n) (by simp)).comp (c.tendsto_radius 1)).congr' ?_)
  filter_upwards [c.eventually_mem_times 1] with t m
  simp [← c.before_eq_upto 1 m, f.before_shift 1 b m, Period.shift_eq_self 1 f s T i e m, ↓map_sub, this]

theorem group_le (o : q ≠ 0) (z : 0 < c.zp q) {W : AddSubgroup (Fin n → 𝔸)} (div : ∀ x, (q : ℚ) • x ∈ W → x ∈ W) (h : c.group 1 t ≤ W) (T : t' ∈ c.times 1) :
    c.group 1 t' ≤ W := by
  by_contra no
  obtain ⟨f, mono, onto, k⟩ := exists_shift o z
  let S := {t | ¬c.group 1 t ≤ W}
  have bdd : BddBelow S := ⟨t, fun a m => le_of_not_ge fun l => m ((c.group_mono 1 l).trans h)⟩
  have T₀ := c.isLowerSet_times 1 (csInf_le bdd no) T
  obtain ⟨u, a, b⟩ := exists_between (k _ T₀).1
  obtain ⟨u, U, rfl⟩ := onto (c.isLowerSet_times 1 b.le T₀)
  obtain ⟨v, m, l⟩ := exists_lt_of_csInf_lt ⟨t', no⟩ ((mono.lt_iff_lt T₀ U).1 a)
  exact m fun x m => div x (not_not.1 (notMem_of_lt_csInf b bdd) (((k u U).2 x).2 (c.group_mono 1 l.le m)))

theorem exists_compact (o : q ≠ 0) (z : 0 < c.zp q) (ne : real y ≠ 0) (h : ∀ t ∈ c.times 1, y ∈ perp (c.group 1 t)) :
    ∃ t ∈ c.times 1, ∃ x ∈ c.group 1 t, real x = 0 ∧ x ≠ 0 := by
  by_contra! none
  have : NeZero q := ⟨o⟩
  have s := sharp_of_pos z
  have step {t} (T : t ∈ c.times 1) : t + c.zp q ∈ c.times 1 := by
    have T' := c.timeChange_mem_times 1 q T
    have free : Label.Free (c.atoms (.int q) (c.modulusChangeTime 1 q t)) := fun x ⟨y, a, m⟩ e => by
      have := congrArg finite (none t T _ (c.group_timeChange 1 q T ▸ m) (by simpa using e))
      exact Prod.ext e (a.unique (Window.inCell_zero.2 (by simp_all)))
    rw [← free.timeChange_eq_self (M := 1) s T' (one_dvd _), c.timeChange_timeChange 1 q 1 T, c.timeChange_self 1 T] at T'
    rw [← FormsAsCovers.Tube.anomaly_eq s o, ← c.mem_times_mul 1 o, mul_one]; exact T'
  obtain ⟨t, T⟩ := c.nonempty_times 1
  have up (j : ℕ) : t + j • c.zp q ∈ c.times 1 := by
    induction j with
    | zero => simpa
    | succ j m => rw [succ_nsmul, ← add_assoc]; exact step m
  have all (a) : a ∈ c.times 1 := have ⟨j, l⟩ := exists_lt_nsmul z (a - t); c.isLowerSet_times 1 (by linarith) (up j)
  have one (x) : psi (y ⬝ᵥ x) = 1 := closure_minimal (t := {x | psi (y ⬝ᵥ x) = 1}) (iUnion_subset fun a => h a (all a))
    (isClosed_eq (continuous_psi.comp (by fun_prop)) continuous_const) (c.dense_iUnion_group 1 s (eq_univ_of_forall all) x)
  have := one (vec ((2 * ‖real y‖ ^ 2)⁻¹ • real y) 0)
  rw [psi_dotProduct] at this
  obtain ⟨m, e⟩ : ∃ m : ℤ, (m : ℝ) = 2⁻¹ := FormsAsCovers.Tube.fourierChar_eq_one.1 (by
    simpa [inner_smul_right, mul_right_comm _ (2 : ℝ)⁻¹, norm_ne_zero_iff.2 ne, Prod.mk_zero_zero] using this)
  have : 2 * m = 1 := Int.cast_injective (α := ℝ) (by simp [e])
  omega

theorem ev_ne_zero [pr : Fact q.Prime] (z : 0 < c.zp q) (T : t ∈ c.times 1) (m : x ∈ c.group 1 t) (r : real x = 0) (ne : x ≠ 0) : (fun i => ev q (x i).2) ≠ 0 := by
  have loc := c.isLocal_of_mem_group 1 (sharp_of_pos z) T m r
  rw [(Nat.prime_dvd_prime_iff_eq c.leg_prime pr.out).1 (by_contra fun h => z.ne' (c.fibreWeight_eq_zero h))] at loc
  refine fun e => ne (funext fun i => Prod.ext (congrArg (· i) r) (ext_ev fun p h => ?_))
  obtain rfl | d := eq_or_ne p q
  · simpa using congrFun e i
  have lim := (((continuous_ev p).comp (continuous_apply i)).norm.tendsto _).comp loc
  have one : ‖(q : ℚ_[p])‖ = 1 := Padic.norm_natCast_eq_one_iff.2 ((Nat.coprime_primes h.out pr.out).2 d)
  simpa [comp_def, one, tendsto_const_nhds_iff] using lim

theorem det_update_ne_zero {K : Type*} [Field K] {o : Fin n} {t l : Fin n → Fin n → K} {v : Fin n → K} (dual : ∀ a ≠ o, ∀ b ≠ o, l a ⬝ᵥ t b = if a = b then 1 else 0)
    (ker : ∀ a ≠ o, l a ⬝ᵥ v = 0) (ne : v ≠ 0) : (of (update t o v)).det ≠ 0 := by
  intro e
  obtain ⟨w, z, e⟩ := exists_vecMul_eq_zero_iff.2 e
  have rest (a) (h : a ≠ o) : w a = 0 := by
    have : of (update t o v) *ᵥ l a = Pi.single a 1 := funext fun b => by
      obtain rfl | k := eq_or_ne b o
      · simpa [mulVec, h.symm, dotProduct_comm] using ker a h
      · simpa [mulVec, k, dotProduct_comm, Pi.single_apply, eq_comm (a := b)] using dual a h b k
    simpa [← dotProduct_mulVec, this] using congrArg (· ⬝ᵥ l a) e
  have eq : w = Pi.single o (w o) := funext fun a => by by_cases h : a = o <;> simp [h, rest]
  rw [eq, single_vecMul] at e
  exact z (by rw [eq, (smul_eq_zero.1 e).resolve_right (show update t o v o ≠ 0 by simpa), Pi.single_zero])

theorem not_perp_core (pr : q.Prime) (z : 0 < c.zp q) (z' : 0 < c.mirror.zp q) {o a : Fin n} (ne : a ≠ o) {t l : Fin n → Fin n → 𝔸} (old : ∀ a ≠ o, t a ∈ c.core)
    (late : ∀ a ≠ o, l a ∈ perp c.core) (dual : ∀ a ≠ o, ∀ b ≠ o, (l a ⬝ᵥ t b).1 = if a = b then 1 else 0) : False := by
  have : Fact q.Prime := ⟨pr⟩
  let φ (x : Fin n → 𝔸) (i) := ev q (x i).2
  have fst (x y : Fin n → 𝔸) : (y ⬝ᵥ x).1 = ∑ i, real y i * real x i := Prod.fst_sum
  have pair {x y} (m : x ∈ c.core) (p : y ∈ perp c.core) {k : ℚ} (e : (y ⬝ᵥ x).1 = k) : φ y ⬝ᵥ φ x = k := by
    obtain ⟨r, h⟩ := FormsAsCovers.Boundary.Bars.exists_rat_of_psi (a := y ⬝ᵥ x) fun r => by simpa using p _ (c.smul_mem_core r m)
    obtain rfl : r = k := Rat.cast_injective (α := ℝ) ((congrArg Prod.fst h).trans e)
    rw [← ev_algebraMap q r, show algebraMap ℚ 𝔸f r = _ from congrArg Prod.snd h]
    simp [φ, dotProduct, Prod.snd_sum]
  have all (r) (R : r ∈ c.mirror.times 1) : c.mirror.group 1 r ≤ perp c.core := by
    obtain ⟨-, e, -⟩ | ⟨s, -, e, -⟩ := c.atomic_cases
    · have := pair (x := vec (real (t a)) 0) (e ▸ trivial) (late a ne) (k := 1) (by simpa [fst] using dual a ne a ne)
      simp [φ, dotProduct] at this
    obtain ⟨r, T, lt⟩ := ((c.mirror.eventually_mem_times 1).and ((c.mirror.tendsto_radius 1).eventually_lt_atBot (-s))).exists
    refine group_le (t := r) pr.ne_zero z' (fun y p x m => ?_) (fun y p x m => FormsAsCovers.Tube.orthogonal lt (e ▸ m) (c.mirror.group_of_mem T ▸ p)) R
    simpa [pr.ne_zero] using p _ (c.smul_mem_core (q : ℚ)⁻¹ m)
  have one := dual a ne a ne
  rw [fst] at one
  obtain ⟨r, R, x, m, x0, nx⟩ := exists_compact (y := l a) pr.ne_zero z (fun e => by rw [e] at one; simp at one) fun r _ x m => late a ne x (c.group_le_core 1 r m)
  obtain ⟨r', R', y, m', y0, ny⟩ := exists_compact (y := t a) pr.ne_zero z' (fun e => by rw [e] at one; simp at one) fun r R y m =>
    dotProduct_comm y _ ▸ all r R m _ (old a ne)
  have mx := c.group_le_core 1 r m
  have det := det_update_ne_zero (o := o) (t := (φ <| t ·)) (l := (φ <| l ·)) (v := φ x)
    (fun a h b k => (pair (old b k) (late a h) (k := if a = b then 1 else 0) ((dual a h b k).trans (by split <;> simp))).trans (by split <;> simp))
    (fun a h => (pair mx (late a h) (k := 0) (by rw [fst, x0]; simp)).trans (by simp)) (ev_ne_zero z R m x0 nx)
  refine ev_ne_zero z' R' m' y0 ny (eq_zero_of_mulVec_eq_zero det (funext fun b => ?_))
  have zero {x} (m : x ∈ c.core) : φ x ⬝ᵥ φ y = 0 := by rw [dotProduct_comm, pair m (all r' R' m') (k := 0) (by rw [fst, y0]; simp), Rat.cast_zero]
  obtain rfl | h := eq_or_ne b o
  · simpa [mulVec] using zero mx
  · simpa [mulVec, h] using zero (old b h)

end GaussianTensorProducts.Volume
