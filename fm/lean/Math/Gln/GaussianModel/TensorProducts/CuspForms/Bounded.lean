import Gln.GaussianModel.TensorProducts.Lattice
import Gln.GaussianModel.AllRanks.TestFunctions.Poisson

noncomputable section
namespace GaussianTensorProducts.Cusp
open Grand Grand.𝔸 Grand.Limit Matrix

variable {ι κ : Type} {n : ℕ} {T : ι → ℝ} {S : Submonoid ℕ}

variable (T S) in
def adeles : Subring (ι → 𝔸) where
  carrier := {x | Bounded T (fun i => (x i).1) ∧ ∃ d : ι → ℕ, Bounded T (fun i => (d i : ℝ)) ∧ ∀ i, d i ∈ S ∧ d i * (x i).2 ∈ Zhat}
  zero_mem' := ⟨.const 0, fun _ => 1, .const _, by simp⟩
  one_mem' := ⟨.const 1, fun _ => 1, .const _, by simp⟩
  neg_mem' := fun ⟨a, d, b, m⟩ => ⟨a.neg, d, b, by simpa using m⟩
  add_mem' := fun ⟨a, d, b, m⟩ ⟨a', d', b', m'⟩ => ⟨a.add a', d * d', by simpa using b.mul b', fun i => ⟨mul_mem (m i).1 (m' i).1, by
    convert add_mem (mul_mem (natCast_mem _ (d' i)) (m i).2) (mul_mem (natCast_mem _ (d i)) (m' i).2) using 1
    simp; ring⟩⟩
  mul_mem' := fun ⟨a, d, b, m⟩ ⟨a', d', b', m'⟩ => ⟨a.mul a', d * d', by simpa using b.mul b', fun i => ⟨mul_mem (m i).1 (m' i).1, by
    convert mul_mem (m i).2 (m' i).2 using 1
    simp; ring⟩⟩

theorem mem_adeles {x : ι → 𝔸} (b : Bounded T fun i => (x i).1) {d : ℕ} (s : d ∈ S) (m : ∀ i, d * (x i).2 ∈ Zhat) : x ∈ adeles T S :=
  ⟨b, fun _ => d, .const _, fun i => ⟨s, m i⟩⟩

theorem exists_common [Fintype κ] {x : κ → ι → 𝔸} (h : ∀ k, x k ∈ adeles T S) :
    ∃ C : ℕ, ∀ i, (∀ k, |(x k i).1| ≤ big (T i) ^ C) ∧ ∃ d ∈ S, d ≤ big (T i) ^ C ∧ ∀ k, d * (x k i).2 ∈ Zhat := by
  classical
  choose a d b m using h
  obtain ⟨C, le⟩ := ((Bounded.sum (s := .univ) fun k _ => (a k).abs).max (Bounded.prod (s := .univ) fun k _ => b k)).exists_le
  simp only [max_le_iff] at le
  refine ⟨C, fun i => ⟨fun k => (Finset.single_le_sum (fun _ _ => abs_nonneg _) (Finset.mem_univ k)).trans (le i).1, ∏ k, d k i,
    prod_mem fun k _ => (m k i).1, by simpa using (le i).2, fun k => ?_⟩⟩
  rw [← Finset.prod_erase_mul _ _ (Finset.mem_univ k), Nat.cast_mul, mul_assoc]
  exact mul_mem (natCast_mem ..) (m k i).2

variable (T S) in
def Entries (M : ι → Matrix (Fin n) (Fin n) 𝔸) : Prop := ∀ a b, (fun i => M i a b) ∈ adeles T S

theorem exists_inverse (h : GL (Fin n) 𝔸) {d : ℕ} (ne : d ≠ 0) (mem : d * h⁻¹.1.det.2 ∈ Zhat) :
    |h.1.det.1| ≤ d * absDet h ∧ ∃ m : ℕ, m ≠ 0 ∧ m = d * |h⁻¹.1.det.1| * absDet h ∧ m * h.1.det.2 ∈ Zhat := by
  obtain ⟨g, γ, k, int, e⟩ := exists_joinGL_mul h
  have norm : absDet h = |g.1.det| := by simp [e, absDet_joinGL _ int]
  have det : h.1.det = (g.1.det, k.1.det) * algebraMap ℚ 𝔸 γ.1.det := by
    rw [e, Units.val_mul, det_mul, RingHom.map_det]
    exact congrArg (· * _) (Prod.ext ((RingHom.fst ℝ 𝔸f).map_det _) ((RingHom.snd ℝ 𝔸f).map_det _))
  have unit : k.1.det ∈ Zhat := by obtain ⟨k, rfl⟩ := int; exact (congrArg (· ∈ Zhat) (Zhat.subtype.map_det k.1)).mp k.1.det.2
  have one : h⁻¹.1.det * h.1.det = 1 := by rw [← det_mul, h.inv_mul, det_one]
  have nz : γ.1.det ≠ 0 := γ.det.ne_zero
  generalize γ.1.det = r, h⁻¹.1.det = x at *
  have a : x.1 * (g.1.det * r) = 1 := by simpa [det] using congrArg Prod.fst one
  have b : x.2 * (k.1.det * algebraMap ℚ 𝔸f r) = 1 := by simpa [det] using congrArg Prod.snd one
  have c : algebraMap ℚ 𝔸f (d / r) * algebraMap ℚ 𝔸f r = d := by rw [← map_mul, div_mul_cancel₀ _ nz, map_natCast]
  obtain ⟨m, e⟩ := (algebraMap_mem_Zhat (q := d / r)).1 (by
    convert mul_mem mem unit using 1
    linear_combination x.2 * k.1.det * c - algebraMap ℚ 𝔸f (d / r) * b)
  have z : m ≠ 0 := by rintro rfl; simp [eq_comm (a := (0 : ℚ)), ne, nz] at e
  have r' : |(m : ℝ)| * |(r : ℝ)| = d := by rw [← abs_mul, show (m : ℝ) * r = d from mod_cast (eq_div_iff nz).1 e, Nat.abs_cast]
  have a' := congrArg abs a
  simp only [abs_mul, abs_one] at a'
  refine ⟨?_, m.natAbs, by simpa, ?_, ?_⟩
  · have : (1 : ℝ) ≤ |(m : ℝ)| := mod_cast Int.one_le_abs z
    grw [norm, ← r', ← this]; simp [det, mul_comm]
  · rw [norm, ← r', Nat.cast_natAbs, Int.cast_abs]; linear_combination (-|(m : ℝ)|) * a'
  have : m * h.1.det.2 ∈ Zhat := by
    convert mul_mem (natCast_mem _ d) unit using 1
    rw [← c, ← e]; simp [det]; ring
  rcases m.natAbs_eq with o | o <;> rw [o] at this
  · rwa [Int.cast_natCast] at this
  · rwa [Int.cast_neg, Int.cast_natCast, neg_mul, neg_mem_iff] at this

structure Saturated (S : Submonoid ℕ) : Prop where
  zero : 0 ∉ S
  dvd {a b} : a ∣ b → b ∈ S → a ∈ S

theorem saturated_all : Saturated (nonZeroDivisors ℕ) := ⟨by simp, fun d => by simpa using (ne_zero_of_dvd_ne_zero · d)⟩

namespace Entries
variable {M M' : ι → Matrix (Fin n) (Fin n) 𝔸} {h : ι → GL (Fin n) 𝔸}

theorem mul (x : Entries T S M) (y : Entries T S M') : Entries T S fun i => M i * M' i := fun a b => by
  convert sum_mem (t := .univ) fun c _ => mul_mem (x a c) (y c b)
  simp [mul_apply]

theorem det (x : Entries T S M) : (fun i => (M i).det) ∈ adeles T S := by
  convert (Matrix.det (of fun a b => (⟨_, x a b⟩ : adeles T S))).2 with i
  exact (((Pi.evalRingHom _ i).comp (adeles T S).subtype).map_det (of fun a b => ⟨_, x a b⟩)).symm

theorem adjugate (x : Entries T S M) : Entries T S fun i => (M i).adjugate := fun a b => by
  convert (Matrix.adjugate (of fun a b => (⟨_, x a b⟩ : adeles T S)) a b).2 with i
  exact congrFun₂ (((Pi.evalRingHom _ i).comp (adeles T S).subtype).map_adjugate (of fun a b => ⟨_, x a b⟩)).symm a b

theorem inv (x : Entries T S fun i => (h i)⁻¹.1) (s : Saturated S) (b : Bounded T fun i => absDet (h i))
    (den : ∀ i, ∃ d ∈ S, d * (h i).1.det.2 ∈ Zhat) : Entries T S fun i => (h i).1 := fun j k => by
  obtain ⟨a, d, bd, mem⟩ := x.det
  choose le m ne e int using fun i => exists_inverse (h i) (ne_of_mem_of_not_mem (mem i).1 s.zero) (mem i).2
  choose d' mem' int' using den
  have : (fun i => (h i).1.det) ∈ adeles T S := by
    refine ⟨(bd.mul b).of_abs_le le, fun i => (m i).gcd (d' i), ((bd.mul a.abs).mul b).of_nonneg (by simp) fun i => ?_,
      fun i => ⟨s.dvd (Nat.gcd_dvd_right ..) (mem' i), ?_⟩⟩
    · exact (Nat.cast_le.2 (Nat.gcd_le_left _ (ne i).bot_lt)).trans_eq (e i)
    convert add_mem (mul_mem (int i) (intCast_mem _ ((m i).gcdA (d' i)))) (mul_mem (int' i) (intCast_mem _ ((m i).gcdB (d' i)))) using 1
    rw [← Int.cast_natCast, Nat.gcd_eq_gcd_ab]; push_cast; ring
  convert mul_mem this (x.adjugate j k) with i
  have : (h i).1.det • (h i)⁻¹.1.adjugate = (h i).1 := by
    rw [← (h i).mul_inv_cancel_left (Matrix.adjugate _), mul_adjugate, Matrix.mul_smul, smul_smul, ← det_mul, Units.mul_inv]; simp
  exact congrFun₂ this.symm j k

theorem framed (x : Entries T S fun i => (h i).1) (y : Entries T S fun i => (h i)⁻¹.1) : ∃ C : ℕ, ∀ i, Framed S (big (T i) ^ C) (h i) := by
  obtain ⟨C, le⟩ := exists_common (T := T) (S := S) (x := fun (k : Bool × Fin n × Fin n) i => (cond k.1 (h i) (h i)⁻¹).1 k.2.1 k.2.2)
    (by rintro ⟨_ | _, a, b⟩; exacts [y a b, x a b])
  refine ⟨C, fun i => ?_⟩
  obtain ⟨r, d, m, l, z⟩ := le i
  exact ⟨fun a b => ⟨r (true, a, b), r (false, a, b)⟩, d, m, l, fun a b => ⟨z (true, a, b), z (false, a, b)⟩⟩

theorem of_compact {K : Set (GL (Fin n) 𝔸)} (c : IsCompact K) (m : ∀ i, h i ∈ K) : Entries T (nonZeroDivisors ℕ) fun i => (h i).1 := fun a b => by
  have k : Continuous fun g : GL (Fin n) 𝔸 => g.1 a b := Units.continuous_val.matrix_elem a b
  obtain ⟨C, le⟩ := c.exists_bound_of_continuousOn k.fst.continuousOn
  obtain ⟨d, ne, mem⟩ := (divisible_ne_zero.and (eventually_subset_multiples (c.image k.snd))).exists
  exact mem_adeles (.of_le_const C fun i => le _ (m i)) (mem_nonZeroDivisors_of_ne_zero ne) fun i => (mem_multiples_inv ne).1 (mem _ ⟨_, m i, rfl⟩)

end Entries

theorem ratHeight_le {Q : ℝ} {h : GL (Fin n) 𝔸} {γ : GL (Fin n) ℚ} (x : Framed (nonZeroDivisors ℕ) Q h) (y : Framed (nonZeroDivisors ℕ) Q (h * ratGL γ)) :
    Test.ratHeight (fun p : Fin n × Fin n => γ.1 p.1 p.2) ≤ (Q * Q * (1 + n * (Q * Q))) ^ (n * n) := by
  obtain ⟨d, m, l, z⟩ := x.den
  obtain ⟨d', m', l', z'⟩ := y.den
  have p : 0 ≤ Q := d.cast_nonneg.trans l
  have e (a b) : algebraMap ℚ 𝔸 (γ.1 a b) = ∑ c, h⁻¹.1 a c * (h * ratGL γ).1 c b := by rw [← mul_apply, ← Units.val_mul, inv_mul_cancel_left]; rfl
  refine (Finset.prod_le_prod₀ (g := fun _ => Q * Q * (1 + n * (Q * Q))) (fun _ _ => by positivity) fun ⟨a, b⟩ _ => ?_).trans (by simp)
  refine mul_le_mul ?_ (add_le_add le_rfl ?_) (by positivity) (by positivity)
  · have ne : d * d' ≠ 0 := nonZeroDivisors.ne_zero (mul_mem m m')
    have := (Test.ratToFinite_mem_lattice_inv_iff_den_dvd (t := fun _ : Unit => γ.1 a b) ne).1 (mem_lattice.2 fun _ => (mem_multiples_inv ne).2 <| by
      rw [ratToFinite_apply, show algebraMap ℚ 𝔸f _ = _ from congrArg Prod.snd (e a b), Prod.snd_sum, Finset.mul_sum]
      exact sum_mem fun c _ => by rw [Nat.cast_mul, Prod.snd_mul, mul_mul_mul_comm]; exact mul_mem (z a c).2 (z' c b).1) ()
    exact (Nat.cast_le.2 (Nat.le_of_dvd ne.bot_lt this)).trans (by push_cast; gcongr)
  rw [show (γ.1 a b : ℝ) = _ from congrArg Prod.fst (e a b), Prod.fst_sum]
  refine (Finset.abs_sum_le_sum_abs ..).trans ((Finset.sum_le_card_nsmul _ _ (Q * Q) fun c _ => ?_).trans (by simp))
  exact (abs_mul ..).trans_le (mul_le_mul (x.real a c).2 (y.real c b).1 (abs_nonneg _) p)

end GaussianTensorProducts.Cusp
