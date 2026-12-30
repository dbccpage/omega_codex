import Gln.GaussianModel.RankTwo.SecondReduction.Frobenius.AdmissibleDigits
import Gln.GaussianModel.RankTwo.SecondReduction.Frobenius.Diagonal
import Gln.GaussianModel.RankTwo.SecondReduction.Frobenius.FrobeniusLift

noncomputable section
namespace RankTwoForms.Integers.Frobenius
open GaussianFoundations Maass Planes Filter Polynomial Topology Finset
open scoped Kronecker

variable {τ : Scale} {J : Type} (Q : J → Width τ) (p : ℕ) [Above p]

def Scaled (v : J → τ → ℕ) : Prop := ∃ x, ∀ j, (Q j).Ratio (v j) x

structure Words where
  ring : Subring (∀ j i, Matrix (Two (Q j i)) (Two (Q j i)) Fld)
  short (j) : Short (Q j)
  admissible {T} : T ∈ ring → ∀ j, Adic.Admissible (T j)
  closed {T : ∀ j i, Matrix (Two (Q j i)) (Two (Q j i)) Fld} : (∀ j, Adic.Admissible (T j)) →
    (∀ ε > (0 : ℝ), ∃ S ∈ ring, ∀ j, ∀ᶠ i in τ.𝒰, (T j i - S j i).rank ≤ ε * Q j i ^ 2) → T ∈ ring
  proj {b v c} : b ∈ integralSubring₃ p → Scaled Q v → Scaled Q c → (∀ j, ∀ᶠ i in τ.𝒰, v j i + c j i ≤ Q j i) →
    (fun j i => projAt (Q j i) b (v j i) (c j i) ⊗ₖ 1) ∈ ring ∧ (fun j i => 1 ⊗ₖ projAt (Q j i) b (v j i) (c j i)) ∈ ring

variable {Q p} {v c : J → τ → ℕ} {a b : Fld} {x : ℝ}

theorem Scaled.zero : Scaled Q fun _ _ => 0 := ⟨_, fun j => (Q j).ratio_const 0⟩
theorem Scaled.mul (k : ℕ) : Scaled Q v → Scaled Q fun j i => k * v j i | ⟨_, h⟩ => ⟨_, fun j => (Q j).ratio_mul k (h j)⟩
theorem Scaled.len (h : 0 ≤ x) : Scaled Q fun j => (Q j).len x := ⟨_, fun j => (Q j).ratio_floor h⟩

@[simps b] def room (c d k s : ℕ) (b a : Fld) : Room c d :=
  ⟨if k * c ≤ d then k else 0, b, (X - C a) ^ min s d, by split_ifs <;> simp [*], (monic_X_sub_C a).pow _, by simp⟩

theorem room_k {c d k s} (l : k * c ≤ d) : (room c d k s b a).k = k := ite_eq_left l
theorem room_f {c d k s} (l : s ≤ d) : (room c d k s b a).f = (X - C a) ^ s := by simp [room, l]

def centre {n} (b : Fld) (T : Matrix (Fin n) (Fin n) Fld) := subst n (-b) * T * subst n b

@[simp] theorem centre_zero {n} (T : Matrix (Fin n) (Fin n) Fld) : centre 0 T = T := by simp [centre]

def diagAt (d c s t : ℕ) (b : Fld) : Matrix (Two d) (Two d) Fld := 1 ⊗ₖ subst d (-b) * (diagRed d c * cut d s ⊗ₖ cut d t) * 1 ⊗ₖ subst d b

theorem hom_pseudo {c d k r s t v : ℕ} (l : k * c ≤ d) (hs : v + 2 * c ≤ s) (ht : r ≤ t) (st : s + t ≤ d) :
    (room c d k r b a).hom ((pseudo c v).map (Polynomial.map (Int.castRingHom Fld))) = ∑ w ∈ range k,
      (proj d d (w * c) c * cut d c) ⊗ₖ centre a (cut d r) * diagAt d c s t b * proj d d v (2 * c) ⊗ₖ 1 * (proj d d 0 c * window d c w) ⊗ₖ centre a (cut d r) := by
  have le : c ≤ d := by omega
  have := mul_blow_mul (fun g : ℤ[X] => ofCols d d (g.map (Int.castRingHom Fld) * X ^ ·)) (pseudo c v) (centre a (cut d r) * subst d (-b)) (subst d b * centre a (cut d r))
  rw [blow, comp_pseudo (by omega)] at this
  rw [Room.hom_apply, room_k l, show blow _ _ = _ from .trans (Matrix.ext fun u w => ?_) this.symm]
  · refine sum_congr rfl fun w _ => ?_
    have y : cut d t * (subst d b * centre a (cut d r)) = subst d b * centre a (cut d r) := by
      rw [centre, ← mul_assoc (subst d b), ← mul_assoc (subst d b), subst_mul, ← cut_subst, ← mul_assoc, ← mul_assoc, cut_mul_cut, min_eq_right ht]
    trans (into d c w * pad c d) ⊗ₖ (centre a (cut d r) * subst d (-b)) * diagRed d c * (proj d c v (2 * c) * outOf d c w) ⊗ₖ (subst d b * centre a (cut d r))
    · simp only [← Matrix.mul_assoc, ← Matrix.mul_kronecker_mul]; simp [Matrix.mul_assoc, ← Matrix.mul_kronecker_mul]
    rw [into_pad le, ← proj_pad le, Matrix.mul_assoc _ (pad d c), pad_outOf le, ← y]
    nth_rw 1 [← cut_proj hs]
    simp only [diagAt, ← mul_assoc, ← Matrix.mul_kronecker_mul]; simp [mul_assoc, ← Matrix.mul_kronecker_mul]
  · have : ((pseudo c v u.1 w.1).map (Int.castRingHom Fld)).natDegree ≤ v + 2 * c := natDegree_le_iff_coeff_eq_zero.2 fun _ h => by simp [coeff_pseudo (.inl h)]
    rw [blow_apply, Room.line, room_f (by omega), Matrix.map_apply, mulMod_taylor ((monic_X_sub_C a).pow _) (by rw [natDegree_pow, natDegree_X_sub_C]; omega),
      mulMod_one _ (by omega)]; rfl

namespace Words
variable (𝓦 : Words Q p)

theorem congr {S T : ∀ j i, Matrix (Two (Q j i)) (Two (Q j i)) Fld} (h : S ∈ 𝓦.ring) (e : ∀ j, ∀ᶠ i in τ.𝒰, S j i = T j i) : T ∈ 𝓦.ring :=
  𝓦.closed (fun j => (𝓦.admissible h j).congr (e j)) fun ε _ => ⟨S, h, fun j => (e j).mono fun i e => by simp [e]; positivity⟩

structure Line (b : Fld) (T : ∀ j i, Matrix (Fin (Q j i)) (Fin (Q j i)) Fld) : Prop where
  left : (fun j i => centre b (T j i) ⊗ₖ 1) ∈ 𝓦.ring
  right : (fun j i => 1 ⊗ₖ centre b (T j i)) ∈ 𝓦.ring

namespace Line
variable {𝓦} {S T : ∀ j i, Matrix (Fin (Q j i)) (Fin (Q j i)) Fld}

theorem kronecker (h : 𝓦.Line a S) (k : 𝓦.Line b T) : (fun j i => centre a (S j i) ⊗ₖ centre b (T j i)) ∈ 𝓦.ring := by
  simpa [Pi.mul_def, ← Matrix.mul_kronecker_mul] using mul_mem h.1 k.2

theorem mul (h : 𝓦.Line b S) (k : 𝓦.Line b T) : 𝓦.Line b fun j i => S j i * T j i := by
  have e (j i) : centre b (S j i * T j i) = centre b (S j i) * centre b (T j i) := by simp [centre, mul_assoc, ← mul_assoc (subst _ b), subst_mul]
  exact ⟨by simpa [e, Pi.mul_def, ← Matrix.mul_kronecker_mul] using mul_mem h.1 k.1, by simpa [e, Pi.mul_def, ← Matrix.mul_kronecker_mul] using mul_mem h.2 k.2⟩

theorem sub (h : 𝓦.Line b S) (k : 𝓦.Line b T) : 𝓦.Line b fun j i => S j i - T j i :=
  ⟨by convert sub_mem h.1 k.1; ext; simp [centre, mul_sub, sub_mul], by convert sub_mem h.2 k.2; ext; simp [centre, mul_sub, sub_mul]⟩

theorem congr (h : 𝓦.Line a S) (e : ∀ j, ∀ᶠ i in τ.𝒰, centre a (S j i) = centre b (T j i)) : 𝓦.Line b T :=
  ⟨𝓦.congr h.1 fun j => (e j).mono fun _ e => by rw [e], 𝓦.congr h.2 fun j => (e j).mono fun _ e => by rw [e]⟩

end Line

theorem line_proj (m : b ∈ integralSubring₃ p) (h : Scaled Q v) (k : Scaled Q c) (l : ∀ j, ∀ᶠ i in τ.𝒰, v j i + c j i ≤ Q j i) :
    𝓦.Line b fun j i => Frobenius.proj _ _ (v j i) (c j i) := (𝓦.proj m h k l).elim .mk

theorem line_cut (m : b ∈ integralSubring₃ p) (k : Scaled Q c) (l : ∀ j, ∀ᶠ i in τ.𝒰, c j i ≤ Q j i) : 𝓦.Line b fun j i => cut _ (c j i) :=
  (𝓦.line_proj (sub_mem m (one_mem _)) .zero k (by simpa using l)).congr fun j => (l j).mono fun _ => projAt_zero b

theorem line_window (m : b ∈ integralSubring₃ p) (k : Scaled Q c) (w : ℕ) (l : ∀ j, ∀ᶠ i in τ.𝒰, 0 < c j i ∧ (w + 1) * c j i ≤ Q j i) :
    𝓦.Line b fun j i => window _ (c j i) w :=
  ((𝓦.line_cut m (k.mul (w + 1)) fun j => (l j).mono fun _ => And.right).sub (𝓦.line_cut m (k.mul w) fun j => (l j).mono fun _ h => by linarith)).congr
    fun j => (l j).mono fun _ h => by rw [window_eq h.1]

theorem diagAt_mem (m : b ∈ integralSubring₃ p) (k : Scaled Q c) (l : ∀ j, ∀ᶠ i in τ.𝒰, c j i ≤ Q j i) :
    (fun j i => diagAt _ (c j i) ((Q j).len (1 / 8) i) ((Q j).len (3 / 4) i) b) ∈ 𝓦.ring := by
  refine 𝓦.closed (fun j => ?_) fun ε pos => ?_
  · have s (b) := Adic.Admissible.kronecker (.one (ι := fun i => Fin (Q j i))) (Digits.subst b (𝓦.short j))
    have d : Adic.Admissible fun i => diagRed (Q j i) (c j i) := (Digits.lag ((𝓦.short j).mul 4) ((l j).mono (by omega))).ite
    exact ((s _).mul (d.mul (Digits.cut.kronecker Digits.cut) Small.poly) Small.poly).mul (s _) Small.poly
  obtain ⟨s, big⟩ := exists_nat_gt (max 2 ε⁻¹)
  rw [max_lt_iff, inv_lt_iff_one_lt_mul₀ pos] at big
  obtain ⟨x, z, e⟩ : ∃ x > (0 : ℝ), s * x = 1 / 32 := have : (0 : ℝ) < s := (by linarith); ⟨1 / 32 / s, by positivity, by field_simp⟩
  have r (j) (k : ℕ) : (Q j).Ratio (fun i => k * (Q j).len x i) _ := (Q j).ratio_mul k ((Q j).ratio_floor z.le)
  have fit {k} (h : k ≤ 31 * s) (j) : ∀ᶠ i in τ.𝒰, 0 < (Q j).len x i ∧ k * (Q j).len x i ≤ Q j i :=
    (eventually_lt ((Q j).ratio_const 0) ((Q j).ratio_floor z.le) z).and ((eventually_lt (r j k) (Q j).ratio_self (by rify at h; nlinarith)).mono fun _ => le_of_lt)
  have win {b w} (m : b ∈ integralSubring₃ p) (h : w < 31 * s) := 𝓦.line_window m (.len z.le) w (fit h)
  have mem := Subring.sum_mem 𝓦.ring (t := range (5 * s)) fun u hu => Subring.sum_mem _ (t := range (25 * s)) fun v hv =>
    Subring.sum_mem _ (t := range (5 * s)) fun w hw => have hu := mem_range.1 hu; have hv := mem_range.1 hv; have hw := mem_range.1 hw
    (((win (w := w) (zero_mem _) (by omega)).mul (𝓦.line_proj (zero_mem _) .zero k (by simpa using l))).mul (win (w := u) (zero_mem _) (by omega))).kronecker
      ((𝓦.line_proj m (.mul (u + v - w - 1) (.len z.le)) (.mul 3 (.len z.le)) fun j =>
        (fit (k := u + v - w - 1 + 3) (by omega) j).mono fun _ h => add_mul _ 3 _ ▸ h.2).mul (win (w := v) m (by omega)))
  have low {b y} (m : b ∈ integralSubring₃ p) (z : 0 ≤ y) (l : y ≤ 1) := 𝓦.line_cut m (.len z) fun _ => .of_forall (len_le l)
  refine ⟨_, mul_mem mem ((low (y := 1 / 8) (zero_mem _) (by norm_num) (by norm_num)).kronecker (low (y := 3 / 4) m (by norm_num) (by norm_num))), fun j => ?_⟩
  filter_upwards [fit (Nat.zero_le _) j, eventually_lt ((Q j).ratio_floor (t := 1 / 8) (by norm_num)) (r j (5 * s)) (by push_cast; linarith),
    eventually_lt ((Q j).ratio_floor (t := 3 / 4) (by norm_num)) (r j (25 * s)) (by push_cast; linarith)] with i h hU hV
  refine le_trans (b := ((12 * (Q j).len x i * Q j i : ℕ) : ℝ)) (Nat.cast_le.2 (le_trans ?_ (rank_diagRed_sub (c := c j i) h.1))) ?_
  · refine le_trans (le_of_eq (congrArg _ ?_)) (((Matrix.rank_mul_le_left _ (1 ⊗ₖ subst _ b)).trans (Matrix.rank_mul_le_right (1 ⊗ₖ subst _ (-b)) _)).trans
      (Matrix.rank_mul_le_left _ (cut _ ((Q j).len (1 / 8) i) ⊗ₖ cut _ ((Q j).len (3 / 4) i))))
    rw [sub_mul, mul_sub, sub_mul, diagNear_eq (a := (Q j).len _ i) (b := (Q j).len _ i) h.1 hU.le hV.le]; congr 1
    simp only [Pi.mul_apply, Finset.sum_apply, sum_mul, mul_sum, ← Matrix.mul_kronecker_mul, centre_zero, one_mul, mul_one]
    simp [centre, mul_assoc, ← mul_assoc (subst _ b), subst_mul]
  · have : 12 * x ≤ ε := by nlinarith
    push_cast; grw [Width.len, Nat.floor_le (by positivity), ← this]; exact le_of_eq (by ring)

end Words
end RankTwoForms.Integers.Frobenius
