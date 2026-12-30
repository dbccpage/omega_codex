import Gln.GaussianModel.Foundations.Cube.Height.InvariantMean

namespace SteinbergForms.Abelian

variable {M : Type*} [CommMonoid M]

structure OrderUnit (r : M → M → Prop) (u : M) : Prop where
  refl (x : M) : r x x
  trans {x y z : M} : r x y → r y z → r x z
  mul {x y x' y' : M} : r x y → r x' y' → r (x * x') (y * y')
  one (x : M) : r 1 x
  bound (x : M) : ∃ j, r x (u ^ j)

namespace OrderUnit
variable {r : M → M → Prop} {u : M} (o : OrderUnit r u)
include o

theorem pow {x y} (h : r x y) (k : ℕ) : r (x ^ k) (y ^ k) := by
  induction k with
  | zero => simpa using o.refl 1
  | succ k ih => simpa only [pow_succ] using o.mul ih h

theorem of_dvd {x y} (h : x ∣ y) : r x y := by obtain ⟨z, rfl⟩ := h; simpa using o.mul (o.refl x) (o.one z)

theorem exists_hom (h : ∀ w, ¬r (w * u) w) : ∃ d : M → ℝ, (∀ x y, d (x * y) = d x + d y) ∧ (∀ x y, r x y → d x ≤ d y) ∧ 0 < d u := by
  let S (z : M) : Set ℝ := {t | ∃ i j : ℕ, r (z * u ^ i) (u ^ j) ∧ t = j - i}
  have ne (z) : (S z).Nonempty := let ⟨j, l⟩ := o.bound z; ⟨_, 0, j, by simpa, rfl⟩
  have bd (z) : BddBelow (S z) := ⟨0, by
    rintro _ ⟨i, j, l, rfl⟩
    exact sub_nonneg.2 (Nat.cast_le.2 (not_lt.1 fun k => h (u ^ j) (o.trans (o.of_dvd (pow_succ u j ▸ (pow_dvd_pow u k).mul_left z)) l)))⟩
  have key {x y} (i j : ℕ) (l : r (x * u ^ i) (y * u ^ j)) (z) : sInf (S (x * z)) ≤ sInf (S (y * z)) + (j - i) := by
    refine sub_le_iff_le_add.1 (le_csInf (ne _) ?_)
    rintro _ ⟨a, b, k, rfl⟩
    refine sub_le_iff_le_add.2 (csInf_le (bd _) ⟨i + a, b + j, ?_, by push_cast; ring⟩)
    rw [pow_add, pow_add, mul_mul_mul_comm]
    exact o.trans (o.mul l (o.refl _)) (by convert o.mul k (o.refl (u ^ j)) using 1; ac_rfl)
  obtain ⟨d, l⟩ := GaussianFoundations.Cube.exists_mean (fun z : Additive M => sInf (S z.toMul))
    (fun a z => by simpa using key (x := 1) (y := a.toMul) 0 0 (by simpa using o.one _) z.toMul)
    fun a => let ⟨j, l⟩ := o.bound a.toMul; ⟨j, fun z => by simpa using key (x := a.toMul) (y := 1) 0 j (by simpa) z.toMul⟩
  have k {x y} (i j : ℕ) (h : r (x * u ^ i) (y * u ^ j)) := l (.ofMul x) (.ofMul y) _ fun z => key i j h z.toMul
  exact ⟨fun x => d (.ofMul x), by simp, fun x y h => by simpa using k (x := x) (y := y) 0 0 (by simpa),
    one_pos.trans_le (by simpa using k (x := 1) (y := u) 1 0 (by simpa using o.refl u))⟩

theorem exists_pow {a b : M} (h : ∀ d : M → ℝ, (∀ x y, d (x * y) = d x + d y) → (∀ x y, r x y → d x ≤ d y) → 0 < d u → d a < d b) :
    ∃ k > 0, r (a ^ k) ((b * u) ^ k) := by
  let s (x y : M) := ∃ (k : ℕ) (w : M), r (x * a ^ k * w) (y * b ^ k * w)
  have e {x y} (h : r x y) : s x y := ⟨0, 1, by simpa⟩
  have p : OrderUnit s u := ⟨fun x => e (o.refl x),
    fun {_ y _} ⟨k, w, h⟩ ⟨l, v, g⟩ => ⟨k + l, y * w * v, by convert o.mul h g using 1 <;> rw [pow_add] <;> ac_rfl⟩,
    fun ⟨k, w, h⟩ ⟨l, v, g⟩ => ⟨k + l, w * v, by convert o.mul h g using 1 <;> rw [pow_add] <;> ac_rfl⟩,
    fun x => e (o.one x), fun x => (o.bound x).imp fun _ => e⟩
  obtain ⟨v, k, w, l⟩ : ∃ w, s (w * u) w := by
    by_contra! z
    obtain ⟨d, m, l, z⟩ := p.exists_hom z
    exact (h d m (fun _ _ h => l _ _ (e h)) z).not_ge (l _ _ ⟨1, 1, by simpa [mul_comm] using o.refl (a * b)⟩)
  have i (N : ℕ) : r ((u * a ^ k) ^ N * (v * w)) (b ^ (k * N) * (v * w)) := by
    induction N with
    | zero => simpa using o.refl _
    | succ N ih =>
      refine o.trans (y := b ^ (k * N) * (v * u * a ^ k * w)) ?_ ?_
      · rw [pow_succ]; convert o.mul ih (o.refl (u * a ^ k)) using 1 <;> ac_rfl
      · rw [Nat.mul_succ, pow_add]; convert o.mul (o.refl (b ^ (k * N))) l using 1; ac_rfl
  obtain ⟨j, f⟩ := o.bound (v * w)
  have g (N) := o.trans (o.of_dvd (dvd_mul_right ..)) (o.trans (i N) (o.mul (o.refl _) f))
  obtain rfl | z := k.eq_zero_or_pos
  · obtain ⟨t, x⟩ := o.bound a
    refine ⟨j + 1, j.succ_pos, o.trans (o.pow x _) (o.trans (y := u ^ j) (by simpa [pow_mul] using g (t * (j + 1))) (o.of_dvd ?_))⟩
    exact pow_dvd_pow_of_dvd_of_le (dvd_mul_left ..) j.le_succ
  · refine ⟨k * (j + 1), by positivity, o.trans (o.of_dvd ?_) (o.trans (g (j + 1)) (o.of_dvd ?_))⟩
    · rw [pow_mul]; exact pow_dvd_pow_of_dvd (dvd_mul_left ..) _
    · rw [mul_pow]; exact mul_dvd_mul_left _ (pow_dvd_pow _ (by nlinarith))

end OrderUnit

theorem exists_bilinear {G : Type*} [AddCommGroup G] {q : G → ℝ} (h : ∀ x y, q (x + y) + q (x - y) ≤ 2 * q x + 2 * q y) (d : ∀ x, 4 * q x ≤ q (x + x)) :
    ∃ B : G →+ G →+ ℝ, (∀ x y, B x y = B y x) ∧ ∀ x, B x x = q x := by
  have p (x y) : q (x + y) + q (x - y) = 2 * q x + 2 * q y := by
    have := h (x + y) (x - y)
    rw [add_add_sub_cancel, add_sub_sub_cancel] at this
    linarith [h x y, d x, d y]
  have z : q 0 = 0 := by have := p 0 0; simp only [add_zero, sub_zero] at this; linarith
  have c (x y z) : q (x + y + z) = q (x + y) + q (x + z) + q (y + z) - q x - q y - q z := by
    have a := p (x + y) z
    have b := p (x - z) y
    have c := p x (y + z)
    rw [sub_sub, add_comm z, sub_add_eq_add_sub] at b
    rw [← add_assoc] at c
    linarith [p x z]
  refine ⟨.mk' (fun x => .mk' (fun y => (q (x + y) - q x - q y) / 2) fun y z => by rw [← add_assoc, c]; ring) fun x y => by ext; simp [c]; ring,
    fun x y => by simp [add_comm]; ring, fun x => ?_⟩
  have := p x x
  simp [z] at this ⊢; linarith

private theorem exists_lt_eq {α β : Type*} [LinearOrder α] {f : α → β} (h : ¬f.Injective) : ∃ a b, a < b ∧ f a = f b := by
  contrapose! h; exact .of_lt_imp_ne h

theorem exists_saturation {G I J : Type*} [AddCommGroup G] [Fintype I] (B : J → G →+ G →+ ℝ) (w : J → ℝ) (z : ∀ d, 0 ≤ w d) (g : I → G)
    (b : ∀ x y, ∃ C, ∀ d, |B d x y| ≤ C * w d) (h : ∀ x, (∀ d, B d x x ≤ w d) → x = 0) :
    ∃ N > 0, ∀ x, ∀ k > 0, k • x ∈ Submodule.span ℤ (Set.range g) → N • x ∈ Submodule.span ℤ (Set.range g) := by
  classical
  choose C b using fun i j => b (g i) (g j)
  obtain ⟨L, l⟩ := exists_nat_gt (max (∑ j, ∑ i, C i j) 1)
  obtain ⟨l, l1⟩ := max_lt_iff.1 l
  refine ⟨(L ^ Fintype.card I).factorial, Nat.factorial_pos _, fun x k p m => ?_⟩
  obtain ⟨a, e⟩ := (Submodule.mem_span_range_iff_exists_fun _).1 m
  let t (j : ℕ) (i) : ℝ := j * a i / k
  obtain ⟨u, v, uv, f⟩ := exists_lt_eq (f := fun (j : Fin (L ^ Fintype.card I + 1)) i =>
    (⟨⌊Int.fract (t j i) * L⌋₊, (Nat.floor_lt (by positivity)).2 (mul_lt_of_lt_one_left (by linarith) (Int.fract_lt_one _))⟩ : Fin L))
    (Fintype.not_injective_of_card_lt _ (by simp))
  let c (i) := Int.fract (t v i) - Int.fract (t u i)
  have s (i) : |c i| ≤ (L : ℝ)⁻¹ := by
    have : ⌊Int.fract (t v i) * L⌋ = ⌊Int.fract (t u i) * L⌋ := by
      rw [← Int.natCast_floor_eq_floor (by positivity), ← Int.natCast_floor_eq_floor (by positivity)]; exact congr((($f i).1 : ℤ)).symm
    have := (Int.abs_sub_lt_one_of_floor_eq_floor this).le
    rwa [← sub_mul, abs_mul, Nat.abs_cast, ← le_div_iff₀ (by linarith), one_div] at this
  obtain ⟨y, hy⟩ : ∃ y, y = (v.1 - u.1) • x - ∑ i, (⌊t v i⌋ - ⌊t u i⌋) • g i := ⟨_, rfl⟩
  have r (f : G →+ ℝ) : f y = ∑ i, c i * f (g i) := by
    have : f x = (∑ i, a i * f (g i)) / k := eq_div_of_mul_eq (by positivity) (by simpa [mul_comm] using congr(f $e).symm)
    simp only [hy, map_sub, map_nsmul, map_sum, map_zsmul, this, nsmul_eq_mul, zsmul_eq_mul, Finset.sum_div, Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Fintype.sum_congr _ _ fun i => by simp only [c, Int.fract, Nat.cast_sub (show u.1 ≤ v.1 from uv.le), Int.cast_sub, t]; ring
  have : y = 0 := h y fun d => by
    calc _ = ∑ j, ∑ i, c j * (c i * B d (g i) (g j)) := by
          rw [r]; exact Fintype.sum_congr _ _ fun j => by rw [← Finset.mul_sum]; exact congrArg _ (r ((B d).flip (g j)))
      _ ≤ ∑ j, ∑ i, 1 * ((L : ℝ)⁻¹ * (C i j * w d)) := Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun i _ => (le_abs_self _).trans <| by
          rw [abs_mul, abs_mul]; gcongr; exacts [(s j).trans (inv_le_one_of_one_le₀ l1.le), s i, b i j d]
      _ ≤ w d := by
          simp only [one_mul, ← Finset.mul_sum, ← Finset.sum_mul]
          rw [inv_mul_le_iff₀ (by linarith)]; exact mul_le_mul_of_nonneg_right l.le (z d)
  obtain ⟨N, q⟩ := Nat.dvd_factorial (m := v.1 - u.1) (n := L ^ Fintype.card I) (Nat.sub_pos_of_lt uv) (by omega)
  rw [q, mul_nsmul, sub_eq_zero.1 (hy.symm.trans this)]
  exact nsmul_mem ((Submodule.mem_span_range_iff_exists_fun _).2 ⟨_, rfl⟩) _

end SteinbergForms.Abelian
