import Gln.GaussianModel.Ramanujan.Tube.WittVectors.Basic

noncomputable section
namespace RamanujanBound.Witt
open MvPolynomial IsLocalRing Ghost
variable {F : Local} {R S : Type} [CommRing R] [CommRing S] {ι κ : F.𝔽 →+* R} {x y : Witt ι} {n m e : ℕ}

theorem coeff_op_congr {τ : Type} (Φ : MvPolynomial τ F.O) {x y : τ → Witt ι} (h : ∀ a, ∀ i < n, (x a).coeff i = (y a).coeff i) :
    ∀ i < n, (op ι Φ x).coeff i = (op ι Φ y).coeff i := fun i l => by
  obtain ⟨a, e, d⟩ := Rep.op Φ fun a => rep (x a)
  obtain ⟨b, e', d'⟩ := Rep.op Φ fun a => rep (y a)
  have := dvd_of_ghost (F := F) (x := a) (y := b) (fun m k => ?_) l
  · simpa [e, e', sub_eq_zero] using map_dvd (ev ι) this
  have (a : τ) : ghost F (fun i => X (R := F.O) ((x a).coeff i)) m = ghost F (fun i => X ((y a).coeff i)) m :=
    Finset.sum_congr rfl fun i m => by simp only [h a i ((Finset.mem_range.1 m).trans_le k)]
  simpa only [this, sub_sub_sub_cancel_right] using (d m).sub (d' m)

variable (ι) in
def digitCon (n : ℕ) : RingCon (Witt ι) where
  r x y := ∀ i < n, x.coeff i = y.coeff i
  iseqv := ⟨by simp, by grind, by grind⟩
  add' h h' := coeff_op_congr _ (Fin.forall_fin_two.2 ⟨h, h'⟩)
  mul' h h' := coeff_op_congr _ (Fin.forall_fin_two.2 ⟨h, h'⟩)

variable (ι) in
def tail (n : ℕ) : Ideal (Witt ι) := RingHom.ker (digitCon ι n).mk'

theorem sub_mem_tail : x - y ∈ tail ι n ↔ ∀ i < n, x.coeff i = y.coeff i := (RingHom.sub_mem_ker_iff _).trans (digitCon ι n).eq
theorem mem_tail : x ∈ tail ι n ↔ ∀ i < n, x.coeff i = 0 := by simpa using sub_mem_tail (x := x) (y := 0)
theorem tail_anti (h : m ≤ n) : tail ι n ≤ tail ι m := fun _ k => mem_tail.2 fun i l => mem_tail.1 k i (l.trans_le h)
theorem mem_tail_one : x ∈ tail ι 1 ↔ res x = 0 := by simp [mem_tail, res_apply]
theorem eq_of_tail (h : ∀ n, x - y ∈ tail ι n) : x = y := by ext i; exact sub_mem_tail.1 (h _) i i.lt_succ_self

theorem exists_limit {x : ℕ → Witt ι} (h : ∀ n, x (n + 1) - x n ∈ tail ι n) : ∃ y, ∀ n, x n - y ∈ tail ι n := by
  refine ⟨⟨fun i => (x (i + 1)).coeff i⟩, fun n => sub_mem_tail.2 fun i l => ?_⟩
  induction n, l using Nat.le_induction with
  | base => rfl
  | succ n l ih => exact (sub_mem_tail.1 (h n) i l).trans ih

theorem coeff_ϖ_pow_mul (x : Witt ι) (i : ℕ) : (ϖ ι ^ n * x).coeff i = if i < n then 0 else x.coeff (i - n) ^ F.p ^ n := by
  induction n generalizing i with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', mul_assoc]
    obtain _ | i := i
    · simp [← res_apply]
    · simp [ih, pow_succ, pow_mul]

theorem mem_tail_of_dvd (h : ϖ ι ^ n ∣ x) : x ∈ tail ι n := by
  obtain ⟨y, rfl⟩ := h; exact mem_tail.2 fun i l => by simp [coeff_ϖ_pow_mul, l]

theorem dvd_frob (h : ∀ c, frob ι n (ι c) = κ c) (m : x ∈ tail ι n) : ϖ κ ^ n ∣ map _ h x := by
  refine ⟨⟨fun i => x.coeff (i + n)⟩, ?_⟩
  ext i; rw [coeff_ϖ_pow_mul]; split_ifs with l
  · simp [mem_tail.1 m i l]
  · simp [Nat.sub_add_cancel (not_lt.1 l)]

theorem ϖ_mul_eq_zero : ϖ ι * x = 0 ↔ ∀ i, x.coeff i ^ F.p = 0 := by
  refine ⟨fun h i => by simpa using congr(($h).coeff (i + 1)), fun h => ?_⟩
  ext (_ | i)
  · simp [← res_apply]
  · simp [h]

theorem isRegular_ϖ [IsReduced R] : IsRegular (ϖ ι) := by
  rw [isRegular_iff_mem_nonZeroDivisors, mem_nonZeroDivisors_iff_left]
  intro x h; ext i; exact IsReduced.eq_zero _ ⟨_, ϖ_mul_eq_zero.1 h i⟩

open Classical in
def up (x : Witt ι) : Witt (C : F.𝔽 →+* MvPolynomial R F.𝔽) := ⟨fun i => if x.coeff i = 0 then 0 else X (x.coeff i)⟩

@[simp] theorem map_up (h) (x : Witt ι) : map (eval₂Hom ι id) h (up x) = x := by ext i; by_cases e : x.coeff i = 0 <;> simp [up, e]

theorem up_mem (h : x ∈ tail ι n) : up x ∈ tail _ n := mem_tail.2 fun i l => by simp [up, mem_tail.1 h i l]

theorem map_mem_tail {κ : F.𝔽 →+* S} {g : R →+* S} (h : ∀ c, g (ι c) = κ c) (m : x ∈ tail ι n) : map g h x ∈ tail κ n :=
  mem_tail.2 fun i l => by simp [mem_tail.1 m i l]

theorem mul_mem_tail (h : x ∈ tail ι n) (h' : y ∈ tail ι m) : x * y ∈ tail ι (n + m) := by
  let g := frob (C : F.𝔽 →+* MvPolynomial R F.𝔽)
  have key {n m l} {x : Witt C} (e : n + m = l) (h : x ∈ tail _ n) : ϖ ((g l).comp C) ^ n ∣ map (g l) (fun _ => rfl) x := by
    have k (c) : g m ((g n).comp C c) = (g l).comp C c := by simp [g, ← e, pow_add, pow_mul]
    convert map_dvd (map _ k) (dvd_frob (κ := (g n).comp C) (fun _ => rfl) h) using 1
    · rw [map_pow, map_ϖ]
    · ext : 2; simp [g, ← e, pow_add, pow_mul]
  have := mul_dvd_mul (key rfl (up_mem h)) (key (add_comm m n) (up_mem h'))
  rw [← pow_add, ← map_mul] at this
  have : up x * up y ∈ tail _ (n + m) := mem_tail.2 fun i l => IsReduced.eq_zero _ ⟨_, mem_tail.1 (mem_tail_of_dvd this) i l⟩
  have := map_mem_tail (κ := ι) (g := eval₂Hom ι id) (by simp) this
  rwa [map_mul, map_up, map_up] at this

theorem pow_mem_tail (h : res x = 0) (n : ℕ) : x ^ n ∈ tail ι n := by
  induction n with
  | zero => simp [mem_tail]
  | succ n ih => exact pow_succ x n ▸ mul_mem_tail ih (mem_tail_one.2 h)

instance : IsLocalHom (res (ι := ι)) := by
  refine ⟨fun x u => ?_⟩
  obtain ⟨a, e⟩ := u.exists_right_inv
  let z := 1 - x * teich ι a
  have m := pow_mem_tail (x := z) (by simp [z, e])
  obtain ⟨y, h⟩ := exists_limit (x := fun n => ∑ i ∈ .range n, z ^ i) (by simpa [Finset.sum_range_succ])
  refine .of_mul_eq_one (teich ι a * y) (eq_of_tail fun n => ?_).symm
  convert add_mem (Ideal.mul_mem_left _ (1 - z) (h n)) (m n) using 1
  rw [mul_sub, mul_neg_geom_sum]; simp only [z]; ring

theorem isUnit_iff : IsUnit x ↔ IsUnit (res x) := (isUnit_map_iff res x).symm

theorem res_surjective : Function.Surjective (res (ι := ι)) := fun a => ⟨teich ι a, rfl⟩

theorem coeff_teich_mul (a : R) (x : Witt ι) (i : ℕ) : (teich ι a * x).coeff i = a ^ F.p ^ i * x.coeff i := by
  suffices teich ι (ev ι (X a)) * x = ⟨fun i => a ^ F.p ^ i * x.coeff i⟩ by rw [ev_X] at this; rw [this]
  refine ((rep_single (X a)).mul (rep x)).eq ⟨fun i => X a ^ F.p ^ i * X (x.coeff i), by simp, fun n => ?_⟩ rfl
  simp only [Pi.mul_apply, ghost, Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.dvd_sum fun i m => ?_
  obtain ⟨e, h⟩ := Nat.exists_eq_add_of_le ((Finset.mem_range.1 m).le.trans (le_mul (F := F) n))
  convert dvd_zero _
  simp only [term, h, Nat.add_sub_cancel_left, Nat.sub_zero]; ring

theorem coeff_sub_teich (x : Witt ι) (i : ℕ) : (x - teich ι (res x)).coeff (i + 1) = x.coeff (i + 1) := by
  suffices x - teich ι (res x) = ⟨fun i => if i = 0 then 0 else x.coeff i⟩ by rw [this]; rfl
  rw [sub_eq_iff_eq_add]; ext i
  rw [coeff_add_of_disjoint (by rintro (_ | _) <;> simp)]
  cases i <;> simp [coeff_teich, res_apply]

def Step (ι κ : F.𝔽 →+* R) (e : ℕ) : Prop := ∀ c, frob ι (e + 1) (ι c) = κ c

namespace Step
variable (s : Step ι κ e)

def φ : Witt ι →ₐ[F.O] Witt κ := map _ s

def δ (_ : Step ι κ e) (x : Witt ι) : Witt κ := ⟨fun i => x.coeff (i + 1) ^ F.p ^ e⟩

@[simp] theorem coeff_φ (x : Witt ι) (i : ℕ) : (s.φ x).coeff i = x.coeff i ^ F.p ^ (e + 1) := rfl
@[simp] theorem res_φ (x : Witt ι) : res (s.φ x) = res x ^ F.p ^ (e + 1) := rfl
@[simp] theorem φ_teich (a : R) : s.φ (teich ι a) = teich κ (a ^ F.p ^ (e + 1)) := map_teich ..
@[simp] theorem coeff_δ (x : Witt ι) (i : ℕ) : (s.δ x).coeff i = x.coeff (i + 1) ^ F.p ^ e := rfl
@[simp] theorem δ_teich (a : R) : s.δ (teich ι a) = 0 := by ext; simp
@[simp] theorem δ_zero : s.δ 0 = 0 := by ext; simp
@[simp] theorem δ_ϖ_mul (x : Witt ι) : s.δ (ϖ ι * x) = s.φ x := by ext; simp [pow_succ', pow_mul]
theorem δ_sub_teich (x : Witt ι) : s.δ (x - teich ι (res x)) = s.δ x := by ext; simp [coeff_sub_teich]

theorem ϖ_mul_δ (h : res x = 0) : ϖ κ * s.δ x = s.φ x := by
  ext (_ | i)
  · rw [← res_apply, ← res_apply]; simp [h]
  · simp [pow_succ, pow_mul]

theorem exists_up : ∃ (μ : _) (t : Step (C : F.𝔽 →+* MvPolynomial R F.𝔽) μ e) (g : Witt C →ₐ[F.O] Witt ι) (g' : Witt μ →ₐ[F.O] Witt κ),
    (∀ x, g (up x) = x) ∧ (∀ x, g' (t.φ x) = s.φ (g x)) ∧ ∀ x, g' (t.δ x) = s.δ (g x) := by
  have t : Step (C : F.𝔽 →+* MvPolynomial R F.𝔽) ((frob C (e + 1)).comp C) e := fun _ => rfl
  refine ⟨_, t, map (eval₂Hom ι id) (by simp), map (eval₂Hom ι id) fun c => by simpa using s c, by simp, fun x => ?_, fun x => ?_⟩ <;> ext <;> simp

theorem δ_add (h : res x = 0) (h' : res y = 0) : s.δ (x + y) = s.δ x + s.δ y := by
  obtain ⟨μ, t, g, g', a, -, c⟩ := s.exists_up
  replace h := mem_tail_one.1 (up_mem (mem_tail_one.2 h))
  replace h' := mem_tail_one.1 (up_mem (mem_tail_one.2 h'))
  have : t.δ (up x + up y) = t.δ (up x) + t.δ (up y) := isRegular_ϖ.left (by simp [mul_add, ϖ_mul_δ, h, h'])
  simpa [a, c] using congr(g' $this)

theorem δ_mul (x : Witt ι) (h : res y = 0) : s.δ (x * y) = s.φ x * s.δ y := by
  obtain ⟨μ, t, g, g', a, b, c⟩ := s.exists_up
  replace h := mem_tail_one.1 (up_mem (mem_tail_one.2 h))
  have : t.δ (up x * up y) = t.φ (up x) * t.δ (up y) := isRegular_ϖ.left (by simp [mul_left_comm (ϖ μ), ϖ_mul_δ, h])
  simpa [a, b, c] using congr(g' $this)

end Step
end RamanujanBound.Witt
