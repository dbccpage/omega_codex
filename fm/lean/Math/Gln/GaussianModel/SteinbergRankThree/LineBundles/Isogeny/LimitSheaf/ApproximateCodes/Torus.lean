import Gln.GaussianModel.SteinbergRankThree.LineBundles.Isogeny.LimitSheaf.ApproximateCodes.Defs
noncomputable section
namespace SteinbergRankThree.Isogeny.Limit.Average
open Function
open scoped UpperHalfPlane
variable {ι Ω : Type} {τ : Bool → ℍ} {ν : ℕ} {x x' : Bool → ι → ℂ} {f f' : Bool} {s t : ι → ℤ} {y z : ℂ} {σ : ℍ}

variable (ι τ) in
def Torus : Type := (Bool → ι → ℂ) ⧸ AddSubgroup.pi .univ fun f => .pi .univ fun _ : ι => periods (τ f)

instance : AddCommGroup (Torus ι τ) := QuotientAddGroup.Quotient.addCommGroup _
instance : DecidableEq (Torus ι τ) := Classical.decEq _

variable (τ) in
def pt : (Bool → ι → ℂ) →+ Torus ι τ := QuotientAddGroup.mk' _

def Torus.lift (z : Torus ι τ) : Bool → ι → ℂ := Quotient.out z

@[simp] theorem pt_lift (z : Torus ι τ) : pt τ z.lift = z := Quotient.out_eq z

theorem pt_eq_zero : pt τ x = 0 ↔ ∀ f i, x f i ∈ periods (τ f) := (QuotientAddGroup.eq_zero_iff x).trans (by simp only [AddSubgroup.mem_pi, Set.mem_univ, true_imp_iff])

theorem same_iff : Same τ x x' ↔ pt τ x' = pt τ x := by rw [← sub_eq_zero, ← map_sub, pt_eq_zero]; rfl

theorem along_apply (i) : along f s y f' i = if f' = f then s i * y else 0 := by
  rw [along, Pi.single_apply]; split <;> rfl

theorem along_add : along f s (y + z) = along f s y + along f s z := by ext g; by_cases h : g = f <;> simp [along_apply, h, mul_add]

theorem add_along : along f (s + t) y = along f s y + along f t y := by ext g; by_cases h : g = f <;> simp [along_apply, h, add_mul]

theorem smul_along (n : ℤ) : along f (n • s) y = along f s (n * y) := by ext g; simp [along_apply, mul_assoc, mul_left_comm]

theorem along_div : along f s (y / z) = z⁻¹ • along f s y := by ext g; simp [along_apply, div_eq_inv_mul, mul_left_comm]

theorem pt_along (h : y ∈ periods (τ f)) : pt τ (along f s y) = 0 := pt_eq_zero.2 fun g i => by
  rw [along_apply]; split
  exacts [‹g = f› ▸ int_mul_mem_periods _ h, zero_mem _]

def spot (σ : ℍ) (y : ℂ) (ω : Fin ν × Fin ν) : ℂ := (y + smallPeriod σ ω) / ν

theorem along_spot (ω : Fin ν × Fin ν) : along f s (spot σ y ω) = (ν : ℂ)⁻¹ • along f s y + along f s (spot σ 0 ω) := by
  simp only [spot, add_div, along_add, zero_add, along_div]

variable [NeZero ν]

theorem mul_spot (ω : Fin ν × Fin ν) : ν * spot σ y ω = y + smallPeriod σ ω := mul_div_cancel₀ _ (NeZero.ne _)

theorem eq_of_spot {n : ℤ} (c : IsCoprime (ν : ℤ) n) {a b : Fin ν × Fin ν} (h : n * (spot σ y a - spot σ y b) ∈ periods σ) : a = b := by
  obtain ⟨p, h⟩ := h
  have e : (ν : ℤ) • p = n • (((a.1.1 : ℤ), (a.2.1 : ℤ)) - ((b.1.1 : ℤ), (b.2.1 : ℤ))) := period_injective σ <| by
    rw [map_zsmul, map_zsmul, h, map_sub, zsmul_eq_mul, zsmul_eq_mul, Int.cast_natCast, mul_left_comm, mul_sub, mul_spot, mul_spot,
      add_sub_add_left_eq_sub]; rfl
  have k (a b : Fin ν) {m : ℤ} (e : ν * m = n * (a.1 - b.1)) : a = b :=
    Fin.ext (Nat.ModEq.eq_of_lt_of_lt (Nat.modEq_of_dvd (c.dvd_of_dvd_mul_left ⟨m, e.symm⟩)).symm a.2 b.2)
  exact Prod.ext (k _ _ (congrArg Prod.fst e)) (k _ _ (congrArg Prod.snd e))

theorem apart_spot {α : Type} {y : α → ℂ} (h : Apart σ y) : Apart σ fun p : α × Fin ν × Fin ν => spot σ (y p.1) p.2 := by
  rintro ⟨i, a⟩ ⟨j, b⟩ n m
  obtain rfl : i = j := by_contra fun n => h n <| by
    convert add_mem (sub_mem (int_mul_mem_periods ν m) (smallPeriod_mem a)) (smallPeriod_mem b) using 1
    rw [Int.cast_natCast, mul_sub, mul_spot, mul_spot]; ring
  exact n (congrArg _ (eq_of_spot isCoprime_one_right (by simpa using m)))

variable (τ ν) in
structure Cycle [AddCommGroup Ω] (h : Ω → Bool → ι → ℂ) : Prop where
  add (a b) : pt τ (h (a + b)) = pt τ (h a) + pt τ (h b)
  torsion (a) : ν • pt τ (h a) = 0
  eq_zero (a) : (∀ f i, h a f i ∈ periods (τ f)) → a = 0

theorem pt_spot_add (a b : Fin ν × Fin ν) :
    pt τ (along f s (spot (τ f) 0 (a + b))) = pt τ (along f s (spot (τ f) 0 a)) + pt τ (along f s (spot (τ f) 0 b)) := by
  have k (a b : Fin ν) : ∃ m : ℕ, ((a + b).1 + ν * m : ℂ) = a.1 + b.1 := ⟨_, mod_cast Nat.mod_add_div (a.1 + b.1) ν⟩
  obtain ⟨⟨m, e⟩, n, e'⟩ := And.intro (k a.1 b.1) (k a.2 b.2)
  rw [← add_zero (pt τ _), ← pt_along (f := f) (s := s) (period_mem (m, n))]
  simp only [← map_add, ← along_add]
  refine congrArg (pt τ <| along f s ·) (mul_left_cancel₀ (NeZero.ne (ν : ℂ)) ?_)
  simp only [mul_add, mul_spot, smallPeriod, period_apply, Prod.fst_add, Prod.snd_add, Int.cast_natCast]
  linear_combination e + e' * τ f

theorem smul_pt_spot (a : Fin ν × Fin ν) : ν • pt τ (along f s (spot (τ f) 0 a)) = 0 := by
  rw [← map_nsmul, spot, along_div, ← Nat.cast_smul_eq_nsmul ℂ, smul_inv_smul₀ (NeZero.ne _), zero_add, pt_along (smallPeriod_mem a)]

theorem eq_zero_of_spot {n : ℤ} (c : IsCoprime (ν : ℤ) n) {a : Fin ν × Fin ν} (h : n * spot σ 0 a ∈ periods σ) : a = 0 :=
  eq_of_spot (σ := σ) (y := 0) c (by simpa [spot, smallPeriod, period_apply] using h)

theorem cycle_line {i} (c : IsCoprime (ν : ℤ) (s i)) : Cycle τ ν fun a : Fin ν × Fin ν => along f s (spot (τ f) 0 a) :=
  ⟨pt_spot_add, smul_pt_spot, fun _ h => eq_zero_of_spot c (by simpa [along_apply] using h f i)⟩

variable (τ ν) in
def Free (q : Pair ι) : Prop :=
  Cycle τ ν fun a : (Fin ν × Fin ν) × Fin ν × Fin ν => along q.f q.s (spot (τ q.f) 0 a.1) + along q.f' q.t (spot (τ q.f') 0 a.2)

theorem Free.of (h : ∀ a b : Fin ν × Fin ν,
    (∀ g i, along f s (spot (τ f) 0 a) g i + along f' t (spot (τ f') 0 b) g i ∈ periods (τ g)) → a = 0 ∧ b = 0) : Free τ ν ⟨f, f', s, t⟩ :=
  ⟨fun a b => by simp only [map_add, Prod.fst_add, Prod.snd_add, pt_spot_add]; abel, by simp [smul_pt_spot], fun a k => Prod.ext_iff.2 (h _ _ k)⟩

theorem free_mixed (n : f ≠ f') {i j} (c : IsCoprime (ν : ℤ) (s i)) (d : IsCoprime (ν : ℤ) (t j)) : Free τ ν ⟨f, f', s, t⟩ :=
  .of fun _ _ h => ⟨eq_zero_of_spot c (by simpa [along_apply, n] using h f i), eq_zero_of_spot d (by simpa [along_apply, n.symm] using h f' j)⟩

theorem free_pure {i j} (c : IsCoprime (ν : ℤ) (s i * t j - s j * t i)) : Free τ ν ⟨f, f, s, t⟩ := .of fun a b h => by
  have k (m n : ℤ) := sub_mem (int_mul_mem_periods m (h f i)) (int_mul_mem_periods n (h f j))
  simp only [along_apply, ite_true] at k
  refine ⟨eq_zero_of_spot (σ := τ f) c ?_, eq_zero_of_spot (σ := τ f) c ?_⟩
  · convert k (t j) (t i) using 1; push_cast; ring
  · convert k (-s j) (-s i) using 1; push_cast; ring

omit [NeZero ν] in
theorem coprime_of_lt (p : ν.Prime) {n : ℤ} (z : n ≠ 0) (l : n.natAbs < ν) : IsCoprime (ν : ℤ) n :=
  Int.isCoprime_iff_gcd_eq_one.2 (Nat.coprime_of_lt_prime (by simpa) l p)

theorem exists_free [Fintype ι] (τ : Bool → ℍ) {q : Pair ι} (h : Compatible q.f q.s q.f' q.t) : ∃ n, ∀ ν [NeZero ν], ν.Prime → n < ν → Free τ ν q := by
  obtain ⟨f, f', s, t⟩ := q
  dsimp only [Compatible] at h
  split_ifs at h with e
  · obtain ⟨i, j, h⟩ := h
    exact ⟨_, fun ν _ p l => e ▸ free_pure (coprime_of_lt p (sub_ne_zero.2 h) l)⟩
  · obtain ⟨⟨i, a⟩, j, b⟩ := And.intro (ne_iff.1 h.1) (ne_iff.1 h.2.1)
    exact ⟨max _ _, fun ν _ p l => free_mixed e (coprime_of_lt p a (max_lt_iff.1 l).1) (coprime_of_lt p b (max_lt_iff.1 l).2)⟩
