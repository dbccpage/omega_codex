import Gln.GaussianModel.TensorProducts.Crossing.Sublattices
import Gln.GaussianModel.FormsAsCovers.SheafTests.Tubes.NestedLattices

noncomputable section
namespace GaussianTensorProducts.Cross
open Grand Grand.Chain FormsAsCovers.Tube FormsAsCovers.Tests MeasureTheory Set
open scoped Matrix Classical

variable {n ℓ j : ℕ} {c : Chain n} {t : ℝ} {v w : Fin n → ℤ} {K : Submodule ℤ (Fin n → ℤ)} {g : GL (Fin n) ℝ} {u : GL (Fin n) 𝔸.Zhat} {A : Matrix (Fin n) (Fin n) ℤ}

def older (c : Chain n) (t : ℝ) : Submodule ℤ (Fin n → ℤ) := ((points c (start c - t)).comap ι).toIntSubmodule

def subAge (c : Chain n) (K : Submodule ℤ (Fin n → ℤ)) : ℝ := sSup {t | K ≤ older c t}

def lasts (c : Chain n) (K : Submodule ℤ (Fin n → ℤ)) : ℝ := volume.real {t | 0 < t ∧ older c t = K}

theorem lasts_nonneg : 0 ≤ lasts c K := measureReal_nonneg

theorem older_anti (c : Chain n) : Antitone (older c) := fun _ _ l _ m => points_mono c (sub_le_sub_left l _) m

theorem mem_older (s : Stays c) (z : v ≠ 0) : v ∈ older c t ↔ t ≤ age c v := (s.mem_points z).trans (sub_le_sub_iff_left _)

theorem older_eq_top (s : Stays c) : older c t = ⊤ ↔ t ≤ 0 := by
  rw [← le_sub_self_iff (start c), ← s.grid_le_iff, Submodule.eq_top_iff']
  exact ⟨fun h _ ⟨v, e⟩ => e ▸ h v, fun h v => h (ι_mem v)⟩

theorem exists_of_lasts (h : lasts c K ≠ 0) : ∃ t, 0 < t ∧ older c t = K := nonempty_of_measureReal_ne_zero h

theorem range_le : A.mulVecLin.range ≤ K ↔ ∀ k, A.col k ∈ K := by rw [Matrix.range_mulVecLin, Submodule.span_le, range_subset_iff]; rfl

theorem stay_sub (s : Stays c) (e : g.1 = A.map Int.cast) (ne : A.mulVecLin.range ≠ ⊤) : stay ((join g u)⁻¹ • c) (grid n) =
    (start c - c.G (join g u • origin n) - ·) ⁻¹' {t | 0 < t ∧ older c t = A.mulVecLin.range} := by
  ext t
  have k (v) : v ∈ older c (start c - c.G (join g u • origin n) - t) ↔ ι v ∈ points c (t + c.G (join g u • origin n)) := by
    rw [older, sub_sub, sub_sub_cancel, add_comm]; rfl
  have m (v) : ι v ∈ points ((join g u)⁻¹ • c) t ↔ ι (A *ᵥ v) ∈ points c (t + c.G (join g u • origin n)) := by rw [mem_points_inv, mulVec_ι e]
  refine ⟨fun h => ?_, fun ⟨(l : 0 < _ - t), (o : older c (_ - t) = _)⟩ => ?_⟩
  · have : older c (start c - c.G (join g u • origin n) - t) = A.mulVecLin.range :=
      le_antisymm (fun v o => mem_points_of_le e h.2.le ((k v).1 o)) (by rintro _ ⟨v, rfl⟩; exact (k _).2 ((m v).1 (h.2.ge (ι_mem v))))
    exact ⟨not_le.1 (mt (older_eq_top s).2 (this ▸ ne)), this⟩
  have lt : t + c.G (join g u • origin n) < stop c := by linarith [s.start_lt]
  refine ⟨?_, (points_le_of_mem e (s.points_le lt) fun v h => o.le ((k v).2 h)).antisymm ?_⟩
  · rw [join_inv, mem_times_smul, ← join_inv, inv_inv]; exact s.mem_times lt
  rintro _ ⟨v, rfl⟩
  exact (m v).2 ((k _).1 (o.ge ⟨v, rfl⟩))

theorem stays_sub (s : Stays c) (e : g.1 = A.map Int.cast) (h : lasts c A.mulVecLin.range ≠ 0) : Stays ((join g u)⁻¹ • c) := by
  obtain ⟨t, l, o⟩ := exists_of_lasts h
  refine ⟨by simpa using s.sharp, start c - c.G (join g u • origin n) - t, ?_⟩
  simp [stay_sub s e (o ▸ mt (older_eq_top s).1 l.not_ge), l, o]

theorem duration_sub (s : Stays c) (e : g.1 = A.map Int.cast) (ne : A.mulVecLin.range ≠ ⊤) (h : Stays ((join g u)⁻¹ • c)) :
    duration ((join g u)⁻¹ • c) = lasts c A.mulVecLin.range := by
  rw [duration, ← Real.volume_real_Ico_of_le h.start_lt.le, ← h.stay_eq, stay_sub s e ne]
  exact congrArg ENNReal.toReal ((Measure.measurePreserving_sub_left volume _).measure_preimage_equiv (f := .subLeft _) _)

namespace Subs
variable (L : Subs n ℓ j) {x : L.ι}

theorem col_mat (x k) : (L.mat x).col k = ℓ ^ L.c x k • (L.γ x).1.col k := by ext; simp [smith, mul_comm]

def short (x : L.ι) (k : Fin n) : Fin n → ℤ := fun i => (L.γ x).1 i k % ℓ ^ (j + 1)

theorem abs_short_le (x k i) : |L.short x k i| ≤ ℓ ^ (j + 1) :=
  have : (0 : ℤ) < ℓ ^ (j + 1) := mod_cast pow_pos L.prime.pos _
  (abs_of_nonneg (Int.emod_nonneg _ this.ne')).trans_le (Int.emod_lt_of_pos _ this).le

theorem exists_short (x k) : ∃ v, (L.γ x).1.col k = L.short x k + ℓ ^ (j + 1) • v :=
  ⟨fun i => (L.γ x).1 i k / ℓ ^ (j + 1), funext fun i => by simp [short, Int.emod_add_mul_ediv]⟩

theorem col_ne_smul (x k) : (L.γ x).1.col k ≠ ℓ • v := fun e => by
  have := congrArg (fun v => ((L.γ x)⁻¹.1 *ᵥ v) k) e
  simp only [← Matrix.mulVec_single_one, Matrix.mulVec_mulVec, Units.inv_mul, Matrix.one_mulVec, Pi.single_eq_same, Matrix.mulVec_smul, Pi.smul_apply] at this
  exact L.prime.not_dvd_one (Int.natCast_dvd_natCast.1 ⟨_, this.trans (nsmul_eq_mul ..)⟩)

theorem col_ne (x k) : (L.γ x).1.col k ≠ 0 := by simpa using L.col_ne_smul (v := 0) x k

theorem short_ne (x k) : L.short x k ≠ 0 := fun z => let ⟨_, e⟩ := L.exists_short x k; L.col_ne_smul x k (by rw [e, z, zero_add, pow_succ', mul_smul])

theorem sub_ne_top (h : L.len x ≠ 0) : L.sub x ≠ ⊤ := fun e => by
  obtain ⟨_, _, -, k, -⟩ := exists_quotient (γ := 1) (c := 0) L.prime (le_top.trans (e.ge.trans_eq (L.sub_eq x)))
  exact h (Nat.eq_zero_of_add_eq_zero_right (k.symm.trans Finset.sum_const_zero))

theorem comparable {y} (a : lasts c (L.sub x) ≠ 0) (b : lasts c (L.sub y) ≠ 0) : x ≤ y ∨ y ≤ x := by
  obtain ⟨⟨s, -, a⟩, t, -, b⟩ := And.intro (exists_of_lasts a) (exists_of_lasts b)
  simp only [← L.sub.le_iff_le, ← a, ← b]
  exact (le_total t s).imp (older_anti c ·) (older_anti c ·)

end Subs

structure Long (ℓ : ℕ) (c : Chain n) : Prop where
  prime : ℓ.Prime
  stays : Stays c
  pos : 0 < c.zp ℓ
  lt : c.zp ℓ < duration c

namespace Long
variable (h : Long ℓ c)
include h

theorem age_pow (z : v ≠ 0) (m : ℕ) : age c (ℓ ^ m • v) = age c v + m * c.zp ℓ := by
  induction m with
  | zero => simp
  | succ m ih => rw [pow_succ', mul_smul, h.stays.age_nsmul h.prime.ne_zero h.lt (smul_ne_zero (pow_ne_zero _ h.prime.ne_zero) z), ih]; push_cast; ring

theorem pow_mem_iff (z : v ≠ 0) {m : ℕ} : ℓ ^ m • v ∈ older c t ↔ t ≤ age c v + m * c.zp ℓ := by
  rw [mem_older h.stays (smul_ne_zero (pow_ne_zero _ h.prime.ne_zero) z), h.age_pow z]

theorem pow_mem {m : ℕ} (l : t ≤ m * c.zp ℓ) (v) : ℓ ^ m • v ∈ older c t := by
  obtain rfl | z := eq_or_ne v 0
  · simp
  exact (h.pow_mem_iff z).2 (le_add_of_nonneg_of_le (h.stays.age_nonneg v) l)

theorem exists_index (s : Stays ((join g u)⁻¹ • c)) (l : 1 ≤ |g.1.det|) : ∃ (A : Matrix _ _ ℤ) (b : ℕ), g.1 = A.map Int.cast ∧ A.det.natAbs = ℓ ^ b := by
  obtain ⟨A, e⟩ := h.stays.exists_sub s l
  obtain ⟨t, m⟩ := s.nonempty
  obtain ⟨b, k⟩ := exists_nat_ge ((start c - (t + c.G (join g u • origin n))) / c.zp ℓ)
  obtain ⟨C, o⟩ := exists_factor (A := (ℓ ^ b : ℤ) • 1) (A' := A) (by
    rintro _ ⟨v, rfl⟩
    have : ι (ℓ ^ b • v) ∈ points c _ := h.pow_mem ((div_le_iff₀ h.pos).1 k) v
    rw [sub_sub_cancel] at this
    rw [Matrix.mulVecLin_apply, Matrix.smul_mulVec, Matrix.one_mulVec, ← Nat.cast_pow, natCast_zsmul]
    exact mem_points_of_le e m.2.le this)
  obtain ⟨i, -, d⟩ := (Nat.dvd_prime_pow h.prime (m := b * n) (i := A.det.natAbs)).1 ⟨C.det.natAbs, by
    rw [← Int.natAbs_mul, ← Matrix.det_mul, ← o, Matrix.det_smul]; simp [pow_mul]⟩
  exact ⟨A, i, e, d⟩

variable (L : Subs n ℓ j) (x : L.ι)

theorem le_short (l : t ≤ (j + 1 : ℕ) * c.zp ℓ) (k) : t ≤ age c (L.short x k) ↔ t ≤ age c ((L.γ x).1.col k) := by
  obtain ⟨v, e⟩ := L.exists_short x k
  rw [← mem_older h.stays (L.short_ne x k), ← mem_older h.stays (L.col_ne x k), e, Submodule.add_mem_iff_left _ (h.pow_mem l v)]

theorem exists_young : ∃ k, age c (L.short x k) = 0 := by
  have := Fin.pos_iff_nonempty.1 (Nat.pos_of_ne_zero c.dim_ne_zero)
  obtain ⟨k, m⟩ := Finite.exists_min fun k => age c (L.short x k)
  refine ⟨k, le_antisymm ?_ (h.stays.age_nonneg _)⟩
  have l := (range_le (A := L.γ x)).2 fun i => (mem_older h.stays (L.col_ne x i)).2 ((h.le_short L x (min_le_right ..) i).1 (min_le_of_left_le (m i)))
  exact (min_le_iff.1 ((older_eq_top h.stays).1 (top_unique fun v _ => l (Matrix.mulVec_surjective_iff_isUnit.2 (L.γ x).isUnit v)))).resolve_right
    (mul_pos (by positivity) h.pos).not_ge

theorem sub_le : L.sub x ≤ older c t ↔ ∀ k, t ≤ age c (L.short x k) + L.c x k * c.zp ℓ := by
  have p (k) : 0 ≤ L.c x k * c.zp ℓ := mul_nonneg (by simp) h.pos.le
  obtain ⟨i, z⟩ := h.exists_young L x
  have b : L.c x i * c.zp ℓ < (j + 1 : ℕ) * c.zp ℓ :=
    mul_lt_mul_of_pos_right (mod_cast Nat.lt_succ_of_le ((Finset.single_le_sum (by simp) (Finset.mem_univ i)).trans (L.le x))) h.pos
  have := (h.le_short L x (min_le_right (age c ((L.γ x).1.col i)) _) i).2 (min_le_left ..)
  rw [L.sub_eq, range_le]
  simp only [L.col_mat, h.pow_mem_iff (L.col_ne x _), ← sub_le_iff_le_add]
  exact ⟨fun l k => (h.le_short L x (by have := l i; have := p k; have := p i; grind) k).2 (l k), fun l k => (h.le_short L x (by linarith [l i, p k]) k).1 (l k)⟩

theorem isLeast : IsLeast (range fun k => age c (L.short x k) + L.c x k * c.zp ℓ) (subAge c (L.sub x)) := by
  have := Fin.pos_iff_nonempty.1 (Nat.pos_of_ne_zero c.dim_ne_zero)
  obtain ⟨k, m⟩ := Finite.exists_min fun k => age c (L.short x k) + L.c x k * c.zp ℓ
  rw [subAge, IsGreatest.csSup_eq (s := {t | L.sub x ≤ older c t}) ⟨(h.sub_le L x).2 m, fun _ l => (h.sub_le L x).1 l k⟩]
  exact ⟨⟨k, rfl⟩, forall_mem_range.2 m⟩

theorem le_subAge : t ≤ subAge c (L.sub x) ↔ L.sub x ≤ older c t := by rw [h.sub_le, le_isGLB_iff (h.isLeast L x).isGLB]; exact forall_mem_range

theorem sum_lasts : ∑ y with x ≤ y, lasts c (L.sub y) = subAge c (L.sub x) := by
  have k {t} := h.le_subAge L x (t := t)
  have e : Ioc 0 (subAge c (L.sub x)) = ⋃ y ∈ ({y | x ≤ y} : Finset _), {t | 0 < t ∧ older c t = L.sub y} := by
    ext t
    simp only [mem_Ioc, k, mem_iUnion, Finset.mem_filter_univ]
    exact ⟨fun ⟨p, l⟩ => let ⟨y, e⟩ := L.upper l ⟨x, rfl⟩; ⟨y, L.sub.le_iff_le.1 (e ▸ l), p, e.symm⟩, fun ⟨y, l, p, e⟩ => ⟨p, e ▸ L.sub.monotone l⟩⟩
  rw [← sub_zero (subAge ..), ← Real.volume_real_Ioc_of_le (k.2 (le_top.trans ((older_eq_top h.stays).2 le_rfl).ge)), e]
  refine (measureReal_biUnion_finset (fun a _ b _ o => disjoint_left.2 fun _ p q => o (L.sub.injective (p.2.symm.trans q.2))) (fun y _ => ?_) fun y m => ?_).symm
  · exact OrdConnected.measurableSet ⟨fun a p b q t m => ⟨p.1.trans_le m.1, ((older_anti c m.1).trans_eq p.2).antisymm (q.2.ge.trans (older_anti c m.2))⟩⟩
  exact measure_ne_top_of_subset (fun t o => e.ge (mem_biUnion m o)) (by simp)

end Long
end GaussianTensorProducts.Cross
