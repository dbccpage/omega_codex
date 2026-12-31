import Gln.GaussianModel.FormsAsCovers.SheafTests.CrossingNumbers.SmithLocalSublattices
import Mathlib.Combinatorics.Enumerative.IncidenceAlgebra

noncomputable section
namespace GaussianTensorProducts.Cross
open Finset FormsAsCovers.Tests Matrix
open scoped Classical

structure Subs (n ℓ j : ℕ) where
  ι : Type
  [order : PartialOrder ι]
  [fintype : Fintype ι]
  prime : ℓ.Prime
  γ : ι → GL (Fin n) ℤ
  c : ι → Fin n → ℕ
  ν : ι → ℤ
  sub : ι ↪o Submodule ℤ (Fin n → ℤ)
  sub_eq (x : ι) : sub x = (smith (ℓ : ℤ) (γ x) (c x)).mulVecLin.range
  upper : IsUpperSet (Set.range sub)
  all {A : Matrix (Fin n) (Fin n) ℤ} : Associated A.det ((ℓ : ℤ) ^ j) → ∃ x, ∑ i, c x i = j ∧ sub x = A.mulVecLin.range
  sum (x : ι) : ∑ y with x ≤ y, ν y = ∑ i, c x i
  le (x : ι) : ∑ i, c x i ≤ j

attribute [instance] Subs.order Subs.fintype

variable {n ℓ j : ℕ}

theorem exists_quotient (p : ℓ.Prime) {γ δ : GL (Fin n) ℤ} {c d} (l : (smith (ℓ : ℤ) γ c).mulVecLin.range ≤ (smith (ℓ : ℤ) δ d).mulVecLin.range) :
    ∃ C b, smith (ℓ : ℤ) γ c = smith (ℓ : ℤ) δ d * C ∧ ∑ i, c i = ∑ i, d i + b ∧ C.det.natAbs = ℓ ^ b := by
  obtain ⟨C, e⟩ := exists_factor l
  have k (γ : GL (Fin n) ℤ) (c) : (smith (ℓ : ℤ) γ c).det.natAbs = ℓ ^ ∑ i, c i := by simpa using Int.natAbs_eq_iff_associated.2 (det_smith (ϖ := (ℓ : ℤ)) (γ := γ) (c := c))
  have m := congrArg (·.det.natAbs) e
  simp only [det_mul, Int.natAbs_mul, k] at m
  obtain ⟨b, h⟩ := exists_add_of_le ((Nat.pow_dvd_pow_iff_le_right p.one_lt).1 ⟨_, m⟩)
  exact ⟨C, b, e, h, by simpa [h, pow_add, p.ne_zero] using m.symm⟩

def Subs.of (p : ℓ.Prime) (L : Sublattices (ℓ : ℤ) n j) : Subs n ℓ j :=
  have anti {x y} (l : x ≤ y) : ∑ i, L.c y i ≤ ∑ i, L.c x i := by
    obtain ⟨_, _, -, e, -⟩ := exists_quotient p ((L.sub_eq x).ge.trans ((L.sub.monotone l).trans_eq (L.sub_eq y))); omega
  { ι := {x // ∑ i, L.c x i ≤ j}, prime := p, γ := (L.γ ·), c := (L.c ·), ν := (L.ν ·), sub := (OrderEmbedding.subtype _).trans L.sub, sub_eq := (L.sub_eq ·), le := (·.2)
    upper := by
      rintro _ K l ⟨x, rfl⟩
      obtain ⟨y, rfl⟩ := L.upper l ⟨x, rfl⟩
      exact ⟨⟨y, (anti (L.sub.le_iff_le.1 l)).trans x.2⟩, rfl⟩
    all a := let ⟨x, e, s⟩ := L.all a; ⟨⟨x, e.le⟩, e, s⟩
    sum x := .trans (sum_bij (fun y _ => y.1) (by simp) (fun _ _ _ _ => Subtype.ext)
      (fun y m => ⟨⟨y, (anti (mem_Ici.1 m)).trans x.2⟩, by simpa [← Subtype.coe_le_coe] using m, rfl⟩) fun _ _ => rfl) (L.sum x) }

namespace Subs
variable (L : Subs n ℓ j) {x y : L.ι}

abbrev len (x : L.ι) : ℕ := ∑ i, L.c x i

abbrev mat (x : L.ι) : Matrix (Fin n) (Fin n) ℤ := smith (ℓ : ℤ) (L.γ x) (L.c x)

theorem det_mat (x) : (L.mat x).det.natAbs = ℓ ^ L.len x := by simpa using Int.natAbs_eq_iff_associated.2 (det_smith (ϖ := (ℓ : ℤ)) (γ := L.γ x) (c := L.c x))

theorem factor (l : x ≤ y) : ∃ C b, L.mat x = L.mat y * C ∧ L.len x = L.len y + b ∧ C.det.natAbs = ℓ ^ b :=
  exists_quotient L.prime ((L.sub_eq x).ge.trans ((L.sub.monotone l).trans_eq (L.sub_eq y)))

theorem le_of_factor {C} (e : L.mat x = L.mat y * C) : x ≤ y := by
  rw [← L.sub.le_iff_le, L.sub_eq, L.sub_eq]
  rintro _ ⟨v, rfl⟩
  exact ⟨C *ᵥ v, by simpa using congrArg (· *ᵥ v) e.symm⟩

theorem len_lt (l : x < y) : L.len y < L.len x := by
  obtain ⟨C, _ | b, e, h, d⟩ := L.factor l.le
  · exact (l.not_ge (L.le_of_factor (C := C⁻¹) (by rw [e, mul_nonsing_inv_cancel_right _ _ (Int.isUnit_iff_natAbs_eq.2 d)]))).elim
  omega

theorem card_le_of {A : Matrix (Fin n) (Fin n) ℤ} {d : ℕ} (z : d ≠ 0) {s : Finset L.ι} (h : ∀ x ∈ s, ∃ C, L.mat x = A * C ∧ C.det.natAbs ∣ d) : #s ≤ d ^ (n * n) := by
  have := NeZero.mk z
  choose! C e k using h
  have key {x y} (a : x ∈ s) (b : y ∈ s) (m : ∀ i j, (C y i j : ZMod d) = C x i j) : x ≤ y := by
    choose M m using fun i j => (ZMod.intCast_eq_intCast_iff_dvd_sub ..).1 (m i j)
    obtain ⟨u, o⟩ := Int.natAbs_dvd.1 (Int.natCast_dvd_natCast.2 (k y b))
    refine L.le_of_factor (C := 1 + (C y).adjugate * (u • .of M)) ?_
    rw [e x a, e y b, mul_assoc, mul_add (C y), ← mul_assoc (C y), mul_adjugate, smul_mul, one_mul, mul_one, smul_smul, ← o]
    congr 1; ext i j; exact eq_add_of_sub_eq' (m i j)
  refine (card_le_card_of_injOn (t := univ) (fun x i j => (C x i j : ZMod d)) (by simp [Set.MapsTo]) fun x a y b m => ?_).trans (by simp [pow_mul])
  exact (key a b (congrFun₂ m.symm)).antisymm (key b a (congrFun₂ m))

theorem card_le : Fintype.card L.ι ≤ (ℓ ^ j) ^ (n * n) :=
  L.card_le_of (A := 1) (pow_ne_zero _ L.prime.ne_zero) fun x _ => ⟨_, (one_mul _).symm, L.det_mat x ▸ pow_dvd_pow _ (L.le x)⟩

theorem sum_abs_le {e : L.ι → ℝ} (h : ∀ x, |∑ y with x ≤ y, e y| ≤ 1) (a : ℕ) : ∑ x with L.len x = a, |e x| ≤ 2 ^ a * ((ℓ : ℝ) ^ a) ^ (n * n) := by
  induction a using Nat.strong_induction_on with | _ a ih =>
  have z (b) := pow_ne_zero b L.prime.ne_zero
  have one (x) (m : L.len x = a) : |e x| ≤ 1 + ∑ b ∈ range a, ∑ y with L.len y = b, if x < y then |e y| else 0 := by
    rw [sum_fiberwise_eq_sum_filter, sum_filter_of_ne fun y _ o => by simpa [m] using L.len_lt (ite_ne_right_iff.1 o).1, ← sum_filter]
    have : e x = ∑ y with x ≤ y, e y - ∑ y with x < y, e y := by
      rw [eq_sub_iff_add_eq, ← sum_insert (by simp)]; congr 1; ext; simp [le_iff_eq_or_lt, eq_comm]
    rw [this]; exact (abs_sub ..).trans (add_le_add (h x) (abs_sum_le_sum_abs ..))
  refine (sum_le_sum fun x m => one x (mem_filter.1 m).2).trans ?_
  rw [sum_add_distrib, sum_comm, ← geom_sum_mul_add (1 : ℝ) a |>.trans (by norm_num : _ = (2 : ℝ) ^ a), add_comm, add_mul, mul_one, sum_mul, one_add_one_eq_two]
  refine add_le_add (sum_le_sum fun b m => ?_) ?_
  · obtain ⟨d, rfl⟩ := exists_add_of_le (mem_range.1 m).le
    rw [sum_comm, pow_add, mul_pow, ← mul_assoc]
    grw [← ih b (mem_range.1 m)]
    rw [sum_mul]
    refine sum_le_sum fun y k => ?_
    rw [← sum_filter, sum_const, nsmul_eq_mul, mul_comm]
    gcongr; norm_cast
    refine L.card_le_of (A := L.mat y) (z d) fun x o => ?_
    simp only [mem_filter] at o k
    obtain ⟨C, i, e, l, u⟩ := L.factor o.2.le
    exact ⟨C, e, u ▸ pow_dvd_pow _ (by omega)⟩
  rw [sum_const, nsmul_one, one_mul]; norm_cast
  exact L.card_le_of (A := 1) (z a) fun x m => ⟨_, (one_mul _).symm, by rw [det_mat, (mem_filter.1 m).2]⟩

theorem exists_mu : ∃ μ : L.ι → L.ι → ℝ, (∀ x y, |μ x y| ≤ ((ℓ : ℝ) ^ j) ^ (n * n + 1)) ∧ ∀ x w, ∑ y with y ≤ w, μ x y = if x = w then 1 else 0 := by
  let _ := Fintype.toLocallyFiniteOrder (α := L.ι)
  refine ⟨IncidenceAlgebra.mu ℝ, fun x w => ?_, fun x w => ?_⟩
  · refine (single_le_sum (f := (|IncidenceAlgebra.mu ℝ · w|)) (fun _ _ => abs_nonneg _) (by simp)).trans ((L.sum_abs_le (fun v => ?_) (L.len x)).trans ?_)
    · rw [← sum_subset (s₁ := Icc v w) (by simp +contextual [subset_iff]) (by simp +contextual [IncidenceAlgebra.apply_eq_zero_of_not_le]), IncidenceAlgebra.sum_Icc_mu_left]
      split <;> simp
    have two : (2 : ℝ) ≤ ℓ := mod_cast L.prime.two_le
    have := pow_le_pow_right₀ (one_le_two.trans two) (L.le x)
    rw [pow_succ']; grw [two]; gcongr ?_ * ?_ ^ _
  rw [← IncidenceAlgebra.sum_Icc_mu_right]
  exact (sum_subset (by simp +contextual [subset_iff]) (by simp +contextual [IncidenceAlgebra.apply_eq_zero_of_not_le])).symm

def mu : L.ι → L.ι → ℝ := L.exists_mu.choose

theorem abs_mu_le (x y) : |L.mu x y| ≤ ((ℓ : ℝ) ^ j) ^ (n * n + 1) := L.exists_mu.choose_spec.1 x y

theorem inversion {V : Type} [AddCommGroup V] [Module ℝ V] (e : L.ι → V) (x) : ∑ y, L.mu x y • ∑ w with y ≤ w, e w = e x := by
  simp only [Finset.smul_sum]
  rw [sum_comm' (t' := univ) (s' := fun w => {y | y ≤ w}) (by simp)]
  simp [← Finset.sum_smul, mu, L.exists_mu.choose_spec.2]

theorem nu_eq (x) : ∑ y, L.mu x y * L.len y = L.ν x := by
  simpa only [← Int.cast_sum, L.sum, Int.cast_natCast, smul_eq_mul] using L.inversion (fun y => (L.ν y : ℝ)) x

theorem exists_earlier (s : Finset L.ι) : ∃ T : L.ι → Finset L.ι, (∀ y ∈ s, (∀ w ∈ s, y < w → w ∈ T y) ∧ ∀ w ∈ T y, ¬w ≤ y) ∧
    ∀ F : Finset L.ι → ℂ, ∑ y ∈ s, (F (insert y (T y)) - F (T y)) = F s - F ∅ := by
  induction s using Finset.strongInduction with | H s ih =>
  obtain rfl | ne := s.eq_empty_or_nonempty
  · simp
  obtain ⟨x, m⟩ := s.exists_minimal ne
  obtain ⟨T, a, b⟩ := ih _ (erase_ssubset m.1)
  refine ⟨Function.update T x (s.erase x), fun y k => ?_, fun F => ?_⟩
  · obtain rfl | o := eq_or_ne y x
    · rw [Function.update_self]
      exact ⟨fun w i l => mem_erase.2 ⟨l.ne', i⟩, fun w i l => (mem_erase.1 i).1 (m.eq_of_le (mem_erase.1 i).2 l)⟩
    rw [Function.update_of_ne o]
    exact (a y (mem_erase.2 ⟨o, k⟩)).imp_left fun h w i l => h w (mem_erase.2 ⟨fun e => m.not_lt k (e ▸ l), i⟩) l
  rw [← add_sum_erase _ _ m.1, Function.update_self, insert_erase m.1, sum_congr rfl fun y k => by rw [Function.update_of_ne (mem_erase.1 k).1], b, sub_add_sub_cancel]

end Subs
end GaussianTensorProducts.Cross
