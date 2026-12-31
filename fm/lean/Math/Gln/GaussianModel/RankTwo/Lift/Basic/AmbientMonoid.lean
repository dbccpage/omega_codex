import Gln.GaussianModel.RankTwo.Lift.Defs
import Gln.GaussianModel.RankTwo.Foundations.TensorProducts.Monoid
import Gln.GaussianModel.RankTwo.Foundations.LangtonValuedLattices.Exponent

noncomputable section

namespace RankTwoForms.Lift

open GaussianFoundations GaussianFoundations.Galois Maass Lin.Sub ValuedField

variable {K : Lin} [Tensor K] [ValuedField K] {P : Type} {N M Q : Amb K P} {S : Set Site} {Γ : K.Mod Unit} {p q : Amb K P → Prop}

theorem len_mul_target (X J Y : K.Mod Unit) (A B : K.Sub Unit) (w : X ≲ J ⊔ sub A := by within) (b : Y ≲ ball 0 := by within)
    (h : Apart (X.prod (J.prod (sub A))) (Y.prod (sub B)) := by sites) :
    len (X * Y) (J * Y ⊔ sub (A ⊔ B)) = len X (J ⊔ sub A) * exc (span Y) B := by
  rw [← fibreRank_sup_sub Y B, ← len_mul_left X (J ⊔ sub A) (Y ⊔ sub B), sup_sub_mul_sup_sub (I := J) (J := Y), len_inf_of_le, mul_sup_eq (I := X) (J := Y),
    len_sup_of_le]
  · rw [mul_sub_eq]; exact le_sup_of_le_right (sub_le_sub_iff_le.2 (inf_le_right.trans le_sup_right))
  · rw [← span_le_iff, span_mul]
    exact inf_le_inf (by simpa [span_sub] using w.span_le) (by simp [span_sub])

namespace Amb

instance : CommMonoid (Amb K P) where
  mul_assoc _ _ _ := by apply Amb.ext <;> first | (funext _; simp [sup_assoc, add_assoc]; done) | simp [Set.union_assoc, mul_assoc, add_assoc]
  one_mul _ := by apply Amb.ext <;> first | (funext _; simp; done) | simp
  mul_one _ := by apply Amb.ext <;> first | (funext _; simp; done) | simp
  mul_comm _ _ := Amb.ext (Set.union_comm ..) (mul_comm ..) (funext fun _ => sup_comm ..) (mul_comm ..) (funext fun _ => add_comm ..) (max_comm ..)
    (add_comm ..)

def size (N : Amb K P) : ℝ := N.tot + N.count

theorem size_eq (N : Amb K P) : N.size = N.tot + N.count := rfl

theorem tot_def (N : Amb K P) : N.tot = N.deg true + N.deg false := rfl

theorem tot_eq (N : Amb K P) (i) : N.tot = N.deg i + N.deg (!i) := by cases i <;> simp [tot, add_comm]

theorem vol_eq (N : Amb K P) (i) : N.vol = N.deg i * N.deg (!i) := by cases i <;> simp [vol, mul_comm]

@[simp] theorem mul_tot (N M : Amb K P) : (N * M).tot = N.tot + M.tot := by simp only [tot, mul_deg]; ring

@[simp] theorem one_tot : (1 : Amb K P).tot = 0 := by simp [tot]

@[simp] theorem const_tot (S Γ) : (const S Γ : Amb K P).tot = 0 := by simp [tot]

@[simp] theorem mul_size (N M : Amb K P) : (N * M).size = N.size + M.size := by simp only [size, mul_tot, mul_count, Nat.cast_add]; ring

@[simp] theorem one_size : (1 : Amb K P).size = 0 := by simp [size]

@[simp] theorem const_size (S Γ) : (const S Γ : Amb K P).size = 0 := by simp [size]

theorem mul_vol (N M : Amb K P) (i) : (N * M).vol = (N.deg i + M.deg i) * (N.deg (!i) + M.deg (!i)) := vol_eq _ i

@[simp] theorem mul_const_vol (N : Amb K P) (S Γ) : (N * const S Γ).vol = N.vol := by simp [vol]

namespace Valid

protected theorem one : (1 : Amb K P).Valid := by constructor <;> simp [exc]

protected theorem mul (n : N.Valid) (m : M.Valid) (d : Disjoint N.sites M.sites) : (N * M).Valid := by
  have := n.lies; have := m.lies; have a := n.kernel_on; have b := m.kernel_on
  refine ⟨n.countable.union m.countable, ?_, fun z => ?_, ?_, fun z => ?_, mul_pos n.rank_pos m.rank_pos,
    fun i => add_nonneg (n.deg_nonneg i) (m.deg_nonneg i)⟩
  · simp only [mul_sites, mul_source]; sites
  · simp only [mul_sites, mul_kernel]; sites [a z, b z]
  · simpa using mul_le_ball n.integral m.integral
  · have := a z; have := b z
    have i := n.integral; have j := m.integral; have := mul_le_ball i j
    have e := len_mul_target N.source (twist 1 N.source) M.source (N.kernel z) (M.kernel z)
    rwa [twist_mul, len_target (N.source * M.source) _ zero_le_one, len_target N.source _ zero_le_one, n.rank_eq, m.rank_eq, one_mul, one_mul] at e

protected theorem const (c : S.Countable) (l : Lies S Γ) (i : Γ ≤ ball 0) (r : 0 < rk (span Γ)) : (const S Γ : Amb K P).Valid :=
  ⟨c, l, fun _ => by simp, i, fun _ => by simp, r, fun _ => le_rfl⟩

variable (n : N.Valid)
include n

theorem vol_nonneg : 0 ≤ N.vol := mul_nonneg (n.deg_nonneg _) (n.deg_nonneg _)

theorem tot_nonneg : 0 ≤ N.tot := add_nonneg (n.deg_nonneg _) (n.deg_nonneg _)

theorem deg_le_tot (i) : N.deg i ≤ N.tot := by linarith [N.tot_eq i, n.deg_nonneg (!i)]

theorem size_nonneg : 0 ≤ N.size := add_nonneg n.tot_nonneg (Nat.cast_nonneg _)

theorem rank_le [Nonempty P] : N.rank ≤ rk (span N.source) := n.rank_eq (Classical.arbitrary P) ▸ excess_le_rk₂ ..

end Valid

theorem tot_le_size (N : Amb K P) : N.tot ≤ N.size := le_add_of_nonneg_right (Nat.cast_nonneg _)

theorem isConst_const (c : S.Countable) (l : Lies S Γ) (i : Γ ≤ ball 0) (r : 0 < rk (span Γ)) : (const S Γ : Amb K P).IsConst :=
  ⟨.const c l i r, rfl⟩

namespace IsConst

protected theorem one : (1 : Amb K P).IsConst := ⟨.one, Amb.ext rfl rfl rfl (by simp) rfl rfl rfl⟩

variable (h : Q.IsConst)
include h

theorem valid : Q.Valid := h.1

theorem kernel (z) : Q.kernel z = ⊥ := by rw [h.2]; rfl

theorem rank : Q.rank = rk (span Q.source) := congrArg Amb.rank h.2

theorem deg (i) : Q.deg i = 0 := by rw [h.2]; rfl

theorem gen : Q.gen = 0 := congrArg Amb.gen h.2

theorem count : Q.count = 0 := congrArg Amb.count h.2

theorem tot : Q.tot = 0 := by simp [Amb.tot, h.deg]

theorem size : Q.size = 0 := by simp [Amb.size, h.tot, h.count]

theorem mul_vol (N : Amb K P) : (N * Q).vol = N.vol := by simp [vol, h.deg]

protected theorem mul (m : M.IsConst) (d : Disjoint Q.sites M.sites) : (Q * M).IsConst := by
  refine ⟨h.1.mul m.1 d, Amb.ext rfl rfl (funext fun z => ?_) ?_ (funext fun i => ?_) ?_ ?_⟩
  · simp [h.kernel, m.kernel]
  · have : Indep (span Q.source) (span M.source) := by sites [h.1.lies, m.1.lies]
    simp only [mul_rank, const_rank, mul_source, span_mul, h.rank, m.rank]
    exact this.rk_inf.symm
  · simp [h.deg, m.deg]
  · simp [h.gen, m.gen]
  · simp [h.count, m.count]

end IsConst

namespace Prod

theorem mono (h : Prod p N) (l : ∀ N, p N → q N) : Prod q N := by
  induction h with
  | one => exact .one
  | of h => exact .of (l _ h)
  | mul _ _ d a b => exact a.mul b d

theorem valid_of (h : Prod p N) (l : ∀ N, p N → N.Valid) : N.Valid := by
  induction h with
  | one => exact .one
  | of h => exact l _ h
  | mul _ _ d a b => exact a.mul b d

theorem deg_eq_zero {i} (h : Prod p N) (l : ∀ N, p N → N.deg i = 0) : N.deg i = 0 := by induction h <;> simp [*]

theorem gen_le {g} (h : Prod p N) (l : ∀ N, p N → N.gen ≤ g) : N.gen ≤ g := by induction h <;> simp [*]

theorem split (h : Prod p N) (q : Amb K P → Prop) :
    ∃ A B, Prod (fun N => p N ∧ q N) A ∧ Prod (fun N => p N ∧ ¬q N) B ∧ Disjoint A.sites B.sites ∧ A * B = N := by
  induction h with
  | one => exact ⟨1, 1, .one, .one, by simp, by simp⟩
  | @of N h =>
    by_cases k : q N
    · exact ⟨N, 1, .of ⟨h, k⟩, .one, by simp, by simp⟩
    · exact ⟨1, N, .one, .of ⟨h, k⟩, by simp, by simp⟩
  | mul _ _ d a b =>
    obtain ⟨A, B, a, b', e, rfl⟩ := a
    obtain ⟨C, D, c, d', f, rfl⟩ := b
    simp only [mul_sites] at d
    exact ⟨A * C, B * D, a.mul c (by sites), b'.mul d' (by sites), by simp only [mul_sites]; sites, mul_mul_mul_comm ..⟩

end Prod

end Amb

end RankTwoForms.Lift
