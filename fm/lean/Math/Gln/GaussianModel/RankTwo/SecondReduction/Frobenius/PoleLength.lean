import Gln.GaussianModel.RankTwo.Lattices.DegreeOnePrimes
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Data.ZMod.QuotientGroup
import Mathlib.Tactic

noncomputable section
namespace RankTwoForms.Integers.Frobenius
open Finset AddSubgroup
open scoped Kronecker

class Above (q : ℕ) where
  prime : q.Prime
  emb : Fld →+* @Padic q ⟨prime⟩

scoped instance (priority := low) {q} [h : Above q] : Fact q.Prime := ⟨h.1⟩

instance (p : RayPrime) : Above p.1 := ⟨p.2, p.toPadic⟩

variable (q : ℕ) [prime : Above q] {α β γ δ : Type}

def integralSubring₃ : Subring Fld := (PadicInt.subring q).comap prime.emb

def Integral (a : Matrix α β Fld) : Prop := ∀ u v, a u v ∈ integralSubring₃ q

def plain (α : Type) : AddSubgroup (α → Fld) := pi .univ fun _ => (integralSubring₃ q).toAddSubgroup

structure Exceeds (Λ : AddSubgroup (α → Fld)) (t : ℕ) : Prop where
  le : plain q α ≤ Λ
  dvd : (plain q α).relIndex Λ ∣ q ^ t

def cols (Λ : AddSubgroup (α → Fld)) : AddSubgroup (Matrix α β Fld) where
  carrier := {a | ∀ v, (a · v) ∈ Λ}
  add_mem' a b v := add_mem (a v) (b v)
  zero_mem' _ := zero_mem Λ
  neg_mem' a v := neg_mem (a v)

def Poles (a : Matrix α β Fld) (t : ℕ) : Prop := ∃ Λ, Exceeds q Λ t ∧ a ∈ cols Λ

variable {q} {x : Fld} {a a' : Matrix α β Fld} {b : Matrix β γ Fld} {Λ Λ' : AddSubgroup (α → Fld)} {s t : ℕ}

theorem mem_integers_iff_abv_le_one {p : RayPrime} : x ∈ integralSubring₃ p.1 ↔ p.abv x ≤ 1 := .rfl

theorem mem_integers_iff_norm_emb_le_one : x ∈ integralSubring₃ q ↔ ‖prime.emb x‖ ≤ 1 := .rfl

theorem exists_nat_add (h : x ∈ integralSubring₃ q) (n : ℕ) : ∃ c : ℕ, ∃ y ∈ integralSubring₃ q, x = c + q ^ n * y := by
  have z : (q : Fld) ≠ 0 := mod_cast prime.1.ne_zero
  let X : ℤ_[q] := ⟨_, h⟩
  refine ⟨X.appr n, (x - X.appr n) / q ^ n, ?_, by field_simp; ring⟩
  have := (PadicInt.norm_le_pow_iff_mem_span_pow ..).2 (X.appr_spec n)
  rw [mem_integers_iff_norm_emb_le_one, map_div₀, norm_div]
  exact div_le_one_of_le₀ (by rw [map_sub, map_pow, map_natCast, map_natCast, Padic.norm_p_pow]; exact this) (norm_nonneg _)

omit prime in
theorem eventually_mem_integers_atTop (x : Fld) : ∀ᶠ q in Filter.atTop, ∀ [Above q], x ∈ integralSubring₃ q := by
  obtain ⟨n, z, i⟩ := ((IsFractionRing.isAlgebraic_iff ℤ ℚ Fld).2 (.of_finite ℚ x)).exists_integral_multiple
  refine (Filter.eventually_gt_atTop n.natAbs).mono fun q l h => ?_
  have u : ‖(n : ℚ_[q])‖ = 1 := (Padic.norm_int_le_one n).eq_of_not_lt fun k =>
    z (Int.eq_zero_of_dvd_of_natAbs_lt_natAbs (Padic.norm_intCast_lt_one_iff.1 k) l)
  have : ‖h.emb (n • x)‖ ≤ 1 := SplitPrime.norm_int_le ⟨q, h.1, h.emb⟩ ⟨_, i⟩
  simpa [mem_integers_iff_norm_emb_le_one, u] using this

@[simp] theorem mem_plain {v : α → Fld} : v ∈ plain q α ↔ ∀ u, v u ∈ integralSubring₃ q := by simp [plain, AddSubgroup.mem_pi]

namespace Integral

theorem zero : Integral q (0 : Matrix α β Fld) := fun _ _ => zero_mem _
theorem one [DecidableEq α] : Integral q (1 : Matrix α α Fld) := fun _ _ => by simp [Matrix.one_apply, ite_mem]
theorem add (h : Integral q a) (k : Integral q a') : Integral q (a + a') := fun _ _ => add_mem (h ..) (k ..)
theorem sub (h : Integral q a) (k : Integral q a') : Integral q (a - a') := fun _ _ => sub_mem (h ..) (k ..)
theorem smul (h : Integral q a) (k : x ∈ integralSubring₃ q) : Integral q (x • a) := fun _ _ => mul_mem k (h ..)
theorem mul [Fintype β] (h : Integral q a) (k : Integral q b) : Integral q (a * b) := fun _ _ => Subring.sum_mem _ fun _ _ => mul_mem (h ..) (k ..)
theorem kronecker {b : Matrix γ δ Fld} (h : Integral q a) (k : Integral q b) : Integral q (a ⊗ₖ b) := fun _ _ => mul_mem (h ..) (k ..)
theorem sum {s : Finset γ} {a : γ → Matrix α β Fld} (h : ∀ k ∈ s, Integral q (a k)) : Integral q (∑ k ∈ s, a k) := sum_induction _ _ (fun _ _ => add) zero h

theorem pow [Fintype α] [DecidableEq α] {a : Matrix α α Fld} (h : Integral q a) : ∀ n : ℕ, Integral q (a ^ n)
  | 0 => one
  | n + 1 => pow_succ a n ▸ (h.pow n).mul h

end Integral

theorem exists_pow_mul_mem (x : Fld) : ∀ᶠ n in Filter.atTop, (q : Fld) ^ (n : ℕ) * x ∈ integralSubring₃ q := by
  have := (tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg _) (Padic.norm_p_lt_one (p := q))).mul_const ‖prime.emb x‖
  exact (this.eventually (ge_mem_nhds (by simp : _ < (1 : ℝ)))).mono fun n h => by simpa [mem_integers_iff_norm_emb_le_one] using h

theorem smul_mem_of_le [Finite α] (l : plain q α ≤ Λ) (h : x ∈ integralSubring₃ q) {v} (m : v ∈ Λ) : x • v ∈ Λ := by
  obtain ⟨n, k⟩ := (Filter.eventually_all.2 fun u => exists_pow_mul_mem (q := q) (v u)).exists
  obtain ⟨c, y, hy, rfl⟩ := exists_nat_add h n
  convert add_mem (nsmul_mem m c) (l (mem_plain.2 fun u => mul_mem hy (k u))) using 1
  ext u; simp; ring

theorem Integral.mem_cols (h : Integral q a) (l : plain q α ≤ Λ) : a ∈ cols Λ := fun _ => l (mem_plain.2 fun _ => h ..)

theorem Integral.mul_mem_cols [Finite α] [Fintype β] (h : Integral q b) (l : plain q α ≤ Λ) (m : a ∈ cols Λ) : a * b ∈ cols Λ := fun w => by
  convert AddSubgroup.sum_mem Λ (t := univ) fun v _ => smul_mem_of_le l (h v w) (m v)
  simp [Matrix.mul_apply, mul_comm]

theorem Exceeds.zero : Exceeds q (plain q α) t := ⟨le_rfl, by simp⟩

theorem Exceeds.sup (h : Exceeds q Λ s) (k : Λ.relIndex Λ' ∣ q ^ t) : Exceeds q (Λ ⊔ Λ') (s + t) :=
  ⟨le_sup_of_le_left h.le, by rw [← relIndex_mul_relIndex _ _ _ h.le le_sup_left, relIndex_sup_left, pow_add]; exact mul_dvd_mul h.dvd k⟩

theorem Exceeds.adjoin [Fintype β] (h : Exceeds q Λ s) (m : (q : Fld) ^ t • a ∈ cols Λ) : ∃ Λ' ≥ Λ, Exceeds q Λ' (s + Fintype.card β * t) ∧ a ∈ cols Λ' := by
  suffices ∀ S : Finset β, ∃ Λ' ≥ Λ, Exceeds q Λ' (s + #S * t) ∧ ∀ v ∈ S, (a · v) ∈ Λ' from (this univ).imp fun _ h => ⟨h.1, h.2.1, fun v => h.2.2 v (mem_univ _)⟩
  intro S
  induction S using Finset.cons_induction with
  | empty => exact ⟨Λ, le_rfl, by simpa, nofun⟩
  | cons v S _ ih =>
    obtain ⟨Λ', l, e, k⟩ := ih
    refine ⟨Λ' ⊔ zmultiples (a · v), le_sup_of_le_left l, ?_, (forall_mem_cons ..).2 ⟨mem_sup_right (mem_zmultiples _), fun w m => mem_sup_left (k w m)⟩⟩
    rw [card_cons, add_one_mul, ← add_assoc]
    refine e.sup ?_
    rw [← QuotientAddGroup.ker_mk' Λ', relIndex_ker, AddMonoidHom.map_zmultiples, Nat.card_zmultiples, addOrderOf_dvd_iff_nsmul_eq_zero, ← map_nsmul]
    exact (QuotientAddGroup.eq_zero_iff _).2 (l (by convert m v; simp))

theorem exists_exceeds [Fintype β] (E : ℕ → Matrix α β Fld) (σ : ℕ → ℕ)
    (h : ∀ k Λ, plain q α ≤ Λ → (∀ i < k, E i ∈ cols Λ) → (q : Fld) ^ σ k • E k ∈ cols Λ) :
    ∀ K, ∃ Λ, Exceeds q Λ (Fintype.card β * ∑ k ∈ range K, σ k) ∧ ∀ k < K, E k ∈ cols Λ
  | 0 => ⟨_, .zero, nofun⟩
  | K + 1 => by
    obtain ⟨Λ, e, m⟩ := exists_exceeds E σ h K
    obtain ⟨Λ', l, e', n⟩ := e.adjoin (h K Λ e.le m)
    exact ⟨Λ', by rwa [sum_range_succ, mul_add], Nat.forall_lt_succ_right.2 ⟨fun k a v => l (m k a v), n⟩⟩

theorem Integral.poles (h : Integral q a) : Poles q a t := ⟨_, .zero, h.mem_cols le_rfl⟩

namespace Poles

theorem add : Poles q a s → Poles q a' t → Poles q (a + a') (s + t)
  | ⟨_, e, m⟩, ⟨_, e', m'⟩ => ⟨_, e.sup ((relIndex_dvd_of_le_left _ e.le).trans e'.dvd), fun v => add_mem_sup (m v) (m' v)⟩

theorem sum {S : Finset γ} {a : γ → Matrix α β Fld} (h : ∀ k ∈ S, Poles q (a k) t) : Poles q (∑ k ∈ S, a k) (#S * t) := by
  induction S using Finset.cons_induction with
  | empty => exact Integral.zero.poles
  | cons v S _ ih => rw [forall_mem_cons] at h; rw [sum_cons, card_cons, add_one_mul, add_comm _ t]; exact h.1.add (ih h.2)

theorem mul_right [Finite α] [Fintype β] (k : Integral q b) : Poles q a t → Poles q (a * b) t | ⟨_, e, m⟩ => ⟨_, e, k.mul_mem_cols e.le m⟩

theorem mul_left [Fintype β] (k : Integral q a) : Poles q b t → Poles q (a * b) t := by
  rintro ⟨Λ, e, m⟩
  let f : (β → Fld) →+ α → Fld := .mk' a.mulVec a.mulVec_add
  have l : plain q β ≤ (plain q α).comap f := fun v h => mem_comap.2 <| mem_plain.2 fun u =>
    show ∑ w, a u w * v w ∈ _ from Subring.sum_mem _ fun _ _ => mul_mem (k _ _) (mem_plain.1 h _)
  have d : (plain q α).relIndex (Λ.map f) ∣ q ^ t := by rw [← relIndex_comap]; exact (relIndex_dvd_of_le_left _ l).trans e.dvd
  exact ⟨plain q α ⊔ Λ.map f, by simpa using Exceeds.sup (.zero (t := 0)) d, fun v => mem_sup_right (AddSubgroup.mem_map.2 ⟨_, m v, rfl⟩)⟩

theorem of_rows [Fintype α] [Fintype γ] {a : Matrix (γ × α) β Fld} (h : ∀ c, Poles q (a.submatrix (c, ·) id) t) : Poles q a (Fintype.card γ * t) := by
  classical
  convert sum (S := univ) fun c _ => (h c).mul_left (a := (1 : Matrix (γ × α) (γ × α) Fld).submatrix id (c, ·)) fun _ _ => Integral.one _ _
  · ext ⟨c, u⟩ v; simp [Matrix.sum_apply, Matrix.mul_apply, Matrix.one_apply, ite_and]
  · rfl

theorem exists_rank [Fintype β] (h : Poles q a t) {θ w : ℕ} (p : 0 < θ) (int : Integral q ((q : Fld) ^ w • a)) : ∃ A : Matrix β β ℤ, (∀ u v, |A u v| ≤ q ^ w) ∧
    θ * (A.map ((↑) : ℤ → Fld)).rank ≤ t ∧ Integral q ((q : Fld) ^ θ • a - a * A.map ((↑) : ℤ → Fld)) := by
  classical
  obtain ⟨Λ, e, m⟩ := h
  let G (S : Finset β) := plain q α ⊔ (Submodule.span ℤ (a.col '' S)).toAddSubgroup
  have d (S) : (plain q α).relIndex (G S) ∣ q ^ t := .trans ⟨_, (relIndex_mul_relIndex _ _ _ le_sup_left
    (sup_le e.le (Submodule.span_le (p := Λ.toIntSubmodule) |>.2 (Set.image_subset_iff.2 fun v _ => m v)))).symm⟩ e.dvd
  obtain ⟨S, big, max⟩ := Set.exists_max_image {S | q ^ (θ * #S) ∣ (plain q α).relIndex (G S)} card (Set.toFinite _) ⟨∅, by simp⟩
  have mem (v) : q ^ θ • a.col v ∈ G S := by
    have own {S} (h : v ∈ S) : a.col v ∈ G S := mem_sup_right (Submodule.subset_span ⟨v, h, rfl⟩)
    by_cases n : v ∈ S; · exact nsmul_mem (own n) _
    have mul := relIndex_mul_relIndex _ (G S) (G (insert v S)) le_sup_left (sup_le_sup_left (Submodule.span_mono (R := ℤ) (Set.image_mono (by simp))) _)
    obtain ⟨u, -, r⟩ := (Nat.dvd_prime_pow prime.1).1 ((Dvd.intro_left _ mul).trans (d _))
    obtain l | l := le_total θ u
    · have := max (insert v S) (by rw [Set.mem_ofPred, ← mul, r, card_insert_of_notMem n, mul_add_one, pow_add]; exact mul_dvd_mul big (pow_dvd_pow _ l))
      simp [n] at this
    · rw [← Nat.sub_add_cancel l, pow_add, mul_smul, ← r]; exact nsmul_mem ((G S).nsmul_relIndex_mem (own (mem_insert_self ..))) _
  have ex (v) : ∃ c : β → ℤ, ∀ u, q ^ θ * a u v - ∑ k ∈ S, c k * a u k ∈ integralSubring₃ q := by
    obtain ⟨y, m, z, n, e⟩ := AddSubgroup.mem_sup.1 (mem v)
    obtain ⟨c, rfl⟩ := (Submodule.mem_span_image_finset_iff_exists_fun' ℤ).1 n
    exact ⟨c, by simpa [eq_sub_of_add_eq e] using m⟩
  choose c k using ex
  have z : (0 : ℤ) < q ^ w := mod_cast pow_pos prime.1.pos w
  refine ⟨.of fun u v => if u ∈ S then c v u % q ^ w else 0, fun u v => ?_, ?_, fun u v => ?_⟩
  · dsimp; split_ifs
    exacts [(abs_of_nonneg (Int.emod_nonneg _ z.ne')).trans_le (Int.emod_lt_of_pos _ z).le, z.le]
  · refine le_trans (Nat.mul_le_mul_left _ ?_) ((Nat.pow_dvd_pow_iff_le_right prime.1.one_lt).1 (Dvd.dvd.trans big (d S)))
    convert (Matrix.rank_mul_le_left (.of fun u (k : S) => if u = k.1 then (1 : Fld) else 0) (.of fun k v => ((c v k % q ^ w : ℤ) : Fld))).trans (Matrix.rank_le_card_width _)
    · ext u v; simp [Matrix.mul_apply, sum_attach S fun k => if u = k then ((c v k % q ^ w : ℤ) : Fld) else 0]
    · simp
  · convert add_mem (k v u) (Subring.sum_mem _ (t := S) fun k _ => mul_mem (intCast_mem _ (c v k / q ^ w)) (int u k)) using 1
    rw [sub_add, ← sum_sub_distrib, sum_congr rfl (g := fun k => a u k * (c v k % q ^ w : ℤ)) fun _ _ => by simp [Int.emod_def]; ring]
    simp [Matrix.mul_apply]

end Poles
end RankTwoForms.Integers.Frobenius
