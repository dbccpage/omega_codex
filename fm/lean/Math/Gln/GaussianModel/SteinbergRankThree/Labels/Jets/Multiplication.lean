import Gln.GaussianModel.SteinbergRankThree.Labels.Jets
import Mathlib.RingTheory.MvPowerSeries.Order

noncomputable section

namespace SteinbergRankThree
open Half Matrix
open MvPowerSeries (coeff)

variable [Datum] {P : Type} [Leaf P] {𝕜 𝕜' : Coef} {f g : P → Cl} {n : ℕ} {z : P} {α : Type*}

namespace Jet

theorem exists_has (z : P) : ∃ 𝕜 : Coef, 𝕜.Has z := (Coef.eventually_has z).exists

theorem exists_const (P : Type) [Leaf P] (c : Cl) : ∃ 𝕜, IsFn 𝕜 fun _ : P => c := (Coef.eventually_mem c).exists.imp fun _ => isFn_const

theorem val_inj {d e : Jet P n} : d.1 = e.1 ↔ d = e := Subtype.val_inj

theorem taylor_add (a : IsFn 𝕜 f) (b : IsFn 𝕜' g) : taylor z (fun y => f y + g y) = taylor z f + taylor z g :=
  (a.mono le_sup_left).taylor_add (b.mono le_sup_right) z

theorem taylor_mul (a : IsFn 𝕜 f) (b : IsFn 𝕜' g) : taylor z (fun y => f y * g y) = taylor z f * taylor z g :=
  (a.mono le_sup_left).taylor_mul (b.mono le_sup_right) z

theorem taylor_sub (a : IsFn 𝕜 f) (b : IsFn 𝕜' g) : taylor z (fun y => f y - g y) = taylor z f - taylor z g := by
  rw [eq_sub_iff_add_eq, ← taylor_add ((a.mono le_sup_left).sub (b.mono le_sup_right)) b]; simp

theorem taylor_pow (a : IsFn 𝕜 f) (k : ℕ) : taylor z (fun y => f y ^ k) = taylor z f ^ k := by
  induction k with
  | zero => simp
  | succ k h => simp only [pow_succ, taylor_mul (a.pow k) a, h]

theorem taylor_prod {s : Finset α} {f : α → P → Cl} (h : ∀ a, IsFn 𝕜 (f a)) : taylor z (fun y => ∏ a ∈ s, f a y) = ∏ a ∈ s, taylor z (f a) := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a s _ k => simp only [Finset.prod_cons, taylor_mul (h a) (.prod fun a _ => h a), k]

end Jet

@[fun_prop] theorem isFn_monomialAt (h : 𝕜.Has z) (d) : IsFn 𝕜 (monomialAt z d) :=
  .prod fun i _ => ((isFn_coord i).sub (isFn_const (h i))).pow _

@[simp] theorem taylor_monomialAt (z : P) (d) : taylor z (monomialAt z d) = .monomial d 1 := by
  obtain ⟨𝕜, h⟩ := Jet.exists_has z
  have a (i) := (isFn_coord i).sub (isFn_const (P := P) (h i))
  unfold monomialAt
  rw [Jet.taylor_prod fun i => (a i).pow _, MvPowerSeries.monomial_one_eq, Finsupp.prod_fintype _ _ (by simp)]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [Jet.taylor_pow (a i), Jet.taylor_sub (isFn_coord (𝕜 := ⊥) i) (isFn_const (h i))]; simp

theorem jetOf_add (a : IsFn 𝕜 f) (b : IsFn 𝕜' g) : jetOf n z (fun y => f y + g y) = jetOf n z f + jetOf n z g := by
  ext; simp [jetOf, Jet.taylor_add a b]

theorem jetOf_sub (a : IsFn 𝕜 f) (b : IsFn 𝕜' g) : jetOf n z (fun y => f y - g y) = jetOf n z f - jetOf n z g := by
  ext; simp [jetOf, Jet.taylor_sub a b]

theorem jetOf_const_mul (c : Cl) (a : IsFn 𝕜 f) : jetOf n z (fun y => c * f y) = c • jetOf n z f := by
  obtain ⟨_, b⟩ := Jet.exists_const P c
  ext; simp [jetOf, Jet.taylor_mul b a]

theorem jetOf_sum {s : Finset α} {f : α → P → Cl} (h : ∀ a ∈ s, IsFn 𝕜 (f a)) : jetOf n z (fun y => ∑ a ∈ s, f a y) = ∑ a ∈ s, jetOf n z (f a) := by
  induction s using Finset.cons_induction with
  | empty => ext; simp [jetOf]
  | cons a s _ k => rw [Finset.forall_mem_cons] at h; simp only [Finset.sum_cons, jetOf_add h.1 (.sum h.2), k h.2]

def polyAt (z : P) (v : Jet P n → Cl) (y : P) : Cl := ∑ d, v d * monomialAt z d.1 y

theorem isFn_polyAt (h : 𝕜.Has z) {v : Jet P n → Cl} (m : ∀ d, v d ∈ 𝕜) : IsFn 𝕜 (polyAt z v) :=
  .sum fun d _ => (isFn_const (m d)).mul (isFn_monomialAt h _)

theorem Jet.exists_coef (z : P) (v : Jet P n → Cl) : ∃ 𝕜 : Coef, 𝕜.Has z ∧ ∀ d, v d ∈ 𝕜 :=
  ((Coef.eventually_has z).and (Filter.eventually_all.2 fun _ => Coef.eventually_mem _)).exists

theorem exists_isFn_polyAt (z : P) (v : Jet P n → Cl) : ∃ 𝕜, IsFn 𝕜 (polyAt z v) := (Jet.exists_coef z v).imp fun _ h => isFn_polyAt h.1 h.2

@[simp] theorem jetOf_monomialAt (d : Jet P n) : jetOf n z (monomialAt z d.1) = Pi.single d 1 := by
  classical
  ext; simp [jetOf, MvPowerSeries.coeff_monomial, Pi.single_apply, Jet.val_inj]

@[simp] theorem jetOf_polyAt (z : P) (v : Jet P n → Cl) : jetOf n z (polyAt z v) = v := by
  obtain ⟨𝕜, h, m⟩ := Jet.exists_coef z v
  refine (jetOf_sum fun d _ => (isFn_const (m d)).mul (isFn_monomialAt h _)).trans ?_
  ext; simp [jetOf_const_mul _ (isFn_monomialAt h _), Pi.single_apply]

theorem jet_ext (z : P) {a b : Matrix α (Jet P n) Cl} (h : ∀ 𝕜 f, IsFn 𝕜 f → a *ᵥ jetOf n z f = b *ᵥ jetOf n z f) : a = b := by
  obtain ⟨𝕜, k⟩ := Jet.exists_has z
  ext u d; simpa using congrFun (h _ _ (isFn_monomialAt k d.1)) u

open Classical in
theorem jetMul_apply (a : IsFn 𝕜 f) (d e : Jet P n) : jetMul n z f d e = if e.1 ≤ d.1 then coeff (d.1 - e.1) (taylor z f) else 0 := by
  obtain ⟨𝕜, k⟩ := Jet.exists_has z
  simp [jetMul, jetOf, Pi.mul_def, Jet.taylor_mul a (isFn_monomialAt k _), MvPowerSeries.coeff_mul_monomial]

theorem jetMul_mulVec (a : IsFn 𝕜 f) (b : IsFn 𝕜' g) : jetMul n z f *ᵥ jetOf n z g = jetOf n z fun y => f y * g y := by
  classical
  ext d
  simp only [mulVec, dotProduct, jetMul_apply a, jetOf, Jet.taylor_mul a b, MvPowerSeries.coeff_mul, ite_mul, zero_mul, ← Finset.sum_filter]
  refine Finset.sum_bij (fun e _ => (d.1 - e.1, e.1)) (fun e m => ?_) (fun _ _ _ _ h => Jet.val_inj.1 (congrArg Prod.snd h)) ?_ fun _ _ => rfl
  · exact Finset.HasAntidiagonal.mem_antidiagonal.2 (tsub_add_cancel_of_le (Finset.mem_filter.1 m).2)
  · rintro ⟨u, v⟩ m
    have e : u + v = d.1 := Finset.HasAntidiagonal.mem_antidiagonal.1 m
    have l : v ≤ d.1 := e ▸ le_add_self
    exact ⟨⟨v, (Finsupp.degree_mono l).trans_lt d.2⟩, Finset.mem_filter.2 ⟨Finset.mem_univ _, l⟩, by simp [← e]⟩

@[simp] theorem jetMul_const (c : Cl) : jetMul n z (fun _ => c) = c • 1 := jet_ext z fun _ f a => by
  obtain ⟨_, b⟩ := Jet.exists_const P c
  rw [jetMul_mulVec b a, jetOf_const_mul c a, smul_mulVec, one_mulVec]

@[simp] theorem jetMul_zero : jetMul n z 0 = 0 := (jetMul_const 0).trans (zero_smul ..)

@[simp] theorem jetMul_one : jetMul n z 1 = 1 := (jetMul_const 1).trans (one_smul ..)

theorem jetMul_add (a : IsFn 𝕜 f) (b : IsFn 𝕜' g) : jetMul n z (fun y => f y + g y) = jetMul n z f + jetMul n z g := by
  ext; simp only [Matrix.add_apply, jetMul_apply a, jetMul_apply b, jetMul_apply ((a.mono le_sup_left).add (b.mono le_sup_right)), Jet.taylor_add a b]
  split <;> simp

theorem jetMul_sub (a : IsFn 𝕜 f) (b : IsFn 𝕜' g) : jetMul n z (fun y => f y - g y) = jetMul n z f - jetMul n z g := by
  rw [eq_sub_iff_add_eq, ← jetMul_add ((a.mono le_sup_left).sub (b.mono le_sup_right)) b]; simp

theorem jetMul_mul (a : IsFn 𝕜 f) (b : IsFn 𝕜' g) : jetMul n z (fun y => f y * g y) = jetMul n z f * jetMul n z g := jet_ext z fun _ u c => by
  rw [← mulVec_mulVec, jetMul_mulVec b c, jetMul_mulVec a ((b.mono le_sup_left).mul (c.mono le_sup_right)),
    jetMul_mulVec ((a.mono le_sup_left).mul (b.mono le_sup_right)) c]
  simp only [mul_assoc]

theorem jetMul_comm (a : IsFn 𝕜 f) (b : IsFn 𝕜' g) : jetMul n z f * jetMul n z g = jetMul n z g * jetMul n z f := by
  rw [← jetMul_mul a b, ← jetMul_mul b a]; simp only [mul_comm]

theorem jetMul_const_mul (c : Cl) (a : IsFn 𝕜 f) : jetMul n z (fun y => c * f y) = c • jetMul n z f := by
  obtain ⟨_, b⟩ := Jet.exists_const P c
  simp [jetMul_mul b a]

theorem jetMul_pow (a : IsFn 𝕜 f) (k : ℕ) : jetMul n z (fun y => f y ^ k) = jetMul n z f ^ k := by
  induction k with
  | zero => simp
  | succ k h => simp only [pow_succ, jetMul_mul (a.pow k) a, h]

theorem jetMul_sum {s : Finset α} {f : α → P → Cl} (h : ∀ a ∈ s, IsFn 𝕜 (f a)) : jetMul n z (fun y => ∑ a ∈ s, f a y) = ∑ a ∈ s, jetMul n z (f a) := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a s _ k => rw [Finset.forall_mem_cons] at h; simp only [Finset.sum_cons, jetMul_add h.1 (.sum h.2), k h.2]

theorem jetMul_congr (a : IsFn 𝕜 f) (b : IsFn 𝕜' g) (e : jetOf n z f = jetOf n z g) : jetMul n z f = jetMul n z g := jet_ext z fun _ u c => by
  simp only [jetMul_mulVec a c, jetMul_mulVec b c, mul_comm _ (u _)]
  rw [← jetMul_mulVec c a, ← jetMul_mulVec c b, e]

theorem jetMul_mem (a : IsFn 𝕜 f) (h : 𝕜.Has z) (d e) : jetMul n z f d e ∈ 𝕜 := (a.mul (isFn_monomialAt h _)).coeff_mem h _

end SteinbergRankThree
