import Gln.GaussianModel.SteinbergRankThree.PadicHalfSpace.NefWeights
import Gln.GaussianModel.SteinbergRankThree.PadicHalfSpace.Finiteness.DomainImages

noncomputable section

namespace SteinbergRankThree.Bundles

open Half Set
open scoped NNReal

variable [Datum] {P Q : Type} [Leaf P] [Leaf Q] {α : Type*} {x y : Cl} {u v : P → Cl} {φ ψ : P → ℝ}

def lg (x : Cl) : ℝ := Real.logb ℓ ‖x‖

theorem one_lt_ell_real : (1 : ℝ) < ℓ := mod_cast (Fact.out : ℓ.Prime).one_lt

@[simp] theorem logNorm_one₇ : lg 1 = 0 := by simp [lg]
theorem logNorm_mul₃ (a : x ≠ 0) (b : y ≠ 0) : lg (x * y) = lg x + lg y := by simp [lg, Real.logb_mul, a, b]
@[simp] theorem logNorm_inv₂ (x : Cl) : lg x⁻¹ = -lg x := by simp [lg]
@[simp] theorem logNorm_pow₆ (x : Cl) (n : ℕ) : lg (x ^ n) = n * lg x := by simp [lg, Real.logb_pow]
@[simp] theorem logNorm_zpow (x : Cl) (n : ℤ) : lg (x ^ n) = n * lg x := by simp [lg, Real.logb, mul_div_assoc]

@[simp] theorem lg_ell_eq_neg_one : lg ℓ = -1 := by
  rw [lg, ← coe_nnnorm, nnnorm_ell]; simp [Real.logb_self_eq_one one_lt_ell_real]

theorem rpow_logb {r : ℝ≥0} (p : 0 < r) : (ℓ : ℝ≥0) ^ Real.logb ℓ r = r :=
  NNReal.eq (by simpa using Real.rpow_logb (one_pos.trans one_lt_ell_real) one_lt_ell_real.ne' (NNReal.coe_pos.2 p))

theorem rpow_logNorm (h : x ≠ 0) : (ℓ : ℝ≥0) ^ lg x = ‖x‖₊ := rpow_logb (nnnorm_pos.2 h)

theorem ell_rpow_strictMono : StrictMono fun t : ℝ => (ℓ : ℝ≥0) ^ t := fun _ _ => NNReal.rpow_lt_rpow_of_exponent_lt one_lt_ell

@[fun_prop] structure IsUnitFn (u : P → Cl) : Prop where
  isFn : IsFn ⊥ u
  isInv : IsFn ⊥ fun z => (u z)⁻¹
  ne_zero (z) : u z ≠ 0

namespace IsUnitFn

@[fun_prop] protected theorem one : IsUnitFn fun _ : P => 1 := ⟨isFn_one, by simpa using isFn_one, by simp⟩

@[fun_prop] protected theorem ell : IsUnitFn fun _ : P => (ℓ : Cl) :=
  ⟨isFn_const (natCast_mem _ _), isFn_const (inv_mem (natCast_mem _ _)), by simp [NeZero.ne]⟩

@[fun_prop] protected theorem mul (a : IsUnitFn u) (b : IsUnitFn v) : IsUnitFn fun z => u z * v z :=
  ⟨a.1.mul b.1, IsInv.mul a.2 b.2, fun z => mul_ne_zero (a.3 z) (b.3 z)⟩

@[fun_prop] protected theorem inv (a : IsUnitFn u) : IsUnitFn fun z => (u z)⁻¹ := ⟨a.2, by simpa using a.1, by simpa using a.3⟩

@[fun_prop] protected theorem pow (a : IsUnitFn u) (n : ℕ) : IsUnitFn fun z => u z ^ n := ⟨a.1.pow n, IsInv.pow a.2 n, fun z => pow_ne_zero _ (a.3 z)⟩

@[fun_prop] protected theorem zpow (a : IsUnitFn u) (n : ℤ) : IsUnitFn fun z => u z ^ n :=
  ⟨a.1.zpow a.2 n, by simpa using a.1.zpow a.2 (-n), fun z => zpow_ne_zero _ (a.3 z)⟩

protected theorem comp (a : IsUnitFn u) {f : Q → P} (h : IsFn ⊥ f) : IsUnitFn fun z => u (f z) := ⟨a.1.comp h, a.2.comp h, fun _ => a.3 _⟩

theorem exists_le (h : IsUnitFn u) : ∃ n : ℕ, ∀ R, ∀ z ∈ region P R, lg (u z) ≤ n * (R + 1) :=
  h.1.exists_bound.imp fun n l R z m => ell_rpow_strictMono.le_iff_le.1 (by
    simp only [rpow_logNorm (h.3 z)]; exact_mod_cast l R z m)

end IsUnitFn

variable (P) in
def unitLogs : AddSubgroup (P → ℝ) where
  carrier := {φ | ∃ u, IsUnitFn u ∧ φ = fun z => lg (u z)}
  zero_mem' := ⟨_, .one, by ext; simp⟩
  add_mem' := by rintro _ _ ⟨u, a, rfl⟩ ⟨v, b, rfl⟩; exact ⟨_, a.mul b, funext fun z => (logNorm_mul₃ (a.3 z) (b.3 z)).symm⟩
  neg_mem' := by rintro _ ⟨u, a, rfl⟩; exact ⟨_, a.inv, by ext; simp⟩

theorem IsUnitFn.mem (h : IsUnitFn u) : (fun z => lg (u z)) ∈ unitLogs P := ⟨u, h, rfl⟩

theorem intCast_mem_unitLogs (n : ℤ) : (fun _ => (n : ℝ)) ∈ unitLogs P := by
  convert zsmul_mem (IsUnitFn.ell (P := P)).mem (-n) using 1; ext; simp

theorem comp_mem_unitLogs (h : φ ∈ unitLogs P) {f : Q → P} (k : IsFn ⊥ f) : (fun z => φ (f z)) ∈ unitLogs Q := by
  obtain ⟨u, a, rfl⟩ := h; exact (a.comp k).mem

inductive TropPoly : (P → ℝ) → Prop
  | unit {φ : P → ℝ} : φ ∈ unitLogs P → TropPoly φ
  | sub {φ ψ : P → ℝ} : TropPoly φ → TropPoly ψ → TropPoly fun z => φ z - ψ z
  | sup {φ ψ : P → ℝ} : TropPoly φ → TropPoly ψ → TropPoly fun z => φ z ⊔ ψ z

@[fun_prop] def IsTrop (φ : P → ℝ) : Prop := ∀ R, ∃ ψ, TropPoly ψ ∧ EqOn φ ψ (region P R)

namespace IsTrop

theorem of_mem (h : φ ∈ unitLogs P) : IsTrop φ := fun _ => ⟨φ, .unit h, eqOn_refl ..⟩

@[fun_prop] protected theorem lg (h : IsUnitFn u) : IsTrop fun z => lg (u z) := of_mem h.mem

theorem of_locally (h : ∀ R, ∃ ψ, IsTrop ψ ∧ EqOn φ ψ (region P R)) : IsTrop φ := fun R =>
  let ⟨_, a, e⟩ := h R; (a R).imp fun _ k => ⟨k.1, e.trans k.2⟩

@[fun_prop] protected theorem intCast (n : ℤ) : IsTrop fun _ : P => (n : ℝ) := of_mem (intCast_mem_unitLogs n)
@[fun_prop] protected theorem natCast (n : ℕ) : IsTrop fun _ : P => (n : ℝ) := by simpa using IsTrop.intCast (P := P) n
@[fun_prop] protected theorem zero : IsTrop fun _ : P => 0 := by simpa using IsTrop.natCast (P := P) 0
@[fun_prop] protected theorem one : IsTrop fun _ : P => 1 := by simpa using IsTrop.natCast (P := P) 1

@[fun_prop] protected theorem sub (a : IsTrop φ) (b : IsTrop ψ) : IsTrop fun z => φ z - ψ z := fun R =>
  let ⟨_, a, e⟩ := a R; let ⟨_, b, f⟩ := b R; ⟨_, a.sub b, fun _ m => congrArg₂ _ (e m) (f m)⟩

@[fun_prop] protected theorem sup (a : IsTrop φ) (b : IsTrop ψ) : IsTrop fun z => φ z ⊔ ψ z := fun R =>
  let ⟨_, a, e⟩ := a R; let ⟨_, b, f⟩ := b R; ⟨_, a.sup b, fun _ m => congrArg₂ _ (e m) (f m)⟩

@[fun_prop] protected theorem neg (a : IsTrop φ) : IsTrop fun z => -φ z := by simpa using IsTrop.zero.sub a
@[fun_prop] protected theorem add (a : IsTrop φ) (b : IsTrop ψ) : IsTrop fun z => φ z + ψ z := by simpa using a.sub b.neg
@[fun_prop] protected theorem inf (a : IsTrop φ) (b : IsTrop ψ) : IsTrop fun z => φ z ⊓ ψ z := by simpa [neg_sup] using (a.neg.sup b.neg).neg

@[fun_prop] protected theorem sum {s : Finset α} {φ : α → P → ℝ} (h : ∀ a ∈ s, IsTrop (φ a)) : IsTrop fun z => ∑ a ∈ s, φ a z := by
  rw [← Finset.sum_fn]; exact Finset.sum_induction _ _ (fun _ _ => .add) .zero h

@[fun_prop] theorem nat_mul (a : IsTrop φ) (n : ℕ) : IsTrop fun z => n * φ z := by simpa using IsTrop.sum (s := .range n) fun _ _ => a

@[fun_prop] theorem int_mul (a : IsTrop φ) (n : ℤ) : IsTrop fun z => n * φ z := by
  obtain ⟨n, rfl | rfl⟩ := n.eq_nat_or_neg
  exacts [by simpa using a.nat_mul n, by simpa using (a.nat_mul n).neg]

protected theorem sup' {s : Finset α} (n : s.Nonempty) {φ : α → P → ℝ} (h : ∀ a ∈ s, IsTrop (φ a)) : IsTrop fun z => s.sup' n (φ · z) := by
  simp only [← Finset.sup'_apply]; exact Finset.sup'_induction (p := IsTrop) n φ (fun _ a _ => a.sup) h

theorem of_greatest {f : α → P → ℝ} (h : ∀ R, ∃ s : Set α, s.Finite ∧ (∀ a ∈ s, IsTrop (f a)) ∧ ∀ z ∈ region P R, (∀ a ∈ s, f a z ≤ φ z) ∧ ∃ a ∈ s, φ z ≤ f a z) :
    IsTrop φ := of_locally fun R => by
  obtain ⟨s, k, t, h⟩ := h R
  lift s to Finset α using k
  obtain rfl | n := s.eq_empty_or_nonempty
  · exact ⟨_, .zero, fun z m => by simpa using (h z m).2⟩
  · exact ⟨_, .sup' n t, fun z m => le_antisymm ((Finset.le_sup'_iff n).2 (h z m).2) (Finset.sup'_le _ _ (h z m).1)⟩

protected theorem comp (h : IsTrop φ) {f : Q → P} (k : IsFn ⊥ f) : IsTrop fun z => φ (f z) := fun R => by
  obtain ⟨R', m⟩ := k.exists_mapsTo R
  obtain ⟨ψ, t, e⟩ := h R'
  refine ⟨fun z => ψ (f z), ?_, fun _ r => e (m r)⟩
  clear e
  induction t with
  | unit h => exact .unit (comp_mem_unitLogs h k)
  | sub _ _ a b => exact a.sub b
  | sup _ _ a b => exact a.sup b

theorem exists_le (h : IsTrop φ) (R) : ∃ C, ∀ z ∈ region P R, |φ z| ≤ C := by
  obtain ⟨ψ, t, e⟩ := h R
  suffices ∃ C, ∀ z ∈ region P R, |ψ z| ≤ C from this.imp fun _ l z m => e m ▸ l z m
  clear e
  induction t with
  | unit h =>
    obtain ⟨u, a, rfl⟩ := h
    obtain ⟨n, l⟩ := a.exists_le
    obtain ⟨n', l'⟩ := a.inv.exists_le
    exact ⟨_, fun z m => sup_le_sup (l R z m) ((logNorm_inv₂ _).ge.trans (l' R z m))⟩
  | sub _ _ a b => obtain ⟨C, a⟩ := a; obtain ⟨D, b⟩ := b; exact ⟨_, fun z m => (abs_sub ..).trans (add_le_add (a z m) (b z m))⟩
  | sup _ _ a b => obtain ⟨C, a⟩ := a; obtain ⟨D, b⟩ := b; exact ⟨_, fun z m => abs_max_le_max_abs_abs.trans (sup_le_sup (a z m) (b z m))⟩

end IsTrop

theorem _root_.SteinbergRankThree.Half.IsPeak.isUnitFn {ω : P → ℝ≥0} {C} (h : IsPeak ω C u) : IsUnitFn u := ⟨h.isFn, h.inv, h.ne_zero⟩

theorem logb_le_iff {a b : ℝ≥0} (p : 0 < a) (q : 0 < b) : Real.logb ℓ a ≤ Real.logb ℓ b ↔ a ≤ b := Real.logb_le_logb one_lt_ell_real p q

theorem _root_.SteinbergRankThree.Half.Ample.exists_peaks {ω : P → ℝ≥0} (h : Ample ω) (R) :
    ∃ s : Finset (P → Cl), (∀ θ ∈ s, ∃ C, IsPeak ω C θ) ∧ ∀ z ∈ region P R, ∃ θ ∈ s, ω z ≤ ‖θ z‖₊ := by
  obtain ⟨C, k⟩ := h.2
  obtain ⟨s, p, e⟩ := k R
  exact ⟨s, fun θ m => ⟨C, p θ m⟩, fun z m => (Finset.le_sup_iff (h.1 z)).1 (e m).ge⟩

theorem _root_.SteinbergRankThree.Half.Ample.isTrop {ω : P → ℝ≥0} (h : Ample ω) : IsTrop fun z => Real.logb ℓ (ω z) :=
  .of_greatest (f := fun (θ : P → Cl) z => lg (θ z)) fun R => by
    obtain ⟨s, p, e⟩ := h.exists_peaks R
    choose C p using p
    refine ⟨s, s.finite_toSet, fun θ m => .lg (p θ m).isUnitFn, fun z m => ⟨fun θ m => ?_, (e z m).imp fun θ k => ⟨k.1, ?_⟩⟩⟩
    exacts [(logb_le_iff (nnnorm_pos.2 ((p θ m).ne_zero z)) (h.1 z)).2 ((p θ m).le z), (logb_le_iff (h.1 z) ((h.1 z).trans_le k.2)).2 k.2]

end SteinbergRankThree.Bundles
