import Gln.GaussianModel.SteinbergRankThree.Labels.Leaves.Pencil
import Gln.GaussianModel.SteinbergRankThree.Labels.Leaves.RationalTranslates

noncomputable section

namespace SteinbergRankThree
open Maass Half Filter Matrix
open Fintype (card)
open MvPowerSeries (coeff)

variable [Datum] {σ : Scale} {P : Type} [Leaf P] {k n ρ : ℕ} {𝕜 : Coef} {f : P → Cl} {z : P} {α β γ : Type}

open Classical in
def mulMat (d : α → Var P →₀ ℕ) (e : β → Var P →₀ ℕ) (z : P) (f : P → Cl) : Matrix α β Cl :=
  .of fun u v => if e v ≤ d u then coeff (d u - e v) (taylor z f) else 0

theorem jetMul_eq_mulMat (h : IsFn 𝕜 f) : jetMul n z f = mulMat (fun d : Jet P n => d.1) (fun d : Jet P n => d.1) z f := by
  ext; rw [jetMul_apply h, mulMat, of_apply]

theorem norm_coeff_le {B : ℝ} (h : IsFn 𝕜 f) (l : ∀ y ∈ region P ρ, ‖f y‖ ≤ B) (m : z ∈ region P ρ) (d) :
    ‖coeff d (taylor z f)‖ ≤ B * ℓ ^ ((ρ + 1) * d.degree) := by
  lift B to NNReal using (norm_nonneg _).trans (l z m)
  have k := (h.cauchy (B := B) (inv_pow_mul_height_lt m ρ.lt_add_one)).1 (fun y k => l y (disc_subset_of_region m (by rwa [← inv_pow]))) d
  rw [← pow_mul, inv_pow, mul_inv_le_iff₀ (pow_pos ell_pos _)] at k
  exact_mod_cast k

section
variable {d : α → Var P →₀ ℕ} {c : β → Var P →₀ ℕ} {e : γ → Var P →₀ ℕ}

theorem mulMat_apply (u v) : mulMat d e z f u v = coeff (d u) (taylor z f * .monomial (e v) 1) := by
  rw [MvPowerSeries.coeff_mul_monomial, mul_one, mulMat, of_apply]

theorem mulMat_mul [Fintype β] {𝕜' g} (j : c.Injective) (l : ∀ u, ∀ x ≤ d u, x ∈ Set.range c) (h : IsFn 𝕜 f) (k : IsFn 𝕜' g) :
    mulMat d c z f * mulMat c e z g = mulMat d e z fun y => f y * g y := by
  classical
  ext u v
  rw [mulMat_apply, Jet.taylor_mul h k, mul_assoc, MvPowerSeries.coeff_mul, mul_apply]
  have n {x} (n : mulMat d c z f u x * mulMat c e z g x v ≠ 0) : c x ≤ d u := by_contra fun h => n (by simp [mulMat, h])
  have q {x} (h : c x ≤ d u) : mulMat d c z f u x = coeff (d u - c x) (taylor z f) := by simp [mulMat, h]
  refine Finset.sum_bij_ne_zero (fun x _ _ => (d u - c x, c x)) (fun x _ h => by simpa using tsub_add_cancel_of_le (n h))
    (fun _ _ _ _ _ _ e => j congr(($e).2)) (fun ⟨a, b⟩ m h => ?_) fun x _ h => by rw [q (n h), mulMat_apply]
  have m : a + b = d u := by simpa using m
  obtain ⟨x, rfl⟩ := l u b (m ▸ le_add_self)
  exact ⟨x, by simp, by rwa [q (m ▸ le_add_self), mulMat_apply, ← m, add_tsub_cancel_right], by simp [← m]⟩

theorem mulMat_one_apply [DecidableEq (Var P)] (u v) : mulMat d e z (fun _ => 1) u v = if d u = e v then 1 else 0 := by
  simp [mulMat_apply, MvPowerSeries.coeff_monomial]

theorem mulMat_one [DecidableEq α] (j : d.Injective) : mulMat d d z (fun _ => 1) = 1 := by
  classical ext; simp [mulMat_one_apply, one_apply, j.eq_iff]

theorem mulMat_one_mem (u v) : mulMat d e z (fun _ => 1) u v ∈ 𝕜.int := by classical rw [mulMat_one_apply]; split <;> simp

end

theorem one_le_ell_real : (1 : ℝ) ≤ ℓ := mod_cast one_lt_ell.le

theorem Acts.mulMat {V W : σ → Type} {d : ∀ i, V i → Var P →₀ ℕ} (C : ℕ) (l : ∀ᶠ i in σ.𝒰, ∀ u, (d i u).degree ≤ C * σ.N i)
    (e : ∀ i, W i → Var P →₀ ℕ) (z) : Acts fun i f => mulMat (d i) (e i) z f where
  map_add i _ _ _ h k := by ext; simp [mulMat_apply, Jet.taylor_add h k, add_mul]
  map_smul i _ _ c h := by obtain ⟨_, k⟩ := Jet.exists_const P c; ext; simp [mulMat_apply, Jet.taylor_mul k h, mul_assoc]
  blocks {ι ι' m} h := by
    obtain ⟨⟨ρ, r⟩, ⟨𝕜, f⟩, 𝕜', k⟩ := And.intro (exists_region z) (And.intro h.isFn (Jet.exists_has z))
    obtain ⟨B, b⟩ := h.bounded ρ
    refine .of_le (r := Real.exp B * ℓ ^ ((ρ + 1) * C)) (𝕜 ⊔ 𝕜') ?_
    filter_upwards [l, b] with i l b u v
    simp only [SteinbergRankThree.mulMat, of_apply]
    split
    · refine ⟨((f i _ _).mono le_sup_left).coeff_mem (fun j => le_sup_right (a := 𝕜) (k j)) _, ?_⟩
      grw [norm_coeff_le (f i _ _) (fun y m => b y m _ _) r, mul_pow, ← Real.exp_nat_mul, mul_comm B, ← pow_mul, mul_assoc]
      gcongr; exacts [one_le_ell_real, (Finsupp.degree_mono tsub_le_self).trans (l _)]
    · exact ⟨zero_mem _, by rw [norm_zero]; positivity⟩

variable (P) in
def Box (k : ℕ) : Type := Var P → Fin k

namespace Box

instance instFinite : Finite (Box P k) := Pi.finite
instance instFintype : Fintype (Box P k) := .ofFinite _
instance instDecidableEq : DecidableEq (Box P k) := Classical.decEq _

def equiv : Box P k ≃ (Var P → Fin k) := .refl _

def exp (e : Box P k) : Var P →₀ ℕ := Finsupp.equivFunOnFinite.symm fun j => equiv e j

@[simp] theorem exp_apply (e : Box P k) (j) : e.exp j = equiv e j := rfl

@[simp] theorem card_eq : card (Box P k) = k ^ card (Var P) := by classical simp [Fintype.card_congr equiv]

theorem exp_injective : (exp : Box P k → _).Injective := fun _ _ e => equiv.injective (funext fun j => Fin.ext congr($e j))

theorem mem_range {d : Var P →₀ ℕ} (h : ∀ j, d j < k) : d ∈ Set.range (exp : Box P k → _) := ⟨equiv.symm fun j => ⟨_, h j⟩, by ext; rfl⟩

theorem lower (u : Box P k) : ∀ x ≤ u.exp, x ∈ Set.range (exp : Box P k → _) := fun _ l => mem_range fun j => (l j).trans_lt (equiv u j).2

theorem degree_le (e : Box P k) : e.exp.degree ≤ card (Var P) * k := by
  rw [Finsupp.degree_eq_sum]; exact Finset.sum_le_card_nsmul _ _ _ fun j _ => (equiv e j).2.le

instance {o : σ → ℕ} [h : IsOrder o] [p : Fact (∀ᶠ i in σ.𝒰, 0 < o i)] : HasChart fun i => Box P (o i) :=
  ⟨let ⟨C, l⟩ := h.out; by simpa using (((Scale.Poly.const C).mul .N).mono l).pow _, p.1.mono fun _ p => ⟨equiv.symm fun _ => ⟨0, p⟩⟩⟩

instance {q : ℕ} [NeZero q] : Fact (∀ᶠ i in σ.𝒰, 0 < σ.N i / q) := ⟨(σ.tendsto_N.eventually_ge_atTop q).mono fun _ l => Nat.div_pos l (NeZero.pos q)⟩

instance {t : ℕ} [NeZero t] : Fact (∀ᶠ i in σ.𝒰, 0 < t * σ.N i) := ⟨.of_forall fun i => mul_pos (NeZero.pos t) (σ.N_pos i)⟩

end Box

instance (q : ℕ) : IsOrder fun i => σ.N i / q := ⟨1, .of_forall fun _ => by simpa using Nat.div_le_self ..⟩

def boxMul (k : ℕ) (z : P) (f : P → Cl) : Matrix (Box P k) (Box P k) Cl := mulMat Box.exp Box.exp z f

theorem Acts.boxMul {o : σ → ℕ} [IsOrder o] (z : P) : Acts fun i f => boxMul (o i) z f :=
  let ⟨C, l⟩ := IsOrder.out (o := o)
  .mulMat (card (Var P) * C) (l.mono fun i l u => by grw [u.degree_le, l, mul_assoc]) _ z

macro_rules | `(tactic| acts_step) => `(tactic| with_reducible apply Acts.boxMul)

def Jet.exp (d : Jet P n) : Var P →₀ ℕ := d.1

theorem Jet.exp_injective : (exp : Jet P n → _).Injective := Subtype.val_injective

theorem Jet.mem_range {d : Var P →₀ ℕ} (h : d.degree < n) : d ∈ Set.range (exp : Jet P n → _) := ⟨⟨d, h⟩, rfl⟩

theorem Jet.lower (u : Jet P n) : ∀ x ≤ u.exp, x ∈ Set.range (exp : Jet P n → _) := fun _ l => mem_range ((Finsupp.degree_mono l).trans_lt u.2)

theorem jetMul_eq_exp (h : IsFn 𝕜 f) : jetMul n z f = mulMat Jet.exp Jet.exp z f := jetMul_eq_mulMat h

end SteinbergRankThree
