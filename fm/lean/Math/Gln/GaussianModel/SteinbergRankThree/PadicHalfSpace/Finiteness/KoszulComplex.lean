import Gln.GaussianModel.SteinbergRankThree.PadicHalfSpace.Functions

noncomputable section
namespace SteinbergRankThree.Half
open scoped NNReal
open Function Finset

def koszul {ι R : Type*} [LinearOrder ι] [CommRing R] (q : ι → R) (f : Finset ι → R) (S : Finset ι) : R :=
  ∑ i ∈ S, (-1) ^ (S.filter (· < i)).card * q i * f (S.erase i)

namespace Koszul
section
variable {ι R : Type*} [LinearOrder ι] [CommRing R] (p q : ι → R) (f g : Finset ι → R) (i j : ι) (S : Finset ι) (a : R)

def sign : R := (-1) ^ (S.filter (· < i)).card

theorem koszul_eq : koszul q f S = ∑ i ∈ S, sign i S * q i * f (S.erase i) := rfl
theorem sign_mul_self : (sign i S : R) * sign i S = 1 := by simp [sign, ← mul_pow]

theorem sign_insert {j S} (h : j ∉ S) : (sign i (insert j S) : R) = if j < i then -sign i S else sign i S := by
  split_ifs with l <;> simp [sign, filter_insert, l, h, pow_succ]

theorem sign_erase {j} {S : Finset ι} (h : j ∈ S) : (sign i (S.erase j) : R) = if j < i then -sign i S else sign i S := by
  conv_rhs => rw [← insert_erase h, sign_insert i (notMem_erase j S)]
  split_ifs <;> simp

def wedge : R := if i ∈ S then sign i S * f (S.erase i) else 0
def contract : R := if i ∈ S then 0 else sign i S * f (insert i S)
def mix : R := if i ∈ S then g S else f S

def linear : (Finset ι → R) →ₗ[R] Finset ι → R where
  toFun := koszul q
  map_add' f g := by ext; simp [koszul, mul_add, sum_add_distrib]
  map_smul' a f := by ext; simp [koszul, mul_sum, mul_left_comm]

theorem koszul_add : koszul q (f + g) = koszul q f + koszul q g := (linear q).map_add f g
theorem koszul_sub : koszul q (f - g) = koszul q f - koszul q g := (linear q).map_sub f g
theorem koszul_smul : koszul q (a • f) = a • koszul q f := (linear q).map_smul a f
@[simp] theorem koszul_zero : koszul q 0 = 0 := (linear q).map_zero
theorem koszul_sum {α} (s : Finset α) (f : α → Finset ι → R) : koszul q (∑ a ∈ s, f a) = ∑ a ∈ s, koszul q (f a) := map_sum (linear q) f s
theorem sub_koszul : koszul (q - p) f = koszul q f - koszul p f := by ext; simp [koszul, mul_sub, sub_mul]

@[simp] theorem koszul_koszul : koszul q (koszul q f) = 0 := by
  ext S
  simp only [koszul_eq, mul_sum, sum_sigma']
  refine sum_involution (fun x _ => ⟨x.2, x.1⟩) ?_ (by simp +contextual [Sigma.ext_iff]) (by simp +contextual [eq_comm]) fun _ _ => rfl
  simp only [Sigma.forall, mem_sigma, mem_erase]
  rintro i j ⟨a, n, b⟩
  rw [sign_erase _ a, sign_erase _ b, erase_right_comm]
  obtain l | l := n.lt_or_gt <;> simp only [l, l.not_gt, ite_true, ite_false] <;> ring

theorem koszul_contract : koszul q (contract f i) + contract (koszul q f) i = q i • f := by
  ext S
  have k := sign_mul_self (R := R) i S
  by_cases m : i ∈ S
  · rw [Pi.add_apply, koszul_eq, sum_eq_single_of_mem i m fun j _ n => by simp [contract, m, n.symm]]
    simp [contract, m, sign_erase]; linear_combination q i * f S * k
  · rw [Pi.add_apply, contract, ite_eq_right m, koszul_eq, koszul_eq, sum_insert m, mul_add, add_left_comm, mul_sum, ← sum_add_distrib, sum_eq_zero]
    · simp [m, sign_insert]; linear_combination q i * f S * k
    intro j b
    have n : i ≠ j := fun e => m (e ▸ b)
    rw [contract, ite_eq_right (by simp [m]), sign_erase _ b, sign_insert _ m, erase_insert_of_ne n]
    obtain l | l := n.lt_or_gt <;> simp only [l, l.not_gt, ite_true, ite_false] <;> ring

theorem koszul_wedge : koszul q (wedge f i) S = -wedge (koszul q f) i S := by
  by_cases m : i ∈ S
  swap; · simp [koszul, wedge, m]
  rw [wedge, ite_eq_left m, koszul_eq, koszul_eq, ← sum_erase S (a := i) (by simp [wedge]), mul_sum, ← sum_neg_distrib]
  refine sum_congr rfl fun j b => ?_
  obtain ⟨n, b⟩ := mem_erase.1 b
  rw [wedge, ite_eq_left (mem_erase.2 ⟨n.symm, m⟩), sign_erase _ m, sign_erase _ b, erase_right_comm]
  obtain l | l := n.lt_or_gt <;> simp only [l, l.not_gt, ite_true, ite_false] <;> ring

def rest : R := koszul (update q i 0) f S

theorem koszul_update : koszul (update q i a) f S = rest q f i S + a * wedge f i S := by
  rw [rest, koszul_eq, koszul_eq, wedge, ← sum_ite_eq' S i fun i => sign i S * f (S.erase i), mul_sum, ← sum_add_distrib]
  refine sum_congr rfl fun j _ => ?_
  obtain rfl | n := eq_or_ne j i <;> simp [*]; ring

theorem rest_mix : rest q (mix f g i) i S = if i ∈ S then rest q g i S else rest q f i S := by
  split_ifs with m <;> refine sum_congr rfl fun j _ => ?_ <;> obtain rfl | n := eq_or_ne i j <;> simp [mix, *]

end

variable [Datum] {P ι : Type} [Leaf P] {𝕜 : Coef} {Y : Set P} {σ τ υ α β ω : P → ℝ≥0} {ρ : ι → P → ℝ≥0} {p q : ι → P → Cl}
  {f : Finset ι → P → Cl} {a b : P → Cl} {i : ι}

theorem of_eq (h : a ∈ Sec 𝕜 Y σ) (e : b = a) (k : τ = σ) : b ∈ Sec 𝕜 Y τ := e ▸ k ▸ h

variable (𝕜 Y) in
def Chain (ρ : ι → P → ℝ≥0) (σ : P → ℝ≥0) : Submodule 𝕜.int (Finset ι → P → Cl) where
  carrier := {f | ∀ S, f S ∈ Sec 𝕜 Y (σ * ∏ i ∈ S, ρ i)}
  zero_mem' _ := zero_mem _
  add_mem' a b S := add_mem (a S) (b S)
  smul_mem' c _ a S := Submodule.smul_mem _ c (a S)

theorem chain_mono (l : σ ≤ τ) : Chain 𝕜 Y ρ σ ≤ Chain 𝕜 Y ρ τ := fun _ h S => Sec_mono .rfl (fun z _ => mul_le_mul' (l z) le_rfl) (h S)

theorem smul_mem (k : a ∈ Sec 𝕜 Y α) (h : f ∈ Chain 𝕜 Y ρ σ) : a • f ∈ Chain 𝕜 Y ρ (α * σ) := fun S =>
  of_eq (mul_mem_Sec k (h S)) rfl (mul_assoc ..)

variable [LinearOrder ι]

theorem sign_mem (h : a ∈ Sec 𝕜 Y σ) (i : ι) (S) : sign i S * a ∈ Sec 𝕜 Y σ := by
  obtain e | e := neg_one_pow_eq_or (P → Cl) (S.filter (· < i)).card <;> simpa [sign, e]

theorem koszul_mem (k : ∀ i, q i ∈ Sec 𝕜 Y (α * ρ i)) (h : f ∈ Chain 𝕜 Y ρ σ) : koszul q f ∈ Chain 𝕜 Y ρ (α * σ) := fun S =>
  sum_mem fun i m => of_eq (sign_mem (mul_mem_Sec (k i) (h _)) i S) (mul_assoc ..) (by rw [← mul_prod_erase _ _ m]; ring)

theorem contract_mem (h : f ∈ Chain 𝕜 Y ρ σ) (i) : contract f i ∈ Chain 𝕜 Y ρ (σ * ρ i) := fun S => by
  rw [contract]; split_ifs with m
  exacts [zero_mem _, sign_mem (of_eq (h _) rfl (by rw [prod_insert m, mul_assoc])) ..]

theorem mem_update : f ∈ Chain 𝕜 Y (update ρ i α) σ ↔ ∀ S, f S ∈ Sec 𝕜 Y (σ * ((if i ∈ S then α else 1) * ∏ j ∈ S.erase i, ρ j)) :=
  forall_congr' fun S => by by_cases m : i ∈ S <;> simp [prod_update_of_mem, prod_update_of_notMem, m, sdiff_singleton_eq_erase]

variable (𝕜 Y) in
def Exact (ρ : ι → P → ℝ≥0) (q : ι → P → Cl) (σ τ : P → ℝ≥0) : Prop :=
  ∀ f ∈ Chain 𝕜 Y ρ σ, koszul q f ∈ Chain 𝕜 Y ρ τ → ∃ g ∈ Chain 𝕜 Y ρ σ, f - koszul q g ∈ Chain 𝕜 Y ρ τ

namespace Exact

theorem refl : Exact 𝕜 Y ρ q σ σ := fun f h _ => ⟨0, zero_mem _, by simpa⟩

theorem trans (x : Exact 𝕜 Y ρ q σ τ) (y : Exact 𝕜 Y ρ q τ υ) (k : τ ≤ σ) (l : υ ≤ τ) : Exact 𝕜 Y ρ q σ υ := fun f a b => by
  obtain ⟨g, c, d⟩ := x f a (chain_mono l b)
  obtain ⟨h, e, d⟩ := y _ d (by simpa [koszul_sub])
  exact ⟨g + h, add_mem c (chain_mono k e), by rwa [koszul_add, ← sub_sub]⟩

theorem of_one (a : ρ i = 1) (b : q i = 1) : Exact 𝕜 Y ρ q σ τ := fun f h k =>
  ⟨contract f i, by simpa [a] using contract_mem h i, by simpa [a, b, eq_sub_of_add_eq (koszul_contract q f i)] using contract_mem k i⟩

theorem scale (x : Exact 𝕜 Y ρ q σ τ) {c : Cl} (m : c ∈ 𝕜) (n : c ≠ 0) : Exact 𝕜 Y ρ q (‖c‖₊ • σ) (‖c‖₊ • τ) := fun f a b => by
  have s {c f σ} (m : c ∈ 𝕜) (h : f ∈ Chain 𝕜 Y ρ σ) : const P c • f ∈ Chain 𝕜 Y ρ (‖c‖₊ • σ) :=
    smul_mem (α := fun _ => ‖c‖₊) ⟨isFn_const m, fun _ _ => le_rfl⟩ h
  obtain ⟨g, a, b⟩ := x (const P c⁻¹ • f) (by simpa [n] using s (inv_mem m) a) (by rw [koszul_smul]; simpa [n] using s (inv_mem m) b)
  refine ⟨_, s m a, ?_⟩
  convert s m b using 1
  rw [koszul_smul]; ext; simp [mul_sub, n]

theorem perturb (x : Exact 𝕜 Y ρ p σ τ) (h : ∀ i, q i - p i ∈ Sec 𝕜 Y (α * ρ i)) (l : α * σ ≤ τ) : Exact 𝕜 Y ρ q σ τ := fun f a b => by
  have s {f} (m : f ∈ Chain 𝕜 Y ρ σ) : koszul q f - koszul p f ∈ Chain 𝕜 Y ρ τ := sub_koszul p q f ▸ chain_mono l (koszul_mem h m)
  obtain ⟨g, a, b⟩ := x f a (by simpa using sub_mem b (s a))
  exact ⟨g, a, by simpa using sub_mem b (s a)⟩

theorem mul (x : Exact 𝕜 Y (update ρ i α) (update q i a) σ τ) (y : Exact 𝕜 Y (update ρ i β) (update q i b) (σ * α) (τ * α))
    (A : a ∈ Sec 𝕜 Y α) (B : b ∈ Sec 𝕜 Y β) : Exact 𝕜 Y (update ρ i (α * β)) (update q i (a * b)) σ τ := by
  simp only [Exact, mem_update, Pi.sub_apply, koszul_update] at x y ⊢
  intro f F C
  obtain ⟨g, G, U⟩ := y (mix (a • f) f i) (fun S => by
    by_cases m : i ∈ S
    · refine of_eq (F S) ?_ ?_ <;> simp [mix, m, mul_assoc]
    · refine of_eq (mul_mem_Sec A (F S)) ?_ ?_ <;> simp [mix, m]; ring) fun S => by
    by_cases m : i ∈ S
    · refine of_eq (C S) ?_ ?_ <;> simp [rest_mix, wedge, mix, m] <;> ring
    · refine of_eq (mul_mem_Sec A (C S)) ?_ (by simp [m]; ring)
      rw [rest_mix]; simp [rest, koszul_smul, wedge, m]
  obtain ⟨h, H, V⟩ := x (mix f (wedge g i) i) (fun S => by
    by_cases m : i ∈ S
    · refine of_eq (sign_mem (G (S.erase i)) i S) ?_ ?_ <;> simp [mix, wedge, m, mul_assoc]
    · refine of_eq (F S) ?_ ?_ <;> simp [mix, m]) fun S => by
    by_cases m : i ∈ S
    · refine of_eq (sign_mem (U (S.erase i)) i S) ?_ (by simp [m, mul_assoc])
      rw [rest_mix, rest, koszul_wedge]; simp [rest, wedge, mix, m]; ring
    · refine of_eq (C S) ?_ ?_ <;> simp [rest_mix, wedge, m]
  refine ⟨mix h (b • h + g) i, fun S => ?_, fun S => ?_⟩ <;> by_cases m : i ∈ S
  · rw [mix, ite_eq_left m, ite_eq_left m]
    refine add_mem (of_eq (mul_mem_Sec B (H S)) rfl ?_) (of_eq (G S) rfl ?_) <;> simp [m] <;> ring
  · simpa [mix, m] using H S
  · refine of_eq (add_mem (of_eq (mul_mem_Sec B (V S)) rfl ?_) (U S)) ?_ (by simp [m, mul_assoc])
    · simp [m]; ring
    · rw [rest_mix]; simp [rest, koszul_add, koszul_smul, wedge, mix, m]; ring
  · simpa [rest_mix, wedge, mix, m] using V S

theorem pow [Fintype ι] (h : ∀ i, p i ∈ Sec 𝕜 Y ω) (x : ∀ n : ℕ, Exact 𝕜 Y (fun _ => ω) p (σ * ω ^ n) (τ * ω ^ n)) (k : ι → ℕ) :
    Exact 𝕜 Y (ω ^ k ·) (fun i => p i ^ k i) σ τ := by
  let Q (k : ι → ℕ) := ∀ n : ℕ, Exact 𝕜 Y (ω ^ k ·) (fun i => p i ^ k i) (σ * ω ^ n) (τ * ω ^ n)
  have step (k i m) (x : Q (update k i 1)) : Q (update k i m) := by
    simp only [Q, apply_update fun _ (n : ℕ) => ω ^ n, apply_update fun i (n : ℕ) => p i ^ n, pow_one] at x ⊢
    induction m with
    | zero => exact fun n => of_one (i := i) (by simp) (by simp)
    | succ m y =>
      intro n; rw [pow_succ', pow_succ']
      exact (x n).mul (by simpa only [pow_succ, mul_assoc] using y (n + 1)) (h i) (pow_mem_Sec (h i) m)
  have all (s : Finset ι) : Q (s.piecewise k 1) := by
    induction s using Finset.induction with
    | empty => simpa [Q] using x
    | insert i s n y => rw [piecewise_insert]; exact step _ _ _ (by rwa [update_eq_self_iff.2 (by simp [n])])
  simpa using all univ 0

theorem one (x : Exact 𝕜 Y ρ q σ τ) {F : ι → P → Cl} (h : ∀ i, F i ∈ Sec 𝕜 Y (σ * ρ i))
    (k : ∀ i j, q i * F j - q j * F i ∈ Sec 𝕜 Y (τ * (ρ i * ρ j))) : ∃ g ∈ Sec 𝕜 Y σ, ∀ i, F i - q i * g ∈ Sec 𝕜 Y (τ * ρ i) := by
  obtain ⟨g, a, b⟩ := x (fun S => if S.card = 1 then ∑ i ∈ S, F i else 0) (fun S => by
    dsimp only; split_ifs with e
    · obtain ⟨i, rfl⟩ := card_eq_one.1 e; simpa using h i
    · exact zero_mem _) fun S => by
    by_cases e : S.card = 2
    · obtain ⟨i, j, l, rfl⟩ : ∃ i j, i < j ∧ S = {i, j} := by
        obtain ⟨i, j, n, rfl⟩ := card_eq_two.1 e
        exact n.lt_or_gt.elim (⟨i, j, ·, rfl⟩) (⟨j, i, ·, pair_comm ..⟩)
      refine of_eq (k i j) ?_ (by rw [prod_pair l.ne])
      simp [koszul, l.ne, l, l.not_gt, erase_insert_of_ne, filter_insert, filter_singleton, sub_eq_add_neg]
    · exact sum_mem fun i m => by simp [show S.card - 1 ≠ 1 by omega, m]
  exact ⟨g ∅, by simpa using a ∅, fun i => by simpa [koszul, filter_singleton] using b {i}⟩

end Exact
end Koszul
end SteinbergRankThree.Half
