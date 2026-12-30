import Gln.GaussianModel.Ramanujan.HardFields.FarMatrices.Tensor

noncomputable section
namespace RamanujanBound.HardFields.Far
open Finset

variable {K P Q α β X Y : Type} [Field K] [Fintype P] [DecidableEq P] [Nonempty P] [Fintype Q] [DecidableEq Q] [Nonempty Q]
  [Fintype α] [Fintype β] [Fintype X] [Fintype Y] {f : (P → α) → K} {g : (P → β) → K} {t : Stock K P} (a b c : P)

variable (K) in
def link (X : Type) [Fintype X] : Stock K P := st fun x : P → X => ind (x a = x b)

variable (K) in
abbrev oneBitWire : Stock K P := link K a b Bool

variable (K) in
def star : Stock K P := ∏ p, oneBitWire K a p

@[simp] lemma link_self : link K a a X = 1 := by simp [link]

lemma link_comm : link K a b X = link K b a X := by simp only [link, eq_comm]

lemma link_le (h : Fintype.card X ≤ Fintype.card Y) : link K a b X ≤ link K a b Y :=
  let ⟨f⟩ := Function.Embedding.nonempty_of_card_le h
  st_pull (fun _ => f) (by simp)

lemma link_pow (k : ℕ) : link K a b X ^ k = link K a b (Fin k → X) := by
  rw [link, ← st_power]
  exact congrArg st (funext fun x => by rw [funext_iff, ind_forall]; rfl)

lemma link_le_oneBitWire_pow {k : ℕ} (h : Fintype.card X ≤ 2 ^ k) : link K a b X ≤ oneBitWire K a b ^ k := by
  rw [link_pow]; exact link_le _ _ (by simpa)

lemma oneBitWire_pow_le_link {k : ℕ} (h : 2 ^ k ≤ Fintype.card X) : oneBitWire K a b ^ k ≤ link K a b X := by
  rw [link_pow]; exact link_le _ _ (by simpa)

lemma link_ne [Nonempty X] : (fun x : P → X => (ind (x a = x b) : K)) ≠ 0 :=
  Function.ne_iff.2 ⟨fun _ => Classical.arbitrary X, by simp [ind]⟩

lemma st_share (S : Finset P) (ha : a ∈ S) (u : P → α → Y → β) (hu : ∀ p ∉ S, ∀ z y y', u p z y = u p z y')
    (e : ∀ x, f x = ∑ y, g fun p => u p (x p) y) : st f ≤ (∏ p ∈ S, link K a p Y) * st g := by
  obtain _ | ⟨⟨d⟩⟩ := isEmpty_or_nonempty Y
  · simp [funext e]
  refine le_trans (Res.le ?_) (st_mul (st_prod S (f := fun p (x : P → α × Y) => ind ((x a).2 = (x p).2))
    fun p => st_pull (fun _ => Prod.snd) fun _ => rfl) (st_pull (fun p z => u p z.1 z.2) fun _ => rfl))
  refine res_contr (fun p _ y => ind (p ∈ S ∨ y = d)) (fun _ => Prod.mk) fun x => (e x).trans ?_
  refine Fintype.sum_of_injective (fun y p => if p ∈ S then y else d)
    (fun y z h => by simpa [ha] using congrFun h a) _ _ (fun y hy => ?_) fun y => ?_
  · contrapose! hy
    simp only [mul_ne_zero_iff, prod_ne_zero_iff, ind] at hy
    exact ⟨y a, funext fun p => by have := hy.1 p; have := hy.2.1 p; grind⟩
  · dsimp only
    rw [prod_eq_one, prod_eq_one, one_mul, one_mul]
    · congr 1; ext p; split_ifs with h
      exacts [rfl, hu p h ..]
    · simp +contextual [ha, ind]
    · intro p _; by_cases h : p ∈ S <;> simp [h, ind]

lemma st_join (G : (P → α) → Y → Y → K) (e : ∀ x, f x = ∑ y, G x y y)
    (h : st (fun x : P → α × Y => G (fun p => (x p).1) (x a).2 (x b).2) ≤ t) : st f ≤ link K a b Y * t := by
  obtain _ | ⟨⟨d⟩⟩ := isEmpty_or_nonempty Y
  · simp [funext e]
  refine le_trans (st_share a {a, b} (by simp) (fun p z y => (z, if p = a ∨ p = b then y else d))
    (by simp +contextual) ?_) (mul_le_mul' (le_of_eq ?_) h)
  · simpa using e
  · rw [prod_insert_one (f := fun p => link K a p Y) (link_self a), prod_singleton]

lemma st_send (u : α → Y) (G : (P → α) → Y → K) (h : st (fun x : P → α × Y => G (fun p => (x p).1) (x b).2) ≤ t) :
    st (fun x => G x (u (x a))) ≤ link K a b Y * t := by
  classical
  exact st_join a b (fun x y z => ind (u (x a) = y) * G x z) (by simp [ind_eq])
    ((st_mul (st_local a fun z : α × Y => ind (u z.1 = z.2)).le h).trans_eq (one_mul _))

lemma st_fork (u : α → X) (v : α → Y) (φ : X → Y → α → K) :
    st (fun x => φ (u (x a)) (v (x b)) (x c)) ≤ link K a c X * link K b c Y :=
  st_send a c u (fun x y => φ y (v (x b)) (x c)) <| (st_send b c (fun z : α × X => v z.1) (fun x y => φ (x c).2 y (x c).1)
    (st_local c fun z : (α × X) × Y => φ z.1.2 z.2 z.1.1).le).trans_eq (mul_one _)

lemma st_pair (u : α → X) (φ : X → α → K) : st (fun x => φ (u (x a)) (x b)) ≤ link K a b X := by
  simpa using st_fork a b b u u fun x _ => φ x

lemma link_le_link_mul_link : link K a c X ≤ link K a b X * link K b c X := by
  rw [link_comm b]; exact st_fork a c b id id fun x y _ => ind (x = y)

lemma st_sum {f : Y → (P → α) → K} {k : ℕ} (hY : Fintype.card Y ≤ 2 ^ k) (h : ∀ y, st (f y) ≤ t) :
    st (∑ y, f y) ≤ star K a ^ k * t := by
  obtain ⟨β, _, g, hg, rfl⟩ := st_surj t
  choose M e using fun y => res_of_le (h y) hg
  refine (st_share (g := fun x : P → α × Y => contr (fun p => M (x p).2 p (x p).1) g) a univ (mem_univ a)
    (fun _ => Prod.mk) (by simp) (by simp [e])).trans (mul_le_mul' ?_ (Res.le ⟨fun p z => M z.2 p z.1, fun _ => rfl⟩))
  rw [star, ← prod_pow]
  gcongr; exact link_le_oneBitWire_pow _ _ hY

lemma le_star (t : Stock K P) : ∃ n : ℕ, t ≤ star K a ^ n := by
  classical
  obtain ⟨α, _, f, -, rfl⟩ := st_surj t
  refine ⟨_, le_of_eq_of_le ?_ ((st_sum (f := fun y x : P → α => f y * ∏ p, ind (x p = y p)) a Nat.lt_two_pow_self.le fun y =>
    st_mul (st_const _).le (st_prod _ fun p => (st_local p fun z => ind (z = y p)).le)).trans_eq (by simp; rfl))⟩
  congr 1; ext x
  simp only [← ind_forall, ← funext_iff]; simp [ind_eq]

@[simp] lemma push_link (π : P → Q) : push π (link K a b X) = link K (π a) (π b) X := by
  rw [link, push_st]
  exact le_antisymm (st_pair (π a) (π b) (fun z : P → X => z a) fun y z => ind (y = z b))
    (st_pull (fun _ x _ => x) fun _ => rfl)

@[simp] lemma push_id (t : Stock K P) : push id t = t := by
  obtain ⟨α, _, f, -, rfl⟩ := st_surj t
  rw [push_st]
  exact le_antisymm (st_pull (fun p x => x p) fun _ => rfl) (st_pull (fun _ x _ => x) fun _ => rfl)

end RamanujanBound.HardFields.Far
