import Mathlib

noncomputable section
namespace RamanujanBound.HardFields.Far
open Finset

variable {K P Q α β γ : Type} [Field K] [Fintype P] [DecidableEq P] [Fintype Q] [DecidableEq Q] [Fintype α]
  [Fintype β] [Fintype γ]

open Classical in
def ind (p : Prop) : K := if p then 1 else 0

lemma ind_eq (p : Prop) [Decidable p] : (ind p : K) = if p then 1 else 0 := by unfold ind; congr

lemma ind_and (p q : Prop) : (ind (p ∧ q) : K) = ind p * ind q := by
  by_cases p <;> by_cases q <;> simp [ind, *]

lemma ind_forall (p : α → Prop) : (ind (∀ i, p i) : K) = ∏ i, ind (p i) := by
  classical simp [ind_eq, Finset.prod_boole]

def contr (m : P → α → K) (G : (P → α) → K) : K := ∑ y : P → α, (∏ p, m p (y p)) * G y

lemma contr_comp (m : P → α → K) (M : P → α → β → K) (G : (P → β) → K) :
    contr (fun p c => ∑ a, m p a * M p a c) G = contr m fun y => contr (fun p => M p (y p)) G := by
  simp only [contr, Fintype.prod_sum, prod_mul_distrib, sum_mul, mul_sum, mul_assoc]
  exact sum_comm

lemma contr_ind (x : P → α) (G : (P → α) → K) : contr (fun p a => ind (x p = a)) G = G x := by
  classical
  simp only [contr, ← ind_forall, ← funext_iff]; simp [ind_eq]

def Res (f : (P → α) → K) (g : (P → β) → K) : Prop := ∃ M : P → α → β → K, ∀ x, f x = contr (fun p => M p (x p)) g

def tens (f : (P → α) → K) (g : (P → β) → K) (x : P → α × β) : K := (f fun p => (x p).1) * g fun p => (x p).2

def power (k : ℕ) (f : (P → α) → K) (x : P → Fin k → α) : K := ∏ i, f fun p => x p i

variable {f f' : (P → α) → K} {g : (P → β) → K} {h : (P → γ) → K}

lemma Res.trans (H : Res f g) (H' : Res g h) : Res f h := by
  obtain ⟨M, e⟩ := H
  obtain ⟨N, e'⟩ := H'
  exact ⟨fun p a c => ∑ d, M p a d * N p d c, fun x => by rw [contr_comp (fun p => M p (x p)), e, funext e']⟩

lemma res_pull (u : P → α → β) (e : ∀ x, f x = g fun p => u p (x p)) : Res f g :=
  ⟨fun p a c => ind (u p a = c), fun x => (e x).trans (contr_ind _ _).symm⟩

lemma res_contr (m : P → α → γ → K) (u : P → α → γ → β)
    (e : ∀ x, f x = contr (fun p => m p (x p)) fun y => g fun p => u p (x p) (y p)) : Res f g :=
  ⟨fun p a c => ∑ d, m p a d * ind (u p a d = c), fun x => by
    simp only [contr_comp (fun p => m p (x p)) fun p d c => ind (u p (x p) d = c), contr_ind, e]⟩

lemma res_local (a : P) (φ : α → K) (u : P → α → β) (e : ∀ x, f x = φ (x a) * g fun p => u p (x p)) : Res f g :=
  res_contr (γ := Unit) (fun p z _ => if p = a then φ z else 1) (fun p z _ => u p z) (by simp [contr, e])

lemma Res.ne (H : Res f g) (hf : f ≠ 0) : g ≠ 0 := by
  obtain ⟨M, e⟩ := H
  rintro rfl
  exact hf (funext fun x => by simp [e, contr])

lemma tens_ne (hf : f ≠ 0) (hg : g ≠ 0) : tens f g ≠ 0 :=
  let ⟨x, h⟩ := Function.ne_iff.1 hf; let ⟨y, k⟩ := Function.ne_iff.1 hg
  Function.ne_iff.2 ⟨fun p => (x p, y p), mul_ne_zero h k⟩

lemma Res.tens (H : Res f g) (u : (P → γ) → K) : Res (tens f u) (tens u g) :=
  let ⟨M, e⟩ := H
  res_contr (fun p a => M p a.1) (fun _ a c => (a.2, c)) fun x => by
    simp only [Far.tens, e, contr, sum_mul]; congr! 1; ring

lemma Res.push (H : Res f g) (π : P → Q) (u : P → γ → α) :
    Res (fun x : Q → γ => f fun p => u p (x (π p))) (fun x : Q → P → β => g fun p => x (π p) p) := by
  obtain ⟨M, e⟩ := H
  obtain _ | ⟨⟨d⟩⟩ := isEmpty_or_nonempty (P → β)
  · obtain ⟨p, -⟩ := isEmpty_pi.1 ‹_›
    have : Nonempty Q := ⟨π p⟩
    exact ⟨0, by simp [e, contr]⟩
  let N (q : Q) (a : γ) (p : P) : β → K := if π p = q then M p (u p a) else fun c => ind (d p = c)
  refine ⟨fun q a y => ∏ p, N q a p (y p), fun x => ?_⟩
  dsimp only
  rw [e]
  refine Fintype.sum_of_injective (fun y q p => if π p = q then y p else d p)
    (fun y z h => funext fun p => by simpa using congrFun₂ h (π p) p) _ _ (fun y hy => ?_) fun y => ?_
  · obtain ⟨q, p, h, k⟩ : ∃ q p, π p ≠ q ∧ d p ≠ y q p := by
      by_contra! h
      refine hy ⟨fun p => y (π p) p, funext₂ fun q p => ?_⟩
      by_cases k : π p = q <;> simp [k]
      exact h q p k
    exact mul_eq_zero_of_left (prod_eq_zero (mem_univ q) (prod_eq_zero (mem_univ p)
      (by simp [N, h, ind, k]))) _
  · simp only [ite_true]
    rw [prod_comm]
    congr 1
    refine prod_congr rfl fun p _ => ?_
    rw [Fintype.prod_eq_single (π p) fun q h => by simp [N, h.symm, ind]]
    simp [N]

variable (K P) in
structure Arr where
  {L : Type}
  [fin : Fintype L]
  val : (P → L) → K
  ne : val ≠ 0

attribute [instance] Arr.fin

instance : Preorder (Arr K P) where
  le T R := Res T.val R.val
  le_refl _ := res_pull (fun _ x => x) fun _ => rfl
  le_trans _ _ _ := Res.trans

variable (K P) in
def Stock := Antisymmetrization (Arr K P) (· ≤ ·)

instance : PartialOrder (Stock K P) := inferInstanceAs (PartialOrder (Antisymmetrization _ _))

def Arr.mul (T R : Arr K P) : Arr K P := ⟨_, tens_ne T.ne R.ne⟩

lemma Arr.mul_le {T T' R R' : Arr K P} (h : T ≤ T') (k : R ≤ R') : T.mul R ≤ T'.mul R' :=
  (Res.tens h R.val).trans (Res.tens k T'.val)

lemma Arr.eq {T R : Arr K P} (u : T.L → R.L) (hu : u.Surjective) (h : ∀ x, T.val x = R.val fun p => u (x p)) :
    (Quotient.mk _ T : Stock K P) = Quotient.mk _ R :=
  Quotient.sound ⟨res_pull (fun _ => u) h, res_pull (fun _ => Function.surjInv hu) (by simp [h, Function.surjInv_eq])⟩

instance : Mul (Stock K P) := ⟨Quotient.map₂ Arr.mul fun _ _ h _ _ k => ⟨Arr.mul_le h.1 k.1, Arr.mul_le h.2 k.2⟩⟩

instance : One (Stock K P) := ⟨Quotient.mk _ ⟨(1 : (P → Unit) → K), one_ne_zero⟩⟩

instance : CommMonoid (Stock K P) where
  mul_assoc := by
    rintro ⟨T⟩ ⟨R⟩ ⟨S⟩; exact Arr.eq _ (Equiv.prodAssoc _ _ _).surjective fun _ => mul_assoc ..
  one_mul := by rintro ⟨T⟩; exact Arr.eq _ (Prod.snd_surjective (α := Unit)) fun _ => one_mul _
  mul_one := by rintro ⟨T⟩; exact Arr.eq _ (Prod.fst_surjective (β := Unit)) fun _ => mul_one _
  mul_comm := by rintro ⟨T⟩ ⟨R⟩; exact Arr.eq _ Prod.swap_surjective fun _ => mul_comm ..

instance : IsOrderedMonoid (Stock K P) where
  mul_le_mul_left := by rintro ⟨T⟩ ⟨R⟩ h ⟨S⟩; exact Arr.mul_le h le_rfl

open Classical in
def st (f : (P → α) → K) : Stock K P := if h : f = 0 then 1 else Quotient.mk _ ⟨f, h⟩

@[simp] lemma st_zero : st (0 : (P → α) → K) = 1 := by simp [st]

lemma st_eq (h : f ≠ 0) : st f = Quotient.mk _ ⟨f, h⟩ := dite_eq_right h

lemma st_surj (t : Stock K P) : ∃ (α : Type) (_ : Fintype α) (f : (P → α) → K), f ≠ 0 ∧ st f = t := by
  obtain ⟨T⟩ := t
  exact ⟨_, _, _, T.ne, st_eq T.ne⟩

lemma st_tens (hf : f ≠ 0) (hg : g ≠ 0) : st (tens f g) = st f * st g := by
  rw [st_eq hf, st_eq hg, st_eq (tens_ne hf hg)]; rfl

lemma st_unit : st (1 : (P → Unit) → K) = 1 := st_eq _

variable [Nonempty P] [Nonempty Q]

@[simp] lemma Stock.one_le (t : Stock K P) : 1 ≤ t := by
  obtain ⟨T⟩ := t
  obtain ⟨x, h⟩ := Function.ne_iff.1 T.ne
  exact res_local (Classical.arbitrary P) (fun _ => (T.val x)⁻¹) (fun p _ => x p) fun _ => (inv_mul_cancel₀ h).symm

lemma Stock.pow_le (t : Stock K P) {m n : ℕ} (h : m ≤ n) : t ^ m ≤ t ^ n := pow_le_pow_right' t.one_le h

lemma Res.le (H : Res f g) : st f ≤ st g := by
  by_cases hf : f = 0
  · simp [hf]
  rw [st_eq hf, st_eq (H.ne hf)]; exact H

lemma res_of_le (H : st f ≤ st g) (hg : g ≠ 0) : Res f g := by
  by_cases hf : f = 0
  · exact ⟨0, by simp [hf, contr]⟩
  rw [st_eq hf, st_eq hg] at H; exact H

lemma st_pull (u : P → α → β) (e : ∀ x, f x = g fun p => u p (x p)) : st f ≤ st g := (res_pull u e).le

lemma st_local (a : P) (φ : α → K) : st (fun x => φ (x a)) = 1 :=
  le_antisymm ((res_local (g := 1) a φ (fun _ _ => ()) (by simp)).le.trans st_unit.le) (Stock.one_le _)

@[simp] lemma st_const (c : K) : st (fun _ : P → α => c) = 1 := st_local (Classical.arbitrary P) fun _ => c

lemma st_mul {s t : Stock K P} (hs : st f ≤ s) (ht : st f' ≤ t) : st (fun x => f x * f' x) ≤ s * t := by
  by_cases h : f * f' = 0
  · exact (congrArg st h).trans_le (by simp)
  grw [← hs, ← ht, ← st_tens (left_ne_zero_of_mul h) (right_ne_zero_of_mul h)]
  exact st_pull (fun _ x => (x, x)) fun _ => rfl

lemma st_prod {I : Type} (s : Finset I) {f : I → (P → α) → K} {t : I → Stock K P} (h : ∀ i, st (f i) ≤ t i) :
    st (fun x => ∏ i ∈ s, f i x) ≤ ∏ i ∈ s, t i := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a s _ ih => simpa only [prod_cons] using st_mul (h a) ih

lemma st_power (k : ℕ) (f : (P → α) → K) : st (power k f) = st f ^ k := by
  refine le_antisymm (le_of_le_of_eq (st_prod univ fun i => st_pull (g := f) (fun _ (x : Fin k → α) => x i) fun _ => rfl)
    (by simp)) ?_
  by_cases hf : f = 0
  · simp [hf]
  obtain ⟨x, hx⟩ := Function.ne_iff.1 hf
  induction k with
  | zero => simp
  | succ k ih =>
    grw [pow_succ', ih, ← st_tens hf (Function.ne_iff.2 ⟨fun p _ => x p, prod_ne_zero_iff.2 fun _ _ => hx⟩)]
    exact st_pull (fun _ x => Fin.cons x.1 x.2) (by simp [tens, power, Fin.prod_univ_succ])

abbrev Arr.push (π : P → Q) (T : Arr K P) : Arr K Q :=
  ⟨fun x : Q → P → T.L => T.val fun p => x (π p) p, fun h => T.ne (funext fun x => congrFun h fun _ => x)⟩

lemma Arr.push_le (π : P → Q) {T R : Arr K P} (h : T ≤ R) : T.push π ≤ R.push π := Res.push h π fun p (x : P → T.L) => x p

def push (π : P → Q) : Stock K P →* Stock K Q where
  toFun := Quotient.map (Arr.push π) fun _ _ h => ⟨Arr.push_le π h.1, Arr.push_le π h.2⟩
  map_one' := Arr.eq (fun _ => ()) (fun _ => ⟨fun _ => (), rfl⟩) fun _ => rfl
  map_mul' := by
    rintro ⟨T⟩ ⟨R⟩; exact Arr.eq _ (Equiv.arrowProdEquivProdArrow _ _ _).surjective fun _ => rfl

lemma push_mono (π : P → Q) : Monotone (push (K := K) π) := by
  rintro ⟨T⟩ ⟨R⟩ h; exact Arr.push_le π h

lemma push_st (π : P → Q) (f : (P → α) → K) : push π (st f) = st fun x : Q → P → α => f fun p => x (π p) p := by
  by_cases h : f = 0
  · rw [h, st_zero, map_one]; exact st_zero.symm
  rw [st_eq h]; exact (st_eq (Arr.push π ⟨f, h⟩).ne).symm

end RamanujanBound.HardFields.Far
