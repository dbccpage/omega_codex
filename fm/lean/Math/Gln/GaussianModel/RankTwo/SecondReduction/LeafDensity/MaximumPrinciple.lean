import Gln.GaussianModel.RankTwo.Foundations.TensorProducts.Length

noncomputable section
namespace RankTwoForms.Integers.Dense
open GaussianFoundations GaussianFoundations.Galois Maass Lin.Sub ValuedField Finset

variable {K : Lin} [Tensor K] [ValuedField K] {α : Type}

abbrev modulo (Θ : ℝ) (B : K.Sub Unit) : K.Mod Unit := ball Θ ⊔ sub B

variable (K α) in
structure Line where
  sites : Set Site
  N : ℕ
  ε : ℝ
  P : ℕ → K.Sub Unit
  E : α → K.Sub Unit
  apart : α → α → Prop
  eqn : α → (Data.lin K).Map Unit Unit
  pos : 0 < ε
  mono : Monotone P
  on_P (n) : On sites (P n)
  on_E (a) : On sites (E a)
  rk_E (a) : rk (E a) = 1 - ε
  onto (a) : ball 0 ≤ lat (P 1) ⊔ sub (E a)
  acts (a) {Z} : Lies sitesᶜ Z → Z ≤ (eqn a).preimage Z
  degree (a) {n} : n < N → sub (P n) ≤ (eqn a).preimage (sub (P (n + 1) ⊓ E a))
  keeps' (a b) {n Z} : n < N → Lies sitesᶜ Z → sub (P n) ⊓ (Z ⊔ sub (E b)) ≤ (eqn a).preimage (Z ⊔ sub (E b))
  unit' {a b n Z} : apart a b → n < N → Lies sitesᶜ Z → sub (P n) ⊓ (eqn a).preimage (Z ⊔ sub (E b)) ≤ Z ⊔ sub (E b)

theorem modulo_sup (Θ) (E B : K.Sub Unit) : modulo Θ (E ⊔ B) = modulo Θ B ⊔ sub E := by simp only [modulo, Hom.map_sup]; ac_rfl

theorem lies_modulo {S} (Θ) {B : K.Sub Unit} (h : On S B) : Lies S (modulo Θ B) := by unfold modulo; sites

theorem len_le_of_map (f : (Data.lin K).Map Unit Unit) {Y Z Y' Z' : K.Mod Unit} (w : Y' ≲ Z') (h : Y ≤ f.preimage Y') (k : Y ⊓ f.preimage Z' ≤ Z) :
    len Y Z ≤ len Y' Z' := by
  have v : f.preimage Y' ≲ f.preimage Z' := Within.rfl.relPreimage w
  calc len Y Z ≤ len Y (Y ⊓ f.preimage Z') := len_mono_right _ k
    _ ≤ len (f.preimage Y') (f.preimage Z') := by rw [len_inf]; exact len_mono_left h _
    _ ≤ _ := len_relPreimage_le ..

structure Graded (r : α → α → Prop) (N : ℕ) (Γ : ℕ → K.Mod Unit) (Z : α → K.Mod Unit) : Prop where
  mono : Monotone Γ
  le (n) : Γ n ≲ ball 0
  ge (a) : ball 0 ≲ Z a
  mul {n a} {T : Finset α} : n < N → (∀ b ∈ T, r a b) → len (Γ n) (T.inf Z) ≤ len (Γ (n + 1) ⊓ Z a) (T.inf Z)

namespace Graded
variable {r : α → α → Prop} {N n k : ℕ} {Γ : ℕ → K.Mod Unit} {Z : α → K.Mod Unit} {S T : Finset α} {a : α} (h : Graded r N Γ Z)
include h

theorem ge_inf (T : Finset α) : ball 0 ≲ T.inf Z := by simp [h.ge]

theorem step (l : n < N) (d : ∀ b ∈ T, r a b) : len (Γ (n + 1)) (Z a) + len (Γ n) (T.inf Z) ≤ len (Γ (n + 1)) (Z a ⊓ T.inf Z) := by
  rw [len_inf_eq _ _ _ (by within [h.le, h.ge, h.ge_inf])]
  linarith [h.mul l d]

theorem sum_le (d : (S : Set α).Pairwise r) (l : n + #S ≤ N) : ∑ a ∈ S, len (Γ (n + 1)) (Z a) ≤ len (Γ (n + #S)) (S.inf Z) := by
  induction S using Finset.cons_induction with
  | empty => simp [len_nonneg]
  | cons a S m ih =>
    rw [card_cons] at l
    rw [sum_cons, inf_cons, card_cons, ← add_assoc]
    grw [ih (d.mono (by simp)) (by omega), ← h.step (by omega) fun b k => d (by simp) (by simp [k]) (by grind)]
    grw [len_mono_left (h.mono (show n + 1 ≤ n + #S + 1 by omega)) _ ((h.le _).trans (h.ge _))]

theorem mul_le (d : ∀ b ∈ T, r a b) (l : n + k ≤ N) :
    k * len (Γ n) (Z a) ≤ len (Γ (n + k)) (T.inf Z) + k * len (Γ (n + k) ⊓ T.inf Z) (Z a) := by
  have := h.le; have := h.ge; have := h.ge_inf
  induction k with
  | zero => simp [len_nonneg]
  | succ k ih =>
    have s := h.step (n := n + k) (by omega) d
    rw [inf_comm, len_inf_eq ..] at s
    have u : len (Γ n) (Z a) ≤ len (Γ (n + k + 1)) (Z a) := len_mono_left (h.mono (by omega)) _
    have v : len (Γ (n + k) ⊓ T.inf Z) (Z a) ≤ len (Γ (n + k + 1) ⊓ T.inf Z) (Z a) := len_mono_left (inf_le_inf_right _ (h.mono (by omega))) _
    rw [← add_assoc]; push_cast
    linarith [ih (by omega), mul_le_mul_of_nonneg_left v k.cast_nonneg]

end Graded

namespace Line
variable (X : Line K α) (Θ : ℝ) (A : α → K.Sub Unit) (n : ℕ) (S T : Finset α)

def van : K.Mod Unit := S.inf fun a => modulo Θ (X.E a ⊔ A a)

def size : ℝ := len (lat (X.P n)) (X.van Θ A S) / X.ε

def extra : ℝ := len (lat (X.P n) ⊓ X.van Θ A S) (X.van Θ A T) / X.ε

theorem ball_le_van : ball Θ ≤ X.van Θ A S := Finset.le_inf fun _ _ => le_sup_left

theorem size_union [DecidableEq α] : X.size Θ A n (S ∪ T) = X.size Θ A n S + X.extra Θ A n S T := by
  rw [size, size, extra, ← add_div, ← len_inf_eq _ _ _ (by within [X.ball_le_van Θ A]), van, inf_union]; rfl

theorem extra_nonneg : 0 ≤ X.extra Θ A n S T := div_nonneg (len_nonneg ..) X.pos.le

variable {Θ A n S T} {Y Z : K.Mod Unit}

def jets (a : α) : K.Mod Unit := modulo 0 (X.E a)

theorem lies_jets (a) : Lies X.sites (X.jets a) := by unfold jets modulo; sites [X.on_E a]

theorem jets_mul (a) (o : Lies X.sitesᶜ Z) (w : ball 0 ≲ Z) : X.jets a * Z = Z ⊔ sub (X.E a) := by
  have := X.on_E a
  have : span Z = ⊤ := by simpa using w.span_le
  rw [jets, sup_mul_eq]; simp [this, twist_zero]

theorem len_jets (a) (l : 1 ≤ n) (o : Lies X.sitesᶜ Y) (o' : Lies X.sitesᶜ Z) (v : Y ≲ ball 0) (w : ball 0 ≲ Z) :
    len (sub (X.P n) ⊓ Y) (Z ⊔ sub (X.E a)) = X.ε * len Y Z := by
  have := X.on_E a; have := X.on_P n; have := X.lies_jets a
  have e : X.jets a = lat (X.P n) ⊔ sub (X.E a) :=
    le_antisymm (sup_le ((X.onto a).trans (by grw [X.mono l])) le_sup_right) (sup_le_sup_right (lat_le_ball _) _)
  have f : frk (X.jets a) = X.ε := by rw [jets, modulo, ← lat_top, lat_sup_sub]; simp [exc, X.rk_E]
  rw [← f, ← len_mul_right .., X.jets_mul a o' w, e, sup_mul_eq, lat_mul, len_sup_of_le]
  rw [sub_mul_eq]; exact le_sup_of_le_right (by simp)

theorem inf_sup_E {β : Type} (a) (s : Finset β) {Z : β → K.Mod Unit} (o : ∀ b, Lies X.sitesᶜ (Z b)) (w : ∀ b, ball 0 ≲ Z b) :
    (s.inf fun b => Z b ⊔ sub (X.E a)) = s.inf Z ⊔ sub (X.E a) := by
  have := X.lies_jets a
  rw [← X.jets_mul a (by sites) (by simp [w]), mul_eq_smul, smul_finsetInf]
  simp only [← mul_eq_smul, X.jets_mul a (o _) (w _)]
  simp [jets]

theorem keeps (a b Θ) {B} (l : n < X.N) (o : On X.sitesᶜ B) : sub (X.P n) ⊓ modulo Θ (X.E b ⊔ B) ≤ (X.eqn a).preimage (modulo Θ (X.E b ⊔ B)) := by
  rw [modulo_sup]; exact X.keeps' a b l (lies_modulo Θ o)

theorem unit {a b} (Θ) {B} (d : X.apart a b) (l : n < X.N) (o : On X.sitesᶜ B) :
    sub (X.P n) ⊓ (X.eqn a).preimage (modulo Θ (X.E b ⊔ B)) ≤ modulo Θ (X.E b ⊔ B) := by
  rw [modulo_sup]; exact X.unit' d l (lies_modulo Θ o)

theorem graded {β γ : Type} {Q : K.Sub Unit} (Θ) (s : Finset γ) (c : γ → α) (C : γ → K.Sub Unit) (t : Finset β) (B : α → β → K.Sub Unit)
    (q : On X.sitesᶜ Q) (o : ∀ k, On X.sitesᶜ (C k)) (o' : ∀ a b, On X.sitesᶜ (B a b)) :
    Graded X.apart X.N (fun n => lat (X.P n ⊓ Q) ⊓ s.inf fun k => modulo Θ (X.E (c k) ⊔ C k)) fun a => t.inf fun b => modulo Θ (X.E a ⊔ B a b) := by
  have g (a) : ball 0 ≲ t.inf fun b => modulo Θ (X.E a ⊔ B a b) := ball_within (Finset.le_inf fun _ _ => le_sup_left) _
  refine ⟨fun m n l => by grw [X.mono l], fun n => by within, g, fun {n a T} l d => len_le_of_map (X.eqn a) ?_ (fun x m => ?_) fun x m => ?_⟩
  · exact within_finsetInf_iff.2 fun b _ => .trans (by within) (g b)
  · simp only [lat, Hom.map_inf, Lin.Map.mem_preimage, Lin.Sub.mem_inf, mem_finsetInf] at m ⊢
    have e := X.degree a l m.1.1.1
    simp only [Hom.map_inf, Lin.Map.mem_preimage, Lin.Sub.mem_inf] at e
    exact ⟨⟨⟨⟨e.1, by simpa using X.acts a (lies_sub.2 q) m.1.1.2⟩, by simpa using X.acts a (lies_ball _ 0) m.1.2⟩,
      fun k h => Lin.Map.mem_preimage.1 (X.keeps a _ Θ l (o k) ⟨m.1.1.1, m.2 k h⟩)⟩,
      fun b _ => (show sub (X.E a) ≤ modulo Θ (X.E a ⊔ B a b) from le_sup_of_le_right (by simp)) e.2⟩
  · simp only [lat, Hom.map_inf, Lin.Map.mem_preimage, Lin.Sub.mem_inf, mem_finsetInf] at m ⊢
    exact fun b h k i => X.unit Θ (d b h) l (o' b k) ⟨m.1.1.1.1, Lin.Map.mem_preimage.2 (m.2 b h k i)⟩

theorem le_size {σ : ℝ} (z : 0 ≤ Θ) (o : ∀ a, On X.sitesᶜ (A a)) (r : ∀ a, rk (A a) = 1 - σ) (d : (S : Set α).Pairwise X.apart) (l : #S ≤ X.N) :
    #S * (Θ * σ) ≤ X.size Θ A #S S := by
  have := (X.graded (Q := ⊤) Θ ∅ id A {()} (fun a _ => A a) (by sites) o fun a _ => o a).sum_le (n := 0) d (by simpa)
  simp only [inf_top_eq, inf_empty, inf_singleton, zero_add] at this
  rw [size, le_div_iff₀ X.pos]
  refine le_trans (le_of_eq ?_) this
  rw [mul_assoc, ← nsmul_eq_mul, ← sum_const]
  refine sum_congr rfl fun a _ => ?_
  have := X.len_jets (Y := ball 0) (Z := modulo Θ (A a)) a le_rfl (by simp) (by unfold modulo; sites) .rfl (by unfold modulo; within)
  have k := len_twist_eq_fibreRank (lat ⊤ ⊔ sub (A a)) z
  rw [lat_sup_sub, len_sup_of_le (by simp)] at k
  simp only [lat_top, Hom.map_sup, twist_ball, twist_sub, add_zero] at k
  rw [modulo, k] at this
  rw [lat, modulo, Hom.map_sup, sup_comm (sub _), ← sup_assoc, this]
  simp [exc, r]; ring

def length (n : ℕ) (Y : K.Mod Unit) (Z : α → K.Mod Unit) (S : Finset α) : ℝ := len (sub (X.P n) ⊓ Y) (S.inf fun a => Z a ⊔ sub (X.E a))

section
variable {Z Z' : α → K.Mod Unit} (o : ∀ a, Lies X.sitesᶜ (Z a)) (w : ∀ a, ball 0 ≲ Z a) (y : Lies X.sitesᶜ Y) (v : Y ≲ ball 0)
include w

theorem within_inf (S : Finset α) : ball 0 ≲ S.inf fun a => Z a ⊔ sub (X.E a) := within_finsetInf_iff.2 fun a _ => (w a).trans_le le_sup_left

include o y v

theorem sum_le_length (d : (T : Set α).Pairwise X.apart) (l : #T ≤ X.N) (s : T ⊆ S) : X.ε * ∑ a ∈ T, len Y (Z a) ≤ X.length #T Y Z S := by
  have i := X.within_inf w
  have g : Graded X.apart X.N (fun n => sub (X.P n) ⊓ Y) fun a => Z a ⊔ sub (X.E a) := by
    refine ⟨fun m n l => by grw [X.mono l], fun n => by within, fun a => by within, fun {n a T} l d => len_le_of_map (X.eqn a) (by within) (fun x m => ?_) fun x m => ?_⟩
    · have e := X.degree a l m.1
      simp only [Hom.map_inf, Lin.Map.mem_preimage, Lin.Sub.mem_inf] at e ⊢
      exact ⟨⟨e.1, by simpa using X.acts a y m.2⟩, le_sup_right (a := Z a) e.2⟩
    · simp only [Lin.Map.mem_preimage, Lin.Sub.mem_inf, mem_finsetInf] at m ⊢
      exact fun b h => X.unit' (d b h) l (o b) ⟨m.1.1, Lin.Map.mem_preimage.2 (m.2 b h)⟩
  have := g.sum_le (n := 0) d (by simpa)
  simp only [zero_add, X.len_jets _ le_rfl y (o _) v (w _), ← mul_sum] at this
  exact this.trans (len_mono_right _ (inf_mono s))

theorem length_add_le {Y'} (h : Y' ≤ Y) : X.length n Y' Z S + X.length n Y (Y' ⊔ Z ·) S ≤ X.length n Y Z S := by
  have _ := o; have _ := y
  have i := X.within_inf w
  unfold length
  rw [len_eq_of_le_left (inf_le_inf_left (sub (X.P n)) h) (S.inf fun a => Z a ⊔ sub (X.E a)), add_comm]
  exact add_le_add_left (len_mono_right _ (sup_le (Finset.le_inf fun _ _ => inf_le_of_right_le (le_sup_of_le_left le_sup_left))
    (inf_mono_fun fun _ _ => sup_le_sup_right le_sup_right _))) _

theorem length_le_add (l : 1 ≤ n) (o' : ∀ a, Lies X.sitesᶜ (Z' a)) (w' : ∀ a, ball 0 ≲ Z' a) :
    X.length n Y Z' S ≤ X.length n Y Z S + X.ε * ∑ a ∈ S, len (Y ⊓ Z a) (Z' a) := by
  have i := X.within_inf w; have i' := X.within_inf w'
  refine (len_mono_right _ (inf_le_right (a := S.inf fun a => Z a ⊔ sub (X.E a)))).trans ?_
  rw [len_inf_eq .., mul_sum]
  refine add_le_add_right ((len_finsetInf_le _ _ _ (by within)).trans (sum_le_sum fun a m => ?_)) _
  have := X.on_E a
  have e : Y ⊓ (Z a ⊔ sub (X.E a)) ≤ Y ⊓ Z a ⊔ sub (X.E a) := by
    have j := X.lies_jets a
    calc _ ≤ X.jets a * Y ⊓ X.jets a * Z a := inf_le_inf (by rw [jets, sup_mul_eq]; simp [twist_zero]) (X.jets_mul a (o a) (w a)).ge
      _ ≤ _ := by rw [← mul_inf_eq, jets, sup_mul_eq]; exact sup_le_sup (by simp [twist_zero]) (by simp)
  calc _ ≤ len (Y ⊓ Z a ⊔ sub (X.E a)) (Z' a ⊔ sub (X.E a)) := len_mono_left ((inf_le_inf inf_le_right (inf_le m)).trans e) _
    _ ≤ len (X.jets a * (Y ⊓ Z a)) (X.jets a * Z' a) := by
      rw [X.jets_mul a (o' a) (w' a), jets, sup_mul_eq, len_sup_of_le le_sup_right, len_sup_of_le (le_sup_of_le_right (by simp))]; simp [twist_zero]
    _ = _ := by
      have j := X.lies_jets a
      rw [len_mul_right .., jets, modulo, ← lat_top, lat_sup_sub]; simp [exc, X.rk_E]

end
end Line
end RankTwoForms.Integers.Dense
