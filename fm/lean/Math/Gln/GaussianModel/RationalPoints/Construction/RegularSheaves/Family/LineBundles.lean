import Gln.GaussianModel.RationalPoints.Construction.RegularSheaves.Family.DirectSums
import Gln.GaussianModel.RationalPoints.Construction.GradedFibre.Links

noncomputable section
namespace GaussianFoundations.Points.Construction.Fam
open Finset Filter Lin.Sub Function
variable {k : Type} [Field k] [Ground k] [Uncountable k] {ι κ μ J : Type} [Finite ι] [Finite κ] [Finite μ] [Finite J] {L : Lin} [World L]
  [Module k L.M] [Scalars k L] {A B ℓ : (Fam (J → M k) L).Sub ι} {P : (Fam (J → M k) L).Sub ι → Prop} {d : (J → ℤ) → ℝ}
  {W : ℕ → (Fam (J → M k) L).Sub ι} {n : ℕ} {r : ℝ} {G : ℕ → (J → ℤ) → ℝ}

variable (P ℓ d) in
structure Beside : Prop where
  lat : Flag.IsLat P
  plain : Plain k J L ℓ
  ch (t v) : IntForm.ch d t v = 0
  out {A B : (Fam (J → M k) L).Sub ι} : P A → P B → A ≤ B → rk (A ⊔ B ⊓ ℓ) = (rk A + rk B) / 2 ∧
    ∀ t, Fam.deg t (A ⊔ B ⊓ ℓ) = (Fam.deg t A + Fam.deg t B + (rk B - rk A) * d t) / 2

theorem IsTower.mono (w : IsTower W n r G) {i j} (l : i ≤ j) (u : j ≤ n) : W i ≤ W j := by
  induction j, l using Nat.le_induction with
  | base => rfl
  | succ j _ h => exact (h (by omega)).trans (w.le u)

namespace Beside
variable (h : Beside ℓ P d)
include h

theorem finsetSup_inf {σ : Type} (s : Finset σ) {A : σ → _} (p : ∀ i ∈ s, P (A i)) : s.sup A ⊓ ℓ = s.sup fun i => A i ⊓ ℓ := by
  have r {A} (p : P A) : rk (A ⊓ ℓ) = rk A / 2 := by simpa using (h.out h.lat.bot p bot_le).1
  induction s using cons_induction with
  | empty => simp
  | cons i s m ih =>
    rw [forall_mem_cons] at p
    have q := sup_induction h.lat.bot (fun _ a _ => h.lat.sup a) p.2
    rw [sup_cons, sup_cons, ← ih p.2]
    refine (eq_of_le_of_rk_le (sup_le (inf_le_inf_right _ le_sup_left) (inf_le_inf_right _ le_sup_right)) ?_).symm
    have := rk_sup_add_inf (A i ⊓ ℓ) (s.sup A ⊓ ℓ)
    rw [← inf_inf_distrib_right] at this
    linarith [r p.1, r q, r (h.lat.sup p.1 q), r (h.lat.inf p.1 q), rk_sup_add_inf (A i) (s.sup A)]

theorem chernForm_add_add_sub (g : (J → ℤ) → ℝ) (t v) : IntForm.ch (g + d) t v + IntForm.ch (g - d) t v = 2 * IntForm.ch g t v := by
  have := h.ch t v
  simp only [IntForm.ch, Pi.add_apply, Pi.sub_apply] at this ⊢; linarith

variable (w : IsTower W n r G) (p : ∀ j, P (W j))
include w p

theorem inner : IsTower (fun m => W (m / 2) ⊔ W ((m + 1) / 2) ⊓ ℓ) (2 * n) (r / 2) fun m => if m % 2 = 0 then G (m / 2) + d else G (m / 2) - d := by
  have o {m} (u : m ≤ 2 * n) := h.out (p (m / 2)) (p ((m + 1) / 2)) (w.mono (by omega) (by omega))
  have c (m : ℕ) : (m + 1 + 1) / 2 = m / 2 + 1 ∧ (m + 1) / 2 = if m % 2 = 0 then m / 2 else m / 2 + 1 := by split <;> omega
  refine ⟨fun _ => by have := w.plain; have := h.plain; in_class, by simp [w.bot], by simp [w.top],
    fun u => sup_le_sup (w.mono (by omega) (by omega)) (inf_le_inf_right _ (w.mono (by omega) (by omega))), fun {m} u => ?_, fun {m} u t => ?_, fun t v => ?_⟩
  · rw [(o u).1, (o u.le).1, (c m).1, w.rk_eq (by omega)]; ring
  · rw [(o u).2, (o u.le).2, (c m).1, (c m).2]
    split <;> rw [w.rk_eq (by omega), w.deg_eq (by omega)] <;> simp <;> ring
  · refine Eq.trans ?_ (mul_eq_zero_of_right 2 (w.ch t v)); clear o w
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Nat.mul_succ, sum_range_succ, sum_range_succ, sum_range_succ, ih]
      simp [show (2 * n + 1) / 2 = n by omega, add_assoc, h.chernForm_add_add_sub, mul_add]

theorem outer : IsTower (fun m => W (m - n) ⊔ W (min m n) ⊓ ℓ) (n + n) (r / 2) fun m => if m < n then G m + d else G (m - n) - d := by
  have o {m} (u : m ≤ n + n) := h.out (p (m - n)) (p (min m n)) (w.mono (by omega) (by omega))
  have c (m : ℕ) : (m + 1 - n = if m < n then m - n else m - n + 1) ∧ (min (m + 1) n = if m < n then m + 1 else n) ∧ min m n = if m < n then m else n := by
    split <;> omega
  refine ⟨fun _ => by have := w.plain; have := h.plain; in_class, by simp [w.bot], by simp [w.top],
    fun u => sup_le_sup (w.mono (by omega) (by omega)) (inf_le_inf_right _ (w.mono (by omega) (by omega))), fun {m} u => ?_, fun {m} u t => ?_, fun t v => ?_⟩
  · rw [(o u).1, (o u.le).1, (c m).1, (c m).2.1, (c m).2.2]; split <;> rw [w.rk_eq (by omega)] <;> ring
  · rw [(o u).2, (o u.le).2, (c m).1, (c m).2.1, (c m).2.2]
    split <;> rw [w.rk_eq (by omega), w.deg_eq (by omega)] <;> simp <;> ring
  · rw [← mul_zero 2, ← w.ch t v, sum_range_add, ← sum_add_distrib, mul_sum]
    exact sum_congr rfl fun m u => by simp [mem_range.1 u, h.chernForm_add_add_sub]

end Beside

theorem beside_right (e : κ × μ ≃ ι) (two : Nat.card μ = 2) {Λ : (Fam (J → M k) L).Sub μ} (p : Plain k J L Λ) (r : rk Λ = 1)
    (ch : ∀ t v, IntForm.ch (Fam.deg · Λ) t v = 0) :
    Beside ((Λ.right κ).reindex e) (fun A => ∃ B, Plain k J L B ∧ (B.left μ).reindex e = A) (Fam.deg · Λ) := by
  have sup (A B : (Fam (J → M k) L).Sub (κ × μ)) : (A ⊔ B).reindex e = A.reindex e ⊔ B.reindex e := by simp only [reindex_eq_map, Lin.Sub.map_sup]
  refine ⟨⟨⟨⊥, Class.bot _, by simp [reindex_eq_map]⟩, ⟨⊤, Class.top _, by ext; simp⟩, ?_, ?_⟩, by in_class, ch, ?_⟩ <;> rintro _ _ ⟨A, a, rfl⟩ ⟨B, b, rfl⟩
  · exact ⟨A ⊓ B, by in_class, by ext; simp [forall_and]⟩
  · exact ⟨A ⊔ B, by in_class, by rw [left_sup, sup]⟩
  intro l
  obtain ⟨m⟩ : Nonempty μ := (Nat.card_pos_iff.1 (by omega)).1
  replace l : A ≤ B := fun x h => by simpa using mem_left.1 (mem_reindex.1 (@l (fun i => x (e.symm i).1) (by simp [h]))) m
  rw [show (B.left μ).reindex e ⊓ (Λ.right κ).reindex e = (B.tens Λ).reindex e from rfl, ← sup]
  simp only [rk_reindex, deg_reindex, rk_left, two]
  refine ⟨?_, fun t => ?_⟩
  · have r {E : (Fam (J → M k) L).Sub κ} (o : Plain k J L E) : rk (E.tens Λ) = rk E := eventually_const (f := general (J → M k)).1 <| by
      filter_upwards [Plain.on o, fibre_rk (E.tens Λ), fibre_rk E, fibre_rk Λ, fibre_tens E Λ] with p o a b c i
      rw [← a, ← b, i, rk_tens (On.indep_compl o (by simpa using on_univ _)), c, r, mul_one]
    have := rk_sup_add_inf (A.left μ) (B.tens Λ)
    rw [show A.left μ ⊓ B.tens Λ = A.tens Λ by rw [tens, ← inf_assoc, (inf_eq_left (a := A.left μ)).2 (left_mono l)]; rfl, r a, r b, rk_left, two] at this
    push_cast at this ⊢; linarith
  · have d {E : (Fam (J → M k) L).Sub κ} (o : Plain k J L E) : Fam.deg t (E.left μ) = 2 * Fam.deg t E := by
      simpa [two, tens] using deg_tens (Y := (⊤ : (Fam (J → M k) L).Sub μ)) (Class.bot _) o.1 bot_le (Class.bot _) (o.2 t) (Class.top _)
    rw [deg_tens a.1 b.1 l (a.2 t) (b.2 t) (p.2 t), d a, d b, r, two]; ring

variable {R : ℕ}

def splitBit (i : Fin R) : ({j // j ≠ i} → Bool) × Bool × Unit ≃ (Fin R → Bool) × (Fin R → Unit) where
  toFun p := (fun j => if h : j = i then p.2.1 else p.1 ⟨j, h⟩, fun _ => ())
  invFun p := (fun j => p.1 j, p.1 i, ())
  left_inv p := by ext j <;> simp; exact fun h => (j.2 h).elim
  right_inv p := by ext j; simp +contextual

theorem isLine_word (τ : Fin R → Fin R) {Λ : Fin R → (Fam (J → M k) L).Sub (Bool × Unit)} (p : ∀ i, Plain k J L (Λ i)) (one : ∀ i, rk (Λ i) = 1)
    (ch : ∀ i t v, IntForm.ch (Fam.deg · (Λ i)) t v = 0) (r : Finset (Fin R)) :
    IsLine (rᶜ.sup fun j => (insert j r).inf fun i => Recording.spread (.refl _) i (τ i) (Λ i)) (r.inf fun i => Recording.spread (.refl _) i (τ i) (Λ i))
      fun t => ∑ i, (if i ∈ r then 1 else -1) * Fam.deg t (Λ i) := by
  set ℓ := fun i => Recording.spread (.refl _) i (τ i) (Λ i)
  let P (i) (A : (Fam (J → M k) L).Sub _) := ∃ B, Plain k J L B ∧ (B.left _).reindex (splitBit (R := R) i) = A
  have b i : Beside (ℓ i) (P i) (Fam.deg · (Λ i)) := by
    convert beside_right (splitBit i) (by simp) (p i) (one i) (ch i)
    ext x; simp only [ℓ, Recording.mem_spread, mem_reindex, mem_right]
    refine ⟨fun h u => ?_, fun h u v => ?_⟩
    · convert h (splitBit i (u, default)).1 default using 3; ext j; by_cases e : j = i <;> simp [splitBit, e]
    · convert h (u ·) using 3; ext j; by_cases e : j = i <;> simp [splitBit, e]
  have off {i j} (n : j ≠ i) : P i (ℓ j) := by
    refine ⟨inter fun u => (Λ j).comap (.pull fun p => update u ⟨j, n⟩ p.1), by have := p j; in_class, ?_⟩
    ext x; simp only [ℓ, Recording.mem_spread, mem_reindex, mem_left, Lin.Sub.mem_inter, Lin.Sub.mem_comap, Mat.pull_app]
    refine ⟨fun h u v => ?_, fun h m u => ?_⟩
    · convert h (u i, ()) (u ·) using 3; ext m; by_cases e : m = i <;> simp [splitBit, e, update_apply, n.symm]
    · convert h (splitBit i (u, m)).1 default using 3; ext m; by_cases e : m = i <;> simp [splitBit, e, update_apply, n.symm]
  suffices ∀ s : Finset (Fin R), ∃ W n G, IsTower W n (2 ^ R / 2 ^ #s) G ∧ (∀ i ∉ s, ∀ j, P i (W j)) ∧ ∃ j < n,
      (W j = (s \ r).sup fun i => ℓ i ⊓ (s ∩ r).inf ℓ) ∧ W (j + 1) = (s ∩ r).inf ℓ ∧ G j = fun t => ∑ i ∈ s, (if i ∈ r then 1 else -1) * Fam.deg t (Λ i) by
    obtain ⟨W, n, G, w, -, h⟩ := this univ
    exact ⟨W, n, G, by simpa using w, by simpa only [univ_inter, inf_insert, compl_eq_univ_sdiff] using h⟩
  intro s
  induction s using Finset.induction with
  | empty =>
    exact ⟨fun j => if j = 0 then ⊥ else ⊤, 1, 0, ⟨fun _ => by split <;> in_class, rfl, rfl, by simp, by simp, by simp, by simp [IntForm.ch]⟩,
      fun i _ j => by dsimp only; split; exacts [(b i).lat.bot, (b i).lat.top], 0, by simp; rfl⟩
  | insert i s m ih =>
    obtain ⟨W, n, G, w, f, j, l, e', e, g⟩ := ih
    have free {u v} (a) (h : a ∉ insert i s) : P a (W u ⊔ W v ⊓ ℓ i) :=
      have f := f a (by simp_all)
      (b a).lat.sup (f u) ((b a).lat.inf (f v) (off (by rintro rfl; simp at h)))
    rw [card_insert_of_notMem m, pow_succ, ← div_div]
    by_cases h : i ∈ r
    · refine ⟨_, _, _, (b i).outer w (f i m), fun a h _ => free a h, j, by omega, ?_, ?_, by ext; simp [l, g, h, m, add_comm]⟩
      · have o {a} (h : a ∈ s) : P i (ℓ a) := off fun e => m (e ▸ h)
        rw [Nat.sub_eq_zero_of_le l.le, w.bot, bot_sup_eq, min_eq_left l.le, e', (b i).finsetSup_inf _ fun a h =>
          (b i).lat.inf (o (Finset.mem_sdiff.1 h).1) (inf_induction (b i).lat.top (fun _ a _ => (b i).lat.inf a) fun _ h => o (Finset.mem_inter.1 h).1),
          insert_sdiff_of_mem _ h, insert_inter_of_mem h, inf_insert]
        simp only [inf_assoc, inf_comm (ℓ i)]
      · rw [Nat.sub_eq_zero_of_le l, w.bot, bot_sup_eq, min_eq_left l, e, insert_inter_of_mem h, inf_insert, inf_comm]
    · have a : (2 * j + 1) / 2 = j ∧ (2 * j + 1 + 1) / 2 = j + 1 ∧ (2 * j + 1 + 1 + 1) / 2 = j + 1 := by omega
      refine ⟨_, _, _, (b i).inner w (f i m), fun a h _ => free a h, 2 * j + 1, by omega, ?_, by simp only [a, sup_inf_self, e, insert_inter_of_notMem h],
        by ext; simp [a, g, h, m]; ring⟩
      rw [a.1, a.2.1, e, e', insert_sdiff_of_notMem _ h, insert_inter_of_notMem h, sup_insert, sup_comm, inf_comm]

end GaussianFoundations.Points.Construction.Fam
