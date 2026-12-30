import Gln.GaussianModel.FormsAsCovers.SheafTests.ThetaVanishing

namespace FormsAsCovers.Tests
open Finset
open MvPolynomial (X)

theorem exists_geom_sub {R : Type*} [CommRing R] (a b c : R) (k : ℕ) :
    ∃ h, geom k a b - geom k a c = (b - c) * h ∧ geom k a b - geom k b c = (a - c) * h := by
  induction k with
  | zero => exact ⟨0, by simp⟩
  | succ k ih =>
    obtain ⟨h, e, e'⟩ := ih
    refine ⟨geom k a b + c * h, ?_, ?_⟩
    · rw [geom_succ', geom_succ']; linear_combination c * e
    · rw [geom_succ, geom_succ']; linear_combination c * e'

namespace Space
variable {P : Type} {V : Type*} [AddCommGroup V] [Module (Poly P) V] {Y : Space P} {A : Set P} {S z u v ξ α β : P → ℝ} {rel : (P → ℝ) → V}
  {W : Submodule ℝ (P → ℝ)} {ζ ζ' : Poly P} {k : ℕ}

variable (Y A z) in
def small : Submodule ℝ (P → ℝ) where
  carrier := {u | u ∈ Y.Div ∧ ∃ c, 0 ≤ c ∧ ∀ p ∈ A, |u p| ≤ c * z p}
  zero_mem' := ⟨zero_mem _, 0, by simp⟩
  add_mem' := fun ⟨d, c, n, l⟩ ⟨d', c', n', l'⟩ => ⟨add_mem d d', c + c', by positivity, fun p m => (abs_add_le ..).trans (by linarith [l p m, l' p m])⟩
  smul_mem' := fun a _ ⟨d, c, n, l⟩ => ⟨Y.Div.smul_mem a d, |a| * c, by positivity, fun p m => by
    simpa [mul_assoc] using mul_le_mul_of_nonneg_left (l p m) (abs_nonneg a)⟩

theorem small_of_le {w} (h : u ∈ Y.small A z) (k : v ∈ Y.small A z) (d : w ∈ Y.Div) (l : ∀ p ∈ A, |w p| ≤ |u p| + |v p|) : w ∈ Y.small A z :=
  let ⟨_, c, _, a⟩ := h; let ⟨_, c', _, b⟩ := k; ⟨d, c + c', by positivity, fun p m => by linarith [l p m, a p m, b p m]⟩

theorem small_self (d : z ∈ Y.Div) (n : 0 ≤ z) : z ∈ Y.small A z := ⟨d, 1, zero_le_one, fun p _ => by simp [abs_of_nonneg (n p)]⟩

theorem exists_mem_small_univ_eqOn (m : u ∈ Y.small A z) (d : z ∈ Y.Div) (n : 0 ≤ z) : ∃ v ∈ Y.small .univ z, ∀ p ∈ A, v p = u p := by
  obtain ⟨_, c, hc, l⟩ := m
  refine ⟨-(c • z) ⊔ u ⊓ c • z, ⟨by divisor, c, hc, fun p _ => ?_⟩, fun p s => ?_⟩
  · simp [abs_le, mul_nonneg hc (n p)]
  · simp [abs_le.1 (l p s)]

theorem div_of_near (d : ξ ∈ Y.Div) (a : α - ξ ∈ Y.small A z) : α ∈ Y.Div := by simpa using add_mem a.1 d

theorem near_sup (d : ξ ∈ Y.Div) (a : α - ξ ∈ Y.small A z) (b : β - ξ ∈ Y.small A z) : α ⊔ β - ξ ∈ Y.small A z ∧ α ⊓ β - ξ ∈ Y.small A z := by
  have := div_of_near d a; have := div_of_near d b
  constructor <;> exact small_of_le a b (by divisor) fun p _ => by rcases le_total (α p) (β p) with l | l <;> simp [l]

variable (Y) in
structure IsRel (S : P → ℝ) (W : Submodule ℝ (P → ℝ)) (rel : (P → ℝ) → V) : Prop where
  add {u v : P → ℝ} : u ∈ W → v ∈ W → rel (u + v) = rel u + rel v
  swap {u v : P → ℝ} : u ∈ W → v ∈ W → (X u : Poly P) • rel v = (X v : Poly P) • rel u
  null {u : P → ℝ} {ζ : Poly P} : u ∈ W → ζ ∈ Y.null (S ⊓ |u|) → ζ • rel u = 0

noncomputable def gap (rel : (P → ℝ) → V) (k : ℕ) (α β : P → ℝ) : V := geom k (-X α : Poly P) (-X β) • rel (α - β)

namespace IsRel
section
variable (h : Y.IsRel S W rel)
include h

theorem sub (a : u ∈ W) (b : v ∈ W) : rel (u - v) = rel u - rel v := by rw [eq_sub_iff_add_eq, ← h.add (sub_mem a b) b, sub_add_cancel]

theorem congr (a : u ∈ W) (b : v ∈ W) (e : ∀ p, 0 < S p → u p = v p) : rel u = rel v := by
  simpa [h.sub a b, sub_eq_zero] using h.null (ζ := 1) (sub_mem a b) (null_empty (by simp +contextual [e]))

theorem smul_congr (a : u ∈ W) (e : Y.toChow (S ⊓ |u|) ζ = Y.toChow _ ζ') : ζ • rel u = ζ' • rel u := by
  rw [← sub_eq_zero, ← sub_smul]; exact h.null a (toChow_eq.1 e)

end

theorem extend (h : Y.IsRel S (Y.small .univ z) rel) (d : z ∈ Y.Div) (n : 0 ≤ z) :
    ∃ rel', Y.IsRel S (Y.small {p | 0 < S p} z) rel' ∧ ∀ u ∈ Y.small .univ z, rel' u = rel u := by
  choose! f m e using fun u (m : u ∈ Y.small {p | 0 < S p} z) => exists_mem_small_univ_eqOn m d n
  have null {u ζ} (a : u ∈ Y.small {p | 0 < S p} z) (n : ζ ∈ Y.null (S ⊓ |u|)) : ζ • rel (f u) = 0 :=
    h.null (m _ a) (null_mono n fun p s => by simp [e u a p (lt_min_iff.1 s).1])
  have x {u v} (a : u ∈ Y.small {p | 0 < S p} z) (b : v ∈ Y.small {p | 0 < S p} z) : (X (f u) : Poly P) • rel (f v) = (X u : Poly P) • rel (f v) :=
    h.smul_congr (m _ b) (cls_congr (fun p s => e u a p (lt_min_iff.1 s).1) (m u a).1 a.1)
  refine ⟨fun u => rel (f u), ⟨fun a b => ?_, fun a b => ?_, null⟩, fun u a => ?_⟩
  · rw [← h.add (m _ a) (m _ b)]
    exact h.congr (m _ (add_mem a b)) (add_mem (m _ a) (m _ b)) fun p s => by simp [e _ a p s, e _ b p s, e _ (add_mem a b) p s]
  · rw [← x a b, ← x b a, h.swap (m _ a) (m _ b)]
  · have b : u ∈ Y.small {p | 0 < S p} z := ⟨a.1, a.2.imp fun _ l => ⟨l.1, fun p _ => l.2 p trivial⟩⟩
    exact h.congr (m u b) a (e u b)

variable (h : Y.IsRel S (Y.small {p | 0 < S p} z) rel)
include h

section
variable (d : ξ ∈ Y.Div) (a : α - ξ ∈ Y.small {p | 0 < S p} z) (b : β - ξ ∈ Y.small {p | 0 < S p} z)
include d a b

theorem gap_eq : gap rel k α β = gap rel k α ξ - gap rel k β ξ := by
  obtain ⟨g, e, e'⟩ := exists_geom_sub (-X α : Poly P) (-X β) (-X ξ) k
  have s := h.swap a b
  rw [h.smul_congr (ζ' := X α - X ξ) b (by simp [cls_sub (div_of_near d a) d]),
    h.smul_congr (ζ' := X β - X ξ) a (by simp [cls_sub (div_of_near d b) d])] at s
  rw [gap, ← sub_sub_sub_cancel_right α β ξ, h.sub a b, gap, gap]
  linear_combination (norm := module) e • rel (α - ξ) - e' • rel (β - ξ) + g • s

theorem gap_congr (e : ∀ p, 0 < S p → α p = β p) : gap rel k α ξ = gap rel k β ξ := by
  rw [← sub_eq_zero, ← h.gap_eq d a b, gap, ← sub_sub_sub_cancel_right α β ξ, h.sub a b, h.congr a b (by simpa), sub_self, smul_zero]

theorem gap_modular : gap rel k (α ⊔ β) ξ - gap rel k β ξ = gap rel k α ξ - gap rel k (α ⊓ β) ξ := by
  obtain ⟨s, i⟩ := near_sup d a b
  have := div_of_near d a; have := div_of_near d b
  have l (p) (n : 0 < (S ⊓ |α - α ⊓ β|) p) : β p ≤ α p := le_of_not_ge fun l => by simp [l] at n
  rw [← h.gap_eq d s b, ← h.gap_eq d a i, gap, show α ⊔ β - β = α - α ⊓ β by linear_combination inf_add_sup α β]
  refine h.smul_congr (by simpa using sub_mem a i) ?_
  simp [cls_congr (Y := Y) (u := α ⊔ β) (v := α) fun p n => max_eq_left (l p n), cls_congr (Y := Y) (u := α ⊓ β) (v := β) fun p n => min_eq_right (l p n)]

end

theorem gap_self : gap rel k ξ ξ = 0 := by rw [gap, sub_self, ← sub_self 0, h.sub (zero_mem _) (zero_mem _)]; simp

variable (dz : z ∈ Y.Div) (nz : 0 ≤ z) (flat : X z ∈ Y.null S) (two : 2 ≤ k)
include dz nz flat two

theorem gap_step {a b : Fin k → P → ℝ} (d : ξ ∈ Y.Div) (n : α - ξ ∈ Y.small {p | 0 < S p} z) (ha : Y.IsMin S univ a α) (hb : Y.IsMin S univ b β)
    {j} (e : b j = a j + z) (e' : ∀ i ≠ j, b i = a i) :
    β - ξ ∈ Y.small {p | 0 < S p} z ∧ gap rel k β ξ = gap rel k α ξ + (-X ξ : Poly P) ^ (k - 1) • rel z := by
  obtain ⟨ρ, r, eα, -⟩ := ha.drop (mem_univ j) (card_pos.1 (by simp; omega))
  have eβ (p) (s : 0 < S p) : β p = min (a j p + z p) (ρ p) := by
    obtain ⟨i, m, x⟩ := r.eq p s
    obtain ⟨i', -, x'⟩ := hb.eq p s
    refine le_antisymm (le_min (by simpa [e] using hb.le p s j) (by simpa [e' i (ne_of_mem_erase m), x] using hb.le p s i)) ?_
    obtain rfl | ne := eq_or_ne i' j
    · simp [← x', e]
    · simp [← x', e' _ ne, r.le p s i' (by simpa)]
  have mz := small_self (A := {p | 0 < S p}) dz nz
  have m := small_of_le mz mz (sub_mem hb.div ha.div) fun p s => by have : 0 ≤ z p := nz p; simp only [Pi.sub_apply, eα p s, eβ p s]; grind
  have n' : β - ξ ∈ Y.small {p | 0 < S p} z := by simpa using add_mem m n
  refine ⟨n', ?_⟩
  have e₁ : gap rel k β α = (-X β : Poly P) ^ (k - 1) • rel (β - α) := h.smul_congr m <| by
    have : Y.cls (S ⊓ |β - α|) α = 0 := (cls_congr (fun p s => by
      obtain ⟨s, t⟩ := lt_min_iff.1 s
      have : 0 ≤ z p := nz p
      simp only [Pi.abs_apply, Pi.sub_apply, eα p s, eβ p s] at t ⊢; grind) ha.div (ha.memDivisors₃ j)).trans (cls_eq_zero.2 (null_inf (ha.null j (mem_univ j))))
    obtain ⟨k, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
    simp [this, geom_succ']
  have e₂ : (-X β : Poly P) ^ (k - 1) • rel (z - (β - α)) = 0 := h.null (sub_mem mz m) <| by
    have : Y.cls (S ⊓ |z - (β - α)|) β = Y.cls _ ρ := cls_congr (fun p s => by
      obtain ⟨s, t⟩ := lt_min_iff.1 s
      have : 0 ≤ z p := nz p
      simp only [Pi.abs_apply, Pi.sub_apply, eα p s, eβ p s] at t ⊢; grind) hb.div r.div
    rw [neg_pow]
    exact Ideal.mul_mem_left _ _ (by simpa [mem_null, this] using null_inf (F := |z - (β - α)|) (r.pow (k := k - 1) (by simp)))
  have e₃ : (X β - X ξ : Poly P) • rel z = 0 := by
    rw [h.smul_congr (ζ' := X (β - ξ)) mz (by simp [cls_sub hb.div d]), h.swap n' mz, h.null n' (null_inf flat)]
  obtain ⟨g, hg⟩ := sub_dvd_pow_sub_pow (-X β : Poly P) (-X ξ) (k - 1)
  rw [h.gap_eq d n' n] at e₁
  rw [h.sub mz m] at e₂
  linear_combination (norm := module) e₁ - e₂ + hg • rel z - g • e₃

theorem gap_smith {a : Fin k → P → ℝ} (ha : Y.IsMin S univ a ξ) {c : Fin k → ℕ} (hb : Y.IsMin S univ (fun i => a i + (c i : ℝ) • z) β) :
    β - ξ ∈ Y.small {p | 0 < S p} z ∧ gap rel k β ξ = (∑ i, c i) • (-X ξ : Poly P) ^ (k - 1) • rel z := by
  induction e : ∑ i, c i generalizing c β with
  | zero =>
    simp only [sum_eq_zero_iff, mem_univ, forall_const] at e
    simp only [e, Nat.cast_zero, zero_smul, add_zero] at hb
    have x (p) (s : 0 < S p) : β p = ξ p :=
      let ⟨i, m, e⟩ := ha.eq p s; let ⟨j, m', e'⟩ := hb.eq p s; le_antisymm (e ▸ hb.le p s i m) (e' ▸ ha.le p s j m')
    have n : β - ξ ∈ Y.small {p | 0 < S p} z := ⟨sub_mem hb.div ha.div, 0, le_rfl, fun p s => by simp [x p s]⟩
    exact ⟨n, by rw [h.gap_congr ha.div n (by simp) x, h.gap_self, zero_smul]⟩
  | succ n ih =>
    obtain ⟨j, -, p⟩ := exists_ne_zero_of_sum_ne_zero (e.trans_ne n.succ_ne_zero)
    obtain ⟨c, rfl⟩ : ∃ c', c = c' + Pi.single j 1 := ⟨c - Pi.single j 1, by ext i; simp only [Pi.add_apply, Pi.sub_apply, Pi.single_apply]; grind⟩
    have d (i) : a i + (c i : ℝ) • z ∈ Y.Div := by have := ha.memDivisors₃ i; divisor
    obtain ⟨α, dα, l⟩ := exists_min d ⟨j, mem_univ j⟩
    have m : Y.IsMin S univ (fun i => a i + (c i : ℝ) • z) α := ⟨dα, d, fun i m => by
      rw [← cls_eq_zero, cls_add (ha.memDivisors₃ i), cls_smul _ dz, cls_eq_zero.2 flat, cls_eq_zero.2 (ha.null i m)]; simp, fun p _ => (l p).1, fun p _ => (l p).2⟩
    obtain ⟨s, g⟩ := ih m (by simpa [sum_add_distrib] using e)
    rw [succ_nsmul, ← g]
    exact h.gap_step dz nz flat two ha.div s m hb (j := j) (by simp [add_smul, add_assoc]) (by simp +contextual)

theorem mangoldt {ι : Type*} [SemilatticeSup ι] [OrderTop ι] [Fintype ι] [LocallyFiniteOrderTop ι] {r : ι → P → ℝ} {ν : ι → ℤ}
    (sup : ∀ p, 0 < S p → ∀ x y, r (x ⊔ y) p = min (r x p) (r y p))
    (smith : ∀ x, ∃ (a : Fin k → P → ℝ) (c : Fin k → ℕ), ∑ y ∈ Ici x, ν y = ∑ i, c i ∧
      Y.IsMin S univ a (r ⊤) ∧ Y.IsMin S univ (fun i => a i + (c i : ℝ) • z) (r x))
    {x : ι} (dβ : β ∈ Y.Div) (next : ∀ p, 0 < S p → IsGreatest ((r · p) '' .Ioi x) (β p)) :
    r x - β ∈ Y.small {p | 0 < S p} z ∧ gap rel k (r x) β = ν x • (-X (r ⊤) : Poly P) ^ (k - 1) • rel z := by
  classical
  have d : r ⊤ ∈ Y.Div := let ⟨_, _, _, a, _⟩ := smith x; a.div
  have key (x) : r x - r ⊤ ∈ Y.small {p | 0 < S p} z ∧ gap rel k (r x) (r ⊤) = ∑ y ∈ Ici x, ν y • (-X (r ⊤) : Poly P) ^ (k - 1) • rel z := by
    obtain ⟨a, c, e, m, m'⟩ := smith x
    rw [← sum_smul, e, natCast_zsmul]; exact h.gap_smith dz nz flat two m m'
  let m (U : Finset ι) := (insert ⊤ U).sup' (by simp) r
  have near (U) : m U - r ⊤ ∈ Y.small {p | 0 < S p} z :=
    sup'_induction (p := (· - r ⊤ ∈ Y.small _ z)) _ _ (fun _ a _ b => (near_sup d a b).1) fun x _ => (key x).1
  have anti {p} (s : 0 < S p) {x y} (l : x ≤ y) : r y p ≤ r x p := by simpa [l] using sup p s x y
  have le {U p t} : m U p ≤ t ↔ r ⊤ p ≤ t ∧ ∀ y ∈ U, r y p ≤ t := by simp [m]
  have upper (U : Finset ι) (u : IsUpperSet (U : Set ι)) : gap rel k (m U) (r ⊤) = ∑ y ∈ U, gap rel k (r y) (m (Ioi y)) := by
    induction U using eraseInduction with | H U ih =>
    obtain rfl | ne := U.eq_empty_or_nonempty
    · simpa [m] using h.gap_self
    obtain ⟨x, mx, min⟩ := U.exists_minimal ne
    have e : m U = r x ⊔ m (U.erase x) := by
      ext p; exact eq_of_forall_ge_iff fun t => by simp only [Pi.sup_apply, sup_le_iff, le]; grind
    have e' : gap rel k (r x ⊓ m (U.erase x)) (r ⊤) = gap rel k (m (Ioi x)) (r ⊤) :=
      h.gap_congr d (near_sup d (key x).1 (near _)).2 (near _) fun p s => eq_of_forall_ge_iff fun t => by
        simp only [Pi.inf_apply, min_le_iff, le, mem_Ioi, mem_erase]
        refine ⟨?_, fun l => or_iff_not_imp_left.2 fun n => ⟨l.1, fun y m => ?_⟩⟩
        · rintro (l | l)
          exacts [⟨(anti s le_top).trans l, fun y m => (anti s m.le).trans l⟩, ⟨l.1, fun y m => l.2 y ⟨m.ne', u m.le mx⟩⟩]
        · simpa [sup p s, n] using l.2 (x ⊔ y) (left_lt_sup.2 fun l => m.1 (l.antisymm (min m.2 l)))
    rw [← add_sum_erase _ _ mx, ← ih x mx (by simpa using u.erase fun y m l => l.antisymm (min m l)), h.gap_eq d (key x).1 (near _), ← e',
      ← h.gap_modular d (key x).1 (near _), e, sub_add_cancel]
  have main (x) : gap rel k (r x) (m (Ioi x)) = ν x • (-X (r ⊤) : Poly P) ^ (k - 1) • rel z := by
    induction x using WellFoundedGT.induction with | _ x ih =>
    have := upper (Ici x) (by simpa using isUpperSet_Ici x)
    rw [h.gap_congr d (near _) (key x).1 fun p s => (le.2 ⟨anti s le_top, fun y m => anti s (mem_Ici.1 m)⟩).antisymm ((le.1 le_rfl).2 x (by simp)),
      (key x).2, Ici_eq_cons_Ioi, sum_cons, sum_cons, sum_congr rfl fun y m => ih y (mem_Ioi.1 m)] at this
    exact (add_right_cancel this).symm
  have e (p) (s : 0 < S p) : m (Ioi x) p = β p := by
    obtain ⟨⟨y, l, e⟩, g⟩ := next p s
    exact (le.2 ⟨e ▸ anti s le_top, fun y m => g ⟨y, mem_Ioi.1 m, rfl⟩⟩).antisymm (e ▸ (le.1 le_rfl).2 y (mem_Ioi.2 l))
  have n := small_of_le (near (Ioi x)) (zero_mem _) (sub_mem dβ d) fun p s => by simp [e p s]
  refine ⟨by simpa using sub_mem (key x).1 n, ?_⟩
  rw [← main, h.gap_eq d (key x).1 n, h.gap_eq d (key x).1 (near _), h.gap_congr d (near _) n e]

end IsRel
end Space
end FormsAsCovers.Tests
