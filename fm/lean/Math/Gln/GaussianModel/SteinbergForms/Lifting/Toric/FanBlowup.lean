import Gln.GaussianModel.SteinbergForms.Lifting.Toric.MonomialIdeals
import Mathlib.Algebra.MonoidAlgebra.Basic

noncomputable section
namespace SteinbergForms.Lifting.Toric
open Finset Exp Filter Scheme
open scoped NNReal NNRat Pointwise

variable {n : ℕ} (S : Fin 2 → Finset (Fin n)) (q : ℕ)

def Good (e : Exp n) : Prop := ∀ k, ∀ i ∉ S k, e k i = 0

def Bad (e : Exp n) : Prop := ∃ k, ∃ i ∉ S k, 1 ≤ e k i

def Deep (φ f : Val n → ℝ) (e : Exp n) : Prop := Bad S e ∨ φ + f ≤ lin e ∨
  ∃ i m, e = m + term q i ∧ (∀ k, φ ≤ lin (m + term q k)) ∧ ∀ k ∈ (S 0 ∩ S 1).erase i, φ + f ≤ lin (m + term q k)

@[ext] structure Fan where
  P : Finset (Exp n)
  g : Class n
  gives : Gives P g
  cases : ∀ e ∈ P, Good S e ∨ Bad S e
  good : ∃ e ∈ P, Good S e

variable {S} {e m : Exp n}

theorem Good.add (h : Good S e) (k : Good S m) : Good S (e + m) := fun a i p => by simp [h a i p, k a i p]

theorem Bad.mono (h : Bad S e) (l : e ≤ m) : Bad S m := let ⟨k, i, p, o⟩ := h; ⟨k, i, p, o.trans (l k i)⟩

theorem term_eq (i : Fin n) : term q i = q • coord 0 i + coord 1 i := by
  funext k j; fin_cases k <;> by_cases j = i <;> simp [term, coord, *]

theorem deg_term (i : Fin n) : (term q i).deg = ![(q : ℚ≥0), 1] := by funext k; fin_cases k <;> simp [term, deg]

theorem lin_term (i : Fin n) (v) : lin (term q i) v = q * v.1 0 i + v.1 1 i := by rw [term_eq, map_add, map_nsmul]; simp

theorem bad_term [NeZero q] {i} (h : i ∉ S 0 ∩ S 1) : Bad S (term q i) :=
  (not_and_or.1 (mem_inter.not.1 h)).elim (⟨0, i, ·, by simpa [term] using NeZero.one_le⟩) (⟨1, i, ·, by simp [term]⟩)

theorem good_coord {k i} (h : i ∈ S k) : Good S (coord k i) := fun l j _ => by by_cases l = k <;> by_cases j = i <;> simp_all [coord]

namespace Fan

instance instAdd : Add (Fan S) where
  add F G := ⟨F.P + G.P, F.g + G.g, F.gives.add G.gives, forall_mem_image₂.2 fun a p b r =>
    (F.cases a p).elim (fun h => (G.cases b r).imp h.add (·.mono le_add_self)) fun h => .inr (h.mono le_self_add),
      let ⟨_, p, a⟩ := F.good; let ⟨_, r, b⟩ := G.good; ⟨_, add_mem_add p r, a.add b⟩⟩

@[simp] theorem add_g (F G : Fan S) : (F + G).g = F.g + G.g := rfl

instance : AddCommSemigroup (Fan S) where
  add_assoc _ _ _ := Fan.ext (add_assoc ..) (add_assoc ..)
  add_comm _ _ := Fan.ext (add_comm ..) (add_comm ..)

@[simps] def single (h : Good S e) : Fan S := ⟨_, _, gives_single e, by simp [h], by simpa⟩

instance instInhabited : Inhabited (Fan S) := ⟨single (e := 0) fun _ _ _ => rfl⟩

def union (F G : Fan S) (h : F.g.1 = G.g.1) : Fan S :=
  ⟨_, _, F.gives.union G.gives h, forall_mem_union.2 ⟨F.cases, G.cases⟩, F.good.imp fun _ => .imp_left (mem_union_left _)⟩

@[simps] def hodge {k i} (h : i ∈ S k) : Fan S := ⟨_, _, gives_coord k,
  forall_mem_image.2 fun j _ => (em _).imp good_coord (⟨k, j, ·, by simp [coord]⟩), _, by simp, good_coord h⟩

def terms [NeZero q] {i} (h : i ∈ S 0 ∩ S 1) : Fan S :=
  have good {i} (h : i ∈ S 0 ∩ S 1) : Good S (term q i) := fun k j p => by
    simp [term_eq, good_coord (mem_inter.1 h).1 k j p, good_coord (mem_inter.1 h).2 k j p]
  have ne : (univ.image (term (n := n) q)).Nonempty := .image ⟨i, mem_univ _⟩ _
  ⟨_, (signed ![(q : ℚ≥0), 1], fun v => inf' _ ne (lin · v)),
    ⟨⟨fun m v => inf'_le (lin · v) m, fun v => exists_mem_eq_inf' ne (lin · v)⟩, by simp [deg_term]⟩,
    forall_mem_image.2 fun _ _ => (em _).imp good (bad_term q), _, by simp, good h⟩

variable (S) in
def fine : Filter (Fan S) where
  sets := {s | ∃ F, ∀ G, F + G ∈ s}
  univ_sets := by simp
  sets_of_superset h l := h.imp fun _ h G => l (h G)
  inter_sets := fun ⟨F, h⟩ ⟨F', k⟩ => ⟨F + F', fun G => ⟨add_assoc F F' G ▸ h _, by rw [add_comm F, add_assoc]; exact k _⟩⟩

theorem refine (F : Fan S) {p : (Val n → ℝ) → Exp n → Prop} (h : ∀ e ∈ F.P, p F.g.2 e) (k : ∀ φ ψ e m, p φ e → ψ ≤ lin m → p (ψ + φ) (m + e)) :
    ∀ᶠ G in fine S, ∀ e ∈ G.P, p G.g.2 e :=
  ⟨F, fun G => add_comm G F ▸ forall_mem_image₂.2 fun _ a e b => k _ _ _ _ (h e b) (G.gives.le a)⟩

def Has (F : Fan S) (g : Class n) : Prop := F.g + g ∈ nef n ∧ F.g - g ∈ nef n

theorem mem_nef (F : Fan S) : F.g ∈ nef n := ⟨_, F.gives⟩

structure Rules (F : Fan S) (h : Class n → ℝ) : Prop where
  mono {g m} : (∀ e ∈ F.P, m ≤ e) → F.Has g → F.Has (g + cls m) → h (g + cls m) = h g
  empty {g f} : 0 ≤ f → (∀ e ∈ F.P, Deep S q F.g.2 f e) → F.Has g → F.Has (g + (0, f)) → h (g + (0, f)) = h g
  square {g f f'} : 0 ≤ f → 0 ≤ f' → (∀ e ∈ F.P, F.g.2 + f ≤ lin e ∨ F.g.2 + f' ≤ lin e) → F.Has g → F.Has (g + (0, f)) → F.Has (g + (0, f')) →
    F.Has (g + (0, f) + (0, f')) → h (g + (0, f) + (0, f')) + h g = h (g + (0, f)) + h (g + (0, f'))

variable (S)

def group : AddSubgroup (Class n) where
  carrier := {g | ∃ F G : Fan S, g = F.g - G.g}
  zero_mem' := ⟨default, default, by simp⟩
  add_mem' := by rintro _ _ ⟨F, G, rfl⟩ ⟨F', G', rfl⟩; exact ⟨F + F', G + G', sub_add_sub_comm ..⟩
  neg_mem' := by rintro _ ⟨F, G, rfl⟩; exact ⟨G, F, neg_sub ..⟩

def divisors : AddSubgroup (Val n → ℝ) := (group S).comap (.inr ..)

instance : IsLat (divisors S) := ⟨fun f g => by
  obtain ⟨F, G, h⟩ := (f - g).2
  have e : F.g.1 = G.g.1 := sub_eq_zero.1 congr($(h).1).symm
  refine ⟨g + ⟨F.g.2 ⊓ G.g.2 - G.g.2, F.union G e, G, Prod.ext congr($(h).1) rfl⟩, fun v => ?_⟩
  have := congr($(h).2 v); simp at this ⊢; grind⟩

abbrev Ops := AddMonoidAlgebra ℝ (group S)

def shift : AddChar (group S) (Ops S) := ⟨(.single · 1), rfl, by simp⟩

variable {S}

def pair (h : Class n → ℝ) : Ops S →ₗ[ℝ] ℝ := (AddMonoidAlgebra.basis _ ℝ).constr ℝ fun g => h g.1

@[simp] theorem pair_shift (h) (g : group S) : pair h (shift S g) = h g := (AddMonoidAlgebra.basis (group S) ℝ).constr_basis ..

theorem has (g : group S) : ∀ᶠ F in fine S, F.Has g := by
  obtain ⟨_, F, G, rfl⟩ := g
  refine ⟨F + G, fun H => ⟨?_, ?_⟩⟩
  · convert (F + F + H).mem_nef using 1; simp only [add_g]; abel
  · convert (G + G + H).mem_nef using 1; simp only [add_g]; abel

variable (S) in
def null : Ideal (Ops S) where
  carrier := {r | ∀ s, ∀ᶠ F in fine S, ∀ h, F.Rules q h → pair h (s * r) = 0}
  zero_mem' := by simp
  add_mem' a b s := by filter_upwards [a s, b s] with F a b h r; simp [mul_add, a h r, b h r]
  smul_mem' c _ a s := by simpa [mul_assoc] using a (s * c)

variable {q}

theorem mem_null {r} (k : ∀ g, ∀ᶠ F in fine S, ∀ h, F.Rules q h → pair h (shift S g * r) = 0) : r ∈ null S q := fun s => by
  induction s using AddMonoidAlgebra.induction_linear with
  | zero => simp
  | add _ _ a b => filter_upwards [a, b] with F a b h r; simp [add_mul, a h r, b h r]
  | single g c => filter_upwards [k g] with F a h r; rw [show .single g c = c • shift S g by simp [shift]]; simp [a h r]

variable (S q) in
def bundle : AddChar (group S) (Ops S ⧸ null S q) := ⟨fun g => Ideal.Quotient.mk _ (shift S g), by simp, by simp [AddChar.map_add_eq_mul]⟩

def div : divisors S →+ group S := (AddMonoidHom.inr (Fin 2 → ℚ) (Val n → ℝ)).addSubgroupComap (group S)

@[simp] theorem coe_div (f : divisors S) : (div f).1 = (0, f.1) := rfl

theorem bundle_eq_one {a : group S} (k : ∀ᶠ F in fine S, ∀ h, F.Rules q h → ∀ g, F.Has g → F.Has (g + a) → h (g + a) = h g) : bundle S q a = 1 :=
  Ideal.Quotient.eq.2 <| mem_null fun g => by
    filter_upwards [k, has g, has (g + a)] with F k u v h r
    simp [mul_sub, ← AddChar.map_add_eq_mul, k h r g u v]

variable (S q) in
theorem isChern : IsChern ((bundle S q).compAddMonoidHom div) := fun f f' z => Ideal.Quotient.eq_zero_iff_mem.2 <| mem_null fun g => by
  obtain ⟨F, G, h⟩ := (f - f').2
  have d v : f.1 v - f'.1 v = F.g.2 v - G.g.2 v := congr($(h).2 v)
  have k := (F.union G (sub_eq_zero.1 congr($(h).1).symm)).refine (p := fun φ e => φ + f.1 ≤ lin e ∨ φ + f'.1 ≤ lin e)
    (fun e m => (mem_union.1 m).imp (fun m v => le_trans (by simp [union]; grind) (F.gives.le m v))
      fun m v => le_trans (by simp [union]; grind) (G.gives.le m v))
    fun _ _ _ _ h l => by simpa [add_assoc] using h.imp (add_le_add l) (add_le_add l)
  filter_upwards [k, has g, has (g + div f), has (g + div f'), has (g + div f + div f')] with F k a b c d h r
  have := r.square (f := f) (f' := f') (fun v => (z v).ge.trans (min_le_left ..)) (fun v => (z v).ge.trans (min_le_right ..)) k a b c d
  change pair h (shift S g * ((shift S (div f) - 1) * (shift S (div f') - 1))) = 0
  simp [mul_sub, sub_mul, ← AddChar.map_add_eq_mul, ← add_assoc]; linarith

theorem bundle_mono (F : Fan S) (k : ∀ e ∈ F.P, m ≤ e) {a : group S} (e : a.1 = cls m) : bundle S q a = 1 :=
  bundle_eq_one ((F.refine (p := fun _ e => m ≤ e) k fun _ _ _ _ h _ => le_add_left h).mono fun _ k _ r _ => e ▸ r.mono k)

variable (q) in
def Misses (E : divisors S) : Prop := 0 ≤ E.1 ∧ ∀ f : divisors S, 0 ≤ f.1 → f.1 ≤ E.1 → bundle S q (div f) = 1

theorem misses (F : Fan S) {E : divisors S} (p : 0 ≤ E.1) (k : ∀ e ∈ F.P, Deep S q F.g.2 E e) : Misses q E := ⟨p, fun f p l => by
  have le : F.g.2 + f.1 ≤ F.g.2 + E.1 := by gcongr
  refine bundle_eq_one ((F.refine (p := (Deep S q · f)) (fun e m => (k e m).imp_right (.imp le.trans ?_)) fun φ ψ e m h l => ?_).mono
    fun _ k _ r _ => r.empty p k)
  · exact fun ⟨i, m, a, b, c⟩ => ⟨i, m, a, b, fun k h => le.trans (c k h)⟩
  obtain h | h | ⟨i, e, rfl, a, b⟩ := h
  exacts [.inl (h.mono le_add_self), .inr (.inl (by simpa [add_assoc] using add_le_add l h)), .inr (.inr ⟨i, m + e, (add_assoc ..).symm,
    fun k => by simpa [add_assoc] using add_le_add l (a k), fun k h => by simpa [add_assoc] using add_le_add l (b k h)⟩)]⟩

theorem Misses.zero : Misses q (0 : divisors S) := ⟨le_rfl, fun f p l => by simp [show f = 0 from Subtype.ext (l.antisymm p)]⟩

theorem Misses.add {E E' : divisors S} (h : Misses q E) (k : Misses q E') : Misses q (E + E') := ⟨add_nonneg h.1 k.1, fun f p l => by
  obtain ⟨m, w⟩ := IsLat.min f E
  rw [← add_sub_cancel m f, map_add, AddChar.map_add_eq_mul, h.2 m (fun v => w v ▸ le_min (p v) (h.1 v)) fun v => w v ▸ min_le_right ..,
    k.2 _ (fun v => by simp [w]) fun v => by have a := l v; have b := k.1 v; simp [w] at a b ⊢; grind, one_mul]⟩

variable (q) [NeZero q] [NeZero n]

theorem geom_null (ne : ∀ k, (S k).Nonempty) (two : #(S 0 ∩ S 1) ≠ 1) :
    ∃ ξ : Fin 2 → group S, (∀ k, (ξ k).1 = (Pi.single k 1, 0)) ∧ geom n (shift S (-(q • ξ 0)) - 1) (shift S (ξ 1) - 1) ∈ null S q := by
  choose o ho using id ne
  let ξ k : group S := ⟨(Pi.single k 1, 0), hodge (ho k) + default, default, by simp⟩
  have hξ k : (ξ k).1 = (Pi.single k 1, 0) := rfl
  refine ⟨ξ, hξ, ?_⟩
  have (k i) (h : i ∈ S k) : ∃ A : divisors S, (∀ v, A.1 v = v.1 k i) ∧ bundle S q (ξ k + div A) = 1 :=
    ⟨⟨lin (coord k i), single (good_coord h), hodge h, by simp [cls_apply, signed_coord]⟩, lin_coord k i,
      bundle_mono (m := coord k i) (single (good_coord h)) (by simp) (by simp [hξ, cls_apply, signed_coord])⟩
  choose! A val triv using this
  have cancel {a b c : group S} (h : bundle S q a = 1) (k : bundle S q b = 1) {d} (e : d = a + -b + c) : bundle S q d = bundle S q c := by
    simp only [e, AddChar.map_add_eq_mul, h, one_mul, show bundle S q (-b) = 1 by simpa [k] using ((bundle S q).map_add_eq_mul b (-b)).symm]
  let a k i := if i ∈ S k then A k i - A k (o k) else 0
  have ha k i : bundle S q (div (a k i)) = 1 := by
    by_cases h : i ∈ S k <;> simp only [a, h, ↓reduceIte, map_zero, AddChar.map_zero_eq_one]
    exact (cancel (c := 0) (triv k i h) (triv k _ (ho k)) (by rw [map_sub]; abel)).trans (by simp)
  have va {k i} (h : i ∈ S k) v : (a k i).1 v = v.1 k i - v.1 k (o k) := by simp [a, h, val, ho]
  clear_value a
  choose α low using fun k => exists_isLow (ne k) (A k)
  have hα k : Misses q (α k) := misses (hodge (ho k)) (fun v => by obtain ⟨i, m, e⟩ := (low k).eq v; simp [e, val, m]) <|
    forall_mem_image.2 fun i _ => (em' (i ∈ S k)).imp (⟨k, i, ·, by simp [coord]⟩) fun h => .inl fun v => by simpa [val, h] using (low k).le h v
  have this (i) : ∃ E : divisors S, Misses q E ∧ (i ∈ S 0 ∩ S 1 → ∃ c, IsLow ((S 0 ∩ S 1).erase i) (fun k => lin (term q k)) c ∧
      ∀ v, lin (term q i) v + E.1 v = max (c v) (lin (term q i) v)) := by
    by_cases h : i ∈ S 0 ∩ S 1; swap; · exact ⟨0, .zero, by tauto⟩
    have e {k} (h : k ∈ S 0 ∩ S 1) v : (q • A 0 k + A 1 k).1 v = lin (term q k) v := by simp [lin_term, val, mem_inter.1 h]
    obtain ⟨c, l⟩ := exists_isLow (I := (S 0 ∩ S 1).erase i) (card_pos.1 (by have := card_erase_add_one h; omega)) fun k => q • A 0 k + A 1 k
    replace l : IsLow ((S 0 ∩ S 1).erase i) (fun k => lin (term q k)) c.1 := ⟨fun m v => e (mem_of_mem_erase m) v ▸ l.le m v,
      fun v => (l.eq v).imp fun _ m => ⟨m.1, m.2.trans (e (mem_of_mem_erase m.1) v)⟩⟩
    obtain ⟨m, w⟩ := IsLat.min c (q • A 0 i + A 1 i); simp only [e h] at w
    have le k v : (terms q h).g.2 v ≤ lin (term q k) v := (terms q h).gives.le (mem_image_of_mem _ (mem_univ k)) v
    have key k (p : k ∈ (S 0 ∩ S 1).erase i) : (terms q h).g.2 + (c - m).1 ≤ lin (term q k) := fun v => by
      obtain ⟨j, -, e⟩ := l.eq v; have := l.le p v; have := le_min (e ▸ le j v) (le i v); simp [w]; linarith
    refine ⟨c - m, misses (terms q h) (fun v => by simp [w]) (forall_mem_image.2 fun k _ => (em' _).imp (bad_term q) fun p => ?_),
      fun _ => ⟨_, l, fun v => by simp [w]; linarith [min_add_max (c.1 v) (lin (term q i) v)]⟩⟩
    obtain rfl | d := eq_or_ne k i
    exacts [.inr ⟨k, 0, by simp, by simpa [Pi.le_def] using le, by simpa only [zero_add] using key⟩, .inl (key k (mem_erase.2 ⟨d, p⟩))]
  choose! E hE c lc raised using this
  have one {E : divisors S} (h : Misses q E) := h.2 E h.1 le_rfl
  obtain ⟨β, B⟩ := exists_isLow (ne 1) fun i => a 1 i + E i
  have hβ := (hα 1).add (sum_induction E _ (fun _ _ => Misses.add) .zero fun i (_ : i ∈ univ) => hE i) |>.2 (β + A 1 (o 1))
    (fun v => by obtain ⟨i, m, e⟩ := B.eq v; have := (hE i).1 v; simp [e, va m, val, ho] at this ⊢; linarith [(v.1 1 i).coe_nonneg]) fun v => by
      obtain ⟨i, m, e⟩ := (low 1).eq v; have := B.le m v; have l := single_le_sum (f := fun i => (E i).1 v) (fun i _ => (hE i).1 v) (mem_univ i)
      simp [e, va m, val, ho, m] at this ⊢; linarith
  have key := (isChern S q).geom_eq_zero (a := fun i => q • a 0 i) (n := n) (α := q • (α 0 - A 0 (o 0))) (S := S 0)
    (by simp [AddChar.map_nsmul_eq_pow, ha]) (by simp [AddChar.map_add_eq_mul, ha, one (hE _)]) (card_finset_fin_le _)
    ⟨fun m v => by have := (low 0).le m v; simp [va m, val, ho, m] at this ⊢; gcongr,
      fun v => ((low 0).eq v).imp fun i m => ⟨m.1, by simp [m.2, va m.1, val, ho, m.1]⟩⟩ B fun v i m => by
      obtain ⟨k, p, e⟩ := (lc i m).eq v; obtain ⟨d, p⟩ := mem_erase.1 p
      have : lin (term q k) v + (E k).1 v ≤ lin (term q i) v + (E i).1 v := by
        rw [raised i m, raised k p, e, max_comm]; exact max_le_max le_rfl ((lc k p).le (mem_erase.2 ⟨d.symm, m⟩) v)
      refine ⟨k, p, d, ?_⟩; simp [lin_term, va, mem_inter.1 m, mem_inter.1 p] at this ⊢; linarith
  rw [← Ideal.Quotient.eq_zero_iff_mem, map_geom, map_sub, map_sub, map_one, ← key]
  congr 2
  · exact (cancel (a := q • (ξ 0 + div (A 0 (o 0)))) (b := q • div (α 0)) (by rw [AddChar.map_nsmul_eq_pow, triv _ _ (ho 0), one_pow])
      (by rw [AddChar.map_nsmul_eq_pow, one (hα 0), one_pow]) (by simp only [map_neg, map_nsmul, map_sub]; module)).symm
  · exact (cancel hβ (triv _ _ (ho 1)) (by rw [map_add]; abel)).symm

theorem exists_rules (ne : ∀ k, (S k).Nonempty) (two : #(S 0 ∩ S 1) ≠ 1) : ∃ F : Fan S, ∀ h, F.Rules q h →
    ∀ {A : Type} [CommRing A] [Algebra ℝ A] (c : AddChar (Fin 2 → ℚ) A) (χ : A →ₗ[ℝ] ℝ), (∀ w, F.Has (w, 0) → h (w, 0) = χ (c w)) →
      χ (geom n (c (-(q • Pi.single 0 1)) - 1) (c (Pi.single 1 1) - 1)) = 0 := by
  classical
  obtain ⟨ξ, e, z⟩ := geom_null q ne two; obtain ⟨F, z⟩ := z 1
  refine ⟨F + F, fun h r A _ _ c χ eq => ?_⟩
  let h' g := if (F + F).Has g then h g else χ (c g.1)
  have z := z F h' ⟨fun k a b => by simpa only [h', a, b, if_true] using r.mono k a b, fun p k a b => by
    simpa only [h', a, b, if_true] using r.empty p k a b, fun p p' k a b c d => by simpa only [h', a, b, c, d, if_true] using r.square p p' k a b c d⟩
  have key (p : MvPolynomial (Fin 2) ℝ) : pair h' (p.aeval ![shift S (-(q • ξ 0)), shift S (ξ 1)]) =
      χ (p.aeval ![c (-(q • Pi.single 0 1)), c (Pi.single 1 1)]) := by
    have k w : h' (w, 0) = χ (c w) := ite_eq_right_iff.2 (eq w)
    induction p using MvPolynomial.induction_on' with
    | add _ _ a b => simp only [map_add, a, b]
    | monomial d t =>
      simp only [MvPolynomial.aeval_monomial, ← Algebra.smul_def, map_smul, Finsupp.prod_pow, Fin.prod_univ_two]
      simp [← AddChar.map_nsmul_eq_pow, ← AddChar.map_add_eq_mul, e, k]
  have := key (geom n (.X 0 - 1) (.X 1 - 1))
  rw [← z]; simpa [map_geom] using this.symm

end Fan
end SteinbergForms.Lifting.Toric
