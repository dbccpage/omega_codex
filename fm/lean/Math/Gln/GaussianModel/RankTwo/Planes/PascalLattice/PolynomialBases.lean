import Gln.GaussianModel.RankTwo.Planes.PascalLattice.Defs

noncomputable section
namespace RankTwoForms.Planes.Pascal
open Finset
open GaussianFoundations.Motives (Qbar)
variable {K K' : Subfield Qbar} {α α' x : Qbar} {S W S' W' d d' : ℝ} {m n : ℕ × ℕ} {f g : Pt → Qbar}

theorem mem_triangle (s : 0 < S) (w : 0 < W) : m ∈ triangle S W ↔ m.1 / S + m.2 / W ≤ 1 := by
  simp only [triangle, mem_filter, mem_product, mem_range_succ_iff, and_iff_right_iff_imp]
  exact fun h => ⟨Nat.le_floor ((div_le_one s).1 (le_of_add_le_of_nonneg_left h (by positivity))),
    Nat.le_floor ((div_le_one w).1 (le_of_add_le_of_nonneg_right h (by positivity)))⟩

theorem mem_triangle_mul (s : 0 < S) (w : 0 < W) (h : 0 < d) : m ∈ triangle (d * S) (d * W) ↔ m.1 / S + m.2 / W ≤ d := by
  rw [mem_triangle (by positivity) (by positivity), ← div_le_one h, add_div, div_div, div_div, mul_comm S, mul_comm W]

theorem triangle_subset (s : 0 < S) (w : 0 < W) (a : S ≤ S') (b : W ≤ W') : triangle S W ⊆ triangle S' W' := fun m h =>
  (mem_triangle (s.trans_le a) (w.trans_le b)).2 (le_trans (by gcongr) ((mem_triangle s w).1 h))

theorem mem_subfieldIntegers : x ∈ subfieldIntegers₃ K ↔ x ∈ K ∧ IsIntegral ℤ x := Iff.rfl

abbrev monom (α : Qbar) (m : ℕ × ℕ) (t : Pt) : Qbar := (intEmb (t 0) - α * intEmb (t 1)) ^ m.1 * intEmb (t 1) ^ m.2

theorem polys_def : polys α S W = .span Qbar (monom α '' triangle S W) := rfl

theorem monom_mem (h : m ∈ triangle S W) : monom α m ∈ polys α S W := Submodule.subset_span ⟨m, h, rfl⟩

theorem polys_mono (s : 0 < S) (w : 0 < W) (a : S ≤ S') (b : W ≤ W') : polys α S W ≤ polys α S' W' :=
  Submodule.span_mono (Set.image_mono (triangle_subset s w a b))

instance : FiniteDimensional Qbar (polys α S W) := .span_of_finite _ (Set.toFinite _)

theorem finrank_polys_le : Module.finrank Qbar (polys α S W) ≤ #(triangle S W) := by
  classical
  rw [polys_def, ← coe_image]; exact (finrank_span_finset_le_card _).trans card_image_le

def graded (α : Qbar) (S W d : ℝ) : Submodule Qbar (Pt → Qbar) := .span Qbar (monom α '' {m | m.1 / S + m.2 / W ≤ d})

theorem polys_mul_eq (s : 0 < S) (w : 0 < W) (h : 0 < d) : polys α (d * S) (d * W) = graded α S W d := by
  rw [polys_def, graded]; congr 2; ext; exact mem_triangle_mul s w h

theorem polys_eq (s : 0 < S) (w : 0 < W) : polys α S W = graded α S W 1 := by simpa using polys_mul_eq (α := α) s w one_pos

namespace graded

theorem mono (h : f ∈ graded α S W d) (l : d ≤ d') : f ∈ graded α S W d' :=
  Submodule.span_mono (Set.image_mono fun _ k => le_trans k l) h

theorem monom (α S W) (m : ℕ × ℕ) : monom α m ∈ graded α S W (m.1 / S + m.2 / W) := Submodule.subset_span ⟨m, by simp, rfl⟩

theorem one : 1 ∈ graded α S W 0 := Submodule.subset_span ⟨0, by simp, by ext; simp [Pascal.monom]⟩
theorem fst : (fun t : Pt => intEmb (t 0) - α * intEmb (t 1)) ∈ graded α S W (1 / S) := by convert monom α S W (1, 0) <;> simp [Pascal.monom]
theorem snd : (fun t : Pt => intEmb (t 1)) ∈ graded α S W (1 / W) := by convert monom α S W (0, 1) <;> simp [Pascal.monom]

theorem mul (h : f ∈ graded α S W d) (k : g ∈ graded α S W d') : f * g ∈ graded α S W (d + d') := by
  have := Submodule.mul_mem_mul h k
  rw [graded, graded, Submodule.span_mul_span] at this
  refine Submodule.span_mono ?_ this
  rintro _ ⟨_, ⟨m, a, rfl⟩, _, ⟨n, b, rfl⟩, rfl⟩
  refine ⟨m + n, Set.mem_setOf.2 (le_trans (le_of_eq ?_) (add_le_add a.out b.out)), funext fun t => ?_⟩ <;> simp [Pascal.monom] <;> ring

theorem pow (h : f ∈ graded α S W d) (i : ℕ) : f ^ i ∈ graded α S W (i * d) := by
  induction i with
  | zero => simpa using one
  | succ i ih => simpa [pow_succ, add_mul] using mul ih h

theorem choose (h : f ∈ graded α S W d) (p : 0 ≤ d) (i : ℕ) : (fun t => Ring.choose (f t) i) ∈ graded α S W (i * d) := by
  simp only [Ring.choose_eq_smul]
  refine Submodule.smul_mem _ _ (x := fun t => (descPochhammer ℤ i).smeval (f t)) ?_
  induction i with
  | zero => simpa [Pi.one_def] using one
  | succ i ih =>
    convert mul ih (sub_mem h (Submodule.smul_mem _ (i : Qbar) (mono one p))) using 2
    · simp [add_mul]
    · simp [descPochhammer_succ_right, Polynomial.smeval_mul, Polynomial.smeval_sub, Polynomial.smeval_natCast]

theorem choose_snd (w : 0 < W) (j : ℕ) : (fun t : Pt => Ring.choose (intEmb (t 1)) j) ∈ graded α S W (j / W) := by
  convert choose (snd (α := α) (S := S) (W := W)) (by positivity) j using 2
  ring

theorem comp (A : Pt → Pt) (x : (fun t => intEmb (A t 0) - α' * intEmb (A t 1)) ∈ graded α S W (1 / S'))
    (y : (fun t => intEmb (A t 1)) ∈ graded α S W (1 / W')) (h : f ∈ graded α' S' W' d) : (fun t => f (A t)) ∈ graded α S W d := by
  refine (Submodule.span_le (p := (graded α S W d).comap (LinearMap.funLeft Qbar Qbar A))).2 ?_ h
  rintro _ ⟨m, l, rfl⟩
  exact mono (mul (pow x m.1) (pow y m.2)) (by simpa [div_eq_mul_inv] using l)

end graded

theorem graded.const (c : Qbar) (h : 0 ≤ d) : (fun _ => c) ∈ graded α S W d := by
  simpa [Pi.smul_def] using Submodule.smul_mem _ c (graded.mono (graded.one (α := α) (S := S) (W := W)) h)

theorem polys_affine (s : 0 < S) (w : 0 < W) (b : Pt) (u : FldInt) (h : f ∈ polys α S W) : (fun t => f (b + u • t)) ∈ polys α S W := by
  rw [polys_eq s w] at h ⊢
  refine graded.comp (b + u • ·) ?_ ?_ h
  · convert add_mem (graded.const (intEmb (b 0) - α * intEmb (b 1)) (by positivity))
      (Submodule.smul_mem _ (intEmb u) (graded.fst (α := α) (S := S) (W := W))) using 1
    ext t; simp; ring
  · convert add_mem (graded.const (intEmb (b 1)) (by positivity)) (Submodule.smul_mem _ (intEmb u) (graded.snd (α := α) (S := S) (W := W))) using 1
    ext t; simp

theorem intEmb_mem (l : fldRange ≤ K) (a : FldInt) : intEmb a ∈ subfieldIntegers₃ K := ⟨l ⟨a, rfl⟩, integral_map intEmb a⟩

theorem mem_fractions {A : Type} [CommRing A] [Algebra.IsIntegral ℤ A] {φ : A →+* Qbar} {M} (h : IsIntegral ℤ x) : x ∈ fractions φ M :=
  ⟨1, one_mem _, by simpa⟩

namespace polyRing
variable {R R' : Subring Qbar}

theorem const (h : x ∈ R) : (fun _ => x) ∈ polyRing R := Subring.subset_closure (.inl ⟨x, h, rfl⟩)
theorem var (j) : (fun t => intEmb (t j)) ∈ polyRing R := Subring.subset_closure (.inr ⟨j, rfl⟩)

theorem le {A : Subring (Pt → Qbar)} (c : ∀ x ∈ R, (fun _ => x) ∈ A) (v : ∀ j, (fun t => intEmb (t j)) ∈ A) : polyRing R ≤ A :=
  Subring.closure_le.2 (Set.union_subset (Set.image_subset_iff.2 c) (Set.range_subset_iff.2 v))

theorem mono (l : R ≤ R') : polyRing R ≤ polyRing R' := le (fun _ h => const (l h)) var

end polyRing

theorem mem_mixed : f ∈ mixed ↔ ∀ 𝔭 ∉ Set.range SplitPrime.ideal, f ∈ polyRing (integersAtPrime₂ 𝔭) := by simp only [mixed, Subring.mem_iInf]

namespace mixed

theorem const (h : IsIntegral ℤ x) : (fun _ => x) ∈ mixed := mem_mixed.2 fun _ _ => polyRing.const (mem_fractions h)
theorem int (a : FldInt) : (fun _ => intEmb a) ∈ mixed := const (integral_map ..)
theorem var (j) : (fun t => intEmb (t j)) ∈ mixed := mem_mixed.2 fun _ _ => polyRing.var j

theorem comp (A : Pt → Pt) (a : ∀ j, (fun t => intEmb (A t j)) ∈ mixed) (h : f ∈ mixed) : (fun t => f (A t)) ∈ mixed :=
  mem_mixed.2 fun 𝔭 n => polyRing.le (A := (polyRing (integersAtPrime₂ 𝔭)).comap (RingHom.pi fun t => Pi.evalRingHom _ (A t)))
    (fun _ k => polyRing.const k) (fun j => mem_mixed.1 (a j) 𝔭 n) (mem_mixed.1 h 𝔭 n)

end mixed

namespace IsInt

theorem zero : IsInt K α S W 0 := ⟨zero_mem _, fun _ => zero_mem _, zero_mem _⟩
theorem add (h : IsInt K α S W f) (k : IsInt K α S W g) : IsInt K α S W (f + g) := ⟨add_mem h.1 k.1, fun t => add_mem (h.2 t) (k.2 t), add_mem h.3 k.3⟩
theorem sub (h : IsInt K α S W f) (k : IsInt K α S W g) : IsInt K α S W (f - g) := ⟨sub_mem h.1 k.1, fun t => sub_mem (h.2 t) (k.2 t), sub_mem h.3 k.3⟩
theorem neg (h : IsInt K α S W f) : IsInt K α S W (-f) := ⟨neg_mem h.1, fun t => neg_mem (h.2 t), neg_mem h.3⟩
theorem smul (h : IsInt K α S W f) (c : x ∈ subfieldIntegers₃ K) : IsInt K α S W (x • f) :=
  ⟨Submodule.smul_mem _ _ h.1, fun t => mul_mem c (h.2 t), mixed.mul_mem (mixed.const c.2) h.3⟩

theorem sum {ι : Type*} {s : Finset ι} {f : ι → Pt → Qbar} (h : ∀ i ∈ s, IsInt K α S W (f i)) : IsInt K α S W (∑ i ∈ s, f i) :=
  sum_induction _ _ (fun _ _ => add) zero h

theorem of_poly (h : IsInt K α S W f) (p : f ∈ polys α' S' W') : IsInt K α' S' W' f := ⟨p, h.2, h.3⟩

theorem mono (h : IsInt K α S W f) (s : 0 < S) (w : 0 < W) (a : S ≤ S') (b : W ≤ W') : IsInt K α S' W' f := h.of_poly (polys_mono s w a b h.1)
theorem of_le (h : IsInt K α S W f) (l : K ≤ K') : IsInt K' α S W f := ⟨h.1, fun t => ⟨l (h.2 t).1, (h.2 t).2⟩, h.3⟩

theorem const (s : 0 < S) (w : 0 < W) (c : x ∈ subfieldIntegers₃ K) : IsInt K α S W fun _ => x :=
  ⟨(polys_eq s w).ge (graded.const x zero_le_one), fun _ => c, mixed.const c.2⟩

theorem monom (l : fldRange ≤ K) (a : α ∈ subfieldIntegers₃ K) (h : m ∈ triangle S W) : IsInt K α S W (monom α m) :=
  ⟨monom_mem h, fun _ => mul_mem (pow_mem (sub_mem (intEmb_mem l _) (mul_mem a (intEmb_mem l _))) _) (pow_mem (intEmb_mem l _) _),
    mixed.mul_mem (mixed.pow_mem (mixed.sub_mem (mixed.var 0) (mixed.mul_mem (mixed.const a.2) (mixed.var 1))) _) (mixed.pow_mem (mixed.var 1) _)⟩

theorem mul (h : IsInt K α (d * S) (d * W) f) (k : IsInt K α (d' * S) (d' * W) g) (s : 0 < S) (w : 0 < W) (a : 0 < d) (b : 0 < d') :
    IsInt K α ((d + d') * S) ((d + d') * W) (f * g) :=
  ⟨(polys_mul_eq s w (add_pos a b)).ge (graded.mul ((polys_mul_eq s w a).le h.1) ((polys_mul_eq s w b).le k.1)),
    fun t => mul_mem (h.2 t) (k.2 t), mul_mem h.3 k.3⟩

theorem mulVec (h : IsInt K α S W f) (A : Matrix (Fin 2) (Fin 2) FldInt) (p : (fun t => f (A.mulVec t)) ∈ polys α' S' W') :
    IsInt K α' S' W' fun t => f (A.mulVec t) :=
  ⟨p, fun _ => h.2 _, mixed.comp _ (fun j => by
    convert add_mem (mul_mem (mixed.int (A j 0)) (mixed.var 0)) (mul_mem (mixed.int (A j 1)) (mixed.var 1)) using 2
    simp [Matrix.mulVec, dotProduct]) h.3⟩

theorem affine (h : IsInt K α S W f) (s : 0 < S) (w : 0 < W) (b : Pt) (u : FldInt) : IsInt K α S W fun t => f (b + u • t) :=
  ⟨polys_affine s w b u h.1, fun _ => h.2 _, mixed.comp _ (fun j => by
    convert add_mem (mixed.int (b j)) (mul_mem (mixed.int u) (mixed.var j)) using 2; simp) h.3⟩

theorem translate (h : IsInt K α S W f) (s : 0 < S) (w : 0 < W) (b : Pt) : IsInt K α S W fun t => f (b + t) := by simpa using h.affine s w b 1
theorem rescale (h : IsInt K α S W f) (s : 0 < S) (w : 0 < W) (u : FldInt) : IsInt K α S W fun t => f (u • t) := by simpa using h.affine s w 0 u

end IsInt

structure Appell (F : ℕ → Pt → Qbar) : Prop where
  zero : F 0 = 1
  succ (i) (a b : FldInt) : F (i + 1) ![a + 1, b] = F i ![a, b] + F (i + 1) ![a, b]

namespace Appell
variable {F : ℕ → Pt → Qbar} (H : Appell F)

def basis (F : ℕ → Pt → Qbar) (m : ℕ × ℕ) (t : Pt) : Qbar := F m.1 t * Ring.choose (intEmb (t 1)) m.2

include H

theorem diff {i l : ℕ} (h : i ≤ l) (b : FldInt) : (fwdDiff 1)^[l] (fun a : ℤ => F i ![a, b]) = fun _ => if i = l then 1 else 0 := by
  induction l generalizing i with
  | zero => simp [Nat.le_zero.1 h, H.zero]
  | succ l ih =>
    obtain _ | i := i
    · simpa [H.zero] using Function.iterate_fixed (fwdDiff_const (1 : ℤ) (0 : Qbar)) l
    simp only [Nat.add_right_cancel_iff, ← ih (Nat.le_of_succ_le_succ h), Function.iterate_succ_apply]
    congr 1; ext a; simp [fwdDiff, H.succ]

theorem coeff_mem (R : AddSubgroup Qbar) (r : ∀ x ∈ R, ∀ m (a b : ℕ), x * basis F m ![a, b] ∈ R) {s : Finset (ℕ × ℕ)} {c : ℕ × ℕ → Qbar}
    (h : ∀ a b : ℕ, ∑ m ∈ s, c m * basis F m ![a, b] ∈ R) : ∀ m ∈ s, c m ∈ R := by
  induction s using induction_on_min_value (fun m : ℕ × ℕ => toLex (m.2, -(m.1 : ℤ))) with
  | empty => simp
  | insert m s ns least ih =>
    suffices c m ∈ R from forall_mem_insert .. |>.2 ⟨this, ih fun a b => by simpa [ns] using sub_mem (h a b) (r _ this m a b)⟩
    have : (fwdDiff 1)^[m.1] (∑ n ∈ insert m s, (c n * m.2.choose n.2) • fun a : ℤ => F n.1 ![a, m.2]) 0 ∈ R := by
      rw [fwdDiff_iter_eq_sum_shift]
      refine sum_mem fun k _ => zsmul_mem ?_ _
      simpa [basis, Ring.choose_natCast, mul_assoc, mul_comm (F _ _)] using h k m.2
    rw [fwdDiff_iter_finsetSum, Finset.sum_apply, sum_insert ns, sum_eq_zero fun n hn => ?_] at this
    · simpa [H.diff] using this
    obtain l | ⟨e, l⟩ := Prod.Lex.toLex_le_toLex.1 (least n hn)
    · rw [fwdDiff_iter_const_smul]; simp [Nat.choose_eq_zero_of_lt l]
    · simp [H.diff (show n.1 ≤ m.1 by simpa using l), show n.1 ≠ m.1 from fun k => ns (Prod.ext k e.symm ▸ hn)]

theorem independent : LinearIndependent Qbar (basis F) :=
  linearIndependent_iff'.2 fun s c h => H.coeff_mem ⊥ (by simp) fun a b => by simpa using congrFun h ![a, b]

variable (s : 0 < S) (w : 0 < W) (G : ∀ i : ℕ, F i ∈ graded α S W (i / S))
include s w G

theorem span_eq : .span Qbar (basis F '' triangle S W) = polys α S W := by
  refine Submodule.eq_of_le_of_finrank_le (Submodule.span_le.2 ?_) (finrank_polys_le.trans ?_)
  · rintro _ ⟨m, h, rfl⟩
    exact polys_eq (α := α) s w ▸ graded.mono (graded.mul (G m.1) (graded.choose_snd w m.2)) ((mem_triangle s w).1 h)
  · rw [Set.image_eq_range, finrank_span_eq_card (by exact H.independent.comp _ Subtype.val_injective)]; simp

theorem exists_sum (R : Subring Qbar) (r : ∀ i (a b : ℕ), F i ![a, b] ∈ R) (p : f ∈ polys α S W) (h : ∀ a b : ℕ, f ![a, b] ∈ R) :
    ∃ c : ℕ × ℕ → Qbar, (∀ m ∈ triangle S W, c m ∈ R) ∧ ∑ m ∈ triangle S W, c m • basis F m = f := by
  rw [← H.span_eq s w G] at p
  obtain ⟨c, rfl⟩ := (Submodule.mem_span_image_finset_iff_exists_fun' _).1 p
  exact ⟨c, H.coeff_mem R.toAddSubgroup (fun x k m a b => R.mul_mem k (mul_mem (r ..) (by simp [Ring.choose_natCast]))) (by simpa using h), rfl⟩

end Appell

theorem appell_choose : Appell fun i t => Ring.choose (intEmb (t 0)) i := ⟨by ext; simp, by simp [Ring.choose_succ_succ]⟩

theorem graded.choose_fst (s : 0 < S) (i : ℕ) : (fun t : Pt => Ring.choose (intEmb (t 0)) i) ∈ graded 0 S W (i / S) := by
  convert graded.choose (graded.fst (α := 0) (S := S) (W := W)) (by positivity) i using 2
  exacts [by ring, by simp]

theorem polys_eq_span_binom (s : 0 < S) (w : 0 < W) : polys 0 S W = .span Qbar (binom '' triangle S W) :=
  (appell_choose.span_eq s w (graded.choose_fst s)).symm

theorem independent_binom : LinearIndependent Qbar binom := appell_choose.independent

theorem binom_mem (s : 0 < S) (w : 0 < W) (h : m ∈ triangle S W) : binom m ∈ polys 0 S W :=
  polys_eq_span_binom s w ▸ Submodule.subset_span ⟨m, h, rfl⟩

theorem exists_sum_binom (s : 0 < S) (w : 0 < W) (R : Subring Qbar) (p : f ∈ polys 0 S W) (h : ∀ a b : ℕ, f ![a, b] ∈ R) :
    ∃ c : ℕ × ℕ → Qbar, (∀ m ∈ triangle S W, c m ∈ R) ∧ ∑ m ∈ triangle S W, c m • binom m = f :=
  appell_choose.exists_sum s w (graded.choose_fst s) R (by simp [Ring.choose_natCast]) p h

end RankTwoForms.Planes.Pascal
