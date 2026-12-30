import Gln.GaussianModel.Ramanujan.Module.RoughAngles
import Gln.GaussianModel.Ramanujan.Module.Large.LongExactSequence

noncomputable section

namespace SteinbergForms.Lifting.Monomial
open CategoryTheory Limits RamanujanBound Axes MvPolynomial
open scoped Classical

variable {r : ℕ} {R : Type} [Ring R] {a b : ℤ} {p : MvPolynomial (Fin (r + 1)) ℤ}

structure Shape (r : ℕ) where
  set : Set (Fin (r + 1) → ℤ)
  convex : set.OrdConnected

def exp : (Fin (r + 1) →₀ ℕ) →+ Fin (r + 1) → ℤ := ⟨⟨fun m i => m i, rfl⟩, fun _ _ => rfl⟩

@[simp] theorem exp_apply (m : Fin (r + 1) →₀ ℕ) (i) : exp m i = m i := rfl

theorem exp_single (i : Fin (r + 1)) (n) : exp (.single i n) = Pi.single i n := by ext; simp [Finsupp.single_apply, Pi.single_apply, eq_comm]

variable (s t : Shape r) (W : ModuleCat.{0} R)

def part (a : ℤ) : Submodule R ((Fin (r + 1) → ℤ) → W) := .pi {e | ¬(e ∈ s.set ∧ ∑ i, e i = a)} fun _ => ⊥

variable {s W} in
theorem eq_zero (f : part s W a) {e} (h : ¬(e ∈ s.set ∧ ∑ i, e i = a)) : f.1 e = 0 := f.2 e h

variable {s W} in
@[ext (iff := false) high] theorem ext {f g : part s W a} (h : ∀ e ∈ s.set, ∑ i, e i = a → f.1 e = g.1 e) : f = g :=
  Subtype.ext <| funext fun e => by by_cases k : e ∈ s.set ∧ ∑ i, e i = a; exacts [h e k.1 k.2, (eq_zero f k).trans (eq_zero g k).symm]

def move (a b : ℤ) (m : Fin (r + 1) → ℤ) : part s W a →ₗ[R] part t W b where
  toFun f := ⟨fun e => if e ∈ t.set ∧ ∑ i, e i = b then f.1 (e - m) else 0, fun _ h => ite_eq_right h⟩
  map_add' _ _ := by ext; simp [*]
  map_smul' _ _ := by ext; simp [*]

def act (a b : ℤ) : MvPolynomial (Fin (r + 1)) ℤ →ₗ[ℤ] part s W a →ₗ[R] part s W b := (basisMonomials _ ℤ).constr ℤ fun m => move s s W a b (exp m)

variable {s t W} {e : Fin (r + 1) → ℤ}

theorem move_apply (h : e ∈ t.set) (k : ∑ i, e i = b) (m f) : (move s t W a b m f).1 e = f.1 (e - m) := ite_eq_left ⟨h, k⟩

@[simp] theorem act_monomial (m c) : act s W a b (monomial m c) = c • move s s W a b (exp m) := by
  rw [← mul_one c, ← smul_eq_mul, ← smul_monomial, map_smul, smul_eq_mul, mul_one]
  exact congrArg _ ((basisMonomials _ ℤ).constr_basis ℤ _ m)

theorem act_X (i) : act s W a b (X i) = move s s W a b (Pi.single i 1) := by simp [X, exp_single]

theorem move_move {u : Shape r} {c m n} (k : ∑ i, n i = c - b) (h : ∀ e ∈ u.set, e - n - m ∈ s.set → e - n ∈ t.set) (f) :
    move t u W b c n (move s t W a b m f) = move s u W a c (n + m) f := by
  ext e x y
  rw [move_apply x y, move_apply x y, ← sub_sub]
  by_cases z : e - n ∈ t.set
  · exact move_apply z (by simp [y, k]) ..
  · rw [eq_zero _ (z ·.1), eq_zero f fun w => z (h e x w.1)]

theorem induction {P : _ → Prop} (h : p ∈ spaceDeg r a) (zero : P 0) (add : ∀ p q, P p → P q → P (p + q))
    (mono : ∀ m c, ∑ i, exp m i = a → P (monomial m c)) : P p :=
  IsWeightedHomogeneous.induction_on (motive := fun p _ => P p) zero (fun _ _ _ _ => add _ _)
    (fun m c e => mono m c (by simpa [Finsupp.weight_eq_sum] using e)) h

variable (s W) in
abbrev series : GrMod (spaceDeg r) (ModuleCat.{0} R) :=
  .mk' (fun a => .of R (part s W a)) (fun a b p _ => ModuleCat.ofHom (act s W a b p)) (by simp)
    (fun a _ => by simp only [one_def, act_monomial]; ext f e x y; simp [move_apply x y]) fun a b c p q h k _ => by
      ext f : 2; dsimp
      refine induction (P := fun p => act s W a c (q * p) f = act s W b c q (act s W a b p f)) h (by simp) (by simp +contextual [mul_add]) fun m u _ => ?_
      refine induction (P := fun q => act s W a c (q * _) f = act s W b c q _) k (by simp) (by simp +contextual [add_mul]) fun n v d => ?_
      simp [mul_smul, smul_comm u v, move_move (s := s) (t := s) (u := s) (m := exp m) d fun e x y => s.convex.out y x ⟨fun _ => by simp, fun _ => by simp⟩]

theorem series_act (h : p ∈ spaceDeg r (b - a)) (f) : (series s W).act a b p f = act s W a b p f := by rw [GrMod.mk'_act h]; rfl

abbrev hom {W'} (u : ∀ a, part s W a →ₗ[R] part t W' a)
    (h : ∀ a b m f, ∑ i, exp m i = b - a → u b (move s s W a b (exp m) f) = move t t W' a b (exp m) (u a f)) : series s W ⟶ series t W' :=
  GrMod.homMk (fun a => ModuleCat.ofHom (u a)) fun a b p k => by
    rw [GrMod.mk'_act k, GrMod.mk'_act k]; ext f : 2
    exact induction (P := fun p => u b (act s W a b p f) = act t W' a b p (u a f)) k (by simp) (by simp +contextual) fun m c d => by simp [h a b m f d]

variable (W) in
abbrev restrict (h : ∀ e ∈ t.set, ∀ f ∈ s.set, f ≤ e → e ∈ s.set ∧ f ∈ t.set) : series s W ⟶ series t W :=
  hom (fun a => move s t W a a 0) fun a b m f d => by
    rw [move_move (by simp) fun e x y => by simpa using (h e x _ y fun _ => by simp).1,
      move_move d fun e x y => by simpa using (h e x _ y fun _ => by simp).2, add_comm (exp m)]

variable (s R) in
@[reducible] def functor : ModuleCat.{0} R ⥤ GrMod (spaceDeg r) (ModuleCat.{0} R) where
  obj := series s
  map u := hom (fun _ => (u.hom.compLeft _).restrict fun f h e k => by simp [show f e = 0 from h e k]) fun _ _ _ _ _ => by
    ext e x y; exact (congrArg u (move_apply x y ..)).trans (by rw [move_apply x y]; rfl)

instance : (functor R s).Additive where

theorem shortExact {T : ShortComplex (GrMod (spaceDeg r) (ModuleCat.{0} R))}
    (h : ∀ a, Function.Injective (T.f.app a) ∧ Function.Surjective (T.g.app a) ∧ ∀ y, T.g.app a y = 0 → ∃ x, T.f.app a x = y) : T.ShortExact :=
  (GrMod.shortExact_iff _).2 fun a => .mk' ((ShortComplex.moduleCat_exact_iff _).2 (h a).2.2) ((ModuleCat.mono_iff_injective _).2 (h a).1)
    ((ModuleCat.epi_iff_surjective _).2 (h a).2.1)

theorem functor_exact {T : ShortComplex (ModuleCat.{0} R)} (h : T.ShortExact) : (T.map (functor R s)).ShortExact := shortExact fun a => by
  have lift {V W} (u : V ⟶ W) (g : part s W a) (h : ∀ e, ∃ x, u x = g.1 e) : ∃ f, ((functor R s).map u).app a f = g := by
    choose f k using h
    exact ⟨⟨fun e => if e ∈ s.set ∧ ∑ i, e i = a then f e else 0, fun _ h => ite_eq_right h⟩, ext fun e x y => (congrArg u (ite_eq_left ⟨x, y⟩)).trans (k e)⟩
  exact ⟨fun _ _ k => ext fun e _ _ => h.moduleCat_injective_f congr(($k).1 e), fun g => lift _ g fun _ => h.moduleCat_surjective_g _,
    fun g k => lift _ g fun e => T.moduleCat_exact_iff.1 h.exact _ congr(($k).1 e)⟩

abbrev signs (P N : Finset (Fin (r + 1))) : Shape r :=
  ⟨{e | (∀ i ∈ P, 0 ≤ e i) ∧ ∀ i ∈ N, e i < 0}, ⟨fun _ x _ y _ z => ⟨fun i m => (x.1 i m).trans (z.1 i), fun i m => (z.2 i).trans_lt (y.2 i m)⟩⟩⟩

theorem move_zero (x : e ∈ t.set) (y : ∑ i, e i = a) (f) : (move s t W a a 0 f).1 e = f.1 e := by rw [move_apply x y, sub_zero]

theorem restrict_exact {u : Shape r} (p q) (h : t.set = s.set ∪ u.set) (d : ∀ e ∈ u.set, e ∉ s.set) :
    ∃ w, (ShortComplex.mk (restrict (s := s) (t := t) W p) (restrict (t := u) W q) w).ShortExact := by
  have same {s t : Shape r} {a} (h : s.set ⊆ t.set) (f : part s W a) : move t s W a a 0 (move s t W a a 0 f) = f := by
    ext e x y; rw [move_zero x y, move_zero (h x) y]
  have zero {a} f : move t u W a a 0 (move s t W a a 0 f) = 0 := by
    ext e x y; rw [move_zero x y, move_zero (h.ge (.inr x)) y]; exact eq_zero f (d e x ·.1)
  have ex {a} f (z : move t u W a a 0 f = 0) : move s t W a a 0 (move t s W a a 0 f) = f := by
    ext e x y; rw [move_zero x y]
    obtain x | x := h.le x
    · exact move_zero x y f
    · rw [eq_zero _ (d e x ·.1), ← move_zero x y f, z]; rfl
  exact ⟨by ext a f : 3; exact zero f, shortExact fun a => ⟨Function.LeftInverse.injective (same (s := s) (t := t) (by simp [h])),
    fun f => ⟨_, same (s := u) (t := t) (by simp [h]) f⟩, fun f z => ⟨_, ex f z⟩⟩⟩

variable [BigLength R]

omit [BigLength R] in
theorem inverts {k} (free : ∀ c, ∀ e ∈ s.set, e - Pi.single k c ∈ s.set) (a b) (h : 1 + a = b) : IsIso ((series s W).act a b (X k)) := by
  have key {a b : ℤ} (c) (h : c = b - a) f : move s s W b a (Pi.single k (-c)) (move s s W a b (Pi.single k c) f) = f := by
    ext e x y; rw [move_move (by simp [h]) fun e x _ => free _ e x, move_apply x y, ← Pi.single_add]; simp
  rw [GrMod.mk'_act (by simpa [← h] using (space r).mem k), act_X]
  exact ⟨ModuleCat.ofHom (move _ _ W b a (Pi.single k (-1))), ModuleCat.hom_ext (LinearMap.ext (key 1 (by omega))),
    ModuleCat.hom_ext (LinearMap.ext (key (-1) (by omega)))⟩

theorem good_of_torsion {M : GrMod _ (ModuleCat.{0} R)} (tor : (space r).torsion R M) (h : IsZero (M.obj a)) : (space r).Good M a := by
  have z j := (space r).isZero_H (K := (HomologicalComplex.single _ (.up ℤ) 0).obj M) (fun n => by
    obtain rfl | h := eq_or_ne n 0
    exacts [tor, ObjectProperty.prop_of_isZero _ (HomologicalComplex.isZero_single_obj_X _ _ _ _ h)]) a j
  exact (space r).good_iff.2 ⟨h.isIso (z 0) _, fun j _ => z j⟩

theorem good_kernel {M N P : GrMod _ (ModuleCat.{0} R)} {f : M ⟶ N} {g : N ⟶ P} {w k} (e : (ShortComplex.mk f g w).ShortExact)
    (h : ∀ a b, 1 + a = b → IsIso (N.act a b (X k))) (good : (space r).Good P a ∧ (space r).Good ((GrMod.twistF _ _ 1).obj P) a) :
    (space r).Good M a ∧ (space r).Good ((GrMod.twistF _ _ 1).obj M) a := by
  have key {T : ShortComplex (GrMod _ (ModuleCat.{0} R))} (e : T.ShortExact) (h) (g : (space r).Good T.X₃ a) : (space r).Good T.X₁ a :=
    (space r).saturated₁ (e.map_of_exact (HomologicalComplex.single _ (.up ℤ) 0))
      (good_of_inverts (M := T.X₂) ⟨1, X k, (space r).mem k, fun _ => .all ..⟩ ⟨1, Ideal.subset_span ⟨k, by simp⟩⟩ h a) g
  exact ⟨key e h good.1, key (e.map_of_exact (GrMod.twistF _ _ 1)) (fun a b e => h (a + 1) (b + 1) (by simp [← e, add_assoc])) good.2⟩

omit [BigLength R] in
theorem signs_exact {k} {P : Finset (Fin (r + 1))} (n : k ∉ P) : ∃ (f : series (signs (insert k P) (insert k P)ᶜ) W ⟶ series (signs P (insert k P)ᶜ) W)
    (g : _ ⟶ series (signs P Pᶜ) W) (w : _), (ShortComplex.mk f g w).ShortExact :=
  ⟨_, _, restrict_exact (by simp [Pi.le_def]; grind) (by simp [Pi.le_def]; grind) (by ext e; by_cases e k < 0 <;> simp <;> grind) (by simp; grind)⟩

theorem good_series (l : 0 ≤ a) (P : Finset (Fin (r + 1))) :
    (space r).Good (series (signs P Pᶜ) W) a ∧ (space r).Good ((GrMod.twistF _ _ 1).obj (series (signs P Pᶜ) W)) a := by
  induction P using Finset.induction with
  | empty =>
    have tor : (space r).torsion R (series (signs ∅ ∅ᶜ) W) := fun i b f => ⟨(-b).toNat, fun c => by
      have m := SetLike.pow_mem_graded (-b).toNat ((space r).mem i)
      by_cases h : (-b).toNat • (space r).h + b = c
      · exact ext fun e x y => absurd (y ▸ Finset.sum_neg (fun i _ => x.2 i (by simp)) Finset.univ_nonempty) (by simp at h; omega)
      · rw [GrMod.act_of_ne _ m h]; rfl⟩
    have z {a} (l : 0 ≤ a) : IsZero ((series (signs (r := r) ∅ ∅ᶜ) W).obj a) := @ModuleCat.isZero_of_subsingleton _ _ _
      ⟨fun _ _ => ext fun e x y => absurd (y ▸ Finset.sum_neg (fun i _ => x.2 i (by simp)) Finset.univ_nonempty) l.not_gt⟩
    exact ⟨good_of_torsion tor (z l), good_of_torsion (fun i b f => (tor i (b + 1) f).imp fun _ h c => h (c + 1)) (z (a := a + 1) (by omega))⟩
  | insert k P n ih =>
    exact (signs_exact (W := W) n).elim fun _ ⟨_, _, e⟩ => good_kernel e (inverts (k := k) fun c e h => by clear * - h n; simp [Pi.single_apply] at h ⊢; grind) ih

end SteinbergForms.Lifting.Monomial
