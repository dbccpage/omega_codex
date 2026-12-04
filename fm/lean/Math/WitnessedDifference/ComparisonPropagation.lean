import WitnessedDifference.FiniteHermitianization

/-!
Exact comparison propagation, over the constructive rational quotient `Q` of
`FiniteHermitianization` (core `Rat` lemmas depend on `Classical.choice`).
Finite combinations are lists of coefficient/label pairs: repetitions and zero
coefficients are permitted. No completion or physical state-space premise is
used. Lean core only; the axioms are `propext` and `Quot.sound`.
-/
namespace ComparisonPropagation
open WitnessedDifference.FiniteHermitianization

theorem affine_nonnegative_forall_forces_zero (beta gamma : Q)
    (h : ∀ t : Q, 0 ≤ gamma + 2 * t * beta) : beta = 0 := by
  by_cases hn : beta = 0
  · exact hn
  apply False.elim
  have h2 : (2 : Q) * beta ≠ 0 := Q.mul_ne_zero (by decide) hn
  have hh := h (-(gamma + 1) / (2 * beta))
  have he : gamma + 2 * (-(gamma + 1) / (2 * beta)) * beta = -1 := by
    rw [Q.mul_comm 2, Q.mul_assoc, Q.div_mul_cancel h2]
    rat_ring
  rw [he] at hh
  exact absurd hh (by decide)

abbrev Combo (X : Type u) := List (Q × X)

def pair (K : X → X → Q) : Combo X → Combo X → Q
  | [], _ => 0
  | (a,x) :: xs, ys => a * ys.foldr (fun ay s => ay.1 * K x ay.2 + s) 0 + pair K xs ys

def scale (t : Q) (xs : Combo X) : Combo X := xs.map (fun ax => (t * ax.1, ax.2))
def push (S : X → X) (xs : Combo X) : Combo X := xs.map (fun ax => (ax.1, S ax.2))
def KernelPSD (K : X → X → Q) : Prop := ∀ xs : Combo X, 0 ≤ pair K xs xs
def Symmetric (K : X → X → Q) : Prop := ∀ x y, K x y = K y x

/-- The fold that `pair` applies to its right argument. -/
abbrev row (K : X → X → Q) (x : X) (ys : Combo X) : Q :=
  ys.foldr (fun ay s => ay.1 * K x ay.2 + s) 0

theorem pair_cons (K : X → X → Q) (a : Q) (x : X) (xs ys : Combo X) :
    pair K ((a,x) :: xs) ys = a * row K x ys + pair K xs ys := rfl

theorem row_cons (K : X → X → Q) (x : X) (b : Q) (y : X) (ys : Combo X) :
    row K x ((b,y) :: ys) = b * K x y + row K x ys := rfl

@[simp] theorem pair_nil_right (K : X → X → Q) (xs : Combo X) : pair K xs [] = 0 := by
  induction xs with
  | nil => rfl
  | cons ax xs ih =>
    obtain ⟨a, x⟩ := ax
    rw [pair_cons, ih]
    show a * 0 + 0 = 0
    rat_ring

theorem pair_append_left (K : X → X → Q) (xs ys zs : Combo X) :
    pair K (xs ++ ys) zs = pair K xs zs + pair K ys zs := by
  induction xs with
  | nil => exact (Q.zero_add _).symm
  | cons ax xs ih =>
    obtain ⟨a, x⟩ := ax
    rw [List.cons_append, pair_cons, pair_cons, ih, Q.add_assoc]

theorem fold_append (K : X → X → Q) (x : X) (ys zs : Combo X) :
    row K x (ys ++ zs) = row K x ys + row K x zs := by
  induction ys with
  | nil => exact (Q.zero_add _).symm
  | cons ay ys ih =>
    obtain ⟨b, y⟩ := ay
    rw [List.cons_append, row_cons, row_cons, ih, Q.add_assoc]

theorem pair_append_right (K : X → X → Q) (xs ys zs : Combo X) :
    pair K xs (ys ++ zs) = pair K xs ys + pair K xs zs := by
  induction xs with
  | nil => exact (Q.add_zero _).symm
  | cons ax xs ih =>
    obtain ⟨a, x⟩ := ax
    rw [pair_cons, pair_cons, pair_cons, fold_append, ih]
    rat_ring

theorem pair_scale_left (K : X → X → Q) (t : Q) (xs ys : Combo X) :
    pair K (scale t xs) ys = t * pair K xs ys := by
  induction xs with
  | nil => exact (Q.mul_zero t).symm
  | cons ax xs ih =>
    obtain ⟨a, x⟩ := ax
    change pair K ((t * a, x) :: scale t xs) ys = _
    rw [pair_cons, pair_cons, ih]
    rat_ring

theorem fold_scale (K : X → X → Q) (x : X) (t : Q) (ys : Combo X) :
    row K x (scale t ys) = t * row K x ys := by
  induction ys with
  | nil => exact (Q.mul_zero t).symm
  | cons ay ys ih =>
    obtain ⟨b, y⟩ := ay
    change row K x ((t * b, y) :: scale t ys) = _
    rw [row_cons, row_cons, ih]
    rat_ring

theorem pair_scale_right (K : X → X → Q) (t : Q) (xs ys : Combo X) :
    pair K xs (scale t ys) = t * pair K xs ys := by
  induction xs with
  | nil => exact (Q.mul_zero t).symm
  | cons ax xs ih =>
    obtain ⟨a, x⟩ := ax
    rw [pair_cons, pair_cons, fold_scale, ih]
    rat_ring

theorem pair_single_left (K : X → X → Q) (a : Q) (x : X) (ys : Combo X) :
    pair K [(a,x)] ys = a * row K x ys := Q.add_zero _

theorem pair_single_symm (K : X → X → Q) (hs : Symmetric K)
    (a : Q) (x : X) (ys : Combo X) : pair K [(a,x)] ys = pair K ys [(a,x)] := by
  induction ys with
  | nil => rw [pair_nil_right]; rfl
  | cons ay ys ih =>
    obtain ⟨b, y⟩ := ay
    rw [pair_single_left] at ih ⊢
    rw [row_cons, pair_cons, ← ih, hs x y]
    show a * (b * K y x + row K x ys) = b * (a * K y x + 0) + a * row K x ys
    rat_ring

theorem pair_symm (K : X → X → Q) (hs : Symmetric K) (xs ys : Combo X) :
    pair K xs ys = pair K ys xs := by
  induction xs with
  | nil => exact (pair_nil_right K ys).symm
  | cons ax xs ih =>
    obtain ⟨a, x⟩ := ax
    have h := pair_append_right K ys [(a,x)] xs
    rw [List.singleton_append] at h
    rw [h, ← pair_single_symm K hs a x ys, pair_single_left, pair_cons, ih]

theorem null_pairing (K : X → X → Q) (hs : Symmetric K) (hp : KernelPSD K)
    (xs ys : Combo X) (hz : pair K xs xs = 0) : pair K xs ys = 0 := by
  apply affine_nonnegative_forall_forces_zero (pair K xs ys) (pair K ys ys)
  intro t
  have h := hp (scale t xs ++ ys)
  rw [pair_append_left, pair_append_right, pair_append_right, pair_scale_left,
    pair_scale_left, pair_scale_right, pair_scale_right, hz,
    pair_symm K hs ys xs] at h
  have he : t * (t * 0) + t * pair K xs ys + (t * pair K xs ys + pair K ys ys) =
      pair K ys ys + 2 * t * pair K xs ys := by rat_ring
  rw [he] at h
  exact h

theorem fold_push (K : X → X → Q) (S : X → X)
    (hc : ∀ x y, K (S x) (S y) = K x y) (x : X) (ys : Combo X) :
    row K (S x) (push S ys) = row K x ys := by
  induction ys with
  | nil => rfl
  | cons ay ys ih =>
    obtain ⟨b, y⟩ := ay
    change row K (S x) ((b, S y) :: push S ys) = _
    rw [row_cons, row_cons, hc, ih]

theorem pair_push (K : X → X → Q) (S : X → X)
    (hc : ∀ x y, K (S x) (S y) = K x y) (xs ys : Combo X) :
    pair K (push S xs) (push S ys) = pair K xs ys := by
  induction xs with
  | nil => rfl
  | cons ax xs ih =>
    obtain ⟨a, x⟩ := ax
    change pair K ((a, S x) :: push S xs) (push S ys) = _
    rw [pair_cons, pair_cons, fold_push K S hc, ih]

def iterate (S : X → X) : Nat → X → X
  | 0, x => x
  | n+1, x => S (iterate S n x)

theorem iterate_invariant (K : X → X → Q) (S : X → X)
    (hc : ∀ x y, K (S x) (S y) = K x y) (n : Nat) :
    ∀ x y, K (iterate S n x) (iterate S n y) = K x y := by
  induction n with
  | zero => intro x y; rfl
  | succ n ih => intro x y; rw [iterate, iterate, hc, ih]

theorem propagation_all_iterates (K : X → X → Q) (S : X → X)
    (hs : Symmetric K) (hp : KernelPSD K)
    (hc : ∀ x y, K (S x) (S y) = K x y)
    (xs : Combo X) (hz : pair K xs xs = 0) (n : Nat) (ys : Combo X) :
    pair K (push (iterate S n) xs) ys = 0 := by
  apply null_pairing K hs hp
  rw [pair_push K (iterate S n) (iterate_invariant K S hc n), hz]

/-- Explicit enlarged reference, not an assumed inequality about beta. -/
theorem finite_sum_reference (K : X → X → Q) (hs : Symmetric K) (hp : KernelPSD K)
    (xs : Combo X) (hz : pair K xs xs = 0) (y : X) :
    pair K xs [(1,y)] = 0 := null_pairing K hs hp xs [(1,y)] hz

def Radical (K : X → X → Q) (xs : Combo X) : Prop := ∀ ys, pair K xs ys = 0

theorem radical_iff_zero_quadratic (K : X → X → Q) (hs : Symmetric K)
    (hp : KernelPSD K) (xs : Combo X) : Radical K xs ↔ pair K xs xs = 0 := by
  constructor
  · intro h; exact h xs
  · intro h ys; exact null_pairing K hs hp xs ys h

/-- Direct presentation of F/N: equality is equality of every comparison.
The list presentation's additive/scalar relations are shown below. -/
def reportSetoid (K : X → X → Q) : Setoid (Combo X) where
  r xs ys := ∀ zs, pair K xs zs = pair K ys zs
  iseqv := ⟨fun _ _ => rfl, fun h z => (h z).symm, fun h g z => (h z).trans (g z)⟩

def H (K : X → X → Q) := Quotient (reportSetoid K)
def classOf (K : X → X → Q) (xs : Combo X) : H K := Quotient.mk _ xs
def zero (K : X → X → Q) : H K := classOf K []

theorem class_eq_iff (K : X → X → Q) (xs ys : Combo X) :
    classOf K xs = classOf K ys ↔ ∀ zs, pair K xs zs = pair K ys zs := by
  constructor
  · exact Quotient.exact
  · intro h; exact Quotient.sound (s := reportSetoid K) h

def add (K : X → X → Q) (u v : H K) : H K :=
  Quotient.liftOn₂ u v (fun xs ys => classOf K (xs ++ ys)) (by
    intro a b c d hab hcd
    apply Quotient.sound
    intro z
    rw [pair_append_left, pair_append_left, hab z, hcd z])

def smul (K : X → X → Q) (t : Q) (u : H K) : H K :=
  Quotient.liftOn u (fun xs => classOf K (scale t xs)) (by
    intro a b hab
    apply Quotient.sound
    intro z
    rw [pair_scale_left, pair_scale_left, hab z])

def form (K : X → X → Q) (hs : Symmetric K) (u v : H K) : Q :=
  Quotient.liftOn₂ u v (pair K) (by
    intro a b c d hab hcd
    calc pair K a b = pair K c b := hab b
         _ = pair K b c := pair_symm K hs c b
         _ = pair K d c := hcd c
         _ = pair K c d := pair_symm K hs d c)

theorem class_zero_iff (K : X → X → Q) (hs : Symmetric K) (hp : KernelPSD K)
    (xs : Combo X) : classOf K xs = zero K ↔ pair K xs xs = 0 := by
  rw [zero, class_eq_iff]
  constructor
  · intro h; exact h xs
  · intro h zs; exact null_pairing K hs hp xs zs h

theorem form_positive (K : X → X → Q) (hs : Symmetric K) (hp : KernelPSD K)
    (u : H K) : 0 ≤ form K hs u u := by
  induction u using Quotient.inductionOn with
  | _ xs => exact hp xs

theorem form_definite (K : X → X → Q) (hs : Symmetric K) (hp : KernelPSD K)
    (u : H K) : form K hs u u = 0 ↔ u = zero K := by
  induction u using Quotient.inductionOn with
  | _ xs => exact (class_zero_iff K hs hp xs).symm

def difference (xs ys : Combo X) : Combo X := xs ++ scale (-1) ys

theorem pair_difference (K : X → X → Q) (xs ys zs : Combo X) :
    pair K (difference xs ys) zs = pair K xs zs - pair K ys zs := by
  rw [difference, pair_append_left, pair_scale_left]
  rat_ring

theorem push_difference (S : X → X) (xs ys : Combo X) :
    push S (difference xs ys) = difference (push S xs) (push S ys) := by
  simp only [push, difference, scale, List.map_append, List.map_map, Function.comp_def]

theorem push_respects (K : X → X → Q) (S : X → X)
    (hs : Symmetric K) (hp : KernelPSD K)
    (hc : ∀ x y, K (S x) (S y) = K x y)
    (xs ys : Combo X) (he : ∀ z, pair K xs z = pair K ys z) :
    ∀ z, pair K (push S xs) z = pair K (push S ys) z := by
  have hz : pair K (difference xs ys) (difference xs ys) = 0 := by
    rw [pair_difference, he, Q.sub_self]
  have hq : pair K (push S (difference xs ys)) (push S (difference xs ys)) = 0 := by
    rw [pair_push K S hc, hz]
  intro z
  have hpz := null_pairing K hs hp _ z hq
  rw [push_difference, pair_difference] at hpz
  exact Q.eq_of_sub_eq_zero hpz

def action (K : X → X → Q) (S : X → X) (hs : Symmetric K) (hp : KernelPSD K)
    (hc : ∀ x y, K (S x) (S y) = K x y) (u : H K) : H K :=
  Quotient.liftOn u (fun xs => classOf K (push S xs)) (by
    intro a b hab
    apply Quotient.sound
    exact push_respects K S hs hp hc a b hab)

theorem action_isometric (K : X → X → Q) (S : X → X)
    (hs : Symmetric K) (hp : KernelPSD K) (hc : ∀ x y, K (S x) (S y) = K x y)
    (u v : H K) : form K hs (action K S hs hp hc u) (action K S hs hp hc v) = form K hs u v := by
  induction u using Quotient.inductionOn with
  | _ xs => induction v using Quotient.inductionOn with
    | _ ys => exact pair_push K S hc xs ys

theorem action_injective (K : X → X → Q) (S : X → X)
    (hs : Symmetric K) (hp : KernelPSD K) (hc : ∀ x y, K (S x) (S y) = K x y)
    (u v : H K) (he : action K S hs hp hc u = action K S hs hp hc v) : u = v := by
  induction u using Quotient.inductionOn with
  | _ xs => induction v using Quotient.inductionOn with
    | _ ys =>
      apply Quotient.sound
      intro z
      have hh := Quotient.exact he
      have hz : pair K (difference xs ys) (difference xs ys) = 0 := by
        have h1 := hh (push S (difference xs ys))
        rw [pair_push K S hc, pair_push K S hc] at h1
        rw [pair_difference, h1, Q.sub_self]
      have h := null_pairing K hs hp (difference xs ys) z hz
      rw [pair_difference] at h
      exact Q.eq_of_sub_eq_zero h

theorem action_add (K : X → X → Q) (S : X → X)
    (hs : Symmetric K) (hp : KernelPSD K) (hc : ∀ x y, K (S x) (S y) = K x y)
    (u v : H K) : action K S hs hp hc (add K u v) =
      add K (action K S hs hp hc u) (action K S hs hp hc v) := by
  induction u using Quotient.inductionOn with
  | _ xs => induction v using Quotient.inductionOn with
    | _ ys =>
      change classOf K (push S (xs ++ ys)) = classOf K (push S xs ++ push S ys)
      rw [push, push, push, List.map_append]

theorem action_smul (K : X → X → Q) (S : X → X)
    (hs : Symmetric K) (hp : KernelPSD K) (hc : ∀ x y, K (S x) (S y) = K x y)
    (t : Q) (u : H K) : action K S hs hp hc (smul K t u) = smul K t (action K S hs hp hc u) := by
  induction u using Quotient.inductionOn with
  | _ xs =>
    change classOf K (push S (scale t xs)) = classOf K (scale t (push S xs))
    simp only [push, scale, List.map_map, Function.comp_def]

/-- The list presentation supplies the ordinary rational vector-space laws. -/
theorem add_assoc (K : X → X → Q) (u v w : H K) :
    add K (add K u v) w = add K u (add K v w) := by
  induction u using Quotient.inductionOn with
  | _ xs => induction v using Quotient.inductionOn with
    | _ ys => induction w using Quotient.inductionOn with
      | _ zs => exact congrArg (classOf K) (List.append_assoc xs ys zs)

theorem add_comm (K : X → X → Q) (u v : H K) : add K u v = add K v u := by
  induction u using Quotient.inductionOn with
  | _ xs => induction v using Quotient.inductionOn with
    | _ ys =>
      apply Quotient.sound; intro z
      rw [pair_append_left, pair_append_left, Q.add_comm]

theorem add_zero (K : X → X → Q) (u : H K) : add K u (zero K) = u := by
  induction u using Quotient.inductionOn with
  | _ xs => exact congrArg (classOf K) (List.append_nil xs)

theorem add_neg (K : X → X → Q) (u : H K) : add K u (smul K (-1) u) = zero K := by
  induction u using Quotient.inductionOn with
  | _ xs =>
    apply Quotient.sound; intro z
    show pair K (xs ++ scale (-1) xs) z = pair K [] z
    rw [pair_append_left, pair_scale_left]
    show pair K xs z + -1 * pair K xs z = 0
    rat_ring

theorem smul_one (K : X → X → Q) (u : H K) : smul K 1 u = u := by
  induction u using Quotient.inductionOn with
  | _ xs => apply Quotient.sound; intro z; rw [pair_scale_left, Q.one_mul]

theorem smul_mul (K : X → X → Q) (s t : Q) (u : H K) :
    smul K (s*t) u = smul K s (smul K t u) := by
  induction u using Quotient.inductionOn with
  | _ xs =>
    apply Quotient.sound; intro z
    show pair K (scale (s*t) xs) z = pair K (scale s (scale t xs)) z
    rw [pair_scale_left, pair_scale_left, pair_scale_left, Q.mul_assoc]

theorem smul_add (K : X → X → Q) (t : Q) (u v : H K) :
    smul K t (add K u v) = add K (smul K t u) (smul K t v) := by
  induction u using Quotient.inductionOn with
  | _ xs => induction v using Quotient.inductionOn with
    | _ ys =>
      apply Quotient.sound; intro z
      show pair K (scale t (xs ++ ys)) z = pair K (scale t xs ++ scale t ys) z
      rw [pair_scale_left, pair_append_left, pair_append_left, pair_scale_left,
        pair_scale_left, Q.mul_add]

theorem add_smul (K : X → X → Q) (s t : Q) (u : H K) :
    smul K (s+t) u = add K (smul K s u) (smul K t u) := by
  induction u using Quotient.inductionOn with
  | _ xs =>
    apply Quotient.sound; intro z
    show pair K (scale (s+t) xs) z = pair K (scale s xs ++ scale t xs) z
    rw [pair_scale_left, pair_append_left, pair_scale_left, pair_scale_left, Q.add_mul]

theorem form_symmetric (K : X → X → Q) (hs : Symmetric K) (u v : H K) :
    form K hs u v = form K hs v u := by
  induction u using Quotient.inductionOn with
  | _ xs => induction v using Quotient.inductionOn with
    | _ ys => exact pair_symm K hs xs ys

theorem form_add (K : X → X → Q) (hs : Symmetric K) (u v w : H K) :
    form K hs (add K u v) w = form K hs u w + form K hs v w := by
  induction u using Quotient.inductionOn with
  | _ xs => induction v using Quotient.inductionOn with
    | _ ys => induction w using Quotient.inductionOn with
      | _ zs => exact pair_append_left K xs ys zs

theorem form_smul (K : X → X → Q) (hs : Symmetric K) (t : Q) (u v : H K) :
    form K hs (smul K t u) v = t * form K hs u v := by
  induction u using Quotient.inductionOn with
  | _ xs => induction v using Quotient.inductionOn with
    | _ ys => exact pair_scale_left K t xs ys

def sumOn (is : List I) (f : I → Q) : Q := is.foldr (fun i s => f i + s) 0
def sumFin (n : Nat) (f : Fin n → Q) : Q := sumOn (List.ofFn id) f

theorem sumOn_cons (i : I) (is : List I) (f : I → Q) :
    sumOn (i :: is) f = f i + sumOn is f := rfl

theorem sumOn_add (is : List I) (f g : I → Q) :
    sumOn is (fun i => f i + g i) = sumOn is f + sumOn is g := by
  induction is with
  | nil => exact (Q.add_zero 0).symm
  | cons i is ih => rw [sumOn_cons, sumOn_cons, sumOn_cons, ih]; rat_ring

theorem sumOn_mul (is : List I) (f : I → Q) (t : Q) :
    sumOn is (fun i => t * f i) = t * sumOn is f := by
  induction is with
  | nil => exact (Q.mul_zero t).symm
  | cons i is ih => rw [sumOn_cons, sumOn_cons, ih, Q.mul_add]

theorem sumOn_zero (is : List I) : sumOn is (fun _ => 0) = 0 := by
  induction is with
  | nil => rfl
  | cons i is ih => rw [sumOn_cons, ih, Q.add_zero]

theorem sumOn_congr (is : List I) (f g : I → Q) (h : ∀ i, f i = g i) :
    sumOn is f = sumOn is g := congrArg (sumOn is) (funext h)

def indexed (x : Fin m → X) (a : Fin m → Q) : Combo X :=
  (List.ofFn id).map (fun i => (a i, x i))

theorem pair_map (K : X → X → Q) (is : List I) (x : I → X) (a : I → Q) (ys : Combo X) :
    pair K (is.map (fun i => (a i, x i))) ys =
    sumOn is (fun i => a i * row K (x i) ys) := by
  induction is with
  | nil => rfl
  | cons i is ih => rw [List.map_cons, pair_cons, ih]; rfl

theorem row_map (K : X → X → Q) (x : X) (js : List J) (y : J → X) (b : J → Q) :
    row K x (js.map (fun j => (b j, y j))) = sumOn js (fun j => b j * K x (y j)) := by
  induction js with
  | nil => rfl
  | cons j js ih => rw [List.map_cons, row_cons, ih]; rfl

theorem pair_indexed (K : X → X → Q) (x : Fin m → X) (a : Fin m → Q)
    (y : Fin n → X) (b : Fin n → Q) :
    pair K (indexed x a) (indexed y b) =
    sumFin m (fun i => sumFin n (fun j => a i * b j * K (x i) (y j))) := by
  rw [indexed, pair_map]
  unfold sumFin
  apply sumOn_congr
  intro i
  rw [indexed, row_map, ← sumOn_mul]
  apply sumOn_congr
  intro j
  rat_ring

theorem psd_iff_indexed (K : X → X → Q) : KernelPSD K ↔
    ∀ (m : Nat) (x : Fin m → X) (a : Fin m → Q),
      0 ≤ sumFin m (fun i => sumFin m (fun j => a i * a j * K (x i) (x j))) := by
  constructor
  · intro hp m x a; rw [← pair_indexed]; exact hp _
  · intro hp xs
    have h := hp xs.length (fun i => xs[i.val].2) (fun i => xs[i.val].1)
    rw [← pair_indexed] at h
    have he : indexed (fun i : Fin xs.length => xs[i.val].2) (fun i => xs[i.val].1) = xs := by
      simp only [indexed, List.map_ofFn, Function.comp_def, id_eq]
      exact List.ofFn_getElem
    rw [he] at h
    exact h

theorem pair_reference_map (K : X → X → Q) (is : List I) (x : I → X) (a : I → Q) (y : X) :
    pair K (is.map (fun i => (a i, x i))) [(1,y)] = sumOn is (fun i => a i * K (x i) y) := by
  rw [pair_map]
  apply sumOn_congr
  intro i
  show a i * (1 * K (x i) y + 0) = a i * K (x i) y
  rw [Q.one_mul, Q.add_zero]

theorem indexed_propagation (K : X → X → Q) (S : X → X)
    (hs : Symmetric K) (hp : KernelPSD K) (hc : ∀ x y, K (S x) (S y) = K x y)
    (x : Fin m → X) (a : Fin m → Q)
    (hz : sumFin m (fun i => sumFin m (fun j => a i * a j * K (x i) (x j))) = 0)
    (n : Nat) (y : X) : sumFin m (fun i => a i * K (iterate S n (x i)) y) = 0 := by
  have h := propagation_all_iterates K S hs hp hc (indexed x a) (by rw [pair_indexed]; exact hz) n [(1,y)]
  simp only [push, indexed, List.map_map, Function.comp_def] at h
  rw [pair_reference_map] at h
  exact h

theorem references_radical (K : X → X → Q) (hs : Symmetric K) (xs : Combo X)
    (h : ∀ y, pair K xs [(1,y)] = 0) : Radical K xs := by
  intro ys
  rw [pair_symm K hs]
  induction ys with
  | nil => rfl
  | cons ay ys ih =>
    obtain ⟨b, y⟩ := ay
    have hy := h y
    rw [pair_symm K hs, pair_cons] at hy
    rw [pair_cons, ih]
    have hr : row K y xs = 0 := by
      have he : 1 * row K y xs + pair K [] xs = row K y xs := by
        rw [Q.one_mul]; exact Q.add_zero _
      rw [← he]; exact hy
    rw [hr, Q.mul_zero, Q.add_zero]

/-- K a, expressed by exact column sums. Symmetry identifies this with
the comparison of the combination a against the reference y. -/
def matVec (K : Fin m → Fin m → Q) (a : Fin m → Q) (y : Fin m) : Q :=
  sumFin m (fun i => a i * K i y)

/-- (K J) a: column i of KJ is column S(i) of K. Multiple preimages
contribute separate summands, hence add rather than overwrite. -/
def afterVec (K : Fin m → Fin m → Q) (S : Fin m → Fin m)
    (a : Fin m → Q) (y : Fin m) : Q := sumFin m (fun i => a i * K (S i) y)

def gram (K : Fin m → Fin m → Q) (a : Fin m → Q) : Q :=
  sumFin m (fun i => sumFin m (fun j => a i * a j * K i j))

theorem zero_quadratic_iff_kernel (K : Fin m → Fin m → Q) (hs : Symmetric K) (hp : KernelPSD K)
    (a : Fin m → Q) : gram K a = 0 ↔ ∀ y, matVec K a y = 0 := by
  have he : gram K a = pair K (indexed id a) (indexed id a) := (pair_indexed K id a id a).symm
  have hr (y : Fin m) : matVec K a y = pair K (indexed id a) [(1,y)] := by
    rw [indexed, pair_reference_map]; rfl
  constructor
  · intro h y; rw [hr]; exact finite_sum_reference K hs hp _ (he ▸ h) y
  · intro h; rw [he]; exact references_radical K hs _ (fun y => (hr y) ▸ h y) _

theorem finite_matrix_criterion (K : Fin m → Fin m → Q) (S : Fin m → Fin m)
    (hs : Symmetric K) (hp : KernelPSD K) :
    (∀ a, gram K a = 0 → ∀ y, afterVec K S a y = 0) ↔
    (∀ a, (∀ y, matVec K a y = 0) → ∀ y, afterVec K S a y = 0) := by
  constructor
  · intro h a ha; exact h a ((zero_quadratic_iff_kernel K hs hp a).mpr ha)
  · intro h a ha; exact h a ((zero_quadratic_iff_kernel K hs hp a).mp ha)

theorem sumOn_swap (is : List I) (js : List J) (f : I → J → Q) :
    sumOn is (fun i => sumOn js (f i)) = sumOn js (fun j => sumOn is (fun i => f i j)) := by
  induction is with
  | nil => exact (sumOn_zero js).symm
  | cons i is ih =>
    change sumOn js (f i) + sumOn is (fun k => sumOn js (f k)) =
      sumOn js (fun j => f i j + sumOn is (fun k => f k j))
    rw [sumOn_add, ih]

def combineVectors (basis : Fin r → Fin m → Q) (c : Fin r → Q) (i : Fin m) : Q :=
  sumFin r (fun j => c j * basis j i)

theorem after_combine (K : Fin m → Fin m → Q) (S : Fin m → Fin m)
    (basis : Fin r → Fin m → Q) (c : Fin r → Q) (y : Fin m) :
    afterVec K S (combineVectors basis c) y = sumFin r (fun j => c j * afterVec K S (basis j) y) := by
  simp only [afterVec, combineVectors, sumFin]
  have hm (i : Fin m) : sumOn (List.ofFn id) (fun j => c j * basis j i) * K (S i) y =
      sumOn (List.ofFn id) (fun j => c j * (basis j i * K (S i) y)) := by
    rw [Q.mul_comm, ← sumOn_mul]
    apply sumOn_congr; intro j; rat_ring
  rw [sumOn_congr _ _ _ hm, sumOn_swap]
  apply sumOn_congr; intro j
  exact sumOn_mul _ _ _

/-- Completeness is an explicit spanning premise, not inferred from a supplied
list. Rust independently checks rank, membership and independence. -/
theorem complete_basis_criterion (K : Fin m → Fin m → Q) (S : Fin m → Fin m)
    (basis : Fin r → Fin m → Q)
    (members : ∀ j y, matVec K (basis j) y = 0)
    (complete : ∀ a, (∀ y, matVec K a y = 0) → ∃ c, a = combineVectors basis c) :
    (∀ a, (∀ y, matVec K a y = 0) → ∀ y, afterVec K S a y = 0) ↔
    (∀ j y, afterVec K S (basis j) y = 0) := by
  constructor
  · intro h j; exact h (basis j) (members j)
  · intro h a ha y
    obtain ⟨c, rfl⟩ := complete a ha
    rw [after_combine, sumFin, sumOn_congr _ _ (fun _ => 0) (fun j => by rw [h j y, Q.mul_zero])]
    exact sumOn_zero _

theorem sumFin_succ (f : Fin (n+1) → Q) :
    sumFin (n+1) f = f 0 + sumFin n (fun i => f i.succ) := by
  unfold sumFin sumOn
  rw [List.ofFn_succ]
  simp only [id_eq, List.foldr_cons]
  congr 1
  have he : List.ofFn (fun i : Fin n => i.succ) = (List.ofFn id).map Fin.succ :=
    (List.map_ofFn (f := id) (g := Fin.succ)).symm
  rw [he, List.foldr_map]

theorem sumFin_select (f : Fin n → Q) (i : Fin n) :
    sumFin n (fun j => if i = j then f j else 0) = f i := by
  induction n with
  | zero => exact Fin.elim0 i
  | succ n ih =>
    rw [sumFin_succ]
    refine Fin.cases ?_ (fun k => ?_) i
    · have hn (j : Fin n) : (0 : Fin (n+1)) ≠ j.succ := fun h => Fin.succ_ne_zero j h.symm
      simp only [↓reduceIte, hn, sumFin]
      rw [sumOn_zero, Q.add_zero]
    · simp only [Fin.succ_ne_zero, ↓reduceIte, Fin.succ_inj, Q.zero_add]
      exact ih (fun j => f j.succ) k

def pushVector (S : Fin m → Fin m) (a : Fin m → Q) (j : Fin m) : Q :=
  sumFin m (fun i => if S i = j then a i else 0)

theorem matVec_pushVector (K : Fin m → Fin m → Q) (S : Fin m → Fin m)
    (a : Fin m → Q) (y : Fin m) : matVec K (pushVector S a) y = afterVec K S a y := by
  unfold matVec pushVector afterVec sumFin
  have hm (j : Fin m) : sumOn (List.ofFn id) (fun i => if S i = j then a i else 0) * K j y =
      sumOn (List.ofFn id) (fun i => if S i = j then a i * K j y else 0) := by
    rw [Q.mul_comm, ← sumOn_mul]
    apply sumOn_congr; intro i
    split
    · exact Q.mul_comm _ _
    · exact Q.mul_zero _
  rw [sumOn_congr _ _ _ hm, sumOn_swap]
  apply sumOn_congr; intro i
  exact sumFin_select (fun j => a i * K j y) (S i)

theorem descent_all_iterates (K : Fin m → Fin m → Q) (S : Fin m → Fin m)
    (hd : ∀ a, (∀ y, matVec K a y = 0) → ∀ y, afterVec K S a y = 0)
    (a : Fin m → Q) (ha : ∀ y, matVec K a y = 0) (n : Nat) :
    ∀ y, matVec K (iterate (pushVector S) n a) y = 0 := by
  induction n with
  | zero => exact ha
  | succ n ih => intro y; rw [iterate, matVec_pushVector]; exact hd _ ih y

/-- An infinite carrier matters: the successor pushforward cannot reach e₀.
This is an infinite quantifier over arbitrary finite combinations, not a
truncated finite-matrix simulation. -/
def delta (i j : Nat) : Q := if i = j then 1 else 0

theorem successor_zero_report (xs : Combo Nat) : pair delta (push Nat.succ xs) [(1,0)] = 0 := by
  induction xs with
  | nil => rfl
  | cons ax xs ih =>
    obtain ⟨a, x⟩ := ax
    change pair delta ((a, x.succ) :: push Nat.succ xs) [(1,0)] = 0
    rw [pair_cons, ih]
    have hd : delta x.succ 0 = 0 := if_neg (Nat.succ_ne_zero x)
    show a * (1 * delta x.succ 0 + 0) + 0 = 0
    rw [hd]
    rat_ring

theorem infinite_shift_misses_initial_class (xs : Combo Nat) :
    classOf delta (push Nat.succ xs) ≠ classOf delta [(1,0)] := by
  intro h
  have he := (class_eq_iff delta _ _).mp h [(1,0)]
  rw [successor_zero_report] at he
  have h1 : pair delta [(1,0)] [(1,0)] = 1 := by
    show 1 * (1 * delta 0 0 + 0) + 0 = 1
    have hd : delta 0 0 = 1 := if_pos rfl
    rw [hd]
    rat_ring
  rw [h1] at he
  exact absurd he (by decide)

theorem iterate_succ_input (S : X → X) (n : Nat) (x : X) :
    iterate S n (S x) = S (iterate S n x) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [iterate, iterate, ih]

theorem recurrence_initial_null (K : X → X → Q) (hs : Symmetric K)
    (x₀ x₁ x₂ : X) (c : Q)
    (h₀ : K x₀ x₀ = 1) (h₁ : K x₁ x₁ = 1) (h₂ : K x₂ x₂ = 1)
    (h₀₁ : K x₀ x₁ = c) (h₁₂ : K x₁ x₂ = c) (h₀₂ : K x₀ x₂ = 2*c*c-1) :
    pair K [(1,x₂),(-2*c,x₁),(1,x₀)] [(1,x₂),(-2*c,x₁),(1,x₀)] = 0 := by
  show 1 * (1 * K x₂ x₂ + (-2*c * K x₂ x₁ + (1 * K x₂ x₀ + 0))) +
      (-2*c * (1 * K x₁ x₂ + (-2*c * K x₁ x₁ + (1 * K x₁ x₀ + 0))) +
      (1 * (1 * K x₀ x₂ + (-2*c * K x₀ x₁ + (1 * K x₀ x₀ + 0))) + 0)) = 0
  rw [hs x₂ x₁, hs x₂ x₀, hs x₁ x₀, h₀, h₁, h₂, h₀₁, h₁₂, h₀₂]
  rw [Q.two_mul]
  rat_ring

theorem recurrence_all_iterates (K : X → X → Q) (S : X → X)
    (hs : Symmetric K) (hp : KernelPSD K) (hc : ∀ x y, K (S x) (S y) = K x y)
    (x₀ : X) (c : Q)
    (h₀ : K x₀ x₀ = 1) (h₀₁ : K x₀ (S x₀) = c)
    (h₀₂ : K x₀ (S (S x₀)) = 2*c*c-1) (n : Nat) (y : X) :
    K y (iterate S (n+2) x₀) = 2*c*K y (iterate S (n+1) x₀) - K y (iterate S n x₀) := by
  have hz := recurrence_initial_null K hs x₀ (S x₀) (S (S x₀)) c h₀
    (by rw [hc]; exact h₀) (by rw [hc, hc]; exact h₀)
    h₀₁ (by rw [hc]; exact h₀₁) h₀₂
  have h := propagation_all_iterates K S hs hp hc _ hz n [(1,y)]
  have hu : pair K (push (iterate S n) [(1, S (S x₀)), (-2*c, S x₀), (1, x₀)]) [(1,y)] =
      1 * (1 * K (iterate S n (S (S x₀))) y + 0) +
      (-2*c * (1 * K (iterate S n (S x₀)) y + 0) +
      (1 * (1 * K (iterate S n x₀) y + 0) + 0)) := rfl
  rw [hu] at h
  simp only [iterate_succ_input] at h
  rw [hs (S (S (iterate S n x₀))) y, hs (S (iterate S n x₀)) y,
    hs (iterate S n x₀) y] at h
  show K y (S (S (iterate S n x₀))) = 2*c*K y (S (iterate S n x₀)) - K y (iterate S n x₀)
  apply Q.eq_of_sub_eq_zero
  rw [← h, Q.two_mul]
  rat_ring

theorem third_comparison (K : X → X → Q) (S : X → X)
    (hs : Symmetric K) (hp : KernelPSD K) (hc : ∀ x y, K (S x) (S y) = K x y)
    (x₀ : X) (c : Q) (h₀ : K x₀ x₀ = 1) (h₀₁ : K x₀ (S x₀) = c)
    (h₀₂ : K x₀ (S (S x₀)) = 2*c*c-1) : K x₀ (S (S (S x₀))) = 4*c*c*c-3*c := by
  have h := recurrence_all_iterates K S hs hp hc x₀ c h₀ h₀₁ h₀₂ 1 x₀
  have e3 : iterate S (1+2) x₀ = S (S (S x₀)) := rfl
  have e2 : iterate S (1+1) x₀ = S (S x₀) := rfl
  have e1 : iterate S 1 x₀ = S x₀ := rfl
  rw [e3, e2, e1] at h
  rw [h, h₀₂, h₀₁]
  have h4 : (4 : Q) = 2 + 2 := by decide
  have h3 : (3 : Q) = 2 + 1 := by decide
  rw [h4, h3, Q.two_mul]
  rat_ring

theorem groq_arithmetic_correction (g h : Q) (hh : h ≠ 0) :
    2*(-g/(2*h))*g + (-g/(2*h))*(-g/(2*h))*h = -3*g*g/(4*h) := by
  have h2 : (2 : Q) * h ≠ 0 := Q.mul_ne_zero (by decide) hh
  have h4 : (4 : Q) * h ≠ 0 := Q.mul_ne_zero (by decide) hh
  apply (Q.eq_div_iff h4).mpr
  generalize ht : -g/(2*h) = t
  have hth : t * (2 * h) = -g := by rw [← ht]; exact Q.div_mul_cancel h2
  have h4e : (4 : Q) * h = 2 * (2 * h) := by
    have : (4 : Q) = 2 * 2 := by decide
    rw [this, Q.mul_assoc]
  have h3 : (3 : Q) = 2 + 1 := by decide
  rw [h4e]
  calc (2*t*g + t*t*h) * (2 * (2*h))
      = 2 * (t*(2*h)) * g * 2 + (t*(2*h)) * (t*(2*h)) := by rat_ring
    _ = 2 * (-g) * g * 2 + (-g) * (-g) := by rw [hth]
    _ = -3*g*g := by rw [h3, Q.two_mul]; rat_ring

/-- No sampled coefficient grid: every symmetric normalized two-label kernel
is invariant under every injective (hence bijective) label operation. -/
theorem normalized_two_invariant (K : Fin 2 → Fin 2 → Q) (hs : Symmetric K)
    (hn : ∀ i, K i i = 1) (S : Fin 2 → Fin 2)
    (hinj : ∀ i j, S i = S j → i = j) (i j : Fin 2) : K (S i) (S j) = K i j := by
  by_cases hij : i = j
  · subst hij; rw [hn, hn]
  · have hs' : S i ≠ S j := fun h => hij (hinj i j h)
    have two (a b : Fin 2) (hab : a ≠ b) : K a b = K 0 1 := by
      match a, b with
      | ⟨0, _⟩, ⟨0, _⟩ => exact absurd rfl hab
      | ⟨0, _⟩, ⟨1, _⟩ => rfl
      | ⟨1, _⟩, ⟨0, _⟩ => exact hs 1 0
      | ⟨1, _⟩, ⟨1, _⟩ => exact absurd rfl hab
      | ⟨n+2, hn⟩, _ => exact absurd hn (by omega)
      | _, ⟨n+2, hn⟩ => exact absurd hn (by omega)
    rw [two (S i) (S j) hs', two i j hij]

#print axioms psd_iff_indexed
#print axioms form_definite
#print axioms action_add
#print axioms action_smul
#print axioms affine_nonnegative_forall_forces_zero
#print axioms null_pairing
#print axioms indexed_propagation
#print axioms radical_iff_zero_quadratic
#print axioms action_injective
#print axioms action_isometric
#print axioms finite_matrix_criterion
#print axioms complete_basis_criterion
#print axioms matVec_pushVector
#print axioms descent_all_iterates
#print axioms infinite_shift_misses_initial_class
#print axioms recurrence_all_iterates
#print axioms third_comparison
#print axioms normalized_two_invariant
#print axioms groq_arithmetic_correction

end ComparisonPropagation
