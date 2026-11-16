import Std
import Init.Grind.Ordered.Rat

/-!
Exact comparison propagation, over core `Rat`. Finite combinations are lists
of coefficient/label pairs: repetitions and zero coefficients are permitted.
No completion or physical state-space premise is used.
-/
namespace ComparisonPropagation
attribute [local simp] Rat.zero_add Rat.add_zero Rat.zero_mul Rat.mul_zero Rat.one_mul Rat.mul_one

theorem affine_nonnegative_forall_forces_zero (beta gamma : Rat)
    (h : ∀ t : Rat, 0 ≤ gamma + 2 * t * beta) : beta = 0 := by
  by_cases hn : beta = 0
  · exact hn
  apply False.elim
  have hh := h (-(gamma + 1) / (2 * beta))
  have he : gamma + 2 * (-(gamma + 1) / (2 * beta)) * beta = -1 := by
    grind
  rw [he] at hh
  contradiction

abbrev Combo (X : Type u) := List (Rat × X)

def pair (K : X → X → Rat) : Combo X → Combo X → Rat
  | [], _ => 0
  | (a,x) :: xs, ys => a * ys.foldr (fun ay s => ay.1 * K x ay.2 + s) 0 + pair K xs ys

def scale (t : Rat) (xs : Combo X) : Combo X := xs.map (fun ax => (t * ax.1, ax.2))
def push (S : X → X) (xs : Combo X) : Combo X := xs.map (fun ax => (ax.1, S ax.2))
def KernelPSD (K : X → X → Rat) : Prop := ∀ xs : Combo X, 0 ≤ pair K xs xs
def Symmetric (K : X → X → Rat) : Prop := ∀ x y, K x y = K y x

@[simp] theorem pair_nil_right (K : X → X → Rat) (xs : Combo X) : pair K xs [] = 0 := by
  induction xs with
  | nil => rfl
  | cons ax xs ih => simp [pair, ih]

theorem pair_append_left (K : X → X → Rat) (xs ys zs : Combo X) :
    pair K (xs ++ ys) zs = pair K xs zs + pair K ys zs := by
  induction xs with
  | nil => simp [pair]
  | cons ax xs ih => simp [pair, ih, Rat.add_assoc]

theorem fold_append (K : X → X → Rat) (x : X) (ys zs : Combo X) :
    (ys ++ zs).foldr (fun ay s => ay.1 * K x ay.2 + s) 0 =
    ys.foldr (fun ay s => ay.1 * K x ay.2 + s) 0 +
    zs.foldr (fun ay s => ay.1 * K x ay.2 + s) 0 := by
  induction ys with
  | nil => simp
  | cons ay ys ih => simp [ih, Rat.add_assoc]

theorem pair_append_right (K : X → X → Rat) (xs ys zs : Combo X) :
    pair K xs (ys ++ zs) = pair K xs ys + pair K xs zs := by
  induction xs with
  | nil => simp [pair]
  | cons ax xs ih => simp only [pair, fold_append, ih]; grind

theorem pair_scale_left (K : X → X → Rat) (t : Rat) (xs ys : Combo X) :
    pair K (scale t xs) ys = t * pair K xs ys := by
  induction xs with
  | nil => simp [scale, pair]
  | cons ax xs ih => simp only [scale, List.map_cons, pair] at *; grind

theorem fold_scale (K : X → X → Rat) (x : X) (t : Rat) (ys : Combo X) :
    (scale t ys).foldr (fun ay s => ay.1 * K x ay.2 + s) 0 =
    t * ys.foldr (fun ay s => ay.1 * K x ay.2 + s) 0 := by
  induction ys with
  | nil => simp [scale]
  | cons ay ys ih => simp only [scale, List.map_cons, List.foldr_cons] at *; grind

theorem pair_scale_right (K : X → X → Rat) (t : Rat) (xs ys : Combo X) :
    pair K xs (scale t ys) = t * pair K xs ys := by
  induction xs with
  | nil => simp [pair]
  | cons ax xs ih => simp only [pair, fold_scale, ih]; grind

theorem pair_single_left (K : X → X → Rat) (a : Rat) (x : X) (ys : Combo X) :
    pair K [(a,x)] ys = a * ys.foldr (fun ay s => ay.1 * K x ay.2 + s) 0 := by
  simp [pair]

theorem pair_single_symm (K : X → X → Rat) (hs : Symmetric K)
    (a : Rat) (x : X) (ys : Combo X) : pair K [(a,x)] ys = pair K ys [(a,x)] := by
  induction ys with
  | nil => simp [pair]
  | cons ay ys ih =>
    simp only [List.foldr_cons, pair, List.foldr_nil, Rat.add_zero] at *
    have hh := hs x ay.2
    grind

theorem pair_symm (K : X → X → Rat) (hs : Symmetric K) (xs ys : Combo X) :
    pair K xs ys = pair K ys xs := by
  induction xs with
  | nil => simp [pair]
  | cons ax xs ih =>
    have h := pair_append_right K ys [ax] xs
    have hh := pair_single_symm K hs ax.1 ax.2 ys
    simp only [List.singleton_append, pair_single_left] at h hh
    simp only [pair]
    rw [h, ← hh, ← ih]

theorem null_pairing (K : X → X → Rat) (hs : Symmetric K) (hp : KernelPSD K)
    (xs ys : Combo X) (hz : pair K xs xs = 0) : pair K xs ys = 0 := by
  apply affine_nonnegative_forall_forces_zero (pair K xs ys) (pair K ys ys)
  intro t
  have h := hp (scale t xs ++ ys)
  simp only [pair_append_left, pair_append_right, pair_scale_left, pair_scale_right] at h
  rw [hz, pair_symm K hs ys xs] at h
  grind

theorem fold_push (K : X → X → Rat) (S : X → X)
    (hc : ∀ x y, K (S x) (S y) = K x y) (x : X) (ys : Combo X) :
    (push S ys).foldr (fun ay s => ay.1 * K (S x) ay.2 + s) 0 =
    ys.foldr (fun ay s => ay.1 * K x ay.2 + s) 0 := by
  induction ys with
  | nil => rfl
  | cons ay ys ih => simp only [push, List.map_cons, List.foldr_cons] at *; rw [hc, ih]

theorem pair_push (K : X → X → Rat) (S : X → X)
    (hc : ∀ x y, K (S x) (S y) = K x y) (xs ys : Combo X) :
    pair K (push S xs) (push S ys) = pair K xs ys := by
  induction xs with
  | nil => rfl
  | cons ax xs ih =>
    change ax.1 * _ + pair K (push S xs) (push S ys) = ax.1 * _ + pair K xs ys
    rw [fold_push K S hc, ih]

def iterate (S : X → X) : Nat → X → X
  | 0, x => x
  | n+1, x => S (iterate S n x)

theorem iterate_invariant (K : X → X → Rat) (S : X → X)
    (hc : ∀ x y, K (S x) (S y) = K x y) (n : Nat) :
    ∀ x y, K (iterate S n x) (iterate S n y) = K x y := by
  induction n with
  | zero => intro x y; rfl
  | succ n ih => intro x y; simp [iterate, hc, ih]

theorem propagation_all_iterates (K : X → X → Rat) (S : X → X)
    (hs : Symmetric K) (hp : KernelPSD K)
    (hc : ∀ x y, K (S x) (S y) = K x y)
    (xs : Combo X) (hz : pair K xs xs = 0) (n : Nat) (ys : Combo X) :
    pair K (push (iterate S n) xs) ys = 0 := by
  apply null_pairing K hs hp
  rw [pair_push K (iterate S n) (iterate_invariant K S hc n), hz]

/-- Explicit enlarged reference, not an assumed inequality about beta. -/
theorem finite_sum_reference (K : X → X → Rat) (hs : Symmetric K) (hp : KernelPSD K)
    (xs : Combo X) (hz : pair K xs xs = 0) (y : X) :
    pair K xs [(1,y)] = 0 := null_pairing K hs hp xs [(1,y)] hz

def Radical (K : X → X → Rat) (xs : Combo X) : Prop := ∀ ys, pair K xs ys = 0

theorem radical_iff_zero_quadratic (K : X → X → Rat) (hs : Symmetric K)
    (hp : KernelPSD K) (xs : Combo X) : Radical K xs ↔ pair K xs xs = 0 := by
  constructor
  · intro h; exact h xs
  · intro h ys; exact null_pairing K hs hp xs ys h

/-- Direct presentation of F/N: equality is equality of every comparison.
The list presentation's additive/scalar relations are proved below. -/
def reportSetoid (K : X → X → Rat) : Setoid (Combo X) where
  r xs ys := ∀ zs, pair K xs zs = pair K ys zs
  iseqv := ⟨fun _ _ => rfl, fun h z => (h z).symm, fun h g z => (h z).trans (g z)⟩

def H (K : X → X → Rat) := Quotient (reportSetoid K)
def classOf (K : X → X → Rat) (xs : Combo X) : H K := Quotient.mk _ xs
def zero (K : X → X → Rat) : H K := classOf K []

theorem class_eq_iff (K : X → X → Rat) (xs ys : Combo X) :
    classOf K xs = classOf K ys ↔ ∀ zs, pair K xs zs = pair K ys zs := by
  constructor
  · exact Quotient.exact
  · intro h; exact Quotient.sound (s := reportSetoid K) h

def add (K : X → X → Rat) (u v : H K) : H K :=
  Quotient.liftOn₂ u v (fun xs ys => classOf K (xs ++ ys)) (by
    intro a b c d hab hcd
    apply Quotient.sound
    intro z
    simp only [pair_append_left]
    rw [hab z, hcd z])

def smul (K : X → X → Rat) (t : Rat) (u : H K) : H K :=
  Quotient.liftOn u (fun xs => classOf K (scale t xs)) (by
    intro a b hab
    apply Quotient.sound
    intro z
    simp only [pair_scale_left]
    rw [hab z])

def form (K : X → X → Rat) (hs : Symmetric K) (u v : H K) : Rat :=
  Quotient.liftOn₂ u v (pair K) (by
    intro a b c d hab hcd
    calc pair K a b = pair K c b := hab b
         _ = pair K b c := pair_symm K hs c b
         _ = pair K d c := hcd c
         _ = pair K c d := pair_symm K hs d c)

theorem class_zero_iff (K : X → X → Rat) (hs : Symmetric K) (hp : KernelPSD K)
    (xs : Combo X) : classOf K xs = zero K ↔ pair K xs xs = 0 := by
  rw [zero, class_eq_iff]
  exact radical_iff_zero_quadratic K hs hp xs

theorem form_positive (K : X → X → Rat) (hs : Symmetric K) (hp : KernelPSD K)
    (u : H K) : 0 ≤ form K hs u u := by
  induction u using Quotient.inductionOn with
  | _ xs => exact hp xs

theorem form_definite (K : X → X → Rat) (hs : Symmetric K) (hp : KernelPSD K)
    (u : H K) : form K hs u u = 0 ↔ u = zero K := by
  induction u using Quotient.inductionOn with
  | _ xs => exact (class_zero_iff K hs hp xs).symm

def difference (xs ys : Combo X) : Combo X := xs ++ scale (-1) ys

theorem pair_difference (K : X → X → Rat) (xs ys zs : Combo X) :
    pair K (difference xs ys) zs = pair K xs zs - pair K ys zs := by
  simp only [difference, pair_append_left, pair_scale_left]
  grind

theorem push_respects (K : X → X → Rat) (S : X → X)
    (hs : Symmetric K) (hp : KernelPSD K)
    (hc : ∀ x y, K (S x) (S y) = K x y)
    (xs ys : Combo X) (he : ∀ z, pair K xs z = pair K ys z) :
    ∀ z, pair K (push S xs) z = pair K (push S ys) z := by
  have hz : pair K (difference xs ys) (difference xs ys) = 0 := by
    rw [pair_difference, he]; grind
  have h := null_pairing K hs hp (push S (difference xs ys))
  have hq : pair K (push S (difference xs ys)) (push S (difference xs ys)) = 0 := by
    rw [pair_push K S hc, hz]
  intro z
  have hpz := h z hq
  have heq : push S (difference xs ys) = difference (push S xs) (push S ys) := by
    simp [push, difference, scale, List.map_append, List.map_map, Function.comp_def]
  rw [heq, pair_difference] at hpz
  grind

def action (K : X → X → Rat) (S : X → X) (hs : Symmetric K) (hp : KernelPSD K)
    (hc : ∀ x y, K (S x) (S y) = K x y) (u : H K) : H K :=
  Quotient.liftOn u (fun xs => classOf K (push S xs)) (by
    intro a b hab
    apply Quotient.sound
    exact push_respects K S hs hp hc a b hab)

theorem action_isometric (K : X → X → Rat) (S : X → X)
    (hs : Symmetric K) (hp : KernelPSD K) (hc : ∀ x y, K (S x) (S y) = K x y)
    (u v : H K) : form K hs (action K S hs hp hc u) (action K S hs hp hc v) = form K hs u v := by
  induction u using Quotient.inductionOn with
  | _ xs => induction v using Quotient.inductionOn with
    | _ ys => exact pair_push K S hc xs ys

theorem action_injective (K : X → X → Rat) (S : X → X)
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
        rw [pair_difference, h1]; grind
      have h := null_pairing K hs hp (difference xs ys) z hz
      rw [pair_difference] at h
      grind

theorem action_add (K : X → X → Rat) (S : X → X)
    (hs : Symmetric K) (hp : KernelPSD K) (hc : ∀ x y, K (S x) (S y) = K x y)
    (u v : H K) : action K S hs hp hc (add K u v) =
      add K (action K S hs hp hc u) (action K S hs hp hc v) := by
  induction u using Quotient.inductionOn with
  | _ xs => induction v using Quotient.inductionOn with
    | _ ys => change classOf K (push S (xs ++ ys)) = classOf K (push S xs ++ push S ys)
              simp [push, List.map_append]

theorem action_smul (K : X → X → Rat) (S : X → X)
    (hs : Symmetric K) (hp : KernelPSD K) (hc : ∀ x y, K (S x) (S y) = K x y)
    (t : Rat) (u : H K) : action K S hs hp hc (smul K t u) = smul K t (action K S hs hp hc u) := by
  induction u using Quotient.inductionOn with
  | _ xs => change classOf K (push S (scale t xs)) = classOf K (scale t (push S xs))
            simp [push, scale, List.map_map, Function.comp_def]

/-- The list presentation supplies the ordinary rational vector-space laws. -/
theorem add_assoc (K : X → X → Rat) (u v w : H K) :
    add K (add K u v) w = add K u (add K v w) := by
  induction u using Quotient.inductionOn with
  | _ xs => induction v using Quotient.inductionOn with
    | _ ys => induction w using Quotient.inductionOn with
      | _ zs => exact congrArg (classOf K) (List.append_assoc xs ys zs)

theorem add_comm (K : X → X → Rat) (u v : H K) : add K u v = add K v u := by
  induction u using Quotient.inductionOn with
  | _ xs => induction v using Quotient.inductionOn with
    | _ ys => apply Quotient.sound; intro z; simp only [pair_append_left]; grind

theorem add_zero (K : X → X → Rat) (u : H K) : add K u (zero K) = u := by
  induction u using Quotient.inductionOn with
  | _ xs => exact congrArg (classOf K) (List.append_nil xs)

theorem add_neg (K : X → X → Rat) (u : H K) : add K u (smul K (-1) u) = zero K := by
  induction u using Quotient.inductionOn with
  | _ xs => apply Quotient.sound; intro z; simp only [pair_append_left, pair_scale_left, pair]; grind

theorem smul_one (K : X → X → Rat) (u : H K) : smul K 1 u = u := by
  induction u using Quotient.inductionOn with
  | _ xs => apply Quotient.sound; intro z; rw [pair_scale_left]; grind

theorem smul_mul (K : X → X → Rat) (s t : Rat) (u : H K) :
    smul K (s*t) u = smul K s (smul K t u) := by
  induction u using Quotient.inductionOn with
  | _ xs => apply Quotient.sound; intro z; simp only [pair_scale_left]; grind

theorem smul_add (K : X → X → Rat) (t : Rat) (u v : H K) :
    smul K t (add K u v) = add K (smul K t u) (smul K t v) := by
  induction u using Quotient.inductionOn with
  | _ xs => induction v using Quotient.inductionOn with
    | _ ys => apply Quotient.sound; intro z; simp only [pair_scale_left, pair_append_left]; grind

theorem add_smul (K : X → X → Rat) (s t : Rat) (u : H K) :
    smul K (s+t) u = add K (smul K s u) (smul K t u) := by
  induction u using Quotient.inductionOn with
  | _ xs => apply Quotient.sound; intro z; simp only [pair_scale_left, pair_append_left]; grind

theorem form_symmetric (K : X → X → Rat) (hs : Symmetric K) (u v : H K) :
    form K hs u v = form K hs v u := by
  induction u using Quotient.inductionOn with
  | _ xs => induction v using Quotient.inductionOn with
    | _ ys => exact pair_symm K hs xs ys

theorem form_add (K : X → X → Rat) (hs : Symmetric K) (u v w : H K) :
    form K hs (add K u v) w = form K hs u w + form K hs v w := by
  induction u using Quotient.inductionOn with
  | _ xs => induction v using Quotient.inductionOn with
    | _ ys => induction w using Quotient.inductionOn with
      | _ zs => exact pair_append_left K xs ys zs

theorem form_smul (K : X → X → Rat) (hs : Symmetric K) (t : Rat) (u v : H K) :
    form K hs (smul K t u) v = t * form K hs u v := by
  induction u using Quotient.inductionOn with
  | _ xs => induction v using Quotient.inductionOn with
    | _ ys => exact pair_scale_left K t xs ys

def sumOn (is : List I) (f : I → Rat) : Rat := is.foldr (fun i s => f i + s) 0
def sumFin (n : Nat) (f : Fin n → Rat) : Rat := sumOn (List.ofFn id) f

theorem sumOn_add (is : List I) (f g : I → Rat) :
    sumOn is (fun i => f i + g i) = sumOn is f + sumOn is g := by
  induction is with
  | nil => simp [sumOn]
  | cons i is ih => simp only [sumOn, List.foldr_cons] at *; grind

theorem sumOn_mul (is : List I) (f : I → Rat) (t : Rat) :
    sumOn is (fun i => t * f i) = t * sumOn is f := by
  induction is with
  | nil => simp [sumOn]
  | cons i is ih => simp only [sumOn, List.foldr_cons] at *; grind

theorem sumOn_zero (is : List I) : sumOn is (fun _ => 0) = 0 := by
  induction is with
  | nil => rfl
  | cons i is ih => simp [sumOn] at *; exact ih

def indexed (x : Fin m → X) (a : Fin m → Rat) : Combo X :=
  (List.ofFn id).map (fun i => (a i, x i))

theorem pair_map (K : X → X → Rat) (is : List I) (x : I → X) (a : I → Rat) (ys : Combo X) :
    pair K (is.map (fun i => (a i, x i))) ys =
    sumOn is (fun i => a i * ys.foldr (fun ay s => ay.1 * K (x i) ay.2 + s) 0) := by
  induction is with
  | nil => rfl
  | cons i is ih => simp [pair, sumOn, ih]

theorem pair_indexed (K : X → X → Rat) (x : Fin m → X) (a : Fin m → Rat)
    (y : Fin n → X) (b : Fin n → Rat) :
    pair K (indexed x a) (indexed y b) =
    sumFin m (fun i => sumFin n (fun j => a i * b j * K (x i) (y j))) := by
  rw [indexed, pair_map]
  simp only [indexed, List.foldr_map, sumFin, sumOn]
  congr 1
  funext i s
  have h := sumOn_mul (List.ofFn (id : Fin n → Fin n)) (fun j => b j * K (x i) (y j)) (a i)
  simp only [sumOn] at h
  rw [← h]
  congr 1
  congr 1
  funext j t
  grind

theorem psd_iff_indexed (K : X → X → Rat) : KernelPSD K ↔
    ∀ (m : Nat) (x : Fin m → X) (a : Fin m → Rat),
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

theorem pair_reference_map (K : X → X → Rat) (is : List I) (x : I → X) (a : I → Rat) (y : X) :
    pair K (is.map (fun i => (a i, x i))) [(1,y)] = sumOn is (fun i => a i * K (x i) y) := by
  rw [pair_map]
  simp

theorem indexed_propagation (K : X → X → Rat) (S : X → X)
    (hs : Symmetric K) (hp : KernelPSD K) (hc : ∀ x y, K (S x) (S y) = K x y)
    (x : Fin m → X) (a : Fin m → Rat)
    (hz : sumFin m (fun i => sumFin m (fun j => a i * a j * K (x i) (x j))) = 0)
    (n : Nat) (y : X) : sumFin m (fun i => a i * K (iterate S n (x i)) y) = 0 := by
  have h := propagation_all_iterates K S hs hp hc (indexed x a) (by rw [pair_indexed]; exact hz) n [(1,y)]
  simp only [push, indexed, List.map_map, Function.comp_def] at h
  rw [pair_reference_map] at h
  exact h

theorem references_radical (K : X → X → Rat) (hs : Symmetric K) (xs : Combo X)
    (h : ∀ y, pair K xs [(1,y)] = 0) : Radical K xs := by
  intro ys
  rw [pair_symm K hs]
  induction ys with
  | nil => rfl
  | cons ay ys ih =>
    have hy := h ay.2
    rw [pair_symm K hs] at hy
    simp only [pair, Rat.add_zero, Rat.one_mul] at hy
    simp only [pair, hy, ih, Rat.mul_zero, Rat.add_zero]

/-- K a, expressed by exact column sums. Symmetry identifies this with
the comparison of the combination a against the reference y. -/
def matVec (K : Fin m → Fin m → Rat) (a : Fin m → Rat) (y : Fin m) : Rat :=
  sumFin m (fun i => a i * K i y)

/-- (K J) a: column i of KJ is column S(i) of K. Multiple preimages
contribute separate summands, hence add rather than overwrite. -/
def afterVec (K : Fin m → Fin m → Rat) (S : Fin m → Fin m)
    (a : Fin m → Rat) (y : Fin m) : Rat := sumFin m (fun i => a i * K (S i) y)

def gram (K : Fin m → Fin m → Rat) (a : Fin m → Rat) : Rat :=
  sumFin m (fun i => sumFin m (fun j => a i * a j * K i j))

theorem zero_quadratic_iff_kernel (K : Fin m → Fin m → Rat) (hs : Symmetric K) (hp : KernelPSD K)
    (a : Fin m → Rat) : gram K a = 0 ↔ ∀ y, matVec K a y = 0 := by
  have he : gram K a = pair K (indexed id a) (indexed id a) := (pair_indexed K id a id a).symm
  have hr (y : Fin m) : matVec K a y = pair K (indexed id a) [(1,y)] := by
    rw [indexed, pair_reference_map]; rfl
  constructor
  · intro h y; rw [hr]; exact finite_sum_reference K hs hp _ (he ▸ h) y
  · intro h; rw [he]; exact references_radical K hs _ (fun y => (hr y) ▸ h y) _

theorem finite_matrix_criterion (K : Fin m → Fin m → Rat) (S : Fin m → Fin m)
    (hs : Symmetric K) (hp : KernelPSD K) :
    (∀ a, gram K a = 0 → ∀ y, afterVec K S a y = 0) ↔
    (∀ a, (∀ y, matVec K a y = 0) → ∀ y, afterVec K S a y = 0) := by
  constructor
  · intro h a ha; exact h a ((zero_quadratic_iff_kernel K hs hp a).mpr ha)
  · intro h a ha; exact h a ((zero_quadratic_iff_kernel K hs hp a).mp ha)

theorem sumOn_swap (is : List I) (js : List J) (f : I → J → Rat) :
    sumOn is (fun i => sumOn js (f i)) = sumOn js (fun j => sumOn is (fun i => f i j)) := by
  induction is with
  | nil => simp only [sumOn, List.foldr_nil]; exact (sumOn_zero js).symm
  | cons i is ih =>
    change sumOn js (f i) + sumOn is (fun k => sumOn js (f k)) =
      sumOn js (fun j => f i j + sumOn is (fun k => f k j))
    rw [sumOn_add, ih]

def combineVectors (basis : Fin r → Fin m → Rat) (c : Fin r → Rat) (i : Fin m) : Rat :=
  sumFin r (fun j => c j * basis j i)

theorem after_combine (K : Fin m → Fin m → Rat) (S : Fin m → Fin m)
    (basis : Fin r → Fin m → Rat) (c : Fin r → Rat) (y : Fin m) :
    afterVec K S (combineVectors basis c) y = sumFin r (fun j => c j * afterVec K S (basis j) y) := by
  simp only [afterVec, combineVectors, sumFin]
  have hm (i : Fin m) : sumOn (List.ofFn id) (fun j => c j * basis j i) * K (S i) y =
      sumOn (List.ofFn id) (fun j => c j * (basis j i * K (S i) y)) := by
    rw [Rat.mul_comm, ← sumOn_mul]
    congr 1; funext j; grind
  simp only [hm]
  rw [sumOn_swap]
  congr 1; funext j
  exact sumOn_mul _ _ _

/-- Completeness is an explicit spanning premise, not inferred from a supplied
list. Rust independently checks rank, membership and independence. -/
theorem complete_basis_criterion (K : Fin m → Fin m → Rat) (S : Fin m → Fin m)
    (basis : Fin r → Fin m → Rat)
    (members : ∀ j y, matVec K (basis j) y = 0)
    (complete : ∀ a, (∀ y, matVec K a y = 0) → ∃ c, a = combineVectors basis c) :
    (∀ a, (∀ y, matVec K a y = 0) → ∀ y, afterVec K S a y = 0) ↔
    (∀ j y, afterVec K S (basis j) y = 0) := by
  constructor
  · intro h j; exact h (basis j) (members j)
  · intro h a ha y
    obtain ⟨c, rfl⟩ := complete a ha
    rw [after_combine]
    simp only [h, Rat.mul_zero, sumFin]
    exact sumOn_zero _

theorem sumFin_succ (f : Fin (n+1) → Rat) :
    sumFin (n+1) f = f 0 + sumFin n (fun i => f i.succ) := by
  unfold sumFin sumOn
  rw [List.ofFn_succ]
  simp only [id_eq, List.foldr_cons]
  congr 1
  have he : List.ofFn (fun i : Fin n => i.succ) = (List.ofFn id).map Fin.succ :=
    (List.map_ofFn (f := id) (g := Fin.succ)).symm
  rw [he, List.foldr_map]

theorem sumFin_select (f : Fin n → Rat) (i : Fin n) :
    sumFin n (fun j => if i = j then f j else 0) = f i := by
  induction n with
  | zero => exact Fin.elim0 i
  | succ n ih =>
    rw [sumFin_succ]
    refine Fin.cases ?_ (fun k => ?_) i
    · have hn (j : Fin n) : (0 : Fin (n+1)) ≠ j.succ := fun h => Fin.succ_ne_zero j h.symm
      simp only [↓reduceIte, hn, sumFin]
      rw [sumOn_zero, Rat.add_zero]
    · simp only [Fin.succ_ne_zero, ↓reduceIte, Fin.succ_inj, Rat.zero_add]
      exact ih (fun j => f j.succ) k

def pushVector (S : Fin m → Fin m) (a : Fin m → Rat) (j : Fin m) : Rat :=
  sumFin m (fun i => if S i = j then a i else 0)

theorem matVec_pushVector (K : Fin m → Fin m → Rat) (S : Fin m → Fin m)
    (a : Fin m → Rat) (y : Fin m) : matVec K (pushVector S a) y = afterVec K S a y := by
  unfold matVec pushVector afterVec sumFin
  have hm (j : Fin m) : sumOn (List.ofFn id) (fun i => if S i = j then a i else 0) * K j y =
      sumOn (List.ofFn id) (fun i => if S i = j then a i * K j y else 0) := by
    rw [Rat.mul_comm, ← sumOn_mul]
    congr 1; funext i; split <;> grind
  simp only [hm]
  rw [sumOn_swap]
  congr 1; funext i
  exact sumFin_select (fun j => a i * K j y) (S i)

theorem descent_all_iterates (K : Fin m → Fin m → Rat) (S : Fin m → Fin m)
    (hd : ∀ a, (∀ y, matVec K a y = 0) → ∀ y, afterVec K S a y = 0)
    (a : Fin m → Rat) (ha : ∀ y, matVec K a y = 0) (n : Nat) :
    ∀ y, matVec K (iterate (pushVector S) n a) y = 0 := by
  induction n with
  | zero => exact ha
  | succ n ih => intro y; rw [iterate, matVec_pushVector]; exact hd _ ih y

/-- An infinite carrier matters: the successor pushforward cannot reach e₀.
This is an infinite quantifier over arbitrary finite combinations, not a
truncated finite-matrix simulation. -/
def delta (i j : Nat) : Rat := if i = j then 1 else 0

theorem successor_zero_report (xs : Combo Nat) : pair delta (push Nat.succ xs) [(1,0)] = 0 := by
  induction xs with
  | nil => rfl
  | cons ax xs ih =>
    simp only [push, List.map_cons, pair, List.foldr_cons, List.foldr_nil] at *
    simp [delta, ih]

theorem infinite_shift_misses_initial_class (xs : Combo Nat) :
    classOf delta (push Nat.succ xs) ≠ classOf delta [(1,0)] := by
  intro h
  have he := (class_eq_iff delta _ _).mp h [(1,0)]
  rw [successor_zero_report] at he
  have h1 : pair delta [(1,0)] [(1,0)] = 1 := by simp [pair, delta]
  rw [h1] at he
  contradiction

theorem iterate_succ_input (S : X → X) (n : Nat) (x : X) :
    iterate S n (S x) = S (iterate S n x) := by
  induction n with
  | zero => rfl
  | succ n ih => simp [iterate, ih]

theorem recurrence_initial_null (K : X → X → Rat) (hs : Symmetric K)
    (x₀ x₁ x₂ : X) (c : Rat)
    (h₀ : K x₀ x₀ = 1) (h₁ : K x₁ x₁ = 1) (h₂ : K x₂ x₂ = 1)
    (h₀₁ : K x₀ x₁ = c) (h₁₂ : K x₁ x₂ = c) (h₀₂ : K x₀ x₂ = 2*c*c-1) :
    pair K [(1,x₂),(-2*c,x₁),(1,x₀)] [(1,x₂),(-2*c,x₁),(1,x₀)] = 0 := by
  have h₁₀ := hs x₁ x₀
  have h₂₁ := hs x₂ x₁
  have h₂₀ := hs x₂ x₀
  simp only [pair, List.foldr_cons, List.foldr_nil]
  grind

theorem recurrence_all_iterates (K : X → X → Rat) (S : X → X)
    (hs : Symmetric K) (hp : KernelPSD K) (hc : ∀ x y, K (S x) (S y) = K x y)
    (x₀ : X) (c : Rat)
    (h₀ : K x₀ x₀ = 1) (h₀₁ : K x₀ (S x₀) = c)
    (h₀₂ : K x₀ (S (S x₀)) = 2*c*c-1) (n : Nat) (y : X) :
    K y (iterate S (n+2) x₀) = 2*c*K y (iterate S (n+1) x₀) - K y (iterate S n x₀) := by
  have hz := recurrence_initial_null K hs x₀ (S x₀) (S (S x₀)) c h₀
    (by rw [hc]; exact h₀) (by rw [hc, hc]; exact h₀)
    h₀₁ (by rw [hc]; exact h₀₁) h₀₂
  have h := propagation_all_iterates K S hs hp hc _ hz n [(1,y)]
  simp only [push, List.map_cons, List.map_nil, pair, List.foldr_cons, List.foldr_nil,
    iterate_succ_input] at h
  have hs₀ := hs (iterate S n x₀) y
  have hs₁ := hs (S (iterate S n x₀)) y
  have hs₂ := hs (S (S (iterate S n x₀))) y
  simp only [iterate]
  grind

theorem third_comparison (K : X → X → Rat) (S : X → X)
    (hs : Symmetric K) (hp : KernelPSD K) (hc : ∀ x y, K (S x) (S y) = K x y)
    (x₀ : X) (c : Rat) (h₀ : K x₀ x₀ = 1) (h₀₁ : K x₀ (S x₀) = c)
    (h₀₂ : K x₀ (S (S x₀)) = 2*c*c-1) : K x₀ (S (S (S x₀))) = 4*c*c*c-3*c := by
  have h := recurrence_all_iterates K S hs hp hc x₀ c h₀ h₀₁ h₀₂ 1 x₀
  simp only [iterate] at h
  grind

theorem groq_arithmetic_correction (g h : Rat) (hh : h ≠ 0) :
    2*(-g/(2*h))*g + (-g/(2*h))*(-g/(2*h))*h = -3*g*g/(4*h) := by grind

/-- No sampled coefficient grid: every symmetric normalized two-label kernel
is invariant under every injective (hence bijective) label operation. -/
theorem normalized_two_invariant (K : Fin 2 → Fin 2 → Rat) (hs : Symmetric K)
    (hn : ∀ i, K i i = 1) (S : Fin 2 → Fin 2)
    (hinj : ∀ i j, S i = S j → i = j) (i j : Fin 2) : K (S i) (S j) = K i j := by
  have h01 : S 0 ≠ S 1 := by intro h; have hh := hinj 0 1 h; contradiction
  have h0 : S 0 = 0 ∨ S 0 = 1 := by omega
  have h1 : S 1 = 0 ∨ S 1 = 1 := by omega
  have hi : i = 0 ∨ i = 1 := by omega
  have hj : j = 0 ∨ j = 1 := by omega
  have hk := hs 0 1
  have hn0 := hn 0
  have hn1 := hn 1
  grind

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

end ComparisonPropagation
