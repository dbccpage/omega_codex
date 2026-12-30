import Gln.GaussianModel.SteinbergRankThree.LineBundles.Isogeny.MixingChain.SmallDegreeSubsheaf.FibrePieces
import Gln.GaussianModel.SteinbergRankThree.LineBundles.Isogeny.Sheaves.Classes
noncomputable section
namespace SteinbergRankThree.Isogeny.GaussianMixingBounds.Place
open GaussianFoundations Lin.Sub Sheaf Filter
open scoped UpperHalfPlane
variable {K : Lin} [Ranked K] [Scalars K] {A ν : Type} [Fintype A] [DecidableEq A] [Fintype ν] {τ : Bool → ℍ} {n : ℕ} {V : A → Twist τ ν}
  {U : Subsheaf K ν A} {Z : Cls ν}

structure IsPencil (D : A → Twist τ ν) (y : Point ν → A → Fin 2 → ℂ) : Prop where
  has (a k) : (D a).Has (y · a k)
  ne (x a) : ∃ k, y x a k ≠ 0

def cut (y : Point ν → A → Fin 2 → ℂ) (s : ℤˣ) (U : Subsheaf K ν A) : Subsheaf K ν A :=
  if s = 1 then image (fun x => onto (y x)) (U.right _) else preimage (fun x => into (y x)) (U.right _)

namespace IsPencil
variable {D : A → Twist τ ν} {y : Point ν → A → Fin 2 → ℂ} (h : IsPencil D y)
include h

omit [Fintype A] in
theorem isMap_into (V : A → Twist τ ν) : IsMap (fun a => V a - D a) (fun k => V k.2) fun x => into (y x) := fun k a => by
  by_cases e : k.2 = a
  · simpa [into, e] using h.has a k.1
  · simp [into, e, Twist.Has, Automorphic]

omit [Fintype A] in
theorem isMap_onto (V : A → Twist τ ν) : IsMap (fun k => V k.2) (fun a => V a + D a) fun x => onto (y x) := fun a ⟨k, a'⟩ => by
  by_cases e : a' = a
  · fin_cases k
    · simpa [onto, e, Twist.Has, Automorphic] using h.has a 1
    · simpa [onto, e] using h.has a 0
  · simp [onto, e, Twist.Has, Automorphic]

theorem at_cut (s) (U : Subsheaf K ν A) : ∀ᶠ x in generic (Point ν), (cut y s U).at x = fibrePiece (y x) s (U.at x) := by
  have two {L : Lin} (U : L.Sub A) : U.right (Fin 2) = U.comap (.pull (0, ·)) ⊓ U.comap (.pull (1, ·)) := by ext; simp
  have : ∀ᶠ x in generic (Point ν), (U.right (Fin 2)).at x = (U.at x).right _ := by
    simp only [two]; exact (at_inf _ _).mp <| (at_comap _ _).mp <| (at_comap _ _).mono fun x a b c => c.trans (congrArg₂ _ b a)
  filter_upwards [this, at_image (U.right _) fun k i => (h.isMap_onto 0 k i).1, at_preimage (U.right _) fun k i => (h.isMap_into 0 k i).1] with x a b c
  unfold cut fibrePiece; split
  exacts [a ▸ b, a ▸ c]

variable [Complete K]

theorem algebraic (k : Algebraic V U) (s : ℤˣ) : Algebraic (fun a => V a + (s : ℤ) • D a) (cut y s U) := by
  have two : Algebraic (fun k => V k.2) (U.right (Fin 2)) := Algebraic.pi (V := fun _ : Fin 2 => V) (U := fun _ => U) fun _ => k
  rcases Int.units_eq_one_or s with rfl | rfl
  · simpa [cut] using two.image (h.isMap_onto V)
  · simpa [cut, sub_eq_add_neg] using two.preimage (h.isMap_into V)

theorem le_deg (k : Algebraic V U) (z : Z.Nonneg) : 2 * (cls V U).deg Z ≤ ∑ s : ℤˣ, (cls (fun a => V a + (s : ℤ) • D a) (cut y s U)).deg Z := by
  have two : Algebraic (fun k => V k.2) (U.right (Fin 2)) := Algebraic.pi (V := fun _ : Fin 2 => V) (U := fun _ => U) fun _ => k
  have c : cls (fun k => V k.2) (U.right (Fin 2)) = _ := Algebraic.cls_pi (V := fun _ : Fin 2 => V) (U := fun _ => U) fun _ => k
  have i : Entire fun x => into (y x) := fun k i => (h.isMap_into V k i).1
  have o : Entire fun x => onto (y x) := fun k i => (h.isMap_onto V k i).1
  have e (W : Subsheaf K ν (Fin 2 × A)) : W ⊓ preimage (fun x => onto (y x)) ⊥ = image (fun x => into (y x)) (preimage (fun x => into (y x)) W) := ext_at <| by
    filter_upwards [at_inf W (preimage (fun x => onto (y x)) ⊥), at_preimage (K := K) ⊥ o, at_bot (K := K) (ι := A), at_preimage W i,
      at_image (preimage (fun x => into (y x)) W) i] with x a b c d e
    rw [a, b, c, e, d, koszul (h.ne x)]
  have l := two.super_map algebraic_bot (h.isMap_onto V) z
  rw [e, (two.preimage (h.isMap_into V)).cls_image (h.isMap_into V), c] at l
  · simp [cut, ← sub_eq_add_neg, Cls.deg, -Finset.sum_const, add_mul] at l ⊢; linarith
  · intro x v w e; ext a
    obtain ⟨k, n⟩ := h.ne x a
    simpa [into, Matrix.mulVec, dotProduct, n] using congrFun e (k, a)

end IsPencil
variable {D : Fin n → A → Twist τ ν} {y : Fin n → Point ν → A → Fin 2 → ℂ}

def piece (y : Fin n → Point ν → A → Fin 2 → ℂ) (ε : Fin n → ℤˣ) (U : Subsheaf K ν A) : Subsheaf K ν A := Fin.foldl n (fun U p => cut (y p) (ε p) U) U

@[simp] theorem piece_zero (y : Fin 0 → _) (ε) : piece y ε U = U := Fin.foldl_zero ..

@[simp] theorem piece_succ (y : Fin (n + 1) → _) (ε) : piece y ε U = piece (y ·.succ) (ε ·.succ) (cut (y 0) (ε 0) U) := Fin.foldl_succ ..

variable (h : ∀ p, IsPencil (D p) (y p))
include h

theorem at_piece (ε) (U : Subsheaf K ν A) : ∀ᶠ x in generic (Point ν), (piece y ε U).at x = pieceC (y · x) ε (U.at x) := by
  induction n generalizing U with
  | zero => simp
  | succ n ih => filter_upwards [ih (h ·.succ) (ε ·.succ) (cut (y 0) (ε 0) U), (h 0).at_cut (ε 0) U] with x a b; simp [a, b]

theorem piece_mono (ε) : Monotone (piece (K := K) y ε) := fun U U' l => le_iff_at.2 <| by
  filter_upwards [le_iff_at.1 l, at_piece h ε U, at_piece h ε U'] with x l a b
  rw [a, b]; exact pieceC_mono _ _ l

theorem piece_signs (ε) (S : Set A) : piece y ε (U.map (signs S)) = (piece y ε U).map (signs S) := ext_at <| by
  filter_upwards [at_piece h ε U, at_piece h ε (U.map (signs S)), at_map U (signs S), at_map (piece y ε U) (signs S)] with x a b c d
  rw [b, c, d, a, pieceC_signs]

theorem piece_const (X : K.Sub A) : ∀ᶠ x in generic (Point ν), ∀ ε, rk (pieceC (y · x) ε X) = rk (piece y ε (const K _ X)) ∧
    ∀ S, width S (pieceC (y · x) ε X) = width S (piece y ε (const K _ X)) := eventually_all.2 fun ε => by
  have e := at_piece h ε (const K _ X)
  generalize piece y ε (const K _ X) = W at e ⊢
  filter_upwards [e, at_const X, rk_at W, eventually_all.2 fun S => at_map W (signs S), eventually_all.2 fun S => eventually_excess_at_eq W (W.map (signs S))] with x a b c d e
  rw [← b, ← a]; exact ⟨c, fun S => by rw [width, ← d, e, width]⟩

theorem sum_rk_piece (X : K.Sub A) : ∑ ε, rk (piece y ε (const K _ X)) = 2 ^ n * rk X := by
  obtain ⟨x, e⟩ := (piece_const h X).exists
  simpa only [e] using sum_rk_pieceC (y · x) X fun p => (h p).ne x

variable [Complete K]

theorem algebraic_piece (k : Algebraic V U) (ε : Fin n → ℤˣ) : Algebraic (fun a => V a + ∑ p, (ε p : ℤ) • D p a) (piece y ε U) := by
  induction n generalizing U V with
  | zero => simpa
  | succ n ih => simpa only [piece_succ, Fin.sum_univ_succ, add_assoc] using ih (h ·.succ) ((h 0).algebraic k (ε 0)) (ε ·.succ)

theorem le_deg_piece (k : Algebraic V U) (z : Z.Nonneg) :
    2 ^ n * (cls V U).deg Z ≤ ∑ ε : Fin n → ℤˣ, (cls (fun a => V a + ∑ p, (ε p : ℤ) • D p a) (piece y ε U)).deg Z := by
  induction n generalizing U V with
  | zero => simp
  | succ n ih =>
    grw [pow_succ, mul_assoc, (h 0).le_deg k z, Finset.mul_sum, sum_cons]
    refine Finset.sum_le_sum fun s _ => ?_
    simpa only [piece_succ, Fin.sum_univ_succ, add_assoc, Fin.cons_zero, Fin.cons_succ] using ih (h ·.succ) ((h 0).algebraic k s)
