import WitnessedDifference.AmplitudeBridge
import WitnessedDifference.EmpiricalModel

/-!
# InstrumentAdapter: Finite qubit Kraus instruments, POVM effects, and post-measurement non-uniqueness
Constructive Lean 4.33.0 core formalization (zero Mathlib, zero Classical.choice).
-/

namespace WitnessedDifference.InstrumentAdapter

set_option linter.unusedSimpArgs false

macro "int_ring" : tactic =>
  `(tactic| (simp only [Int.mul_add, Int.add_mul, Int.mul_sub, Int.sub_mul,
    Int.mul_neg, Int.neg_mul, Int.neg_neg, Int.sub_eq_add_neg,
    Int.mul_assoc, Int.mul_comm, Int.mul_left_comm,
    Int.one_mul, Int.mul_one, Int.zero_mul, Int.mul_zero,
    Int.add_zero, Int.zero_add]; try omega))

structure GaussRat where
  re : Int
  im : Int
deriving DecidableEq, Repr

namespace GaussRat
@[ext] theorem ext {z w : GaussRat} (hre : z.re = w.re) (him : z.im = w.im) : z = w := by
  cases z; cases w; congr
def add (z w : GaussRat) : GaussRat := ⟨z.re + w.re, z.im + w.im⟩
def mul (z w : GaussRat) : GaussRat := ⟨z.re * w.re - z.im * w.im, z.re * w.im + z.im * w.re⟩
def conj (z : GaussRat) : GaussRat := ⟨z.re, -z.im⟩
def normSq (z : GaussRat) : Int := z.re * z.re + z.im * z.im
end GaussRat

open GaussRat

def ofRat (q : Int) : GaussRat := ⟨q, 0⟩

theorem algebraMap_inj (a b : Int) (h : ofRat a = ofRat b) : a = b :=
  congrArg GaussRat.re h

theorem rat_sq_nonneg (q : Int) : 0 ≤ q * q := by
  if h : 0 ≤ q then
    exact Int.mul_nonneg h h
  else
    have hneg : 0 ≤ -q := by omega
    have heq : q * q = (-q) * (-q) := by int_ring
    rw [heq]
    exact Int.mul_nonneg hneg hneg

structure V2 where
  v0 : GaussRat
  v1 : GaussRat
deriving DecidableEq, Repr

@[ext] theorem V2.ext {u v : V2} (h0 : u.v0 = v.v0) (h1 : u.v1 = v.v1) : u = v := by
  cases u; cases v; congr

structure Mat2G where
  a : GaussRat
  b : GaussRat
  c : GaussRat
  d : GaussRat
deriving DecidableEq, Repr

@[ext] theorem Mat2G.ext {M N : Mat2G} (ha : M.a = N.a) (hb : M.b = N.b) (hc : M.c = N.c) (hd : M.d = N.d) : M = N := by
  cases M; cases N; congr

def idMat2G : Mat2G := ⟨⟨1, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨1, 0⟩⟩

def mulVecG (K : Mat2G) (v : V2) : V2 :=
  ⟨GaussRat.add (GaussRat.mul K.a v.v0) (GaussRat.mul K.b v.v1),
   GaussRat.add (GaussRat.mul K.c v.v0) (GaussRat.mul K.d v.v1)⟩

def adjMat2G (K : Mat2G) : Mat2G :=
  ⟨conj K.a, conj K.c, conj K.b, conj K.d⟩

def mulMat2G (M N : Mat2G) : Mat2G :=
  ⟨GaussRat.add (GaussRat.mul M.a N.a) (GaussRat.mul M.b N.c),
   GaussRat.add (GaussRat.mul M.a N.b) (GaussRat.mul M.b N.d),
   GaussRat.add (GaussRat.mul M.c N.a) (GaussRat.mul M.d N.c),
   GaussRat.add (GaussRat.mul M.c N.b) (GaussRat.mul M.d N.d)⟩

def addMat2G (M N : Mat2G) : Mat2G :=
  ⟨GaussRat.add M.a N.a, GaussRat.add M.b N.b, GaussRat.add M.c N.c, GaussRat.add M.d N.d⟩

def innerG (u v : V2) : GaussRat :=
  GaussRat.add (GaussRat.mul (conj u.v0) v.v0) (GaussRat.mul (conj u.v1) v.v1)

def vnorm (v : V2) : Int := normSq v.v0 + normSq v.v1

theorem vnorm_nonneg (v : V2) : 0 ≤ vnorm v := by
  dsimp [vnorm, normSq]
  have h1 := rat_sq_nonneg v.v0.re
  have h2 := rat_sq_nonneg v.v0.im
  have h3 := rat_sq_nonneg v.v1.re
  have h4 := rat_sq_nonneg v.v1.im
  omega

theorem algebraMap_vnorm (v : V2) : ofRat (vnorm v) = innerG v v := by
  ext <;> dsimp [ofRat, vnorm, normSq, innerG, conj, GaussRat.add, GaussRat.mul] <;> int_ring

def effect (K : Bool → Mat2G) (o : Bool) : Mat2G :=
  mulMat2G (adjMat2G (K o)) (K o)

theorem gram (K : Mat2G) (v : V2) :
    ofRat (vnorm (mulVecG K v)) = innerG v (mulVecG (mulMat2G (adjMat2G K) K) v) := by
  rw [algebraMap_vnorm]
  ext <;> dsimp [innerG, mulVecG, mulMat2G, adjMat2G, conj, GaussRat.add, GaussRat.mul] <;> int_ring

def IsComplete (K : Bool → Mat2G) : Prop :=
  addMat2G (effect K false) (effect K true) = idMat2G

theorem sum_vnorm {K : Bool → Mat2G} (hK : IsComplete K) (v : V2) :
    vnorm (mulVecG (K false) v) + vnorm (mulVecG (K true) v) = vnorm v := by
  apply algebraMap_inj
  have h0 := gram (K false) v
  have h1 := gram (K true) v
  have hadd : ofRat (vnorm (mulVecG (K false) v) + vnorm (mulVecG (K true) v)) =
              GaussRat.add (ofRat (vnorm (mulVecG (K false) v))) (ofRat (vnorm (mulVecG (K true) v))) := by
    ext <;> dsimp [ofRat, GaussRat.add] <;> omega
  rw [hadd, h0, h1, algebraMap_vnorm]
  have hlin : GaussRat.add (innerG v (mulVecG (effect K false) v)) (innerG v (mulVecG (effect K true) v)) =
              innerG v (mulVecG (addMat2G (effect K false) (effect K true)) v) := by
    ext <;> dsimp [innerG, mulVecG, addMat2G, effect, conj, GaussRat.add, GaussRat.mul] <;> int_ring
  change GaussRat.add (innerG v (mulVecG (effect K false) v)) (innerG v (mulVecG (effect K true) v)) = innerG v v
  rw [hlin, hK]
  ext <;> dsimp [innerG, mulVecG, idMat2G, conj, GaussRat.add, GaussRat.mul] <;> int_ring

structure State where
  vec : V2
  norm_pos : 0 < vnorm vec

/-- Cleared-denominator outcome weight `‖K_o ψ‖²`. -/
def prob (K : Bool → Mat2G) (s : State) (o : Bool) : Int :=
  vnorm (mulVecG (K o) s.vec)

def probViaEffect (E : Bool → Mat2G) (s : State) (o : Bool) : GaussRat :=
  innerG s.vec (mulVecG (E o) s.vec)

theorem prob_nonneg (K : Bool → Mat2G) (s : State) (o : Bool) :
    0 ≤ prob K s o :=
  vnorm_nonneg (mulVecG (K o) s.vec)

theorem sum_map_sum (a0 a1 b0 b1 : Int) :
    (a0 + a1) + (b0 + b1) = (a0 + b0) + (a1 + b1) := by omega

theorem list_sum_map_div (a b p : Int) :
    a * p + b * p = (a + b) * p := by int_ring

theorem sum_prob {K : Bool → Mat2G} (hK : IsComplete K) (s : State) :
    prob K s false + prob K s true = vnorm s.vec :=
  sum_vnorm hK s.vec

theorem prob_eq_effect (K : Bool → Mat2G) (s : State) (o : Bool) :
    ofRat (vnorm (mulVecG (K o) s.vec)) = probViaEffect (effect K) s o :=
  gram (K o) s.vec

def ludersK : Bool → Mat2G
  | false => ⟨⟨1, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩⟩
  | true  => ⟨⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨1, 0⟩⟩

def prepareK : Bool → Mat2G
  | false => ⟨⟨1, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩⟩
  | true  => ⟨⟨0, 0⟩, ⟨1, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩⟩

theorem ludersK_complete : IsComplete ludersK := by
  rfl

theorem prepareK_complete : IsComplete prepareK := by
  rfl

theorem same_effects (o : Bool) : effect ludersK o = effect prepareK o := by
  cases o <;> decide

theorem post_vectors_differ :
    mulVecG (ludersK true) ⟨⟨0, 0⟩, ⟨1, 0⟩⟩ ≠ mulVecG (prepareK true) ⟨⟨0, 0⟩, ⟨1, 0⟩⟩ := by
  decide

theorem povm_does_not_determine_the_instrument :
    IsComplete ludersK ∧ IsComplete prepareK ∧
    (∀ o, effect ludersK o = effect prepareK o) ∧
    mulVecG (ludersK true) ⟨⟨0, 0⟩, ⟨1, 0⟩⟩ ≠ mulVecG (prepareK true) ⟨⟨0, 0⟩, ⟨1, 0⟩⟩ :=
  ⟨ludersK_complete, prepareK_complete, same_effects, post_vectors_differ⟩

end WitnessedDifference.InstrumentAdapter
