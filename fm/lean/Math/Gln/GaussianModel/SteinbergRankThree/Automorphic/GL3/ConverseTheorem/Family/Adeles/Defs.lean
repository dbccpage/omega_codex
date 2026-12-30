import Gln.GaussianModel.SteinbergRankThree.Automorphic.GL3.ConverseTheorem.Family.Defs
import Gln.GaussianModel.SteinbergRankThree.Automorphic.GL3.ConverseTheorem.PrimePowers

noncomputable section
namespace AutomorphicGLn.Family
open AutomorphicGLn.Statement AutomorphicGLn.Statement.Adelic AutomorphicGLn.Converse NumberField IsDedekindDomain MeasureTheory Filter Topology

variable {k : Type} [Field k] [NumberField k]

def compAt (v : Place k) : Adele k →+* v.adicCompletion k where
  toFun x := x.2 v
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl

theorem compAt_apply (v : Place k) (x : Adele k) : compAt v x = x.2 v := rfl

section
variable (v : Place k) (x y : FiniteAdeleRing (𝓞 k) k)

@[simp] theorem fin_zero_apply : (0 : FiniteAdeleRing (𝓞 k) k) v = 0 := rfl
@[simp] theorem fin_one_apply : (1 : FiniteAdeleRing (𝓞 k) k) v = 1 := rfl
@[simp] theorem fin_add_apply : (x + y) v = x v + y v := rfl
@[simp] theorem fin_sub_apply : (x - y) v = x v - y v := rfl
@[simp] theorem fin_neg_apply : (-x) v = -x v := rfl
@[simp] theorem fin_mul_apply : (x * y) v = x v * y v := rfl
@[simp] theorem fin_pow_apply (n : ℕ) : (x ^ n) v = x v ^ n := rfl
@[simp] theorem fin_natCast_apply (n : ℕ) : (n : FiniteAdeleRing (𝓞 k) k) v = n := rfl
@[simp] theorem fin_intCast_apply (n : ℤ) : (n : FiniteAdeleRing (𝓞 k) k) v = n := rfl
@[simp] theorem fin_sum_apply {ι : Type*} (s : Finset ι) (f : ι → FiniteAdeleRing (𝓞 k) k) :
    (∑ i ∈ s, f i) v = ∑ i ∈ s, f i v := by
  induction s using Finset.cons_induction <;> simp [*]
@[simp] theorem fin_prod_apply {ι : Type*} (s : Finset ι) (f : ι → FiniteAdeleRing (𝓞 k) k) :
    (∏ i ∈ s, f i) v = ∏ i ∈ s, f i v := by
  induction s using Finset.cons_induction <;> simp [*]

end

theorem adele_ext {x y : Adele k} (h : x.1 = y.1) (h' : ∀ v, x.2 v = y.2 v) : x = y :=
  Prod.ext h (DFunLike.ext _ _ h')

@[simp] theorem principal_fst (a : k) : (principal k a).1 = emb k a := rfl
theorem principal_snd (a : k) (v : Place k) : (principal k a).2 v = algebraMap k (v.adicCompletion k) a := rfl

def mkAdele (z : ℂ) (x : ∀ v : Place k, v.adicCompletion k) (h : ∀ᶠ v in cofinite, Valued.v (x v) ≤ 1) : Adele k :=
  (z, ⟨x, h⟩)

@[simp] theorem mkAdele_fst (z x h) : (mkAdele (k := k) z x h).1 = z := rfl
@[simp] theorem mkAdele_snd (z x h v) : (mkAdele (k := k) z x h).2 v = x v := rfl

theorem eventually_val_le_one (x : Adele k) : ∀ᶠ v in cofinite, Valued.v (x.2 v) ≤ 1 := x.2.2

open Classical in
def idem (S : Set (Option (Place k))) : Adele k :=
  mkAdele (if none ∈ S then 1 else 0) (fun v => if some v ∈ S then 1 else 0) (.of_forall fun v => by split_ifs <;> simp)

@[simp] theorem idem_fst (S : Set (Option (Place k))) [Decidable (none ∈ S)] : (idem S).1 = if none ∈ S then 1 else 0 := by
  unfold idem; rw [mkAdele_fst]; congr
@[simp] theorem idem_snd (S : Set (Option (Place k))) (v : Place k) [Decidable (some v ∈ S)] :
    (idem S).2 v = if some v ∈ S then 1 else 0 := by
  unfold idem; rw [mkAdele_snd]; congr

open Classical in
def singleAt (v : Place k) (a : v.adicCompletion k) : Adele k :=
  mkAdele 0 (Pi.single v a) ((eventually_cofinite_ne v).mono fun w h => by simp [h])

@[simp] theorem singleAt_fst (v : Place k) (a) : (singleAt v a).1 = 0 := rfl
@[simp] theorem singleAt_self (v : Place k) (a) : (singleAt v a).2 v = a := by simp [singleAt]
@[simp] theorem singleAt_of_ne {v w : Place k} (h : w ≠ v) (a) : (singleAt v a).2 w = 0 := by simp [singleAt, h]

variable (k) in
def intAdeles : Subring (Adele k) where
  carrier := {x | IsInt x}
  zero_mem' v := by simp
  one_mem' v := by simp
  add_mem' h h' v := Valued.v.map_add_le (h v) (h' v)
  neg_mem' h v := by simpa using h v
  mul_mem' h h' v := by simpa using mul_le_one' (h v) (h' v)

@[simp] theorem mem_intAdeles {x : Adele k} : x ∈ intAdeles k ↔ IsInt x := .rfl

def ideleNorm (x : Adele k) : ℝ := ‖x.1‖ ^ 2 * ‖x.2‖

instance (priority := high) : MeasureSpace (realAdeles k) := ⟨Classical.epsilon fun μ => μ.IsAddHaarMeasure⟩

end AutomorphicGLn.Family
