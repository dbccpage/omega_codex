import Gln.GaussianModel.Foundations.Laurent.GaloisGroup.Scalars

noncomputable section
namespace GaussianFoundations.Laurent.Schreier
open Label Function

def Cyc (p : ℕ) : Type := Multiplicative (ZMod p)

variable {R R' : Type} [OpField R] [OpField R'] {p : ℕ} [hp : Fact p.Prime] [CharP (Scalar R) p] [CharP (Scalar R') p]

instance : CommGroup (Cyc p) := (inferInstance : CommGroup (Multiplicative (ZMod p)))
instance : Fintype (Cyc p) := (inferInstance : Fintype (ZMod p))
instance : TopologicalSpace (Cyc p) := ⊥
instance : DiscreteTopology (Cyc p) := ⟨rfl⟩
instance : MeasurableSpace (Cyc p) := borel _
instance : BorelSpace (Cyc p) := ⟨rfl⟩
instance : CGroup (Cyc p) := { compact := Finite.compactSpace }
instance : Nontrivial (Cyc p) := (inferInstance : Nontrivial (ZMod p))

namespace Cyc

def log : Cyc p ≃ ZMod p := Multiplicative.toAdd

@[simp] theorem log_one : log (1 : Cyc p) = 0 := rfl
@[simp] theorem log_mul (x y : Cyc p) : log (x * y) = log x + log y := rfl
@[simp] theorem log_inv (x : Cyc p) : log x⁻¹ = -log x := rfl
omit hp in
@[simp] theorem card : Nat.card (Cyc p) = p := Nat.card_zmod p

end Cyc

omit hp in
scoped instance charP : CharP R p := ((algebraMap (Scalar R) R).charP_iff_charP p).1 ‹_›

section
variable {T V : Type} [Fintype T] [MeasurableSpace T] [DiscreteMeasurableSpace T] [Fintype V] [MeasurableSpace V] [DiscreteMeasurableSpace V]

def calculus (u : Label R T) : (T → ZMod p) →+* R where
  toFun f := ∑ t, ZMod.castHom dvd_rfl (Scalar R) (f t) • u {t}
  map_one' := by simpa using u.sum_fibres (f := id) fun _ => .of_discrete
  map_zero' := by simp
  map_add' := by simp [add_smul, Finset.sum_add_distrib]
  map_mul' f g := by
    classical
    have (s t : T) : u {s} * u {t} = if s = t then u {t} else 0 := by split <;> simp [u.mul .of_discrete .of_discrete, *]
    rw [Finset.sum_mul_sum]; simp [this, smul_smul, mul_comm]

theorem calculus_single [DecidableEq T] (u : Label R T) (t) : calculus u (Pi.single t 1) = u {t} := by
  rw [calculus]; refine (Fintype.sum_eq_single t ?_).trans ?_ <;> simp +contextual

theorem calculus_map (u : Label R T) {h : T → V} {m} (f) : calculus (u.map h m) f = calculus u (f ∘ h) := by
  classical
  refine .trans (Finset.sum_congr rfl fun v _ => ?_) (Finset.sum_fiberwise _ h _)
  rw [map_apply _ .of_discrete, eq_sum_atoms, Finset.smul_sum]
  exact Finset.sum_congr (by ext; simp) (by simp +contextual)

end

def op (u : Label R (Cyc p)) : R := calculus u Cyc.log

variable {u v w : Label R (Cyc p)} {x y : R} {g : Sym}

@[simp] theorem op_pow : op u ^ p = op u := by rw [op, ← map_pow]; congr 1; ext; simp
@[simp] theorem smul_op : g • op u = op (g • u) := by simp [op, calculus, Finset.smul_sum, smul_comm g]

theorem op_eq : op u = ∑ t : Cyc p, t.log.val • u {t} := by simp [op, calculus, -ZMod.natCast_val, ZMod.cast_eq_val, Nat.cast_smul_eq_nsmul]
@[simp] theorem op_image (φ : R →ₒ R') : op (u.image φ) = φ (op u) := by simp [op_eq, -nsmul_eq_mul]

theorem op_apart {γ : Type*} [MulAction Sym γ] {z : γ} (h : u ⫫ z) : op u ⫫ z := h.of (by simp +contextual)

macro_rules | `(tactic| apart_step) => `(tactic| with_reducible apply op_apart)

open Classical in
theorem apply_eq (u : Label R (Cyc p)) (B) : u B = ∑ t ∈ B.toFinset, (1 - (op u - t.log.val) ^ (p - 1)) := by
  rw [eq_sum_atoms]; refine Finset.sum_congr rfl fun t _ => ?_
  have : Pi.single t 1 = (1 - (⇑Cyc.log - (t.log.val : Cyc p → ZMod p)) ^ (p - 1) : Cyc p → ZMod p) := by
    ext s; simp only [Pi.sub_apply, Pi.pow_apply, Pi.natCast_apply]; by_cases s = t <;> simp [ZMod.pow_card_sub_one, sub_eq_zero, *]
  rw [← calculus_single, this]; simp only [op, map_sub, map_pow, map_one, map_natCast]

theorem op_injective : Injective (op (R := R)) := fun u v e => by ext; simp only [apply_eq, e]

theorem op_mem {S : AddSubgroup R} (h : u.In S) : op u ∈ S := op_eq (u := u) ▸ sum_mem fun _ _ => nsmul_mem (h _) _

theorem op_mem_iff {S : Subring R} : op u ∈ S ↔ u.In S :=
  ⟨fun h B => apply_eq u B ▸ sum_mem fun _ _ => sub_mem (one_mem _) (pow_mem (sub_mem h (natCast_mem ..)) _), op_mem (S := S.toAddSubgroup)⟩

theorem commute_op : Commute x (op u) ↔ ∀ B, Commute x (u B) := by
  simpa [In, Subring.mem_centralizer_iff, Set.mem_centralizer_iff, commute_iff_eq] using op_mem_iff (u := u) (S := .centralizer {x})

theorem commute_iff_op : u.Commute v ↔ Commute (op u) (op v) := by
  simp only [commute_op, Commute.symm_iff (a := op u) (b := v _)]; exact ⟨Label.Commute.symm, Label.Commute.symm⟩

theorem op_mul (c : u.Commute v) : op (u * v) = op u + op v := by
  obtain ⟨P, rfl, rfl⟩ := c.exists_pair
  simp only [op, map_mul_map, calculus_map, ← map_add]; rfl

@[simp] theorem op_one : op (1 : Label R (Cyc p)) = 0 := by simpa using op_mul (.refl (1 : Label R (Cyc p)))
@[simp] theorem op_inv : op u⁻¹ = -op u := by simp only [op, Label.inv_def, calculus_map, ← map_neg]; rfl

theorem isMul_iff_op : IsMul u v w ↔ Commute (op u) (op v) ∧ op u + op v = op w := by
  rw [isMul_iff, ← commute_iff_op]; exact and_congr_right fun c => by rw [← op_mul c, op_injective.eq_iff]

open Polynomial in
theorem exists_op (h : x ^ p = x) : ∃ u, op u = x := by
  classical
  let _ := ZMod.algebra R p
  have key {P Q : (ZMod p)[X]} (e : ∀ t : Cyc p, P.eval t.log = Q.eval t.log) : aeval x P = aeval x Q := by
    have m : (X ^ p - X : (ZMod p)[X]).Monic := monic_X_pow_sub (by simpa using hp.out.one_lt)
    have d := FiniteField.X_pow_card_sub_X_natDegree_eq (ZMod p) hp.out.one_lt
    have := eq_zero_of_natDegree_lt_card_of_eval_eq_zero ((P - Q) %ₘ (X ^ p - X)) Cyc.log.injective (by simp [modByMonic_eq_sub_mul_div, e])
      ((natDegree_modByMonic_lt _ m fun e => hp.out.ne_zero (by simpa [e] using d.symm)).trans_eq (d.trans (ZMod.card p).symm))
    rw [← sub_eq_zero, ← map_sub, ← aeval_modByMonic_eq_self_of_root (q := X ^ p - X) (by simp [h]), this, map_zero]
  choose E e using fun t : Cyc p => show ∃ E : (ZMod p)[X], ∀ s : Cyc p, E.eval s.log = if s = t then 1 else 0 from
    ⟨1 - (X - C t.log) ^ (p - 1), fun s => by split <;> simp [ZMod.pow_card_sub_one, sub_eq_zero, *]⟩
  obtain ⟨u, q⟩ := exists_of_atoms (e := fun t => aeval x (E t)) <| CompleteOrthogonalIdempotents.iff_ortho_complete.2
    ⟨fun s t n => by simpa using key (P := E s * E t) (Q := 0) (by simp [e, n.symm]), by simpa using key (P := ∑ t, E t) (Q := 1) (by simp [eval_finsetSum, e])⟩
  use u
  simpa [op_eq, q, -nsmul_eq_mul] using key (P := ∑ t : Cyc p, t.log.val • E t) (Q := X) (by simp only [eval_finsetSum, eval_smul, e]; simp)

def label (x : R) : Label R (Cyc p) := invFun op x

theorem op_label (h : x ^ p = x) : op (label x) = x := invFun_eq (exists_op h)

theorem _root_.GaussianFoundations.Laurent.Cover.Solves.op_eq {Y : Cover R (Cyc p)} {u} (s : Y.Solves u) {a b} (h : a ⫫ b) : op (Y a b) = op (u a) - op (u b) := by
  rw [s h, op_mul (Apart.labels (by apart)), op_inv, sub_eq_add_neg]

end GaussianFoundations.Laurent.Schreier
