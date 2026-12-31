import Mathlib
import Gln.ForMathlib.ValuedLattice.Basic

noncomputable section

open MetricLattice

namespace FontaineMazurTheory

theorem exists_lipschitz_extension₂ {L X Y : Type*} [MetricSpace L] [MetricSpace X] [MetricSpace Y]
    [CompleteSpace Y] {j : L → X} (iso : Isometry j) (dense : DenseRange j) {f : L → L → Y}
    (h : ∀ a b a' b', dist (f a a') (f b b') ≤ dist a b + dist a' b') :
    ∃ g : X × X → Y, LipschitzWith 2 g ∧ ∀ a b, g (j a, j b) = f a b := by
  simpa using (dense.prodMap dense).exists_lipschitzWith_extension (b := fun p => f p.1 p.2) (C := 2)
    fun p q => by
      simp only [Prod.dist_eq, Prod.map_fst, Prod.map_snd, iso.dist_eq, NNReal.coe_ofNat, two_mul]
      exact (h ..).trans (add_le_add (le_max_left ..) (le_max_right ..))

variable (L : Type*) [Lattice L] [MetricLattice L]

structure LatticeCompletion where
  X : Type
  [lattice : Lattice X]
  [metric : MetricLattice X]
  [complete : CompleteSpace X]
  of : LatticeHom L X
  val_of : ∀ a, val (of a) = val a
  dense : DenseRange of

variable [Small.{0} L]

theorem nonempty_latticeCompletion : Nonempty (LatticeCompletion L) := by
  obtain ⟨X, _, _, j, iso, dense⟩ :
      ∃ (X : Type) (_ : MetricSpace X) (_ : CompleteSpace X) (j : L → X), Isometry j ∧ DenseRange j := by
    obtain ⟨S, ⟨e⟩⟩ := Small.equiv_small.{0} (α := L)
    let := MetricSpace.induced e.symm e.symm.injective inferInstance
    refine ⟨UniformSpace.Completion S, inferInstance, inferInstance, (↑) ∘ e, .of_dist_eq fun a b => ?_,
      UniformSpace.Completion.denseRange_coe.comp e.surjective.denseRange (by fun_prop)⟩
    exact (UniformSpace.Completion.dist_eq ..).trans (show dist (e.symm (e a)) (e.symm (e b)) = _ by simp)
  obtain ⟨s, cs, hs⟩ := exists_lipschitz_extension₂ iso dense (f := fun a b => j (a ⊔ b))
    (by simpa only [iso.dist_eq] using dist_sup_sup_le_add)
  obtain ⟨i, ci, hi⟩ := exists_lipschitz_extension₂ iso dense (f := fun a b => j (a ⊓ b))
    (by simpa only [iso.dist_eq] using dist_inf_inf_le_add)
  obtain ⟨v, cv, hv⟩ := dense.exists_lipschitzWith_extension (b := (val : L → ℝ)) (C := 1)
    (by simpa only [iso.dist_eq] using lipschitzWith_val.dist_le_mul)
  replace cs := cs.continuous
  replace ci := ci.continuous
  replace cv := cv.continuous
  have laws (a b c : X) : s (a, b) = s (b, a) ∧ s (s (a, b), c) = s (a, s (b, c)) ∧ i (a, b) = i (b, a) ∧
      i (i (a, b), c) = i (a, i (b, c)) ∧ s (a, i (a, b)) = a ∧ i (a, s (a, b)) = a ∧
      v (s (a, b)) + v (i (a, b)) = v a + v b ∧ dist a b = v (s (a, b)) - v (i (a, b)) := by
    refine dense.induction_on₃ ?_ (fun a b c => ?_) a b c
    · repeat' with_reducible refine IsClosed.and ?_ ?_
      all_goals exact isClosed_eq (by fun_prop) (by fun_prop)
    · simp only [hs, hi, hv, iso.injective.eq_iff, iso.dist_eq]
      exact ⟨sup_comm .., sup_assoc .., inf_comm .., inf_assoc .., sup_inf_self, inf_sup_self,
        val_sup_add_val_inf .., MetricLattice.dist_eq ..⟩
  choose h₁ h₂ h₃ h₄ h₅ h₆ modular eq using laws
  let : Lattice X := @Lattice.mk' X ⟨fun a b => s (a, b)⟩ ⟨fun a b => i (a, b)⟩ (fun a b => h₁ a b a) h₂
    (fun a b => h₃ a b a) h₄ (fun a b => h₅ a b a) (fun a b => h₆ a b a)
  let : MetricLattice X := { val := v, val_sup_add_val_inf a b := modular a b a, dist_eq a b := eq a b a }
  exact ⟨X, ⟨⟨j, fun a b => (hs a b).symm⟩, fun a b => (hi a b).symm⟩, hv, dense⟩

def Completed : Type := (nonempty_latticeCompletion L).some.X

namespace Completed

instance : Lattice (Completed L) := (nonempty_latticeCompletion L).some.lattice

instance : MetricLattice (Completed L) := (nonempty_latticeCompletion L).some.metric

instance instCompleteSpace : CompleteSpace (Completed L) := (nonempty_latticeCompletion L).some.complete

variable {L}

def of : LatticeHom L (Completed L) := (nonempty_latticeCompletion L).some.of

@[simp] theorem val_of (a : L) : val (of a) = val a := (nonempty_latticeCompletion L).some.val_of a

theorem denseRange_of : DenseRange (of (L := L)) := (nonempty_latticeCompletion L).some.dense

@[simp] theorem relVal_of (a b : L) : relVal (of a) (of b) = relVal a b := by
  simp only [relVal, ← map_inf, val_of]

@[simp] theorem dist_of (a b : L) : dist (of a) (of b) = dist a b := by simp [dist_eq_relVal_add_relVal]

@[simp] theorem of_le_of {a b : L} : of a ≤ of b ↔ a ≤ b := by simp [← relVal_eq_zero_iff]

theorem isometry_of : Isometry (of (L := L)) := .of_dist_eq dist_of

@[elab_as_elim] theorem ind {p : Completed L → Prop} (x) (closed : IsClosed {x | p x}) (h : ∀ a, p (of a)) : p x :=
  denseRange_of.induction_on x closed h

instance [BoundedOrder L] : BoundedOrder (Completed L) where
  top := of ⊤
  bot := of ⊥
  le_top x := ind x isClosed_Iic fun _ => of_le_of.2 le_top
  bot_le x := ind x isClosed_Ici fun _ => of_le_of.2 bot_le

end Completed

end FontaineMazurTheory
