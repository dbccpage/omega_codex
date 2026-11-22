/-! Extending a prescribed source–target pair under two commuting involutions. -/
namespace Reasoning.GlyphRenamingExtension

abbrev Renaming := Bool × Bool
def combine (g h : Renaming) : Renaming := (g.1 ^^ h.1, g.2 ^^ h.2)
def names : List Renaming := [(false,false), (true,false), (false,true), (true,true)]

structure Action (X : Type) where
  move : Renaming → X → X
  identity : ∀ x, move (false,false) x = x
  product : ∀ g h x, move g (move h x) = move (combine g h) x

namespace Action
variable {X : Type} (a : Action X)

def Equivariant (f : X → X) := ∀ g x, f (a.move g x) = a.move g (f x)
def HeldIn (s t : X) := ∀ g, a.move g s = s → a.move g t = t

theorem held_necessary (f : X → X) (hf : a.Equivariant f) (s : X) : a.HeldIn s (f s) := by
  intro g h
  exact (hf g s).symm.trans (congrArg f h)

theorem undo (g : Renaming) (x : X) : a.move g (a.move g x) = x := by
  rw [a.product]
  simpa only [combine, Bool.xor_self] using a.identity x

private theorem compatible {s t : X} (h : a.HeldIn s t) {g k : Renaming}
    (eq : a.move g s = a.move k s) : a.move g t = a.move k t := by
  have fixed : a.move (combine g k) s = s := by rw [← a.product, ← eq, a.undo]
  have back := congrArg (a.move g) (h _ fixed)
  rw [← a.product, a.undo] at back
  exact back.symm

variable [DecidableEq X]

private def locate (s x : X) := names.find? (fun g => decide (a.move g s = x))

private theorem located {s x : X} {g : Renaming} (h : locate a s x = some g) : a.move g s = x :=
  of_decide_eq_true (List.find?_some (p := fun k => decide (a.move k s = x)) h)

def extend (s t x : X) := match locate a s x with
  | some k => a.move k t
  | none => x

private theorem all_names (g : Renaming) : g ∈ names := by
  obtain ⟨i,j⟩ := g
  cases i <;> cases j <;> decide

theorem extend_orbit {s t : X} (h : a.HeldIn s t) (g : Renaming) :
    a.extend s t (a.move g s) = a.move g t := by
  unfold extend
  cases found : locate a s (a.move g s) with
  | none => exact False.elim ((List.find?_eq_none.mp found) g (all_names g) (decide_eq_true rfl))
  | some k => exact a.compatible h (a.located found)

private theorem outside {s t x : X} (h : ∀ k, a.move k s ≠ x) : a.extend s t x = x := by
  unfold extend
  have empty : locate a s x = none := List.find?_eq_none.mpr fun k _ eq => h k (of_decide_eq_true eq)
  rw [empty]

theorem extend_equivariant {s t : X} (h : a.HeldIn s t) : a.Equivariant (a.extend s t) := by
  intro g x
  cases found : locate a s x with
  | some k =>
    have eq : a.move k s = x := a.located found
    rw [← eq, a.product, a.extend_orbit h, a.extend_orbit h, a.product]
  | none =>
    have hx (k) : a.move k s ≠ x := fun eq => (List.find?_eq_none.mp found) k (all_names k) (decide_eq_true eq)
    have hg (k) : a.move k s ≠ a.move g x := by
      intro eq
      apply hx (combine g k)
      rw [← a.product, eq, a.undo]
    rw [a.outside hg, a.outside hx]

theorem pair_extension_iff (s t : X) :
    (∃ f : X → X, a.Equivariant f ∧ f s = t) ↔ a.HeldIn s t := by
  constructor
  · rintro ⟨f,h,rfl⟩
    exact a.held_necessary f h s
  · intro h
    refine ⟨a.extend s t, a.extend_equivariant h, ?_⟩
    simpa only [a.identity] using a.extend_orbit h (false,false)

end Action
end Reasoning.GlyphRenamingExtension
