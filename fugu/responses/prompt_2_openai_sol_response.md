**Lean 4 module — unverified by the model.** External tools were disabled, so this module has not been compiled against the pinned toolchain.

```lean
import Derivation.DiffInterface

namespace DiffInterface

namespace ClosureStep

variable {X R : Type} {S : Stage X R} {G : StageMaps S}

/-- Every original map preserves the refined zero relation on live inputs. -/
def PreservesMaps (C : ClosureStep S G) : Prop :=
  ∀ f ∈ G.maps, ∀ x y, S.live x → S.live y →
    ZeroRel C.obs' x y → ZeroRel C.obs' (f x) (f y)

theorem preservesMaps_iff_exists_stageMaps (C : ClosureStep S G) :
    C.PreservesMaps ↔ ∃ H : StageMaps C.apply, H.maps = G.maps := by
  constructor
  · intro h
    let H : StageMaps C.apply :=
      { maps := G.maps
        id_mem := G.id_mem
        live_pres := G.live_pres
        retained_pres := G.retained_pres
        guarded_pres := G.guarded_pres
        zero_pres := h }
    exact ⟨H, rfl⟩
  · intro h f hf x y hx hy hz
    obtain ⟨H, hmaps⟩ := h
    have hf' : f ∈ H.maps := by
      rw [hmaps]
      exact hf
    exact H.zero_pres f hf' x y hx hy hz

end ClosureStep

namespace ThreePoint

def oldView (_ : Fin 3) : Nat := 0

def newView (x : Fin 3) : Nat :=
  if x = 2 then 1 else 0

def g (x : Fin 3) : Fin 3 :=
  if x = 1 then 2 else if x = 2 then 1 else 0

def D (x y : Fin 3) : Prop :=
  (x = 1 ∧ y = 2) ∨ (x = 2 ∧ y = 1)

def S : Stage (Fin 3) (Nat × Nat) where
  live := fun _ => True
  retained := fun _ _ => True
  guarded := D
  obs := kernelObs oldView

private theorem old_zero (x y : Fin 3) : ZeroRel S.obs x y := rfl

private theorem D_symm (x y : Fin 3) (h : D x y) : D y x := by
  rcases h with ⟨hx, hy⟩ | ⟨hx, hy⟩
  · exact Or.inr ⟨hy, hx⟩
  · exact Or.inl ⟨hy, hx⟩

private theorem D_offdiag (x y : Fin 3) (h : D x y) : x ≠ y := by
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide

private theorem D_preserved_by_g (x y : Fin 3) (h : D x y) :
    D (g x) (g y) := by
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact Or.inr ⟨rfl, rfl⟩
  · exact Or.inl ⟨rfl, rfl⟩

private theorem D_separated (x y : Fin 3) (h : D x y) :
    ¬ ZeroRel (kernelObs newView) x y := by
  change newView x ≠ newView y
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide

private def declared : List (Fin 3 → Fin 3) :=
  [fun x => x, g]

private theorem declared_preserve_D (f : Fin 3 → Fin 3)
    (hf : f ∈ declared) (x y : Fin 3) (h : D x y) :
    D (f x) (f y) := by
  change f ∈ [fun x => x, g] at hf
  rcases List.mem_cons.mp hf with rfl | ht
  · exact h
  · rcases List.mem_cons.mp ht with rfl | hn
    · exact D_preserved_by_g x y h
    · cases hn

def G : StageMaps S where
  maps := declared
  id_mem := by
    change (fun x : Fin 3 => x) ∈ [fun x => x, g]
    exact List.mem_cons_self
  live_pres := fun _ _ _ _ => True.intro
  retained_pres := fun _ _ _ _ _ => True.intro
  guarded_pres := declared_preserve_D
  zero_pres := fun f _ x y _ _ _ => old_zero (f x) (f y)

def C : ClosureStep S G where
  D := D
  demands_active := fun x y h => ⟨True.intro, old_zero x y, h⟩
  demand_offdiag := D_offdiag
  map_saturated := ⟨D_symm, declared_preserve_D⟩
  obs' := kernelObs newView
  refines := fun x y _ => old_zero x y
  discharges := fun x y h _ => D_separated x y h

theorem no_active_after : ∀ x y, ¬ ActiveObstruction C.apply x y := by
  intro x y h
  have hd : C.D x y := by
    rcases h with ⟨_, _, hguard⟩
    exact hguard
  exact closure_kills_demanded C x y hd h

theorem g_mem : g ∈ G.maps := by
  change g ∈ [fun x => x, g]
  exact List.mem_cons_of_mem _ List.mem_cons_self

/-- The live zero-pair `(0, 1)` maps to the nonzero pair `(0, 2)`. -/
theorem g_zero_pres_counterexample :
    g ∈ G.maps ∧
    C.apply.live 0 ∧ C.apply.live 1 ∧
    ZeroRel C.apply.obs 0 1 ∧
    ¬ ZeroRel C.apply.obs (g 0) (g 1) := by
  refine ⟨g_mem, True.intro, True.intro, ?_, ?_⟩
  · rfl
  · change (0 : Nat) ≠ 1
    decide

theorem not_preservesMaps : ¬ C.PreservesMaps := by
  intro h
  obtain ⟨hg, hx, hy, hz, hn⟩ := g_zero_pres_counterexample
  exact hn (h g hg 0 1 hx hy hz)

theorem no_same_list_stageMaps :
    ¬ ∃ H : StageMaps C.apply, H.maps = G.maps :=
  fun h => not_preservesMaps
    ((ClosureStep.preservesMaps_iff_exists_stageMaps C).mpr h)

private theorem fin3_cases (x : Fin 3) : x = 0 ∨ x = 1 ∨ x = 2 := by
  rcases x with ⟨n, hn⟩
  have h : n = 0 ∨ n = 1 ∨ n = 2 := by omega
  rcases h with rfl | rfl | rfl
  · exact Or.inl rfl
  · exact Or.inr (Or.inl rfl)
  · exact Or.inr (Or.inr rfl)

theorem eq_of_preserves_g_and_separates
    (r : Fin 3 → Fin 3 → Prop) (hr : Equivalence r)
    (hmap : ∀ x y, r x y → r (g x) (g y))
    (h12 : ¬ r 1 2) :
    ∀ x y, r x y ↔ x = y := by
  have h01 : ¬ r 0 1 := by
    intro h
    have h02 : r 0 2 := hmap 0 1 h
    exact h12 (hr.trans (hr.symm h) h02)
  have h02 : ¬ r 0 2 := by
    intro h
    have h' : r 0 1 := hmap 0 2 h
    exact h01 h'
  intro x y
  constructor
  · intro h
    rcases fin3_cases x with rfl | rfl | rfl <;>
      rcases fin3_cases y with rfl | rfl | rfl
    · rfl
    · exact False.elim (h01 h)
    · exact False.elim (h02 h)
    · exact False.elim (h01 (hr.symm h))
    · rfl
    · exact False.elim (h12 h)
    · exact False.elim (h02 (hr.symm h))
    · exact False.elim (h12 (hr.symm h))
    · rfl
  · intro h
    subst y
    exact hr.refl x

end ThreePoint
end DiffInterface
```

```python
from itertools import product

X = range(3)
pairs = list(product(X, repeat=2))
live, retained = set(X), set(pairs)
D = guarded = {(1, 2), (2, 1)}
g = (0, 2, 1)
maps = (tuple(X), g)
old, new = (0, 0, 0), (0, 0, 1)

def kernel(view):
    return {(x, y) for x, y in pairs if view[x] == view[y]}

def image(r, f):
    return {(f[x], f[y]) for x, y in r}

z_old, z_new = kernel(old), kernel(new)
diag = {(x, x) for x in X}
assert all(f[x] in live for f in maps for x in live)
assert all(image(r, f) <= r for f in maps for r in (retained, guarded, z_old, D))
assert D == {(y, x) for x, y in D} and not (D & diag)
assert (retained & z_old & guarded) == D
assert z_new <= z_old
assert not (retained & z_new & guarded)
assert (0, 1) in z_new and (g[0], g[1]) not in z_new
assert len(set(new)) == 2

def is_equivalence(r):
    return (
        diag <= r
        and all((y, x) in r for x, y in r)
        and all((x, z) in r for x, y, z in product(X, repeat=3)
                if (x, y) in r and (y, z) in r)
    )

relations = ({p for p, bit in zip(pairs, bits) if bit}
             for bits in product((False, True), repeat=len(pairs)))
equivalences = [r for r in relations if is_equivalence(r)]
assert len(equivalences) == 5
assert [r for r in equivalences if (1, 2) not in r and image(r, g) <= r] == [diag]
```

The closure leaves two zero-classes, `{0,1}` and `{2}`. Since the only guarded pairs are `(1,2)` and `(2,1)`, separating those points eliminates **every** active obstruction. But `g` sends the remaining zero-pair `(0,1)` to `(0,2)`, which is not zero. The compatibility certificate isolates the missing field: `C.apply` changes only the observer, so a `StageMaps` witness with the original list exists exactly when the maps also preserve the refined zero relation.

If a `g`-preserving equivalence related `0` to `1`, it would also relate `0` to `2`, forcing `1` to be related to `2`. Relating `0` to `2` likewise forces `0` to be related to `1`. Thus separating `1` and `2` while preserving `g` requires equality, with three singleton classes.

**Recorded corrections.** `DeltaConstant O2` is true in Nemotron’s identity-kernel example: a kernel observer’s difference map is constant on its **own** zero-classes in each argument. The failing condition is constancy of `O2.delta` on **`O1`’s** zero-classes. In the tower, the refined zero relation is equality on live points, so `swapTop` preserves it even though it exchanges the refined top values `n` and `n+1`.