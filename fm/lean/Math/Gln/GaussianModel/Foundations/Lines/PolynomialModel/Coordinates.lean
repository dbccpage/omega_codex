import Gln.GaussianModel.Foundations.Lines.PolynomialModel.TensorPower
import Gln.GaussianModel.Foundations.Galois.Roots.AbsorbingFactor

noncomputable section
namespace GaussianFoundations.Lines.Example
open Lin.Sub Module Function Galois
variable {K B C ι κ : Type} [Field K]

structure Window (B C : Type) where
  sites : Finset Site
  get : (Site → B) → C
  put : C → (Site → B) → Site → B
  put_get (η ω) : put (get η) ω = sites.piecewise η ω
  get_put (c ω) : get (put c ω) = c
  card : Nat.card C = Nat.card B ^ sites.card

namespace Window

def one (B : Type) (s : Site) : Window B B :=
  ⟨{s}, (· s), fun b ω => update ω s b, by simp [Finset.piecewise_singleton], by simp, by simp⟩

def two (B : Type) {s t : Site} (h : s ≠ t) : Window B (B × B) :=
  ⟨{s, t}, fun η => (η s, η t), fun c ω => update (update ω t c.2) s c.1, by simp [Finset.piecewise_insert, Finset.piecewise_singleton],
    by simp [h.symm], by simp [h, sq]⟩

variable (W : Window B C)

theorem get_piecewise (η ω) : W.get (W.sites.piecewise η ω) = W.get η := by rw [← W.put_get, W.get_put]

def read (ω : Site → B) : Vec K B ι →ₗ[K] ι × C → K := ⟨⟨fun x p => x p.1 (W.put p.2 ω), fun _ _ => rfl⟩, fun _ _ => rfl⟩

@[simp] theorem read_apply (ω) (x : Vec K B ι) : W.read ω x = fun p => x p.1 (W.put p.2 ω) := rfl

theorem isLocal (U : Submodule K (ι × C → K)) : Local W.sites (⨅ ω, U.comap (W.read ω)) := fun x => by
  simp only [Submodule.mem_iInf, Submodule.mem_comap, read_apply, slice_apply, ← W.put_get, W.get_put]
  exact ⟨fun h ω _ => h ω, fun h ω => h ω ω⟩

def sub (U : Submodule K (ι × C → K)) : (lin K B).Sub ι := (W.isLocal U).sub

theorem mem_sub {U : Submodule K (ι × C → K)} {x} : x ∈ W.sub U ↔ ∀ ω, (fun p => x p.1 (W.put p.2 ω)) ∈ U :=
  Submodule.mem_iInf fun ω => U.comap (W.read ω)

variable [Finite B] [Nonempty B] [Finite ι] [Finite κ]

theorem rk_sub (U : Submodule K (ι × C → K)) : rk (W.sub U) = finrank K U / Nat.card C := by
  obtain ⟨ω⟩ : Nonempty (Site → B) := inferInstance
  let f : (ι × C → K) →ₗ[K] Vec K B ι := ⟨⟨fun u i η => u (i, W.get η), fun _ _ => rfl⟩, fun _ _ => rfl⟩
  have r ω : LeftInverse (W.read ω) f := fun u => by simp [f, W.get_put]
  suffices mod (W.sub U) ⊓ LinearMap.range (spread W.sites) = U.map f by
    rw [Local.rk_eq (X := W.sub U) (W.isLocal U), dim, this, ← (U.equivMapOfInjective f (r ω).injective).finrank_eq, W.card, Nat.cast_pow]
  ext x; constructor
  · rintro ⟨m, v, rfl⟩
    exact ⟨_, W.mem_sub.1 m ω, by ext; simp [f, W.put_get]⟩
  · rintro ⟨u, m, rfl⟩
    refine ⟨W.mem_sub.2 fun ω => by rwa [← r ω u] at m, ?_⟩
    rw [show f u = slice W.sites ω (f u) by ext; simp [f, get_piecewise]]; exact slice_mem ..

theorem shift_one {j : Site → Site} {φ : Emb (lin K B) (lin K B)} (h : IsShift j φ) (s) (U : Submodule K (ι × B → K)) :
    φ ((one B s).sub U) = (one B (j s)).sub U := by
  obtain ⟨g, e⟩ : ∃ g : Equiv.Perm Site, g s = j s := ⟨.swap s (j s), by simp⟩
  rw [h.eq (g := g) (Local.on (X := (one B s).sub U) (isLocal _ U)) (by simpa [one]), ← e]
  refine Lin.Sub.ext fun x => mem_move.trans ?_
  rw [mem_sub, mem_sub]
  refine Equiv.forall_congr (g.arrowCongr (.refl B)) fun ω => ?_
  simp only [subst_apply]; congr! 3; ext t
  simp [one, update_apply, Equiv.symm_apply_eq]

omit [Finite B] [Nonempty B] in
theorem tens_one {s t : Site} (n : s ≠ t) {X : Submodule K (ι × B → K)} {Y : Submodule K (κ × B → K)} {Z : Submodule K ((ι × κ) × B × B → K)}
    (h : ∀ z, z ∈ Z ↔ (∀ q : κ × B, (fun p => z ((p.1, q.1), p.2, q.2)) ∈ X) ∧ ∀ p : ι × B, (fun q => z ((p.1, q.1), p.2, q.2)) ∈ Y) :
    ((one B s).sub X).tens ((one B t).sub Y) = (two B n).sub Z := by
  ext x; simp only [mem_tens, mem_sub, h]; simp only [one, two]
  refine ⟨fun h ω => ⟨fun q => h.1 q.1 (update ω t q.2), fun p => ?_⟩, fun h => ⟨fun k ω => ?_, fun i ω => ?_⟩⟩
  · simpa only [update_comm n] using h.2 p.1 (update ω s p.2)
  · simpa using (h ω).1 (k, ω t)
  · simpa [← update_comm n] using (h ω).2 (i, ω s)

end Window
end GaussianFoundations.Lines.Example
