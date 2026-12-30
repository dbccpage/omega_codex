import Gln.GaussianModel.RationalPoints.Isotropic.JointLaw
import Gln.GaussianModel.RationalPoints.Isotropic.Dimension

noncomputable section
namespace GaussianFoundations
open Galois MeasureTheory Set Equiv
variable {L L' : Lin} {T U : Type} [MeasurableSpace T] [MeasurableSpace U]

namespace Galois.Label
variable [Ranked L] [Ranked L']

def lawOn (u : Label L T) (V : L.Sub Unit) : Measure T := Classical.epsilon fun ν => ∀ E, MeasurableSet E → ν E = .ofReal (rk (u E ⊓ V))

theorem lawOn_eq {u : Label L T} {V} {ν : Measure T} (h : ∀ E, MeasurableSet E → ν E = .ofReal (rk (u E ⊓ V))) : u.lawOn V = ν :=
  Measure.ext fun E m => (Classical.epsilon_spec (p := fun ν : Measure T => ∀ E, MeasurableSet E → ν E = .ofReal (rk (u E ⊓ V))) ⟨ν, h⟩ E m).trans (h E m).symm

theorem lawOn_map (w : Label L T) {f : T → U} {m V} (v : MeasurableSet V) : (w.map f m).lawOn (w V) = (w.law.restrict V).map f :=
  lawOn_eq fun E e => by simp [Measure.map_apply m, e, m e, ← w.inter (m e) v, w.rk_eq ((m e).inter v)]

@[simp] theorem lawOn_image (u : Label L T) (φ : Emb L L') (V) : (u.image φ).lawOn (φ V) = u.lawOn V := by
  simp only [lawOn, image_apply, ← Hom.map_inf, Emb.rk_eq]

end Galois.Label

namespace Points.Isotropic

abbrev Slot := Bool × ℕ

structure Slots where
  S : Set Site
  countable : S.Countable
  γ : Slot → Perm Site
  disjoint : Pairwise fun a b => Disjoint (γ a '' S) (γ b '' S)

namespace Slots
variable (s : Slots) {A B : Set Slot} {a b : Slot} {p : Perm Site}

def sites (A : Set Slot) : Set Site := ⋃ a ∈ A, s.γ a '' s.S

def Takes (p : Perm Site) (a b : Slot) : Prop := a.1 = b.1 ∧ ∀ x ∈ s.S, p (s.γ a x) = s.γ b x

theorem countable_sites : (s.sites A).Countable := A.to_countable.biUnion fun _ _ => s.countable.image _
theorem sites_mono (l : A ⊆ B) : s.sites A ⊆ s.sites B := biUnion_subset_biUnion_left l
theorem sites_union : s.sites (A ∪ B) = s.sites A ∪ s.sites B := biUnion_union ..

theorem forall_sites {q : Site → Prop} : (∀ x ∈ s.sites A, q x) ↔ ∀ a ∈ A, ∀ x ∈ s.S, q (s.γ a x) :=
  iUnion₂_subset_iff.trans (forall₂_congr fun _ _ => forall_mem_image)

theorem disjoint_sites (d : Disjoint A B) : Disjoint (s.sites A) (s.sites B) :=
  disjoint_iUnion₂_left.2 fun _ a => disjoint_iUnion₂_right.2 fun _ b => s.disjoint (d.ne_of_mem a b)

theorem exists_takes {α : Type} [Countable α] {e f : α → Slot} (i : e.Injective) (j : f.Injective) (k : ∀ a, (e a).1 = (f a).1) :
    ∃ p, ∀ a, s.Takes p (e a) (f a) :=
  (Site.exists_glue (T := fun a => s.γ (e a) '' s.S) (fun _ => s.countable.image _) (fun a => s.γ (f a) * (s.γ (e a))⁻¹)
    (fun _ _ n => s.disjoint (i.ne n)) fun _ _ n => by simpa [image_image] using s.disjoint (j.ne n)).imp fun p h a =>
      ⟨k a, fun x m => by simpa using h a _ ⟨x, m, rfl⟩⟩

theorem image_sites {α : Type} {e f : α → Slot} (h : ∀ a, s.Takes p (e a) (f a)) : p '' s.sites (range e) = s.sites (range f) := by
  simp only [sites, biUnion_range, image_iUnion, image_image]; exact iUnion_congr fun a => image_congr (h a).2

end Slots

abbrev entry [Ranked L] {I : Type} (g : Label L (Matrix I I ℂ)) (a b : I) : Label L ℂ := g.map (· a b) (measurable_entry a b)

structure Labels (L : Lin) [Sited L] (d : ℕ) extends Slots where
  g : Label L (Matrix Slot Slot ℂ)
  copy {p a b a' b'} : toSlots.Takes p a a' → toSlots.Takes p b b' → (entry g a b).image (perm p) = entry g a' b'
  spread : ∃ D, Spread g.law D d

namespace Labels
variable [Sited L] {d : ℕ} (G : Labels L d)

theorem on {A a b} (h : a ∈ A) (k : b ∈ A) : (entry G.g a b).In (On (G.sites A)) := fun V =>
  (on_iff G.countable_sites).2 fun _ f => congr($(G.copy ⟨rfl, G.forall_sites.1 f a h⟩ ⟨rfl, G.forall_sites.1 f b k⟩) V)

structure Window (C : Class L) (a : ℕ) (B : Set Slot) (u : Label L T) : Prop where
  frozen : ∀ b ∈ B, b.1 = false
  mem {P : Class L} : P.Closed → (∀ b ∈ B, (entry G.g b (true, a)).In P) → C ⊓ On (G.sites B) ≤ P → u.In P
  commute : u.Commute G.g
  inv {ι : Type} [Finite ι] {X : L.Sub ι} : G.g.Inv X → On (G.sites B)ᶜ X → u.Inv X

variable {G} {C : Class L} {a : ℕ} {B : Set Slot} {u : Label L T}

theorem Window.map (w : G.Window C a B u) {f : T → U} {m} : G.Window C a B (u.map f m) :=
  ⟨w.frozen, fun c h l => (w.mem c h l).map, w.commute.map_left, fun i o => u.inv_le_map (w.inv i o)⟩

theorem Window.on (w : G.Window C a B u) : u.In (On (G.sites (insert (true, a) B))) :=
  w.mem (On.closed _) (fun _ m => G.on (.inr m) (.inl rfl)) fun _ _ _ h => On.mono h.2 (G.sites_mono (subset_insert ..))

end Labels
end Points.Isotropic
end GaussianFoundations
