import Gln.GaussianModel.Foundations.Galois.Action

noncomputable section
namespace GaussianFoundations.Galois
open Lin.Sub MeasureTheory Equiv
variable {L L' : Lin} {ι : Type} [Finite ι] {T U G : Type*} [MeasurableSpace T] [MeasurableSpace U] [MeasurableSpace G]

structure Label (L : Lin) [Ranked L] (T : Type*) [MeasurableSpace T] where
  event : Set T → L.Sub Unit
  law : Measure T
  prob : IsProbabilityMeasure law
  union {V V'} : MeasurableSet V → MeasurableSet V' → event (V ∪ V') = event V ⊔ event V'
  rk_eq {V} : MeasurableSet V → rk (event V) = law.real V
  junk {V} : ¬MeasurableSet V → event V = ⊥

namespace Label
attribute [instance] prob

section
variable [Ranked L] [Ranked L']

instance : CoeFun (Label L T) fun _ => Set T → L.Sub Unit := ⟨event⟩

variable (u : Label L T) {V : Set U}

def In (P : Class L) : Prop := ∀ V, P (u V)

open Classical in
def map (f : T → U) (m : Measurable f := by fun_prop) : Label L U where
  event V := if MeasurableSet V then u (f ⁻¹' V) else ⊥
  law := u.law.map f
  prob := ⟨by simp [Measure.map_apply m]⟩
  union h h' := by simp [h, h', u.union (m h) (m h')]
  rk_eq h := by simp [h, u.rk_eq (m h), map_measureReal_apply m h]
  junk h := by simp [h]

def image (φ : Emb L L') : Label L' T :=
  ⟨fun V => φ (u V), u.law, u.prob, fun h h' => by simp [u.union h h'], fun h => by simp [u.rk_eq h], fun h => by simp [u.junk h]⟩

@[simp] theorem map_apply {f : T → U} {m} (h : MeasurableSet V) : u.map f m V = u (f ⁻¹' V) := by simp [map, h]
@[simp] theorem law_map {f : T → U} {m} : (u.map f m).law = u.law.map f := rfl
@[simp] theorem image_apply (φ : Emb L L') (V) : u.image φ V = φ (u V) := rfl
@[simp] theorem law_image (φ : Emb L L') : (u.image φ).law = u.law := rfl

def sum (A : SimpleFunc T (L.Sub ι)) : L.Sub ι := A.range.sup fun X => X ⊓ (u (A ⁻¹' {X})).pow ι

def integral (A : T → L.Sub ι) : L.Sub ι :=
  Classical.epsilon fun X => ∀ B : SimpleFunc T (L.Sub ι), Set.range B ⊆ Set.range A → dist X (u.sum B) = ∫ t, dist (A t) (B t) ∂u.law

def IsMul [Mul G] [MeasurableMul₂ G] (a b c : Label L G) : Prop :=
  ∃ w : Label L (G × G), w.map Prod.fst = a ∧ w.map Prod.snd = b ∧ w.map (fun p => p.1 * p.2) = c

end

variable [Sited L] [Mul G] [MeasurableMul₂ G]

structure IsCocycle (c : Label L G) (S : Set Site) (g : Perm Site) : Prop where
  countable : S.Countable
  disjoint : Disjoint S (g '' S)
  on : c.In (On (S ∪ g '' S))
  mul (h k : Perm Site) : (∀ s ∈ S, h s = g s ∧ k s = s ∧ h (g s) = k (g s)) → IsMul c (c.image (perm h)) (c.image (perm k))

def Solves (u c : Label L G) (S : Set Site) (g : Perm Site) : Prop := u.In (On S) ∧ IsMul c (u.image (perm g)) u

end Label

def Action.Normal [Sited L] [Group G] [TopologicalSpace G] (ρ : Action G L) (u : Label L G) : Prop :=
  ∀ g V, MeasurableSet V → ρ g (u V) = u ((· * g⁻¹) ⁻¹' V)

end GaussianFoundations.Galois
