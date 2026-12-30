import Gln.GaussianModel.SteinbergForms.Canonical.Twins.LengthsAtDepth

noncomputable section
namespace SteinbergForms.Canonical
open GaussianFoundations GaussianFoundations.Galois Maass RankTwoForms ValuedField Lin.Sub PairedFactors

variable {K : Lin} [Tensor K] [ValuedField K] {P ι κ α : Type} [Finite ι] [Finite κ]

variable (K P) in
structure FunctionFieldWithConstants where
  Mem {ι : Type} [Finite ι] : (P → K.Sub ι) → Prop
  const {ι : Type} [Finite ι] (X : K.Sub ι) : Mem fun _ => X
  inf {ι : Type} [Finite ι] {A B : P → K.Sub ι} : Mem A → Mem B → Mem fun y => A y ⊓ B y
  map {ι κ : Type} [Finite ι] [Finite κ] {A : P → K.Sub ι} (f : Mat ι κ) : Mem A → Mem fun y => (A y).map f
  comap {ι κ : Type} [Finite ι] [Finite κ] {A : P → K.Sub κ} (f : Mat ι κ) : Mem A → Mem fun y => (A y).comap f
  perm {ι : Type} [Finite ι] {A : P → K.Sub ι} (g : Equiv.Perm Site) : Mem A → Mem fun y => perm g (A y)
  exists_on {ι : Type} [Finite ι] {A : P → K.Sub ι} : Mem A → ∃ S : Set Site, S.Countable ∧ ∀ y, On S (A y)

namespace FunctionFieldWithConstants
variable (𝓐 : FunctionFieldWithConstants K P) (w : Weight P)

def Lat (H : P → K.Mod ι) : Prop := ∃ (κ : Type) (_ : Finite κ) (A : P → K.Sub (κ ⊕ ι)), 𝓐.Mem A ∧ (fun y => (sub (A y)).relImage (ball 0)) = H

open Classical in
def Separates (S : Set P) : Prop := ∀ θ > 0, ∀ ε > 0, ∃ I : P → K.Mod Unit, 𝓐.Lat I ∧ (∀ y, I y ≤ ball 0) ∧
  (w fun y => if y ∈ S then dep θ (ball 0) (I y) else dep θ (I y) ⊥) ≤ ε

variable {𝓐} {H I : P → K.Mod ι} {A : P → K.Sub ι}

theorem Mem.lat (a : 𝓐.Mem A) : 𝓐.Lat fun y => sub (A y) :=
  ⟨Unit, inferInstance, _, 𝓐.comap .snd a, by ext; simpa [Lin.Sub.Rel] using fun _ => ⟨0, zero_mem _⟩⟩

namespace Lat

theorem const (M : K.Mod ι) : 𝓐.Lat fun _ => M :=
  have ⟨_, r⟩ := exists_preservesProductLengths M Set.countable_empty (by simp); ⟨ι, ‹_›, _, 𝓐.const _, funext fun _ => r.image⟩

protected theorem map (h : 𝓐.Lat H) (f : Mat ι κ) : 𝓐.Lat fun y => (H y).map f := by
  obtain ⟨α, _, A, a, rfl⟩ := h
  refine ⟨α, ‹_›, _, 𝓐.map (.prod (1 : Mat α α) f) a, ?_⟩
  ext y z; simp only [relImage, Hom.map_map, mem_map, mem_inf, mem_comap]
  constructor
  · rintro ⟨_, ⟨b, v, m, rfl⟩, e⟩; exact ⟨_, ⟨v, ⟨by simpa using b, m⟩, rfl⟩, by simpa using e⟩
  · rintro ⟨_, ⟨v, ⟨b, m⟩, rfl⟩, e⟩; exact ⟨(Mat.prod (1 : Mat α α) f).app v, ⟨by simpa using b, v, m, rfl⟩, by simpa using e⟩

protected theorem comap (h : 𝓐.Lat H) (f : Mat κ ι) : 𝓐.Lat fun y => (H y).comap f := by
  obtain ⟨α, _, A, a, rfl⟩ := h
  exact ⟨α, ‹_›, _, 𝓐.comap (.prod (1 : Mat α α) f) a, by ext; simp [Lin.Sub.Rel]⟩

theorem inf (h : 𝓐.Lat H) (k : 𝓐.Lat I) : 𝓐.Lat fun y => H y ⊓ I y := by
  obtain ⟨α, _, A, a, rfl⟩ := h
  obtain ⟨β, _, B, b, rfl⟩ := k
  refine ⟨α ⊕ β, inferInstance, _, 𝓐.inf (𝓐.comap (.prod .fst 1) a) (𝓐.comap (.prod .snd 1) b), ?_⟩
  ext; rw [← ball_prod]; simp only [mem_relImage, mem_inf]
  exact ⟨fun ⟨v, m, r⟩ => ⟨⟨_, m.1, by simp_all [Lin.Sub.Rel]⟩, _, m.2, by simp_all [Lin.Sub.Rel]⟩,
    fun ⟨⟨u, a, r⟩, v, b, s⟩ => ⟨Sum.elim u v, by simp [-ball_prod, a, b], by simp_all [Lin.Sub.Rel]⟩⟩

theorem sup (h : 𝓐.Lat H) (k : 𝓐.Lat I) : 𝓐.Lat fun y => H y ⊔ I y := by simp only [Lin.Sub.sup_eq_map]; exact ((h.comap _).inf (k.comap _)).map _

theorem finsetSup {H : α → P → K.Mod ι} (h : ∀ i, 𝓐.Lat (H i)) (s : Finset α) : 𝓐.Lat fun y => s.sup (H · y) :=
  s.cons_induction (const ⊥) fun i _ _ k => by simpa using (h i).sup k

theorem finsetInf {H : α → P → K.Mod ι} (h : ∀ i, 𝓐.Lat (H i)) (s : Finset α) : 𝓐.Lat fun y => s.inf (H · y) :=
  s.cons_induction (const ⊤) fun i _ _ k => by simpa using (h i).inf k

protected theorem pow {I} (h : 𝓐.Lat I) : 𝓐.Lat fun y => (I y).pow ι := by
  have := Fintype.ofFinite ι
  convert finsetInf (fun i : ι => h.comap (.pull fun _ => i)) .univ using 2; ext; simp [Function.comp_def]

protected theorem relImage {R : P → K.Mod (ι ⊕ κ)} (h : 𝓐.Lat H) (r : 𝓐.Lat R) : 𝓐.Lat fun y => (R y).relImage (H y) := ((h.comap _).inf r).map _

theorem act (h : 𝓐.Lat H) (f : K.Map ι κ) : 𝓐.Lat fun y => f.act (H y) := by simp only [act_eq_relImage]; exact h.relImage (const _)

theorem lat_preact (h : 𝓐.Lat H) (f : K.Map κ ι) : 𝓐.Lat fun y => f.submodulePreimage (H y) := by simp only [preact_eq_relPreimage]; exact ((h.comap _).inf (const _)).map _

protected theorem twist (h : 𝓐.Lat H) (t) : 𝓐.Lat fun y => twist t (H y) := by simpa using h.act (scalarMap t)

protected theorem move (h : 𝓐.Lat H) (g) : 𝓐.Lat fun y => move g (H y) := by
  obtain ⟨α, _, A, a, rfl⟩ := h
  exact ⟨α, ‹_›, _, 𝓐.perm g a, by simp⟩

theorem exists_lies (h : 𝓐.Lat H) : ∃ S : Set Site, S.Countable ∧ ∀ y, Lies S (H y) := by
  obtain ⟨α, _, A, a, rfl⟩ := h
  obtain ⟨S, c, o⟩ := 𝓐.exists_on a
  exact ⟨S, c, fun y => by have := o y; sites⟩

end Lat

theorem Separates.mono {𝓑 : FunctionFieldWithConstants K P} {w S} (h : 𝓐.Separates w S) (l : ∀ {ι : Type} [Finite ι] {A : P → K.Sub ι}, 𝓐.Mem A → 𝓑.Mem A) : 𝓑.Separates w S :=
  fun θ p ε q => have ⟨I, ⟨κ, f, A, a, e⟩, k⟩ := h θ p ε q; ⟨I, ⟨κ, f, A, l a, e⟩, k⟩

end SteinbergForms.Canonical.FunctionFieldWithConstants
