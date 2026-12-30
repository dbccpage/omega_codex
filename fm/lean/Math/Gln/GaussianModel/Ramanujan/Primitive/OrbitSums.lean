import Mathlib

namespace RamanujanBound

open Finset

variable (Γ : Type*) {X Y M : Type*} [Group Γ] [MulAction Γ X] [MulAction Γ Y] [AddCommMonoid M]

structure IsReps (P : X → Prop) (R : Finset X) : Prop where
  smul (γ : Γ) {x} : x ∈ R → P (γ • x)
  exists_smul {x} : P x → ∃ γ : Γ, γ • x ∈ R
  free {γ : Γ} {x} : x ∈ R → γ • x ∈ R → γ = 1

namespace IsReps

variable {Γ} {P : X → Prop} {Q : Y → Prop} {R R' : Finset X} {S : Finset Y} {x : X}

theorem mem (h : IsReps Γ P R) (m : x ∈ R) : P x := by simpa using h.smul 1 m

theorem invariant (h : IsReps Γ P R) (γ : Γ) (p : P x) : P (γ • x) := by
  obtain ⟨δ, m⟩ := h.exists_smul p
  simpa [mul_smul] using h.smul (γ * δ⁻¹) m

theorem unique (h : IsReps Γ P R) {γ δ : Γ} (m : γ • x ∈ R) (m' : δ • x ∈ R) : γ = δ :=
  mul_inv_eq_one.1 (h.free m' (by simpa [mul_smul]))

theorem _root_.RamanujanBound.exists_isReps (inv : ∀ (γ : Γ) x, P x → P (γ • x)) (free : ∀ (γ : Γ) x, P x → γ • x = x → γ = 1) (T : Finset X)
    (h : ∀ x, P x → ∃ γ : Γ, γ • x ∈ T) : ∃ R, IsReps Γ P R := by
  classical
  let r (x : X) : X := (Quotient.mk (MulAction.orbitRel Γ X) x).out
  have orbit (x) : ∃ γ : Γ, γ • x = r x := Quotient.mk_out (s := MulAction.orbitRel Γ X) x
  have same (γ : Γ) (x) : r (γ • x) = r x := congrArg Quotient.out (Quotient.sound (MulAction.mem_orbit x γ))
  have idem (x) : r (r x) = r x := by obtain ⟨γ, e⟩ := orbit x; rw [← e, same, e]
  refine ⟨(T.filter P).image r, fun γ x m => ?_, fun {x} p => ?_, fun {γ x} m m' => ?_⟩
  · obtain ⟨x, p, rfl⟩ := mem_image.1 m
    obtain ⟨δ, e⟩ := orbit x
    exact inv _ _ (e ▸ inv _ _ (mem_filter.1 p).2)
  · obtain ⟨γ, m⟩ := h x p
    obtain ⟨δ, e⟩ := orbit x
    exact ⟨δ, mem_image.2 ⟨γ • x, mem_filter.2 ⟨m, inv _ _ p⟩, by rw [same, e]⟩⟩
  · obtain ⟨x, p, rfl⟩ := mem_image.1 m
    obtain ⟨y, -, e⟩ := mem_image.1 m'
    obtain ⟨δ, e'⟩ := orbit x
    exact free γ (r x) (e' ▸ inv _ _ (mem_filter.1 p).2) (by rw [← e, ← idem, e, same, idem])

theorem transport (hR : IsReps Γ P R) (hS : IsReps Γ Q S) {s : X → Finset Y} {t : Y → Finset X}
    (h : ∀ x y, P x ∧ y ∈ s x ↔ Q y ∧ x ∈ t y) (inv : ∀ (γ : Γ) x y, P x → y ∈ s x → γ • y ∈ s (γ • x)) (F : X → Y → M)
    (hF : ∀ (γ : Γ) x y, P x → y ∈ s x → F (γ • x) (γ • y) = F x y) : ∑ x ∈ R, ∑ y ∈ s x, F x y = ∑ y ∈ S, ∑ x ∈ t y, F x y := by
  choose! a ha using fun x => hR.exists_smul (x := x)
  choose! b hb using fun y => hS.exists_smul (x := y)
  have move (γ : Γ) {x y} (p : P x ∧ y ∈ s x) : P (γ • x) ∧ γ • y ∈ s (γ • x) := ⟨hR.invariant γ p.1, inv γ x y p.1 p.2⟩
  rw [sum_sigma', sum_sigma']
  refine sum_nbij' (fun z => ⟨b z.2 • z.2, b z.2 • z.1⟩) (fun z => ⟨a z.2 • z.2, a z.2 • z.1⟩) ?_ ?_ ?_ ?_ ?_ <;>
    simp only [Sigma.forall, mem_sigma, and_imp]
  · exact fun x y m m' => ⟨hb _ ((h x y).1 ⟨hR.mem m, m'⟩).1, ((h _ _).1 (move _ ⟨hR.mem m, m'⟩)).2⟩
  · exact fun y x m m' => ⟨ha _ ((h x y).2 ⟨hS.mem m, m'⟩).1, (move _ ((h x y).2 ⟨hS.mem m, m'⟩)).2⟩
  · intro x y m m'
    have : a (b y • x) * b y = 1 := hR.free m (by rw [mul_smul]; exact ha _ (hR.smul _ m))
    simp [smul_smul, this]
  · intro y x m m'
    have : b (a x • y) * a x = 1 := hS.free m (by rw [mul_smul]; exact hb _ (hS.smul _ m))
    simp [smul_smul, this]
  · exact fun x y m m' => (hF _ _ _ (hR.mem m) m').symm

theorem sum_eq (h : IsReps Γ P R) (h' : IsReps Γ P R') (F : X → M) (hF : ∀ (γ : Γ) x, P x → F (γ • x) = F x) :
    ∑ x ∈ R, F x = ∑ x ∈ R', F x := by
  simpa using h.transport h' (s := fun x => {x}) (t := fun x => {x}) (by aesop) (by simp) (fun x _ => F x) fun γ x _ p _ => hF γ x p

end IsReps

end RamanujanBound
