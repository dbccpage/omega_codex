import Gln.GaussianModel.Ramanujan.Stability.Basic
import Gln.GaussianModel.Ramanujan.Stability.Heart
import Gln.GaussianModel.Ramanujan.Stability.Mass
import Mathlib.Analysis.Real.Pi.Bounds

noncomputable section

namespace SteinbergForms.Lifting
open CategoryTheory Limits Pretriangulated RamanujanBound Slicing Real

scoped macro_rules | `(tactic| angles) => `(tactic| first | linarith [Real.pi_gt_d2, Real.pi_lt_d2] | (push_cast; linarith [Real.pi_gt_d2, Real.pi_lt_d2]))

variable {D : Type*} [Category* D] [Preadditive D] [HasZeroObject D] [HasShift D ℤ] [∀ n : ℤ, (shiftFunctor D n).Additive] [Pretriangulated D]
  {A K Q Y Y' Z : D} {a b θ θ' t t' : ℝ} {r : ℕ}

theorem exists_pullback {j : K ⟶ Y} {p : Y ⟶ Q} (tri : IsTri j p) (ρ : A ⟶ Q) :
    ∃ (A' : D) (j' : K ⟶ A') (p' : A' ⟶ A) (α : A' ⟶ Y), IsTri j' p' ∧ α ≫ p = p' ≫ ρ := by
  obtain ⟨h, m⟩ := tri
  obtain ⟨A', j', p', m'⟩ := distinguished_cocone_triangle₂ (ρ ≫ h)
  obtain ⟨α, e⟩ := Triangle.coyoneda_exact₃ _ m (p' ≫ ρ) ((Category.assoc ..).trans (comp_distTriang_mor_zero₂₃ _ m'))
  exact ⟨A', j', p', α, ⟨_, m'⟩, e.symm⟩

theorem exists_pushout {j : K ⟶ Y} {p : Y ⟶ Q} (tri : IsTri j p) (ψ : K ⟶ Z) :
    ∃ (Y' : D) (e : Z ⟶ Y') (g : Y' ⟶ Q) (φ : Y ⟶ Y'), IsTri e g ∧ j ≫ φ = ψ ≫ e ∧ φ ≫ g = p := by
  obtain ⟨h, m⟩ := tri
  obtain ⟨Y', e, g, m'⟩ := distinguished_cocone_triangle₂ (h ≫ ψ⟦(1 : ℤ)⟧')
  obtain ⟨φ, u, v⟩ := complete_distinguished_triangle_morphism₂ _ _ m m' ψ (𝟙 Q) (Category.id_comp _).symm
  exact ⟨Y', e, g, φ, ⟨_, m'⟩, u, v.symm.trans (Category.comp_id _)⟩

variable (σ : Stability D)

def Rel (θ : ℝ) (H : ∀ Z, (Y ⟶ Z) → Prop) (ρ : A ⟶ Y) : Prop := ∀ Z φ, σ.above θ Z → H Z φ → ρ ≫ φ = 0

def Closed (θ t : ℝ) (H : ∀ Z, (Y ⟶ Z) → Prop) : Prop :=
  ∀ Z φ, σ.above θ Z → (∀ A (ρ : A ⟶ Y), σ.below t A → Rel σ θ H ρ → ρ ≫ φ = 0) → H Z φ

def Reflective : Prop := ∀ ⦃θ⦄ ⦃Y : D⦄ ⦃H⦄, Closed σ θ (θ + 5 / 2) H →
  ∃ (K Q : D) (j : K ⟶ Y) (p : Y ⟶ Q), IsTri j p ∧ σ.below (θ + 5 / 2) K ∧ σ.above θ Q ∧ H Q p ∧ Rel σ θ H j

variable {σ}

namespace Closed

variable {H H' : ∀ Z, (Y ⟶ Z) → Prop}

theorem mono (h : Closed σ θ t H) (l : θ ≤ θ' := by angles) (l' : t ≤ t' := by angles) : Closed σ θ' t' H :=
  fun Z φ z k => h Z φ z.mono fun A ρ a e => k A ρ a.mono fun Z φ z => e Z φ z.mono

theorem of_imp (h : Closed σ θ t H') (i : ∀ Z φ, σ.above θ Z → H Z φ → H' Z φ) {φ} (z : σ.above θ Z)
    (k : ∀ A (ρ : A ⟶ Y), σ.below t A → Rel σ θ H ρ → ρ ≫ φ = 0) : H' Z φ :=
  h Z φ z fun A ρ a e => k A ρ a fun Z φ z m => e Z φ z (i Z φ z m)

theorem congr (h : Closed σ θ t H) (i : ∀ Z φ, σ.above θ Z → (H Z φ ↔ H' Z φ)) : Closed σ θ t H' :=
  fun Z φ z k => (i Z φ z).1 (h.of_imp (fun Z φ z => (i Z φ z).2) z k)

theorem all {ι : Sort*} {H : ι → ∀ Z, (Y ⟶ Z) → Prop} (h : ∀ i, Closed σ θ t (H i)) : Closed σ θ t fun Z φ => ∀ i, H i Z φ :=
  fun _ _ z k i => (h i).of_imp (fun _ _ _ m => m i) z k

theorem and (h : Closed σ θ t H) (h' : Closed σ θ t H') : Closed σ θ t fun Z φ => H Z φ ∧ H' Z φ :=
  fun _ _ z k => ⟨h.of_imp (fun _ _ _ m => m.1) z k, h'.of_imp (fun _ _ _ m => m.2) z k⟩

theorem kills (ρ : A ⟶ Y) (h : σ.below t A) : Closed σ θ t fun _ φ => ρ ≫ φ = 0 := fun _ _ _ k => k A ρ h fun _ _ _ => id

theorem comp (h : Closed σ θ t H) (f : Y ⟶ Y') : Closed σ θ t fun Z φ => H Z (f ≫ φ) :=
  fun Z φ z k => h Z _ z fun A ρ a e => by simpa using k A (ρ ≫ f) a fun Z φ z m => by simpa using e Z _ z m

end Closed

variable (D) in
structure Sector (r : ℕ) where
  σ : Stability D
  reflective : Reflective σ
  τ : D ⥤ D
  [equivalence : τ.IsEquivalence]
  [commShift : τ.CommShift ℤ]
  [triangulated : τ.IsTriangulated]
  turns : σ.Turns σ.toSlicing τ.obj (1 / 100)
  x : Fin r → ∀ E, E ⟶ τ.obj E
  comp_x (i) {E F} (f : E ⟶ F) : f ≫ x i F = x i E ≫ τ.map f
  x_twist (i E) : x i (τ.obj E) = τ.map (x i E)
  isZero {E} : (∀ i, x i E = 0) → IsZero E

namespace Sector

attribute [instance] equivalence commShift triangulated
attribute [reassoc] comp_x

variable (S : Sector D r)

theorem below (h : S.σ.below a A) (l : a + 1 / 100 ≤ b := by angles) : S.σ.below b (S.τ.obj A) := (S.turns.below h).mono

theorem above (h : S.σ.above a A) (l : b + 1 / 100 ≤ a := by angles) : S.σ.above b (S.τ.obj A) := (S.turns.above h).mono

theorem x_comm (i j E) : S.x i E ≫ S.x j _ = S.x j E ≫ S.x i _ := by rw [S.comp_x, S.x_twist]

theorem exists_untwist (h : S.σ.below t A) (q : A ⟶ S.τ.obj Y) :
    ∃ (A' : D) (e : S.τ.obj A' ≅ A) (ρ : A' ⟶ Y), S.σ.below (t + 1 / 100) A' ∧ ∀ {Z} (φ : Y ⟶ Z), ρ ≫ φ = 0 ↔ q ≫ S.τ.map φ = 0 := by
  have e := S.τ.objObjPreimageIso A
  refine ⟨_, e, S.τ.preimage (e.hom ≫ q), S.σ.below_iff.2 fun B k => (Perp.map_iff S.τ).1 ((h.of_iso e.symm).perp (S.above k (b := t))), fun φ => ?_⟩
  simp [← S.τ.map_eq_zero_iff (f := _ ≫ φ)]

theorem closed_span {H : ∀ Z, (Y' ⟶ Z) → Prop} (h : Closed S.σ (θ - 1 / 100) t H) {j : K ⟶ A} {p : A ⟶ Y'} (tri : IsTri j p)
    (b : S.σ.below t K) (q : A ⟶ S.τ.obj Y) (l : t ≤ θ + 3 := by angles) :
    Closed S.σ θ (t + 1 / 100) fun Z φ => ∃ ψ, p ≫ ψ = q ≫ S.τ.map φ ∧ H (S.τ.obj Z) ψ := by
  intro Z φ z k
  have key {X} (x : S.σ.below t X) (α : X ⟶ A) (e : Rel S.σ (θ - 1 / 100) H (α ≫ p)) : α ≫ q ≫ S.τ.map φ = 0 := by
    obtain ⟨X', -, ρ, x, i⟩ := S.exists_untwist x (α ≫ q)
    simp only [Category.assoc] at i
    exact (i φ).1 (k _ ρ x fun Z φ z ⟨ψ, u, v⟩ => (i φ).2 (by simpa [u] using e _ ψ (S.above z) v))
  obtain ⟨ψ, e⟩ := tri.desc _ (key b j fun _ _ _ _ => by rw [tri.zero, zero_comp])
  refine ⟨ψ, e, h _ ψ (S.above z) fun X ρ x m => ?_⟩
  obtain ⟨X', j', p', α, t', w⟩ := exists_pullback tri ρ
  refine t'.cancel_right ((b.shift (θ := θ - 1 / 100) 1).perp (S.turns.above z)) ?_
  rw [← reassoc_of% w, e, comp_zero]
  exact key (t'.isExt.below₂ b x) α fun Z φ z n => by rw [w, Category.assoc, m Z φ z n, comp_zero]

variable [IsTriangulated D]

theorem ext (h : S.σ.below a A) (k : S.σ.above b Z) {f g : A ⟶ Z} (e : ∀ i, f ≫ S.x i Z = g ≫ S.x i Z) (l : a ≤ b + 31 / 10 := by angles) :
    f = g := by
  obtain ⟨C, _, c⟩ := IsTri.cone (f - g)
  obtain ⟨I, p, j, w, -, t, _, t'⟩ := exists_image (σ := S.σ.toSlicing) (θ := b - 1 / 100) c h.mono k.mono
  have low : S.σ.above b I := t.isExt.above₁ k (S.σ.above_hi ..)
  have z i : p ≫ S.x i I = 0 := (t.map S.τ).cancel_left (h.perp ((S.turns.above (S.σ.above_hi ..)).shift (θ := a) (-1))) <| by
    simp [← S.comp_x, reassoc_of% w, e]
  have : IsZero I := S.isZero fun i => by
    obtain ⟨v, u⟩ := t'.desc _ (z i)
    rw [← u, (S.σ.below_lo ..).perp (S.turns.above low) le_rfl v, comp_zero]
  rw [← sub_eq_zero, ← w, this.eq_of_src j 0, comp_zero]

end Sector
end SteinbergForms.Lifting
