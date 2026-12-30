import Gln.GaussianModel.Ramanujan.Cycles.Basic
import Gln.GaussianModel.Ramanujan.Variety.Points.LocalTriviality

noncomputable section
namespace RamanujanBound.Variety
open Function CategoryTheory Covering
variable {k : Type} [CommRing k] {X : Variety k} {Γ M : Type} [Group Γ] [AddCommGroup M] [Module ℂ M] {C : X.Covering Γ}
  {ρ : Representation ℂ Γ M} {B : Type*} [AddCommGroup B] [Module ℂ B] {V : X.Mod} {x : X.Point} {γ : Γ}

namespace Covering.Piece
variable {T U : C.Piece}

def coeff (T : C.Piece) (ρ : Representation ℂ Γ M) (m : M) (x : X.Point) : M := ρ (Classical.epsilon fun γ => (x, γ) ∈ T.pts)⁻¹ m

theorem coeff_of_mem (h : (x, γ) ∈ T.pts) (m : M) : T.coeff ρ m x = ρ γ⁻¹ m := by
  rw [coeff, ← T.unique h (Classical.epsilon_spec (p := fun γ => (x, γ) ∈ T.pts) ⟨γ, h⟩)]

theorem base_subset_dom (T : C.Piece) (m : M) : T.base ⊆ C.dom ρ (T.coeff ρ m) := fun _ ⟨_, h⟩ =>
  ⟨T.mem_Z h, fun _ l => by simp [coeff_of_mem h, coeff_of_mem (T.spec h l)]⟩

variable [IsNoetherianRing X.A]

theorem of_coeff_mono (o : V.IsCoherentSupportedIn T.base) (l : T ≤ U) (m : M) : C.of ρ (U.coeff ρ m) V = C.of ρ (T.coeff ρ m) V :=
  of_congr (o.mono (T.base_subset_dom m)) fun _ s => let ⟨_, h⟩ := o.2 s; by rw [coeff_of_mem h, coeff_of_mem (l h)]

theorem of_coeff_smul (o : V.IsCoherentSupportedIn T.base) (γ : Γ) (m : M) : C.of ρ ((γ • T).coeff ρ (ρ γ m)) V = C.of ρ (T.coeff ρ m) V :=
  of_congr (o.mono (T.base_subset_dom m)) fun x s => by
    obtain ⟨δ, h⟩ := o.2 s
    rw [coeff_of_mem h, coeff_of_mem (γ := γ * δ) (by simpa)]; simp

theorem of_coeff_closure (z : x ∈ C.Z) (o : V.Over x) (m : M) : C.of ρ ((C.closure x z 1).coeff ρ m) V = C.symbol ρ x V m := by
  have h := self_mem_closure (γ := 1) z
  rw [of_eq_symbol (base_subset_dom _ m ⟨_, h⟩) o, coeff_of_mem h]; simp

end Covering.Piece

theorem Test.exists_of_pieces [IsNoetherianRing X.A] (l : C.Piece → X.Mod → M →ₗ[ℂ] B)
    (null : ∀ T (V : X.Mod) [Module.Finite X.A V], X.Null V → l T V = 0)
    (ext : ∀ T (U V W : X.Mod) [Module.Finite X.A V], X.supp V ⊆ T.base → Mod.IsExt U V W → l T V = l T U + l T W)
    (mono : ∀ T U (V : X.Mod) [Module.Finite X.A V], X.supp V ⊆ T.base → T ≤ U → l T V = l U V)
    (smul : ∀ (γ : Γ) T (V : X.Mod) [Module.Finite X.A V] (m), X.supp V ⊆ T.base → l (γ • T) V (ρ γ m) = l T V m) :
    ∃ φ : C.Test ρ →ₗ[ℂ] B, ∀ (T : C.Piece) (V : X.Mod) [Module.Finite X.A V] (m), X.supp V ⊆ T.base → φ (C.of ρ (T.coeff ρ m) V) = l T V m := by
  classical
  let L x := l (if z : x ∈ C.Z then C.closure x z 1 else ⊥)
  have key {T : C.Piece} {x γ} {V : X.Mod} (h : (x, γ) ∈ T.pts) (o : V.Over x) m : L x V m = l T V (ρ γ m) := by
    have := o.1
    have s γ : X.supp V ⊆ (C.closure x (T.mem_Z h) γ).base := by rw [base_closure]; exact o.on.2
    simp only [L, T.mem_Z h, ↓reduceDIte]
    rw [← smul γ _ V m (s 1), smul_closure, mono _ T V (s _) (by simpa)]
  refine ⟨lift fun x V => L x V, fun T V _ m s => ?_⟩
  refine V.devissage (P := fun V => V.IsCoherentSupportedIn T.base → lift (fun x V => L x V) (C.of ρ (T.coeff ρ m) V) = l T V m) (fun V _ n _ => ?_) (fun x e g _ => ?_)
    (fun U V W _ _ _ f g i s e p q o => ?_) (.of_finite s)
  · simp [of_null n, null T V n]
  · obtain ⟨γ, h⟩ := s e
    rw [of_eq_symbol (T.base_subset_dom m (s e)) (x.over.twist g), lift_symbol _ (T.mem_Z h) (x.over.twist g), key h (x.over.twist g), T.coeff_of_mem h]
    · simp
    refine fun c => ⟨fun _ o n => ?_, fun {x U V W} f g d o i e s => ?_, fun {x y V} d le o => ?_⟩ <;> have := o.1
    · simp [L, null _ _ n]
    · exact LinearMap.congr_fun (ext _ U V W (by simpa only [d.1, ↓reduceDIte, base_closure] using o.on.2) ⟨f, g, i, e, s⟩) _
    · have h := self_mem_closure (γ := 1) d.1
      rw [key h (o.mono le), key (Piece.spec _ h le) o]; simp [d.2 y le]
  · have e : Mod.IsExt U V W := ⟨f, g, i, e, s⟩
    rw [(C.isAdditive_of ρ _).ext (o.mono (T.base_subset_dom m)) e, map_add, p (o.left e), q (o.right e), ext T U V W o.2 e]; rfl

end RamanujanBound.Variety
