import Gln.Reciprocity.RegularWeight.RepresentationTheory.InvariantForms.RightTranslation
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.PolarisedPair.CrystallineTensorChain
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.PolarisedPair.ChangeOfBasis
import Gln.Functoriality.SmallRank.GaloisRepresentations.PotentialAutomorphy.PolarizedPairs
import Gln.Functoriality.SmallRank.NumberFields.Towers.CMFields
import Gln.Functoriality.SmallRank.GaloisRepresentations.PolarisedDeformations.Statement
section

open scoped Matrix

noncomputable section
namespace DeRhamReciprocity
namespace IsotypicForms
open DualPairingRepresentation EquivariantKernel SchurPairingScalar

theorem ocA_holds : OcA := by
  intro k _ n Γ _ θ χ r X X' W W₁ Y φ hC hS hW₁ hP hY hno
  have hφ : Eqv r W φ := hY.2.2
  obtain ⟨ψ, hψ, hψe, hrep⟩ := rep_eqv θ χ r X X' W W₁ φ φ hC hS.2.1 hW₁ hP hφ hφ
  rcases equivariant_zero_or_injective_of_simple hS hψe with h | h
  · intro x hx y hy
    rw [← hY.1] at hx hy
    obtain ⟨u, hu, rfl⟩ := Submodule.mem_map.1 hx
    obtain ⟨w, hw, rfl⟩ := Submodule.mem_map.1 hy
    rw [hrep u hu w hw, h w hw, Matrix.mulVec_zero, dotProduct_zero]
  · exfalso
    apply hno ψ
    refine ⟨?_, h, hψe⟩
    let ψ' : W →ₗ[k] W₁ := ψ.restrict hψ
    have hinj : Function.Injective ψ' := by
      rw [injective_iff_map_eq_zero]
      intro v hv
      exact Subtype.ext (h v v.2 (congrArg Subtype.val hv))
    have hsurj := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (finrank_eq hC.2.1 hP).symm).1 hinj
    apply le_antisymm
    · rintro _ ⟨v, hv, rfl⟩
      exact hψ v hv
    · intro y hy
      obtain ⟨x, hx⟩ := hsurj ⟨y, hy⟩
      exact ⟨x, x.2, congrArg Subtype.val hx⟩

theorem ocB_holds : OcB := by
  intro k _ _ n Γ _ θ χ r X X' W W₁ Y ρ φ hC hS hW₁ hP hρ hY
  have hρm : ∀ w ∈ W, ρ w ∈ W₁ := fun w hw => hρ.1 ▸ Submodule.mem_map_of_mem hw
  have e1 : Eqv r W φ := fun g v hv => hY.2.2 g v (Submodule.mem_sup_left hv)
  have e2 : Eqv r W (φ ∘ₗ ρ) := fun g v hv => by
    simp only [LinearMap.comp_apply]
    rw [hρ.2.2 g v hv, hY.2.2 g _ (Submodule.mem_sup_right (hρm v hv))]
  obtain ⟨a, ha⟩ := pair_scalar θ χ r X X' W W₁ ρ φ φ hC hS hW₁ hP hρ e1 e1
  obtain ⟨b, hb⟩ := pair_scalar θ χ r X X' W W₁ ρ φ (φ ∘ₗ ρ) hC hS hW₁ hP hρ e1 e2
  obtain ⟨c, hc⟩ := pair_scalar θ χ r X X' W W₁ ρ (φ ∘ₗ ρ) φ hC hS hW₁ hP hρ e2 e1
  obtain ⟨d, hd⟩ := pair_scalar θ χ r X X' W W₁ ρ (φ ∘ₗ ρ) (φ ∘ₗ ρ) hC hS hW₁ hP hρ e2 e2
  obtain ⟨s, t, hst, hq⟩ : ∃ s t : k, (s ≠ 0 ∨ t ≠ 0) ∧ a * s * s + (b + c) * s * t + d * t * t = 0 := by
    by_cases ha0 : a = 0
    · exact ⟨1, 0, Or.inl one_ne_zero, by rw [ha0]; ring⟩
    · obtain ⟨s, hs⟩ := IsAlgClosed.exists_root
        (Polynomial.C a * Polynomial.X ^ 2 + Polynomial.C (b + c) * Polynomial.X + Polynomial.C d)
        (by rw [Polynomial.degree_quadratic ha0]; norm_num)
      refine ⟨s, 1, Or.inr one_ne_zero, ?_⟩
      have h0 : Polynomial.eval s
          (Polynomial.C a * Polynomial.X ^ 2 + Polynomial.C (b + c) * Polynomial.X + Polynomial.C d) = 0 := hs
      simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow,
        Polynomial.eval_X] at h0
      linear_combination h0
  let L : (Fin n → k) →ₗ[k] (Fin n → k) := s • LinearMap.id + t • ρ
  have hLa : ∀ v, L v = s • v + t • ρ v := fun v => rfl
  have hLm : ∀ w ∈ W, L w ∈ W ⊔ W₁ := fun w hw => by
    rw [hLa]
    exact add_mem (Submodule.smul_mem _ _ (Submodule.mem_sup_left hw))
      (Submodule.smul_mem _ _ (Submodule.mem_sup_right (hρm w hw)))
  refine ⟨W.map (φ ∘ₗ L), ?_, ?_, ?_, ?_⟩
  · rintro _ ⟨w, hw, rfl⟩
    rw [← hY.1]
    exact Submodule.mem_map_of_mem (hLm w hw)
  · obtain ⟨w, hw, hw0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hS.1
    intro hZ
    have hm : (φ ∘ₗ L) w ∈ W.map (φ ∘ₗ L) := Submodule.mem_map_of_mem hw
    rw [hZ, Submodule.mem_bot] at hm
    have h1 : s • w + t • ρ w = 0 := by
      rw [← hLa]
      exact hY.2.1 _ (hLm w hw) hm
    have hsw : s • w ∈ W ⊓ W₁ := ⟨Submodule.smul_mem _ _ hw, by
      rw [eq_neg_of_add_eq_zero_left h1]
      exact neg_mem (Submodule.smul_mem _ _ (hρm w hw))⟩
    rw [hP.2.2.1, Submodule.mem_bot] at hsw
    rcases hst with hs | ht
    · exact hw0 ((smul_eq_zero.1 hsw).resolve_left hs)
    · rw [hsw, zero_add] at h1
      exact hw0 (hρ.2.1 w hw ((smul_eq_zero.1 h1).resolve_left ht))
  · rintro g _ ⟨w, hw, rfl⟩
    refine ⟨(r g).val *ᵥ w, hS.2.1 g w hw, ?_⟩
    simp only [LinearMap.comp_apply]
    rw [← hY.2.2 g _ (hLm w hw), hLa, hLa, hρ.2.2 g w hw, Matrix.mulVec_add, Matrix.mulVec_smul,
      Matrix.mulVec_smul]
  · rintro _ ⟨u, hu, rfl⟩ _ ⟨w, hw, rfl⟩
    have h1 := ha u hu w hw
    have h2 := hb u hu w hw
    have h3 := hc u hu w hw
    have h4 := hd u hu w hw
    simp only [LinearMap.comp_apply] at h2 h3 h4 ⊢
    rw [hLa, hLa]
    simp only [map_add, map_smul, Matrix.mulVec_add, Matrix.mulVec_smul, dotProduct_add, add_dotProduct,
      dotProduct_smul, smul_dotProduct, smul_eq_mul]
    linear_combination s * s * h1 + s * t * h2 + t * s * h3 + t * t * h4 + (u ⬝ᵥ X.val *ᵥ ρ w) * hq

end IsotypicForms
end DeRhamReciprocity

end
end
section

open scoped Matrix

noncomputable section
namespace DeRhamReciprocity
namespace BlockTriangularFiltration
open FlagRescalingStatements
namespace FiltrationRefinement

def IsCompatibleLevelBasis {k : Type} [Field k] {n : ℕ} {Γ : Type} [Group Γ] (r : Γ →* GL (Fin n) k)
    (X : Matrix (Fin n) (Fin n) k) (Q : GL (Fin n) k) (l : Fin n → ℤ) : Prop :=
  (∀ g, IsLevelBlockTriangular l (Q⁻¹ * r g * Q).val) ∧
    (∀ i j, l i + l j < 0 → (Q.valᵀ * X * Q.val) i j = 0) ∧ (gradedForm l (Q.valᵀ * X * Q.val)).det ≠ 0 ∧
    ∀ a, 0 < a → IsIrreducibleLevelBlock (fun g => grd l (Q⁻¹ * r g * Q).val) l a

def BadF {k : Type} [Field k] {n : ℕ} {Γ : Type} [Group Γ] (r : Γ →* GL (Fin n) k)
    (X : Matrix (Fin n) (Fin n) k) (Q : GL (Fin n) k) (l : Fin n → ℤ) (V : Submodule k (Fin n → k)) :
    Prop :=
  V ≤ LevelSpan₂ l (· = 0) ∧ Inv (fun g => grd l (Q⁻¹ * r g * Q).val) V ∧
    (∀ x ∈ V, ∀ y ∈ V, x ⬝ᵥ gradedForm l (Q.valᵀ * X * Q.val) *ᵥ y = 0) ∧ V ≠ ⊥

def LevelZeroOrthogonal {k : Type} [Field k] {n : ℕ} (l : Fin n → ℤ) (Y : Matrix (Fin n) (Fin n) k)
    (V : Submodule k (Fin n → k)) : Submodule k (Fin n → k) where
  carrier := {x | x ∈ LevelSpan₂ l (· = 0) ∧ ∀ y ∈ V, x ⬝ᵥ gradedForm l Y *ᵥ y = 0}
  add_mem' := by
    intro a b ha hb
    refine ⟨Submodule.add_mem _ ha.1 hb.1, fun y hy => ?_⟩
    rw [add_dotProduct, ha.2 y hy, hb.2 y hy, add_zero]
  zero_mem' := ⟨Submodule.zero_mem _, fun y _ => zero_dotProduct _⟩
  smul_mem' := by
    intro c v hv
    refine ⟨Submodule.smul_mem _ c hv.1, fun y hy => ?_⟩
    rw [smul_dotProduct, hv.2 y hy, smul_zero]

def nonzeroLevelCount {n : ℕ} (l : Fin n → ℤ) : ℕ := (Finset.univ.filter (fun i => l i ≠ 0)).card

def refinedLevel {n : ℕ} (l e : Fin n → ℤ) : Fin n → ℤ := fun i => 2 * l i + e i

def AdaptB {k : Type} [Field k] {n : ℕ} (l : Fin n → ℤ) (A B : Submodule k (Fin n → k))
    (P : GL (Fin n) k) (e : Fin n → ℤ) : Prop :=
  (∀ i j, l i ≠ 0 → P.val i j = if i = j then 1 else 0) ∧
    (∀ i j, l j ≠ 0 → P.val i j = if i = j then 1 else 0) ∧
    (∀ i, l i ≠ 0 → e i = 0) ∧ (∀ i, -1 ≤ e i ∧ e i ≤ 1) ∧
    Submodule.map (Matrix.mulVecLin P.val) (LevelSpan₂ (refinedLevel l e) (· = -1)) = A ∧
    Submodule.map (Matrix.mulVecLin P.val) (LevelSpan₂ (refinedLevel l e) (fun a => a = -1 ∨ a = 0)) = B

def AdaptedLevelZeroBasisExists : Prop := ∀ (k : Type) [Field k] (n : ℕ) (l : Fin n → ℤ) (A B : Submodule k (Fin n → k)),
  A ≤ B → B ≤ LevelSpan₂ l (· = 0) → ∃ (P : GL (Fin n) k) (e : Fin n → ℤ), AdaptB l A B P e

def IsRefinementStep {k : Type} [Field k] {n : ℕ} {Γ : Type} [Group Γ] (r : Γ →* GL (Fin n) k)
    (X : Matrix (Fin n) (Fin n) k) (Q : GL (Fin n) k) (l : Fin n → ℤ) (V : Submodule k (Fin n → k))
    (P : GL (Fin n) k) (e : Fin n → ℤ) : Prop :=
  IsCompatibleLevelBasis r X Q l ∧ BadF r X Q l V ∧ (∀ W, BadF r X Q l W → Module.finrank k V ≤ Module.finrank k W) ∧
    Inv (fun g => grd l (Q⁻¹ * r g * Q).val) (LevelZeroOrthogonal l (Q.valᵀ * X * Q.val) V) ∧
    AdaptB l V (LevelZeroOrthogonal l (Q.valᵀ * X * Q.val) V) P e

def PerpInvF : Prop := ∀ (k : Type) [Field k] (n : ℕ) (Γ : Type) [Group Γ] (θ : Γ → Γ) (χ : Γ → k)
  (r : Γ →* GL (Fin n) k) (X : Matrix (Fin n) (Fin n) k), (∀ g, θ (θ g) = g) → Xᵀ = X → X.det ≠ 0 →
  (∀ g, χ g ≠ 0) → (∀ g, χ g • ((r g).valᵀ * X * (r (θ g)).val) = X) →
  ∀ (Q : GL (Fin n) k) (l : Fin n → ℤ) (V : Submodule k (Fin n → k)), IsCompatibleLevelBasis r X Q l →
    V ≤ LevelSpan₂ l (· = 0) → Inv (fun g => grd l (Q⁻¹ * r g * Q).val) V →
    Inv (fun g => grd l (Q⁻¹ * r g * Q).val) (LevelZeroOrthogonal l (Q.valᵀ * X * Q.val) V)

def RefinedBasisBlockTriangular : Prop := ∀ (k : Type) [Field k] (n : ℕ) (Γ : Type) [Group Γ] (θ : Γ → Γ) (χ : Γ → k)
  (r : Γ →* GL (Fin n) k) (X : Matrix (Fin n) (Fin n) k), (∀ g, θ (θ g) = g) → Xᵀ = X → X.det ≠ 0 →
  (∀ g, χ g ≠ 0) → (∀ g, χ g • ((r g).valᵀ * X * (r (θ g)).val) = X) →
  ∀ Q l V P e, IsRefinementStep r X Q l V P e → ∀ g, IsLevelBlockTriangular (refinedLevel l e) ((Q * P)⁻¹ * r g * (Q * P)).val

def RefinedFormVanishesBelowZero : Prop := ∀ (k : Type) [Field k] (n : ℕ) (Γ : Type) [Group Γ] (θ : Γ → Γ) (χ : Γ → k)
  (r : Γ →* GL (Fin n) k) (X : Matrix (Fin n) (Fin n) k), (∀ g, θ (θ g) = g) → Xᵀ = X → X.det ≠ 0 →
  (∀ g, χ g ≠ 0) → (∀ g, χ g • ((r g).valᵀ * X * (r (θ g)).val) = X) →
  ∀ Q l V P e, IsRefinementStep r X Q l V P e →
    ∀ i j, refinedLevel l e i + refinedLevel l e j < 0 → ((Q * P).valᵀ * X * (Q * P).val) i j = 0

def RefinedGradedFormNondegenerate : Prop := ∀ (k : Type) [Field k] (n : ℕ) (Γ : Type) [Group Γ] (θ : Γ → Γ) (χ : Γ → k)
  (r : Γ →* GL (Fin n) k) (X : Matrix (Fin n) (Fin n) k), (∀ g, θ (θ g) = g) → Xᵀ = X → X.det ≠ 0 →
  (∀ g, χ g ≠ 0) → (∀ g, χ g • ((r g).valᵀ * X * (r (θ g)).val) = X) →
  ∀ Q l V P e, IsRefinementStep r X Q l V P e → (gradedForm (refinedLevel l e) ((Q * P).valᵀ * X * (Q * P).val)).det ≠ 0

def RefinedPositiveLevelsIrreducible : Prop := ∀ (k : Type) [Field k] (n : ℕ) (Γ : Type) [Group Γ] (θ : Γ → Γ) (χ : Γ → k)
  (r : Γ →* GL (Fin n) k) (X : Matrix (Fin n) (Fin n) k), (∀ g, θ (θ g) = g) → Xᵀ = X → X.det ≠ 0 →
  (∀ g, χ g ≠ 0) → (∀ g, χ g • ((r g).valᵀ * X * (r (θ g)).val) = X) →
  ∀ Q l V P e, IsRefinementStep r X Q l V P e →
    ∀ a, 0 < a → IsIrreducibleLevelBlock (fun g => grd (refinedLevel l e) ((Q * P)⁻¹ * r g * (Q * P)).val) (refinedLevel l e) a

end FiltrationRefinement
end BlockTriangularFiltration
end DeRhamReciprocity
end
end
section

open scoped Matrix

noncomputable section
namespace DeRhamReciprocity
namespace BlockTriangularFiltration
open FlagRescalingStatements FiltrationRefinement
namespace CompositionFiltration

theorem good_start {k : Type} [Field k] {n : ℕ} {Γ : Type} [Group Γ] (r : Γ →* GL (Fin n) k)
    (X : Matrix (Fin n) (Fin n) k) (hX : X.det ≠ 0) : IsCompatibleLevelBasis r X 1 (fun _ => 0) := by
  refine ⟨fun g i j h => absurd h (lt_irrefl _), fun i j h => absurd h (by simp), ?_, ?_⟩
  · have h1 : gradedForm (fun _ : Fin n => (0 : ℤ)) ((1 : GL (Fin n) k).valᵀ * X * (1 : GL (Fin n) k).val) = X := by
      ext i j
      simp [gradedForm]
    rw [h1]
    exact hX
  · intro a ha V _ hV
    left
    rw [eq_bot_iff]
    intro v hv
    have hv' := hV hv
    rw [Submodule.mem_bot]
    funext i
    exact hv' i (fun h => by simp at h; omega)

theorem nonzeroCount_le {n : ℕ} (l : Fin n → ℤ) : nonzeroLevelCount l ≤ n := by
  unfold nonzeroLevelCount
  calc (Finset.univ.filter (fun i => l i ≠ 0)).card ≤ (Finset.univ : Finset (Fin n)).card :=
        Finset.card_filter_le _ _
    _ = n := by simp

theorem level_eq_zero_of_refinedLevel_eq_neg_one {n : ℕ} {l e : Fin n → ℤ} (h0 : ∀ i, l i ≠ 0 → e i = 0)
    (he : ∀ i, -1 ≤ e i ∧ e i ≤ 1) (i : Fin n) (h : refinedLevel l e i = -1) : l i = 0 := by
  have := he i
  unfold refinedLevel at h
  by_contra hl
  have := h0 i hl
  omega

theorem nonzeroCount_lt_refinedLevel {k : Type} [Field k] {n : ℕ} {l : Fin n → ℤ} {A B : Submodule k (Fin n → k)}
    {P : GL (Fin n) k} {e : Fin n → ℤ} (h : AdaptB l A B P e) (hA : A ≠ ⊥) : nonzeroLevelCount l < nonzeroLevelCount (refinedLevel l e) := by
  obtain ⟨_, _, h0, he, hmap, _⟩ := h
  have hex : ∃ i, refinedLevel l e i = -1 := by
    by_contra hno
    simp only [not_exists] at hno
    apply hA
    rw [← hmap, eq_bot_iff]
    rintro _ ⟨v, hv, rfl⟩
    have : v = 0 := by
      funext i
      exact hv i (hno i)
    simp [this]
  obtain ⟨i0, hi0⟩ := hex
  unfold nonzeroLevelCount
  apply Finset.card_lt_card
  rw [Finset.ssubset_iff_of_subset]
  · refine ⟨i0, by simp [hi0], ?_⟩
    simp [level_eq_zero_of_refinedLevel_eq_neg_one h0 he i0 hi0]
  · intro i hi
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
    unfold refinedLevel
    rw [h0 i hi]
    omega

theorem step (hB : AdaptedLevelZeroBasisExists) (hP : PerpInvF) (hT : RefinedBasisBlockTriangular) (hW : RefinedFormVanishesBelowZero) (hD : RefinedGradedFormNondegenerate) (hI : RefinedPositiveLevelsIrreducible)
    {k : Type} [Field k] {n : ℕ} {Γ : Type} [Group Γ] {θ : Γ → Γ} {χ : Γ → k}
    {r : Γ →* GL (Fin n) k} {X : Matrix (Fin n) (Fin n) k} (h1 : ∀ g, θ (θ g) = g) (h2 : Xᵀ = X)
    (h3 : X.det ≠ 0) (h4 : ∀ g, χ g ≠ 0) (h5 : ∀ g, χ g • ((r g).valᵀ * X * (r (θ g)).val) = X)
    (Q : GL (Fin n) k) (l : Fin n → ℤ) (hg : IsCompatibleLevelBasis r X Q l) (W : Submodule k (Fin n → k))
    (hbad : BadF r X Q l W) : ∃ (Q' : GL (Fin n) k) (l' : Fin n → ℤ), IsCompatibleLevelBasis r X Q' l' ∧ nonzeroLevelCount l < nonzeroLevelCount l' := by
  classical
  have hex : ∃ m, ∃ W, BadF r X Q l W ∧ Module.finrank k W = m := ⟨_, W, hbad, rfl⟩
  obtain ⟨V, hV, hVm⟩ := Nat.find_spec hex
  have hmin : ∀ W, BadF r X Q l W → Module.finrank k V ≤ Module.finrank k W := fun W hW' => by
    rw [hVm]
    exact Nat.find_min' hex ⟨W, hW', rfl⟩
  have hle : V ≤ LevelZeroOrthogonal l (Q.valᵀ * X * Q.val) V := fun x hx => ⟨hV.1 hx, fun y hy => hV.2.2.1 x hx y hy⟩
  obtain ⟨P, e, hA⟩ := hB k n l V (LevelZeroOrthogonal l (Q.valᵀ * X * Q.val) V) hle (fun x hx => hx.1)
  have hinv := hP k n Γ θ χ r X h1 h2 h3 h4 h5 Q l V hg hV.1 hV.2.1
  have hsd : IsRefinementStep r X Q l V P e := ⟨hg, hV, hmin, hinv, hA⟩
  exact ⟨Q * P, refinedLevel l e, ⟨hT k n Γ θ χ r X h1 h2 h3 h4 h5 Q l V P e hsd,
    hW k n Γ θ χ r X h1 h2 h3 h4 h5 Q l V P e hsd, hD k n Γ θ χ r X h1 h2 h3 h4 h5 Q l V P e hsd,
    hI k n Γ θ χ r X h1 h2 h3 h4 h5 Q l V P e hsd⟩, nonzeroCount_lt_refinedLevel hA hV.2.2.2⟩

theorem compF_of (hB : AdaptedLevelZeroBasisExists) (hP : PerpInvF) (hT : RefinedBasisBlockTriangular) (hW : RefinedFormVanishesBelowZero) (hD : RefinedGradedFormNondegenerate) (hI : RefinedPositiveLevelsIrreducible) :
    ExistsFormAdaptedFlag := by
  intro k _ n Γ _ θ χ r X h1 h2 h3 h4 h5
  classical
  let p : ℕ → Prop := fun c => ∃ (Q : GL (Fin n) k) (l : Fin n → ℤ), IsCompatibleLevelBasis r X Q l ∧ nonzeroLevelCount l = c
  have hp0 : p (nonzeroLevelCount (fun _ : Fin n => (0 : ℤ))) := ⟨1, _, good_start r X h3, rfl⟩
  obtain ⟨Q, l, hg, hc⟩ := Nat.findGreatest_spec (nonzeroCount_le _) hp0
  refine ⟨Q, l, hg.1, hg.2.1, hg.2.2.1, hg.2.2.2, ?_⟩
  intro V hV hinv hiso
  by_contra hne
  obtain ⟨Q', l', hg', hlt⟩ := step hB hP hT hW hD hI h1 h2 h3 h4 h5 Q l hg V ⟨hV, hinv, hiso, hne⟩
  have := Nat.le_findGreatest (P := p) (nonzeroCount_le l') ⟨Q', l', hg', rfl⟩
  omega

end CompositionFiltration
end BlockTriangularFiltration
end DeRhamReciprocity
end
end
section

open scoped Matrix

noncomputable section
namespace DeRhamReciprocity
namespace BlockTriangularFiltration
open FlagRescalingStatements FiltrationRefinement
namespace FormEntryVanishing

theorem entry_eq {k : Type} [Field k] {n : ℕ} (P Y : Matrix (Fin n) (Fin n) k) (i j : Fin n) :
    (Pᵀ * Y * P) i j = (fun a => P a i) ⬝ᵥ Y *ᵥ (fun b => P b j) := by
  simp only [Matrix.mul_apply, Matrix.transpose_apply, dotProduct, Matrix.mulVec, Finset.mul_sum,
    Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun a _ => Finset.sum_congr rfl (fun b _ => ?_))
  ring

theorem dot_symm {k : Type} [Field k] {n : ℕ} {Y : Matrix (Fin n) (Fin n) k} (hY : Yᵀ = Y)
    (u w : Fin n → k) : u ⬝ᵥ Y *ᵥ w = w ⬝ᵥ Y *ᵥ u := by
  rw [Matrix.dotProduct_mulVec, dotProduct_comm, ← Matrix.vecMul_transpose, hY]

theorem single_mem {k : Type} [Field k] {n : ℕ} (l : Fin n → ℤ) (R : ℤ → Prop) (i : Fin n)
    (hi : R (l i)) : (Pi.single i (1 : k) : Fin n → k) ∈ LevelSpan₂ l R := by
  intro a ha
  have : a ≠ i := fun h => ha (h ▸ hi)
  simp [this]

theorem col_eq {k : Type} [Field k] {n : ℕ} (P : Matrix (Fin n) (Fin n) k) (i : Fin n) :
    (fun a => P a i) = Matrix.mulVecLin P (Pi.single i 1) := by
  funext a
  simp [Matrix.mulVec, dotProduct, Pi.single_apply]

theorem form_eq_zero_of_level_add_neg {k : Type} [Field k] {n : ℕ} (l : Fin n → ℤ) (Y : Matrix (Fin n) (Fin n) k)
    (hY : ∀ i j, l i + l j < 0 → Y i j = 0) {R S : ℤ → Prop} (hRS : ∀ a b, R a → S b → a + b < 0)
    (u w : Fin n → k) (hu : u ∈ LevelSpan₂ l R) (hw : w ∈ LevelSpan₂ l S) : u ⬝ᵥ Y *ᵥ w = 0 := by
  simp only [Matrix.mulVec, dotProduct]
  apply Finset.sum_eq_zero
  intro a _
  by_cases ha : R (l a)
  · rw [Finset.sum_eq_zero, mul_zero]
    intro b _
    by_cases hb : S (l b)
    · rw [hY a b (hRS _ _ ha hb), zero_mul]
    · rw [hw b hb, mul_zero]
  · rw [hu a ha, zero_mul]

theorem iso0 {k : Type} [Field k] {n : ℕ} (l : Fin n → ℤ) (Y : Matrix (Fin n) (Fin n) k)
    (u w : Fin n → k) (hu : u ∈ LevelSpan₂ l (· = 0)) (hw : w ∈ LevelSpan₂ l (· = 0)) :
    u ⬝ᵥ Y *ᵥ w = u ⬝ᵥ gradedForm l Y *ᵥ w := by
  simp only [Matrix.mulVec, dotProduct]
  refine Finset.sum_congr rfl (fun a _ => ?_)
  by_cases ha : l a = 0
  · congr 1
    refine Finset.sum_congr rfl (fun b _ => ?_)
    by_cases hb : l b = 0
    · simp [gradedForm, ha, hb]
    · rw [hw b hb, mul_zero, mul_zero]
  · rw [hu a ha, zero_mul, zero_mul]

theorem col_ne {k : Type} [Field k] {n : ℕ} {l : Fin n → ℤ} {P : Matrix (Fin n) (Fin n) k}
    (hP2 : ∀ i j, l j ≠ 0 → P i j = if i = j then 1 else 0) (i : Fin n) (hi : l i ≠ 0) :
    (fun a => P a i) = Pi.single i 1 := by
  funext a
  rw [hP2 a i hi]
  by_cases h : a = i
  · subst h; simp
  · simp [h]

theorem col_zero {k : Type} [Field k] {n : ℕ} {l : Fin n → ℤ} {P : Matrix (Fin n) (Fin n) k}
    (hP1 : ∀ i j, l i ≠ 0 → P i j = if i = j then 1 else 0) (i : Fin n) (hi : l i = 0) :
    (fun a => P a i) ∈ LevelSpan₂ l (· = 0) := by
  intro a ha
  have : a ≠ i := fun h => ha (h ▸ hi)
  simp only
  rw [hP1 a i ha, if_neg this]

theorem vVan_holds : RefinedFormVanishesBelowZero := by
  intro k _ n Γ _ θ χ r X h1 h2 h3 h4 h5 Q l V P e hsd i j hij
  obtain ⟨hg, hV, _, _, hP1, hP2, h0, he, hmV, hmB⟩ := hsd
  have hYs : (Q.valᵀ * X * Q.val)ᵀ = Q.valᵀ * X * Q.val := by
    simp [Matrix.transpose_mul, h2, Matrix.mul_assoc]
  rw [show (Q * P).valᵀ * X * (Q * P).val = P.valᵀ * (Q.valᵀ * X * Q.val) * P.val by
    simp [Matrix.transpose_mul, Matrix.mul_assoc], entry_eq]
  have hvan := hg.2.1
  have hei := he i
  have hej := he j
  unfold refinedLevel at hij
  by_cases hi : l i = 0 <;> by_cases hj : l j = 0
  · have hci := col_zero hP1 i hi
    have hcj := col_zero hP1 j hj
    have hmem : ∀ t, l t = 0 → e t = -1 → (fun a => P.val a t) ∈ V := fun t ht0 ht => by
      rw [← hmV, col_eq]
      exact Submodule.mem_map_of_mem (single_mem _ _ t (by unfold refinedLevel; rw [ht0, ht]; norm_num))
    have hmemB : ∀ t, l t = 0 → (e t = -1 ∨ e t = 0) →
        (fun a => P.val a t) ∈ LevelZeroOrthogonal l (Q.valᵀ * X * Q.val) V := fun t ht0 ht => by
      rw [← hmB, col_eq]
      refine Submodule.mem_map_of_mem (single_mem _ _ t ?_)
      unfold refinedLevel
      rw [ht0]
      omega
    by_cases hei1 : e i = -1
    · rw [dot_symm hYs, iso0 l _ _ _ hcj hci]
      exact (hmemB j hj (by omega)).2 _ (hmem i hi hei1)
    · rw [iso0 l _ _ _ hci hcj]
      exact (hmemB i hi (by omega)).2 _ (hmem j hj (by omega))
  · rw [col_ne hP2 j hj]
    refine form_eq_zero_of_level_add_neg l _ hvan (R := (· = 0)) (S := (· = l j)) (fun a b ha hb => ?_) _ _
      (col_zero hP1 i hi) (single_mem _ _ j rfl)
    rw [h0 j hj] at hij
    omega
  · rw [col_ne hP2 i hi]
    refine form_eq_zero_of_level_add_neg l _ hvan (R := (· = l i)) (S := (· = 0)) (fun a b ha hb => ?_) _ _
      (single_mem _ _ i rfl) (col_zero hP1 j hj)
    rw [h0 i hi] at hij
    omega
  · rw [col_ne hP2 i hi, col_ne hP2 j hj]
    refine form_eq_zero_of_level_add_neg l _ hvan (R := (· = l i)) (S := (· = l j)) (fun a b ha hb => ?_) _ _
      (single_mem _ _ i rfl) (single_mem _ _ j rfl)
    rw [h0 i hi, h0 j hj] at hij
    omega

end FormEntryVanishing
end BlockTriangularFiltration
end DeRhamReciprocity
end
end
section

open scoped Matrix

noncomputable section
namespace DeRhamReciprocity
namespace BlockTriangularFiltration
open FlagRescalingStatements FiltrationRefinement FormEntryVanishing
namespace PerpInvariant

theorem blk_le {k : Type} [Field k] {n : ℕ} {l : Fin n → ℤ} {M : Matrix (Fin n) (Fin n) k}
    (hM : IsLevelBlockTriangular l M) (c : ℤ) (x : Fin n → k) (hx : x ∈ LevelSpan₂ l (· ≤ c)) : M *ᵥ x ∈ LevelSpan₂ l (· ≤ c) := by
  intro i hi
  simp only [Matrix.mulVec, dotProduct]
  apply Finset.sum_eq_zero
  intro j _
  by_cases hj : l j ≤ c
  · rw [hM i j (by simp only at hi; omega), zero_mul]
  · rw [hx j hj, mul_zero]

theorem graded_mulVec_mem_level_zero {k : Type} [Field k] {n : ℕ} (l : Fin n → ℤ) (M : Matrix (Fin n) (Fin n) k)
    (x : Fin n → k) (hx : x ∈ LevelSpan₂ l (· = 0)) : grd l M *ᵥ x ∈ LevelSpan₂ l (· = 0) := by
  intro i hi
  simp only [Matrix.mulVec, dotProduct]
  apply Finset.sum_eq_zero
  intro j _
  by_cases hj : l j = 0
  · simp only at hi
    have : l i ≠ l j := by omega
    simp [grd, this]
  · rw [hx j hj, mul_zero]

theorem diff_neg {k : Type} [Field k] {n : ℕ} {l : Fin n → ℤ} {M : Matrix (Fin n) (Fin n) k}
    (hM : IsLevelBlockTriangular l M) (x : Fin n → k) (hx : x ∈ LevelSpan₂ l (· = 0)) :
    M *ᵥ x - grd l M *ᵥ x ∈ LevelSpan₂ l (· ≤ -1) := by
  intro i hi
  simp only at hi
  simp only [Pi.sub_apply, Matrix.mulVec, dotProduct, ← Finset.sum_sub_distrib]
  apply Finset.sum_eq_zero
  intro j _
  by_cases hj : l j = 0
  · by_cases hi0 : l i = 0
    · simp [grd, hi0, hj]
    · have h1 : l j < l i := by omega
      have h2 : l i ≠ l j := by omega
      simp [grd, h2, hM i j h1]
  · rw [hx j hj, mul_zero, mul_zero, sub_zero]

theorem mem_level_nonpos_of_mem_level_zero {k : Type} [Field k] {n : ℕ} (l : Fin n → ℤ) (x : Fin n → k) (hx : x ∈ LevelSpan₂ l (· = 0)) :
    x ∈ LevelSpan₂ l (· ≤ 0) := fun i hi => hx i (by simp only at hi ⊢; omega)

theorem dot_mv {k : Type} [Field k] {n : ℕ} (A Y B : Matrix (Fin n) (Fin n) k) (x z : Fin n → k) :
    (A *ᵥ x) ⬝ᵥ Y *ᵥ (B *ᵥ z) = x ⬝ᵥ (Aᵀ * Y * B) *ᵥ z := by
  rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec x Aᵀ,
    Matrix.vecMul_transpose]

theorem grd_inv {k : Type} [Field k] {n : ℕ} {l : Fin n → ℤ} {A B : Matrix (Fin n) (Fin n) k}
    (hA : IsLevelBlockTriangular l A) (hB : IsLevelBlockTriangular l B) (hAB : A * B = 1) (y : Fin n → k) (hy : y ∈ LevelSpan₂ l (· = 0)) :
    grd l A *ᵥ (grd l B *ᵥ y) = y := by
  have d1 := diff_neg hB y hy
  have d2 := diff_neg hA _ (graded_mulVec_mem_level_zero l B y hy)
  have d3 := blk_le hA (-1) _ d1
  have e : y - grd l A *ᵥ (grd l B *ᵥ y) =
      (A *ᵥ (B *ᵥ y - grd l B *ᵥ y)) + (A *ᵥ (grd l B *ᵥ y) - grd l A *ᵥ (grd l B *ᵥ y)) := by
    rw [Matrix.mulVec_sub, Matrix.mulVec_mulVec y A B, hAB, Matrix.one_mulVec]
    abel
  have hneg : y - grd l A *ᵥ (grd l B *ᵥ y) ∈ LevelSpan₂ l (· ≤ -1) := by
    rw [e]
    exact Submodule.add_mem _ d3 d2
  have hz : y - grd l A *ᵥ (grd l B *ᵥ y) ∈ LevelSpan₂ l (· = 0) :=
    Submodule.sub_mem _ hy (graded_mulVec_mem_level_zero l A _ (graded_mulVec_mem_level_zero l B y hy))
  have : y - grd l A *ᵥ (grd l B *ᵥ y) = 0 := by
    funext i
    by_cases hi : l i = 0
    · exact hneg i (by omega)
    · exact hz i hi
  exact (sub_eq_zero.mp this).symm

theorem invM {k : Type} [Field k] {n : ℕ} {Γ : Type} [Group Γ] {θ : Γ → Γ} {χ : Γ → k}
    {r : Γ →* GL (Fin n) k} {X : Matrix (Fin n) (Fin n) k}
    (h5 : ∀ g, χ g • ((r g).valᵀ * X * (r (θ g)).val) = X) (Q : GL (Fin n) k) (g : Γ) :
    χ g • ((Q⁻¹ * r g * Q).valᵀ * (Q.valᵀ * X * Q.val) * (Q⁻¹ * r (θ g) * Q).val) =
      Q.valᵀ * X * Q.val := by
  have e1 : ∀ A : Matrix (Fin n) (Fin n) k, (Q⁻¹).valᵀ * (Q.valᵀ * A) = A := fun A => by
    rw [← Matrix.mul_assoc, ← Matrix.transpose_mul, Units.mul_inv, Matrix.transpose_one,
      Matrix.one_mul]
  have e2 : ∀ A : Matrix (Fin n) (Fin n) k, Q.val * ((Q⁻¹).val * A) = A := fun A => by
    rw [← Matrix.mul_assoc, Units.mul_inv, Matrix.one_mul]
  have key : (Q⁻¹ * r g * Q).valᵀ * (Q.valᵀ * X * Q.val) * (Q⁻¹ * r (θ g) * Q).val =
      Q.valᵀ * ((r g).valᵀ * X * (r (θ g)).val) * Q.val := by
    simp only [Units.val_mul, Matrix.transpose_mul, Matrix.mul_assoc, e1, e2]
  rw [key, ← Matrix.smul_mul, ← Matrix.mul_smul, h5]

theorem perpInv_holds : PerpInvF := by
  intro k _ n Γ _ θ χ r X h1 h2 h3 h4 h5 Q l V hg hV hinv g x hx
  have hT : ∀ g, IsLevelBlockTriangular l (Q⁻¹ * r g * Q).val := hg.1
  refine ⟨graded_mulVec_mem_level_zero _ _ _ hx.1, fun y hy => ?_⟩
  have hy0 : y ∈ LevelSpan₂ l (· = 0) := hV hy
  have hz := hinv (θ g)⁻¹ y hy
  simp only at hz
  have hAB : (Q⁻¹ * r (θ g) * Q).val * (Q⁻¹ * r (θ g)⁻¹ * Q).val = 1 := by
    rw [← Units.val_mul, map_inv]
    have : Q⁻¹ * r (θ g) * Q * (Q⁻¹ * (r (θ g))⁻¹ * Q) = 1 := by group
    rw [this, Units.val_one]
  have hzy := grd_inv (hT (θ g)) (hT (θ g)⁻¹) hAB y hy0
  set z := grd l (Q⁻¹ * r (θ g)⁻¹ * Q).val *ᵥ y with hzdef
  have hz0 : z ∈ LevelSpan₂ l (· = 0) := hV hz
  have hx0 : x ∈ LevelSpan₂ l (· = 0) := hx.1
  have hvan := hg.2.1
  have hMx : (Q⁻¹ * r g * Q).val *ᵥ x ∈ LevelSpan₂ l (· ≤ 0) := blk_le (hT g) 0 x (mem_level_nonpos_of_mem_level_zero l x hx0)
  have s1 : (grd l (Q⁻¹ * r g * Q).val *ᵥ x) ⬝ᵥ (Q.valᵀ * X * Q.val) *ᵥ y =
      ((Q⁻¹ * r g * Q).val *ᵥ x) ⬝ᵥ (Q.valᵀ * X * Q.val) *ᵥ y := by
    have hd := diff_neg (hT g) x hx0
    have h0 := form_eq_zero_of_level_add_neg l _ hvan (R := (· ≤ -1)) (S := (· = 0)) (fun a b ha hb => by omega)
      _ _ hd hy0
    rw [sub_dotProduct, sub_eq_zero] at h0
    exact h0.symm
  have s2 : ((Q⁻¹ * r g * Q).val *ᵥ x) ⬝ᵥ (Q.valᵀ * X * Q.val) *ᵥ y =
      ((Q⁻¹ * r g * Q).val *ᵥ x) ⬝ᵥ (Q.valᵀ * X * Q.val) *ᵥ ((Q⁻¹ * r (θ g) * Q).val *ᵥ z) := by
    have hd := diff_neg (hT (θ g)) z hz0
    have h0 := form_eq_zero_of_level_add_neg l _ hvan (R := (· ≤ 0)) (S := (· ≤ -1)) (fun a b ha hb => by omega)
      _ _ hMx hd
    rw [Matrix.mulVec_sub, dotProduct_sub, sub_eq_zero, hzy] at h0
    exact h0.symm
  have s3 : ((Q⁻¹ * r g * Q).val *ᵥ x) ⬝ᵥ (Q.valᵀ * X * Q.val) *ᵥ ((Q⁻¹ * r (θ g) * Q).val *ᵥ z) =
      (χ g)⁻¹ * (x ⬝ᵥ (Q.valᵀ * X * Q.val) *ᵥ z) := by
    rw [dot_mv]
    have hi := invM h5 Q g
    have : (Q⁻¹ * r g * Q).valᵀ * (Q.valᵀ * X * Q.val) * (Q⁻¹ * r (θ g) * Q).val =
        (χ g)⁻¹ • (Q.valᵀ * X * Q.val) := by
      have := congrArg ((χ g)⁻¹ • ·) hi
      simp only [smul_smul, inv_mul_cancel₀ (h4 g), one_smul] at this
      exact this
    rw [this, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]
  rw [← iso0 l _ _ _ (graded_mulVec_mem_level_zero _ _ _ hx0) hy0, s1, s2, s3, iso0 l _ _ _ hx0 hz0, hx.2 z hz, mul_zero]

end PerpInvariant
end BlockTriangularFiltration
end DeRhamReciprocity
end
end
section

open scoped Matrix

noncomputable section
namespace DeRhamReciprocity
namespace BlockTriangularFiltration
open FlagRescalingStatements FiltrationRefinement FormEntryVanishing PerpInvariant
namespace BlockIdentityTriangular

def BId {k : Type} [Field k] {n : ℕ} (l : Fin n → ℤ) (P : Matrix (Fin n) (Fin n) k) : Prop :=
  (∀ i j, l i ≠ 0 → P i j = if i = j then 1 else 0) ∧ (∀ i j, l j ≠ 0 → P i j = if i = j then 1 else 0)

theorem blockIdentity_inv {k : Type} [Field k] {n : ℕ} {l : Fin n → ℤ} {P : GL (Fin n) k} (h : BId l P.val) :
    BId l (P⁻¹).val := by
  constructor
  · intro i j hi
    have e : (P.val * (P⁻¹).val) i j = (1 : Matrix (Fin n) (Fin n) k) i j := by rw [Units.mul_inv]
    rw [Matrix.mul_apply] at e
    simp only [h.1 i _ hi, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ,
      if_true] at e
    rw [e, Matrix.one_apply]
  · intro i j hj
    have e : ((P⁻¹).val * P.val) i j = (1 : Matrix (Fin n) (Fin n) k) i j := by rw [Units.inv_mul]
    rw [Matrix.mul_apply] at e
    simp only [h.2 _ j hj, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ,
      if_true] at e
    rw [e, Matrix.one_apply]

theorem blockIdentity_apply_eq_zero_of_level_ne {k : Type} [Field k] {n : ℕ} {l : Fin n → ℤ} {P : Matrix (Fin n) (Fin n) k}
    (h : BId l P) (i j : Fin n) (hij : l i ≠ l j) : P i j = 0 := by
  have hne : i ≠ j := fun e => hij (e ▸ rfl)
  by_cases hi : l i = 0
  · rw [h.2 i j (by omega), if_neg hne]
  · rw [h.1 i j hi, if_neg hne]

theorem conj_blk {k : Type} [Field k] {n : ℕ} {l : Fin n → ℤ} {A M B : Matrix (Fin n) (Fin n) k}
    (hA : ∀ i j, l i ≠ l j → A i j = 0) (hB : ∀ i j, l i ≠ l j → B i j = 0) (hM : IsLevelBlockTriangular l M) :
    IsLevelBlockTriangular l (A * M * B) := by
  intro i j hij
  simp only [Matrix.mul_apply, Finset.sum_mul]
  apply Finset.sum_eq_zero
  intro b _
  apply Finset.sum_eq_zero
  intro a _
  by_cases ha : l i = l a
  · by_cases hb : l b = l j
    · rw [hM a b (by omega), mul_zero, zero_mul]
    · rw [hB b j hb, mul_zero]
  · rw [hA i a ha, zero_mul, zero_mul]

theorem blockDiagonal_mulVec_mem_level {k : Type} [Field k] {n : ℕ} {l : Fin n → ℤ} {A : Matrix (Fin n) (Fin n) k}
    (hA : ∀ i j, l i ≠ l j → A i j = 0) (R : ℤ → Prop) (x : Fin n → k) (hx : x ∈ LevelSpan₂ l R) :
    A *ᵥ x ∈ LevelSpan₂ l R := by
  intro i hi
  simp only [Matrix.mulVec, dotProduct]
  apply Finset.sum_eq_zero
  intro j _
  by_cases h : l i = l j
  · rw [hx j (h ▸ hi), mul_zero]
  · rw [hA i j h, zero_mul]

theorem entry_vec {k : Type} [Field k] {n : ℕ} (A M B : Matrix (Fin n) (Fin n) k) (i j : Fin n) :
    (A * M * B) i j = (A *ᵥ (M *ᵥ (fun b => B b j))) i := by
  rw [Matrix.mulVec_mulVec]
  simp [Matrix.mulVec, dotProduct, Matrix.mul_apply]

theorem vTri_holds : RefinedBasisBlockTriangular := by
  intro k _ n Γ _ θ χ r X h1 h2 h3 h4 h5 Q l V P e hsd g i j hij
  obtain ⟨hg, hV, _, hinvP, hP1, hP2, h0, he, hmV, hmB⟩ := hsd
  have hB : BId l P.val := ⟨hP1, hP2⟩
  have hBi := blockIdentity_inv hB
  have hc : ((Q * P)⁻¹ * r g * (Q * P)).val = (P⁻¹).val * (Q⁻¹ * r g * Q).val * P.val := by
    simp [mul_inv_rev, Matrix.mul_assoc]
  rw [hc]
  have hei := he i
  have hej := he j
  unfold refinedLevel at hij
  by_cases hlt : l j < l i
  · exact conj_blk (blockIdentity_apply_eq_zero_of_level_ne hBi) (blockIdentity_apply_eq_zero_of_level_ne hB) (hg.1 g) i j hlt
  by_cases hi0 : l i = 0
  · by_cases hj0 : l j = 0
    · rw [entry_vec]
      have hcol := col_zero hP1 j hj0
      have hd := diff_neg (hg.1 g) _ hcol
      have hsplit : (Q⁻¹ * r g * Q).val *ᵥ (fun a => P.val a j) =
          grd l (Q⁻¹ * r g * Q).val *ᵥ (fun a => P.val a j) +
          ((Q⁻¹ * r g * Q).val *ᵥ (fun a => P.val a j) -
            grd l (Q⁻¹ * r g * Q).val *ᵥ (fun a => P.val a j)) := by abel
      rw [hsplit, Matrix.mulVec_add, Pi.add_apply, blockDiagonal_mulVec_mem_level (blockIdentity_apply_eq_zero_of_level_ne hBi) _ _ hd i (by omega), add_zero]
      have hmem : ∃ R : ℤ → Prop, ¬ R (refinedLevel l e i) ∧ grd l (Q⁻¹ * r g * Q).val *ᵥ (fun a => P.val a j) ∈
          Submodule.map (Matrix.mulVecLin P.val) (LevelSpan₂ (refinedLevel l e) R) := by
        by_cases hej1 : e j = -1
        · refine ⟨(· = -1), by unfold refinedLevel; omega, ?_⟩
          rw [hmV]
          refine hV.2.1 g _ ?_
          rw [← hmV, col_eq]
          exact Submodule.mem_map_of_mem (single_mem _ _ j (by unfold refinedLevel; omega))
        · refine ⟨fun a => a = -1 ∨ a = 0, by unfold refinedLevel; omega, ?_⟩
          rw [hmB]
          refine hinvP g _ ?_
          rw [← hmB, col_eq]
          exact Submodule.mem_map_of_mem (single_mem _ _ j (by unfold refinedLevel; omega))
      obtain ⟨R, hR, v, hv, hPv⟩ := hmem
      rw [← hPv]
      simp only [Matrix.mulVecLin_apply, Matrix.mulVec_mulVec, Units.inv_mul, Matrix.one_mulVec]
      exact hv i hR
    · have := h0 j hj0
      omega
  · have := h0 i hi0
    by_cases hj0 : l j = 0
    · omega
    · have := h0 j hj0
      omega

end BlockIdentityTriangular
end BlockTriangularFiltration
end DeRhamReciprocity
end
end
section

open scoped Matrix

noncomputable section
namespace DeRhamReciprocity
namespace BlockTriangularFiltration
open FlagRescalingStatements FiltrationRefinement FormEntryVanishing PerpInvariant BlockIdentityTriangular
namespace GradedFormRestriction

def restr {k : Type} [Field k] {n : ℕ} (S : Fin n → Prop) [DecidablePred S] (v : Fin n → k) :
    Fin n → k := fun j => if S j then v j else 0

theorem gradedPart_mulVec_apply {k : Type} [Field k] {n : ℕ} (L : Fin n → ℤ) (A : Matrix (Fin n) (Fin n) k)
    (v : Fin n → k) (i : Fin n) : (gradedForm L A *ᵥ v) i = (A *ᵥ restr (fun j => L j + L i = 0) v) i := by
  simp only [Matrix.mulVec, dotProduct, gradedForm, restr]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  by_cases h : L i + L j = 0
  · rw [if_pos h, if_pos (by omega)]
  · rw [if_neg h, if_neg (by omega), zero_mul, mul_zero]

theorem hrow {k : Type} [Field k] {n : ℕ} (P Y : Matrix (Fin n) (Fin n) k) (w : Fin n → k) (i : Fin n) :
    ((Pᵀ * Y * P) *ᵥ w) i = (fun a => P a i) ⬝ᵥ Y *ᵥ (P *ᵥ w) := by
  rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
  simp [Matrix.mulVec, dotProduct, Matrix.transpose_apply]

theorem restr_mem {k : Type} [Field k] {n : ℕ} (L : Fin n → ℤ) (S : Fin n → Prop) [DecidablePred S]
    (R : ℤ → Prop) (h : ∀ j, S j → R (L j)) (v : Fin n → k) : restr S v ∈ LevelSpan₂ L R := by
  intro j hj
  simp only [restr]
  rw [if_neg (fun hs => hj (h j hs))]

theorem eq_zero_of_mem_disjoint_levels {k : Type} [Field k] {n : ℕ} (L : Fin n → ℤ) {R1 R2 : ℤ → Prop}
    (h : ∀ a, R1 a → R2 a → False) (x : Fin n → k) (h1 : x ∈ LevelSpan₂ L R1) (h2 : x ∈ LevelSpan₂ L R2) : x = 0 := by
  funext j
  by_cases hj : R1 (L j)
  · exact h2 j (fun h' => h _ hj h')
  · exact h1 j hj

theorem p_inj {k : Type} [Field k] {n : ℕ} (P : GL (Fin n) k) (a b : Fin n → k)
    (h : P.val *ᵥ a = P.val *ᵥ b) : a = b := by
  have := congrArg (fun x => (P⁻¹).val *ᵥ x) h
  simpa [Matrix.mulVec_mulVec] using this

theorem gradedForm_eq_zero_of_level_add_ne_zero {k : Type} [Field k] {n : ℕ} (l : Fin n → ℤ) (Y : Matrix (Fin n) (Fin n) k)
    {R S : ℤ → Prop} (hRS : ∀ a b, R a → S b → a + b ≠ 0) (x y : Fin n → k) (hx : x ∈ LevelSpan₂ l R)
    (hy : y ∈ LevelSpan₂ l S) : x ⬝ᵥ gradedForm l Y *ᵥ y = 0 := by
  simp only [Matrix.mulVec, dotProduct]
  apply Finset.sum_eq_zero
  intro i _
  by_cases hi : R (l i)
  · rw [Finset.sum_eq_zero, mul_zero]
    intro j _
    by_cases hj : S (l j)
    · simp [gradedForm, hRS _ _ hi hj]
    · rw [hy j hj, mul_zero]
  · rw [hx i hi, zero_mul]

theorem gradedForm_transpose_of_symm {k : Type} [Field k] {n : ℕ} (l : Fin n → ℤ) {Y : Matrix (Fin n) (Fin n) k}
    (hY : Yᵀ = Y) : (gradedForm l Y)ᵀ = gradedForm l Y := by
  ext i j
  have := congrFun (congrFun hY i) j
  simp only [Matrix.transpose_apply] at this
  simp only [Matrix.transpose_apply, gradedForm, add_comm (l j), this]

theorem dbl {k : Type} [Field k] {n : ℕ} (l : Fin n → ℤ) (Y : Matrix (Fin n) (Fin n) k) (hY : Yᵀ = Y)
    (hG : (gradedForm l Y).det ≠ 0) (V : Submodule k (Fin n → k)) (hV : V ≤ LevelSpan₂ l (· = 0)) (x : Fin n → k)
    (hx : x ∈ LevelSpan₂ l (· = 0)) (h : ∀ y ∈ LevelZeroOrthogonal l Y V, y ⬝ᵥ gradedForm l Y *ᵥ x = 0) : x ∈ V := by
  classical
  have hB : (Matrix.toBilin' (gradedForm l Y)).Nondegenerate :=
    (Matrix.nondegenerate_of_det_ne_zero hG).toBilin'
  have hBapp : ∀ u w, Matrix.toBilin' (gradedForm l Y) u w = u ⬝ᵥ gradedForm l Y *ᵥ w :=
    fun u w => Matrix.toBilin'_apply' _ _ _
  have hrefl : (Matrix.toBilin' (gradedForm l Y)).IsRefl := fun u w huw => by
    rw [hBapp] at huw ⊢
    rw [dot_symm (gradedForm_transpose_of_symm l hY)]
    exact huw
  rw [← LinearMap.BilinForm.orthogonal_orthogonal hB hrefl V, LinearMap.BilinForm.mem_orthogonal_iff]
  intro m hm
  rw [LinearMap.BilinForm.mem_orthogonal_iff] at hm
  show Matrix.toBilin' (gradedForm l Y) m x = 0
  rw [hBapp]
  have hsplit : m = restr (fun j => l j = 0) m + restr (fun j => l j ≠ 0) m := by
    funext j
    simp only [restr, Pi.add_apply]
    by_cases hj : l j = 0 <;> simp [hj]
  have hm0 : restr (fun j => l j = 0) m ∈ LevelZeroOrthogonal l Y V := by
    refine ⟨restr_mem l _ _ (fun j hj => hj) m, fun y hy => ?_⟩
    have h1 : m ⬝ᵥ gradedForm l Y *ᵥ y = 0 := by
      rw [dot_symm (gradedForm_transpose_of_symm l hY), ← hBapp]
      exact hm y hy
    have h2 : restr (fun j => l j ≠ 0) m ⬝ᵥ gradedForm l Y *ᵥ y = 0 := by
      exact gradedForm_eq_zero_of_level_add_ne_zero l Y (R := (· ≠ 0)) (S := (· = 0)) (fun a b ha hb => by omega) _ y
        (restr_mem l _ _ (fun j hj => hj) m) (hV hy)
    rw [hsplit, add_dotProduct, h2, add_zero] at h1
    exact h1
  rw [hsplit, add_dotProduct, h _ hm0, zero_add]
  exact gradedForm_eq_zero_of_level_add_ne_zero l Y (R := (· ≠ 0)) (S := (· = 0)) (fun a b ha hb => by omega) _ x
    (restr_mem l _ _ (fun j hj => hj) m) hx

end GradedFormRestriction
end BlockTriangularFiltration
end DeRhamReciprocity
end
end
section

open scoped Matrix

noncomputable section
namespace DeRhamReciprocity
namespace BlockTriangularFiltration
open FlagRescalingStatements FiltrationRefinement FormEntryVanishing PerpInvariant BlockIdentityTriangular GradedFormRestriction
namespace RestrictionOrthogonality

theorem restr_congr {k : Type} [Field k] {n : ℕ} {S S' : Fin n → Prop} [DecidablePred S]
    [DecidablePred S'] (h : ∀ j, S j ↔ S' j) (v : Fin n → k) : restr S v = restr S' v := by
  funext j
  simp only [restr]
  by_cases hj : S j
  · rw [if_pos hj, if_pos ((h j).mp hj)]
  · rw [if_neg hj, if_neg (fun h' => hj ((h j).mpr h'))]

theorem dot_zero_of {k : Type} [Field k] {n : ℕ} (u w : Fin n → k) (h : ∀ i, u i = 0 ∨ w i = 0) :
    u ⬝ᵥ w = 0 := by
  simp only [dotProduct]
  apply Finset.sum_eq_zero
  intro i _
  rcases h i with h | h <;> simp [h]

theorem single_dot {k : Type} [Field k] {n : ℕ} (i : Fin n) (x : Fin n → k) :
    (Pi.single i (1 : k) : Fin n → k) ⬝ᵥ x = x i := by
  simp [dotProduct, Pi.single_apply]

theorem p_id {k : Type} [Field k] {n : ℕ} {l : Fin n → ℤ} {P : Matrix (Fin n) (Fin n) k}
    (hP2 : ∀ i j, l j ≠ 0 → P i j = if i = j then 1 else 0) (x : Fin n → k) (hx : x ∈ LevelSpan₂ l (· ≠ 0)) :
    P *ᵥ x = x := by
  funext a
  simp only [Matrix.mulVec, dotProduct]
  rw [Finset.sum_eq_single a]
  · by_cases ha : l a = 0
    · rw [hx a (by simpa using ha), mul_zero]
    · rw [hP2 a a ha, if_pos rfl, one_mul]
  · intro b _ hb
    by_cases hl : l b = 0
    · rw [hx b (by simpa using hl), mul_zero]
    · rw [hP2 a b hl, if_neg (Ne.symm hb), zero_mul]
  · intro h
    exact absurd (Finset.mem_univ a) h

theorem restr_nonzero_level_eq_zero {k : Type} [Field k] {n : ℕ} {l e : Fin n → ℤ} {Y : Matrix (Fin n) (Fin n) k}
    {V : Submodule k (Fin n → k)} {P : GL (Fin n) k} (hG : (gradedForm l Y).det ≠ 0)
    (hA : AdaptB l V (LevelZeroOrthogonal l Y V) P e) (v : Fin n → k)
    (hZ : ∀ i, ((P.valᵀ * Y * P.val) *ᵥ restr (fun j => refinedLevel l e j + refinedLevel l e i = 0) v) i = 0) :
    restr (fun j => l j ≠ 0) v = 0 := by
  obtain ⟨hP1, hP2, h0, he, _, _⟩ := hA
  have hLv : ∀ j, refinedLevel l e j = 2 * l j + e j := fun j => rfl
  apply Matrix.eq_zero_of_mulVec_eq_zero hG
  funext i
  simp only [Pi.zero_apply]
  by_cases hi : l i = 0
  · simp only [Matrix.mulVec, dotProduct]
    apply Finset.sum_eq_zero
    intro j _
    simp only [restr]
    by_cases hj : l j = 0
    · rw [if_neg (fun h => h hj), mul_zero]
    · have : ¬ (l i + l j = 0) := by omega
      simp [gradedForm, this]
  · have hz := hZ i
    have hu : restr (fun j => refinedLevel l e j + refinedLevel l e i = 0) v ∈ LevelSpan₂ l (· ≠ 0) := by
      apply restr_mem
      intro j hj
      have := hLv j
      have := hLv i
      have := he j
      have := h0 i hi
      show l j ≠ 0
      intro hj0
      omega
    rw [hrow, col_ne hP2 i hi, p_id hP2 _ hu, single_dot] at hz
    rw [← hz]
    simp only [Matrix.mulVec, dotProduct]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    simp only [gradedForm, restr]
    have := hLv j
    have := hLv i
    have := he j
    have := h0 i hi
    by_cases hj : l j = 0
    · have hne : ¬ (l i + l j = 0) := by omega
      rw [if_neg hne, zero_mul, if_neg (by omega), mul_zero]
    · have := h0 j hj
      by_cases hs : l i + l j = 0
      · rw [if_pos hs, if_pos hj, if_pos (by omega)]
      · rw [if_neg hs, zero_mul, if_neg (by omega), mul_zero]

end RestrictionOrthogonality
end BlockTriangularFiltration
end DeRhamReciprocity
end
end
section

open scoped Matrix

noncomputable section
namespace DeRhamReciprocity
namespace BlockTriangularFiltration
open FlagRescalingStatements FiltrationRefinement FormEntryVanishing PerpInvariant BlockIdentityTriangular GradedFormRestriction RestrictionOrthogonality
namespace LevelZeroColumns

theorem col_mem_of_map_level_eq {k : Type} [Field k] {n : ℕ} {l e : Fin n → ℤ} {P : GL (Fin n) k} {W : Submodule k (Fin n → k)}
    {R : ℤ → Prop} (hm : Submodule.map (Matrix.mulVecLin P.val) (LevelSpan₂ (refinedLevel l e) R) = W) (t : Fin n)
    (ht : R (refinedLevel l e t)) : (fun a => P.val a t) ∈ W := by
  rw [← hm, col_eq]
  exact Submodule.mem_map_of_mem (single_mem _ _ t ht)

theorem mulVec_mem_of_map_level_eq {k : Type} [Field k] {n : ℕ} {l e : Fin n → ℤ} {P : GL (Fin n) k} {W : Submodule k (Fin n → k)}
    {R : ℤ → Prop} (hm : Submodule.map (Matrix.mulVecLin P.val) (LevelSpan₂ (refinedLevel l e) R) = W) (u : Fin n → k)
    (hu : u ∈ LevelSpan₂ (refinedLevel l e) R) : P.val *ᵥ u ∈ W := by
  rw [← hm, ← Matrix.mulVecLin_apply]
  exact Submodule.mem_map_of_mem hu

theorem exists_mulVec_eq_of_map_level_eq {k : Type} [Field k] {n : ℕ} {l e : Fin n → ℤ} {P : GL (Fin n) k} {W : Submodule k (Fin n → k)}
    {R : ℤ → Prop} (hm : Submodule.map (Matrix.mulVecLin P.val) (LevelSpan₂ (refinedLevel l e) R) = W) (y : Fin n → k)
    (hy : y ∈ W) : ∃ u ∈ LevelSpan₂ (refinedLevel l e) R, P.val *ᵥ u = y := by
  rw [← hm] at hy
  obtain ⟨u, hu, hPu⟩ := hy
  exact ⟨u, hu, hPu⟩

theorem level_eq_zero_of_refinedLevel_mem_Icc {n : ℕ} {l e : Fin n → ℤ} (h0 : ∀ i, l i ≠ 0 → e i = 0) (he : ∀ i, -1 ≤ e i ∧ e i ≤ 1)
    (j : Fin n) (hj : -1 ≤ refinedLevel l e j ∧ refinedLevel l e j ≤ 1) : l j = 0 := by
  have := he j
  have h2 : refinedLevel l e j = 2 * l j + e j := rfl
  by_contra hne
  have := h0 j hne
  omega

theorem restr_refinedLevel_one_eq_zero {k : Type} [Field k] {n : ℕ} {l e : Fin n → ℤ} {Y : Matrix (Fin n) (Fin n) k}
    {V : Submodule k (Fin n → k)} {P : GL (Fin n) k} (hYs : Yᵀ = Y) (hV0 : V ≤ LevelSpan₂ l (· = 0))
    (hA : AdaptB l V (LevelZeroOrthogonal l Y V) P e) (v : Fin n → k)
    (hZ : ∀ i, ((P.valᵀ * Y * P.val) *ᵥ restr (fun j => refinedLevel l e j + refinedLevel l e i = 0) v) i = 0) :
    restr (fun j => refinedLevel l e j = 1) v = 0 := by
  obtain ⟨hP1, hP2, h0, he, hmV, hmB⟩ := hA
  have hrow0 : ∀ i, refinedLevel l e i = -1 → ((P.valᵀ * Y * P.val) *ᵥ restr (fun j => refinedLevel l e j = 1) v) i = 0 :=
    fun i hi => by
      have hz := hZ i
      rwa [restr_congr (S' := fun j => refinedLevel l e j = 1) (fun j => ⟨fun h => by omega, fun h => by omega⟩)] at hz
  have hvpL : restr (fun j => refinedLevel l e j = 1) v ∈ LevelSpan₂ l (· = 0) :=
    restr_mem _ _ _ (fun j hj => level_eq_zero_of_refinedLevel_mem_Icc h0 he j (by omega)) v
  have hP0 := blockDiagonal_mulVec_mem_level (blockIdentity_apply_eq_zero_of_level_ne (⟨hP1, hP2⟩ : BId l P.val)) _ _ hvpL
  have hperp : P.val *ᵥ restr (fun j => refinedLevel l e j = 1) v ∈ LevelZeroOrthogonal l Y V := by
    refine ⟨hP0, fun y hy => ?_⟩
    obtain ⟨u, hu, hPu⟩ := exists_mulVec_eq_of_map_level_eq hmV y hy
    rw [← iso0 l Y _ _ hP0 (hV0 hy), dot_symm hYs, ← hPu, dot_mv]
    apply dot_zero_of
    intro i
    by_cases hi : refinedLevel l e i = -1
    · exact Or.inr (hrow0 i hi)
    · exact Or.inl (hu i hi)
  obtain ⟨u, hu, hPu⟩ := exists_mulVec_eq_of_map_level_eq hmB _ hperp
  rw [p_inj P _ _ hPu] at hu
  exact eq_zero_of_mem_disjoint_levels (refinedLevel l e) (R1 := fun a => a = -1 ∨ a = 0) (R2 := (· = 1))
    (fun a h1 h2 => by rcases h1 with h1 | h1 <;> (have h2' : a = 1 := h2; omega)) _ hu
    (restr_mem _ _ _ (fun j hj => hj) v)

end LevelZeroColumns
end BlockTriangularFiltration
end DeRhamReciprocity
end
end
section

open scoped Matrix

noncomputable section
namespace DeRhamReciprocity
namespace BlockTriangularFiltration
open FlagRescalingStatements FiltrationRefinement FormEntryVanishing PerpInvariant BlockIdentityTriangular GradedFormRestriction RestrictionOrthogonality LevelZeroColumns
namespace RefinedFormDeterminant

theorem restr_refinedLevel_neg_one_eq_zero {k : Type} [Field k] {n : ℕ} {l e : Fin n → ℤ} {Y : Matrix (Fin n) (Fin n) k}
    {V : Submodule k (Fin n → k)} {P : GL (Fin n) k} (hG : (gradedForm l Y).det ≠ 0) (hV0 : V ≤ LevelSpan₂ l (· = 0))
    (hA : AdaptB l V (LevelZeroOrthogonal l Y V) P e) (v : Fin n → k)
    (hZ : ∀ i, ((P.valᵀ * Y * P.val) *ᵥ restr (fun j => refinedLevel l e j + refinedLevel l e i = 0) v) i = 0) :
    restr (fun j => refinedLevel l e j = -1) v = 0 := by
  obtain ⟨hP1, hP2, h0, he, hmV, hmB⟩ := hA
  have hvmL : restr (fun j => refinedLevel l e j = -1) v ∈ LevelSpan₂ (refinedLevel l e) (· = -1) :=
    restr_mem _ _ _ (fun j hj => hj) v
  have hPV := mulVec_mem_of_map_level_eq hmV _ hvmL
  have hrowall : ∀ a, l a = 0 → ((P.valᵀ * Y * P.val) *ᵥ restr (fun j => refinedLevel l e j = -1) v) a = 0 := by
    intro a ha
    have h2 : refinedLevel l e a = 2 * l a + e a := rfl
    have := he a
    by_cases h1 : refinedLevel l e a = 1
    · have hz := hZ a
      rwa [restr_congr (S' := fun j => refinedLevel l e j = -1) (fun j => ⟨fun h => by omega, fun h => by omega⟩)] at hz
    · rw [hrow, iso0 l Y _ _ (col_zero hP1 a ha) (hV0 hPV)]
      exact (col_mem_of_map_level_eq hmB a (by omega)).2 _ hPV
  have hGz : gradedForm l Y *ᵥ (P.val *ᵥ restr (fun j => refinedLevel l e j = -1) v) = 0 := by
    funext i
    simp only [Pi.zero_apply]
    by_cases hi : l i = 0
    · rw [← single_dot i (gradedForm l Y *ᵥ _), ← iso0 l Y _ _ (single_mem l _ i hi) (hV0 hPV)]
      have hs : (Pi.single i (1 : k) : Fin n → k) = P.val *ᵥ ((P⁻¹).val *ᵥ Pi.single i 1) := by
        rw [Matrix.mulVec_mulVec, Units.mul_inv, Matrix.one_mulVec]
      rw [hs, dot_mv]
      apply dot_zero_of
      intro a
      by_cases ha : l a = 0
      · exact Or.inr (hrowall a ha)
      · exact Or.inl (blockDiagonal_mulVec_mem_level (blockIdentity_apply_eq_zero_of_level_ne (blockIdentity_inv (⟨hP1, hP2⟩ : BId l P.val))) (· = 0) _
          (single_mem l _ i hi) a ha)
    · have hx0 := hV0 hPV
      generalize P.val *ᵥ restr (fun j => refinedLevel l e j = -1) v = x at hx0 ⊢
      simp only [Matrix.mulVec, dotProduct]
      apply Finset.sum_eq_zero
      intro j _
      by_cases hj : l j = 0
      · have : ¬ (l i + l j = 0) := by omega
        simp [gradedForm, this]
      · rw [hx0 j hj, mul_zero]
  have := Matrix.eq_zero_of_mulVec_eq_zero hG hGz
  exact p_inj P _ _ (by rw [this, Matrix.mulVec_zero])

theorem restr_refinedLevel_zero_eq_zero {k : Type} [Field k] {n : ℕ} {l e : Fin n → ℤ} {Y : Matrix (Fin n) (Fin n) k}
    {V : Submodule k (Fin n → k)} {P : GL (Fin n) k} (hYs : Yᵀ = Y) (hG : (gradedForm l Y).det ≠ 0)
    (hV0 : V ≤ LevelSpan₂ l (· = 0)) (hA : AdaptB l V (LevelZeroOrthogonal l Y V) P e) (v : Fin n → k)
    (hZ : ∀ i, ((P.valᵀ * Y * P.val) *ᵥ restr (fun j => refinedLevel l e j + refinedLevel l e i = 0) v) i = 0) :
    restr (fun j => refinedLevel l e j = 0) v = 0 := by
  obtain ⟨hP1, hP2, h0, he, hmV, hmB⟩ := hA
  have hv0L : restr (fun j => refinedLevel l e j = 0) v ∈ LevelSpan₂ (refinedLevel l e) (fun a => a = -1 ∨ a = 0) :=
    restr_mem _ _ _ (fun j hj => Or.inr hj) v
  have hPB := mulVec_mem_of_map_level_eq hmB _ hv0L
  have hrow0 : ∀ i, refinedLevel l e i = 0 → ((P.valᵀ * Y * P.val) *ᵥ restr (fun j => refinedLevel l e j = 0) v) i = 0 :=
    fun i hi => by
      have hz := hZ i
      rwa [restr_congr (S' := fun j => refinedLevel l e j = 0) (fun j => ⟨fun h => by omega, fun h => by omega⟩)] at hz
  have hrowm : ∀ i, refinedLevel l e i = -1 → ((P.valᵀ * Y * P.val) *ᵥ restr (fun j => refinedLevel l e j = 0) v) i = 0 := by
    intro i hi
    rw [hrow, dot_symm hYs, iso0 l Y _ _ hPB.1 (col_zero hP1 i (level_eq_zero_of_refinedLevel_mem_Icc h0 he i (by omega)))]
    exact hPB.2 _ (col_mem_of_map_level_eq hmV i hi)
  have hx := dbl l Y hYs hG V hV0 _ hPB.1 (fun y hy => by
    obtain ⟨u, hu, hPu⟩ := exists_mulVec_eq_of_map_level_eq hmB y hy
    rw [← iso0 l Y _ _ hy.1 hPB.1, ← hPu, dot_mv]
    apply dot_zero_of
    intro i
    by_cases h1 : refinedLevel l e i = -1
    · exact Or.inr (hrowm i h1)
    · by_cases h2 : refinedLevel l e i = 0
      · exact Or.inr (hrow0 i h2)
      · exact Or.inl (hu i (by rintro (h | h) <;> contradiction)))
  obtain ⟨u, hu, hPu⟩ := exists_mulVec_eq_of_map_level_eq hmV _ hx
  rw [p_inj P _ _ hPu] at hu
  exact eq_zero_of_mem_disjoint_levels (refinedLevel l e) (R1 := (· = -1)) (R2 := (· = 0))
    (fun a h1 h2 => by have h1' : a = -1 := h1; have h2' : a = 0 := h2; omega) _ hu
    (restr_mem _ _ _ (fun j hj => hj) v)

theorem vDet_holds : RefinedGradedFormNondegenerate := by
  intro k _ n Γ _ θ χ r X h1 h2 h3 h4 h5 Q l V P e hsd
  obtain ⟨hg, hV, _, _, hA⟩ := hsd
  have hYs : (Q.valᵀ * X * Q.val)ᵀ = Q.valᵀ * X * Q.val := by
    simp [Matrix.transpose_mul, h2, Matrix.mul_assoc]
  rw [show (Q * P).valᵀ * X * (Q * P).val = P.valᵀ * (Q.valᵀ * X * Q.val) * P.val by
    simp [Matrix.transpose_mul, Matrix.mul_assoc]]
  intro hdet
  obtain ⟨v, hv0, hv⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet
  apply hv0
  have hZ : ∀ i, ((P.valᵀ * (Q.valᵀ * X * Q.val) * P.val) *ᵥ
      restr (fun j => refinedLevel l e j + refinedLevel l e i = 0) v) i = 0 := fun i => by
    rw [← gradedPart_mulVec_apply, hv, Pi.zero_apply]
  have pa := restr_nonzero_level_eq_zero hg.2.2.1 hA v hZ
  have pb := restr_refinedLevel_one_eq_zero hYs hV.1 hA v hZ
  have pc := restr_refinedLevel_neg_one_eq_zero hg.2.2.1 hV.1 hA v hZ
  have pd := restr_refinedLevel_zero_eq_zero hYs hg.2.2.1 hV.1 hA v hZ
  obtain ⟨_, _, h0, he, _, _⟩ := hA
  funext j
  have := he j
  have h2' : refinedLevel l e j = 2 * l j + e j := rfl
  simp only [Pi.zero_apply]
  by_cases hj : l j ≠ 0
  · have := congrFun pa j
    simpa [restr, hj] using this
  · by_cases c1 : refinedLevel l e j = 1
    · have := congrFun pb j
      simpa [restr, c1] using this
    · by_cases c2 : refinedLevel l e j = -1
      · have := congrFun pc j
        simpa [restr, c2] using this
      · have c3 : refinedLevel l e j = 0 := by omega
        have := congrFun pd j
        simpa [restr, c3] using this

end RefinedFormDeterminant
end BlockTriangularFiltration
end DeRhamReciprocity
end
end
section

open scoped Matrix
open CharactersWithLocalConditions AutomorphyLiftingStatement

noncomputable section
namespace DeRhamReciprocity
namespace SelfDualLattice
namespace IntegralConjugation

variable {p n : ℕ} [Fact p.Prime]

def HasIntegralEntries₄ (M : Matrix (Fin n) (Fin n) (Ql p)) : Prop := ∀ i j, M i j ∈ Ol p

theorem hasIntegralEntries_mul {M N : Matrix (Fin n) (Fin n) (Ql p)} (hM : HasIntegralEntries₄ M) (hN : HasIntegralEntries₄ N) : HasIntegralEntries₄ (M * N) :=
  fun i j => by rw [Matrix.mul_apply]; exact sum_mem fun k _ => mul_mem (hM i k) (hN k j)

theorem intg_smul_of_mem {s : Ql p} (hs : s ∈ Ol p) {M : Matrix (Fin n) (Fin n) (Ql p)} (hM : HasIntegralEntries₄ M) :
    HasIntegralEntries₄ (s • M) :=
  fun i j => by rw [Matrix.smul_apply, smul_eq_mul]; exact mul_mem hs (hM i j)

theorem intg_transpose₂ {M : Matrix (Fin n) (Fin n) (Ql p)} (hM : HasIntegralEntries₄ M) : HasIntegralEntries₄ Mᵀ := fun i j => hM j i

theorem intg_gen_val (R : Rep n (Ol p)) (g : G) : HasIntegralEntries₄ (gen R g).val := fun i j => ((R g).val i j).2

theorem intg_gen_inv_val (R : Rep n (Ol p)) (g : G) : HasIntegralEntries₄ (gen R g)⁻¹.val := by
  have : (gen R g)⁻¹ = Matrix.GeneralLinearGroup.map (algebraMap (Ol p) (Ql p)) (R g)⁻¹ :=
    (map_inv _ _).symm
  rw [this]
  exact fun i j => (((R g)⁻¹).val i j).2

theorem inv_norm_one {s : Ql p} (hs : ‖s‖ = 1) : s⁻¹ ∈ Ol p :=
  mem_padicClosureIntegers_iff_norm_le_one₂.2 (by rw [norm_inv, hs, inv_one])

theorem conj_eq {J : Matrix (Fin n) (Fin n) (Ql p)} (hJ : J.det ≠ 0) (A B : GL (Fin n) (Ql p))
    {s : Ql p} (hs : s ≠ 0) (h : s • (B.valᵀ * J * A.val) = J) :
    J * A.val * J⁻¹ = s⁻¹ • (B⁻¹.val)ᵀ := by
  have hB : (B⁻¹.val)ᵀ * B.valᵀ = 1 := by
    rw [← Matrix.transpose_mul, ← Units.val_mul, mul_inv_cancel, Units.val_one, Matrix.transpose_one]
  have hJJ : J * J⁻¹ = 1 := Matrix.mul_nonsing_inv J (isUnit_iff_ne_zero.2 hJ)
  have h' : B.valᵀ * J * A.val = s⁻¹ • J := by
    calc B.valᵀ * J * A.val = s⁻¹ • (s • (B.valᵀ * J * A.val)) := by
          rw [smul_smul, inv_mul_cancel₀ hs, one_smul]
      _ = s⁻¹ • J := by rw [h]
  have h1 : J * A.val = s⁻¹ • ((B⁻¹.val)ᵀ * J) := by
    calc J * A.val = (B⁻¹.val)ᵀ * (B.valᵀ * J * A.val) := by
          rw [Matrix.mul_assoc (B.valᵀ), ← Matrix.mul_assoc, hB, Matrix.one_mul]
      _ = s⁻¹ • ((B⁻¹.val)ᵀ * J) := by rw [h', Matrix.mul_smul]
  rw [h1, Matrix.smul_mul, Matrix.mul_assoc, hJJ, Matrix.mul_one]

theorem tInt {K : Fld} {e : ℤ} {c : G} (R : Rep n (Ol p)) (J : Matrix (Fin n) (Fin n) (Ql p))
    (hJ : J.det ≠ 0) (cc : c * c = 1) (hcK : ∀ g ∈ Gal K, c * g * c ∈ Gal K)
    (hrel : ∀ h ∈ Gal K, eps p h ^ e • ((gen R h).valᵀ * J * (gen R (c * h * c)).val) = J)
    {g : G} (hg : g ∈ Gal K) : HasIntegralEntries₄ (J * (gen R g).val * J⁻¹) := by
  have hs : ‖eps p (c * g * c) ^ e‖ = 1 := by rw [norm_zpow, AutomorphicRepresentationsGL.La.norm_eps, one_zpow]
  have hcg : c * (c * g * c) * c = g := by
    calc c * (c * g * c) * c = (c * c) * g * (c * c) := by simp only [mul_assoc]
      _ = g := by rw [cc, one_mul, mul_one]
  have h := hrel _ (hcK g hg)
  rw [hcg] at h
  have hs0 : eps p (c * g * c) ^ e ≠ 0 := by
    intro h0; rw [h0, norm_zero] at hs; exact zero_ne_one hs
  rw [conj_eq hJ _ _ hs0 h]
  exact intg_smul_of_mem (inv_norm_one hs) (intg_transpose₂ (intg_gen_inv_val R _))

end IntegralConjugation
end SelfDualLattice
end DeRhamReciprocity
end
end
section

open scoped Matrix
open CharactersWithLocalConditions AutomorphyLiftingStatement

noncomputable section
namespace DeRhamReciprocity
namespace SelfDualLattice
namespace ConjugatedForm
open IntegralConjugation

variable {p n : ℕ} [Fact p.Prime]

theorem mapInj {A B : Matrix (Fin n) (Fin n) (Ol p)}
    (h : A.map (algebraMap (Ol p) (Ql p)) = B.map (algebraMap (Ol p) (Ql p))) : A = B :=
  Matrix.ext fun i j => Subtype.ext (congrFun (congrFun h i) j)

theorem genInj {X Y : GL (Fin n) (Ol p)}
    (h : Matrix.GeneralLinearGroup.map (algebraMap (Ol p) (Ql p)) X =
      Matrix.GeneralLinearGroup.map (algebraMap (Ol p) (Ql p)) Y) : X = Y :=
  Units.ext (mapInj (congrArg Units.val h))

def lm (M : Matrix (Fin n) (Fin n) (Ql p)) (h : HasIntegralEntries₄ M) : Matrix (Fin n) (Fin n) (Ol p) :=
  fun i j => ⟨M i j, h i j⟩

theorem lm_map (M : Matrix (Fin n) (Fin n) (Ql p)) (h : HasIntegralEntries₄ M) :
    (lm M h).map (algebraMap (Ol p) (Ql p)) = M := Matrix.ext fun _ _ => rfl

def liftGL (M : GL (Fin n) (Ql p)) (h1 : HasIntegralEntries₄ M.val) (h2 : HasIntegralEntries₄ (M⁻¹).val) : GL (Fin n) (Ol p) where
  val := lm M.val h1
  inv := lm (M⁻¹).val h2
  val_inv := mapInj (by
    rw [Matrix.map_mul, lm_map, lm_map, Matrix.map_one _ (map_zero _) (map_one _), ← Units.val_mul,
      mul_inv_cancel, Units.val_one])
  inv_val := mapInj (by
    rw [Matrix.map_mul, lm_map, lm_map, Matrix.map_one _ (map_zero _) (map_one _), ← Units.val_mul,
      inv_mul_cancel, Units.val_one])

theorem map_liftGL (M : GL (Fin n) (Ql p)) (h1 : HasIntegralEntries₄ M.val) (h2 : HasIntegralEntries₄ (M⁻¹).val) :
    Matrix.GeneralLinearGroup.map (algebraMap (Ol p) (Ql p)) (liftGL M h1 h2) = M :=
  Units.ext (lm_map M.val h1)

open scoped Classical in
def sOf (R : Rep n (Ol p)) (P : GL (Fin n) (Ql p)) : Rep n (Ol p) := fun g =>
  if h : HasIntegralEntries₄ (P⁻¹ * gen R g * P).val ∧ HasIntegralEntries₄ (P⁻¹ * gen R g * P)⁻¹.val then liftGL _ h.1 h.2 else 1

theorem gen_sOf {R : Rep n (Ol p)} {P : GL (Fin n) (Ql p)} {g : G} (h1 : HasIntegralEntries₄ (P⁻¹ * gen R g * P).val)
    (h2 : HasIntegralEntries₄ (P⁻¹ * gen R g * P)⁻¹.val) : gen (sOf R P) g = P⁻¹ * gen R g * P := by
  have : sOf R P g = liftGL _ h1 h2 := dif_pos ⟨h1, h2⟩
  rw [gen, this, map_liftGL]

theorem transpose_conj_mul_form_mul_conj (P : GL (Fin n) (Ql p)) (A B J : Matrix (Fin n) (Fin n) (Ql p)) :
    (P⁻¹.val * A * P.val)ᵀ * (P.valᵀ * J * P.val) * (P⁻¹.val * B * P.val) =
      P.valᵀ * (Aᵀ * J * B) * P.val := by
  have hPP : P.val * P⁻¹.val = 1 := by rw [← Units.val_mul, mul_inv_cancel, Units.val_one]
  have hPPt : P⁻¹.valᵀ * P.valᵀ = 1 := by
    rw [← Matrix.transpose_mul, ← Units.val_mul, mul_inv_cancel, Units.val_one, Matrix.transpose_one]
  rw [Matrix.transpose_mul, Matrix.transpose_mul]
  simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_assoc P⁻¹.valᵀ P.valᵀ, hPPt, Matrix.one_mul, ← Matrix.mul_assoc P.val P⁻¹.val, hPP,
    Matrix.one_mul]

end ConjugatedForm
end SelfDualLattice
end DeRhamReciprocity
end
end
section

open scoped Matrix
open CharactersWithLocalConditions AutomorphyLiftingStatement

noncomputable section
namespace DeRhamReciprocity
namespace SelfDualLattice
namespace MiddleSelfDualLattice
open IntegralConjugation ConjugatedForm

variable {p n : ℕ} [Fact p.Prime]

theorem gen_mul {K : Fld} {R : Rep n (Ol p)} (hR : IsRep (Gal K) R) {a b : G} (ha : a ∈ Gal K)
    (hb : b ∈ Gal K) : gen R (a * b) = gen R a * gen R b := by
  unfold gen; rw [hR.1 a ha b hb, map_mul]

theorem gen_inv {K : Fld} {R : Rep n (Ol p)} (hR : IsRep (Gal K) R) {g : G} (hg : g ∈ Gal K) :
    gen R g⁻¹ = (gen R g)⁻¹ := by
  have h1 : R 1 = 1 := by
    have := hR.1 1 (one_mem _) 1 (one_mem _)
    rw [one_mul] at this
    exact (mul_eq_left.1 this.symm)
  have h2 : R g⁻¹ = (R g)⁻¹ := by
    have := hR.1 g hg g⁻¹ (inv_mem hg)
    rw [mul_inv_cancel, h1] at this
    exact (inv_eq_of_mul_eq_one_right this.symm).symm
  unfold gen; rw [h2, map_inv]

end MiddleSelfDualLattice

open IntegralConjugation ConjugatedForm MiddleSelfDualLattice in
theorem midSdL_holds : MidSdL := by
  intro hM p n _ K e c R hK hc hR hP
  obtain ⟨J, hJs, hJd, hrel⟩ := hP c hc
  have hex : (n : ℤ) - 1 - ((n : ℤ) - 1 - e) = e := by ring
  rw [hex] at hrel
  have cc : c * c = 1 := PolarisedDeformation.df3.conj_sq hc
  have hcK : ∀ g ∈ Gal K, c * g * c ∈ Gal K := fun g hg => by
    have := PolarisedDeformation.df3.cm_conj hK.1 (PolarisedDeformation.kb.conj_mem (K := K) hc) hg
    rwa [inv_eq_of_mul_eq_one_right cc] at this
  obtain ⟨P, C, hCs, hCJ, hT⟩ := hM p n J hJs hJd
  have hI : ∀ g ∈ Gal K, HasIntegralEntries₄ (P⁻¹ * gen R g * P).val := fun g hg =>
    hT _ (intg_gen_val R g) (tInt R J hJd cc hcK hrel hg)
  have hinv : ∀ g ∈ Gal K, (P⁻¹ * gen R g * P)⁻¹ = P⁻¹ * gen R g⁻¹ * P := fun g hg => by
    rw [gen_inv hR hg]; group
  have hgen : ∀ g ∈ Gal K, gen (sOf R P) g = P⁻¹ * gen R g * P := fun g hg =>
    gen_sOf (hI g hg) (by rw [hinv g hg]; exact hI _ (inv_mem hg))
  refine ⟨sOf R P, C, ⟨fun a ha b hb => ?_, ?_⟩, ⟨P⁻¹, fun h hh => by rw [hgen h hh, inv_inv]⟩,
    hCs, fun g hg => ?_⟩
  · have : gen (sOf R P) (a * b) = gen (sOf R P) a * gen (sOf R P) b := by
      rw [hgen _ (mul_mem ha hb), hgen a ha, hgen b hb, gen_mul hR ha hb]; group
    apply genInj
    rw [map_mul]
    exact this
  · have hc' : Continuous fun M : Matrix (Fin n) (Fin n) (Ql p) => P⁻¹.val * M * P.val :=
      (continuous_const.matrix_mul continuous_id).matrix_mul continuous_const
    exact (hc'.comp_continuousOn hR.2).congr fun g hg => by rw [hgen g hg]; rfl
  · rw [hCJ, hgen g hg, hgen _ (hcK g hg), Units.val_mul, Units.val_mul, Units.val_mul, Units.val_mul,
      transpose_conj_mul_form_mul_conj]
    conv_rhs => rw [← hrel g hg]
    rw [Matrix.mul_smul, Matrix.smul_mul]

end SelfDualLattice
end DeRhamReciprocity

end
end
