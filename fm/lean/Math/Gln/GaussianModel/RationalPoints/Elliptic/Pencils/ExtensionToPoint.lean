import Gln.GaussianModel.RationalPoints.Elliptic.Pencils.DualForms
import Gln.GaussianModel.RationalPoints.Elliptic.Pencils.ExactComplexes

noncomputable section
namespace GaussianFoundations.Points.Pencils
open Matrix Module
variable {k : Type} [Field k] {X ι κ α V : Type} [Variety k X] [AddCommGroup V] [Module k V] [Fintype α] {a b : Idx X →₀ ℕ}
  {A : X → Matrix ι α k} {F : Mod X (Dual X V)}

theorem finrank_map_sup {U : Type} [AddCommGroup U] [Module k U] [FiniteDimensional k U] [FiniteDimensional k V] (f : U →ₗ[k] V) (E : Submodule k U)
    (E' : Submodule k V) : finrank k ↥(E.map f ⊔ E') + finrank k ↥(E ⊓ E'.comap f) = finrank k E + finrank k E' := by
  have h (E : Submodule k U) : finrank k (E.map f) + finrank k ↥(E ⊓ f.ker) = finrank k E := by
    rw [← (f.domRestrict E).finrank_range_add_finrank_ker, LinearMap.range_domRestrict, LinearMap.ker_domRestrict, ← Submodule.map_comap_subtype,
      Submodule.finrank_map_subtype_eq]
  have h' := h (E ⊓ E'.comap f)
  rw [← Submodule.map_inf_eq_map_inf_comap, inf_assoc, inf_of_le_right f.ker_le_comap] at h'
  have := h E
  have := (E.map f).finrank_sup_add_finrank_inf_eq E'
  omega

namespace Mod

variable (F A a) in
def image : Submodule k (ι → V) where
  carrier := {x | ∃ φ ∈ (F.pi α).N a, (matrixAction₂ A φ · 1) = x}
  zero_mem' := ⟨0, zero_mem _, by simp [Pi.zero_def, matrixAction_apply]⟩
  add_mem' := by rintro _ _ ⟨φ, h, rfl⟩ ⟨ψ, h', rfl⟩; exact ⟨φ + ψ, add_mem h h', by ext; simp⟩
  smul_mem' c := by rintro _ ⟨φ, h, rfl⟩; exact ⟨_, Mod.mulN _ (.const c) h a, by ext; simp [Dual.const_mul, -mul_one]⟩

theorem mem_image {x} : x ∈ F.image a A ↔ ∃ φ ∈ (F.pi α).N a, (matrixAction₂ A φ · 1) = x := .rfl

theorem mem_image' {x} : x ∈ F.image a A ↔ ∃ φ : α → Dual X V, (∀ j, φ j ∈ F.N a) ∧ (fun i => ∑ j, φ j (A · i j)) = x := by
  simp [mem_image, matrixAction_apply]

variable [Fintype ι]

theorem act_matrixAction (f : Matrix κ ι k) (φ : α → Dual X V) : act f (matrixAction₂ A φ · 1) = (matrixAction₂ (fun p => f * A p) φ · 1) := by
  rw [← matrixAction_matrixAction]; generalize matrixAction₂ A φ = ψ
  simp [act_eq, matrixAction_apply, Dual.const_mul, -mul_one]

theorem map_image (f : Matrix κ ι k) : (F.image a A).map (actₗ V f) = F.image a fun p => f * A p := by
  ext; simp [mem_image, act_matrixAction]

theorem range_mul (f : Matrix κ ι k) (A : Matrix ι α k) : (f * A).mulVecLin.range = A.mulVecLin.range.map (actₗ k f) := by
  ext; simp [act_eq_mulVec]

def Gives (F : Mod X (Dual X V)) (P : VPoint X V) : Prop :=
  ∀ ⦃ι α : Type⦄ [Fintype ι] [Fintype α] ⦃A : X → Matrix ι α k⦄ ⦃a⦄, Steady A a → P (fun p => (A p).mulVecLin.range) = F.image a A

variable [Ground k] [Fintype κ]

theorem image_le (x : F.Exact) (z : F.Z = null V) (hA : Steady A a) {U : X → Matrix ι κ k} (hU : Deg U b)
    (l : ∀ p, (U p).mulVecLin.range ≤ (A p).mulVecLin.range) : F.image b U ≤ F.image a A := by
  rintro _ ⟨φ, m, rfl⟩
  obtain ⟨u, hu, e⟩ := x.lift hA hU l (d := 0) (v := φ) (as m)
  simp [z, mem_null_zero, sub_eq_zero] at e
  exact ⟨u, as hu, by simp [e]⟩

theorem exists_point (x : F.Exact) (s : F.Extends) (z : F.Z = null V) : ∃ P, F.Gives P := by
  classical
  have h (ι : Type) [Finite ι] (E : X → Submodule k (ι → k)) : ∃ S, (¬Subbundle E → S = ⊥) ∧ ∀ {α : Type} [Fintype α] {A : X → Matrix ι α k} {a},
      Subbundle E → Deg A a → (∀ p, (A p).mulVecLin.range = E p) → S = F.image a A := by
    have := Fintype.ofFinite ι
    by_cases b : Subbundle E
    · obtain ⟨N, n, U, hU, e⟩ := b.exists_steady.exists
      exact ⟨F.image _ U, by simp [b], fun _ hA e' => le_antisymm
        (image_le x z ⟨hA, fun p q => by unfold Matrix.rank; rw [e', e', b.rank_eq]⟩ hU.deg (by simp [e, e'])) (image_le x z hU hA (by simp [e, e']))⟩
    · exact ⟨⊥, by simp [b]⟩
  choose S junk h using h
  have top (ι : Type) [Finite ι] (x : ι → V) : x ∈ S ι (fun _ => ⊤) ↔ ∀ i, ∃ φ ∈ F.N 0, φ 1 = x i := by
    have := Fintype.ofFinite ι
    rw [h ι _ (.const ⊤) (Deg.scalar (g := 1) (.const 1)) (by simp), mem_image]
    simp only [matrixAction_scalar]; simp [funext_iff, Classical.skolem, forall_and]
  refine ⟨⟨⟨(S Unit fun _ => ⊤).comap (.pi fun _ => .id), S _, junk _ _, by simp [top], fun {ι} _ => ?_, fun {ι κ} _ _ f E E' b b' l v m => ?_,
    fun {ι κ} _ _ f E G E' b b' c l v m m' => ?_⟩, fun {ι κ} _ _ f E E' b b' l v m => ?_⟩, fun ι _ _ _ A a hA => h ι _ hA.range hA.deg fun _ => rfl⟩
  · rw [h ι _ (.const ⊥) (α := Empty) (A := fun _ => 0) (a := 0) nofun (by simp), eq_bot_iff]
    rintro _ ⟨_, _, rfl⟩; simp [funext_iff]
  all_goals have := Fintype.ofFinite ι; have := Fintype.ofFinite κ
  all_goals obtain ⟨N, ⟨n, A, hA, e⟩, n', A', hA', e'⟩ := (b.exists_steady.and b'.exists_steady).exists
  all_goals have hf : Deg (fun p => f * A p) (uniform X N) := (Deg.mul (B := fun _ => f) (fun i j => .const (f i j)) hA.deg).cast
  · rw [h _ _ b hA.deg e] at m; rw [h _ _ b' hA'.deg e']
    exact image_le x z hA' hf (fun p => by rw [range_mul, e, e']; exact Submodule.map_le_iff_le_comap.2 (l p)) ((map_image f).le ⟨v, m, rfl⟩)
  · rw [h _ _ b hA.deg e] at m; rw [h _ _ b' hA'.deg e'] at m'
    obtain ⟨φ, hφ, rfl⟩ := m
    obtain ⟨ψ, hψ, q⟩ := m'
    have r p : ((f * A p).fromCols (A' p)).rank + finrank k (G p) = finrank k (E p) + finrank k (E' p) := by
      rw [← finrank_map_sup (actₗ k f), show G p = E p ⊓ (E' p).comap (actₗ k f) from SetLike.ext (l p)]; unfold Matrix.rank
      rw [show ((f * A p).fromCols (A' p)).mulVecLin.range = (E p).map (actₗ k f) ⊔ E' p by
        rw [← e, ← e', ← range_mul]; simp only [range_mulVecLin, Sum.range_eq, Submodule.span_union]; rfl]
    have hB : Steady (fun p => (f * A p).fromCols (A' p)) (uniform X N) :=
      ⟨fun i => Sum.rec (hf i) (hA'.deg i), fun p q => by have := r p; rw [c.rank_eq p q, b.rank_eq p q, b'.rank_eq p q, ← r q] at this; omega⟩
    obtain ⟨N', _, C, hC, eC⟩ := hB.ker.exists_steady.exists
    obtain ⟨u, hu, o⟩ := s.exact hC hB eC (d := 0) (v := Sum.elim φ (-ψ)) (by simpa using And.intro hφ hψ) <| by
      simp only [act_matrixAction, funext_iff] at q
      simp [matrixAction_apply] at q; simp [z, mem_null_zero, matrixAction_apply, q]
    obtain ⟨_, _, U, hU, eU⟩ := c.exists_steady.exists
    have hA₀ : Deg (fun p => (A p).fromCols (0 : Matrix ι (Fin n') k)) (uniform X N) := fun i => Sum.rec (hA.deg i) fun _ => .zero _
    rw [h _ _ c hU.deg eU]
    refine image_le x z hU (hA₀.mul hC.deg) (fun p => ?_) ⟨u, as hu, ?_⟩
    · rintro _ ⟨w, rfl⟩
      have o : _ *ᵥ C p *ᵥ w = 0 := (eC p).le ⟨w, rfl⟩
      rw [eU, l, ← e, ← e', mulVecLin_apply, ← mulVec_mulVec, act_eq_mulVec]
      rw [fromCols_mulVec] at o ⊢
      rw [zero_mulVec, add_zero, mulVec_mulVec, eq_neg_of_add_eq_zero_left o]
      exact ⟨⟨_, rfl⟩, neg_mem ⟨_, rfl⟩⟩
    · have := (hA₀.maps F).Z 0 o
      simp only [map_sub, mem_pi_Z_iff, z, mem_null_zero, Pi.sub_apply, Dual.sub_apply, sub_eq_zero, matrixAction_matrixAction] at this
      simp only [← this]; simp [matrixAction_apply, ← Pi.zero_def]
  · change v ∈ S κ E' at m
    rw [h _ _ b' hf fun p => by rw [range_mul, e, l], ← map_image, ← h _ _ b hA.deg e] at m; exact m

end Mod
end GaussianFoundations.Points.Pencils
