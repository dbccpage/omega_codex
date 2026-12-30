import Gln.GaussianModel.Foundations.Lines.PolynomialModel.TensorPower

noncomputable section
namespace GaussianFoundations.Nullstellensatz.Ordinary
open Galois Lin.Sub Module
open Lines.Example (lin mod Local slice spread exists_local Vec)

variable {F D E : Type} [Field F] [Field D] [Field E] {B ι : Type} [Finite B] [Nonempty B] [Finite ι] {S : Finset Site}

theorem eq_span_of_forms [Algebra F D] {P : Type} [Finite P] {s : Set (P → F)} {Z : Submodule D (P → D)}
    (h : ∀ v, v ∈ Z ↔ ∀ l : D →ₗ[F] F, l ∘ v ∈ Submodule.span F s) : Z = .span D ((algebraMap F D ∘ ·) '' s) := by
  classical
  have := Fintype.ofFinite P
  refine le_antisymm (fun v m => ?_) (Submodule.span_le.2 (Set.forall_mem_image.2 fun v m => (h _).2 fun l => ?_))
  · let b := Basis.ofVectorSpace F D
    have k (a) := Submodule.span_subset_span F D _ (Submodule.apply_mem_span_image_of_mem_span ((Algebra.linearMap F D).compLeft P) ((h v).1 m (b.coord a)))
    convert Submodule.sum_mem _ (t := Finset.univ.biUnion fun p => (b.repr (v p)).support) fun a _ => Submodule.smul_mem _ (b a) (k a) using 1
    · rfl
    ext p; refine (b.linearCombination_repr (v p)).symm.trans ?_
    rw [Finsupp.linearCombination_apply, Finsupp.sum_of_support_subset _ (Finset.subset_biUnion_of_mem (fun p => (b.repr (v p)).support) (Finset.mem_univ p)) _ (by simp)]
    simp [Algebra.smul_def, mul_comm]
  · convert Submodule.smul_mem _ (l 1) (Submodule.subset_span (R := F) m)
    ext; simp [Algebra.algebraMap_eq_smul_one, mul_comm]

theorem finrank_of_forms [Algebra F D] {P : Type} [Finite P] (V : Submodule F (P → F)) (Z : Submodule D (P → D))
    (h : ∀ v, v ∈ Z ↔ ∀ l : D →ₗ[F] F, l ∘ v ∈ V) : finrank D Z = finrank F V := by
  let b := finBasis F V
  have e : Submodule.span F (Set.range (V.subtype ∘ b)) = V := by rw [Set.range_comp, Submodule.span_image, b.span_eq, Submodule.map_subtype_top]
  rw [← e] at h
  rw [eq_span_of_forms h, ← Set.range_comp]
  exact (finrank_span_eq_card (linearIndependent_algebraMap_comp_iff.2 (b.linearIndependent.map' _ V.ker_subtype))).trans (Fintype.card_fin _)

variable (B) in
theorem exists_change (φ : F →+* D) : ∃ j : SitedFieldEmbedding (lin F B) (lin D B), ∀ {ι : Type} [Finite ι] {X : (lin F B).Sub ι} {S}, Local S (mod X) → Local S (mod (j X)) ∧
    ∀ s, (mod X).comap (spread S) = .span F s → (mod (j X)).comap (spread S) = .span D ((φ ∘ ·) '' s) := by
  let _ := φ.toAlgebra
  let M {ι : Type} (X : (lin F B).Sub ι) : Submodule D (Vec D B ι) :=
    { carrier := {x | ∀ l : D →ₗ[F] F, (fun i η => l (x i η)) ∈ mod X}
      zero_mem' l := by simp only [Pi.zero_apply, map_zero]; exact (mod X).zero_mem
      add_mem' h k l := by simpa using! (mod X).add_mem (h l) (k l)
      smul_mem' c _ h l := h (l ∘ₗ .mulLeft F c) }
  have loc {ι : Type} {X : (lin F B).Sub ι} {S} (h : Local S (mod X)) : Local S (M X) := fun x => (forall_congr' fun l => h _).trans forall_comm
  let j {ι : Type} (X : (lin F B).Sub ι) := (loc (exists_local X).choose_spec).sub
  have r {ι : Type} [Finite ι] (X : (lin F B).Sub ι) : rk (j X) = rk X := by
    obtain ⟨S, h⟩ := exists_local X
    rw [h.rk_eq, Local.rk_eq (X := j X) (loc h), Lines.Example.dim_eq, Lines.Example.dim_eq, finrank_of_forms ((mod X).comap (spread S)) _ fun _ => .rfl]
  have inf {ι : Type} [Finite ι] (X Y : (lin F B).Sub ι) : j (X ⊓ Y) = j X ⊓ j Y := Lin.Sub.ext fun _ => forall_and
  have com {ι κ : Type} [Finite ι] [Finite κ] (f : Mat ι κ) (X : (lin F B).Sub κ) : j (X.comap f) = (j X).comap f :=
    Lin.Sub.ext fun x => forall_congr' fun l => iff_of_eq <| congrArg (· ∈ X) <| funext₂ fun k η => by
      simpa [Mat.app_pi] using f.app_natural l.toAddMonoidHom (x · η) k
  refine ⟨⟨⟨.mk' j inf (fun {ι κ _ _} f X => (eq_of_le_of_rk_le (map_le_iff.2 ?_) ?_).symm) com, r⟩, fun _ _ => rfl⟩,
    fun h => ⟨loc h, fun s e => eq_span_of_forms (F := F) (D := D) fun _ => by rw [← e]; rfl⟩⟩
  · rw [← com, ← inf_eq_left, ← inf, inf_eq_left.2 (map_le_iff.1 le_rfl)]
  have e := r (X ⊓ ker f)
  rw [inf, com, rk_eq_zero.1 ((r (ι := κ) ⊥).trans rk_bot)] at e; linarith [rk_exact f X, rk_exact f (j X), r X, r (X.map f)]

variable (B) in
def change (φ : F →+* D) : SitedFieldEmbedding (lin F B) (lin D B) := (exists_change B φ).choose

variable {X Y : (lin F B).Sub ι} (φ : F →+* D)

theorem local_change (h : Local S (mod X)) : Local S (mod (change B φ X)) := ((exists_change B φ).choose_spec h).1

theorem span_change (h : Local S (mod X)) {s} : (mod X).comap (spread S) = .span F s → (mod (change B φ X)).comap (spread S) = .span D ((φ ∘ ·) '' s) :=
  ((exists_change B φ).choose_spec h).2 s

omit [Finite B] [Nonempty B] [Finite ι] in
theorem eq_of_spread (x : Local S (mod X)) (y : Local S (mod Y)) (h : (mod X).comap (spread S) = (mod Y).comap (spread S)) : X = Y :=
  Lin.Sub.ext fun v => (x v).trans <| .trans (forall_congr' fun ω => let ⟨w, e⟩ := Lines.Example.slice_mem (S := S) ω v; e ▸ SetLike.ext_iff.1 h w) (y v).symm

theorem mem_change {x} (m : x ∈ X) : (fun i η => φ (x i η)) ∈ change B φ X := by
  obtain ⟨S, h⟩ := exists_local X
  exact (local_change φ h _).2 fun ω => (span_change φ h (Submodule.span_eq _).symm).ge
    (Submodule.subset_span ⟨fun p => x p.1 (Function.updateFinset ω S p.2), (h x).1 m ω, rfl⟩)

@[simp] theorem change_id : change B (.id F) X = X := (eq_of_le_of_rk_le (fun _ => mem_change (.id F)) (by simp)).symm

@[simp] theorem change_change (ψ : D →+* E) : change B ψ (change B φ X) = change B (ψ.comp φ) X := by
  obtain ⟨S, h⟩ := exists_local X
  have e := (Submodule.span_eq ((mod X).comap (spread S))).symm
  refine eq_of_spread (local_change ψ (local_change φ h)) (local_change _ h) ?_
  rw [span_change ψ (local_change φ h) (span_change φ h e), span_change _ h e, Set.image_image]; rfl

theorem exists_coordinates (X : (lin F B).Sub ι) : ∃ T : Set F, T.Finite ∧ ∀ φ ψ : F →+* D, T.EqOn φ ψ → change B φ X = change B ψ X := by
  obtain ⟨S, h⟩ := exists_local X
  obtain ⟨s, e⟩ := IsNoetherian.noetherian ((mod X).comap (spread S))
  refine ⟨_, s.finite_toSet.biUnion fun v _ => Set.finite_range v, fun φ ψ k => eq_of_spread (local_change φ h) (local_change ψ h) ?_⟩
  rw [span_change φ h e.symm, span_change ψ h e.symm]
  exact congrArg _ (Set.image_congr fun v m => funext fun p => k (Set.mem_biUnion m ⟨p, rfl⟩))

end GaussianFoundations.Nullstellensatz.Ordinary
