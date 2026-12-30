import Gln.GaussianModel.RationalPoints.Construction.Fourier.PicardGroup

noncomputable section
namespace GaussianFoundations.Points.Construction.Fourier
open LineBundle Module Submodule
variable {k : Type} [Field k] {ι κ α X Y : Type} [Variety k X] [Variety k Y] {E : X → Submodule k (ι → k)} {r : ℕ} {x : Pic X}

def Spanned (E : X → Submodule k (ι → k)) (r : ℕ) (x : Pic X) : Prop := ∃ (ζ : LineBundle X) (α : Type) (_ : Fintype α) (u : α → X → ι → k),
  ζ.cls = x ∧ Fintype.card α = r ∧ (∀ a i, (u a · i) ∈ ζ.sec) ∧ ∀ p, E p = span k (.range (u · p))

structure Splits (E : X → Submodule k (ι → k)) (r : ℕ) (x : Pic X) : Prop where
  spanned : Spanned E r x
  rank (p) : finrank k (E p) = r

theorem span_range_smul {V : Type} [AddCommGroup V] [Module k V] {c : k} (n : c ≠ 0) (v : α → V) : span k (.range fun a => c • v a) = span k (.range v) := by
  simp only [span_range_eq_iSup, span_singleton_smul_eq n.isUnit]

theorem Spanned.exists_columns (h : Spanned E r x) {ξ : LineBundle X} (e : ξ.cls = x) :
    ∃ u : Fin r → X → ι → k, (∀ a i, (u a · i) ∈ ξ.sec) ∧ ∀ p, E p = span k (.range (u · p)) := by
  obtain ⟨ζ, α, _, u, rfl, rfl, m, s⟩ := h
  obtain ⟨c, a, n⟩ := cls_eq_iff.1 e
  refine ⟨fun i p => c p • u ((Fintype.equivFin α).symm i) p, fun _ _ => mem_cast (mul_mem a (m _ _)) (div_mul_cancel ..), fun p => ?_⟩
  rw [span_range_smul (n p), s, ← (Fintype.equivFin α).symm.surjective.range_comp]; rfl

namespace Splits

theorem congr {F y s} (h : Splits E r x) (e : ∀ p, F p = E p) (c : x = y := by rfl) (q : r = s := by rfl) : Splits F s y := funext e ▸ c ▸ q ▸ h

theorem exists_columns (h : Splits E r x) {ξ : LineBundle X} (e : ξ.cls = x) :
    ∃ u : Fin r → X → ι → k, (∀ a i, (u a · i) ∈ ξ.sec) ∧ (∀ p, E p = span k (.range (u · p))) ∧ ∀ p, LinearIndependent k (u · p) :=
  let ⟨u, m, s⟩ := h.spanned.exists_columns e
  ⟨u, m, s, fun p => linearIndependent_iff_card_eq_finrank_span.2 (by rw [Set.finrank, ← s, h.rank, Fintype.card_fin])⟩

protected theorem map (h : Splits E r x) (f : (ι → k) →ₗ[k] κ → k) [Finite ι] (i : Function.Injective f) : Splits (fun p => (E p).map f) r x := by
  classical
  have := Fintype.ofFinite ι
  obtain ⟨ζ, α, _, u, c, n, m, s⟩ := h.spanned
  refine ⟨⟨ζ, α, _, fun a p => f (u a p), c, n, fun a j => ?_, fun p => by simp only [s, map_span, ← Set.range_comp']⟩,
    fun p => ((E p).equivMapOfInjective f i).finrank_eq.symm.trans (h.rank p)⟩
  exact mem_cast (ζ.sec.sum_mem (t := .univ) fun i _ => ζ.sec.smul_mem (f (fun l => if i = l then 1 else 0) j) (m a i)) rfl fun p => by
    simp [f.pi_apply_eq_sum_univ (u a p), mul_comm]

protected theorem splits_familySum [Finite α] [Finite ι] {E : α → X → Submodule k (ι → k)} (h : ∀ a, Splits (E a) r x) : Splits (fun p => familySum₂ (E · p)) (Nat.card α * r) x := by
  classical
  have := Fintype.ofFinite α
  choose u m s using fun a => (h a).spanned.exists_columns x.cls_out
  let f (a : α) : (ι → k) →ₗ[k] α × ι → k := .pi fun i => if i.1 = a then .proj i.2 else 0
  refine ⟨⟨_, α × Fin r, inferInstance, fun a p => f a.1 (u a.1 a.2 p), x.cls_out, by simp, fun a i => ?_, fun p => ?_⟩, by simp [(h _).rank]⟩
  · by_cases e : i.1 = a.1 <;> simp [f, e]; exacts [m _ _ _, zero_mem _]
  trans ⨆ a, (E a p).map (f a)
  · refine le_antisymm (fun v m => ?_) (iSup_le fun a => map_le_iff_le_comap.2 fun v m => mem_piSubmodule.2 fun b => ?_)
    · convert sum_mem_iSup (p := fun a => (E a p).map (f a)) fun a => mem_map_of_mem (mem_piSubmodule.1 m a)
      ext; simp [f, DFunLike.ite_apply]
    · by_cases e : b = a <;> simp [f, e]; exacts [m, zero_mem _]
  · simp only [s, span_range_eq_iSup, Submodule.map_iSup, map_span, Set.image_singleton, iSup_prod]

variable [Ground k]

protected theorem comp (h : Splits E r x) (φ : Y → X) (m : Morphism φ := by fun_prop) : Splits (fun p => E (φ p)) r (Pic.pull φ m x) :=
  let ⟨ζ, α, i, u, c, n, a, s⟩ := h.spanned
  ⟨⟨pull φ m ζ, α, i, fun a p => u a (φ p), c ▸ rfl, n, fun b i => comp_mem (a b i) φ, fun _ => s _⟩, fun _ => h.rank _⟩

theorem subbundle [Finite ι] (h : Splits E r x) : Subbundle E := by
  obtain ⟨u, m, s, i⟩ := h.exists_columns x.cls_out
  choose c n f using fun a => (isFrame (m a) fun p => (i p).ne_zero a).exists_homog
  refine .of_span (fun b : Fin r × X => f b.1 b.2) (fun p => (s p).trans (span_eq_span ?_ ?_)) (by simp [h.rank]) <;> rintro _ ⟨a, rfl⟩
  exacts [(smul_mem_iff _ (n a p)).1 (subset_span ⟨(a, p), rfl⟩), smul_mem _ (c a.1 a.2 p) (subset_span ⟨a.1, rfl⟩)]

end Splits
end GaussianFoundations.Points.Construction.Fourier
