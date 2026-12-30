import Mathlib

noncomputable section

open Module

namespace FontaineMazurTheory.Character.Linear

variable {k M V A : Type} [Field k] [Monoid M] [AddCommGroup V] [Module k V] [Ring A] [Algebra k A]

theorem mem_adjoin_range (ρ : M →* A) {a : A} :
    a ∈ Algebra.adjoin k (Set.range ρ) ↔ a ∈ Submodule.span k (Set.range ρ) := by
  rw [← Subalgebra.mem_toSubmodule, Algebra.adjoin_eq_span, ← MonoidHom.coe_mrange, Submonoid.closure_eq]

theorem span_range_comp {B : Type} [Ring B] [Algebra k B] {ρ : M →* A} (h : Submodule.span k (Set.range ρ) = ⊤)
    (e : A ≃ₐ[k] B) : Submodule.span k (Set.range fun g => e (ρ g)) = ⊤ := by
  have := congrArg (Submodule.map e.toLinearEquiv.toLinearMap) h
  rwa [Submodule.map_span, ← Set.range_comp, Submodule.map_top, LinearEquiv.range] at this

def IsSimple (ρ : Representation k M V) : Prop :=
  ∀ W : Submodule k V, (∀ g, ∀ v ∈ W, ρ g v ∈ W) → W = ⊥ ∨ W = ⊤

variable {ρ : Representation k M V}

theorem IsSimple.isIrreducible [Nontrivial V] (h : IsSimple ρ) : ρ.IsIrreducible where
  exists_pair_ne := ⟨⊥, ⊤, fun e => bot_ne_top (α := Submodule k V) (congrArg (·.toSubmodule) e)⟩
  eq_bot_or_eq_top W := (h W.1 W.2).imp (fun e => Subrepresentation.ext e) fun e => Subrepresentation.ext e

theorem isSimple_of_span (h : Submodule.span k (Set.range ρ) = ⊤) : IsSimple ρ := by
  refine fun W stable => or_iff_not_imp_left.2 fun ne => eq_top_iff.2 fun u _ => ?_
  obtain ⟨v, mem, ne⟩ := W.ne_bot_iff.1 ne
  obtain ⟨f, hf⟩ := Projective.exists_dual_eq_one k ne
  have : Submodule.span k (Set.range ρ) ≤ W.comap (LinearMap.applyₗ v) :=
    Submodule.span_le.2 (Set.range_subset_iff.2 fun g => stable g v mem)
  simpa [hf] using this (x := f.smulRight u) (h ▸ Submodule.mem_top)

theorem IsSimple.eq_top (h : IsSimple ρ) {v : V} (ne : v ≠ 0) {U : Submodule k V} (mem : ∀ g, ρ g v ∈ U) : U = ⊤ := by
  obtain e | e := h (⨅ g, U.comap (ρ g)) fun g u hu => by
    simp only [Submodule.mem_iInf, Submodule.mem_comap] at hu ⊢
    exact fun a => by simpa using hu (a * g)
  · exact (ne (e.le ((Submodule.mem_iInf _).2 mem))).elim
  · exact eq_top_iff.2 fun u hu => by simpa using (Submodule.mem_iInf _).1 (e.ge hu) 1

variable [FiniteDimensional k V]

theorem IsSimple.span_eq_top [IsAlgClosed k] [Nontrivial V] (h : IsSimple ρ) :
    Submodule.span k (Set.range ρ) = ⊤ := by
  let A := Algebra.adjoin k (Set.range ρ)
  have : IsSimpleModule A V := (isSimpleModule_iff _ _).2 ⟨fun W => by
    simpa using h (W.restrictScalars k) fun g v hv => W.smul_mem (⟨ρ g, Algebra.subset_adjoin ⟨g, rfl⟩⟩ : A) hv⟩
  refine eq_top_iff.2 fun f _ => ?_
  obtain ⟨s, hs⟩ := Module.Finite.fg_top (R := k) (M := V)
  obtain ⟨a, ha⟩ := jacobson_density (R := A) ⟨f.toAddHom, fun c v => by
    obtain ⟨c, rfl⟩ := (IsSimpleModule.algebraMap_end_bijective_of_isAlgClosed k).2 c
    exact f.map_smul c v⟩ s
  rw [show f = a from LinearMap.ext_on hs ha]
  exact (mem_adjoin_range ρ).1 a.2

variable (ρ) in
theorem character_eq_add (W : Submodule k V) (h : ∀ g, W ≤ W.comap (ρ g)) (g : M) :
    ρ.character g = (ρ.subrepresentation W h).character g + (ρ.quotient W h).character g := by
  obtain ⟨s, hs⟩ := W.mkQ.exists_rightInverse_of_surjective W.range_mkQ
  have hs' (x) : W.mkQ (s x) = x := LinearMap.congr_fun hs x
  let p : V →ₗ[k] W := (LinearMap.id - s ∘ₗ W.mkQ).codRestrict W fun v => (Submodule.Quotient.eq W).1 (hs' _).symm
  have hp (v) : (p v : V) = v - s (W.mkQ v) := rfl
  have e : ρ g = (ρ g ∘ₗ W.subtype) ∘ₗ p + (ρ g ∘ₗ s) ∘ₗ W.mkQ := by ext v; simp [hp]
  rw [Representation.character, e, map_add, LinearMap.trace_comp_comm' p, LinearMap.trace_comp_comm' W.mkQ]
  congr 1 <;> refine congrArg _ (LinearMap.ext fun v => ?_)
  · refine Subtype.ext ((hp (ρ g v)).trans ?_)
    rw [show W.mkQ (ρ g v) = 0 from (Submodule.Quotient.mk_eq_zero W).2 (h g v.2), map_zero, sub_zero]; rfl
  · exact congrArg (ρ.quotient W h g) (hs' v)

theorem exists_finset_determines {X : Type} (E : Submodule k (X → k)) [FiniteDimensional k E] :
    ∃ s : Finset X, ∀ f ∈ E, (∀ x ∈ s, f x = 0) → f = 0 := by
  classical
  let Z (s : Finset X) : Submodule k E := ⨅ x ∈ s, LinearMap.ker (LinearMap.proj x ∘ₗ E.subtype)
  have mem (s) (f : E) : f ∈ Z s ↔ ∀ x ∈ s, f.1 x = 0 := by simp [Z]
  obtain ⟨s, -, least⟩ := exists_minimalFor_of_wellFoundedLT (fun _ => True) Z ⟨∅, trivial⟩
  refine ⟨s, fun f hf zero => funext fun x => ?_⟩
  exact (mem _ _).1 (least (j := insert x s) trivial (biInf_mono fun _ => Finset.mem_insert_of_mem)
    ((mem s ⟨f, hf⟩).2 zero)) x (Finset.mem_insert_self ..)

end FontaineMazurTheory.Character.Linear
