import Gln.Results.Clauses.AbelianVarieties.Statements.GaloisSteps

set_option autoImplicit false

noncomputable section
namespace MainClauses.AbelianCuspForms
open Matrix
open scoped Classical

namespace SemisimplicityBaseChange

theorem isSemisimpleModule_iff_trace {k V : Type} [Field k] [CharZero k] [AddCommGroup V] [Module k V] [FiniteDimensional k V]
    (S : Subalgebra k (Module.End k V)) :
    IsSemisimpleModule S V ↔ ∀ a ∈ S, (∀ b ∈ S, LinearMap.trace k V (b * a) = 0) → a = 0 := by
  have : IsArtinianRing S := IsArtinianRing.of_finite k S
  constructor
  · intro hV a ha h
    have : IsSemisimpleRing S := by
      rw [IsArtinianRing.isSemisimpleRing_iff_jacobson, eq_bot_iff]
      intro x hx
      have hx' := Module.mem_annihilator.1 (IsSemisimpleModule.jacobson_le_annihilator (R := S) (M := V) hx)
      exact Subtype.ext (LinearMap.ext fun v => hx' v)
    obtain ⟨e, he, hI⟩ := IsSemisimpleRing.ideal_eq_span_idempotent (Ideal.span {(⟨a, ha⟩ : S)})
    have h1 : e ∈ Ideal.span {(⟨a, ha⟩ : S)} := hI ▸ Ideal.subset_span rfl
    have h2 : (⟨a, ha⟩ : S) ∈ Ideal.span {e} := hI ▸ Ideal.subset_span rfl
    obtain ⟨c, hc⟩ := Ideal.mem_span_singleton'.1 h1
    obtain ⟨d, hd⟩ := Ideal.mem_span_singleton'.1 h2
    have he' : IsIdempotentElem (e : Module.End k V) := congrArg Subtype.val he.eq
    have h0 : (e : Module.End k V) = 0 := by
      apply LinearMap.IsIdempotentElem.eq_zero_of_trace_eq_zero he'
      rw [← hc]
      exact h c c.2
    have h3 : (d : Module.End k V) * e = a := congrArg Subtype.val hd
    rw [← h3, h0, mul_zero]
  · intro h
    have : IsSemisimpleRing S := by
      rw [IsArtinianRing.isSemisimpleRing_iff_jacobson, eq_bot_iff]
      intro x hx
      refine Subtype.ext (h x x.2 fun b hb => ?_)
      obtain ⟨N, hN⟩ := IsArtinianRing.isNilpotent_jacobson_bot (R := S)
      rw [Ideal.jacobson_bot] at hN
      have h1 : ((⟨b, hb⟩ : S) * x) ^ N ∈ Ring.jacobson S ^ N := Ideal.pow_mem_pow (Ideal.mul_mem_left _ _ hx) N
      rw [hN] at h1
      have h2 : ((⟨b, hb⟩ : S) * x) ^ N = 0 := h1
      have h3 : IsNilpotent (b * (x : Module.End k V)) := ⟨N, congrArg Subtype.val h2⟩
      exact (LinearMap.isNilpotent_trace_of_isNilpotent h3).eq_zero
    infer_instance

section
variable {G k : Type} [Group G] [Field k] {n : ℕ} (r : G →* GL (Fin n) k)

theorem toRep_apply (g : G) (x : Fin n → k) : toRep r g x = (r g).val *ᵥ x := rfl

theorem toRep_eq (g : G) : toRep r g = Matrix.toLin' (r g).val := rfl

def alg : Subalgebra k (Module.End k (Fin n → k)) := Algebra.adjoin k (Set.range (toRep r))

theorem mem_alg (a : Module.End k (Fin n → k)) : a ∈ alg r ↔ a ∈ Submodule.span k (Set.range (toRep r)) := by
  rw [← Subalgebra.mem_toSubmodule, alg, Algebra.adjoin_eq_span, ← MonoidHom.coe_mrange, Submonoid.closure_eq]

theorem stable_alg {V : Submodule k (Fin n → k)} (hV : Stable r V) {a : Module.End k (Fin n → k)} (ha : a ∈ alg r) {x : Fin n → k} (hx : x ∈ V) :
    a x ∈ V := by
  rw [mem_alg] at ha
  induction ha using Submodule.span_induction with
  | mem a ha => obtain ⟨g, rfl⟩ := ha; exact hV g x hx
  | zero => exact V.zero_mem
  | add a b _ _ ha hb => exact V.add_mem ha hb
  | smul c a _ ha => exact V.smul_mem c ha

theorem semisimple_iff_module : Semisimple r ↔ IsSemisimpleModule (alg r) (Fin n → k) := by
  have key (V : Submodule (alg r) (Fin n → k)) : Stable r (V.restrictScalars k) := fun g x hx =>
    V.smul_mem ⟨toRep r g, Algebra.subset_adjoin ⟨g, rfl⟩⟩ hx
  let lift (V : Submodule k (Fin n → k)) (hV : Stable r V) : Submodule (alg r) (Fin n → k) :=
    { V.toAddSubmonoid with smul_mem' := fun a x hx => stable_alg r hV a.2 hx }
  have hl (V hV) : (lift V hV).restrictScalars k = V := rfl
  constructor
  · intro h
    refine (isSemisimpleModule_iff _ _).2 ⟨fun V => ?_⟩
    obtain ⟨W, hW, hc⟩ := h _ (key V)
    exact ⟨lift W hW, (Submodule.isCompl_restrictScalars_iff k).1 hc⟩
  · intro h V hV
    obtain ⟨W, hW⟩ := h.toComplementedLattice.exists_isCompl (lift V hV)
    exact ⟨_, key W, (Submodule.isCompl_restrictScalars_iff k).2 hW⟩

theorem semisimple_iff_representation : Semisimple r ↔ (toRep r).IsSemisimpleRepresentation := by
  have key (V W : Subrepresentation (toRep r)) : IsCompl V W ↔ IsCompl V.toSubmodule W.toSubmodule := by
    simp only [isCompl_iff, disjoint_iff, codisjoint_iff, ← Subrepresentation.toSubmodule_injective.eq_iff]
    rfl
  constructor
  · intro h
    refine ⟨fun V => ?_⟩
    obtain ⟨W, hW, hc⟩ := h V.toSubmodule fun g x hx => V.apply_mem_toSubmodule g hx
    exact ⟨⟨W, fun g x hx => hW g x hx⟩, (key _ _).2 hc⟩
  · intro h V hV
    obtain ⟨W, hW⟩ := h.exists_isCompl ⟨V, fun g x hx => hV g x hx⟩
    exact ⟨W.toSubmodule, fun g x hx => W.apply_mem_toSubmodule g hx, (key _ _).1 hW⟩
end

def Nondegenerate {G k : Type} [Field k] {n : ℕ} (r : G → GL (Fin n) k) : Prop :=
  ∀ a ∈ Submodule.span k (Set.range fun g => (r g).val), (∀ g, ((r g).val * a).trace = 0) → a = 0

theorem semisimple_iff_nondegenerate {G k : Type} [Group G] [Field k] [CharZero k] {n : ℕ} (r : G →* GL (Fin n) k) :
    Semisimple r ↔ Nondegenerate r := by
  have hm (a : Matrix (Fin n) (Fin n) k) : Matrix.toLin' a ∈ alg r ↔ a ∈ Submodule.span k (Set.range fun g => (r g).val) := by
    have : Set.range (toRep r) = (Matrix.toLin' : Matrix (Fin n) (Fin n) k ≃ₗ[k] _).toLinearMap '' Set.range fun g => (r g).val := by
      rw [← Set.range_comp]; rfl
    rw [mem_alg, this, ← Submodule.map_span, Submodule.mem_map_equiv, LinearEquiv.symm_apply_apply]
  have ht (g : G) (a : Matrix (Fin n) (Fin n) k) : LinearMap.trace k _ (toRep r g * Matrix.toLin' a) = ((r g).val * a).trace := by
    rw [toRep_eq, Module.End.mul_eq_comp, ← Matrix.toLin'_mul, Matrix.trace_toLin'_eq]
  rw [semisimple_iff_module, isSemisimpleModule_iff_trace]
  constructor
  · intro h a ha h0
    refine (Matrix.toLin' : Matrix (Fin n) (Fin n) k ≃ₗ[k] _).map_eq_zero_iff.1 (h _ ((hm a).2 ha) fun b hb => ?_)
    rw [mem_alg] at hb
    induction hb using Submodule.span_induction with
    | mem b hb => obtain ⟨g, rfl⟩ := hb; rw [ht, h0]
    | zero => simp
    | add b c _ _ hb hc => rw [add_mul, map_add, hb, hc, add_zero]
    | smul c b _ hb => rw [smul_mul_assoc, map_smul, hb, smul_zero]
  · intro h a ha h0
    obtain ⟨a, rfl⟩ := (Matrix.toLin' : Matrix (Fin n) (Fin n) k ≃ₗ[k] _).surjective a
    rw [h a ((hm a).1 ha) fun g => by rw [← ht]; exact h0 _ (Algebra.subset_adjoin ⟨g, rfl⟩), map_zero]

section
variable {G k k' : Type} [Field k] [Field k'] [Algebra k k'] {n m p : ℕ}

theorem coordinate_mul_left (l : k' →ₗ[k] k) (A : Matrix (Fin m) (Fin n) k) (u : Matrix (Fin n) (Fin p) k') :
    (A.map (algebraMap k k') * u).map l = A * u.map l := by
  ext i j
  simp only [Matrix.map_apply, Matrix.mul_apply, map_sum, ← Algebra.smul_def, map_smul, smul_eq_mul]

theorem coordinate_mul_right (l : k' →ₗ[k] k) (u : Matrix (Fin m) (Fin n) k') (A : Matrix (Fin n) (Fin p) k) :
    (u * A.map (algebraMap k k')).map l = u.map l * A := by
  ext i j
  simp only [Matrix.map_apply, Matrix.mul_apply, map_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [mul_comm, ← Algebra.smul_def, map_smul, smul_eq_mul, mul_comm]

theorem nondegenerate_along (r : G → GL (Fin n) k) : Nondegenerate r ↔ Nondegenerate (along (algebraMap k k') r) := by
  have hv (g : G) : (along (algebraMap k k') r g).val = (r g).val.map (algebraMap k k') := rfl
  constructor
  · intro h a ha h0
    have hs : ∀ l : k' →ₗ[k] k, a.map l ∈ Submodule.span k (Set.range fun g => (r g).val) := by
      clear h0
      induction ha using Submodule.span_induction with
      | mem a ha =>
        obtain ⟨g, rfl⟩ := ha
        intro l
        have : Matrix.map (along (algebraMap k k') r g).val l = l 1 • (r g).val := by
          ext i j
          rw [hv, Matrix.map_apply, Matrix.map_apply, Algebra.algebraMap_eq_smul_one, map_smul, Matrix.smul_apply, smul_eq_mul, smul_eq_mul, mul_comm]
        exact this ▸ Submodule.smul_mem _ _ (Submodule.subset_span ⟨g, rfl⟩)
      | zero => intro l; rw [Matrix.map_zero _ (map_zero l)]; exact Submodule.zero_mem _
      | add a b _ _ ha hb => intro l; rw [Matrix.map_add _ (map_add l)]; exact Submodule.add_mem _ (ha l) (hb l)
      | smul c a _ ha => intro l; exact ha (l ∘ₗ LinearMap.mulLeft k c)
    have hz (l : k' →ₗ[k] k) : a.map l = 0 := h _ (hs l) fun g => by
      have := congrArg l (h0 g)
      rw [hv, map_zero] at this
      rw [← coordinate_mul_left, ← this]
      simp only [Matrix.trace, Matrix.diag, Matrix.map_apply, map_sum]
    ext i j
    exact (Module.forall_dual_apply_eq_zero_iff k _).1 fun l => congrFun (congrFun (hz l) i) j
  · intro h a ha h0
    have hs : a.map (algebraMap k k') ∈ Submodule.span k' (Set.range fun g => (along (algebraMap k k') r g).val) := by
      clear h0
      induction ha using Submodule.span_induction with
      | mem a ha => obtain ⟨g, rfl⟩ := ha; exact Submodule.subset_span ⟨g, rfl⟩
      | zero => rw [Matrix.map_zero _ (map_zero _)]; exact Submodule.zero_mem _
      | add a b _ _ ha hb => rw [Matrix.map_add _ (map_add _)]; exact Submodule.add_mem _ ha hb
      | smul c a _ ha =>
        have : (c • a).map (algebraMap k k') = algebraMap k k' c • a.map (algebraMap k k') := by
          ext i j; simp
        exact this ▸ Submodule.smul_mem _ _ ha
    have hz := h _ hs fun g => by
      rw [hv, ← Matrix.map_mul, ← AddMonoidHom.map_trace, h0, map_zero]
    ext i j
    exact (map_eq_zero (algebraMap k k')).1 (congrFun (congrFun hz i) j)

theorem mem_span_coordinates (u : Matrix (Fin m) (Fin n) k') :
    u ∈ Submodule.span k' (Set.range fun l : k' →ₗ[k] k => (u.map l).map (algebraMap k k')) := by
  let b := Module.Basis.ofVectorSpace k k'
  let s := Finset.univ.biUnion fun q : Fin m × Fin n => (b.repr (u q.1 q.2)).support
  have hu : u = ∑ t ∈ s, b t • (u.map (b.coord t)).map (algebraMap k k') := by
    ext i j
    have hs : (b.repr (u i j)).support ⊆ s := Finset.subset_biUnion_of_mem (fun q : Fin m × Fin n => (b.repr (u q.1 q.2)).support) (Finset.mem_univ (i, j))
    conv_lhs => rw [← b.linearCombination_repr (u i j), Finsupp.linearCombination_apply, Finsupp.sum_of_support_subset _ hs _ (by simp)]
    rw [Matrix.sum_apply]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [Matrix.smul_apply, Matrix.map_apply, Matrix.map_apply, smul_eq_mul, mul_comm, ← Algebra.smul_def, Module.Basis.coord_apply]
  have hm : ∑ t ∈ s, b t • (u.map (b.coord t)).map (algebraMap k k') ∈
      Submodule.span k' (Set.range fun l : k' →ₗ[k] k => (u.map l).map (algebraMap k k')) :=
    Submodule.sum_mem _ fun t _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨b.coord t, rfl⟩)
  rwa [← hu] at hm
end

end SemisimplicityBaseChange
open SemisimplicityBaseChange

theorem extend_semisimple : St_extend_semisimple := by
  intro G k k' _ _ _ _ f n r
  refine ⟨?_, semisimple_iff_representation r⟩
  let _ := f.toAlgebra
  have : CharZero k' := charZero_of_injective_ringHom f.injective
  exact (semisimple_iff_nondegenerate r).trans <| (nondegenerate_along (k' := k') r).trans
    (semisimple_iff_nondegenerate ((Matrix.GeneralLinearGroup.map f).comp r)).symm

theorem commutant_extend : St_commutant_extend := by
  intro G k k' _ _ f n m r s u hu
  let _ := f.toAlgebra
  refine Submodule.span_mono ?_ (mem_span_coordinates (k := k) u)
  rintro _ ⟨l, rfl⟩
  refine ⟨u.map l, fun g => ?_, rfl⟩
  rw [← coordinate_mul_left, ← coordinate_mul_right]
  exact congrArg (·.map l) (hu g)

end MainClauses.AbelianCuspForms
