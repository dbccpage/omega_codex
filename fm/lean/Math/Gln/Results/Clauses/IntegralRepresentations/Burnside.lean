import Gln.Results.Clauses.IntegralRepresentations.IntermediateStatements

set_option autoImplicit false

noncomputable section
namespace MainClauses.IntegralRep
open Matrix

namespace BurnsideCharacterIndependence

section Density
variable {k A I : Type} [Field k] [IsAlgClosed k] [Ring A] [Algebra k A] [Fintype I] {V : I → Type} [∀ i, AddCommGroup (V i)]
  [∀ i, Module k (V i)] [∀ i, FiniteDimensional k (V i)]

theorem density [∀ i, Module A (V i)] [∀ i, IsScalarTower k A (V i)] [∀ i, IsSimpleModule A (V i)]
    (h : ∀ i j, (V i ≃ₗ[A] V j) → i = j) (f : ∀ i, Module.End k (V i)) : ∃ a : A, ∀ i x, a • x = f i x := by
  classical
  have schur (φ : Module.End A (∀ i, V i)) (i : I) : ∃ c : k, ∀ x, φ x i = c • x i := by
    let ψ (j : I) : V j →ₗ[A] V i := LinearMap.proj i ∘ₗ φ ∘ₗ LinearMap.single A V j
    obtain ⟨c, hc⟩ := (IsSimpleModule.algebraMap_end_bijective_of_isAlgClosed k).2 (ψ i)
    refine ⟨c, fun x => ?_⟩
    have hx : φ x i = ∑ j, ψ j (x j) := by
      conv_lhs => rw [← Finset.univ_sum_single x, map_sum, Finset.sum_apply]
      rfl
    rw [hx, Fintype.sum_eq_single i, ← hc, Module.algebraMap_end_apply]
    intro j hj
    rw [(ψ j).bijective_or_eq_zero.resolve_left fun hb => hj (h j i (.ofBijective _ hb)), LinearMap.zero_apply]
  have : Module.Finite (Module.End A (∀ i, V i)) (∀ i, V i) := .of_restrictScalars_finite k _ _
  obtain ⟨a, ha⟩ := Module.Finite.toModuleEnd_moduleEnd_surjective (R := A) (M := ∀ i, V i)
    { toFun x i := f i (x i)
      map_add' x y := by ext; simp
      map_smul' φ x := by
        ext i
        obtain ⟨c, hc⟩ := schur φ i
        simp [hc] }
  exact ⟨a, fun i x => by simpa using congr($ha (Pi.single i x) i)⟩

theorem density_algHom [∀ i, Nontrivial (V i)] (r : ∀ i, A →ₐ[k] Module.End k (V i))
    (hr : ∀ i (W : Submodule k (V i)), (∀ a, ∀ x ∈ W, r i a x ∈ W) → W = ⊥ ∨ W = ⊤)
    (h : ∀ i j (e : V i ≃ₗ[k] V j), (∀ a x, e (r i a x) = r j a (e x)) → i = j) (f : ∀ i, Module.End k (V i)) :
    ∃ a : A, ∀ i, r i a = f i := by
  let _ (i : I) : Module A (V i) := Module.compHom _ (r i).toRingHom
  have (i : I) : IsScalarTower k A (V i) := ⟨fun c a x => show r i (c • a) x = c • r i a x by simp⟩
  have (i : I) : IsSimpleModule A (V i) := (isSimpleModule_iff _ _).2
    ⟨fun W => by simpa using hr i (W.restrictScalars k) fun a x hx => W.smul_mem a hx⟩
  obtain ⟨a, ha⟩ := density (A := A) (fun i j e => h i j (e.restrictScalars k) e.map_smul) f
  exact ⟨a, fun i => LinearMap.ext (ha i)⟩

end Density

variable {G k : Type} [Field k] {n m : ℕ}

theorem irred_of_span {ρ : G → Mat n k} (hn : 0 < n) (h : Submodule.span k (Set.range ρ) = ⊤) : Irred ρ := by
  refine ⟨hn, fun V hV => or_iff_not_imp_left.2 fun h0 => eq_top_iff.2 fun y _ => ?_⟩
  obtain ⟨x, hx, hx0⟩ := V.ne_bot_iff.1 h0
  obtain ⟨i, hi⟩ : ∃ i, x i ≠ 0 := Function.ne_iff.1 hx0
  have key (B : Mat n k) (hB : B ∈ Submodule.span k (Set.range ρ)) : B *ᵥ x ∈ V := by
    induction hB using Submodule.span_induction with
    | mem B hB => obtain ⟨g, rfl⟩ := hB; exact hV g x hx
    | zero => simp
    | add B C _ _ hB hC => rw [add_mulVec]; exact V.add_mem hB hC
    | smul c B _ hB => rw [smul_mulVec]; exact V.smul_mem c hB
  simpa [vecMulVec_mulVec, hi] using key (vecMulVec y (Pi.single i (x i)⁻¹)) (h ▸ Submodule.mem_top)

theorem iso_symm {ρ : G → Mat n k} {ρ' : G → Mat m k} (h : Iso ρ ρ') : Iso ρ' ρ := by
  obtain ⟨e, he⟩ := h
  exact ⟨e.symm, fun g x => e.injective (by simp [he])⟩

theorem trace_eq_of_iso {ρ : G → Mat n k} {ρ' : G → Mat m k} (h : Iso ρ ρ') (g : G) : (ρ g).trace = (ρ' g).trace := by
  obtain ⟨e, he⟩ := h
  have : e.conj (toLin' (ρ g)) = toLin' (ρ' g) := LinearMap.ext fun x => by simp [he]
  rw [← trace_toLin'_eq, ← LinearMap.trace_conj' _ e, this, trace_toLin'_eq]

variable [Group G] [IsAlgClosed k]

theorem frobenius_schur {I : Type} [Fintype I] {d : I → ℕ} (T : ∀ i, G →* Mat (d i) k) (hT : ∀ i, Irred (T i))
    (h : ∀ i j, Iso (T i) (T j) → i = j) (B : ∀ i, Mat (d i) k) : ∃ (s : Finset G) (a : G → k), ∀ i, ∑ g ∈ s, a g • T i g = B i := by
  have (i : I) : NeZero (d i) := ⟨(hT i).1.ne'⟩
  let r (i : I) : MonoidAlgebra k G →ₐ[k] Module.End k (Fin (d i) → k) :=
    toLinAlgEquiv'.toAlgHom.comp (MonoidAlgebra.lift k _ G (T i))
  have hr (i g x) : r i (.of k G g) x = T i g *ᵥ x := by simp [r]
  obtain ⟨a, ha⟩ := density_algHom r (fun i W hW => (hT i).2 W fun g x hx => hr i g x ▸ hW _ x hx)
    (fun i j e he => h i j ⟨e, fun g x => by rw [← hr, he, hr]⟩) fun i => toLinAlgEquiv' (B i)
  exact ⟨a.coeff.support, a.coeff, fun i => (MonoidAlgebra.lift_apply (T i) a).symm.trans (toLinAlgEquiv'.injective (ha i))⟩

end BurnsideCharacterIndependence

open BurnsideCharacterIndependence

theorem burnside : St_burnside := by
  intro G k _ _ _ n ρ hρ
  refine eq_top_iff.2 fun B _ => ?_
  obtain ⟨s, a, h⟩ := frobenius_schur (fun _ : Unit => ρ) (fun _ => hρ) (fun _ _ _ => rfl) fun _ => B
  rw [← h ()]
  exact Submodule.sum_mem _ fun g _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨g, rfl⟩)

theorem irred_map : St_irred_map := by
  intro G k k' _ _ _ _ φ n ρ hρ
  have key (B : Mat n k) (hB : B ∈ Submodule.span k (Set.range ρ)) :
      B.map φ ∈ Submodule.span k' (Set.range fun g => (ρ g).map φ) := by
    induction hB using Submodule.span_induction with
    | mem B hB => obtain ⟨g, rfl⟩ := hB; exact Submodule.subset_span ⟨g, rfl⟩
    | zero => simp
    | add B C _ _ hB hC => rw [Matrix.map_add _ φ.map_add]; exact add_mem hB hC
    | smul c B _ hB => rw [Matrix.map_smul' _ _ _ φ.map_mul]; exact Submodule.smul_mem _ _ hB
  refine irred_of_span hρ.1 (eq_top_iff.2 fun B _ => ?_)
  rw [matrix_eq_sum_single B]
  refine sum_mem fun i _ => sum_mem fun j _ => ?_
  simpa using Submodule.smul_mem _ (B i j) (key (single i j 1) (burnside G k n ρ hρ ▸ Submodule.mem_top))

theorem independent : St_independent := by
  classical
  intro G k I _ _ _ _ _ d T hT h
  refine Fintype.linearIndependent_iff.2 fun c hc i => ?_
  obtain ⟨s, a, ha⟩ := frobenius_schur T hT h fun j => if j = i then 1 else 0
  have hg (g : G) : ∑ j, c j * (T j g).trace = 0 := by simpa using congrFun hc g
  have : ∑ j, c j * (∑ g ∈ s, a g • T j g).trace = 0 := by
    simp only [trace_sum, trace_smul, smul_eq_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    simp only [mul_left_comm _ (a _), ← Finset.mul_sum, hg, mul_zero, Finset.sum_const_zero]
  simpa [ha, apply_ite Matrix.trace, (hT i).1.ne'] using this

namespace BurnsideCharacterIndependence
variable {G k : Type} [Group G] [Field k] [IsAlgClosed k] [CharZero k]

theorem iso_of_trace_eq {n m : ℕ} {ρ : G →* Mat n k} {ρ' : G →* Mat m k} (hρ : Irred ρ) (hρ' : Irred ρ')
    (h : ∀ g, (ρ g).trace = (ρ' g).trace) : Iso ρ ρ' := by
  obtain rfl : n = m := by simpa using h 1
  by_contra hn
  have hn' : ¬ Iso ρ' ρ := mt iso_symm hn
  have := independent G k Bool (fun _ => n) (fun b => cond b ρ' ρ) (by simp [hρ, hρ']) (by simp [hn, hn'])
  exact Bool.false_ne_true (this.injective (funext h))

variable (G k) in
def characters : Set (G → k) := {χ | ∃ (n : ℕ) (ρ : G →* Mat n k), Irred ρ ∧ ∀ g, (ρ g).trace = χ g}

theorem linearIndependent_characters : LinearIndependent k (Subtype.val : characters G k → G → k) := by
  choose d T hT hχ using fun χ : characters G k => χ.2
  refine linearIndependent_iff_finset_linearIndependent.2 fun s => ?_
  have := independent G k s (fun i => d i) (fun i => T i) (fun i => hT i) fun i j h => by
    ext g
    rw [← hχ, ← hχ, trace_eq_of_iso h]
  simp only [hχ] at this
  exact this

end BurnsideCharacterIndependence

theorem split_unique : St_split_unique := by
  classical
  intro G k I J _ _ _ _ _ _ d d' T T' hT hT' h
  let f (i : I) : characters G k := ⟨fun g => (T i g).trace, _, T i, hT i, fun _ => rfl⟩
  let f' (j : J) : characters G k := ⟨fun g => (T' j g).trace, _, T' j, hT' j, fun _ => rfl⟩
  have hs : ∑ i, Finsupp.single (f i) (1 : k) = ∑ j, Finsupp.single (f' j) 1 := by
    apply linearIndependent_characters.finsuppLinearCombination_injective
    ext g
    simpa [f, f'] using h g
  have e (χ : characters G k) : {i // f i = χ} ≃ {j // f' j = χ} :=
    Fintype.equivOfCardEq (by simpa [Fintype.card_subtype, Finsupp.single_apply] using congr($hs χ))
  exact ⟨.ofFiberEquiv e, fun i => iso_of_trace_eq (hT i) (hT' _) fun g => congr($(Equiv.ofFiberEquiv_map e i).1 g).symm⟩

end MainClauses.IntegralRep
