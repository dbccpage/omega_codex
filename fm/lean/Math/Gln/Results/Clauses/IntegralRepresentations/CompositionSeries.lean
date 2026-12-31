import Gln.Results.Clauses.IntegralRepresentations.IntermediateStatements

set_option autoImplicit false

noncomputable section
namespace MainClauses.IntegralRep
open Matrix
open scoped Classical

namespace MatrixCompositionSeries
variable {G k : Type} [Group G] [Field k] {n : ℕ}

theorem exists_coordinates {W V : Submodule k (Fin n → k)} (h : W ≤ V) :
    ∃ (d : ℕ) (P : Matrix (Fin d) (Fin n) k) (Q : Matrix (Fin n) (Fin d) k),
      (∀ y, P *ᵥ (Q *ᵥ y) = y) ∧ (∀ y, Q *ᵥ y ∈ V) ∧ ∀ x, x ∈ W ↔ x ∈ V ∧ P *ᵥ x = 0 := by
  let e := (Module.finBasis k (V ⧸ W.comap V.subtype)).equivFun
  let f := e.toLinearMap ∘ₗ (W.comap V.subtype).mkQ
  obtain ⟨s, hs⟩ := f.exists_rightInverse_of_surjective
    (LinearMap.range_eq_top.2 (e.surjective.comp (Submodule.mkQ_surjective _)))
  obtain ⟨p, hp⟩ := f.exists_extend
  have hpf (x : V) : p x = f x := LinearMap.congr_fun hp x
  have hker (x) (hx : x ∈ V) : p x = 0 ↔ x ∈ W := by
    rw [hpf ⟨x, hx⟩]
    exact e.map_eq_zero_iff.trans (Submodule.Quotient.mk_eq_zero _)
  refine ⟨_, LinearMap.toMatrix' p, LinearMap.toMatrix' (V.subtype ∘ₗ s), ?_⟩
  simp only [LinearMap.toMatrix'_mulVec]
  exact ⟨fun y => (hpf (s y)).trans (LinearMap.congr_fun hs y), fun y => (s y).2,
    fun x => ⟨fun hx => ⟨h hx, (hker x (h hx)).2 hx⟩, fun hx => (hker x hx.1).1 hx.2⟩⟩

theorem exists_factor (ρ : G →* Mat n k) {W V : {V // Stable ρ V}} (h : W ⋖ V) :
    ∃ (d : ℕ) (U : G →* Mat d k) (P : Matrix (Fin d) (Fin n) k) (Q : Matrix (Fin n) (Fin d) k),
      Irred U ∧ (∀ g, U g = P * ρ g * Q) ∧ Stable ρ V.1 ∧ V.1.map P.mulVecLin = ⊤ ∧
      (∀ g, ∀ x ∈ V.1, P *ᵥ (ρ g *ᵥ x) = U g *ᵥ (P *ᵥ x)) ∧ V.1 ⊓ LinearMap.ker P.mulVecLin = W.1 := by
  obtain ⟨d, P, Q, hPQ, hQ, hW⟩ := exists_coordinates (show W.1 ≤ V.1 from h.le)
  have comm (g x) (hx : x ∈ V.1) : P *ᵥ (ρ g *ᵥ x) = P *ᵥ (ρ g *ᵥ (Q *ᵥ (P *ᵥ x))) := by
    have hd : x - Q *ᵥ (P *ᵥ x) ∈ W.1 := (hW _).2 ⟨sub_mem hx (hQ _), by rw [mulVec_sub, hPQ, sub_self]⟩
    simpa only [mulVec_sub, sub_eq_zero] using ((hW _).1 (W.2 g _ hd)).2
  let U : G →* Mat d k :=
    { toFun g := P * ρ g * Q
      map_one' := mulVec_injective <| funext fun y => by simp only [map_one, ← mulVec_mulVec, one_mulVec, hPQ]
      map_mul' g g' := mulVec_injective <| funext fun y => by
        simpa only [map_mul, ← mulVec_mulVec] using comm g _ (V.2 g' _ (hQ y)) }
  have hU (g x) (hx : x ∈ V.1) : P *ᵥ (ρ g *ᵥ x) = U g *ᵥ (P *ᵥ x) := by
    change _ = (P * ρ g * Q) *ᵥ _
    simpa only [← mulVec_mulVec] using comm g x hx
  refine ⟨d, U, P, Q, ⟨Nat.pos_of_ne_zero ?_, fun X hX => ?_⟩, fun _ => rfl, V.2,
    eq_top_iff.2 fun y _ => ⟨_, hQ y, hPQ y⟩, hU, Submodule.ext fun x => (hW x).symm⟩
  · rintro rfl
    exact h.lt.not_ge fun x hx => (hW x).2 ⟨hx, Subsingleton.elim _ _⟩
  · let Y : {V // Stable ρ V} := ⟨V.1 ⊓ X.comap P.mulVecLin, fun g x hx =>
      ⟨V.2 g x hx.1, show P *ᵥ _ ∈ X from hU g x hx.1 ▸ hX g _ hx.2⟩⟩
    have hY (y) : Q *ᵥ y ∈ Y.1 ↔ y ∈ X := by
      change _ ∈ V.1 ∧ P *ᵥ _ ∈ X ↔ _
      simp only [hQ, hPQ, true_and]
    have hWY : W ≤ Y := fun x hx => ⟨((hW x).1 hx).1, show P *ᵥ x ∈ X from ((hW x).1 hx).2 ▸ X.zero_mem⟩
    rcases h.eq_or_eq hWY (fun x hx => hx.1) with e | e <;> rw [e] at hY
    · exact .inl (eq_bot_iff.2 fun y hy => (hPQ y).symm.trans ((hW _).1 ((hY y).2 hy)).2)
    · exact .inr (eq_top_iff.2 fun y _ => (hY y).1 (hQ y))

section Induction
variable {A : Type} [Semiring A] {H : Subgroup G} (R : H →* A)

def extendZero (g : G) : A := if h : g ∈ H then R ⟨g, h⟩ else 0

theorem extendZero_mul (g : G) {h : G} (hh : h ∈ H) : extendZero R (g * h) = extendZero R g * extendZero R h := by
  by_cases hg : g ∈ H <;> simp [extendZero, H.mul_mem_cancel_right hh, hg, hh, ← map_mul]

theorem continuous_extendZero [TopologicalSpace G] [IsTopologicalGroup G] [TopologicalSpace A] (hH : IsOpen (H : Set G))
    (hR : Continuous R) : Continuous (extendZero R) := by
  have inside : ContinuousOn (extendZero R) H :=
    continuousOn_iff_continuous_domRestrict.2 (hR.congr fun h => by simp [extendZero])
  have outside : ContinuousOn (extendZero R) (H : Set G)ᶜ := continuousOn_const.congr fun g hg => dite_eq_right hg
  simpa using inside.union_of_isOpen outside hH (H.isClosed_of_isOpen hH).isOpen_compl

def blocks (g : G) : Matrix (G ⧸ H) (G ⧸ H) A := of fun x y => extendZero R (x.out⁻¹ * g * y.out)

theorem out_mem_iff (g : G) (x y : G ⧸ H) : x.out⁻¹ * g * y.out ∈ H ↔ x = g • y := by
  rw [mul_assoc, ← QuotientGroup.eq, QuotientGroup.out_eq', ← smul_eq_mul, MulAction.Quotient.coe_smul_out]

theorem blocks_of_ne {g : G} {x y : G ⧸ H} (h : x ≠ g • y) : blocks R g x y = 0 := dite_eq_right (mt (out_mem_iff g x y).1 h)

theorem blocks_eq_one {g : G} (hg : ∀ x : G, ∃ h : x⁻¹ * g * x ∈ H, R ⟨_, h⟩ = 1) : blocks R g = 1 := by
  ext x y
  obtain ⟨h, h1⟩ := hg y.out
  obtain rfl | hxy := eq_or_ne x y
  · simp [blocks, extendZero, h, h1]
  · rw [one_apply_ne hxy, blocks_of_ne R (hxy.trans_eq ((out_mem_iff g y y).1 h))]

def blocksHom [Fintype (G ⧸ H)] : G →* Matrix (G ⧸ H) (G ⧸ H) A where
  toFun := blocks R
  map_one' := blocks_eq_one R fun x => ⟨by simp, (congrArg R (Subtype.ext (by simp))).trans R.map_one⟩
  map_mul' g g' := by
    ext x z
    rw [Matrix.mul_apply, Fintype.sum_eq_single (g' • z) fun y hy => by rw [blocks_of_ne R hy, mul_zero]]
    simp only [blocks, of_apply]
    rw [← extendZero_mul R _ ((out_mem_iff g' _ z).2 rfl)]
    congr 1
    group

end Induction
end MatrixCompositionSeries

open MatrixCompositionSeries

theorem series : St_series := by
  intro G k _ _ n ρ
  obtain ⟨V, first, r, last, cover⟩ := exists_covBy_seq_of_wellFoundedLT_wellFoundedGT_of_le (α := {V // Stable ρ V})
    (x := ⟨⊥, by simp [Stable]⟩) (y := ⟨⊤, by simp [Stable]⟩) (Subtype.mk_le_mk.2 le_top)
  choose d U P Q h using fun i : Fin r => exists_factor ρ (cover i i.2)
  exact ⟨r, fun i => (V i).1, d, U, P, Q, congrArg Subtype.val first, congrArg Subtype.val last, h⟩

theorem induce : St_induce := by
  intro G _ _ _ H _ ℓ r _ R hH
  have := Fintype.ofFinite (G ⧸ H)
  let e := Fintype.equivFin ((G ⧸ H) × Fin r)
  let φ := (compRingEquiv (G ⧸ H) (Fin r) ℚ_[ℓ]).trans (reindexAlgEquiv ℚ_[ℓ] ℚ_[ℓ] e).toRingEquiv
  refine ⟨_, ⟨φ.toMonoidHom.comp (blocksHom R.toMonoidHom), continuous_matrix fun i j => ?_⟩, fun g => ?_, fun g hg => ?_⟩
  · exact ((continuous_extendZero R.toMonoidHom hH R.continuous).comp
      (f := fun g => (e.symm i).1.out⁻¹ * g * (e.symm j).1.out) (by fun_prop)).matrix_elem (e.symm i).2 (e.symm j).2
  · refine (e.symm.sum_comp fun p => blocks R.toMonoidHom g p.1 p.1 p.2 p.2).trans ?_
    rw [induced, finsum_eq_sum_of_fintype, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun x _ => ?_
    by_cases h : x.out⁻¹ * g * x.out ∈ H <;> simp [blocks, extendZero, h, Matrix.trace]
  · exact (congrArg φ (blocks_eq_one R.toMonoidHom hg)).trans φ.map_one

end MainClauses.IntegralRep
