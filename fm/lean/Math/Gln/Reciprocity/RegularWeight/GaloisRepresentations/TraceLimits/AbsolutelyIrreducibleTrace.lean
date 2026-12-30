import Gln.Functoriality.SmallRank.GaloisRepresentations.Basics.BrauerNesbitt
section
set_option linter.unusedVariables false
open scoped Matrix Classical
noncomputable section
namespace WeightedShifting
namespace AbsolutelyIrreducibleTrace
open WeilDeligneTheory AutomorphicRepresentationsGL.GaloisRepresentationBasics
variable {L H : Type} [Field L] [Group H] {n a : ℕ}

theorem stab_span (ρ : H →* Mat n L) (U : Submodule L (Fin n → L)) (hU : ∀ g, Stab (ρ g) U) :
    ∀ M ∈ Submodule.span L (Set.range ρ), Stab M U := by
  intro M hM
  induction hM using Submodule.span_induction with
  | mem x hx => obtain ⟨g, rfl⟩ := hx; exact hU g
  | zero => intro v _; simp
  | add x y _ _ hx hy => intro v hv; rw [Matrix.add_mulVec]; exact U.add_mem (hx v hv) (hy v hv)
  | smul c x _ hx =>
    intro v hv
    have e : (c • x) *ᵥ v = c • (x *ᵥ v) := by
      funext k; simp [Matrix.mulVec, dotProduct, Finset.mul_sum, mul_assoc]
    rw [e]; exact U.smul_mem c (hx v hv)

theorem inv_all (U : Submodule L (Fin n → L)) (hU : ∀ M : Mat n L, Stab M U) : U = ⊥ ∨ U = ⊤ := by
  by_cases h : U = ⊥
  · exact Or.inl h
  · right
    obtain ⟨v, hv, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot h
    obtain ⟨i, hi⟩ : ∃ i, v i ≠ 0 := Function.ne_iff.mp hv0
    rw [eq_top_iff]
    intro w _
    have key : (Matrix.vecMulVec w (Pi.single i (v i)⁻¹)) *ᵥ v = w := by
      funext k
      simp [Matrix.mulVec, Matrix.vecMulVec, dotProduct, Pi.single_apply, hi]
    rw [← key]; exact hU _ v hv
theorem no_red [CharZero L] (ρ' D : H →* Mat n L) (A : H →* Mat a L) (I : Matrix (Fin n) (Fin a) L)
    (Pm : Matrix (Fin a) (Fin n) L) (ha : 0 < a) (han : a < n) (hD : IsSemisimpleMatrixRep D) (hPI : Pm * I = 1)
    (hI : ∀ g, D g * I = I * A g) (htr : ∀ g, (ρ' g).trace = (D g).trace)
    (hsp : Submodule.span L (Set.range ρ') = ⊤) : False := by
  have irr : ∀ U : Submodule L (Fin n → L), (∀ g, Stab (ρ' g) U) → U = ⊥ ∨ U = ⊤ := fun U hU =>
    inv_all U fun M => stab_span ρ' U hU M (hsp ▸ Submodule.mem_top)
  have hss : IsSemisimpleMatrixRep ρ' := fun U hU => by
    rcases irr U hU with h | h
    · exact ⟨⊤, fun g v _ => Submodule.mem_top, h ▸ isCompl_bot_top⟩
    · exact ⟨⊥, fun g v hv => by rw [(Submodule.mem_bot L).1 hv, Matrix.mulVec_zero]; exact Submodule.zero_mem _, h ▸ isCompl_top_bot⟩
  obtain ⟨X, hX⟩ := brauer_nesbitt_semisimple₂ hss hD (funext htr)
  set J : Matrix (Fin n) (Fin a) L := (X⁻¹ : GL (Fin n) L).val * I with hJ
  have hJg : ∀ g, ρ' g * J = J * A g := fun g => by
    have h1 : X.val * (X⁻¹ : GL (Fin n) L).val = 1 := by simp
    have h2 : (X⁻¹ : GL (Fin n) L).val * X.val = 1 := by simp
    calc ρ' g * J = (X⁻¹ : GL (Fin n) L).val * (X.val * ρ' g) * (X⁻¹ : GL (Fin n) L).val * I := by
            rw [hJ, ← Matrix.mul_assoc (X⁻¹ : GL (Fin n) L).val, h2, Matrix.one_mul, Matrix.mul_assoc]
      _ = (X⁻¹ : GL (Fin n) L).val * (D g * I) := by
            rw [hX g]; simp only [Matrix.mul_assoc]
            rw [← Matrix.mul_assoc X.val (X⁻¹ : GL (Fin n) L).val I, h1, Matrix.one_mul]
      _ = J * A g := by rw [hI g, hJ, Matrix.mul_assoc]
  have hPJ : (Pm * X.val) * J = 1 := by
    rw [hJ, Matrix.mul_assoc, ← Matrix.mul_assoc X.val]; simp [hPI]
  let U := LinearMap.range J.mulVecLin
  have hU : ∀ g, Stab (ρ' g) U := fun g v hv => by
    obtain ⟨u, rfl⟩ := hv
    refine ⟨A g *ᵥ u, ?_⟩
    simp only [Matrix.mulVecLin_apply, Matrix.mulVec_mulVec, hJg g]
  rcases irr U hU with h | h
  · obtain ⟨i⟩ : Nonempty (Fin a) := ⟨⟨0, ha⟩⟩
    have hm : J *ᵥ Pi.single i 1 ∈ U := ⟨_, rfl⟩
    rw [h, Submodule.mem_bot] at hm
    have := congrArg ((Pm * X.val) *ᵥ ·) hm
    simp only [Matrix.mulVec_mulVec, hPJ, Matrix.one_mulVec, Matrix.mulVec_zero] at this
    simpa using congrFun this i
  · have h1 : Module.finrank L U ≤ a := by
      simpa using LinearMap.finrank_range_le J.mulVecLin
    rw [h, finrank_top] at h1
    simp at h1; omega
end AbsolutelyIrreducibleTrace
end WeightedShifting
end
end
section
set_option linter.unusedVariables false
open scoped Matrix Classical
noncomputable section
namespace WeightedShifting
namespace SpanBaseChange

theorem one_of_span {X K : Type} [Field K] {n : ℕ} (ρ : X → Matrix (Fin n) (Fin n) K) (T : Set X) (e : X)
    (hm : ∀ γ ∈ T, ρ e * ρ γ = ρ γ) (h : Submodule.span K (ρ '' T) = ⊤) : ρ e = 1 := by
  have key : ∀ M ∈ Submodule.span K (ρ '' T), ρ e * M = M := by
    intro M hM
    induction hM using Submodule.span_induction with
    | mem x hx => obtain ⟨γ, hγ, rfl⟩ := hx; exact hm γ hγ
    | zero => exact Matrix.mul_zero _
    | add x y _ _ hx hy => rw [Matrix.mul_add, hx, hy]
    | smul c x _ hx => rw [Matrix.mul_smul, hx]
  simpa using key 1 (h ▸ Submodule.mem_top)

theorem span_map {K L : Type} [Field K] [Field L] (f : K →+* L) {n : ℕ} (S : Set (Matrix (Fin n) (Fin n) K))
    (h : Submodule.span K S = ⊤) : Submodule.span L ((fun M => M.map f) '' S) = ⊤ := by
  have key : ∀ M ∈ Submodule.span K S, M.map f ∈ Submodule.span L ((fun M => M.map f) '' S) := by
    intro M hM
    induction hM using Submodule.span_induction with
    | mem x hx => exact Submodule.subset_span ⟨x, hx, rfl⟩
    | zero => have e : (0 : Matrix (Fin n) (Fin n) K).map f = 0 := by ext; simp
              rw [e]; exact Submodule.zero_mem _
    | add x y _ _ hx hy => have e : (x + y).map f = x.map f + y.map f := by ext; simp
                           rw [e]; exact Submodule.add_mem _ hx hy
    | smul c x _ hx => have e : (c • x).map f = f c • x.map f := by ext; simp
                       rw [e]; exact Submodule.smul_mem _ _ hx
  rw [eq_top_iff]
  intro N _
  have hN : N = ∑ i, ∑ j, N i j • (Matrix.single i j (1 : K)).map f := by
    ext a b
    simp [Matrix.sum_apply, Matrix.single_apply]
    rw [Finset.sum_eq_single a (fun c _ hc => by simp [hc]) (by simp),
      Finset.sum_eq_single b (fun c _ hc => by simp [hc]) (by simp)]
    simp
  rw [hN]
  exact Submodule.sum_mem _ fun i _ => Submodule.sum_mem _ fun j _ =>
    Submodule.smul_mem _ _ (key _ (h ▸ Submodule.mem_top))
end SpanBaseChange
end WeightedShifting
end
end
section
set_option linter.unusedVariables false
noncomputable section
namespace WeightedShifting
namespace SemisimpleSplitting
open AutomorphicRepresentationsGL.GaloisRepresentationBasics WeilDeligneTheory
open scoped Matrix
variable {L H : Type} [Field L] [Group H] {n a b : ℕ}

theorem semisimple_of_splitting (ρ : H →* Mat n L) (A : H →* Mat a L) (B : H →* Mat b L) (I₁ : Matrix (Fin n) (Fin a) L)
    (R₁ : Matrix (Fin a) (Fin n) L) (I₂ : Matrix (Fin n) (Fin b) L) (R₂ : Matrix (Fin b) (Fin n) L)
    (hs : I₁ * R₁ + I₂ * R₂ = 1) (hA : ∀ g, ρ g * I₁ = I₁ * A g) (hB : ∀ g, ρ g * I₂ = I₂ * B g)
    (sA : IsSemisimpleMatrixRep A) (sB : IsSemisimpleMatrixRep B) : IsSemisimpleMatrixRep ρ := by
  intro U hU
  have e1 : ∀ g y, ρ g *ᵥ (I₁ *ᵥ y) = I₁ *ᵥ (A g *ᵥ y) := fun g y => by
    rw [Matrix.mulVec_mulVec, hA, ← Matrix.mulVec_mulVec]
  have e2 : ∀ g y, ρ g *ᵥ (I₂ *ᵥ y) = I₂ *ᵥ (B g *ᵥ y) := fun g y => by
    rw [Matrix.mulVec_mulVec, hB, ← Matrix.mulVec_mulVec]
  have hV : ∀ g, Stab (ρ g) (U ⊔ LinearMap.range I₂.mulVecLin) := by
    intro g v hv
    obtain ⟨u, hu, w, ⟨t, rfl⟩, rfl⟩ := Submodule.mem_sup.1 hv
    rw [Matrix.mulVec_add]
    refine Submodule.add_mem_sup (hU g u hu) ⟨B g *ᵥ t, ?_⟩
    simp only [Matrix.mulVecLin_apply, e2]
  obtain ⟨Y₁, hY₁, c₁⟩ := sA ((U ⊔ LinearMap.range I₂.mulVecLin).comap I₁.mulVecLin) (fun g v hv => by
    rw [Submodule.mem_comap, Matrix.mulVecLin_apply]
    rw [← e1]; exact hV g _ hv)
  obtain ⟨Y₂, hY₂, c₂⟩ := sB (U.comap I₂.mulVecLin) (fun g v hv => by
    rw [Submodule.mem_comap, Matrix.mulVecLin_apply]
    rw [← e2]; exact hU g _ hv)
  refine ⟨Y₁.map I₁.mulVecLin ⊔ Y₂.map I₂.mulVecLin, ?_, ?_, ?_⟩
  · intro g v hv
    obtain ⟨_, ⟨y, hy, rfl⟩, _, ⟨y', hy', rfl⟩, rfl⟩ := Submodule.mem_sup.1 hv
    simp only [Matrix.mulVecLin_apply, Matrix.mulVec_add, e1, e2]
    exact Submodule.add_mem_sup ⟨_, hY₁ g y hy, rfl⟩ ⟨_, hY₂ g y' hy', rfl⟩
  · rw [Submodule.disjoint_def]
    intro v hvU hvW
    obtain ⟨_, ⟨y, hy, rfl⟩, _, ⟨y', hy', rfl⟩, rfl⟩ := Submodule.mem_sup.1 hvW
    simp only [Matrix.mulVecLin_apply] at hvU ⊢
    have h1 : y ∈ (U ⊔ LinearMap.range I₂.mulVecLin).comap I₁.mulVecLin := by
      rw [Submodule.mem_comap, Matrix.mulVecLin_apply]
      have : I₁ *ᵥ y = (I₁ *ᵥ y + I₂ *ᵥ y') + I₂ *ᵥ (-y') := by rw [Matrix.mulVec_neg]; abel
      rw [this]
      exact Submodule.add_mem_sup hvU ⟨-y', rfl⟩
    have y0 : y = 0 := (Submodule.disjoint_def.1 c₁.1) y h1 hy
    subst y0
    have h2 : y' ∈ U.comap I₂.mulVecLin := by
      rw [Submodule.mem_comap, Matrix.mulVecLin_apply]
      simpa using hvU
    have y0 : y' = 0 := (Submodule.disjoint_def.1 c₂.1) y' h2 hy'
    subst y0
    simp
  · rw [codisjoint_iff, eq_top_iff]
    intro v _
    have h2 : ∀ s, I₂ *ᵥ s ∈ U ⊔ (Y₁.map I₁.mulVecLin ⊔ Y₂.map I₂.mulVecLin) := by
      intro s
      obtain ⟨z, hz, y', hy', rfl⟩ := Submodule.mem_sup.1 (c₂.sup_eq_top ▸ Submodule.mem_top : s ∈ _)
      rw [Matrix.mulVec_add]
      exact Submodule.add_mem_sup (hz : I₂ *ᵥ z ∈ U)
        (Submodule.mem_sup_right ⟨y', hy', rfl⟩)
    have h1 : ∀ s, I₁ *ᵥ s ∈ U ⊔ (Y₁.map I₁.mulVecLin ⊔ Y₂.map I₂.mulVecLin) := by
      intro s
      obtain ⟨x, hx, y, hy, rfl⟩ := Submodule.mem_sup.1 (c₁.sup_eq_top ▸ Submodule.mem_top : s ∈ _)
      rw [Matrix.mulVec_add]
      refine add_mem ?_ (Submodule.mem_sup_right (Submodule.mem_sup_left ⟨y, hy, rfl⟩))
      obtain ⟨u, hu, _, ⟨t, rfl⟩, e⟩ := Submodule.mem_sup.1 (hx : I₁ *ᵥ x ∈ _)
      rw [← e]
      exact add_mem (Submodule.mem_sup_left hu) (h2 t)
    have hv : v = I₁ *ᵥ (R₁ *ᵥ v) + I₂ *ᵥ (R₂ *ᵥ v) := by
      rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, ← Matrix.add_mulVec, hs, Matrix.one_mulVec]
    rw [hv]
    exact add_mem (h1 _) (h2 _)
end SemisimpleSplitting
end WeightedShifting
end
end
