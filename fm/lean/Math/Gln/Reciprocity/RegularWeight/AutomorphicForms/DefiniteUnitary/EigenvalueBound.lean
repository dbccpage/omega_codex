import Gln.Reciprocity.RegularWeight.AutomorphicForms.DefiniteUnitary.PolynomialModels
section
open scoped Matrix Classical
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace NonPolarizableAndCovers.EigenvalueBoundForms
open NonPolarizableAndCovers.NonarchimedeanSection NonPolarizableAndCovers.TranslationContraction
variable {K : Type} [Field K] {v : AbsoluteValue K ℝ} {N : ℕ} {I κ : Type} [Fintype I] [DecidableEq I] [Fintype κ]
  [DecidableEq κ] {G Γ : Type} [Group G] [Group Γ] {a : I → Fin N → ℤ} {σ : (I → GL (Fin N) K) →* Matrix κ κ K}
  {β : G →* I → GL (Fin N) K} {s : K}
theorem eig_bd (hv : IsNonarchimedean v) {j : Γ →* G} {U : Subgroup G} {R : Finset G}
    (hR : ∀ g, ∃ γ, ∃ x ∈ R, ∃ w ∈ U, g = j γ * x * w) {Q : ℕ} {i₀ : I} (hU : ∀ w ∈ U, IwQ v (s ^ 2) Q i₀ (β w))
    {m : PolynomialModel a σ} (hA : PolynomialModelActionBound v m s) (hs : s ≠ 0) {h : G → κ → K} (hl : ∀ γ g, h (j γ * g) = h g)
    (hr : ∀ w ∈ U, ∀ g, h (g * w) = σ (β w⁻¹) *ᵥ h g) (h0 : h ≠ 0) {J : Finset G} {d : I → GL (Fin N) K}
    (hd : Dom v d) (hJ : ∀ x ∈ J, ∃ k, IwQ v (s ^ 2) Q i₀ k ∧ β x = k * d) {t : K}
    (he : ∀ g, t • h g = ∑ x ∈ J, σ (β x) *ᵥ h (g * x)) : v (t / chB a d) ≤ 1 := by
  obtain ⟨x₀, -, e₀, hne, hb⟩ := exists_max hR hU hA hs hl hr h0
  have hB : 0 < v (m.cf (s ^ 2) e₀ (h x₀)) := v.pos hne
  have := bd_TT hv hA hd hJ (v.nonneg _) hb x₀ e₀
  rw [← Finset.smul_sum, ← he, modelCoeff_smul, modelCoeff_smul, ← mul_assoc, map_mul, ← div_eq_inv_mul] at this
  exact (mul_le_iff_le_one_left hB).1 this
section mod
variable {κ' : Type} [Fintype κ'] [DecidableEq κ']
def MfF (j : Γ →* G) (U : Subgroup G) (β : G →* I → GL (Fin N) K) (σ' : (I → GL (Fin N) K) →* Matrix κ' κ' K) :
    Submodule K (G → κ' → K) where
  carrier := {F | (∀ γ g, F (j γ * g) = σ' (β (j γ)) *ᵥ F g) ∧ ∀ w ∈ U, ∀ g, F (g * w) = F g}
  add_mem' {F F'} hF hF' := ⟨fun γ g => by simp [hF.1 γ g, hF'.1 γ g, Matrix.mulVec_add],
    fun w hw g => by simp [hF.2 w hw g, hF'.2 w hw g]⟩
  zero_mem' := ⟨fun γ g => by simp, fun w hw g => rfl⟩
  smul_mem' c F hF := ⟨fun γ g => by simp [hF.1 γ g, Matrix.mulVec_smul], fun w hw g => by simp [hF.2 w hw g]⟩
def RightTranslationLinear (J : Finset G) : Module.End K (G → κ' → K) where
  toFun := TT J
  map_add' F F' := by funext x; simp [TT, Finset.sum_add_distrib]
  map_smul' c F := by funext x; simp [TT, Finset.smul_sum]
theorem rightTranslationLinear_apply (J : Finset G) (F : G → κ' → K) : RightTranslationLinear J F = TT J F := rfl
variable {j : Γ →* G} {U : Subgroup G} {σ' : (I → GL (Fin N) K) →* Matrix κ' κ' K} {J : Type} {JJ : J → Finset G}
def HeckeOperatorHypothesis (U : Subgroup G) (JJ : J → Finset G) (κ' : Type) : Prop :=
  ∀ (H : G → κ' → K), (∀ w ∈ U, ∀ g, H (g * w) = H g) → ∀ b,
    (∀ w ∈ U, ∀ g, TT (JJ b) H (g * w) = TT (JJ b) H g) ∧ ∀ b', TT (JJ b) (TT (JJ b') H) = TT (JJ b') (TT (JJ b) H)
theorem TT_mem (hH : HeckeOperatorHypothesis (K := K) U JJ κ') (b : J) {F : G → κ' → K} (hF : F ∈ MfF j U β σ') :
    TT (JJ b) F ∈ MfF j U β σ' :=
  ⟨fun γ g => by simp only [TT, mul_assoc, hF.1 γ, Matrix.mulVec_sum], (hH F hF.2 b).1⟩
def NormalisedHeckeOperator (j : Γ →* G) (U : Subgroup G) (β : G →* I → GL (Fin N) K) (σ' : (I → GL (Fin N) K) →* Matrix κ' κ' K)
    (JJ : J → Finset G) (c : J → K) (hH : HeckeOperatorHypothesis (K := K) U JJ κ') (b : J) : Module.End K (MfF j U β σ') :=
  (c b • RightTranslationLinear (JJ b)).restrict fun F hF => Submodule.smul_mem _ _ (TT_mem hH b hF)
theorem heckeOp_val (c : J → K) (hH : HeckeOperatorHypothesis (K := K) U JJ κ') (b : J) (F : MfF j U β σ') :
    ((NormalisedHeckeOperator j U β σ' JJ c hH b F : MfF j U β σ') : G → κ' → K) = c b • TT (JJ b) (F : G → κ' → K) := rfl
theorem heckeOp_comm₂ (c : J → K) (hH : HeckeOperatorHypothesis (K := K) U JJ κ') (b b' : J) :
    NormalisedHeckeOperator j U β σ' JJ c hH b * NormalisedHeckeOperator j U β σ' JJ c hH b' = NormalisedHeckeOperator j U β σ' JJ c hH b' * NormalisedHeckeOperator j U β σ' JJ c hH b := by
  refine LinearMap.ext fun F => Subtype.ext ?_
  simp only [Module.End.mul_apply, heckeOp_val]
  change c b • RightTranslationLinear (JJ b) (c b' • RightTranslationLinear (JJ b') (F : G → κ' → K)) = c b' • RightTranslationLinear (JJ b') (c b • RightTranslationLinear (JJ b) (F : G → κ' → K))
  rw [map_smul, map_smul, smul_smul, smul_smul, mul_comm (c b)]
  exact congrArg _ ((hH F F.2.2 b).2 b')
end mod
end NonPolarizableAndCovers.EigenvalueBoundForms
end
end
section
open scoped Matrix Classical
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace NonPolarizableAndCovers.FormCoordinates
open NonPolarizableAndCovers.NonarchimedeanSection NonPolarizableAndCovers.TranslationContraction NonPolarizableAndCovers.EigenvalueBoundForms
variable {K : Type} [Field K] {v : AbsoluteValue K ℝ} {N : ℕ} {I : Type} [Fintype I] [DecidableEq I]
  {G Γ : Type} [Group G] [Group Γ] {β : G →* I → GL (Fin N) K} {s : K}
  {κ' : Type} [Fintype κ'] [DecidableEq κ'] {a' : I → Fin N → ℤ} {σ' : (I → GL (Fin N) K) →* Matrix κ' κ' K}
  {j : Γ →* G} {U : Subgroup G} {J : Type} {JJ : J → Finset G}
def coord (j : Γ →* G) (U : Subgroup G) (β : G →* I → GL (Fin N) K) (σ' : (I → GL (Fin N) K) →* Matrix κ' κ' K)
    (m' : PolynomialModel a' σ') (π : K) (p : G × (Var I N →₀ ℕ)) : MfF j U β σ' →ₗ[K] K :=
  (scaledCoefficientLinearMap m' π p.2).comp ((Matrix.mulVecLin (σ' (β p.1⁻¹))).comp ((LinearMap.proj p.1).comp (MfF j U β σ').subtype))
theorem co_apply (m' : PolynomialModel a' σ') (π : K) (p : G × (Var I N →₀ ℕ)) (F : MfF j U β σ') :
    coord j U β σ' m' π p F = m'.cf π p.2 (twist σ' β F p.1) := by
  simp [coord, cf_eq_scaledCoefficientLinearMap, twist]
abbrev IxC (R : Finset G) (m' : PolynomialModel a' σ') : Type := {x // x ∈ R} × {e // e ∈ Exps m'}
theorem co_inj {R : Finset G} (hR : ∀ g, ∃ γ, ∃ x ∈ R, ∃ w ∈ U, g = j γ * x * w) (m' : PolynomialModel a' σ') {π : K} (hπ : π ≠ 0)
    (F : MfF j U β σ') (h : ∀ i : IxC R m', coord j U β σ' m' π (i.1.1, i.2.1) F = 0) : F = 0 := by
  have hx : ∀ x ∈ R, (F : G → κ' → K) x = 0 := fun x hx => tw_zero (σ := σ') (β := β) (eq_zero m' hπ fun e he => by
    have := h (⟨x, hx⟩, ⟨e, he⟩); rwa [co_apply] at this)
  refine Subtype.ext (funext fun g => ?_)
  obtain ⟨γ, x, hx', w, hw, rfl⟩ := hR g
  rw [ZeroMemClass.coe_zero, Pi.zero_apply, F.2.2 w hw, F.2.1, hx x hx', Matrix.mulVec_zero]
theorem co_bd {R : Finset G} (hR : ∀ g, ∃ γ, ∃ x ∈ R, ∃ w ∈ U, g = j γ * x * w) {Q : ℕ} {i₀ : I}
    (hU : ∀ w ∈ U, IwQ v (s ^ 2) Q i₀ (β w)) {m' : PolynomialModel a' σ'} (hA : PolynomialModelActionBound v m' s) (F : MfF j U β σ') {r : ℝ} (h0 : 0 ≤ r)
    (h : ∀ i : IxC R m', v (coord j U β σ' m' (s ^ 2) (i.1.1, i.2.1) F) ≤ r) (g : G) : m'.Bd v (s ^ 2) (twist σ' β F g) r :=
  bd_all hR hU hA (tw_left F.2.1) (fun w hw => tw_right F.2.2 hw) h0 (fun x hx e => by
    by_cases he : e ∈ Exps m'
    · have := h (⟨x, hx⟩, ⟨e, he⟩); rwa [co_apply] at this
    · rw [cf_eq_zero_of_not_mem_support m' _ (fun h' => he (mem_exps_of_mem_support m' h')), map_zero]; exact h0) g
theorem Te_bound (hv : IsNonarchimedean v) {R : Finset G} (hR : ∀ g, ∃ γ, ∃ x ∈ R, ∃ w ∈ U, g = j γ * x * w) {Q : ℕ}
    {i₀ : I} (hU : ∀ w ∈ U, IwQ v (s ^ 2) Q i₀ (β w)) {m' : PolynomialModel a' σ'} (hA : PolynomialModelActionBound v m' s) (hH : HeckeOperatorHypothesis (K := K) U JJ κ')
    {d : J → I → GL (Fin N) K} (hd : ∀ b, Dom v (d b) ∧ ∀ x ∈ JJ b, ∃ k, IwQ v (s ^ 2) Q i₀ k ∧ β x = k * d b)
    (b : J) (F : MfF j U β σ') (r : ℝ) (h : ∀ i : IxC R m', v (coord j U β σ' m' (s ^ 2) (i.1.1, i.2.1) F) ≤ r)
    (i : IxC R m') :
    v (coord j U β σ' m' (s ^ 2) (i.1.1, i.2.1) (NormalisedHeckeOperator j U β σ' JJ (fun b => (chB a' (d b))⁻¹) hH b F)) ≤ r := by
  have h0 : 0 ≤ r := (v.nonneg _).trans (h i)
  rw [co_apply, heckeOp_val, tw_smul, tw_TT, Finset.smul_sum]
  exact bd_TT hv hA (hd b).1 (hd b).2 h0 (co_bd hR hU hA F h0 h) _ _
theorem ctr_Te_of_actP_of_hkProp (hv : IsNonarchimedean v) {R : Finset G} (hR : ∀ g, ∃ γ, ∃ x ∈ R, ∃ w ∈ U, g = j γ * x * w) {Q : ℕ}
    {i₀ : I} (hU : ∀ w ∈ U, IwQ v (s ^ 2) Q i₀ (β w)) {m' : PolynomialModel a' σ'} (hA : PolynomialModelActionBound v m' s) (hH : HeckeOperatorHypothesis (K := K) U JJ κ')
    {d : J → I → GL (Fin N) K} (hd : ∀ b, Dom v (d b) ∧ ∀ x ∈ JJ b, ∃ k, IwQ v (s ^ 2) Q i₀ k ∧ β x = k * d b)
    (u : J) (hu : ∀ c c', c < c' → v ((d u i₀).val c c) ≤ v (s ^ 2) * v ((d u i₀).val c' c'))
    (F : MfF j U β σ') (r : ℝ) (h : ∀ i : IxC R m', v (coord j U β σ' m' (s ^ 2) (i.1.1, i.2.1) F) ≤ r)
    (i : IxC R m') :
    v (coord j U β σ' m' (s ^ 2) (i.1.1, i.2.1) (NormalisedHeckeOperator j U β σ' JJ (fun b => (chB a' (d b))⁻¹) hH u F)) ≤
      v s ^ dgI i₀ i.2.1 * r := by
  have h0 : 0 ≤ r := (v.nonneg _).trans (h i)
  rw [co_apply, heckeOp_val, tw_smul, tw_TT, Finset.smul_sum]
  exact abs_cf_translation_sum_le hv hA (hd u).1 (hd u).2 hu h0 (co_bd hR hU hA F h0 h) _ _
def boundedDegreeExponents (bd : I → ℕ) : Finset (Var I N →₀ ℕ) :=
  (Fintype.piFinset fun p : Var I N => Finset.range (bd p.1 + 1)).map Finsupp.equivFunOnFinite.symm.toEmbedding
theorem mem_box {bd : I → ℕ} {e : Var I N →₀ ℕ} (h : ∀ p, e p ≤ bd p.1) : e ∈ boundedDegreeExponents bd := by
  rw [boundedDegreeExponents, Finset.mem_map_equiv]
  simp [Fintype.mem_piFinset, h]
def SfE (i₀ : I) (D : I → ℕ) (n : ℕ) : Finset (Var I N →₀ ℕ) :=
  (boundedDegreeExponents (N := N) fun i => if i = i₀ then n else D i).filter fun e => dgI i₀ e ≤ n ∧ ∀ i, i ≠ i₀ → dgI i e ≤ D i
theorem le_dgI (e : Var I N →₀ ℕ) (p : Var I N) : e p ≤ dgI p.1 e :=
  Finset.single_le_sum (f := fun q => e (p.1, q)) (fun _ _ => Nat.zero_le _) (Finset.mem_univ p.2)
theorem card_le (R : Finset G) (i₀ : I) (D : I → ℕ) (m' : PolynomialModel a' σ') (hD : ∀ i, i ≠ i₀ → m'.DegreeBoundedBy i (D i)) (n : ℕ) :
    (Finset.univ.filter fun i : IxC R m' => dgI i₀ i.2.1 ≤ n).card ≤ R.card * (SfE (N := N) i₀ D n).card := by
  rw [← Finset.card_product]
  refine Finset.card_le_card_of_injOn (fun p => (p.1.1, p.2.1)) (fun p hp => ?_) (fun p _ q _ h => ?_)
  · have hn : dgI i₀ p.2.1 ≤ n := (Finset.mem_filter.1 (Finset.mem_coe.1 hp)).2
    obtain ⟨k, -, hk⟩ := Finset.mem_biUnion.1 p.2.2
    have hD' : ∀ i, i ≠ i₀ → dgI i p.2.1 ≤ D i := fun i hi => hD i hi _ _ hk
    refine Finset.mem_coe.2 (Finset.mem_product.2 ⟨p.1.2, Finset.mem_filter.2 ⟨mem_box fun q => (le_dgI _ q).trans ?_, hn, hD'⟩⟩)
    split_ifs with hq
    · rw [hq]; exact hn
    · exact hD' _ hq
  · exact Prod.ext (Subtype.ext (congrArg Prod.fst h)) (Subtype.ext (congrArg Prod.snd h))
end NonPolarizableAndCovers.FormCoordinates
end
end
section
open scoped Matrix Classical
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace NonPolarizableAndCovers.ApproximateEigenvector
open NonPolarizableAndCovers.NonarchimedeanSection NonPolarizableAndCovers.TranslationContraction
variable {K : Type} [Field K] {v : AbsoluteValue K ℝ} {N : ℕ} {I κ κ' : Type} [Fintype I] [DecidableEq I] [Fintype κ]
  [DecidableEq κ] [Fintype κ'] [DecidableEq κ'] {G Γ : Type} [Group G] [Group Γ] {a a' : I → Fin N → ℤ}
  {σ : (I → GL (Fin N) K) →* Matrix κ κ K} {σ' : (I → GL (Fin N) K) →* Matrix κ' κ' K} {β : G →* I → GL (Fin N) K}
  {s : K} {j : Γ →* G} {U : Subgroup G}
def ModelPairApproximation (v : AbsoluteValue K ℝ) (m : PolynomialModel a σ) (m' : PolynomialModel a' σ') (s : K) (Q : ℕ) (i₀ : I) (ε : ℝ) (A : Matrix κ' κ K) :
    Prop :=
  ∀ y (r : ℝ), 0 ≤ r → m.Bd v (s ^ 2) y r →
    (∀ e, v (m'.cf (s ^ 2) e (A *ᵥ y) - m.cf (s ^ 2) e y) ≤ ε * r) ∧
    ∀ k d, IwQ v (s ^ 2) Q i₀ k → Dom v d →
      m'.Bd v (s ^ 2) ((chB a' d)⁻¹ • σ' (k * d) *ᵥ A *ᵥ y - A *ᵥ (chB a d)⁻¹ • σ (k * d) *ᵥ y) (ε * r)
def approximateEigenvector₂ (σ' : (I → GL (Fin N) K) →* Matrix κ' κ' K) (β : G →* I → GL (Fin N) K) (A : Matrix κ' κ K) (h : G → κ → K)
    (sc : G → G) (g : G) : κ' → K :=
  σ' (β (g * (sc g)⁻¹)) *ᵥ A *ᵥ h (g * (sc g)⁻¹)
variable {A : Matrix κ' κ K} {h : G → κ → K} {sc : G → G}
theorem fp_left (hsc : ∀ γ g, ∀ u ∈ U, sc (j γ * g * u) = sc g * u) (hl : ∀ γ g, h (j γ * g) = h g) (γ : Γ) (g : G) :
    approximateEigenvector₂ σ' β A h sc (j γ * g) = σ' (β (j γ)) *ᵥ approximateEigenvector₂ σ' β A h sc g := by
  have e1 : sc (j γ * g) = sc g := by simpa using hsc γ g 1 U.one_mem
  unfold approximateEigenvector₂
  rw [e1, mul_assoc, hl, map_mul, map_mul, ← Matrix.mulVec_mulVec]
theorem fp_right (hsc : ∀ γ g, ∀ u ∈ U, sc (j γ * g * u) = sc g * u) {w : G} (hw : w ∈ U) (g : G) :
    approximateEigenvector₂ σ' β A h sc (g * w) = approximateEigenvector₂ σ' β A h sc g := by
  have e2 : sc (g * w) = sc g * w := by simpa using hsc 1 g w hw
  unfold approximateEigenvector₂
  rw [e2, show g * w * (sc g * w)⁻¹ = g * (sc g)⁻¹ by group]
theorem tw_fp (g : G) : twist σ' β (approximateEigenvector₂ σ' β A h sc) g = σ' (β (sc g)⁻¹) *ᵥ A *ᵥ h (g * (sc g)⁻¹) := by
  unfold twist approximateEigenvector₂
  rw [Matrix.mulVec_mulVec, ← map_mul, ← map_mul, show g⁻¹ * (g * (sc g)⁻¹) = (sc g)⁻¹ by group]
theorem h_sc (hs : ∀ g, sc g ∈ U) (hr : ∀ w ∈ U, ∀ g, h (g * w) = σ (β w⁻¹) *ᵥ h g) (g : G) :
    h g = σ (β (sc g)⁻¹) *ᵥ h (g * (sc g)⁻¹) := by
  have := hr (sc g) (hs g) (g * (sc g)⁻¹)
  rwa [inv_mul_cancel_right] at this
variable {Q : ℕ} {i₀ : I} {m : PolynomialModel a σ} {m' : PolynomialModel a' σ'} {ε : ℝ}
theorem near (hU : ∀ w ∈ U, IwQ v (s ^ 2) Q i₀ (β w)) (hs : ∀ g, sc g ∈ U)
    (hr : ∀ w ∈ U, ∀ g, h (g * w) = σ (β w⁻¹) *ᵥ h g) (hb : ∀ g, m.Bd v (s ^ 2) (h g) 1)
    (hJ : ModelPairApproximation v m m' s Q i₀ ε A) (g : G) : m'.Bd v (s ^ 2) (twist σ' β (approximateEigenvector₂ σ' β A h sc) g - A *ᵥ h g) ε := by
  have := (hJ (h (g * (sc g)⁻¹)) 1 zero_le_one (hb _)).2 (β (sc g)⁻¹) 1 (hU _ (inv_mem (hs g))) dom_one
  rw [chB_one, chB_one, inv_one, one_smul, one_smul, mul_one, mul_one] at this
  rw [tw_fp, h_sc hs hr g]
  exact this
theorem fp_bd (hv : IsNonarchimedean v) (hU : ∀ w ∈ U, IwQ v (s ^ 2) Q i₀ (β w)) (hs : ∀ g, sc g ∈ U)
    (hr : ∀ w ∈ U, ∀ g, h (g * w) = σ (β w⁻¹) *ᵥ h g) (hb : ∀ g, m.Bd v (s ^ 2) (h g) 1)
    (hJ : ModelPairApproximation v m m' s Q i₀ ε A) (hε : ε ≤ 1) (g : G) : m'.Bd v (s ^ 2) (twist σ' β (approximateEigenvector₂ σ' β A h sc) g) 1 := fun e => by
  have h1 := (hJ (h g) 1 zero_le_one (hb g)).1 e
  have h2 := near hU hs hr hb hJ g e
  have e2 : m'.cf (s ^ 2) e (A *ᵥ h g) = (m'.cf (s ^ 2) e (A *ᵥ h g) - m.cf (s ^ 2) e (h g)) + m.cf (s ^ 2) e (h g) := by
    ring
  rw [← sub_add_cancel (twist σ' β (approximateEigenvector₂ σ' β A h sc) g) (A *ᵥ h g), modelCoeff_add, e2]
  exact nonarchimedean_add_le₂ hv (h2.trans hε) (nonarchimedean_add_le₂ hv (h1.trans (by linarith)) (hb g e))
theorem fp_big (hv : IsNonarchimedean v) (hU : ∀ w ∈ U, IwQ v (s ^ 2) Q i₀ (β w)) (hs : ∀ g, sc g ∈ U)
    (hr : ∀ w ∈ U, ∀ g, h (g * w) = σ (β w⁻¹) *ᵥ h g) (hb : ∀ g, m.Bd v (s ^ 2) (h g) 1)
    (hJ : ModelPairApproximation v m m' s Q i₀ ε A) (hε : ε ≤ 1 / 2) {x₀ : G} {e₀ : Var I N →₀ ℕ} (h1 : v (m.cf (s ^ 2) e₀ (h x₀)) = 1) :
    1 / 2 ≤ v (m'.cf (s ^ 2) e₀ (twist σ' β (approximateEigenvector₂ σ' β A h sc) x₀)) := by
  have k1 := (hJ (h x₀) 1 zero_le_one (hb x₀)).1 e₀
  have k2 := near hU hs hr hb hJ x₀ e₀
  have hZ : v ((m'.cf (s ^ 2) e₀ (A *ᵥ h x₀) - m.cf (s ^ 2) e₀ (h x₀)) +
      m'.cf (s ^ 2) e₀ (twist σ' β (approximateEigenvector₂ σ' β A h sc) x₀ - A *ᵥ h x₀)) ≤ 1 / 2 :=
    nonarchimedean_add_le₂ hv (k1.trans (by linarith)) (k2.trans hε)
  have key : m.cf (s ^ 2) e₀ (h x₀) = m'.cf (s ^ 2) e₀ (twist σ' β (approximateEigenvector₂ σ' β A h sc) x₀) +
      -((m'.cf (s ^ 2) e₀ (A *ᵥ h x₀) - m.cf (s ^ 2) e₀ (h x₀)) +
      m'.cf (s ^ 2) e₀ (twist σ' β (approximateEigenvector₂ σ' β A h sc) x₀ - A *ᵥ h x₀)) := by
    rw [modelCoeff_sub]; ring
  have := v.add_le (m'.cf (s ^ 2) e₀ (twist σ' β (approximateEigenvector₂ σ' β A h sc) x₀)) (-((m'.cf (s ^ 2) e₀ (A *ᵥ h x₀) -
    m.cf (s ^ 2) e₀ (h x₀)) + m'.cf (s ^ 2) e₀ (twist σ' β (approximateEigenvector₂ σ' β A h sc) x₀ - A *ᵥ h x₀)))
  rw [← key, AbsoluteValue.map_neg, h1] at this
  linarith
theorem fp_eig (hv : IsNonarchimedean v) (hU : ∀ w ∈ U, IwQ v (s ^ 2) Q i₀ (β w)) (hs : ∀ g, sc g ∈ U)
    (hr : ∀ w ∈ U, ∀ g, h (g * w) = σ (β w⁻¹) *ᵥ h g) (hb : ∀ g, m.Bd v (s ^ 2) (h g) 1)
    (hJ : ModelPairApproximation v m m' s Q i₀ ε A) (hA' : PolynomialModelActionBound v m' s) (hε0 : 0 ≤ ε) {J : Finset G} {d : I → GL (Fin N) K}
    (hd : Dom v d) (hJJ : ∀ x ∈ J, ∃ k, IwQ v (s ^ 2) Q i₀ k ∧ β x = k * d) {τ : K} (hτ : v τ ≤ 1)
    (heig : ∀ g, τ • h g = ∑ x ∈ J, (chB a d)⁻¹ • σ (β x) *ᵥ h (g * x)) (g : G) :
    m'.Bd v (s ^ 2) ((chB a' d)⁻¹ • twist σ' β (TT J (approximateEigenvector₂ σ' β A h sc)) g - τ • twist σ' β (approximateEigenvector₂ σ' β A h sc) g) ε := by
  have key : (chB a' d)⁻¹ • twist σ' β (TT J (approximateEigenvector₂ σ' β A h sc)) g - τ • twist σ' β (approximateEigenvector₂ σ' β A h sc) g =
      ∑ x ∈ J, (((chB a' d)⁻¹ • σ' (β x) *ᵥ A *ᵥ h (g * x) - A *ᵥ (chB a d)⁻¹ • σ (β x) *ᵥ h (g * x)) +
        (chB a' d)⁻¹ • σ' (β x) *ᵥ (twist σ' β (approximateEigenvector₂ σ' β A h sc) (g * x) - A *ᵥ h (g * x))) -
      τ • (twist σ' β (approximateEigenvector₂ σ' β A h sc) g - A *ᵥ h g) := by
    rw [tw_TT, Finset.smul_sum, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Matrix.mulVec_sum, ← heig g]
    simp only [Matrix.mulVec_sub, smul_sub, Finset.sum_sub_distrib, Matrix.mulVec_smul]
    abel
  rw [key]
  refine Bd_sub hv m' (Bd_sum hv m' _ _ hε0 fun x hx => ?_)
    (Bd_mono m' (mul_le_of_le_one_left hε0 hτ) (Bd_smul m' τ (near hU hs hr hb hJ g)))
  obtain ⟨k, hk, ex⟩ := hJJ x hx
  rw [ex]
  refine Bd_add hv m' ?_ (hA' k d _ ε hε0 hk.1 hd (near hU hs hr hb hJ (g * x))).1
  exact Bd_mono m' (le_of_eq (mul_one ε)) ((hJ (h (g * x)) 1 zero_le_one (hb _)).2 k d hk hd)
end NonPolarizableAndCovers.ApproximateEigenvector
end
end
section
open scoped Matrix Classical
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace NonPolarizableAndCovers.TwistDifference
open NonPolarizableAndCovers.NonarchimedeanSection NonPolarizableAndCovers.TranslationContraction NonPolarizableAndCovers.EigenvalueBoundForms NonPolarizableAndCovers.FormCoordinates NonPolarizableAndCovers.ApproximateEigenvector
theorem tw_sub {K : Type} [Field K] {N : ℕ} {I κ G : Type} [Fintype I] [DecidableEq I] [Fintype κ] [DecidableEq κ]
    [Group G]
    {σ : (I → GL (Fin N) K) →* Matrix κ κ K} {β : G →* I → GL (Fin N) K} (F F' : G → κ → K) (g : G) :
    twist σ β (F - F') g = twist σ β F g - twist σ β F' g := by
  simp [twist, Matrix.mulVec_sub]
end NonPolarizableAndCovers.TwistDifference
namespace NonPolarizableAndCovers
open NonPolarizableAndCovers.NonarchimedeanSection NonPolarizableAndCovers.TranslationContraction NonPolarizableAndCovers.EigenvalueBoundForms NonPolarizableAndCovers.FormCoordinates NonPolarizableAndCovers.ApproximateEigenvector NonPolarizableAndCovers.TwistDifference
theorem core_holds : PolynomialModelImplication := by
  intro hDet hAct hJap K _ _ v hv hnt N I κ _ _ _ _ a σ m s hs0 hs1 p Q i₀ D G Γ _ _ j U β J JJ d u F t δ hp hp1 hδ
    hR hfr hU hd hu hH F0 hl hr heig htu
  obtain ⟨R, hR⟩ := hR
  have hA : ∀ {κ₁ : Type} [Fintype κ₁] [DecidableEq κ₁] {a₁ : I → Fin N → ℤ}
      {σ₁ : (I → GL (Fin N) K) →* Matrix κ₁ κ₁ K} (m₁ : PolynomialModel a₁ σ₁), PolynomialModelActionBound v m₁ s :=
    fun m₁ => hAct K v hv hnt N I _ _ _ m₁ s hs0 hs1
  have hsne : s ≠ 0 := fun h => by simp [h] at hs0
  have crystallineWeightsPrimeRank_of : twist σ β F ≠ 0 := fun h0 => F0 (funext fun g => tw_zero (congrFun h0 g))
  have part1 : ∀ b, v (t b / chB a (d b)) ≤ 1 := fun b =>
    eig_bd hv hR hU (hA m) hsne (tw_left hl) (fun w hw => tw_right hr hw) crystallineWeightsPrimeRank_of (hd b).1 (hd b).2
      (fun g => by rw [← tw_smul, ← heig b, tw_TT])
  refine ⟨part1, ?_⟩
  obtain ⟨x₀, hx₀, e₀, hne, hbd⟩ := exists_max hR hU (hA m) hsne (tw_left hl) (fun w hw => tw_right hr hw) crystallineWeightsPrimeRank_of
  set c : K := (m.cf (s ^ 2) e₀ (twist σ β F x₀))⁻¹ with hc
  have hF1 : c • F ∈ MfF j U β σ := (MfF j U β σ).smul_mem c ⟨hl, hr⟩
  have hB : v (m.cf (s ^ 2) e₀ (twist σ β F x₀)) ≠ 0 := (v.pos hne).ne'
  have hb1 : ∀ g, m.Bd v (s ^ 2) (twist σ β (c • F) g) 1 := fun g => by
    have := Bd_smul m c (hbd g)
    rwa [hc, map_inv₀, inv_mul_cancel₀ hB, ← tw_smul] at this
  have h11 : v (m.cf (s ^ 2) e₀ (twist σ β (c • F) x₀)) = 1 := by
    rw [tw_smul, modelCoeff_smul, map_mul, hc, map_inv₀, inv_mul_cancel₀ hB]
  have heig1 : ∀ b g, (t b / chB a (d b)) • twist σ β (c • F) g =
      ∑ x ∈ JJ b, (chB a (d b))⁻¹ • σ (β x) *ᵥ twist σ β (c • F) (g * x) := fun b g => by
    have e : TT (JJ b) (c • F) = t b • (c • F) := by
      rw [show TT (JJ b) (c • F) = c • TT (JJ b) F from (RightTranslationLinear (JJ b)).map_smul c F, heig b, smul_comm]
    rw [← Finset.smul_sum, ← tw_TT, e, tw_smul (t b) (c • F), smul_smul, div_eq_inv_mul]
  obtain ⟨ε, ε0, hε⟩ := hDet K v hv hnt (v s) (fun n => R.card * (SfE (N := N) i₀ D n).card)
    (min (v (t u / chB a (d u))) (1 / 2)) δ hs0 hs1
    (lt_min (v.pos (div_ne_zero htu (chB_ne_zero_of_dom a (hd u).1))) (by norm_num)) hδ
  obtain ⟨M, hM⟩ := hJap K v hv hnt N I κ a σ m s hs0 hs1 p Q i₀ (min ε (1 / 2)) hp hp1 (lt_min ε0 (by norm_num))
  refine ⟨M, fun κ' _ _ a' σ' m' hDg hdiv => ?_⟩
  obtain ⟨A, hAJ⟩ := hM κ' a' σ' m' (fun i hi => (hDg i hi).1) hdiv
  have hJ : ModelPairApproximation v m m' s Q i₀ (min ε (1 / 2)) A := hAJ
  obtain ⟨sc, hsc, hsc'⟩ := NonarchimedeanSection.exists_equivariant_section_of_free j U hfr
  have hr1 : ∀ w ∈ U, ∀ g, twist σ β (c • F) (g * w) = σ (β w⁻¹) *ᵥ twist σ β (c • F) g := fun w hw => tw_right hF1.2 hw
  let f : MfF j U β σ' := ⟨approximateEigenvector₂ σ' β A (twist σ β (c • F)) sc, fp_left hsc' (tw_left hF1.1), fun w hw g => fp_right hsc' hw g⟩
  have hH' : HeckeOperatorHypothesis (K := K) U JJ κ' := fun H hHU b => hH (κ' → K) H hHU b
  have hε1 : min ε (1 / 2) ≤ 1 / 2 := min_le_right _ _
  have norms_le_uniformBound := fp_big (σ' := σ') (A := A) (sc := sc) hv hU hsc hr1 hb1 hJ hε1 h11
  have he₀ : e₀ ∈ Exps m' := mem_exps_of_cf_ne_zero m' (s ^ 2) fun z => by rw [z, map_zero] at norms_le_uniformBound; norm_num at norms_le_uniformBound
  obtain ⟨g, sv, g0, hg, hsv⟩ := hε (MfF j U β σ') (IxC R m') (fun i => coord j U β σ' m' (s ^ 2) (i.1.1, i.2.1))
    (fun i => dgI i₀ i.2.1) J (NormalisedHeckeOperator j U β σ' JJ (fun b => (chB a' (d b))⁻¹) hH') u (fun b => t b / chB a (d b)) f
    (co_inj hR m' (pow_ne_zero 2 hsne)) (fun n => card_le R i₀ D m' (fun i hi => (hDg i hi).2) n)
    (heckeOp_comm₂ _ hH') (fun b F r h => Te_bound hv hR hU (hA m') hH' hd b F r h)
    (fun F r h => ctr_Te_of_actP_of_hkProp hv hR hU (hA m') hH' hd u hu F r h) (min_le_left _ _) part1
    (fun i => by
      rw [co_apply]
      exact fp_bd hv hU hsc hr1 hb1 hJ (hε1.trans (by norm_num)) i.1.1 i.2.1)
    ⟨(⟨x₀, hx₀⟩, ⟨e₀, he₀⟩), by rw [co_apply]; exact (min_le_right _ _).trans norms_le_uniformBound⟩
    (fun b i => by
      rw [co_apply, Submodule.coe_sub, Submodule.coe_smul, heckeOp_val, tw_sub, tw_smul, tw_smul]
      exact ((fp_eig hv hU hsc hr1 hb1 hJ (hA m') (le_min ε0.le (by norm_num)) (hd b).1 (hd b).2 (part1 b)
        (heig1 b) i.1.1) i.2.1).trans (min_le_left _ _))
  refine ⟨g.1, fun b => chB a' (d b) * sv b, fun h => g0 (Subtype.ext h), g.2.1, g.2.2, fun b => ?_, fun b => ?_⟩
  · have e := congrArg Subtype.val (hg b)
    rw [heckeOp_val, Submodule.coe_smul] at e
    rw [mul_smul, ← e, smul_smul, mul_inv_cancel₀ (chB_ne_zero_of_dom a' (hd b).1), one_smul]
  · rw [mul_div_cancel_left₀ _ (chB_ne_zero_of_dom a' (hd b).1)]
    exact hsv b
end NonPolarizableAndCovers
end
end
