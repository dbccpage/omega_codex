import Gln.Functoriality.SmallRank.AutomorphicForms.DefiniteUnitaryGroups.AlgebraicFormsDefs
import Gln.ForMathlib.Compatibility.ShortNames
import Gln.Reciprocity.RegularWeight.PadicHodgeTheory.ExactWeights.AbstractSeparation
section
open scoped Matrix Classical
set_option linter.unusedVariables false
noncomputable section
namespace NonPolarizableAndCovers
def HoldsForAlgClosedNonarchFields (P : ∀ (K : Type) [Field K], AbsoluteValue K ℝ → Prop) : Prop :=
  ∀ (K : Type) [Field K] [IsAlgClosed K] (v : AbsoluteValue K ℝ), IsNonarchimedean v → (∃ x, 0 < v x ∧ v x < 1) → P K v
def Det : Prop := HoldsForAlgClosedNonarchFields fun K _ v => ∀ (σ : ℝ) (N : ℕ → ℕ) (η δ : ℝ), 0 < σ → σ < 1 → 0 < η → 0 < δ → ∃ ε : ℝ, 0 < ε ∧
  ∀ (M : Type) [AddCommGroup M] [Module K M] (I : Type) [Fintype I] (c : I → M →ₗ[K] K) (deg : I → ℕ)
    (J : Type) (T : J → Module.End K M) (u : J) (t : J → K) (f : M),
    (∀ x, (∀ i, c i x = 0) → x = 0) → (∀ j, (Finset.univ.filter fun i => deg i ≤ j).card ≤ N j) →
    (∀ a b, T a * T b = T b * T a) →
    (∀ a x (r : ℝ), (∀ i, v (c i x) ≤ r) → ∀ i, v (c i (T a x)) ≤ r) →
    (∀ x (r : ℝ), (∀ i, v (c i x) ≤ r) → ∀ i, v (c i (T u x)) ≤ σ ^ deg i * r) →
    η ≤ v (t u) → (∀ a, v (t a) ≤ 1) → (∀ i, v (c i f) ≤ 1) → (∃ i, η ≤ v (c i f)) →
    (∀ a i, v (c i (T a f - t a • f)) ≤ ε) →
    ∃ (g : M) (s : J → K), g ≠ 0 ∧ (∀ a, T a g = s a • g) ∧ ∀ a, v (s a - t a) ≤ δ
def Gauss : Prop := HoldsForAlgClosedNonarchFields fun K _ v => ∀ (S : Type) [Fintype S] (ρ : S → K) (P : MvPolynomial S K) (r : ℝ), (∀ s, ρ s ≠ 0) → 0 ≤ r →
  ((∀ x : S → K, (∀ s, v (x s) ≤ v (ρ s)) → v (MvPolynomial.eval x P) ≤ r) ↔
    ∀ e : S →₀ ℕ, v (P.coeff e * ∏ s, ρ s ^ e s) ≤ r)
section defs
variable {K : Type} [Field K] {N : ℕ} {I κ κ' : Type} [Fintype I] [DecidableEq I] [Fintype κ] [DecidableEq κ]
def IwR (v : AbsoluteValue K ℝ) (ρ : ℝ) (g : GL (Fin N) K) : Prop :=
  (∀ a b, v (g.val a b) ≤ 1) ∧ v g.val.det = 1 ∧ ∀ a b, b < a → v (g.val a b) ≤ ρ
abbrev Low (N : ℕ) : Type := {q : Fin N × Fin N // q.2 < q.1}
def lowerUnipotentMatrix (x : Low N → K) : Matrix (Fin N) (Fin N) K :=
  Matrix.of fun a b => if h : b < a then x ⟨(a, b), h⟩ else if a = b then 1 else 0
theorem det_lowerUnipotentMatrix (x : Low N → K) : (lowerUnipotentMatrix x).det = 1 := by
  rw [Matrix.det_of_lowerTriangular (lowerUnipotentMatrix x) fun a b h => by
    have h' : a < b := h
    simp [lowerUnipotentMatrix, not_lt_of_gt h', h'.ne]]
  simp [lowerUnipotentMatrix]
def nbG (x : Low N → K) : GL (Fin N) K := Matrix.GeneralLinearGroup.mkOfDetNeZero (lowerUnipotentMatrix x) (by rw [det_lowerUnipotentMatrix]; exact one_ne_zero)
abbrev Var (I : Type) (N : ℕ) : Type := I × Low N
def nbP (x : Var I N → K) : I → GL (Fin N) K := fun i => nbG fun q => x (i, q)
def chB (a : I → Fin N → ℤ) (b : I → GL (Fin N) K) : K := ∏ i, ∏ j, (b i).val j j ^ a i j.rev
def Dom (v : AbsoluteValue K ℝ) (d : I → GL (Fin N) K) : Prop :=
  ∀ i, (d i).val.IsDiag ∧ ∀ j j', j < j' → v ((d i).val j j) ≤ v ((d i).val j' j')
def dgI (i : I) (e : Var I N →₀ ℕ) : ℕ := ∑ q : Low N, e (i, q)
structure PolynomialModel (a : I → Fin N → ℤ) (σ : (I → GL (Fin N) K) →* Matrix κ κ K) where
  lo : κ → K
  l : κ → K
  Φ : (κ → K) →ₗ[K] MvPolynomial (Var I N) K
  inj : Function.Injective Φ
  ev : ∀ y x, MvPolynomial.eval x (Φ y) = l ⬝ᵥ σ (nbP x) *ᵥ y
  borel₂ : ∀ b : I → GL (Fin N) K, (∀ i, (b i).val.BlockTriangular id) → l ᵥ* σ b = chB a b • l
  one : ∀ x, l ⬝ᵥ σ (nbP x) *ᵥ lo = 1
  span : Submodule.span K {y | ∃ n : I → GL (Fin N) K, (∀ i, (n i).val.BlockTriangular id ∧ (∀ j, (n i).val j j = 1) ∧
    ∀ j j', ∃ z : ℤ, (n i).val j j' = z) ∧ y = σ n *ᵥ lo} = ⊤
variable {a : I → Fin N → ℤ} {σ : (I → GL (Fin N) K) →* Matrix κ κ K}
def PolynomialModel.cf (m : PolynomialModel a σ) (π : K) (e : Var I N →₀ ℕ) (y : κ → K) : K := (m.Φ y).coeff e * π ^ (∑ q, e q)
def PolynomialModel.Bd (m : PolynomialModel a σ) (v : AbsoluteValue K ℝ) (π : K) (y : κ → K) (r : ℝ) : Prop := ∀ e, v (m.cf π e y) ≤ r
def PolynomialModel.DegreeBoundedBy (m : PolynomialModel a σ) (i : I) (D : ℕ) : Prop := ∀ y, ∀ e ∈ (m.Φ y).support, dgI i e ≤ D
def IwQ (v : AbsoluteValue K ℝ) (π : K) (Q : ℕ) (i₀ : I) (k : I → GL (Fin N) K) : Prop :=
  (∀ i, IwR v (v π) (k i)) ∧ ∀ j, v ((k i₀).val j j ^ Q - 1) ≤ v π
end defs
def Cell : Prop := HoldsForAlgClosedNonarchFields fun K _ v => ∀ (N : ℕ) (ρ : ℝ) (g : GL (Fin N) K) (x : Low N → K), 0 ≤ ρ → ρ < 1 → IwR v ρ g →
  (∀ q, v (x q) ≤ ρ) → ∃ (b : GL (Fin N) K) (x' : Low N → K), nbG x * g = b * nbG x' ∧ b.val.BlockTriangular id ∧
    (∀ q, v (x' q) ≤ ρ) ∧ ∀ j, v (b.val j j) = 1 ∧ v (g.val j j) = 1 ∧ v (b.val j j - g.val j j) ≤ ρ
def ModEx : Prop := ∀ N : ℕ, ∃ D : (Fin N → ℤ) → ℕ, ∀ (I : Type) [Fintype I] [DecidableEq I] (a : I → Fin N → ℤ) (d : I → ℕ)
  (ξ : ∀ i, GL (Fin N) ℂ →* WeilDeligneTheory.Mat (d i) ℂ), (∀ i, DefiniteUnitaryGroup.IsHighestWeightRep (a i) (ξ i)) →
  ∃ m : PolynomialModel a (DefiniteUnitaryGroup.piHom fun i => (ξ i).comp (Pi.evalMonoidHom (fun _ => GL (Fin N) ℂ) i)), ∀ i, m.DegreeBoundedBy i (D (a i))
def HwD : Prop := ∀ (N d : ℕ) (a : Fin N → ℤ) (ξ ξ' : GL (Fin N) ℂ →* WeilDeligneTheory.Mat d ℂ), DefiniteUnitaryGroup.IsHighestWeightRep a ξ →
  (∀ g g' : GL (Fin N) ℂ, g'.val = (g⁻¹).valᵀ → ξ' g = ξ g') → DefiniteUnitaryGroup.IsHighestWeightRep (fun j => -a j.rev) ξ'
def ForallModels (P : ∀ (K : Type) [Field K] (v : AbsoluteValue K ℝ) (N : ℕ) (I κ : Type) [Fintype I] [DecidableEq I] [Fintype κ]
    [DecidableEq κ] (a : I → Fin N → ℤ) (σ : (I → GL (Fin N) K) →* Matrix κ κ K), PolynomialModel a σ → K → Prop) : Prop :=
  HoldsForAlgClosedNonarchFields fun K _ v => ∀ (N : ℕ) (I κ : Type) [Fintype I] [DecidableEq I] [Fintype κ] [DecidableEq κ] (a : I → Fin N → ℤ)
    (σ : (I → GL (Fin N) K) →* Matrix κ κ K) (m : PolynomialModel a σ) (s : K), 0 < v s → v s < 1 → P K v N I κ a σ m s
def Act : Prop := ForallModels fun K _ v N I κ _ _ _ _ a σ m s => ∀ (k d : I → GL (Fin N) K) (y : κ → K) (r : ℝ), 0 ≤ r →
  (∀ i, IwR v (v (s ^ 2)) (k i)) → Dom v d → m.Bd v (s ^ 2) y r → m.Bd v (s ^ 2) ((chB a d)⁻¹ • σ (k * d) *ᵥ y) r ∧
  ∀ i₀, (∀ j j', j < j' → v ((d i₀).val j j) ≤ v (s ^ 2) * v ((d i₀).val j' j')) →
    ∀ e, v (m.cf (s ^ 2) e ((chB a d)⁻¹ • σ (k * d) *ᵥ y)) ≤ v s ^ dgI i₀ e * r
def Jap : Prop := ForallModels fun K _ v N I κ _ _ _ _ a σ m s => ∀ (p Q : ℕ) (i₀ : I) (ε : ℝ), p.Prime → v (p : K) < 1 → 0 < ε →
  ∃ M : ℕ, ∀ (κ' : Type) [Fintype κ'] [DecidableEq κ'] (a' : I → Fin N → ℤ) (σ' : (I → GL (Fin N) K) →* Matrix κ' κ' K)
    (m' : PolynomialModel a' σ'), (∀ i, i ≠ i₀ → a' i = a i) → (∀ j, ((Q * p ^ M : ℕ) : ℤ) ∣ a' i₀ j - a i₀ j) →
    ∃ A : Matrix κ' κ K, ∀ y (r : ℝ), 0 ≤ r → m.Bd v (s ^ 2) y r →
      (∀ e, v (m'.cf (s ^ 2) e (A *ᵥ y) - m.cf (s ^ 2) e y) ≤ ε * r) ∧
      ∀ k d, IwQ v (s ^ 2) Q i₀ k → Dom v d →
        m'.Bd v (s ^ 2) ((chB a' d)⁻¹ • σ' (k * d) *ᵥ A *ᵥ y - A *ᵥ (chB a d)⁻¹ • σ (k * d) *ᵥ y) (ε * r)
def TT {G V : Type} [Group G] [AddCommMonoid V] (J : Finset G) (F : G → V) (x : G) : V := ∑ a ∈ J, F (x * a)
def Core : Prop := ForallModels fun K _ v N I κ _ _ _ _ a σ m s => ∀ (p Q : ℕ) (i₀ : I) (D : I → ℕ) (G Γ : Type) [Group G] [Group Γ]
  (j : Γ →* G) (U : Subgroup G) (β : G →* I → GL (Fin N) K) (J : Type) (JJ : J → Finset G) (d : J → I → GL (Fin N) K) (u : J)
  (F : G → κ → K) (t : J → K) (δ : ℝ), p.Prime → v (p : K) < 1 → 0 < δ →
  (∃ R : Finset G, ∀ g, ∃ γ, ∃ x ∈ R, ∃ w ∈ U, g = j γ * x * w) → (∀ γ g, g⁻¹ * j γ * g ∈ U → γ = 1) →
  (∀ w ∈ U, IwQ v (s ^ 2) Q i₀ (β w)) → (∀ b, Dom v (d b) ∧ ∀ x ∈ JJ b, ∃ k, IwQ v (s ^ 2) Q i₀ k ∧ β x = k * d b) →
  (∀ c c', c < c' → v ((d u i₀).val c c) ≤ v (s ^ 2) * v ((d u i₀).val c' c')) →
  (∀ (V : Type) [AddCommGroup V] (H : G → V), (∀ w ∈ U, ∀ g, H (g * w) = H g) → ∀ b,
    (∀ w ∈ U, ∀ g, TT (JJ b) H (g * w) = TT (JJ b) H g) ∧ ∀ b', TT (JJ b) (TT (JJ b') H) = TT (JJ b') (TT (JJ b) H)) →
  F ≠ 0 → (∀ γ g, F (j γ * g) = σ (β (j γ)) *ᵥ F g) → (∀ w ∈ U, ∀ g, F (g * w) = F g) → (∀ b, TT (JJ b) F = t b • F) → t u ≠ 0 →
  (∀ b, v (t b / chB a (d b)) ≤ 1) ∧
  ∃ M : ℕ, ∀ (κ' : Type) [Fintype κ'] [DecidableEq κ'] (a' : I → Fin N → ℤ) (σ' : (I → GL (Fin N) K) →* Matrix κ' κ' K)
    (m' : PolynomialModel a' σ'), (∀ i, i ≠ i₀ → a' i = a i ∧ m'.DegreeBoundedBy i (D i)) → (∀ c, ((Q * p ^ M : ℕ) : ℤ) ∣ a' i₀ c - a i₀ c) →
    ∃ (F' : G → κ' → K) (t' : J → K), F' ≠ 0 ∧ (∀ γ g, F' (j γ * g) = σ' (β (j γ)) *ᵥ F' g) ∧
      (∀ w ∈ U, ∀ g, F' (g * w) = F' g) ∧ (∀ b, TT (JJ b) F' = t' b • F') ∧
      ∀ b, v (t' b / chB a' (d b) - t b / chB a (d b)) ≤ δ
def ModelActionImplication : Prop := Gauss → Cell → Act
def ModelApproximationImplication : Prop := Gauss → Cell → Act → Jap
def PolynomialModelImplication : Prop := Det → Act → Jap → Core
end NonPolarizableAndCovers
end
end
section
set_option linter.unusedVariables false
noncomputable section
namespace NonPolarizableAndCovers
namespace FiniteDimensionCriterion
open DeterminantBound GoodBasis ApproximateFactors DeterminantConclusion

theorem fin_dim {K : Type} [Field K] {M I : Type} [AddCommGroup M] [Module K M] [Fintype I]
    (c : I → M →ₗ[K] K) (hc : ∀ x, (∀ i, c i x = 0) → x = 0) : FiniteDimensional K M := by
  have hinj : Function.Injective (LinearMap.pi c) := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro x hx
    exact hc x fun i => congrFun hx i
  exact Module.Finite.of_injective _ hinj

end FiniteDimensionCriterion

theorem det_holds : Det := by
  intro K _ _ v hv _ σ N η δ hσ0 hσ1 hη hδ
  set ρ := min (η / 2) (1 / 2) with hρ
  have hρ0 : 0 < ρ := lt_min (by positivity) (by norm_num)
  have hρ1 : ρ < 1 := lt_of_le_of_lt (min_le_right _ _) (by norm_num)
  obtain ⟨j0, hj0⟩ := exists_pow_lt_of_lt_one (by positivity : (0 : ℝ) < ρ ^ 2) hσ1
  have hj0' : σ ^ (j0 + 1) ≤ ρ ^ 2 :=
    (pow_le_pow_of_le_one hσ0.le hσ1.le (Nat.le_succ _)).trans hj0.le
  set δ' := min δ 1 with hδ'
  have hδ'0 : 0 < δ' := lt_min hδ one_pos
  have hδ'1 : δ' ≤ 1 := min_le_right _ _
  set η' := min η 1 with hη'
  have hη'0 : 0 < η' := lt_min hη one_pos
  have hη'1 : η' ≤ 1 := min_le_right _ _
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one (by positivity : (0 : ℝ) < δ' ^ (2 * N j0))
    (by norm_num : (1 / 2 : ℝ) < 1)
  set B0 := η' ^ (n + 1) * δ' ^ (2 * N j0) with hyp87
  have hB0 : 0 < B0 := by positivity
  have hρη : ρ ≤ η' / 2 := by
    rcases le_total η 1 with h | h
    · rw [hη', min_eq_left h]; exact min_le_left _ _
    · rw [hη', min_eq_right h]; exact min_le_right _ _
  have hB : ρ ^ (n + 1) < B0 := by
    have h1 : ρ ^ (n + 1) ≤ (η' / 2) ^ (n + 1) := pow_le_pow_left₀ hρ0.le hρη _
    have h2 : (1 / 2 : ℝ) ^ (n + 1) < δ' ^ (2 * N j0) :=
      lt_of_le_of_lt (pow_le_pow_of_le_one (by norm_num) (by norm_num) (Nat.le_succ n)) hn
    have h3 : (η' / 2) ^ (n + 1) = η' ^ (n + 1) * (1 / 2) ^ (n + 1) := by rw [← mul_pow]; ring
    have h4 : 0 < η' ^ (n + 1) := by positivity
    rw [hyp87]; nlinarith
  obtain ⟨j1, hj1⟩ := exists_pow_lt_of_lt_one hB0 hσ1
  refine ⟨B0 ^ (N j1 + 1) * η' / 2, by positivity, ?_⟩
  intro M _ _ I _ c deg J T u t f hc hN hcomm hT hTu hηu ht hf1 hfη hfε
  by_contra hno
  have far : ∀ x (s : J → K), x ≠ 0 → (∀ a, T a x = s a • x) → ∃ a, δ' < v (t a - s a) := by
    intro x s hx hs
    by_contra hn'
    push Not at hn'
    exact hno ⟨x, s, hx, hs, fun a => by
      rw [AbsoluteValue.map_sub]; exact (hn' a).trans (min_le_left _ _)⟩
  have := FiniteDimensionCriterion.fin_dim c hc
  have key := DeterminantConclusion.core hv c hc deg N hN T hcomm (fun a => hT a) u σ hσ0.le hσ1.le hTu t ht ρ hρ0 hρ1 j0 hj0'
    δ' hδ'0 hδ'1 η' hη'0 hη'1 ((min_le_left _ _).trans hηu) n hB j1 hj1.le far f _ (by positivity) hfε
  obtain ⟨i, hi⟩ := hfη
  have h1 := key i
  have h2 : (1 / B0) ^ (N j1 + 1) * (B0 ^ (N j1 + 1) * η' / 2) = η' / 2 := by
    rw [one_div, inv_pow]; field_simp
  rw [← hyp87, h2] at h1
  have h3 : η' ≤ η := min_le_left _ _
  linarith
end NonPolarizableAndCovers
end
end
section
open scoped Classical
set_option linter.unusedVariables false
noncomputable section
namespace NonPolarizableAndCovers
namespace GaussNormBounds

variable {K : Type} [Field K] {v : AbsoluteValue K ℝ}

theorem sum_bound (hv : IsNonarchimedean v) {α : Type} (s : Finset α) (f : α → K) {r : ℝ} (hr : 0 ≤ r)
    (h : ∀ a ∈ s, v (f a) ≤ r) : v (∑ a ∈ s, f a) ≤ r := by
  induction s using Finset.induction_on with
  | empty => simpa using hr
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (hv _ _).trans (max_le (h a (Finset.mem_insert_self _ _)) (ih fun b hb => h b (Finset.mem_insert_of_mem hb)))

theorem add_bound (hv : IsNonarchimedean v) {a b : K} {r : ℝ} (ha : v a ≤ r) (hb : v b ≤ r) : v (a + b) ≤ r :=
  (hv _ _).trans (max_le ha hb)

theorem sub_bound (hv : IsNonarchimedean v) {a b : K} {r : ℝ} (ha : v a ≤ r) (hb : v b ≤ r) : v (a - b) ≤ r := by
  rw [sub_eq_add_neg]
  exact add_bound hv ha (by rwa [AbsoluteValue.map_neg])

def absoluteValueValuationRing (hv : IsNonarchimedean v) : ValuationSubring K where
  carrier := {x | v x ≤ 1}
  mul_mem' := by
    intro a b ha hb
    change v (a * b) ≤ 1
    rw [map_mul]
    exact mul_le_one₀ ha (v.nonneg _) hb
  one_mem' := by simp
  add_mem' := fun ha hb => add_bound hv ha hb
  zero_mem' := by simp
  neg_mem' := by
    intro a ha
    simpa using ha
  mem_or_inv_mem' := by
    intro x
    rcases le_total (v x) 1 with h | h
    · exact Or.inl h
    · right
      change v x⁻¹ ≤ 1
      rw [map_inv₀]
      exact inv_le_one_of_one_le₀ h

theorem mem_absoluteValueValuationRing (hv : IsNonarchimedean v) (x : K) : x ∈ absoluteValueValuationRing hv ↔ v x ≤ 1 := Iff.rfl

theorem unit_of_abs (hv : IsNonarchimedean v) (w : absoluteValueValuationRing hv) (h : v (w : K) = 1) : IsUnit w := by
  have h0 : (w : K) ≠ 0 := by
    intro h0
    rw [h0] at h
    simp at h
  have hi : (w : K)⁻¹ ∈ absoluteValueValuationRing hv := by
    rw [mem_absoluteValueValuationRing, map_inv₀, h]
    simp
  exact IsUnit.of_mul_eq_one ⟨_, hi⟩ (Subtype.ext (by simp [h0]))

theorem abs_of_unit (hv : IsNonarchimedean v) (w : absoluteValueValuationRing hv) (h : IsUnit w) : v (w : K) = 1 := by
  obtain ⟨u, rfl⟩ := h
  have h1 : v ((u : absoluteValueValuationRing hv) : K) ≤ 1 := (u : absoluteValueValuationRing hv).2
  have h2 : v (((u⁻¹ : (absoluteValueValuationRing hv)ˣ) : absoluteValueValuationRing hv) : K) ≤ 1 := ((u⁻¹ : (absoluteValueValuationRing hv)ˣ) : absoluteValueValuationRing hv).2
  have h3 : v ((u : absoluteValueValuationRing hv) : K) * v (((u⁻¹ : (absoluteValueValuationRing hv)ˣ) : absoluteValueValuationRing hv) : K) = 1 := by
    rw [← map_mul, ← Subring.coe_mul, Units.mul_inv]
    simp
  nlinarith [v.nonneg ((u : absoluteValueValuationRing hv) : K), v.nonneg (((u⁻¹ : (absoluteValueValuationRing hv)ˣ) : absoluteValueValuationRing hv) : K)]

theorem infinite_res [IsAlgClosed K] (hv : IsNonarchimedean v) : Infinite (IsLocalRing.ResidueField (absoluteValueValuationRing hv)) := by
  by_contra hfin
  rw [not_infinite_iff_finite] at hfin
  have := Fintype.ofFinite (IsLocalRing.ResidueField (absoluteValueValuationRing hv))
  have hq : 1 < Fintype.card (IsLocalRing.ResidueField (absoluteValueValuationRing hv)) := Fintype.one_lt_card
  obtain ⟨n, hn⟩ : ∃ n, Fintype.card (IsLocalRing.ResidueField (absoluteValueValuationRing hv)) = n + 2 := ⟨_, (Nat.sub_add_cancel hq).symm⟩
  have hd : (Polynomial.X ^ (n + 2) - Polynomial.X - 1 : Polynomial K).degree ≠ 0 := by
    have : (Polynomial.X ^ (n + 2) - Polynomial.X - 1 : Polynomial K).natDegree = n + 2 := by compute_degree!
    intro h0
    have h3 : (Polynomial.X ^ (n + 2) - Polynomial.X - 1 : Polynomial K).natDegree = 0 :=
      Polynomial.natDegree_eq_of_degree_eq_some (by exact_mod_cast h0)
    omega
  obtain ⟨a, ha⟩ := IsAlgClosed.exists_root _ hd
  have ha' : a ^ (n + 2) = a + 1 := by
    simp only [Polynomial.IsRoot.def, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_one] at ha
    linear_combination ha
  have hle : v a ≤ 1 := by
    by_contra hgt
    push Not at hgt
    have h1 : v a ^ (n + 2) ≤ v a := by
      rw [← map_pow, ha']
      exact (hv _ _).trans (max_le le_rfl (by simpa using hgt.le))
    have h2 : v a ^ 2 ≤ v a ^ (n + 2) := pow_le_pow_right₀ hgt.le (by omega)
    nlinarith
  let a' : absoluteValueValuationRing hv := ⟨a, hle⟩
  have hA : a' ^ (n + 2) = a' + 1 := Subtype.ext (by simpa [a'] using ha')
  have hR := congrArg (IsLocalRing.residue (absoluteValueValuationRing hv)) hA
  simp only [map_pow, map_add, map_one] at hR
  rw [← hn, FiniteField.pow_card] at hR
  simp at hR

theorem hom_eval {R T σ : Type} [CommRing R] [CommRing T] (f : R →+* T) (y : σ → R) (Q : MvPolynomial σ R) :
    f (MvPolynomial.eval y Q) = MvPolynomial.eval (fun s => f (y s)) (MvPolynomial.map f Q) := by
  rw [MvPolynomial.eval_map, ← MvPolynomial.eval₂_id, MvPolynomial.eval₂_comp_left]
  simp [Function.comp_def]

theorem core [IsAlgClosed K] (hv : IsNonarchimedean v) {S : Type} (P : MvPolynomial S K) (h : ∀ e, v (P.coeff e) ≤ 1)
    (e0 : S →₀ ℕ) (h0 : v (P.coeff e0) = 1) :
    ∃ x : S → K, (∀ s, v (x s) ≤ 1) ∧ v (MvPolynomial.eval x P) = 1 := by
  have hP : P ∈ Set.range (MvPolynomial.map (R := absoluteValueValuationRing hv) (σ := S) (absoluteValueValuationRing hv).subtype) := by
    rw [MvPolynomial.mem_range_map_iff_coeffs_subset]
    intro c hc
    obtain ⟨e, -, rfl⟩ := CompatibilityTheory.MvPolynomial.mem_coeffs_iff.1 hc
    exact ⟨⟨_, h e⟩, rfl⟩
  obtain ⟨Q, rfl⟩ := hP
  have := infinite_res hv
  have hne : MvPolynomial.map (IsLocalRing.residue (absoluteValueValuationRing hv)) Q ≠ 0 := by
    intro hz
    have hc := congrArg (MvPolynomial.coeff e0) hz
    rw [CompatibilityTheory.MvPolynomial.coeff_map, CompatibilityTheory.MvPolynomial.coeff_zero] at hc
    rw [CompatibilityTheory.MvPolynomial.coeff_map] at h0
    have hu := unit_of_abs hv (MvPolynomial.coeff e0 Q) h0
    exact (IsLocalRing.residue_eq_zero_iff _).1 hc |> fun hm => (IsLocalRing.mem_maximalIdeal _).1 hm hu
  obtain ⟨xb, hxb⟩ : ∃ xb, MvPolynomial.eval xb (MvPolynomial.map (IsLocalRing.residue (absoluteValueValuationRing hv)) Q) ≠ 0 := by
    by_contra hall
    push Not at hall
    exact hne (MvPolynomial.funext fun x => by simpa using hall x)
  choose y hy using fun s => IsLocalRing.residue_surjective (xb s)
  refine ⟨fun s => (y s : K), fun s => (y s).2, ?_⟩
  have e1 := hom_eval (absoluteValueValuationRing hv).subtype y Q
  have e2 := hom_eval (IsLocalRing.residue (absoluteValueValuationRing hv)) y Q
  have e3 : (fun s => IsLocalRing.residue (absoluteValueValuationRing hv) (y s)) = xb := funext hy
  rw [e3] at e2
  change _ = MvPolynomial.eval (fun s => (y s : K)) _ at e1
  rw [← e1]
  apply abs_of_unit hv
  by_contra hnu
  exact hxb (e2 ▸ (IsLocalRing.residue_eq_zero_iff _).2 ((IsLocalRing.mem_maximalIdeal _).2 hnu))

end GaussNormBounds
end NonPolarizableAndCovers
end
end
section
open scoped Classical
set_option linter.unusedVariables false
noncomputable section
namespace NonPolarizableAndCovers
namespace GaussNormSupremum
open GaussNormBounds

variable {K : Type} [Field K] {v : AbsoluteValue K ℝ}

def scale₃ {S : Type} [Fintype S] (ρ : S → K) (P : MvPolynomial S K) : MvPolynomial S K :=
  ∑ e ∈ P.support, MvPolynomial.monomial e (P.coeff e * ∏ s, ρ s ^ e s)

theorem coeff_scaleVariables₂ {S : Type} [Fintype S] (ρ : S → K) (P : MvPolynomial S K) (e : S →₀ ℕ) :
    (scale₃ ρ P).coeff e = P.coeff e * ∏ s, ρ s ^ e s := by
  rw [scale₃, CompatibilityTheory.MvPolynomial.coeff_sum]
  simp only [CompatibilityTheory.MvPolynomial.coeff_monomial]
  rw [Finset.sum_ite_eq']
  split_ifs with h
  · rfl
  · rw [CompatibilityTheory.MvPolynomial.notMem_support_iff.1 h, zero_mul]

theorem eval_scale₂ {S : Type} [Fintype S] (ρ x : S → K) (P : MvPolynomial S K) :
    MvPolynomial.eval x (scale₃ ρ P) = MvPolynomial.eval (fun s => ρ s * x s) P := by
  rw [scale₃, map_sum, MvPolynomial.eval_eq']
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [MvPolynomial.eval_monomial, Finsupp.prod_fintype _ _ (by simp), mul_assoc, ← Finset.prod_mul_distrib]
  simp only [mul_pow]

theorem sup_le_gauss (hv : IsNonarchimedean v) {S : Type} [Fintype S] (ρ : S → K) (P : MvPolynomial S K) (r : ℝ) (hr : 0 ≤ r)
    (H : ∀ e : S →₀ ℕ, v (P.coeff e * ∏ s, ρ s ^ e s) ≤ r) (x : S → K) (hx : ∀ s, v (x s) ≤ v (ρ s)) :
    v (MvPolynomial.eval x P) ≤ r := by
  rw [CompatibilityTheory.MvPolynomial.eval_eq']
  refine sum_bound hv _ _ hr fun e _ => (le_trans ?_ (H e))
  simp only [map_mul, map_prod, map_pow]
  refine mul_le_mul_of_nonneg_left ?_ (v.nonneg _)
  exact Finset.prod_le_prod₀ (fun s _ => pow_nonneg (v.nonneg _) _) fun s _ => pow_le_pow_left₀ (v.nonneg _) (hx s) _

theorem gauss_le_sup [IsAlgClosed K] (hv : IsNonarchimedean v) {S : Type} [Fintype S] (ρ : S → K) (P : MvPolynomial S K) (r : ℝ)
    (hr : 0 ≤ r) (H : ∀ x : S → K, (∀ s, v (x s) ≤ v (ρ s)) → v (MvPolynomial.eval x P) ≤ r) (e : S →₀ ℕ) :
    v (P.coeff e * ∏ s, ρ s ^ e s) ≤ r := by
  rw [← coeff_scaleVariables₂]
  by_cases hR : scale₃ ρ P = 0
  · rw [hR]
    simp [hr]
  obtain ⟨e0, he0, hmax⟩ := Finset.exists_max_image (scale₃ ρ P).support (fun e => v ((scale₃ ρ P).coeff e))
    (Finset.nonempty_of_ne_empty (by rwa [Ne, MvPolynomial.support_eq_empty]))
  have hc : (scale₃ ρ P).coeff e0 ≠ 0 := CompatibilityTheory.MvPolynomial.mem_support_iff.1 he0
  have hvc : 0 < v ((scale₃ ρ P).coeff e0) := v.pos hc
  have hall : ∀ e, v ((scale₃ ρ P).coeff e) ≤ v ((scale₃ ρ P).coeff e0) := by
    intro e
    by_cases he : e ∈ (scale₃ ρ P).support
    · exact hmax e he
    · rw [CompatibilityTheory.MvPolynomial.notMem_support_iff.1 he]
      simpa using hvc.le
  obtain ⟨x, hx, hx1⟩ := core hv (MvPolynomial.C ((scale₃ ρ P).coeff e0)⁻¹ * scale₃ ρ P)
    (fun e => by
      rw [CompatibilityTheory.MvPolynomial.coeff_C_mul, map_mul, map_inv₀, inv_mul_le_iff₀ hvc, mul_one]
      exact hall e)
    e0 (by
      rw [CompatibilityTheory.MvPolynomial.coeff_C_mul, inv_mul_cancel₀ hc]
      exact v.map_one)
  rw [map_mul, MvPolynomial.eval_C, map_mul, map_inv₀, inv_mul_eq_one₀ hvc.ne'] at hx1
  refine (hall e).trans ?_
  rw [hx1, eval_scale₂]
  refine H _ fun s => ?_
  rw [map_mul]
  exact mul_le_of_le_one_right (v.nonneg _) (hx s)

end GaussNormSupremum
end NonPolarizableAndCovers
end
end
section
open scoped Matrix Classical
set_option linter.unusedVariables false
noncomputable section
namespace NonPolarizableAndCovers
namespace GaussBlockDecompositionNearOne
open GaussNormBounds

variable {K : Type} [Field K] {v : AbsoluteValue K ℝ}

theorem one_of_near (hv : IsNonarchimedean v) {a b : K} (ha : v a = 1) (h : v (b - a) < 1) : v b = 1 := by
  have h1 : v b ≤ 1 := by
    have := add_bound hv ha.le h.le
    simpa using this
  refine le_antisymm h1 ?_
  by_contra hlt
  push Not at hlt
  have e : b - (b - a) = a := by ring
  have h2 := (max_lt hlt h)
  have h3 : v (b - (b - a)) ≤ max (v b) (v (b - a)) := sub_bound hv (le_max_left _ _) (le_max_right _ _)
  rw [e, ha] at h3
  exact absurd h3 (not_le.2 h2)

theorem perm_lt {N : ℕ} (σ : Equiv.Perm (Fin N)) (h : σ ≠ 1) : ∃ i, i < σ i := by
  by_contra hc
  push Not at hc
  have hs : ∑ i, ((σ i : Fin N) : ℕ) = ∑ i : Fin N, (i : ℕ) := Equiv.sum_comp σ fun i : Fin N => (i : ℕ)
  have hall := (Finset.sum_eq_sum_iff_of_le (s := Finset.univ) (f := fun i => ((σ i : Fin N) : ℕ)) (g := fun i : Fin N => (i : ℕ))
    fun i _ => Fin.le_def.1 (hc i)).1 hs
  exact h (Equiv.ext fun i => Fin.ext (hall i (Finset.mem_univ i)))

theorem term_le {N : ℕ} (M : Matrix (Fin N) (Fin N) K) (h1 : ∀ a b, v (M a b) ≤ 1) (σ : Equiv.Perm (Fin N)) (i : Fin N) {c : ℝ}
    (hc : v (M (σ i) i) ≤ c) : v (∏ k, M (σ k) k) ≤ c := by
  rw [map_prod, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
  refine le_trans ?_ hc
  refine mul_le_of_le_one_right (v.nonneg _) ?_
  exact Finset.prod_le_one₀ (fun k _ => v.nonneg _) fun k _ => h1 _ _

theorem diag_one (hv : IsNonarchimedean v) {N : ℕ} {ρ : ℝ} (hρ : ρ < 1) (M : Matrix (Fin N) (Fin N) K) (h1 : ∀ a b, v (M a b) ≤ 1)
    (hl : ∀ a b, b < a → v (M a b) ≤ ρ) (hdet : v M.det = 1) (j : Fin N) : v (M j j) = 1 := by
  refine le_antisymm (h1 j j) ?_
  by_contra hlt
  push Not at hlt
  have hc : max ρ (v (M j j)) < 1 := max_lt hρ hlt
  have hc0 : 0 ≤ max ρ (v (M j j)) := (v.nonneg _).trans (le_max_right _ _)
  have : v M.det ≤ max ρ (v (M j j)) := by
    rw [Matrix.det_apply']
    refine sum_bound hv _ _ hc0 fun σ _ => ?_
    have hs : v (((Equiv.Perm.sign σ : ℤˣ) : ℤ) : K) = 1 := by
      rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]
    rw [map_mul, hs, one_mul]
    by_cases h : σ = 1
    · subst h
      exact term_le M h1 1 j (by simp)
    · obtain ⟨i, hi⟩ := perm_lt σ h
      exact term_le M h1 σ i ((hl _ _ hi).trans (le_max_left _ _))
  rw [hdet] at this
  exact absurd this (not_le.2 hc)

def blk {N : ℕ} (A : Matrix (Fin N) (Fin N) K) (u w : Fin N → K) (d : K) : Matrix (Fin (N + 1)) (Fin (N + 1)) K :=
  fun a c => Fin.lastCases (motive := fun _ => K) (Fin.lastCases (motive := fun _ => K) d w c)
    (fun i => Fin.lastCases (motive := fun _ => K) (u i) (fun j => A i j) c) a

section blocks
variable {N : ℕ} (A : Matrix (Fin N) (Fin N) K) (u w : Fin N → K) (d : K) (i j : Fin N)
theorem blk_last_last : blk A u w d (Fin.last N) (Fin.last N) = d := by simp [blk]
theorem blk_lc : blk A u w d (Fin.last N) j.castSucc = w j := by simp [blk]
theorem blk_cl : blk A u w d i.castSucc (Fin.last N) = u i := by simp [blk]
theorem blk_cc : blk A u w d i.castSucc j.castSucc = A i j := by simp [blk]
end blocks

theorem dec (hv : IsNonarchimedean v) {ρ : ℝ} (h0 : 0 ≤ ρ) (h1 : ρ < 1) : ∀ (N : ℕ) (h : Matrix (Fin N) (Fin N) K),
    (∀ a b, v (h a b) ≤ 1) → (∀ a b, b < a → v (h a b) ≤ ρ) → (∀ a, v (h a a) = 1) →
    ∃ B L : Matrix (Fin N) (Fin N) K, h = B * L ∧ (∀ a b, b < a → B a b = 0) ∧ (∀ a b, a < b → L a b = 0) ∧
      (∀ a, L a a = 1) ∧ (∀ a b, b < a → v (L a b) ≤ ρ) ∧ ∀ j, v (B j j - h j j) ≤ ρ := by
  intro N
  induction N with
  | zero =>
    intro h _ _ _
    exact ⟨1, 1, Subsingleton.elim _ _, fun a => a.elim0, fun a => a.elim0, fun a => a.elim0, fun a => a.elim0, fun a => a.elim0⟩
  | succ N ih =>
    intro h hb hl hd
    have hd1 : v (h (Fin.last N) (Fin.last N)) = 1 := hd _
    have hw : ∀ j : Fin N, v (h (Fin.last N) j.castSucc / h (Fin.last N) (Fin.last N)) ≤ ρ := by
      intro j
      rw [map_div₀, hd1, div_one]
      exact hl _ _ (Fin.castSucc_lt_last j)
    have ht : ∀ i j : Fin N, v (h i.castSucc (Fin.last N) * (h (Fin.last N) j.castSucc / h (Fin.last N) (Fin.last N))) ≤ ρ := by
      intro i j
      rw [map_mul]
      exact (mul_le_of_le_one_left (v.nonneg _) (hb _ _)).trans (hw j)
    obtain ⟨B, L, hBL, hB, hLu, hL1, hLl, hBd⟩ := ih
      (fun i j => h i.castSucc j.castSucc - h i.castSucc (Fin.last N) * (h (Fin.last N) j.castSucc / h (Fin.last N) (Fin.last N)))
      (fun a b => sub_bound hv (hb _ _) ((ht a b).trans h1.le))
      (fun a b hab => sub_bound hv (hl _ _ (Fin.castSucc_lt_castSucc_iff.2 hab)) (ht a b))
      (fun a => one_of_near hv (hd a.castSucc) (by
        rw [sub_sub_cancel_left, AbsoluteValue.map_neg]
        exact (ht a a).trans_lt h1))
    refine ⟨blk B (fun i => h i.castSucc (Fin.last N)) 0 (h (Fin.last N) (Fin.last N)),
      blk L 0 (fun j => h (Fin.last N) j.castSucc / h (Fin.last N) (Fin.last N)) 1, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · have hne : h (Fin.last N) (Fin.last N) ≠ 0 := by
        intro h'
        rw [h'] at hd1
        simp at hd1
      ext a c
      rw [Matrix.mul_apply, Fin.sum_univ_castSucc]
      refine Fin.lastCases ?_ (fun i => ?_) a
      · refine Fin.lastCases ?_ (fun j => ?_) c
        · simp [blk_last_last, blk_lc, blk_cl, blk_cc]
        · simp [blk_last_last, blk_lc, blk_cl, blk_cc, mul_div_cancel₀ _ hne]
      · refine Fin.lastCases ?_ (fun j => ?_) c
        · simp [blk_last_last, blk_lc, blk_cl, blk_cc]
        · have e := congrFun (congrFun hBL i) j
          rw [Matrix.mul_apply] at e
          simp only [blk_cc, blk_cl, blk_lc]
          rw [← e]
          ring
    · intro a c
      refine Fin.lastCases ?_ (fun i => ?_) a
      · refine Fin.lastCases ?_ (fun j => ?_) c
        · exact fun h' => absurd h' (lt_irrefl _)
        · simp [blk_last_last, blk_lc, blk_cl, blk_cc]
      · refine Fin.lastCases ?_ (fun j => ?_) c
        · exact fun h' => absurd h' (not_lt.2 (Fin.le_last _))
        · intro h'
          simpa [blk_last_last, blk_lc, blk_cl, blk_cc] using hB i j (Fin.castSucc_lt_castSucc_iff.1 h')
    · intro a c
      refine Fin.lastCases ?_ (fun i => ?_) a
      · exact fun h' => absurd h' (not_lt.2 (Fin.le_last _))
      · refine Fin.lastCases ?_ (fun j => ?_) c
        · simp [blk_last_last, blk_lc, blk_cl, blk_cc]
        · intro h'
          simpa [blk_last_last, blk_lc, blk_cl, blk_cc] using hLu i j (Fin.castSucc_lt_castSucc_iff.1 h')
    · intro a
      refine Fin.lastCases ?_ (fun i => ?_) a
      · simp [blk_last_last, blk_lc, blk_cl, blk_cc]
      · simpa [blk_last_last, blk_lc, blk_cl, blk_cc] using hL1 i
    · intro a c
      refine Fin.lastCases ?_ (fun i => ?_) a
      · refine Fin.lastCases ?_ (fun j => ?_) c
        · exact fun h' => absurd h' (lt_irrefl _)
        · intro _
          simpa [blk_last_last, blk_lc, blk_cl, blk_cc] using hw j
      · refine Fin.lastCases ?_ (fun j => ?_) c
        · exact fun h' => absurd h' (not_lt.2 (Fin.le_last _))
        · intro h'
          simpa [blk_last_last, blk_lc, blk_cl, blk_cc] using hLl i j (Fin.castSucc_lt_castSucc_iff.1 h')
    · intro j
      refine Fin.lastCases ?_ (fun i => ?_) j
      · simpa [blk_last_last, blk_lc, blk_cl, blk_cc] using h0
      · simp only [blk_cc]
        have e : B i i - h i.castSucc i.castSucc = (B i i - (h i.castSucc i.castSucc - h i.castSucc (Fin.last N) *
            (h (Fin.last N) i.castSucc / h (Fin.last N) (Fin.last N)))) - h i.castSucc (Fin.last N) *
            (h (Fin.last N) i.castSucc / h (Fin.last N) (Fin.last N)) := by ring
        rw [e]
        exact sub_bound hv (hBd i) (ht i i)

end GaussBlockDecompositionNearOne
end NonPolarizableAndCovers
end
end
section
open scoped Matrix Classical
set_option linter.unusedVariables false
noncomputable section
namespace NonPolarizableAndCovers
namespace GaussBigCellNeighbourhood
open GaussNormBounds GaussBlockDecompositionNearOne

variable {K : Type} [Field K] {v : AbsoluteValue K ℝ}

theorem near_one {N : ℕ} {ρ : ℝ} (h0 : 0 ≤ ρ) (x : Low N → K) (hx : ∀ q, v (x q) ≤ ρ) (a k : Fin N) :
    v ((lowerUnipotentMatrix x - 1) a k) ≤ ρ := by
  rw [Matrix.sub_apply]
  by_cases h : k < a
  · have e : (1 : Matrix (Fin N) (Fin N) K) a k = 0 := Matrix.one_apply_ne h.ne'
    rw [e, sub_zero]
    simpa [lowerUnipotentMatrix, h] using hx ⟨(a, k), h⟩
  · by_cases h' : a = k
    · subst h'
      simpa [lowerUnipotentMatrix] using h0
    · have e : (1 : Matrix (Fin N) (Fin N) K) a k = 0 := Matrix.one_apply_ne h'
      simpa [lowerUnipotentMatrix, h, h', e] using h0

theorem near_g (hv : IsNonarchimedean v) {N : ℕ} {ρ : ℝ} (h0 : 0 ≤ ρ) (x : Low N → K) (hx : ∀ q, v (x q) ≤ ρ)
    (g : Matrix (Fin N) (Fin N) K) (hg : ∀ a b, v (g a b) ≤ 1) (a c : Fin N) : v ((lowerUnipotentMatrix x * g) a c - g a c) ≤ ρ := by
  have e : (lowerUnipotentMatrix x * g) a c - g a c = ((lowerUnipotentMatrix x - 1) * g) a c := by
    rw [Matrix.sub_mul, Matrix.one_mul, Matrix.sub_apply]
  rw [e, Matrix.mul_apply]
  refine sum_bound hv _ _ h0 fun k _ => ?_
  rw [map_mul]
  exact (mul_le_of_le_one_right (v.nonneg _) (hg _ _)).trans (near_one h0 x hx a k)

theorem lowerUnipotentMatrix_entries_eq {N : ℕ} (L : Matrix (Fin N) (Fin N) K) (hu : ∀ a b, a < b → L a b = 0) (h1 : ∀ a, L a a = 1) :
    lowerUnipotentMatrix (fun q : Low N => L q.1.1 q.1.2) = L := by
  ext a c
  by_cases h : c < a
  · simp [lowerUnipotentMatrix, h]
  · by_cases h' : a = c
    · subst h'
      simp [lowerUnipotentMatrix, h1]
    · have : a < c := lt_of_le_of_ne (not_lt.1 h) h'
      simp [lowerUnipotentMatrix, h, h', hu a c this]

theorem cell_of (hv : IsNonarchimedean v) (N : ℕ) (ρ : ℝ) (g : GL (Fin N) K) (x : Low N → K) (h0 : 0 ≤ ρ) (h1 : ρ < 1)
    (hI : IwR v ρ g) (hx : ∀ q, v (x q) ≤ ρ) :
    ∃ (b : GL (Fin N) K) (x' : Low N → K), nbG x * g = b * nbG x' ∧ b.val.BlockTriangular id ∧
      (∀ q, v (x' q) ≤ ρ) ∧ ∀ j, v (b.val j j) = 1 ∧ v (g.val j j) = 1 ∧ v (b.val j j - g.val j j) ≤ ρ := by
  obtain ⟨hb, hdet, hl⟩ := hI
  have hgd := diag_one hv h1 g.val hb hl hdet
  have hn := near_g hv h0 x hx g.val hb
  have hh : ∀ a c, (lowerUnipotentMatrix x * g.val) a c = g.val a c + ((lowerUnipotentMatrix x * g.val) a c - g.val a c) := fun a c => by ring
  have hd : ∀ a, v ((lowerUnipotentMatrix x * g.val) a a) = 1 := fun a => one_of_near hv (hgd a) ((hn a a).trans_lt h1)
  obtain ⟨B, L, hBL, hB, hLu, hL1, hLl, hBd⟩ := dec hv h0 h1 N (lowerUnipotentMatrix x * g.val)
    (fun a c => by
      rw [hh]
      exact add_bound hv (hb a c) ((hn a c).trans h1.le))
    (fun a c hac => by
      rw [hh]
      exact add_bound hv (hl a c hac) (hn a c))
    hd
  have hL := lowerUnipotentMatrix_entries_eq L hLu hL1
  have hdB : B.det = g.val.det := by
    have := congrArg Matrix.det hBL
    rw [Matrix.det_mul, Matrix.det_mul, det_lowerUnipotentMatrix, one_mul, ← hL, det_lowerUnipotentMatrix, mul_one] at this
    exact this.symm
  have hne : B.det ≠ 0 := by
    intro hz
    have hz' : g.val.det = 0 := hdB.symm.trans hz
    rw [hz', map_zero] at hdet
    exact zero_ne_one hdet
  refine ⟨Matrix.GeneralLinearGroup.mkOfDetNeZero B hne, fun q => L q.1.1 q.1.2, ?_, ?_, ?_, ?_⟩
  · apply Units.ext
    change lowerUnipotentMatrix x * g.val = B * lowerUnipotentMatrix (fun q : Low N => L q.1.1 q.1.2)
    rw [hL]
    exact hBL
  · intro a c hac
    exact hB a c hac
  · intro q
    exact hLl _ _ q.2
  · intro j
    have hbj : B j j - g.val j j = (B j j - (lowerUnipotentMatrix x * g.val) j j) + ((lowerUnipotentMatrix x * g.val) j j - g.val j j) := by ring
    refine ⟨?_, hgd j, ?_⟩
    · exact one_of_near hv (hd j) ((hBd j).trans_lt h1)
    · change v (B j j - g.val j j) ≤ ρ
      rw [hbj]
      exact add_bound hv (hBd j) (hn j j)

end GaussBigCellNeighbourhood
end NonPolarizableAndCovers
end
end
section
namespace NonPolarizableAndCovers

theorem gauss_holds : NonPolarizableAndCovers.Gauss := by
  intro K _ _ v hv _ S _ ρ P r _ hr
  exact ⟨GaussNormSupremum.gauss_le_sup hv ρ P r hr, fun H x hx => GaussNormSupremum.sup_le_gauss hv ρ P r hr H x hx⟩

theorem cell_holds : NonPolarizableAndCovers.Cell := by
  intro K _ _ v hv _ N ρ g x h0 h1 hI hx
  exact GaussBigCellNeighbourhood.cell_of hv N ρ g x h0 h1 hI hx

end NonPolarizableAndCovers
end
section
open scoped Matrix Classical
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace NonPolarizableAndCovers
namespace CellActionBound
variable {K : Type} [Field K] {N : ℕ} {I κ : Type} [Fintype I] [DecidableEq I] [Fintype κ] [DecidableEq κ]

def IwahoriCellDecompositionAt (v : AbsoluteValue K ℝ) : Prop := ∀ (N : ℕ) (ρ : ℝ) (g : GL (Fin N) K) (x : Low N → K), 0 ≤ ρ → ρ < 1 → IwR v ρ g →
  (∀ q, v (x q) ≤ ρ) → ∃ (b : GL (Fin N) K) (x' : Low N → K), nbG x * g = b * nbG x' ∧ b.val.BlockTriangular id ∧
    (∀ q, v (x' q) ≤ ρ) ∧ ∀ j, v (b.val j j) = 1 ∧ v (g.val j j) = 1 ∧ v (b.val j j - g.val j j) ≤ ρ
def GaussV (v : AbsoluteValue K ℝ) : Prop := ∀ (S : Type) [Fintype S] (ρ : S → K) (P : MvPolynomial S K) (r : ℝ), (∀ s, ρ s ≠ 0) → 0 ≤ r →
  ((∀ x : S → K, (∀ s, v (x s) ≤ v (ρ s)) → v (MvPolynomial.eval x P) ≤ r) ↔
    ∀ e : S →₀ ℕ, v (P.coeff e * ∏ s, ρ s ^ e s) ≤ r)

theorem diag_ne (g : GL (Fin N) K) (h : g.val.IsDiag) (j : Fin N) : g.val j j ≠ 0 := by
  intro h0
  have hd : g.val.det ≠ 0 := ((Matrix.isUnit_iff_isUnit_det _).1 g.isUnit).ne_zero
  apply hd
  apply Matrix.det_eq_zero_of_row_eq_zero j
  intro c
  by_cases hc : j = c
  · rw [← hc]; exact h0
  · exact h hc

theorem mul_diag_entry {D : Matrix (Fin N) (Fin N) K} (M : Matrix (Fin N) (Fin N) K) (h : D.IsDiag) (a b : Fin N) :
    (M * D) a b = M a b * D b b := by
  have hD : D = Matrix.diagonal fun j => D j j := h.diagonal_diag.symm
  rw [hD, Matrix.mul_diagonal]
  simp

theorem diag_mul_entry {D : Matrix (Fin N) (Fin N) K} (M : Matrix (Fin N) (Fin N) K) (h : D.IsDiag) (a b : Fin N) :
    (D * M) a b = D a a * M a b := by
  have hD : D = Matrix.diagonal fun j => D j j := h.diagonal_diag.symm
  rw [hD, Matrix.diagonal_mul]
  simp

def cjV (d : I → GL (Fin N) K) (x : Var I N → K) : Var I N → K :=
  fun q => ((d q.1).val q.2.1.1 q.2.1.1)⁻¹ * x q * (d q.1).val q.2.1.2 q.2.1.2

theorem nbP_mul_diagonal (d : I → GL (Fin N) K) (hd : ∀ i, (d i).val.IsDiag) (x : Var I N → K) :
    nbP x * d = d * nbP (cjV d x) := by
  funext i
  apply Units.ext
  show (lowerUnipotentMatrix fun q => x (i, q)) * (d i).val = (d i).val * (lowerUnipotentMatrix fun q => cjV d x (i, q))
  ext a b
  rw [mul_diag_entry _ (hd i), diag_mul_entry _ (hd i)]
  have ha := diag_ne (d i) (hd i) a
  by_cases h : b < a
  · simp only [lowerUnipotentMatrix, Matrix.of_apply, dif_pos h, cjV]
    field_simp
  · by_cases h' : a = b
    · subst h'
      simp [lowerUnipotentMatrix]
    · simp [lowerUnipotentMatrix, h, h']

theorem iwR_mono {v : AbsoluteValue K ℝ} {ρ ρ' : ℝ} (h : ρ ≤ ρ') {g : GL (Fin N) K} (hg : IwR v ρ g) : IwR v ρ' g :=
  ⟨hg.1, hg.2.1, fun a b hab => (hg.2.2 a b hab).trans h⟩

theorem cell_pi {v : AbsoluteValue K ℝ} (hC : IwahoriCellDecompositionAt v) (τ : I → ℝ) (h0 : ∀ i, 0 ≤ τ i) (h1 : ∀ i, τ i < 1)
    (k : I → GL (Fin N) K) (hk : ∀ i, IwR v (τ i) (k i)) (x : Var I N → K) (hx : ∀ i q, v (x (i, q)) ≤ τ i) :
    ∃ (b : I → GL (Fin N) K) (x' : Var I N → K), nbP x * k = b * nbP x' ∧ (∀ i, (b i).val.BlockTriangular id) ∧
      (∀ i q, v (x' (i, q)) ≤ τ i) ∧
      ∀ i j, v ((b i).val j j) = 1 ∧ v ((k i).val j j) = 1 ∧ v ((b i).val j j - (k i).val j j) ≤ τ i := by
  choose b x' h using fun i => hC N (τ i) (k i) (fun q => x (i, q)) (h0 i) (h1 i) (hk i) (hx i)
  refine ⟨b, fun q => x' q.1 q.2, ?_, fun i => (h i).2.1, fun i q => (h i).2.2.1 q, fun i j => (h i).2.2.2 j⟩
  funext i
  exact (h i).1

theorem chB_ne_zero_of_diag_ne_zero (a : I → Fin N → ℤ) (d : I → GL (Fin N) K) (h : ∀ i j, (d i).val j j ≠ 0) : chB a d ≠ 0 := by
  unfold chB
  exact Finset.prod_ne_zero_iff.2 fun i _ => Finset.prod_ne_zero_iff.2 fun j _ => zpow_ne_zero _ (h i j)

theorem abs_chB_eq_one (v : AbsoluteValue K ℝ) (a : I → Fin N → ℤ) (b : I → GL (Fin N) K) (h : ∀ i j, v ((b i).val j j) = 1) :
    v (chB a b) = 1 := by
  unfold chB
  simp [map_prod, map_zpow₀, h]

variable {a : I → Fin N → ℤ} {σ : (I → GL (Fin N) K) →* Matrix κ κ K}

theorem diag_tri {g : GL (Fin N) K} (h : g.val.IsDiag) : g.val.BlockTriangular id :=
  fun i j hij => h (ne_of_gt hij)

theorem eval_move (m : PolynomialModel a σ) {k d b : I → GL (Fin N) K} {x x' : Var I N → K} (h1 : nbP x * k = b * nbP x')
    (hb : ∀ i, (b i).val.BlockTriangular id) (hd : ∀ i, (d i).val.IsDiag) (y : κ → K) :
    MvPolynomial.eval x (m.Φ ((chB a d)⁻¹ • σ (k * d) *ᵥ y)) = chB a b * MvPolynomial.eval (cjV d x') (m.Φ y) := by
  have h0 : chB a d ≠ 0 := chB_ne_zero_of_diag_ne_zero a d fun i j => diag_ne _ (hd i) j
  have hg : nbP x * (k * d) = b * d * nbP (cjV d x') := by
    rw [← mul_assoc, h1, mul_assoc, nbP_mul_diagonal d hd, mul_assoc]
  rw [m.ev, m.ev, Matrix.mulVec_smul, Matrix.mulVec_mulVec, ← map_mul, hg, dotProduct_smul, map_mul,
    ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, map_mul, ← Matrix.vecMul_vecMul, m.borel₂ b hb,
    Matrix.smul_vecMul, m.borel₂ d fun i => diag_tri (hd i)]
  simp only [smul_dotProduct, smul_eq_mul]
  field_simp

theorem eval_unip (m : PolynomialModel a σ) {n b : I → GL (Fin N) K} {x x' : Var I N → K} (h1 : nbP x * n = b * nbP x')
    (hb : ∀ i, (b i).val.BlockTriangular id) :
    MvPolynomial.eval x (m.Φ (σ n *ᵥ m.lo)) = chB a b := by
  rw [m.ev, Matrix.mulVec_mulVec, ← map_mul, h1, map_mul, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, m.borel₂ b hb,
    smul_dotProduct, m.one]
  simp

theorem gauss_const {v : AbsoluteValue K ℝ} (hG : GaussV v) (π : K) (hπ : π ≠ 0) (P : MvPolynomial (Var I N) K) (r : ℝ)
    (hr : 0 ≤ r) : (∀ x : Var I N → K, (∀ q, v (x q) ≤ v π) → v (MvPolynomial.eval x P) ≤ r) ↔
      ∀ e : Var I N →₀ ℕ, v (P.coeff e * π ^ (∑ q, e q)) ≤ r := by
  have := hG (Var I N) (fun _ => π) P r (fun _ => hπ) hr
  simpa only [Finset.prod_pow_eq_pow_sum] using this

theorem bd_iff {v : AbsoluteValue K ℝ} (hG : GaussV v) (m : PolynomialModel a σ) (π : K) (hπ : π ≠ 0) (y : κ → K) (r : ℝ) (hr : 0 ≤ r) :
    m.Bd v π y r ↔ ∀ x : Var I N → K, (∀ q, v (x q) ≤ v π) → v (MvPolynomial.eval x (m.Φ y)) ≤ r :=
  (gauss_const hG π hπ (m.Φ y) r hr).symm

theorem abs_cjV_le (v : AbsoluteValue K ℝ) (π : K) (τ : I → ℝ) (d : I → GL (Fin N) K) (hd : ∀ i, (d i).val.IsDiag)
    (hs : ∀ i j j', j < j' → τ i * v ((d i).val j j) ≤ v π * v ((d i).val j' j'))
    (x : Var I N → K) (hx : ∀ i q, v (x (i, q)) ≤ τ i) (q : Var I N) : v (cjV d x q) ≤ v π := by
  obtain ⟨i, q⟩ := q
  have hne : 0 < v ((d i).val q.1.1 q.1.1) := v.pos (diag_ne _ (hd i) _)
  simp only [cjV, map_mul, map_inv₀]
  rw [mul_assoc, inv_mul_le_iff₀ hne, mul_comm (v _) (v π)]
  exact (mul_le_mul_of_nonneg_right (hx i q) (v.nonneg _)).trans (hs i _ _ q.2)

theorem act_bound {v : AbsoluteValue K ℝ} (hC : IwahoriCellDecompositionAt v) (m : PolynomialModel a σ) (π : K) (τ : I → ℝ) (h0 : ∀ i, 0 ≤ τ i)
    (h1 : ∀ i, τ i < 1) (hπ : ∀ i, v π ≤ τ i) (k d : I → GL (Fin N) K) (hk : ∀ i, IwR v (v π) (k i))
    (hd : ∀ i, (d i).val.IsDiag) (hs : ∀ i j j', j < j' → τ i * v ((d i).val j j) ≤ v π * v ((d i).val j' j'))
    (y : κ → K) (r : ℝ) (hy : ∀ x : Var I N → K, (∀ q, v (x q) ≤ v π) → v (MvPolynomial.eval x (m.Φ y)) ≤ r)
    (x : Var I N → K) (hx : ∀ i q, v (x (i, q)) ≤ τ i) :
    v (MvPolynomial.eval x (m.Φ ((chB a d)⁻¹ • σ (k * d) *ᵥ y))) ≤ r := by
  obtain ⟨b, x', e1, hb, hx', hbk⟩ := cell_pi hC τ h0 h1 k (fun i => iwR_mono (hπ i) (hk i)) x hx
  rw [eval_move m e1 hb hd, map_mul, abs_chB_eq_one v a b fun i j => (hbk i j).1, one_mul]
  exact hy _ (abs_cjV_le v π τ d hd hs x' hx')

theorem deg_prod (s : K) (i₀ : I) (e : Var I N →₀ ℕ) :
    (∏ q : Var I N, (if q.1 = i₀ then s else s ^ 2) ^ e q) * s ^ dgI i₀ e = (s ^ 2) ^ ∑ q, e q := by
  have h : s ^ dgI i₀ e = ∏ q : Var I N, (if q.1 = i₀ then s ^ e q else 1) := by
    rw [Fintype.prod_prod_type, Finset.prod_eq_single i₀]
    · simp [dgI, Finset.prod_pow_eq_pow_sum]
    · intro i _ hi
      simp [hi]
    · simp
  rw [h, ← Finset.prod_mul_distrib, ← Finset.prod_pow_eq_pow_sum]
  refine Finset.prod_congr rfl fun q _ => ?_
  split_ifs <;> ring

theorem act_main : ModelActionImplication := by
  intro hG hC K _ _ v hv hx N I κ _ _ _ _ a σ m s hs0 hs1 k d y r hr hk hD hB
  have hG' : GaussV v := hG K v hv hx
  have hC' : IwahoriCellDecompositionAt v := hC K v hv hx
  have hsne : s ≠ 0 := fun h => by simp [h] at hs0
  have hπ : s ^ 2 ≠ 0 := pow_ne_zero _ hsne
  have hvπ : v (s ^ 2) = v s ^ 2 := map_pow _ _ _
  have hπ1 : v (s ^ 2) < 1 := by rw [hvπ]; nlinarith
  have hπs : v (s ^ 2) ≤ v s := by rw [hvπ]; nlinarith
  have hdiag : ∀ i, (d i).val.IsDiag := fun i => (hD i).1
  have hy := (bd_iff hG' m (s ^ 2) hπ y r hr).1 hB
  refine ⟨?_, ?_⟩
  · refine (bd_iff hG' m (s ^ 2) hπ _ r hr).2 fun x hx' => ?_
    exact act_bound hC' m (s ^ 2) (fun _ => v (s ^ 2)) (fun _ => v.nonneg _) (fun _ => hπ1) (fun _ => le_rfl) k d hk hdiag
      (fun i j j' hj => mul_le_mul_of_nonneg_left ((hD i).2 j j' hj) (v.nonneg _)) y r hy x fun i q => hx' _
  · intro i₀ hi₀ e
    have key := (hG' (Var I N) (fun q => if q.1 = i₀ then s else s ^ 2) (m.Φ ((chB a d)⁻¹ • σ (k * d) *ᵥ y)) r
      (fun q => by split_ifs <;> simp [hsne]) hr).1 (fun x hx' => ?_) e
    · have e2 : m.cf (s ^ 2) e ((chB a d)⁻¹ • σ (k * d) *ᵥ y) =
          ((m.Φ ((chB a d)⁻¹ • σ (k * d) *ᵥ y)).coeff e * ∏ q, (if q.1 = i₀ then s else s ^ 2) ^ e q) * s ^ dgI i₀ e := by
        rw [PolynomialModel.cf, mul_assoc, deg_prod]
      rw [e2, map_mul, map_pow, mul_comm]
      exact mul_le_mul_of_nonneg_left key (pow_nonneg (v.nonneg _) _)
    · refine act_bound hC' m (s ^ 2) (fun i => if i = i₀ then v s else v (s ^ 2)) (fun i => by split_ifs <;> exact v.nonneg _)
        (fun i => by split_ifs <;> first | exact hs1 | exact hπ1) (fun i => by split_ifs <;> first | exact hπs | exact le_rfl) k d hk hdiag
        (fun i j j' hj => ?_) y r hy x fun i q => ?_
      · by_cases h : i = i₀
        · subst h
          simp only [if_true]
          have h1 := hi₀ j j' hj
          have h2 : v s * v ((d i).val j j) ≤ v s * (v (s ^ 2) * v ((d i).val j' j')) := mul_le_mul_of_nonneg_left h1 (v.nonneg _)
          have h3 : 0 ≤ v (s ^ 2) * v ((d i).val j' j') := mul_nonneg (v.nonneg _) (v.nonneg _)
          nlinarith
        · simp only [if_neg h]
          exact mul_le_mul_of_nonneg_left ((hD i).2 j j' hj) (v.nonneg _)
      · have := hx' (i, q)
        by_cases h : i = i₀
        · simpa [h] using this
        · simpa [h] using this
end CellActionBound
end NonPolarizableAndCovers
end
end
section
open scoped Matrix Classical
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace NonPolarizableAndCovers
namespace BorelCharacterCloseness
variable {K : Type} [Field K] {v : AbsoluteValue K ℝ}

theorem add_le' (hv : IsNonarchimedean v) {x y : K} {t : ℝ} (hx : v x ≤ t) (hy : v y ≤ t) : v (x + y) ≤ t :=
  (hv _ _).trans (max_le hx hy)

theorem sub_le' (hv : IsNonarchimedean v) {x y : K} {t : ℝ} (hx : v x ≤ t) (hy : v y ≤ t) : v (x - y) ≤ t := by
  rw [sub_eq_add_neg]
  exact add_le' hv hx (by rwa [AbsoluteValue.map_neg])

theorem sum_le' (hv : IsNonarchimedean v) {T : Type} (s : Finset T) (f : T → K) (t : ℝ) (ht : 0 ≤ t)
    (h : ∀ i ∈ s, v (f i) ≤ t) : v (∑ i ∈ s, f i) ≤ t := by
  induction s using Finset.induction_on with
  | empty => simpa using ht
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact add_le' hv (h _ (Finset.mem_insert_self _ _)) (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

theorem pow_close (hv : IsNonarchimedean v) {z : K} {ρ : ℝ} (hz : v z = 1) (h0 : 0 ≤ ρ) (h : v (z - 1) ≤ ρ) (n : ℕ) :
    v (z ^ n - 1) ≤ ρ := by
  induction n with
  | zero => simpa using h0
  | succ n ih =>
    have e : z ^ (n + 1) - 1 = z * (z ^ n - 1) + (z - 1) := by ring
    rw [e]
    exact add_le' hv (by rwa [map_mul, hz, one_mul]) h

theorem pow_prime (hv : IsNonarchimedean v) {u : K} {t ρ : ℝ} (ht : 0 ≤ t) (htρ : t ≤ ρ) (hρ : ρ < 1) (h : v (u - 1) ≤ t)
    {p : ℕ} (hp : p.Prime) : v (u ^ p - 1) ≤ t * max ρ (v (p : K)) := by
  set w := u - 1 with hw
  have hu : u = w + 1 := by rw [hw]; ring
  have hw1 : v w ≤ 1 := (h.trans htρ).trans hρ.le
  have hμ : 0 ≤ max ρ (v (p : K)) := le_max_of_le_right (v.nonneg _)
  have e : u ^ p - 1 = ∑ m ∈ Finset.range p, w ^ (m + 1) * 1 ^ (p - (m + 1)) * (p.choose (m + 1) : K) := by
    rw [hu, add_pow, Finset.sum_range_succ']
    simp
  rw [e]
  refine sum_le' hv _ _ _ (mul_nonneg ht hμ) fun m hm => ?_
  have hm' : m < p := Finset.mem_range.1 hm
  rw [one_pow, mul_one, map_mul, map_pow]
  rcases Nat.lt_or_ge (m + 1) p with hlt | hge
  · obtain ⟨c, hc⟩ := hp.dvd_choose_self (Nat.succ_ne_zero m) hlt
    have hc1 : v (c : K) ≤ 1 := (by first | simpa using (hv.apply_natCast_le_one) | exact_mod_cast (hv.apply_natCast_le_one) | (convert (hv.apply_natCast_le_one) using 1 <;> first | rfl | assumption | exact Subsingleton.elim _ _ | infer_instance | fun_prop | (simp; done) | ring1 | omega | positivity | (norm_num; done) | (ext; simp; done) | (congr 1; done) | (simp_all; done) | exact Measurable.aemeasurable (by first | assumption | fun_prop | solve_by_elim)) | (apply (hv.apply_natCast_le_one) <;> first | rfl | assumption | exact Subsingleton.elim _ _ | infer_instance | fun_prop | (simp; done) | ring1 | omega | positivity | (norm_num; done) | (ext; simp; done) | (congr 1; done) | (simp_all; done) | exact Measurable.aemeasurable (by first | assumption | fun_prop | solve_by_elim)) | exact fun _ => (hv.apply_natCast_le_one) | exact ((hv.apply_natCast_le_one) :) | exact (hv.apply_natCast_le_one).symm)
    have h1 : v w ^ (m + 1) ≤ t := (pow_le_of_le_one (v.nonneg _) hw1 (Nat.succ_ne_zero m)).trans h
    have h2 : v ((p.choose (m + 1) : ℕ) : K) ≤ max ρ (v (p : K)) := by
      rw [hc]
      push_cast
      rw [map_mul]
      exact (mul_le_of_le_one_right (v.nonneg _) hc1).trans (le_max_right _ _)
    exact mul_le_mul h1 h2 (v.nonneg _) ht
  · have hmp : m + 1 = p := by omega
    have hc : ((p.choose (m + 1) : ℕ) : K) = 1 := by rw [hmp]; simp
    rw [hc, map_one, mul_one]
    have hp2 := hp.two_le
    obtain ⟨n, hn⟩ : ∃ n, m = n + 1 := ⟨m - 1, by omega⟩
    rw [hn, pow_succ]
    have h1 : v w ^ (n + 1) ≤ ρ := (pow_le_of_le_one (v.nonneg _) hw1 (Nat.succ_ne_zero n)).trans (h.trans htρ)
    rw [mul_comm]
    exact mul_le_mul h (h1.trans (le_max_left _ _)) (pow_nonneg (v.nonneg _) _) ht

theorem pow_primePow (hv : IsNonarchimedean v) {u : K} {ρ : ℝ} (h0 : 0 ≤ ρ) (hρ : ρ < 1) (h : v (u - 1) ≤ ρ)
    {p : ℕ} (hp : p.Prime) (M : ℕ) : v (u ^ p ^ M - 1) ≤ ρ * max ρ (v (p : K)) ^ M := by
  have hμ0 : 0 ≤ max ρ (v (p : K)) := le_max_of_le_right (v.nonneg _)
  have hμ1 : max ρ (v (p : K)) ≤ 1 := max_le hρ.le (by first | simpa using (hv.apply_natCast_le_one) | exact_mod_cast (hv.apply_natCast_le_one) | exact fun _ _ _ _ _ => (hv.apply_natCast_le_one) _ ‹_› _ ‹_› | exact fun _ => (hv.apply_natCast_le_one) | (convert (hv.apply_natCast_le_one) <;> first | rfl | assumption | exact Subsingleton.elim _ _ | infer_instance | fun_prop | (simp; done) | ring1 | omega | positivity | (norm_num; done) | (ext; simp; done) | (congr 1; done) | (simp_all; done) | exact Measurable.aemeasurable (by first | assumption | fun_prop | solve_by_elim)) | with_unfolding_all exact (hv.apply_natCast_le_one) | rfl | assumption | exact Subsingleton.elim _ _ | infer_instance | fun_prop | (simp; done) | ring1 | omega | positivity | (norm_num; done) | (ext; simp; done) | (congr 1; done) | (simp_all; done) | exact Measurable.aemeasurable (by first | assumption | fun_prop | solve_by_elim))
  induction M with
  | zero => simpa using h
  | succ M ih =>
    rw [pow_succ p M, pow_mul, pow_succ, ← mul_assoc]
    refine pow_prime hv (mul_nonneg h0 (pow_nonneg hμ0 _)) ?_ hρ ih hp
    exact mul_le_of_le_one_right h0 (pow_le_one₀ hμ0 hμ1)

theorem zpow_close (hv : IsNonarchimedean v) {w : K} {t : ℝ} (hw : v w = 1) (h0 : 0 ≤ t) (h : v (w - 1) ≤ t) (c : ℤ) :
    v (w ^ c - 1) ≤ t := by
  have hne : w ≠ 0 := fun e => by simp [e] at hw
  obtain ⟨n, rfl | rfl⟩ := c.eq_nat_or_neg
  · rw [zpow_natCast]
    exact pow_close hv hw h0 h n
  · have h1 := pow_close hv hw h0 h n
    have e : w ^ (-(n : ℤ)) - 1 = -(w ^ n)⁻¹ * (w ^ n - 1) := by
      rw [zpow_neg, zpow_natCast]
      field_simp
      ring
    rw [e, map_mul, AbsoluteValue.map_neg, map_inv₀, map_pow, hw]
    simpa using h1

theorem abs_zpow_prime_pow_sub_one_le (hv : IsNonarchimedean v) {z : K} {ρ : ℝ} (hz : v z = 1) (h0 : 0 ≤ ρ) (hρ : ρ < 1) {Q : ℕ}
    (h : v (z ^ Q - 1) ≤ ρ) {p : ℕ} (hp : p.Prime) (M : ℕ) (c : ℤ) :
    v (z ^ (((Q * p ^ M : ℕ) : ℤ) * c) - 1) ≤ ρ * max ρ (v (p : K)) ^ M := by
  have hμ0 : 0 ≤ max ρ (v (p : K)) := le_max_of_le_right (v.nonneg _)
  rw [zpow_mul, zpow_natCast, pow_mul]
  refine zpow_close hv ?_ (mul_nonneg h0 (pow_nonneg hμ0 _)) (pow_primePow hv h0 hρ h hp M) c
  simp [map_pow, hz]

theorem prod_close (hv : IsNonarchimedean v) {T : Type} (s : Finset T) (f g : T → K) (t : ℝ) (ht : 0 ≤ t)
    (hf : ∀ i ∈ s, v (f i) = 1) (hg : ∀ i ∈ s, v (g i) = 1) (h : ∀ i ∈ s, v (f i - g i) ≤ t) :
    v (∏ i ∈ s, f i - ∏ i ∈ s, g i) ≤ t := by
  induction s using Finset.induction_on with
  | empty => simpa using ht
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    have hs := Finset.mem_insert_self a s
    have e : f a * ∏ i ∈ s, f i - g a * ∏ i ∈ s, g i = f a * (∏ i ∈ s, f i - ∏ i ∈ s, g i) + (f a - g a) * ∏ i ∈ s, g i := by ring
    have hG : v (∏ i ∈ s, g i) = 1 := by
      rw [map_prod]
      exact Finset.prod_eq_one fun i hi => hg i (Finset.mem_insert_of_mem hi)
    rw [e]
    refine add_le' hv ?_ ?_
    · rw [map_mul, hf a hs, one_mul]
      exact ih (fun i hi => hf i (Finset.mem_insert_of_mem hi)) (fun i hi => hg i (Finset.mem_insert_of_mem hi))
        fun i hi => h i (Finset.mem_insert_of_mem hi)
    · rw [map_mul, hG, mul_one]
      exact h a hs

theorem abs_chB_sub_chB_le {N : ℕ} {I : Type} [Fintype I] [DecidableEq I] (hv : IsNonarchimedean v) (a a' : I → Fin N → ℤ)
    (b : I → GL (Fin N) K) (i₀ : I) (D : ℤ) (ha : ∀ i, i ≠ i₀ → a' i = a i) (hdvd : ∀ j, D ∣ a' i₀ j - a i₀ j)
    (hb : ∀ i j, v ((b i).val j j) = 1) (t : ℝ) (ht : 0 ≤ t)
    (hz : ∀ j (c : ℤ), v ((b i₀).val j j ^ (D * c) - 1) ≤ t) : v (chB a' b - chB a b) ≤ t := by
  have hz1 : ∀ (a : I → Fin N → ℤ) i j, v ((b i).val j j ^ a i j.rev) = 1 := fun a i j => by
    rw [map_zpow₀, hb, one_zpow]
  have hP : ∀ (a : I → Fin N → ℤ) i, v (∏ j, (b i).val j j ^ a i j.rev) = 1 := fun a i => by
    rw [map_prod]
    exact Finset.prod_eq_one fun j _ => hz1 a i j
  refine prod_close hv _ _ _ t ht (fun i _ => hP a' i) (fun i _ => hP a i) fun i _ => ?_
  by_cases hi : i = i₀
  · subst hi
    refine prod_close hv _ _ _ t ht (fun j _ => hz1 a' i j) (fun j _ => hz1 a i j) fun j _ => ?_
    obtain ⟨c, hc⟩ := hdvd j.rev
    have hne : (b i).val j j ≠ 0 := fun e => by
      have := hb i j
      simp [e] at this
    have e1 : (b i).val j j ^ a' i j.rev - (b i).val j j ^ a i j.rev =
        (b i).val j j ^ a i j.rev * ((b i).val j j ^ (D * c) - 1) := by
      rw [mul_sub, mul_one, ← zpow_add₀ hne, ← hc]
      simp
    rw [e1, map_mul, hz1 a i j, one_mul]
    exact hz j c
  · rw [ha i hi, sub_self, map_zero]
    exact ht
end BorelCharacterCloseness
end NonPolarizableAndCovers
end
end
section
open scoped Matrix Classical
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace NonPolarizableAndCovers
namespace UnipotentDifference
open CellActionBound BorelCharacterCloseness
variable {K : Type} [Field K] {N : ℕ} {I κ κ' : Type} [Fintype I] [DecidableEq I] [Fintype κ] [DecidableEq κ]
  [Fintype κ'] [DecidableEq κ'] {a a' : I → Fin N → ℤ} {σ : (I → GL (Fin N) K) →* Matrix κ κ K}
  {σ' : (I → GL (Fin N) K) →* Matrix κ' κ' K} {v : AbsoluteValue K ℝ}

def UnI (n : I → GL (Fin N) K) : Prop :=
  ∀ i, (n i).val.BlockTriangular id ∧ (∀ j, (n i).val j j = 1) ∧ ∀ j j', ∃ z : ℤ, (n i).val j j' = z

theorem exists_basis (m : PolynomialModel a σ) : ∃ (T : Type) (_ : Fintype T) (nn : T → I → GL (Fin N) K) (bs : Module.Basis T K (κ → K)),
    (∀ t, UnI (nn t)) ∧ ∀ t, bs t = σ (nn t) *ᵥ m.lo := by
  have hsp : Submodule.span K {y | ∃ n : I → GL (Fin N) K, UnI n ∧ y = σ n *ᵥ m.lo} = ⊤ := m.span
  obtain ⟨b, hsub, hspan, hli⟩ := exists_linearIndependent K {y | ∃ n : I → GL (Fin N) K, UnI n ∧ y = σ n *ᵥ m.lo}
  have htop : ⊤ ≤ Submodule.span K (Set.range ((↑) : b → κ → K)) := by
    rw [Subtype.range_coe, hspan, hsp]
  have hfin : Fintype b := FiniteDimensional.fintypeBasisIndex (Module.Basis.mk hli htop)
  have hmem : ∀ t : b, ∃ n : I → GL (Fin N) K, UnI n ∧ t.1 = σ n *ᵥ m.lo := fun t => hsub t.2
  choose nn hn hy using hmem
  refine ⟨b, hfin, nn, Module.Basis.mk hli htop, hn, fun t => ?_⟩
  rw [Module.Basis.mk_apply]
  exact hy t

def cfL (m : PolynomialModel a σ) (π : K) (e : Var I N →₀ ℕ) : Module.Dual K (κ → K) where
  toFun := m.cf π e
  map_add' x y := by simp [PolynomialModel.cf, add_mul]
  map_smul' c x := by simp [PolynomialModel.cf, mul_assoc]

theorem span_range_cfL_eq_top (m : PolynomialModel a σ) (π : K) (hπ : π ≠ 0) : Submodule.span K (Set.range (cfL m π)) = ⊤ := by
  have hco : (Submodule.span K (Set.range (cfL m π))).dualCoannihilator = ⊥ := by
    rw [eq_bot_iff]
    intro y hy
    rw [Submodule.mem_dualCoannihilator] at hy
    have h0 : m.Φ y = 0 := by
      ext e
      have h1 : m.cf π e y = 0 := hy (cfL m π e) (Submodule.subset_span ⟨e, rfl⟩)
      have h2 : π ^ (∑ q, e q) ≠ 0 := pow_ne_zero _ hπ
      simpa [PolynomialModel.cf, h2] using h1
    exact (Submodule.mem_bot K).2 (m.inj (by rw [h0, map_zero]))
  have h := Subspace.dualCoannihilator_dualAnnihilator_eq (W := Submodule.span K (Set.range (cfL m π)))
  rw [hco, Submodule.dualAnnihilator_bot] at h
  exact h.symm

theorem coord_bound (hv : IsNonarchimedean v) (m : PolynomialModel a σ) (π : K) (hπ : π ≠ 0) (f : Module.Dual K (κ → K)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (y : κ → K) (r : ℝ), 0 ≤ r → m.Bd v π y r → v (f y) ≤ C * r := by
  have hf : f ∈ Submodule.span K (Set.range (cfL m π)) := by rw [span_range_cfL_eq_top m π hπ]; trivial
  induction hf using Submodule.span_induction with
  | mem g hg =>
    obtain ⟨e, rfl⟩ := hg
    exact ⟨1, zero_le_one, fun y r _ h => by rw [one_mul]; exact h e⟩
  | zero => exact ⟨0, le_rfl, fun y r hr _ => by simp⟩
  | add g h _ _ ig ih =>
    obtain ⟨C, hC, h1⟩ := ig
    obtain ⟨C', hC', h2⟩ := ih
    refine ⟨C + C', add_nonneg hC hC', fun y r hr hB => ?_⟩
    refine add_le' hv ((h1 y r hr hB).trans ?_) ((h2 y r hr hB).trans ?_) <;> nlinarith
  | smul c g _ ig =>
    obtain ⟨C, hC, h1⟩ := ig
    refine ⟨v c * C, mul_nonneg (v.nonneg _) hC, fun y r hr hB => ?_⟩
    simp only [LinearMap.smul_apply, smul_eq_mul, map_mul]
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (h1 y r hr hB) (v.nonneg _)

theorem iwR_of_unipotent (hv : IsNonarchimedean v) {ρ : ℝ} (h0 : 0 ≤ ρ) {n : I → GL (Fin N) K} (hn : UnI n) (i : I) : IwR v ρ (n i) := by
  obtain ⟨h1, h2, h3⟩ := hn i
  refine ⟨fun j j' => ?_, ?_, fun j j' hj => ?_⟩
  · obtain ⟨z, hz⟩ := h3 j j'
    rw [hz]
    (first | simpa using (hv.apply_intCast_le_one) | exact_mod_cast (hv.apply_intCast_le_one) | (convert (hv.apply_intCast_le_one) using 1 <;> first | rfl | assumption | exact Subsingleton.elim _ _ | infer_instance | fun_prop | (simp; done) | ring1 | omega | positivity | (norm_num; done) | (ext; simp; done) | (congr 1; done) | (simp_all; done) | exact Measurable.aemeasurable (by first | assumption | fun_prop | solve_by_elim)) | (apply (hv.apply_intCast_le_one) <;> first | rfl | assumption | exact Subsingleton.elim _ _ | infer_instance | fun_prop | (simp; done) | ring1 | omega | positivity | (norm_num; done) | (ext; simp; done) | (congr 1; done) | (simp_all; done) | exact Measurable.aemeasurable (by first | assumption | fun_prop | solve_by_elim)) | exact fun _ => (hv.apply_intCast_le_one) | exact ((hv.apply_intCast_le_one) :) | exact (hv.apply_intCast_le_one).symm)
  · rw [Matrix.det_of_isUpperTriangular h1]
    simp [h2]
  · rw [h1 hj]
    simpa using h0

theorem pow_diag_close (hv : IsNonarchimedean v) {z w : K} {ρ : ℝ} (h0 : 0 ≤ ρ) (hz : v z = 1) (hw : v w = 1)
    (h : v (z - w) ≤ ρ) (Q : ℕ) : v (z ^ Q - w ^ Q) ≤ ρ := by
  simpa using prod_close hv (Finset.range Q) (fun _ => z) (fun _ => w) ρ h0 (fun _ _ => hz) (fun _ _ => hw) fun _ _ => h

theorem abs_chB_sub_chB_le_mul_max_pow (hv : IsNonarchimedean v) (i₀ : I) {Q p M : ℕ} (hp : p.Prime) {ρ : ℝ} (h0 : 0 ≤ ρ) (hρ : ρ < 1)
    (ha : ∀ i, i ≠ i₀ → a' i = a i) (hdvd : ∀ j, ((Q * p ^ M : ℕ) : ℤ) ∣ a' i₀ j - a i₀ j)
    (b : I → GL (Fin N) K) (hb : ∀ i j, v ((b i).val j j) = 1) (hq : ∀ j, v ((b i₀).val j j ^ Q - 1) ≤ ρ) :
    v (chB a' b - chB a b) ≤ ρ * max ρ (v (p : K)) ^ M := by
  have hμ0 : 0 ≤ max ρ (v (p : K)) := le_max_of_le_right (v.nonneg _)
  exact abs_chB_sub_chB_le hv a a' b i₀ _ ha hdvd hb _ (mul_nonneg h0 (pow_nonneg hμ0 _)) fun j c =>
    abs_zpow_prime_pow_sub_one_le hv (hb i₀ j) h0 hρ (hq j) hp M c

theorem diff_unip (hv : IsNonarchimedean v) (hC : IwahoriCellDecompositionAt v) (m : PolynomialModel a σ) (m' : PolynomialModel a' σ') (π : K) (hπ : v π < 1) (i₀ : I)
    {Q p M : ℕ} (hp : p.Prime) (ha : ∀ i, i ≠ i₀ → a' i = a i) (hdvd : ∀ j, ((Q * p ^ M : ℕ) : ℤ) ∣ a' i₀ j - a i₀ j)
    {n : I → GL (Fin N) K} (hn : UnI n) (x : Var I N → K) (hx : ∀ q, v (x q) ≤ v π) :
    v (MvPolynomial.eval x (m'.Φ (σ' n *ᵥ m'.lo)) - MvPolynomial.eval x (m.Φ (σ n *ᵥ m.lo))) ≤
      v π * max (v π) (v (p : K)) ^ M := by
  have h0 := v.nonneg π
  obtain ⟨b, x', e1, hb, hx', hbk⟩ := cell_pi hC (fun _ => v π) (fun _ => h0) (fun _ => hπ) n
    (fun i => iwR_of_unipotent hv h0 hn i) x fun i q => hx _
  rw [eval_unip m e1 hb, eval_unip m' e1 hb]
  refine abs_chB_sub_chB_le_mul_max_pow hv i₀ hp h0 hπ ha hdvd b (fun i j => (hbk i j).1) fun j => ?_
  have h1 := (hbk i₀ j).2.2
  rw [(hn i₀).2.1 j] at h1
  exact pow_close hv (hbk i₀ j).1 h0 h1 Q

theorem eval_diff (m : PolynomialModel a σ) (m' : PolynomialModel a' σ') {T : Type} [Fintype T] (bs : Module.Basis T K (κ → K))
    (A : (κ → K) →ₗ[K] κ' → K) (x : Var I N → K) (y : κ → K) :
    MvPolynomial.eval x (m'.Φ (A y)) - MvPolynomial.eval x (m.Φ y) =
      ∑ t, bs.repr y t * (MvPolynomial.eval x (m'.Φ (A (bs t))) - MvPolynomial.eval x (m.Φ (bs t))) := by
  have hy : y = ∑ t, bs.repr y t • bs t := (bs.sum_repr y).symm
  have h1 : MvPolynomial.eval x (m'.Φ (A y)) = ∑ t, bs.repr y t * MvPolynomial.eval x (m'.Φ (A (bs t))) := by
    conv_lhs => rw [hy]
    simp only [map_sum, map_smul, MvPolynomial.smul_eval]
  have h2 : MvPolynomial.eval x (m.Φ y) = ∑ t, bs.repr y t * MvPolynomial.eval x (m.Φ (bs t)) := by
    conv_lhs => rw [hy]
    simp only [map_sum, map_smul, MvPolynomial.smul_eval]
  rw [h1, h2, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun t _ => (mul_sub _ _ _).symm

end UnipotentDifference
end NonPolarizableAndCovers
end
end
section
open scoped Matrix Classical
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace NonPolarizableAndCovers
open CellActionBound BorelCharacterCloseness UnipotentDifference

theorem act_holds : ModelActionImplication := act_main

namespace ActionBoundAssembly
variable {K : Type} [Field K] {N : ℕ} {I κ κ' : Type} [Fintype I] [DecidableEq I] [Fintype κ] [DecidableEq κ]
  [Fintype κ'] [DecidableEq κ'] {a a' : I → Fin N → ℤ} {σ : (I → GL (Fin N) K) →* Matrix κ κ K}
  {σ' : (I → GL (Fin N) K) →* Matrix κ' κ' K} {v : AbsoluteValue K ℝ}

theorem clause_one (hG : GaussV v) (m : PolynomialModel a σ) (m' : PolynomialModel a' σ') (π : K) (hπ : π ≠ 0) (Am : Matrix κ' κ K) {t : ℝ} (ht : 0 ≤ t)
    (y : κ → K)
    (hd : ∀ x : Var I N → K, (∀ q, v (x q) ≤ v π) →
      v (MvPolynomial.eval x (m'.Φ (Am *ᵥ y)) - MvPolynomial.eval x (m.Φ y)) ≤ t)
    (e : Var I N →₀ ℕ) : v (m'.cf π e (Am *ᵥ y) - m.cf π e y) ≤ t := by
  have h := (gauss_const hG π hπ (m'.Φ (Am *ᵥ y) - m.Φ y) t ht).1 (fun x hx => by rw [map_sub]; exact hd x hx) e
  rw [CompatibilityTheory.MvPolynomial.coeff_sub, sub_mul] at h
  exact h

theorem clause_two (hv : IsNonarchimedean v) (hG : GaussV v) (hC : IwahoriCellDecompositionAt v) (m : PolynomialModel a σ) (m' : PolynomialModel a' σ') (π : K) (hπ : π ≠ 0)
    (hπ1 : v π < 1) (i₀ : I) {Q p M : ℕ} (hp : p.Prime) (ha : ∀ i, i ≠ i₀ → a' i = a i)
    (hdvd : ∀ j, ((Q * p ^ M : ℕ) : ℤ) ∣ a' i₀ j - a i₀ j) (Am : Matrix κ' κ K) {ε r : ℝ} (hr : 0 ≤ r) (hε : 0 < ε)
    (ht : v π * max (v π) (v (p : K)) ^ M ≤ ε)
    (hdiff : ∀ (y : κ → K) (r : ℝ), 0 ≤ r → m.Bd v π y r → ∀ x : Var I N → K, (∀ q, v (x q) ≤ v π) →
      v (MvPolynomial.eval x (m'.Φ (Am *ᵥ y)) - MvPolynomial.eval x (m.Φ y)) ≤ ε * r)
    (y : κ → K) (hB : m.Bd v π y r) (k d : I → GL (Fin N) K) (hk : IwQ v π Q i₀ k) (hD : Dom v d)
    (hy' : m.Bd v π ((chB a d)⁻¹ • σ (k * d) *ᵥ y) r) :
    m'.Bd v π ((chB a' d)⁻¹ • σ' (k * d) *ᵥ Am *ᵥ y - Am *ᵥ (chB a d)⁻¹ • σ (k * d) *ᵥ y) (ε * r) := by
  have h0 := v.nonneg π
  have hεr : 0 ≤ ε * r := mul_nonneg hε.le hr
  refine (bd_iff hG m' π hπ _ _ hεr).2 fun x hx => ?_
  have hdiag : ∀ i, (d i).val.IsDiag := fun i => (hD i).1
  obtain ⟨b, x', e1, hb, hx', hbk⟩ := cell_pi hC (fun _ => v π) (fun _ => h0) (fun _ => hπ1) k hk.1 x fun i q => hx _
  have hx'' := abs_cjV_le v π (fun _ => v π) d hdiag
    (fun i j j' hj => mul_le_mul_of_nonneg_left ((hD i).2 j j' hj) h0) x' hx'
  have E1 := eval_move m' e1 hb hdiag (Am *ᵥ y)
  have E2 := eval_move m e1 hb hdiag y
  have h1 := hdiff y r hr hB _ hx''
  have h2 := (bd_iff hG m π hπ y r hr).1 hB _ hx''
  have h3 := hdiff _ r hr hy' x hx
  have hq : ∀ j, v ((b i₀).val j j ^ Q - 1) ≤ v π := fun j => by
    have e : (b i₀).val j j ^ Q - 1 = ((b i₀).val j j ^ Q - (k i₀).val j j ^ Q) + ((k i₀).val j j ^ Q - 1) := by ring
    rw [e]
    exact add_le' hv (pow_diag_close hv h0 (hbk i₀ j).1 (hbk i₀ j).2.1 (hbk i₀ j).2.2 Q) (hk.2 j)
  have h4 := abs_chB_sub_chB_le_mul_max_pow hv i₀ hp h0 hπ1 ha hdvd b (fun i j => (hbk i j).1) hq
  have hc' := abs_chB_eq_one v a' b fun i j => (hbk i j).1
  rw [map_sub, map_sub, E1]
  rw [E2] at h3
  generalize MvPolynomial.eval (cjV d x') (m'.Φ (Am *ᵥ y)) = P at *
  generalize MvPolynomial.eval (cjV d x') (m.Φ y) = R at *
  generalize MvPolynomial.eval x (m'.Φ (Am *ᵥ (chB a d)⁻¹ • σ (k * d) *ᵥ y)) = S at *
  have e : chB a' b * P - S = chB a' b * (P - R) + ((chB a' b - chB a b) * R + (chB a b * R - S)) := by ring
  rw [e]
  refine add_le' hv ?_ (add_le' hv ?_ ?_)
  · rw [map_mul, hc', one_mul]
    exact h1
  · rw [map_mul]
    exact mul_le_mul (h4.trans ht) h2 (v.nonneg _) hε.le
  · rw [AbsoluteValue.map_sub]
    exact h3

end ActionBoundAssembly
open ActionBoundAssembly

theorem modelApproximationImplication_holds : ModelApproximationImplication := by
  intro hG hC hAct K _ _ v hv hx N I κ _ _ _ _ a σ m s hs0 hs1 p Q i₀ ε hp hp1 hε
  have hG' : GaussV v := hG K v hv hx
  have hC' : IwahoriCellDecompositionAt v := hC K v hv hx
  have hsne : s ≠ 0 := fun h => by simp [h] at hs0
  have hπ : s ^ 2 ≠ 0 := pow_ne_zero _ hsne
  have hvπ : v (s ^ 2) = v s ^ 2 := map_pow _ _ _
  have hπ1 : v (s ^ 2) < 1 := by rw [hvπ]; nlinarith
  have hρ : 0 < v (s ^ 2) := v.pos hπ
  obtain ⟨T, hT, nn, bs, hn, hbs⟩ := exists_basis m
  choose Cf hC0 hCb using fun t => coord_bound hv m (s ^ 2) hπ (bs.coord t)
  have hsum : 0 ≤ ∑ t, Cf t := Finset.sum_nonneg fun t _ => hC0 t
  have hC1 : ∀ t, Cf t ≤ ∑ t, Cf t + 1 := fun t =>
    (Finset.single_le_sum (fun t _ => hC0 t) (Finset.mem_univ t)).trans (by linarith)
  have hC1p : 0 < ∑ t, Cf t + 1 := by linarith
  have hμ1 : max (v (s ^ 2)) (v (p : K)) < 1 := max_lt hπ1 hp1
  have hμ0 : 0 ≤ max (v (s ^ 2)) (v (p : K)) := hρ.le.trans (le_max_left _ _)
  obtain ⟨M, hM⟩ := exists_pow_lt_of_lt_one (div_pos hε (mul_pos hC1p hρ)) hμ1
  have hM' : (∑ t, Cf t + 1) * (v (s ^ 2) * max (v (s ^ 2)) (v (p : K)) ^ M) ≤ ε := by
    rw [lt_div_iff₀ (mul_pos hC1p hρ)] at hM
    nlinarith
  have ht0 : 0 ≤ v (s ^ 2) * max (v (s ^ 2)) (v (p : K)) ^ M := mul_nonneg hρ.le (pow_nonneg hμ0 _)
  have ht : v (s ^ 2) * max (v (s ^ 2)) (v (p : K)) ^ M ≤ ε := by nlinarith
  refine ⟨M, fun κ' _ _ a' σ' m' ha hdvd => ?_⟩
  have hAb : ∀ t, bs.constr K (fun t => σ' (nn t) *ᵥ m'.lo) (bs t) = σ' (nn t) *ᵥ m'.lo :=
    fun t => bs.constr_basis K _ t
  generalize bs.constr K (fun t => σ' (nn t) *ᵥ m'.lo) = A at hAb
  have hAm : ∀ y, LinearMap.toMatrix' A *ᵥ y = A y := fun y => by
    rw [← Matrix.toLin'_apply, Matrix.toLin'_toMatrix']
  have hdiff : ∀ (y : κ → K) (r : ℝ), 0 ≤ r → m.Bd v (s ^ 2) y r → ∀ x : Var I N → K, (∀ q, v (x q) ≤ v (s ^ 2)) →
      v (MvPolynomial.eval x (m'.Φ (LinearMap.toMatrix' A *ᵥ y)) - MvPolynomial.eval x (m.Φ y)) ≤ ε * r := by
    intro y r hr hB x hx'
    rw [hAm, eval_diff m m' bs A x y]
    refine sum_le' hv _ _ _ (mul_nonneg hε.le hr) fun t _ => ?_
    rw [map_mul]
    have h1 : v (bs.repr y t) ≤ Cf t * r := by simpa using hCb t y r hr hB
    have h2 : v (MvPolynomial.eval x (m'.Φ (A (bs t))) - MvPolynomial.eval x (m.Φ (bs t))) ≤
        v (s ^ 2) * max (v (s ^ 2)) (v (p : K)) ^ M := by
      rw [hAb, hbs]
      exact diff_unip hv hC' m m' (s ^ 2) hπ1 i₀ hp ha hdvd (hn t) x hx'
    calc _ ≤ (Cf t * r) * (v (s ^ 2) * max (v (s ^ 2)) (v (p : K)) ^ M) :=
          mul_le_mul h1 h2 (v.nonneg _) (mul_nonneg (hC0 t) hr)
      _ ≤ ((∑ t, Cf t + 1) * r) * (v (s ^ 2) * max (v (s ^ 2)) (v (p : K)) ^ M) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (hC1 t) hr) ht0
      _ = ((∑ t, Cf t + 1) * (v (s ^ 2) * max (v (s ^ 2)) (v (p : K)) ^ M)) * r := by ring
      _ ≤ ε * r := mul_le_mul_of_nonneg_right hM' hr
  refine ⟨LinearMap.toMatrix' A, fun y r hr hB => ⟨?_, fun k d hk hD => ?_⟩⟩
  · exact clause_one hG' m m' (s ^ 2) hπ _ (mul_nonneg hε.le hr) y (hdiff y r hr hB)
  · exact clause_two hv hG' hC' m m' (s ^ 2) hπ hπ1 i₀ hp ha hdvd _ hr hε ht hdiff y hB k d hk hD
      (hAct K v hv hx N I κ a σ m s hs0 hs1 k d y r hr hk.1 hD hB).1
end NonPolarizableAndCovers
end
end
section
open scoped Matrix Classical
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace NonPolarizableAndCovers.NonarchimedeanSection
variable {K : Type} [Field K] {v : AbsoluteValue K ℝ}
theorem nonarchimedean_add_le₂ (hv : IsNonarchimedean v) {x y : K} {r : ℝ} (hx : v x ≤ r) (hy : v y ≤ r) : v (x + y) ≤ r :=
  (hv x y).trans (max_le hx hy)
theorem nonarchimedean_sub_le₂ (hv : IsNonarchimedean v) {x y : K} {r : ℝ} (hx : v x ≤ r) (hy : v y ≤ r) : v (x - y) ≤ r := by
  rw [sub_eq_add_neg]; exact nonarchimedean_add_le₂ hv hx (by rwa [AbsoluteValue.map_neg])
theorem nonarchimedean_sum_le₂ (hv : IsNonarchimedean v) {X : Type} (s : Finset X) (f : X → K) {r : ℝ} (h0 : 0 ≤ r)
    (h : ∀ x ∈ s, v (f x) ≤ r) : v (∑ x ∈ s, f x) ≤ r := by
  induction s using Finset.induction_on with
  | empty => simpa using h0
  | insert b s hb ih =>
    rw [Finset.sum_insert hb]
    exact nonarchimedean_add_le₂ hv (h b (Finset.mem_insert_self _ _)) (ih fun x hx => h x (Finset.mem_insert_of_mem hx))
section mdl
variable {N : ℕ} {I κ : Type} [Fintype I] [DecidableEq I] [Fintype κ] [DecidableEq κ] {a : I → Fin N → ℤ}
  {σ : (I → GL (Fin N) K) →* Matrix κ κ K}
def scaledCoefficientLinearMap (m : PolynomialModel a σ) (π : K) (e : Var I N →₀ ℕ) : (κ → K) →ₗ[K] K :=
  (π ^ (∑ q, e q)) • ((MvPolynomial.lcoeff K e).comp m.Φ)
theorem cf_eq_scaledCoefficientLinearMap (m : PolynomialModel a σ) (π : K) (e) (y : κ → K) : m.cf π e y = scaledCoefficientLinearMap m π e y := by
  simp [scaledCoefficientLinearMap, PolynomialModel.cf, mul_comm]
theorem modelCoeff_add (m : PolynomialModel a σ) (π : K) (e) (y z : κ → K) : m.cf π e (y + z) = m.cf π e y + m.cf π e z := by
  simp only [cf_eq_scaledCoefficientLinearMap, map_add]
theorem modelCoeff_sub (m : PolynomialModel a σ) (π : K) (e) (y z : κ → K) : m.cf π e (y - z) = m.cf π e y - m.cf π e z := by
  simp only [cf_eq_scaledCoefficientLinearMap, map_sub]
theorem modelCoeff_smul (m : PolynomialModel a σ) (π : K) (e) (c : K) (y : κ → K) : m.cf π e (c • y) = c * m.cf π e y := by
  simp only [cf_eq_scaledCoefficientLinearMap, map_smul, smul_eq_mul]
theorem modelCoeff_sum (m : PolynomialModel a σ) (π : K) (e) {X : Type} (s : Finset X) (f : X → κ → K) :
    m.cf π e (∑ x ∈ s, f x) = ∑ x ∈ s, m.cf π e (f x) := by
  simp only [cf_eq_scaledCoefficientLinearMap, map_sum]
theorem modelCoeff_zero (m : PolynomialModel a σ) (π : K) (e) : m.cf π e 0 = 0 := by
  simp only [cf_eq_scaledCoefficientLinearMap, map_zero]
theorem Bd_add (hv : IsNonarchimedean v) (m : PolynomialModel a σ) {π : K} {y z : κ → K} {r : ℝ} (hy : m.Bd v π y r)
    (hz : m.Bd v π z r) : m.Bd v π (y + z) r := fun e => by rw [modelCoeff_add]; exact nonarchimedean_add_le₂ hv (hy e) (hz e)
theorem Bd_sub (hv : IsNonarchimedean v) (m : PolynomialModel a σ) {π : K} {y z : κ → K} {r : ℝ} (hy : m.Bd v π y r)
    (hz : m.Bd v π z r) : m.Bd v π (y - z) r := fun e => by rw [modelCoeff_sub]; exact nonarchimedean_sub_le₂ hv (hy e) (hz e)
theorem Bd_sum (hv : IsNonarchimedean v) (m : PolynomialModel a σ) {π : K} {X : Type} (s : Finset X) (f : X → κ → K) {r : ℝ}
    (h0 : 0 ≤ r) (h : ∀ x ∈ s, m.Bd v π (f x) r) : m.Bd v π (∑ x ∈ s, f x) r := fun e => by
  rw [modelCoeff_sum]; exact nonarchimedean_sum_le₂ hv _ _ h0 fun x hx => h x hx e
theorem Bd_smul (m : PolynomialModel a σ) {π : K} {y : κ → K} {r : ℝ} (c : K) (hy : m.Bd v π y r) :
    m.Bd v π (c • y) (v c * r) := fun e => by
  rw [modelCoeff_smul, map_mul]; exact mul_le_mul_of_nonneg_left (hy e) (v.nonneg c)
theorem Bd_mono (m : PolynomialModel a σ) {π : K} {y : κ → K} {r r' : ℝ} (h : r ≤ r') (hy : m.Bd v π y r) : m.Bd v π y r' :=
  fun e => (hy e).trans h
theorem Bd_zero (m : PolynomialModel a σ) {π : K} {r : ℝ} (h0 : 0 ≤ r) : m.Bd v π 0 r := fun e => by
  rw [modelCoeff_zero, map_zero]; exact h0
theorem cf_eq_zero_of_not_mem_support (m : PolynomialModel a σ) (π : K) {e} {y : κ → K} (h : e ∉ (m.Φ y).support) : m.cf π e y = 0 := by
  rw [PolynomialModel.cf, CompatibilityTheory.MvPolynomial.notMem_support_iff.1 h, zero_mul]
def Exps (m : PolynomialModel a σ) : Finset (Var I N →₀ ℕ) :=
  Finset.univ.biUnion fun k : κ => (m.Φ fun j => if k = j then 1 else 0).support
theorem mem_exps_of_mem_support (m : PolynomialModel a σ) {e} {y : κ → K} (h : e ∈ (m.Φ y).support) : e ∈ Exps m := by
  by_contra h'
  apply MvPolynomial.mem_support_iff.1 h
  have := LinearMap.pi_apply_eq_sum_univ ((MvPolynomial.lcoeff K e).comp m.Φ) y
  simp only [LinearMap.coe_comp, Function.comp_apply, MvPolynomial.lcoeff_apply] at this
  rw [this]
  refine Finset.sum_eq_zero fun k _ => ?_
  have : e ∉ (m.Φ fun j => if k = j then 1 else 0).support := fun hk =>
    h' (Finset.mem_biUnion.2 ⟨k, Finset.mem_univ _, hk⟩)
  rw [MvPolynomial.notMem_support_iff.1 this, smul_zero]
theorem mem_exps_of_cf_ne_zero (m : PolynomialModel a σ) (π : K) {e} {y : κ → K} (h : m.cf π e y ≠ 0) : e ∈ Exps m :=
  mem_exps_of_mem_support m (by_contra fun h' => h (cf_eq_zero_of_not_mem_support m π h'))
theorem eq_zero (m : PolynomialModel a σ) {π : K} (hπ : π ≠ 0) {y : κ → K} (h : ∀ e ∈ Exps m, m.cf π e y = 0) : y = 0 := by
  apply m.inj
  rw [map_zero]
  ext e
  rw [CompatibilityTheory.MvPolynomial.coeff_zero]
  by_contra hc
  have he : e ∈ (m.Φ y).support := CompatibilityTheory.MvPolynomial.mem_support_iff.2 hc
  have := h e (mem_exps_of_mem_support m he)
  rw [PolynomialModel.cf] at this
  exact hc ((mul_eq_zero.1 this).resolve_right (pow_ne_zero _ hπ))
end mdl
theorem chB_ne_zero_of_dom {N : ℕ} {I : Type} [Fintype I] (a : I → Fin N → ℤ) {d : I → GL (Fin N) K} (hd : Dom v d) :
    chB a d ≠ 0 := by
  refine Finset.prod_ne_zero_iff.2 fun i _ => Finset.prod_ne_zero_iff.2 fun j _ => zpow_ne_zero _ ?_
  have h := Matrix.GeneralLinearGroup.det_ne_zero (d i)
  rw [← (hd i).1.diagonal_diag, Matrix.det_diagonal] at h
  exact Finset.prod_ne_zero_iff.1 h j (Finset.mem_univ _)
theorem chB_one {N : ℕ} {I : Type} [Fintype I] (a : I → Fin N → ℤ) : chB a (1 : I → GL (Fin N) K) = 1 := by
  simp [chB]
theorem dom_one {N : ℕ} {I : Type} : Dom v (1 : I → GL (Fin N) K) := fun i =>
  ⟨by simp [Matrix.isDiag_one], fun j j' _ => by simp⟩
theorem exists_equivariant_section_of_free {G Γ : Type} [Group G] [Group Γ] (j : Γ →* G) (U : Subgroup G) (fr : ∀ γ g, g⁻¹ * j γ * g ∈ U → γ = 1) :
    ∃ s : G → G, (∀ g, s g ∈ U) ∧ ∀ γ g, ∀ u ∈ U, s (j γ * g * u) = s g * u := by
  have ex : ∀ g, ∃ u ∈ U, ∃ γ, g = j γ * (DoubleCoset.mk j.range U g).out * u := fun g => by
    obtain ⟨_, u, ⟨γ, rfl⟩, hu, e⟩ := CompatibilityTheory.DoubleCoset.mk_out_eq_mul j.range U g
    exact ⟨u⁻¹, inv_mem hu, γ⁻¹, by rw [e, map_inv]; group⟩
  choose s hs c hc using ex
  refine ⟨s, hs, fun γ g u hu => ?_⟩
  have h1 := hc (j γ * g * u)
  rw [← (CompatibilityTheory.DoubleCoset.eq j.range U g _).2 ⟨_, ⟨γ, rfl⟩, u, hu, rfl⟩] at h1
  have h2 := hc g
  generalize (DoubleCoset.mk j.range U g).out = x at h1 h2
  generalize s (j γ * g * u) = w, c (j γ * g * u) = δ, hs (j γ * g * u) = hw at h1
  have e : x⁻¹ * j (δ⁻¹ * γ * c g) * x = w * (s g * u)⁻¹ := by
    have : w = x⁻¹ * (j δ)⁻¹ * (j γ * (j (c g) * x * s g) * u) := by rw [← h2, h1]; group
    rw [this, map_mul, map_mul, map_inv]; group
  have := fr _ x (e ▸ mul_mem hw (inv_mem (mul_mem (hs g) hu)))
  rw [this, map_one, mul_one, inv_mul_cancel, eq_comm, mul_inv_eq_one] at e
  exact e
end NonPolarizableAndCovers.NonarchimedeanSection
end
end
section
open scoped Matrix Classical
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace NonPolarizableAndCovers.TranslationContraction
open NonPolarizableAndCovers.NonarchimedeanSection
variable {K : Type} [Field K] {v : AbsoluteValue K ℝ} {N : ℕ} {I κ : Type} [Fintype I] [DecidableEq I] [Fintype κ]
  [DecidableEq κ] {G Γ : Type} [Group G] [Group Γ]
def twist (σ : (I → GL (Fin N) K) →* Matrix κ κ K) (β : G →* I → GL (Fin N) K) (F : G → κ → K) (g : G) : κ → K :=
  σ (β g⁻¹) *ᵥ F g
section twist
variable {σ : (I → GL (Fin N) K) →* Matrix κ κ K} {β : G →* I → GL (Fin N) K}
theorem tw_left {j : Γ →* G} {F : G → κ → K} (hl : ∀ γ g, F (j γ * g) = σ (β (j γ)) *ᵥ F g) (γ : Γ) (g : G) :
    twist σ β F (j γ * g) = twist σ β F g := by
  rw [twist, twist, hl, Matrix.mulVec_mulVec, ← map_mul, ← map_mul, show (j γ * g)⁻¹ * j γ = g⁻¹ by group]
theorem tw_right {U : Subgroup G} {F : G → κ → K} (hr : ∀ w ∈ U, ∀ g, F (g * w) = F g) {w : G} (hw : w ∈ U) (g : G) :
    twist σ β F (g * w) = σ (β w⁻¹) *ᵥ twist σ β F g := by
  rw [twist, twist, hr w hw, Matrix.mulVec_mulVec, ← map_mul, ← map_mul, mul_inv_rev]
theorem of_tw (F : G → κ → K) (g : G) : F g = σ (β g) *ᵥ twist σ β F g := by
  rw [twist, Matrix.mulVec_mulVec, ← map_mul, ← map_mul, mul_inv_cancel, map_one, map_one, Matrix.one_mulVec]
theorem tw_TT (J : Finset G) (F : G → κ → K) (g : G) :
    twist σ β (TT J F) g = ∑ x ∈ J, σ (β x) *ᵥ twist σ β F (g * x) := by
  rw [twist, TT, Matrix.mulVec_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [of_tw (σ := σ) (β := β) F (g * x), Matrix.mulVec_mulVec, ← map_mul, ← map_mul,
    show g⁻¹ * (g * x) = x by group]
theorem tw_smul (c : K) (F : G → κ → K) (g : G) : twist σ β (c • F) g = c • twist σ β F g := by
  rw [twist, twist, Pi.smul_apply, Matrix.mulVec_smul]
theorem tw_zero {F : G → κ → K} {g : G} (h : twist σ β F g = 0) : F g = 0 := by
  rw [of_tw (σ := σ) (β := β) F g, h, Matrix.mulVec_zero]
end twist
section bd
variable {a : I → Fin N → ℤ} {σ : (I → GL (Fin N) K) →* Matrix κ κ K} {β : G →* I → GL (Fin N) K} {s : K}
def PolynomialModelActionBound (v : AbsoluteValue K ℝ) (m : PolynomialModel a σ) (s : K) : Prop :=
  ∀ (k d : I → GL (Fin N) K) (y : κ → K) (r : ℝ), 0 ≤ r → (∀ i, IwR v (v (s ^ 2)) (k i)) → Dom v d →
    m.Bd v (s ^ 2) y r → m.Bd v (s ^ 2) ((chB a d)⁻¹ • σ (k * d) *ᵥ y) r ∧
  ∀ i₀, (∀ c c', c < c' → v ((d i₀).val c c) ≤ v (s ^ 2) * v ((d i₀).val c' c')) →
    ∀ e, v (m.cf (s ^ 2) e ((chB a d)⁻¹ • σ (k * d) *ᵥ y)) ≤ v s ^ dgI i₀ e * r
theorem act_k {m : PolynomialModel a σ} (hA : PolynomialModelActionBound v m s) {k : I → GL (Fin N) K} (hk : ∀ i, IwR v (v (s ^ 2)) (k i))
    {y : κ → K} {r : ℝ} (h0 : 0 ≤ r) (hy : m.Bd v (s ^ 2) y r) : m.Bd v (s ^ 2) (σ k *ᵥ y) r := by
  have := (hA k 1 y r h0 hk dom_one hy).1
  rwa [chB_one, inv_one, one_smul, mul_one] at this
theorem bd_all {j : Γ →* G} {U : Subgroup G} {R : Finset G} (hR : ∀ g, ∃ γ, ∃ x ∈ R, ∃ w ∈ U, g = j γ * x * w)
    {Q : ℕ} {i₀ : I} (hU : ∀ w ∈ U, IwQ v (s ^ 2) Q i₀ (β w)) {m : PolynomialModel a σ} (hA : PolynomialModelActionBound v m s) {h : G → κ → K}
    (hl : ∀ γ g, h (j γ * g) = h g) (hr : ∀ w ∈ U, ∀ g, h (g * w) = σ (β w⁻¹) *ᵥ h g) {r : ℝ} (h0 : 0 ≤ r)
    (hx : ∀ x ∈ R, m.Bd v (s ^ 2) (h x) r) (g : G) : m.Bd v (s ^ 2) (h g) r := by
  obtain ⟨γ, x, hx', w, hw, rfl⟩ := hR g
  rw [hr w hw, hl]
  exact act_k hA (hU _ (inv_mem hw)).1 h0 (hx x hx')
theorem bd_TT (hv : IsNonarchimedean v) {m : PolynomialModel a σ} (hA : PolynomialModelActionBound v m s) {Q : ℕ} {i₀ : I} {J : Finset G}
    {d : I → GL (Fin N) K} (hd : Dom v d) (hJ : ∀ x ∈ J, ∃ k, IwQ v (s ^ 2) Q i₀ k ∧ β x = k * d) {h : G → κ → K}
    {r : ℝ} (h0 : 0 ≤ r) (hb : ∀ g, m.Bd v (s ^ 2) (h g) r) (g : G) :
    m.Bd v (s ^ 2) (∑ x ∈ J, (chB a d)⁻¹ • σ (β x) *ᵥ h (g * x)) r :=
  Bd_sum hv m _ _ h0 fun x hx => by
    obtain ⟨k, hk, e⟩ := hJ x hx
    rw [e]; exact (hA k d _ r h0 hk.1 hd (hb _)).1
theorem abs_cf_translation_sum_le (hv : IsNonarchimedean v) {m : PolynomialModel a σ} (hA : PolynomialModelActionBound v m s) {Q : ℕ} {i₀ : I} {J : Finset G}
    {d : I → GL (Fin N) K} (hd : Dom v d) (hJ : ∀ x ∈ J, ∃ k, IwQ v (s ^ 2) Q i₀ k ∧ β x = k * d)
    (hu : ∀ c c', c < c' → v ((d i₀).val c c) ≤ v (s ^ 2) * v ((d i₀).val c' c')) {h : G → κ → K}
    {r : ℝ} (h0 : 0 ≤ r) (hb : ∀ g, m.Bd v (s ^ 2) (h g) r) (g : G) (e) :
    v (m.cf (s ^ 2) e (∑ x ∈ J, (chB a d)⁻¹ • σ (β x) *ᵥ h (g * x))) ≤ v s ^ dgI i₀ e * r := by
  rw [modelCoeff_sum]
  refine nonarchimedean_sum_le₂ hv _ _ (mul_nonneg (pow_nonneg (v.nonneg s) _) h0) fun x hx => ?_
  obtain ⟨k, hk, e'⟩ := hJ x hx
  rw [e']; exact (hA k d _ r h0 hk.1 hd (hb _)).2 i₀ hu e
theorem exists_max {j : Γ →* G} {U : Subgroup G} {R : Finset G} (hR : ∀ g, ∃ γ, ∃ x ∈ R, ∃ w ∈ U, g = j γ * x * w)
    {Q : ℕ} {i₀ : I} (hU : ∀ w ∈ U, IwQ v (s ^ 2) Q i₀ (β w)) {m : PolynomialModel a σ} (hA : PolynomialModelActionBound v m s) (hs : s ≠ 0)
    {h : G → κ → K} (hl : ∀ γ g, h (j γ * g) = h g) (hr : ∀ w ∈ U, ∀ g, h (g * w) = σ (β w⁻¹) *ᵥ h g) (h0 : h ≠ 0) :
    ∃ x₀ ∈ R, ∃ e₀, m.cf (s ^ 2) e₀ (h x₀) ≠ 0 ∧ ∀ g, m.Bd v (s ^ 2) (h g) (v (m.cf (s ^ 2) e₀ (h x₀))) := by
  obtain ⟨g, hg⟩ := Function.ne_iff.1 h0
  obtain ⟨γ, x, hx, w, hw, rfl⟩ := hR g
  have hx0 : h x ≠ 0 := fun e => hg (by rw [Pi.zero_apply, hr w hw, hl, e, Matrix.mulVec_zero])
  have : ∃ e ∈ Exps m, m.cf (s ^ 2) e (h x) ≠ 0 := by
    by_contra hc; push Not at hc
    exact hx0 (eq_zero m (pow_ne_zero 2 hs) hc)
  obtain ⟨e, he, hne⟩ := this
  obtain ⟨p, hp, hmax⟩ := Finset.exists_max_image (R ×ˢ Exps m) (fun p => v (m.cf (s ^ 2) p.2 (h p.1)))
    ⟨(x, e), Finset.mem_product.2 ⟨hx, he⟩⟩
  have hpne : m.cf (s ^ 2) p.2 (h p.1) ≠ 0 := fun z => by
    have := hmax (x, e) (Finset.mem_product.2 ⟨hx, he⟩)
    simp only [z, map_zero] at this
    exact hne (v.eq_zero.1 (le_antisymm this (v.nonneg _)))
  refine ⟨p.1, (Finset.mem_product.1 hp).1, p.2, hpne, bd_all hR hU hA hl hr (v.nonneg _) (fun y hy e' => ?_)⟩
  by_cases he' : e' ∈ Exps m
  · exact hmax (y, e') (Finset.mem_product.2 ⟨hy, he'⟩)
  · rw [cf_eq_zero_of_not_mem_support m _ (fun h' => he' (mem_exps_of_mem_support m h')), map_zero]; exact v.nonneg _
end bd
end NonPolarizableAndCovers.TranslationContraction
end
end
