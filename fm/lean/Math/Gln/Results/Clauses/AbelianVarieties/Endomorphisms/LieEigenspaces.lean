import Gln.Results.Clauses.AbelianVarieties.Statements.HomomorphismSteps
import Gln.Results.Clauses.AbelianVarieties.Representations.Eigenspaces
import Gln.Results.Clauses.AbelianVarieties.TateModules.Centre

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable section
namespace MainClauses.AbelianCuspForms
open CategoryTheory AlgebraicGeometry MonObj NumberField Matrix Polynomial Module
open scoped Classical

namespace LieAlgebraEigenspaces

section diagonal
variable {E k : Type} [Field E] [NumberField E] [Field k] [CharZero k] {g : ℕ} (z : E →+* Matrix (Fin g) (Fin g) k)

abbrev space (ψ : E →+* k) : Submodule k (Fin g → k) := ⨅ a : E, Module.End.eigenspace (Matrix.toLin' (z a)) (ψ a)

lemma mem_space (ψ : E →+* k) (y : Fin g → k) : y ∈ space z ψ ↔ ∀ a, z a *ᵥ y = ψ a • y := by
  simp [Submodule.mem_iInf]

lemma z_smul (q : ℚ) (a : E) : z (q • a) = (q : k) • z a := by
  rw [map_rat_smul, Rat.cast_smul_eq_qsmul]

variable {I : Type} [Fintype I] (b : Basis I ℚ E)

def proj (ψ : E →+* k) : Matrix (Fin g) (Fin g) k := ∑ i, ψ (b.traceDual i) • z (b i)

lemma z_mul_proj (ψ : E →+* k) (a : E) : z a * proj z b ψ = ψ a • proj z b ψ := by
  have h1 : ∀ i, z (a * b i) = ∑ j, ((Algebra.trace ℚ E (a * b.traceDual j * b i) : ℚ) : k) • z (b j) := by
    intro i
    conv_lhs => rw [← TraceFormEigenspaces.expand b (a * b i)]
    simp only [map_sum, z_smul, mul_right_comm a (b i)]
  have h2 : ∀ j, ψ a * ψ (b.traceDual j) = ∑ i, ψ (b.traceDual i) * ((Algebra.trace ℚ E (a * b.traceDual j * b i) : ℚ) : k) := by
    intro j
    rw [← map_mul]
    conv_lhs => rw [← TraceFormEigenspaces.expand_dual b (a * b.traceDual j)]
    simp only [map_sum, Rat.smul_def, map_mul, map_ratCast, mul_comm]
  simp only [proj, Finset.mul_sum, Finset.smul_sum, Matrix.mul_smul, ← map_mul, h1, smul_smul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← Finset.sum_smul, map_mul, h2]

variable [IsAlgClosed k]

lemma sum_proj : ∑ ψ : E →+* k, proj z b ψ = 1 := by
  simp only [proj]
  rw [Finset.sum_comm]
  simp only [← Finset.sum_smul, ← TraceFormEigenspaces.trace_eq, ← z_smul, ← map_sum]
  have := TraceFormEigenspaces.expand b 1
  simp only [_root_.one_mul] at this
  rw [this, map_one]

lemma proj_mulVec {ψ φ : E →+* k} {y : Fin g → k} (h : y ∈ space z φ) : proj z b ψ *ᵥ y = if ψ = φ then y else 0 := by
  rw [mem_space] at h
  simp only [proj, Matrix.sum_mulVec, Matrix.smul_mulVec, h, smul_smul, ← Finset.sum_smul, TraceFormEigenspaces.orth]
  split_ifs <;> simp

lemma isInternal : DirectSum.IsInternal (space z) := by
  let b := Module.finBasis ℚ E
  refine DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top (fun ψ => ?_) ?_
  · rw [Submodule.disjoint_def]
    intro y hy hy'
    have hk : (⨆ φ, ⨆ (_ : φ ≠ ψ), space z φ) ≤ LinearMap.ker (Matrix.toLin' (proj z b ψ)) :=
      iSup₂_le fun φ hφ x hx => by
        rw [LinearMap.mem_ker, Matrix.toLin'_apply, proj_mulVec z b hx, ite_eq_right (Ne.symm hφ)]
    have := hk hy'
    rwa [LinearMap.mem_ker, Matrix.toLin'_apply, proj_mulVec z b hy, ite_eq_left rfl] at this
  · rw [eq_top_iff]
    intro y _
    rw [← Matrix.one_mulVec y, ← sum_proj z b, Matrix.sum_mulVec]
    refine Submodule.sum_mem _ fun ψ _ => Submodule.mem_iSup_of_mem ψ ?_
    rw [mem_space]
    intro a
    rw [Matrix.mulVec_mulVec, z_mul_proj, Matrix.smul_mulVec]

end diagonal
end LieAlgebraEigenspaces

open LieAlgebraEigenspaces in
theorem diagonal : St_diagonal := by
  intro E k _ _ _ _ _ g z
  let B := (isInternal z).collectedBasis fun ψ => Module.finBasis k (space z ψ)
  have hc : Fintype.card (Fin g) = Fintype.card (Σ ψ : E →+* k, Fin (finrank k (space z ψ))) := by
    rw [← finrank_eq_card_basis B, finrank_fintype_fun_eq_card]
  let e := Fintype.equivOfCardEq hc
  refine ⟨fun i => (e i).1, fun a => ?_, fun ψ => ?_⟩
  · have hd : LinearMap.toMatrix B B (Matrix.toLin' (z a)) = Matrix.diagonal fun s => s.1 a := by
      ext s t
      have ht : B t ∈ space z t.1 := (isInternal z).collectedBasis_mem _ t
      rw [LinearMap.toMatrix_apply, Matrix.toLin'_apply, (mem_space z _ _).1 ht a, map_smul, B.repr_self, Matrix.diagonal_apply]
      by_cases h : s = t
      · simp [h]
      · simp [h]
    rw [← Matrix.charpoly_toLin', ← LinearMap.charpoly_toMatrix _ B, hd, Matrix.charpoly_diagonal]
    exact (Equiv.prod_comp e fun s => X - C (s.1 a)).symm
  · rw [Nat.card_congr ((e.subtypeEquiv (q := fun s => s.1 = ψ) fun _ => Iff.rfl).trans (Equiv.sigmaSubtype ψ))]
    simp

namespace LieAlgebraEigenspaces

lemma extend {C E A : Type} [Field E] [CharZero E] [Ring A] [Algebra ℚ A] (t : C → E) (d : C → A) (inj : Function.Injective t)
    (add : ∀ a b, ∃ c, t c = t a + t b ∧ d c = d a + d b) (mul : ∀ a b, ∃ c, t c = t a * t b ∧ d c = d a * d b) (one : ∃ c, t c = 1 ∧ d c = 1)
    (quot : ∀ x, ∃ (m : ℕ) (e : C), 0 < m ∧ m • x = t e) : ∃ δ : E →+* A, ∀ e, δ (t e) = d e := by
  have ns : ∀ (e : C) (m : ℕ), 0 < m → ∃ c, t c = m • t e ∧ d c = m • d e := by
    intro e m hm
    induction m, hm using Nat.le_induction with
    | base => exact ⟨e, by simp, by simp⟩
    | succ m _ ih =>
      obtain ⟨c, h, h'⟩ := ih
      obtain ⟨c', k, k'⟩ := add c e
      exact ⟨c', by rw [k, h, succ_nsmul], by rw [k', h', succ_nsmul]⟩
  have canc : ∀ (m : ℕ) (x y : A), 0 < m → m • x = m • y → x = y := fun m x y hm h => by
    have h' : (m : ℚ) • x = (m : ℚ) • y := by simpa only [Nat.cast_smul_eq_nsmul] using h
    exact smul_right_injective A (by exact_mod_cast hm.ne' : (m : ℚ) ≠ 0) h'
  choose m e hm he using quot
  let f : E → A := fun x => ((m x : ℚ)⁻¹) • d (e x)
  have hf : ∀ x, m x • f x = d (e x) := fun x => by
    rw [← Nat.cast_smul_eq_nsmul ℚ, smul_inv_smul₀ (by exact_mod_cast (hm x).ne')]
  have key : ∀ x (n : ℕ) c, 0 < n → n • x = t c → n • f x = d c := by
    intro x n c hn h
    obtain ⟨u, hu, hu'⟩ := ns c (m x) (hm x)
    obtain ⟨v, hv, hv'⟩ := ns (e x) n hn
    have : u = v := inj (by rw [hu, hv, ← h, ← he, smul_comm])
    refine canc (m x) _ _ (hm x) ?_
    rw [smul_comm, hf, ← hv', ← this, hu']
  have ht : ∀ c, f (t c) = d c := fun c => by simpa using key (t c) 1 c one_pos (one_smul _ _)
  have hadd : ∀ x y, f (x + y) = f x + f y := by
    intro x y
    obtain ⟨u, hu, hu'⟩ := ns (e x) (m y) (hm y)
    obtain ⟨v, hv, hv'⟩ := ns (e y) (m x) (hm x)
    obtain ⟨c, hc, hc'⟩ := add u v
    have hp := Nat.mul_pos (hm x) (hm y)
    refine canc _ _ _ hp ?_
    rw [key _ _ c hp (by rw [hc, hu, hv, ← he, ← he, smul_add, smul_smul, smul_smul, mul_comm (m y)]), hc', hu', hv', ← hf, ← hf, smul_add, smul_smul,
      smul_smul, mul_comm (m y)]
  have hmul : ∀ x y, f (x * y) = f x * f y := by
    intro x y
    obtain ⟨c, hc, hc'⟩ := mul (e x) (e y)
    have hp := Nat.mul_pos (hm x) (hm y)
    refine canc _ _ _ hp ?_
    rw [key _ _ c hp (by rw [hc, ← he, ← he, smul_mul_smul_comm]), hc', ← hf, ← hf, smul_mul_smul_comm]
  obtain ⟨c, hc, hc'⟩ := one
  exact ⟨{ toFun := f, map_one' := by rw [← hc, ht, hc'], map_mul' := hmul, map_add' := hadd,
           map_zero' := by simpa using hadd 0 0 }, ht⟩

lemma factor {E N : Type} [Field E] [NumberField E] [Field N] [NumberField N] [IsGalois ℚ N] (j : N →+* ℂ) (φ₀ : E →+* N) (ψ : E →+* ℂ) :
    ∃ w : E →+* N, j.comp w = ψ := by
  have h : ∀ x, ψ x ∈ j.fieldRange := by
    intro x
    have hi : IsIntegral ℚ x := Algebra.IsIntegral.isIntegral x
    have hm : minpoly ℚ (φ₀.toRatAlgHom x) = minpoly ℚ x := minpoly.algHom_eq _ φ₀.injective x
    have hs : ((minpoly ℚ x).map (algebraMap ℚ N)).Splits := hm ▸ Normal.splits inferInstance (φ₀.toRatAlgHom x)
    refine hs.mem_range_of_isRoot (i := j) (Polynomial.map_ne_zero (minpoly.ne_zero hi)) ?_
    rw [Polynomial.map_map, Subsingleton.elim (j.comp (algebraMap ℚ N)) (algebraMap ℚ ℂ), IsRoot.def, eval_map_algebraMap]
    have := Polynomial.aeval_algHom_apply ψ.toRatAlgHom x (minpoly ℚ x)
    rw [minpoly.aeval, map_zero] at this
    exact this
  exact ⟨j.rangeRestrictFieldEquiv.symm.toRingHom.comp (ψ.codRestrict j.fieldRange h), RingHom.ext fun x =>
    j.rangeRestrictFieldEquiv_apply_symm_apply _⟩

variable {K : Type} [Field K]

lemma lieDim_le {P : Pair K ℂ} {τ : K →+* ℂ} {m m' : ℕ} (h : P.LieDim τ m) (h' : P.LieDim τ m') : m ≤ m' := by
  obtain ⟨i, hi, hs, hr⟩ := h
  obtain ⟨i', hi', hs', hr'⟩ := h'
  have ex : ∀ x : Fin m → ℂ, ∃ y : Fin m' → ℂ, i' (.ofAdd y) = i (.ofAdd x) := fun x => (hr' _).2 ((hr _).1 ⟨_, rfl⟩)
  choose f hf using ex
  let F : (Fin m → ℂ) →ₗ[ℂ] (Fin m' → ℂ) :=
    { toFun := f
      map_add' := fun x y => Multiplicative.ofAdd.injective (hi' (by rw [hf, ofAdd_add, ofAdd_add, map_mul, map_mul, hf, hf]))
      map_smul' := fun c x => Multiplicative.ofAdd.injective (hi' (Over.OverMorphism.ext (by rw [hf, hs, RingHom.id_apply, hs', hf]))) }
  have hF : Function.Injective F := fun x y e => Multiplicative.ofAdd.injective (hi (by rw [← hf, ← hf]; exact congrArg (fun v => i' (.ofAdd v)) e))
  simpa using LinearMap.finrank_le_finrank_of_injective hF

lemma exists_action [NumberField K] (h₁ : St_lie_add) (h₂ : St_lattice) (h₃ : St_centre_field) (P : Pair K ℂ) {g : ℕ} (𝔇 : LieData P.A.X (Fin g → K)) :
    ∃ δ : P.E →+* Matrix (Fin g) (Fin g) K, ∀ (e : P.A.Centre) D, 𝔇.Induces e.1 (Matrix.toLin' D) ↔ D = δ (P.toImageField e) := by
  obtain ⟨Λ⟩ := h₂ K P.A
  obtain ⟨_, z, hz, hq, -⟩ := (h₃ K).1 P Λ
  obtain ⟨hadd, hex⟩ := h₁ K P.A.X _ 𝔇
  choose d hd hu using fun e : P.A.Centre => hex e.1 e.2.1
  obtain ⟨δ, hδ⟩ := extend P.toImageField (fun e => LinearMap.toMatrix' (d e)) (fun a b h => Subtype.ext (EndomorphismAlgebraCentre.R_inj Λ a.2.1 b.2.1 (by
      rw [EndomorphismAlgebraCentre.R, EndomorphismAlgebraCentre.R, ← hz, ← hz, h])))
    (fun a b => by
      obtain ⟨c, hc, -⟩ := EndomorphismAlgebraCentre.exists_add Λ a b
      refine ⟨c, Subtype.ext (P.map_add a b c hc), ?_⟩
      rw [← map_add, hu c (d a + d b)]
      intro S _ _ l
      rw [LinearMap.comp_add, hadd, hd, hd, hc, MonObj.comp_mul])
    (fun a b => by
      obtain ⟨c, hc, -⟩ := EndomorphismAlgebraCentre.exists_mul Λ a b
      refine ⟨c, Subtype.ext (P.map_mul a b c hc), ?_⟩
      rw [← LinearMap.toMatrix'_comp, hu c (d a ∘ₗ d b)]
      intro S _ _ l
      rw [← LinearMap.comp_assoc, hd, hd, hc, Category.assoc])
    (by
      obtain ⟨c, hc, -⟩ := EndomorphismAlgebraCentre.exists_one Λ
      refine ⟨c, Subtype.ext (P.map_one c hc), ?_⟩
      rw [← LinearMap.toMatrix'_id, hu c LinearMap.id]
      intro S _ _ l
      rw [LinearMap.comp_id, hc, Category.comp_id]) hq
  refine ⟨δ, fun e D => ⟨fun h => ?_, fun h => ?_⟩⟩
  · rw [hδ, ← hu e _ h, LinearMap.toMatrix'_toLin']
  · rw [h, hδ, Matrix.toLin'_toMatrix']
    exact hd e

def dual {E : Type} [Field E] {g : ℕ} (τ : K →+* ℂ) (δ : E →+* Matrix (Fin g) (Fin g) K) : E →+* Matrix (Fin g) (Fin g) ℂ where
  toFun a := ((δ a).map τ)ᵀ
  map_one' := by rw [map_one, Matrix.map_one _ τ.map_zero τ.map_one, Matrix.transpose_one]
  map_mul' a b := by rw [mul_comm, map_mul, Matrix.map_mul, Matrix.transpose_mul]
  map_zero' := by rw [map_zero, Matrix.map_zero _ τ.map_zero, Matrix.transpose_zero]
  map_add' a b := by rw [map_add, Matrix.map_add _ τ.map_add, Matrix.transpose_add]

section tangent
variable [Algebra K ℂ] {X : Over (Spec (.of K))} [GrpObj X] {Ω : Type} [AddCommGroup Ω] [Module K Ω] (𝔇 : LieData X Ω)

lemma i_smul (c : ℂ) (l : Ω →ₗ[K] ℂ) : (𝔇.i ℂ (c • l)).left = scale c ≫ (𝔇.i ℂ l).left :=
  𝔇.natural ℂ ℂ _ (AlgHom.id K ℂ) c (fun z => ⟨TrivSqZeroExt.fst_map _ z, TrivSqZeroExt.snd_map _ z⟩) l _ fun _ => rfl

lemma i_zero (h₁ : St_lie_add) : 𝔇.i ℂ 0 = 1 := by
  have := (h₁ K X Ω 𝔇).1 ℂ 0 0
  rw [add_zero] at this
  exact left_eq_mul.1 this

lemma mem_range (h₁ : St_lie_add) (y) : y ∈ Set.range (𝔇.i ℂ) ↔ scale 0 ≫ y.left = (1 : specAlongRingHom (algebraMap K (DualNumber ℂ)) ⟶ X).left := by
  constructor
  · rintro ⟨l, rfl⟩
    rw [← i_smul, zero_smul, i_zero 𝔇 h₁]
  · intro h
    have hs : Spec.map (CommRingCat.ofHom (TrivSqZeroExt.fstHom K ℂ ℂ).toRingHom) ≫ scale 0 =
        Spec.map (CommRingCat.ofHom (TrivSqZeroExt.fstHom K ℂ ℂ).toRingHom) := by
      rw [scale, ← Spec.map_comp, ← CommRingCat.ofHom_comp]
      congr 2
      exact RingHom.ext fun z => TrivSqZeroExt.fst_map _ z
    rw [𝔇.range, ← (𝔇.range ℂ 1).1 ⟨0, i_zero 𝔇 h₁⟩, ← h, ← Category.assoc, hs]

def form (g : ℕ) : (Fin g → ℂ) ≃ₗ[ℂ] ((Fin g → K) →ₗ[K] ℂ) := (Pi.basisFun K (Fin g)).constr ℂ

lemma form_comp {g : ℕ} (D : Matrix (Fin g) (Fin g) K) (v : Fin g → ℂ) :
    form g v ∘ₗ Matrix.toLin' D = form g ((D.map (algebraMap K ℂ))ᵀ *ᵥ v) := by
  refine (Pi.basisFun K (Fin g)).ext fun a => ?_
  rw [form, Basis.constr_basis, LinearMap.comp_apply, Basis.constr_apply_fintype]
  simp [Matrix.mulVec, dotProduct, Algebra.smul_def]

end tangent

lemma lieDim [Algebra K ℂ] (h₁ : St_lie_add) (P : Pair K ℂ) [NumberField P.E] (hq : ∀ a, ∃ (m : ℕ) (e : P.A.Centre), 0 < m ∧ m • a = P.toImageField e) {g : ℕ}
    (𝔇 : LieData P.A.X (Fin g → K)) (δ : P.E →+* Matrix (Fin g) (Fin g) K) (hδ : ∀ e : P.A.Centre, 𝔇.Induces e.1 (Matrix.toLin' (δ (P.toImageField e)))) :
    P.LieDim (algebraMap K ℂ) (finrank ℂ (space (dual (algebraMap K ℂ) δ) P.E.subtype)) := by
  set V := space (dual (algebraMap K ℂ) δ) P.E.subtype with hV
  let B := (Module.finBasis ℂ V).equivFun.symm
  let L : (Fin (finrank ℂ V) → ℂ) →ₗ[ℂ] ((Fin g → K) →ₗ[K] ℂ) := (form g).toLinearMap ∘ₗ V.subtype ∘ₗ B.toLinearMap
  have hL : Function.Injective L := (form g).injective.comp (V.injective_subtype.comp B.injective)
  have key : ∀ v : Fin g → ℂ, v ∈ V ↔ ∀ e : P.A.Centre, (𝔇.i ℂ (form g v) ≫ e.1).left = scale (P.φ e) ≫ (𝔇.i ℂ (form g v)).left := by
    intro v
    have h : ∀ e : P.A.Centre, (𝔇.i ℂ (form g v) ≫ e.1).left = scale (P.φ e) ≫ (𝔇.i ℂ (form g v)).left ↔
        dual (algebraMap K ℂ) δ (P.toImageField e) *ᵥ v = P.E.subtype (P.toImageField e) • v := by
      intro e
      rw [← hδ e, ← i_smul, form_comp, ← map_smul]
      exact ⟨fun h => (form g).injective (𝔇.inj ℂ (Over.OverMorphism.ext h)), fun h => congrArg (fun u => (𝔇.i ℂ (form g u)).left) h⟩
    rw [hV, mem_space]
    refine ⟨fun hv e => (h e).2 (hv _), fun hv a => ?_⟩
    obtain ⟨m, e, hm, he⟩ := hq a
    have := (h e).1 (hv e)
    rw [← he, map_nsmul, map_nsmul, Matrix.smul_mulVec, smul_assoc, ← Nat.cast_smul_eq_nsmul ℂ, ← Nat.cast_smul_eq_nsmul ℂ] at this
    exact smul_right_injective _ (by exact_mod_cast hm.ne') this
  refine ⟨MonoidHom.mk' (fun x => 𝔇.i ℂ (L x.toAdd)) fun x y => ?_, fun x y h => hL (𝔇.inj ℂ h), fun c x => ?_, fun y => ⟨?_, ?_⟩⟩
  · rw [toAdd_mul, map_add]
    exact (h₁ K _ _ 𝔇).1 ℂ _ _
  · change (𝔇.i ℂ (L (c • x))).left = scale c ≫ (𝔇.i ℂ (L x)).left
    rw [map_smul, i_smul]
  · rintro ⟨x, rfl⟩
    exact ⟨(mem_range 𝔇 h₁ _).1 ⟨_, rfl⟩, (key _).1 (B x.toAdd).2⟩
  · rintro ⟨h, h'⟩
    obtain ⟨l, rfl⟩ := (mem_range 𝔇 h₁ y).2 h
    obtain ⟨v, rfl⟩ := (form g).surjective l
    obtain ⟨x, hx⟩ := B.surjective ⟨v, (key v).2 h'⟩
    refine ⟨.ofAdd x, ?_⟩
    change 𝔇.i ℂ (form g (B x).1) = _
    rw [hx]

end LieAlgebraEigenspaces

open LieAlgebraEigenspaces in
theorem lie_eigen (h₁ : St_lie_add) (h₂ : St_lie_free) (h₃ : St_dimension) (h₄ : St_lattice) (h₅ : St_centre_field) : St_lie_eigen := by
  intro K _ _ P τ
  let : Algebra K ℂ := τ.toAlgebra
  obtain ⟨Λ⟩ := h₄ K P.A
  obtain ⟨_, -, -, hq, -⟩ := (h₅ K).1 P Λ
  obtain ⟨g₀, hg, -⟩ := h₃ K P.A
  obtain ⟨𝔇₀⟩ := h₂ K P.A.X g₀ hg
  obtain ⟨δ₀, hδ₀⟩ := exists_action h₁ h₄ h₅ P 𝔇₀
  have hm₀ : P.LieDim τ _ := lieDim h₁ P hq 𝔇₀ δ₀ fun e => (hδ₀ e _).2 rfl
  refine ⟨_, hm₀, fun N _ _ _ j τ₀ φ₀ hτ hφ g 𝔇 => ?_⟩
  obtain ⟨δ, hδ⟩ := exists_action h₁ h₄ h₅ P 𝔇
  have hm : P.LieDim τ _ := lieDim h₁ P hq 𝔇 δ fun e => (hδ e _).2 rfl
  obtain ⟨w', hw, hc⟩ := diagonal P.E ℂ g (dual τ δ)
  choose w hj using fun i => factor j φ₀ (w' i)
  refine ⟨w, ?_, fun e D hD => Polynomial.map_injective j j.injective ?_⟩
  · refine Eq.trans ?_ ((hc P.E.subtype).trans ((lieDim_le hm hm₀).antisymm (lieDim_le hm₀ hm)))
    refine Nat.card_congr (Equiv.subtypeEquivRight fun i => ⟨fun h => by rw [← hj, h, hφ], fun h => ?_⟩)
    exact RingHom.ext fun x => j.injective (RingHom.congr_fun (((hj i).trans h).trans hφ.symm) x)
  · have h := hw (P.toImageField e)
    change ((δ (P.toImageField e)).map τ)ᵀ.charpoly = _ at h
    rw [← Matrix.charpoly_map, Matrix.map_map, ← RingHom.coe_comp, hτ, (hδ e D).1 hD, ← Matrix.charpoly_transpose, h, Polynomial.map_prod]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [Polynomial.map_sub, map_X, map_C, ← hj]
    rfl

end MainClauses.AbelianCuspForms
