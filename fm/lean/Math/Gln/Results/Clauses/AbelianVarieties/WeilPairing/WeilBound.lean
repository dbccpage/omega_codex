import Gln.Results.Clauses.AbelianVarieties.Statements.SubgroupSteps
import Gln.Results.Clauses.AbelianVarieties.GroupSchemes.GroupLaws
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.ModulePullback.TensorPowerMonoidal

set_option autoImplicit false

noncomputable section
namespace MainClauses.AbelianCuspForms
open CategoryTheory CategoryTheory.Limits MonoidalCategory AlgebraicGeometry MonObj Matrix Polynomial

namespace RosatiTraceWeilBound

theorem cast_ne_zero (k : Type) [Field k] (p : ℕ) [Fact p.Prime] [CharP k p] {ℓ : ℕ} (hℓ : ℓ.Prime) (h : ℓ ≠ p) : (ℓ : k) ≠ 0 := fun e =>
  h ((Nat.prime_dvd_prime_iff_eq Fact.out hℓ).1 ((CharP.cast_eq_zero_iff k p ℓ).1 e)).symm

theorem exists_prime_ne (p : ℕ) : ∃ ℓ : ℕ, ℓ.Prime ∧ ℓ ≠ p := by
  obtain ⟨ℓ, h1, h2⟩ := Nat.exists_infinite_primes (p + 1)
  exact ⟨ℓ, h2, by omega⟩

theorem rank_eq (hl : St_lift) (hc : St_count) {k : Type} [Field k] [IsAlgClosed k] (A : AbelianVariety k) {g ℓ n : ℕ} [Fact ℓ.Prime] (S : Coord ℓ n A.Pt)
    (hg : SmoothOfRelativeDimension g A.X.hom) (h : (ℓ : k) ≠ 0) : n = 2 * g :=
  Nat.pow_right_injective (Fact.out : ℓ.Prime).two_le ((hl ℓ n n _ _ S S (MonoidHom.id _)).2.2.symm.trans (hc k k (algebraMap k k) A g ℓ hg h))

theorem exists_coord (hx : St_coord_exists) (hc : St_count) (hl : St_lift) (he : St_end_ring) {k : Type} [Field k] [IsAlgClosed k] (A : AbelianVariety k) {g : ℕ} (ℓ : ℕ) [Fact ℓ.Prime]
    (hg : SmoothOfRelativeDimension g A.X.hom) (h : (ℓ : k) ≠ 0) (α : A.X ⟶ A.X) (hα : IsMonHom α) : ∃ (S : Coord ℓ (2 * g) A.Pt) (F : Matrix (Fin (2 * g)) (Fin (2 * g)) ℚ_[ℓ]), S.Induces S (· ≫ α) F := by
  obtain ⟨S⟩ := hx ℓ (2 * g) A.Pt ((he k A.X A.X (isCommMonObj_of_isProper_of_geometricallyIntegral A.X)).1 _) fun m =>
    hc k k _ A g (ℓ ^ m) hg (by rw [Nat.cast_pow]; exact pow_ne_zero _ h)
  obtain ⟨F, hF, -⟩ := (hl ℓ _ _ _ _ S S (MonoidHom.mk' (· ≫ α) fun a b => MonObj.mul_comp a b α)).1
  exact ⟨S, F, hF⟩

theorem det_add {K : Type} [Field K] {n : ℕ} (Ψ u : Matrix (Fin n) (Fin n) K) (m : ℕ) : (m • Ψ + Ψ * u).det = Ψ.det * (-u).charpoly.eval (m : K) := by
  rw [Matrix.eval_charpoly, ← Matrix.det_mul, sub_neg_eq_add, Matrix.mul_add, map_natCast, nsmul_eq_mul']

def endPower {C : Type*} [Category C] {X : C} (f : X ⟶ X) : ℕ → (X ⟶ X)
  | 0 => 𝟙 X
  | j + 1 => endPower f j ≫ f

theorem isMonHom_iter {C : Type*} [Category C] [CartesianMonoidalCategory C] {X : C} [MonObj X] (f : X ⟶ X) [IsMonHom f] : ∀ j, IsMonHom (endPower f j)
  | 0 => inferInstanceAs (IsMonHom (𝟙 X))
  | j + 1 => by
    have := isMonHom_iter f j
    exact inferInstanceAs (IsMonHom (endPower f j ≫ f))

section
variable {k : Type} [Field k] {A : AbelianVariety k} {ℓ n : ℕ} [Fact ℓ.Prime] {S : Coord ℓ n A.Pt}

theorem induces_iter {α : A.X ⟶ A.X} {F : Matrix (Fin n) (Fin n) ℚ_[ℓ]} (h : S.Induces S (· ≫ α) F) : ∀ j, S.Induces S (· ≫ endPower α j) (F ^ j)
  | 0 => fun x => by rw [pow_zero, Matrix.one_mulVec]; exact (Category.comp_id _).symm
  | j + 1 => fun x => by
    rw [pow_succ', ← Matrix.mulVec_mulVec, h, induces_iter h j x]
    exact Category.assoc _ _ _

theorem induces_comb {α : A.X ⟶ A.X} {F : Matrix (Fin n) (Fin n) ℚ_[ℓ]} (h : S.Induces S (· ≫ α) F) (a b : ℤ) : S.Induces S (· ≫ (𝟙 A.X ^ a * α ^ b)) (a • 1 + b • F) := fun x => by
  rw [Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, ofAdd_add, ofAdd_zsmul, ofAdd_zsmul, map_mul, map_zpow, map_zpow, h x]
  change _ = S.p (.ofAdd x) ≫ (𝟙 A.X ^ a * α ^ b)
  rw [MonObj.comp_mul, GrpObj.comp_zpow, GrpObj.comp_zpow, Category.comp_id]

theorem tensorPow_congr {X : Scheme.{0}} {L M : X.Modules} (e : L ≅ M) : ∀ n : ℕ, Nonempty (L.tensorPow n ≅ M.tensorPow n)
  | 0 => ⟨Iso.refl _⟩
  | n + 1 => (tensorPow_congr e n).map fun e' => tensorIso e' e

def pullComp (f g : A.X ⟶ A.X) (𝓛 : A.X.left.Modules) : pull (f ≫ g) 𝓛 ≅ pull f (pull g 𝓛) := ((Scheme.Modules.pullbackComp f.left g.left).app 𝓛).symm

def Scales (𝓛 : A.X.left.Modules) (f : A.X ⟶ A.X) : Prop := ∃ m : ℕ, Nonempty (pull f 𝓛 ≅ 𝓛.tensorPow m)

theorem Scales.comp (ht : St_tensor_pow) {𝓛 : A.X.left.Modules} {f g : A.X ⟶ A.X} (hf : Scales 𝓛 f) (hg : Scales 𝓛 g) : Scales 𝓛 (f ≫ g) := by
  obtain ⟨a, ⟨ef⟩⟩ := hf
  obtain ⟨b, ⟨eg⟩⟩ := hg
  obtain ⟨e₁⟩ := Scheme.Modules.nonempty_pullback_tensorPow_iso_monoidalV2 f.left 𝓛 b
  obtain ⟨e₂⟩ := tensorPow_congr ef b
  obtain ⟨e₃⟩ := ((ht _ 𝓛).1 a b).2
  exact ⟨a * b, ⟨pullComp f g 𝓛 ≪≫ (Scheme.Modules.pullback f.left).mapIso eg ≪≫ e₁ ≪≫ e₂ ≪≫ e₃⟩⟩

theorem Scales.inv {𝓛 : A.X.left.Modules} (hs : Symmetric' A 𝓛) {f : A.X ⟶ A.X} (hf : Scales 𝓛 f) : Scales 𝓛 f⁻¹ := by
  obtain ⟨a, ⟨ef⟩⟩ := hf
  obtain ⟨e⟩ := hs
  have h : f⁻¹ = f ≫ (𝟙 A.X)⁻¹ := by rw [GrpObj.comp_inv, Category.comp_id]
  rw [h]
  exact ⟨a, ⟨pullComp f _ 𝓛 ≪≫ (Scheme.Modules.pullback f.left).mapIso e ≪≫ ef⟩⟩

theorem Scales.zpow (ht : St_tensor_pow) {𝓛 : A.X.left.Modules} (hs : Symmetric' A 𝓛) (h1 : ∀ a : ℕ, Scales 𝓛 (𝟙 A.X ^ a)) {f : A.X ⟶ A.X} (hf : Scales 𝓛 f) (b : ℤ) : Scales 𝓛 (f ^ b) := by
  have h : ∀ a : ℕ, Scales 𝓛 (f ^ a) := fun a => by
    have := hf.comp ht (h1 a)
    rwa [MonObj.comp_pow, Category.comp_id] at this
  cases b with
  | ofNat a => rw [Int.ofNat_eq_natCast, zpow_natCast]; exact h a
  | negSucc a => rw [zpow_negSucc]; exact (h _).inv hs

theorem Scales.iter (ht : St_tensor_pow) {𝓛 : A.X.left.Modules} (h1 : Scales 𝓛 (𝟙 A.X)) {f : A.X ⟶ A.X} (hf : Scales 𝓛 f) : ∀ j, Scales 𝓛 (endPower f j)
  | 0 => h1
  | j + 1 => (Scales.iter ht h1 hf j).comp ht hf
end

theorem sq_le (g : ℕ) (R s : ℤ) (h : ∀ a b : ℤ, 0 ≤ 2 * g * (a ^ 2 + b ^ 2 * R) + 2 * a * b * s) : s ^ 2 ≤ (2 * g) ^ 2 * R := by
  rcases Nat.eq_zero_or_pos g with rfl | hg
  · have := h s (-1)
    push_cast at this ⊢
    nlinarith
  · have h1 := h s (-(2 * g))
    have h2 : (0 : ℤ) < 2 * g := by positivity
    have h3 : 0 ≤ 2 * (g : ℤ) * ((2 * g) ^ 2 * R - s ^ 2) := by nlinarith
    linarith [(mul_nonneg_iff_of_pos_left h2).1 h3]

end RosatiTraceWeilBound
open RosatiTraceWeilBound

theorem positivity (h₁ : St_inequality) (h₂ : St_form_size) (h₃ : St_form_functor) (h₄ : St_riemann_roch) (h₅ : St_pull_sections) (h₆ : GlobalSectionsTensorMonotone) (h₇ : St_theta_kernel)
    (h₈ : St_lift) (h₉ : St_count) (h₁₀ : St_tensor_pow) : St_positivity := by
  intro k _ _ p _ _ A 𝓛 x y c U hL hx he H
  obtain ⟨e⟩ := he
  obtain ⟨g, hg, -⟩ := dimension k A
  have hU : U.Monic ∧ U.natDegree = 2 * g := by
    obtain ⟨ℓ, hℓ, hp⟩ := exists_prime_ne p
    have := Fact.mk hℓ
    obtain ⟨m, S, ζ, Ψ, F, u, -, -, -, -, hU⟩ := H ℓ hp
    have inj := (algebraMap ℚ ℚ_[ℓ]).injective
    refine ⟨Polynomial.monic_of_injective inj (hU ▸ Matrix.charpoly_monic _), ?_⟩
    rw [← Polynomial.natDegree_map_eq_of_injective inj, ← hU, Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin]
    exact rank_eq h₈ h₉ A S hg (cast_ne_zero k p hℓ hp)
  refine h₁ p g c (h0 A 𝓛) (fun n => h0 A (𝓛.tensorPow n ⊗ pull x 𝓛)) U Fact.out (h₇ k A 𝓛 hL).1 hU.1 hU.2 fun n hn => ?_
  obtain ⟨hLn, hn0⟩ := h₄ k A g n 𝓛 _ hg hL hn ⟨Iso.refl _⟩
  obtain ⟨hxi, hM, s, hs⟩ := h₅ k A x 𝓛 _ hL hLn
  obtain ⟨hyi, -, t, ht⟩ := h₅ k A y 𝓛 _ hL hLn
  obtain ⟨hLc, hc0⟩ := h₄ k A g (n + c) 𝓛 _ hg hL (by omega) ⟨Iso.refl _⟩
  obtain ⟨e'⟩ := ((h₁₀ _ 𝓛).1 n c).1
  refine ⟨hn0.symm.trans_le (h₆ k A _ _ _ s hLn.1 hxi hs ⟨Iso.refl _⟩ (h₇ k A _ hM).1),
    (h₆ k A _ _ _ t hM.1 hyi ht ⟨e' ≪≫ whiskerLeftIso _ e.symm ≪≫ (α_ _ _ _).symm⟩ (h₇ k A _ hLc).1).trans_eq hc0, fun ℓ hℓ hp => ?_⟩
  have := Fact.mk hℓ
  obtain ⟨m, S, ζ, Ψ, F, u, hζ, hΨ, hF, hu, hU⟩ := H ℓ hp
  have hk := cast_ne_zero k p hℓ hp
  have f₁ := h₃ k A ℓ m S ζ 𝓛 Ψ hk hζ hL.1 hΨ
  have f₂ := (h₃ k A ℓ m S ζ _ _ hk hζ hLn.1 (f₁.2.1 n _ ⟨Iso.refl _⟩)).1 _ _ _ hxi (f₁.2.2 x F hx hF) ⟨Iso.refl _⟩
  have s₁ := (h₂ k p A ℓ m S ζ _ _ hp hζ hL hΨ).2
  have s₂ := (h₂ k p A ℓ m S ζ _ _ hp hζ hM f₂).2
  rw [hu, det_add, hU, norm_mul, ← s₁, ← norm_mul, Polynomial.eval_natCast_map, eq_ratCast] at s₂
  apply Rat.cast_injective (α := ℝ)
  rw [← Padic.eq_padicNorm, ← Padic.eq_padicNorm]
  push_cast
  exact s₂

theorem frobenius_traces (h₁ : St_positivity) (h₂ : St_parallelogram) (h₃ : St_form) (h₄ : St_form_functor) (h₅ : St_form_size) (h₆ : St_adjoint_trace) (h₇ : St_power_roots)
    (h₈ : St_lift) (h₉ : St_coord_exists) (h₁₀ : St_count) (h₁₁ : St_tensor_pow) (h₁₂ : St_end_ring) : St_frobenius_traces := by
  intro k _ _ p _ _ A g Q 𝓛 ϖ P hg hQ hL hs hϖ he hP
  have D : ∀ (ℓ : ℕ) [Fact ℓ.Prime], ℓ ≠ p → ∃ (S : Coord ℓ (2 * g) A.Pt) (ζ : ℕ → k) (Ψ F : Matrix (Fin (2 * g)) (Fin (2 * g)) ℚ_[ℓ]), IsRootSystem ℓ ζ ∧ IsForm A S 𝓛 ζ Ψ ∧
      S.Induces S (· ≫ ϖ) F ∧ Ψ.det ≠ 0 ∧ Fᵀ * Ψ * F = Q • Ψ ∧ F.charpoly = P.map (Int.castRingHom _) := by
    intro ℓ _ hp
    have hk := cast_ne_zero k p (Fact.out : ℓ.Prime) hp
    obtain ⟨S, F, hF⟩ := exists_coord h₉ h₁₀ h₈ h₁₂ A ℓ hg hk ϖ hϖ
    obtain ⟨⟨ζ, hζ⟩, hf⟩ := h₃ k ℓ hk
    obtain ⟨Ψ, hΨ, -⟩ := (hf A _ S 𝓛 ζ hL.1 hζ).1
    have f₁ := h₄ k A ℓ _ S ζ 𝓛 Ψ hk hζ hL.1 hΨ
    have hi : Scheme.Modules.IsInvertible (pull ϖ 𝓛) := hL.1.pullback ϖ.left
    exact ⟨S, ζ, Ψ, F, hζ, hΨ, hF, (h₅ k p A ℓ _ S ζ _ _ hp hζ hL hΨ).1,
      (hf A _ S _ ζ hi hζ).1.unique (f₁.2.2 ϖ F hϖ hF) (f₁.2.1 Q _ he), (hP ℓ _ S F hk hF).1⟩
  obtain ⟨ℓ, hℓ, hp⟩ := exists_prime_ne p
  have := Fact.mk hℓ
  obtain ⟨S, ζ, Ψ, F, hζ, hΨ, hF, hdet, hQΨ, hch⟩ := D ℓ hp
  have hmon : P.Monic := Polynomial.monic_of_injective (Int.castRingHom ℚ_[ℓ]).injective_int (hch ▸ Matrix.charpoly_monic _)
  refine ⟨?_, fun j => ?_⟩
  · have h := congrArg Matrix.det hQΨ
    rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, ← Nat.cast_smul_eq_nsmul ℚ_[ℓ], Matrix.det_smul, Fintype.card_fin, mul_right_comm, mul_left_inj' hdet,
      Matrix.det_eq_sign_charpoly_coeff, hch, Polynomial.coeff_map, Fintype.card_fin, Even.neg_one_pow (even_two_mul g), _root_.one_mul, ← sq, eq_intCast] at h
    exact_mod_cast h
  · obtain ⟨⟨s, hs₁, hs₂⟩, -⟩ := h₇ ℚ_[ℓ] _ j F P hch
    have hcomm := h₁₂ k A.X A.X (isCommMonObj_of_isProper_of_geometricallyIntegral A.X)
    have hj := isMonHom_iter ϖ j
    have hid : IsMonHom (𝟙 A.X) := inferInstance
    have h1 : ∀ a : ℕ, Scales 𝓛 (𝟙 A.X ^ a) := fun a => ⟨_, (h₂ k A 𝓛 ϖ ϖ a 0 hL.1 hs).1⟩
    have h1' : Scales 𝓛 (𝟙 A.X) := pow_one (𝟙 A.X) ▸ h1 1
    have key : ∀ a b : ℤ, 0 ≤ 2 * g * (a ^ 2 + b ^ 2 * (Q : ℤ) ^ j) + 2 * a * b * s := by
      intro a b
      obtain ⟨U, hU⟩ := h₆ P Q j a b hmon hQ
      have hy := (hcomm.2.1 _ _ hid hid).2 a
      have hz := (hcomm.2.1 _ _ hj hj).2 b
      obtain ⟨a', ha⟩ := h1'.zpow h₁₁ hs h1 a
      obtain ⟨b', hb⟩ := (Scales.iter h₁₁ h1' ⟨Q, he⟩ j).zpow h₁₁ hs h1 b
      have h0 : 0 ≤ U.nextCoeff := by
        refine h₁ k p A 𝓛 _ _ _ U hL (hcomm.2.1 _ _ hy hz).1 ((h₂ k A 𝓛 _ _ a' b' hL.1 hs).2 hy hz ha hb) fun ℓ' _ hp' => ?_
        obtain ⟨S', ζ', Ψ', F', hζ', hΨ', hF', hdet', hQΨ', hch'⟩ := D ℓ' hp'
        obtain ⟨u, hu₁, hu₂, -⟩ := hU ℚ_[ℓ'] _ Ψ' F' hdet' hQΨ' hch'
        exact ⟨_, S', ζ', Ψ', _, u, hζ', hΨ', induces_comb (induces_iter hF' j) a b, hu₁, hu₂⟩
      obtain ⟨u, -, hu₂, hu₃⟩ := hU ℚ_[ℓ] _ Ψ F hdet hQΨ hch
      have h2 := Matrix.trace_eq_neg_charpoly_nextCoeff (-u)
      rw [hu₂, Polynomial.nextCoeff_map (algebraMap ℚ ℚ_[ℓ]).injective, Matrix.trace_neg, neg_inj, hu₃, hs₁, eq_ratCast] at h2
      have h3 : U.nextCoeff = ((2 * g * (a ^ 2 + b ^ 2 * (Q : ℤ) ^ j) + 2 * a * b * s : ℤ) : ℚ) := by
        apply Rat.cast_injective (α := ℚ_[ℓ])
        rw [← h2]
        push_cast
        ring
      rw [h3] at h0
      exact_mod_cast h0
    have h4 : (s : ℝ) ^ 2 ≤ (2 * g * √(Q : ℝ) ^ j) ^ 2 := by
      rw [mul_pow, ← pow_mul, mul_comm j, pow_mul, Real.sq_sqrt (Nat.cast_nonneg Q)]
      exact_mod_cast sq_le g _ s key
    rw [hs₂, Complex.norm_intCast]
    exact abs_le_of_sq_le_sq h4 (by positivity)

theorem weil_bound (h₁ : St_polarised) (h₂ : St_frobenius_traces) (h₃ : St_power_bound) (h₄ : St_power_roots) (h₅ : St_charpoly) (h₆ : St_frobenius_end)
    (h₇ : St_lift) (h₈ : St_coord_exists) (h₉ : St_count) (h₁₀ : St_base_hom) (h₁₁ : St_end_ring) : St_weil_bound := by
  intro k _ _ A₀ B pr π₀ π P hB h₀ hπ hP z hz
  obtain ⟨p, _⟩ := CharP.exists k
  have : Fact p.Prime := ⟨CharP.char_is_prime k p⟩
  have : CharP (AlgebraicClosure k) p := charP_of_injective_algebraMap (algebraMap k _).injective p
  obtain ⟨g, hg, -⟩ := dimension _ B
  have hm : IsMonHom π := ((h₁₀ _ _ _ _ _ _ _ pr pr hB hB).2.2 π₀ π hπ).1 h₀.1
  obtain ⟨r, 𝓛, hr, hL, hs, hpull⟩ := h₁ k A₀ B pr hB
  obtain ⟨φ, hφ₀, hφ₁, hφ⟩ := h₆ k A₀
  have e₁ : π₀ = φ 1 := (hφ 1).2.1 π₀ (by rwa [pow_one])
  have hlift : ∀ i, (endPower π i).left ≫ pr = pr ≫ (φ i).left := by
    intro i
    induction i with
    | zero => rw [hφ₀]; exact (Category.id_comp _).trans (Category.comp_id _).symm
    | succ i ih =>
      rw [hφ₁, ← e₁]
      change ((endPower π i).left ≫ π.left) ≫ pr = pr ≫ (φ i).left ≫ π₀.left
      rw [Category.assoc, hπ, ← Category.assoc, ih, Category.assoc]
  have hq : 0 < Nat.card k := Nat.card_pos
  have hQ : 0 < Nat.card k ^ r := pow_pos hq r
  obtain ⟨P', hmon, hdeg, hP'⟩ := h₅ _ p B g (endPower π r) hg (isMonHom_iter π r)
  obtain ⟨hc, hb⟩ := h₂ _ p B g _ 𝓛 _ P' hg hQ hL hs (isMonHom_iter π r) (hpull (φ r) _ (hφ r).1 (hlift r)) hP'
  obtain ⟨ℓ, hℓ, hp⟩ := exists_prime_ne p
  have := Fact.mk hℓ
  have hk := cast_ne_zero (AlgebraicClosure k) p hℓ hp
  obtain ⟨S, F, hF⟩ := exists_coord h₈ h₉ h₇ h₁₁ B ℓ hg hk π hm
  have hroot := (h₄ ℚ_[ℓ] _ r F P (hP ℓ _ S F hk hF).1).2 P' (hP' ℓ _ S _ hk (induces_iter hF r)).1 z hz
  have hmonC : (P'.map (algebraMap ℤ ℂ)).Monic := hmon.map _
  have hsp : (P'.map (algebraMap ℤ ℂ)).Splits := IsAlgClosed.splits _
  have hcard : (P'.aroots ℂ).card = 2 * g := by
    rw [Polynomial.aroots_def, ← hsp.natDegree_eq_card_roots, hmon.natDegree_map, hdeg]
  have hR : (0 : ℝ) < ((Nat.card k ^ r : ℕ) : ℝ) := by exact_mod_cast hQ
  have hprod : ‖(P'.aroots ℂ).prod‖ = √((Nat.card k ^ r : ℕ) : ℝ) ^ (P'.aroots ℂ).card := by
    have h1 := hsp.coeff_zero_eq_prod_roots_of_monic hmonC
    have h2 : ‖(P'.aroots ℂ).prod‖ = |((P'.coeff 0 : ℤ) : ℝ)| := by
      rw [← Complex.norm_intCast, ← eq_intCast (algebraMap ℤ ℂ), ← Polynomial.coeff_map, h1, norm_mul, norm_pow, norm_neg, norm_one, one_pow, _root_.one_mul, Polynomial.aroots_def]
    rw [h2, hcard, pow_mul, Real.sq_sqrt hR.le]
    apply (pow_left_inj₀ (abs_nonneg _) (by positivity) two_ne_zero).1
    rw [sq_abs, ← pow_mul, mul_comm g]
    exact_mod_cast hc
  have h5 := h₃ (P'.aroots ℂ) _ (2 * g) (Real.sqrt_pos.2 hR) hb hprod (z ^ r) (Polynomial.mem_aroots'.2 ⟨hmonC.ne_zero, hroot⟩)
  apply (pow_left_inj₀ (by positivity) (by positivity) hr.ne').1
  rw [← pow_mul, mul_comm, pow_mul, ← norm_pow, h5, Real.sq_sqrt hR.le, Nat.cast_pow]

end MainClauses.AbelianCuspForms
