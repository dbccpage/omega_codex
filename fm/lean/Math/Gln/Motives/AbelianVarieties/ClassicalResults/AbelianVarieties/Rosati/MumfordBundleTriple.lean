import Gln.Motives.AbelianVarieties.ClassicalResults.AbelianVarieties.Rosati.WeilPairingDefs
import Gln.Results.Clauses.AbelianVarieties.TateModules.Coordinates
import Gln.Results.Clauses.AbelianVarieties.TateModules.IsogenyOfPairs
import Gln.Results.Clauses.AbelianVarieties.WeilPairing.RiemannForm
import Gln.Results.Clauses.AbelianVarieties.WeilPairing.Pullback
import Gln.Results.Clauses.AbelianVarieties.WeilPairing.RiemannFormFunctoriality
import Gln.Results.Clauses.AbelianVarieties.WeilPairing.RiemannFormDeterminant
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.InvertibleSheafTensor.TensorMonoidal
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Schemes.InvertibleSheafTensor.ExistsInverseMonoidal

noncomputable section
namespace AbelianMotives.ClassicalResults₂.Rosati
open CategoryTheory MonoidalCategory AlgebraicGeometry MonObj Matrix MainClauses.AbelianCuspForms

namespace Triple

section coord
variable {ℓ n : ℕ} [Fact ℓ.Prime]

def block (ℓ n : ℕ) [Fact ℓ.Prime] (j : Fin 3) : Matrix (Fin n) (Fin (3 * n)) ℚ_[ℓ] :=
  Matrix.of fun i r => if finProdFinEquiv (j, i) = r then 1 else 0

theorem block_mulVec (j : Fin 3) (w : Fin (3 * n) → ℚ_[ℓ]) (i : Fin n) :
    (block ℓ n j *ᵥ w) i = w (finProdFinEquiv (j, i)) := by
  simp [block, mulVec, dotProduct]

theorem block_same (j : Fin 3) (u : Fin n → ℚ_[ℓ]) : block ℓ n j *ᵥ ((block ℓ n j)ᵀ *ᵥ u) = u := by
  ext i
  rw [block_mulVec]
  simp [block, mulVec, dotProduct]

theorem block_ne {j j' : Fin 3} (h : j' ≠ j) (u : Fin n → ℚ_[ℓ]) : block ℓ n j *ᵥ ((block ℓ n j')ᵀ *ᵥ u) = 0 := by
  ext i
  rw [block_mulVec]
  simp [block, mulVec, dotProduct, h]

theorem integral_iff (w : Fin (3 * n) → ℚ_[ℓ]) :
    Integral w ↔ Integral (block ℓ n 0 *ᵥ w) ∧ Integral (block ℓ n 1 *ᵥ w) ∧ Integral (block ℓ n 2 *ᵥ w) := by
  refine ⟨fun h => ⟨fun i => ?_, fun i => ?_, fun i => ?_⟩, fun ⟨h₀, h₁, h₂⟩ r => ?_⟩
  · rw [block_mulVec]; exact h _
  · rw [block_mulVec]; exact h _
  · rw [block_mulVec]; exact h _
  · obtain ⟨⟨j, i⟩, rfl⟩ := finProdFinEquiv.surjective r
    rw [← block_mulVec j w i]
    fin_cases j
    exacts [h₀ i, h₁ i, h₂ i]

theorem block_sum (a b c : Fin n → ℚ_[ℓ]) :
    block ℓ n 0 *ᵥ ((block ℓ n 0)ᵀ *ᵥ a + (block ℓ n 1)ᵀ *ᵥ b + (block ℓ n 2)ᵀ *ᵥ c) = a ∧
    block ℓ n 1 *ᵥ ((block ℓ n 0)ᵀ *ᵥ a + (block ℓ n 1)ᵀ *ᵥ b + (block ℓ n 2)ᵀ *ᵥ c) = b ∧
    block ℓ n 2 *ᵥ ((block ℓ n 0)ᵀ *ᵥ a + (block ℓ n 1)ᵀ *ᵥ b + (block ℓ n 2)ᵀ *ᵥ c) = c := by
  refine ⟨?_, ?_, ?_⟩
  · rw [mulVec_add, mulVec_add, block_same, block_ne (by decide), block_ne (by decide), add_zero, add_zero]
  · rw [mulVec_add, mulVec_add, block_same, block_ne (by decide), block_ne (by decide), zero_add, add_zero]
  · rw [mulVec_add, mulVec_add, block_same, block_ne (by decide), block_ne (by decide), zero_add, zero_add]

theorem pow_mono {M : Type} [Group M] {y : M} {ℓ m m' : ℕ} (h : y ^ ℓ ^ m = 1) (hm : m ≤ m') : y ^ ℓ ^ m' = 1 := by
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le hm
  rw [pow_add, pow_mul, h, one_pow]

theorem exists_coord {M M' : Type} [Group M] [Group M'] (e : M' ≃* M × M × M) (S : Coord ℓ n M) :
    ∃ T : Coord ℓ (3 * n) M', ∀ w, e (T.p (.ofAdd w)) =
      (S.p (.ofAdd (block ℓ n 0 *ᵥ w)), S.p (.ofAdd (block ℓ n 1 *ᵥ w)), S.p (.ofAdd (block ℓ n 2 *ᵥ w))) := by
  let p : Multiplicative (Fin (3 * n) → ℚ_[ℓ]) →* M' := MonoidHom.mk' (fun w => e.symm
      (S.p (.ofAdd (block ℓ n 0 *ᵥ w.toAdd)), S.p (.ofAdd (block ℓ n 1 *ᵥ w.toAdd)), S.p (.ofAdd (block ℓ n 2 *ᵥ w.toAdd))))
    fun x y => by
      rw [← map_mul]
      simp only [toAdd_mul, mulVec_add, ofAdd_add, map_mul S.p, Prod.mk_mul_mk]
  have hp : ∀ w, e (p (.ofAdd w)) =
      (S.p (.ofAdd (block ℓ n 0 *ᵥ w)), S.p (.ofAdd (block ℓ n 1 *ᵥ w)), S.p (.ofAdd (block ℓ n 2 *ᵥ w))) :=
    fun w => e.apply_symm_apply _
  refine ⟨⟨p, fun w => ?_, fun y => ⟨?_, ?_⟩⟩, hp⟩
  · rw [← e.map_eq_one_iff, hp, Prod.mk_eq_one, Prod.mk_eq_one, S.ker, S.ker, S.ker]
    exact (integral_iff w).symm
  · rintro ⟨w, rfl⟩
    obtain ⟨m₀, h₀⟩ := (S.range _).1 ⟨.ofAdd (block ℓ n 0 *ᵥ w.toAdd), rfl⟩
    obtain ⟨m₁, h₁⟩ := (S.range _).1 ⟨.ofAdd (block ℓ n 1 *ᵥ w.toAdd), rfl⟩
    obtain ⟨m₂, h₂⟩ := (S.range _).1 ⟨.ofAdd (block ℓ n 2 *ᵥ w.toAdd), rfl⟩
    refine ⟨m₀ + m₁ + m₂, ?_⟩
    rw [← e.map_eq_one_iff, map_pow, ← ofAdd_toAdd w, hp]
    exact Prod.ext (pow_mono h₀ (by omega)) (Prod.ext (pow_mono h₁ (by omega)) (pow_mono h₂ (by omega)))
  · rintro ⟨m, hm⟩
    have h : e y ^ ℓ ^ m = 1 := by rw [← map_pow, hm, map_one]
    obtain ⟨a, ha⟩ := (S.range (e y).1).2 ⟨m, congrArg Prod.fst h⟩
    obtain ⟨b, hb⟩ := (S.range (e y).2.1).2 ⟨m, congrArg (fun z : M × M × M => z.2.1) h⟩
    obtain ⟨c, hc⟩ := (S.range (e y).2.2).2 ⟨m, congrArg (fun z : M × M × M => z.2.2) h⟩
    obtain ⟨k₀, k₁, k₂⟩ := block_sum a.toAdd b.toAdd c.toAdd
    refine ⟨.ofAdd ((block ℓ n 0)ᵀ *ᵥ a.toAdd + (block ℓ n 1)ᵀ *ᵥ b.toAdd + (block ℓ n 2)ᵀ *ᵥ c.toAdd), e.injective ?_⟩
    rw [hp, k₀, k₁, k₂]
    exact Prod.ext ha (Prod.ext hb hc)

end coord

variable {k : Type} [Field k]

theorem exists_product (A B : AbelianVariety k) : ∃ (C : AbelianVariety k) (p : C.X ⟶ A.X) (q : C.X ⟶ B.X),
    IsMonHom p ∧ IsMonHom q ∧ Function.Bijective (fun t : C.Pt => ((t ≫ p, t ≫ q) : A.Pt × B.Pt)) := by
  obtain ⟨C, i, j, p, q, -, -, hp, hq, h₁, h₂, h₃, h₄, h₅⟩ := MainClauses.AbelianCuspForms.product k A B
  have key : ∀ t : C.Pt, t = ((t ≫ p) ≫ i) * ((t ≫ q) ≫ j) := fun t => by
    rw [Category.assoc, Category.assoc, ← MonObj.comp_mul, h₅, Category.comp_id]
  refine ⟨C, p, q, hp, hq, fun t t' h => ?_, fun ⟨y, z⟩ => ⟨(y ≫ i) * (z ≫ j), Prod.ext ?_ ?_⟩⟩
  · have e₁ : t ≫ p = t' ≫ p := congrArg Prod.fst h
    have e₂ : t ≫ q = t' ≫ q := congrArg Prod.snd h
    exact (key t).trans (by rw [e₁, e₂]; exact (key t').symm)
  · change ((y ≫ i) * (z ≫ j)) ≫ p = y
    rw [MonObj.mul_comp, Category.assoc, Category.assoc, h₁, h₄, Category.comp_id, MonObj.comp_one, _root_.mul_one]
  · change ((y ≫ i) * (z ≫ j)) ≫ q = z
    rw [MonObj.mul_comp, Category.assoc, Category.assoc, h₃, h₂, Category.comp_id, MonObj.comp_one, _root_.one_mul]

theorem spec_refl : spec ((RingEquiv.refl k : k ≃+* k) : k →+* k) = 𝟙 _ := Spec.map_id (CommRingCat.of k)

theorem isSemilinear {P A : AbelianVariety k} (u : P.X ⟶ A.X) [IsMonHom u] : IsSemilinear (RingEquiv.refl k) P A u.left where
  comm := (Over.w u).trans ((congrArg (P.X.hom ≫ ·) spec_refl).trans (Category.comp_id _)).symm
  mul T t s a b a' b' ha hb := by
    have hs : s = t := (Over.w a').symm.trans ((congrArg (· ≫ A.X.hom) ha).trans (Over.w (a ≫ u)))
    subst hs
    have e₁ : a' = a ≫ u := Over.OverMorphism.ext ha
    have e₂ : b' = b ≫ u := Over.OverMorphism.ext hb
    rw [e₁, e₂, ← MonObj.mul_comp, Over.comp_left]

def mumford {P A : AbelianVariety k} (u v : P.X ⟶ A.X) (𝓛 𝓜 : A.X.left.Modules) : P.X.left.Modules :=
  (Scheme.Modules.pullback (u * v).left).obj 𝓛 ⊗
    ((Scheme.Modules.pullback u.left).obj 𝓜 ⊗ (Scheme.Modules.pullback v.left).obj 𝓜)

theorem isInvertible_mumford {P A : AbelianVariety k} (u v : P.X ⟶ A.X) {𝓛 𝓜 : A.X.left.Modules}
    (h𝓛 : Scheme.Modules.IsInvertible 𝓛) (h𝓜 : Scheme.Modules.IsInvertible 𝓜) :
    Scheme.Modules.IsInvertible (mumford u v 𝓛 𝓜) :=
  (h𝓛.pullback _).tensor_monoidalV2 ((h𝓜.pullback _).tensor_monoidalV2 (h𝓜.pullback _))

variable [IsAlgClosed k] {P A : AbelianVariety k} {ℓ N n : ℕ} [Fact ℓ.Prime] {T : Coord ℓ N P.Pt} {S : Coord ℓ n A.Pt}
  {ζ : ℕ → k} {𝓛 𝓜 : A.X.left.Modules} {Ψ : Matrix (Fin n) (Fin n) ℚ_[ℓ]}

theorem form_pull (H : StFormPull) (u : P.X ⟶ A.X) [IsMonHom u] {U : Matrix (Fin n) (Fin N) ℚ_[ℓ]}
    (hζ : IsRootSystem ℓ ζ) (hU : T.Induces S (· ≫ u) U) (h : IsForm A S 𝓛 ζ Ψ) :
    IsForm P T ((Scheme.Modules.pullback u.left).obj 𝓛) ζ (Uᵀ * Ψ * U) := by
  have := H k (RingEquiv.refl k) P A u.left 𝓛 ℓ N n T S ζ Ψ U 1 (isSemilinear u) hζ norm_one.le
    (fun m d hd => (pow_one (ζ m)).symm.trans ((WeilPairingPoints.pow_eq_iff (hζ m).1 1 d).2 (by rwa [Nat.cast_one])))
    (fun a => (congrArg Over.Hom.left (hU a)).symm.trans
      ((congrArg (· ≫ (S.p (.ofAdd (U *ᵥ a))).left) spec_refl).trans (Category.id_comp _)).symm) h
  rwa [one_smul] at this

theorem form_neg (hℓ : (ℓ : k) ≠ 0) (hζ : IsRootSystem ℓ ζ) (h𝓛 : Scheme.Modules.IsInvertible 𝓛)
    (h𝓜 : Scheme.Modules.IsInvertible 𝓜) (e : Nonempty (𝓛 ⊗ 𝓜 ≅ 𝟙_ A.X.left.Modules)) (h : IsForm A S 𝓛 ζ Ψ) :
    IsForm A S 𝓜 ζ (-Ψ) := by
  obtain ⟨Ψ', h', -⟩ := ((form k ℓ hℓ).2 A n S 𝓜 ζ h𝓜 hζ).1
  have h₁ : IsForm A S (𝓛 ⊗ 𝓜) ζ (Ψ + Ψ') := WeilPairingPoints.form_add hℓ hζ h𝓛 h𝓜 h h' ⟨Iso.refl _⟩
  have h₂ : IsForm A S (𝓛 ⊗ 𝓜) ζ (0 • Ψ) := (form_functor pairing_pull form k A ℓ n S ζ 𝓛 Ψ hℓ hζ h𝓛 h).2.1 0 _ e
  have h₃ := ((form k ℓ hℓ).2 A n S _ ζ (h𝓛.tensor_monoidalV2 h𝓜) hζ).1.unique h₁ h₂
  rw [zero_nsmul] at h₃
  rwa [neg_eq_of_add_eq_zero_right h₃]

theorem form_mumford (H : StFormPull) (u v : P.X ⟶ A.X) [IsMonHom u] [IsMonHom v] {U V : Matrix (Fin n) (Fin N) ℚ_[ℓ]}
    (hℓ : (ℓ : k) ≠ 0) (hζ : IsRootSystem ℓ ζ) (hU : T.Induces S (· ≫ u) U) (hV : T.Induces S (· ≫ v) V)
    (h𝓛 : Scheme.Modules.IsInvertible 𝓛) (h𝓜 : Scheme.Modules.IsInvertible 𝓜) (h : IsForm A S 𝓛 ζ Ψ)
    (h' : IsForm A S 𝓜 ζ (-Ψ)) : IsForm P T (mumford u v 𝓛 𝓜) ζ (Uᵀ * Ψ * V + Vᵀ * Ψ * U) := by
  have := IsogenyOfPairs.isMonHom_mul u v
  have hW : T.Induces S (· ≫ (u * v)) (U + V) := fun w => by
    rw [add_mulVec, ofAdd_add, map_mul, hU, hV]
    exact (MonObj.comp_mul _ _ _).symm
  have e : Uᵀ * Ψ * V + Vᵀ * Ψ * U = (U + V)ᵀ * Ψ * (U + V) + (Uᵀ * -Ψ * U + Vᵀ * -Ψ * V) := by
    simp only [transpose_add, Matrix.add_mul, Matrix.mul_add, Matrix.mul_neg, Matrix.neg_mul]
    abel
  rw [e]
  exact WeilPairingPoints.form_add hℓ hζ (h𝓛.pullback _) ((h𝓜.pullback _).tensor_monoidalV2 (h𝓜.pullback _))
    (form_pull H (u * v) hζ hW h)
    (WeilPairingPoints.form_add hℓ hζ (h𝓜.pullback _) (h𝓜.pullback _) (form_pull H u hζ hU h') (form_pull H v hζ hV h') ⟨Iso.refl _⟩)
    ⟨Iso.refl _⟩

theorem translationFixesModule_iff_integral (hℓ : (ℓ : k) ≠ 0) (hζ : IsRootSystem ℓ ζ) (h𝓛 : Scheme.Modules.IsInvertible 𝓛) (h : IsForm A S 𝓛 ζ Ψ)
    (w : Fin n → ℚ_[ℓ]) : TranslationFixesModule A 𝓛 (S.p (.ofAdd w)) ↔ Integral (Ψ *ᵥ w) := by
  obtain ⟨m, hm⟩ := (S.range _).1 ⟨.ofAdd w, rfl⟩
  have := WeilPairingPoints.mem_kernel_iff hℓ hζ h𝓛 h m _ ((S.ker _).1 ((WeilPairingPoints.p_pow S w m).symm.trans hm))
  rw [inv_smul_smul₀ (WeilPairingPoints.ell_pow_ne m)] at this
  exact this

end Triple
open Triple

theorem triple (H : StFormPull) : StTriple := by
  intro k _ _ _ A x 𝓛 hx h𝓛
  obtain ⟨B, p₂, p₃, h₂, h₃, hB⟩ := exists_product A A
  obtain ⟨P, p₁, q, h₁, hq, hP⟩ := exists_product A B
  obtain ⟨𝓜, h𝓜, e𝓜⟩ := h𝓛.exists_tensor_inverse_monoidalV2
  have hbij : Function.Bijective (fun t : P.Pt => ((t ≫ p₁, t ≫ q ≫ p₂, t ≫ q ≫ p₃) : A.Pt × A.Pt × A.Pt)) := by
    have := (Function.bijective_id.prodMap hB).comp hP
    convert this using 2 with t
    exact Prod.ext rfl (Prod.ext (Category.assoc _ _ _).symm (Category.assoc _ _ _).symm)
  have i₁ := isInvertible_mumford (p₁ ≫ x) (q ≫ p₂) h𝓛 h𝓜
  have i₂ := isInvertible_mumford p₁ (q ≫ p₃) h𝓜 h𝓛
  refine ⟨P, p₁, q ≫ p₂, q ≫ p₃, mumford (p₁ ≫ x) (q ≫ p₂) 𝓛 𝓜 ⊗ mumford p₁ (q ≫ p₃) 𝓜 𝓛, h₁, inferInstance,
    inferInstance, hbij, i₁.tensor_monoidalV2 i₂, ?_⟩
  intro ℓ n _ S ζ Ψ F hζ h hF t a b c ha hb hc
  have hℓ : (ℓ : k) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : ℓ.Prime).ne_zero
  let f : P.Pt →* A.Pt × A.Pt × A.Pt := MonoidHom.mk' (fun t => (t ≫ p₁, t ≫ q ≫ p₂, t ≫ q ≫ p₃)) fun y z =>
    Prod.ext (MonObj.mul_comp _ _ _) (Prod.ext (MonObj.mul_comp _ _ _) (MonObj.mul_comp _ _ _))
  obtain ⟨T, hT⟩ := exists_coord (MulEquiv.ofBijective f hbij) S
  have e₀ : T.Induces S (· ≫ p₁) (block ℓ n 0) := fun w => (congrArg Prod.fst (hT w)).symm
  have e₁ : T.Induces S (· ≫ q ≫ p₂) (block ℓ n 1) := fun w => (congrArg (fun z : A.Pt × A.Pt × A.Pt => z.2.1) (hT w)).symm
  have e₂ : T.Induces S (· ≫ q ≫ p₃) (block ℓ n 2) := fun w => (congrArg (fun z : A.Pt × A.Pt × A.Pt => z.2.2) (hT w)).symm
  have e₃ : T.Induces S (· ≫ p₁ ≫ x) (F * block ℓ n 0) := fun w => by
    rw [← mulVec_mulVec, hF, e₀]
    exact Category.assoc _ _ _
  have h' := form_neg hℓ hζ h𝓛 h𝓜 e𝓜 h
  have hΦ := WeilPairingPoints.form_add hℓ hζ i₁ i₂ (form_mumford H _ _ hℓ hζ e₃ e₁ h𝓛 h𝓜 h h')
    (form_mumford H _ _ hℓ hζ e₀ e₂ h𝓜 h𝓛 h' (by rwa [neg_neg])) ⟨Iso.refl _⟩
  obtain ⟨w, k₀, k₁, k₂⟩ : ∃ w, block ℓ n 0 *ᵥ w = a ∧ block ℓ n 1 *ᵥ w = b ∧ block ℓ n 2 *ᵥ w = c := ⟨_, block_sum a b c⟩
  have ht : t = T.p (.ofAdd w) := hbij.1 (Prod.ext (ha.trans (k₀ ▸ e₀ w)) (Prod.ext (hb.trans (k₁ ▸ e₁ w)) (hc.trans (k₂ ▸ e₂ w))))
  have hv : ((F * block ℓ n 0)ᵀ * Ψ * block ℓ n 1 + (block ℓ n 1)ᵀ * Ψ * (F * block ℓ n 0) +
      ((block ℓ n 0)ᵀ * -Ψ * block ℓ n 2 + (block ℓ n 2)ᵀ * -Ψ * block ℓ n 0)) *ᵥ w =
      (block ℓ n 0)ᵀ *ᵥ ((Fᵀ * Ψ) *ᵥ b - Ψ *ᵥ c) + (block ℓ n 1)ᵀ *ᵥ ((Ψ * F) *ᵥ a) + (block ℓ n 2)ᵀ *ᵥ (-(Ψ *ᵥ a)) := by
    simp only [add_mulVec, transpose_mul, ← mulVec_mulVec, k₀, k₁, k₂, neg_mulVec, mulVec_neg, mulVec_sub]
    abel
  obtain ⟨l₀, l₁, l₂⟩ := block_sum ((Fᵀ * Ψ) *ᵥ b - Ψ *ᵥ c) ((Ψ * F) *ᵥ a) (-(Ψ *ᵥ a))
  have hn : Integral (-(Ψ *ᵥ a)) ↔ Integral (Ψ *ᵥ a) := forall_congr' fun i => by rw [Pi.neg_apply, norm_neg]
  refine (Iff.of_eq (congrArg (TranslationFixesModule P _) ht)).trans ((translationFixesModule_iff_integral hℓ hζ (i₁.tensor_monoidalV2 i₂) hΦ w).trans ?_)
  rw [hv, integral_iff, l₀, l₁, l₂, hn]
  exact ⟨fun ⟨y₀, y₁, y₂⟩ => ⟨y₂, y₁, y₀⟩, fun ⟨y₀, y₁, y₂⟩ => ⟨y₂, y₁, y₀⟩⟩

end AbelianMotives.ClassicalResults₂.Rosati
