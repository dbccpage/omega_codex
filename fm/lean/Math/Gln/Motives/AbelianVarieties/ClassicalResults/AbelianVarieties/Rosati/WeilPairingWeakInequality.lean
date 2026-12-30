import Gln.Motives.AbelianVarieties.ClassicalResults.AbelianVarieties.Rosati.WeilPairingDefs
import Gln.Motives.AbelianVarieties.ClassicalResults.AbelianVarieties.TateModule.HomologyAndWeil
import Gln.Results.Clauses.AbelianVarieties.Endomorphisms.LatticeCoordinates
import Gln.Results.Clauses.AbelianVarieties.Endomorphisms.GaloisDescent
import Gln.Results.Clauses.AbelianVarieties.GroupSchemes.TorsionPointsShort
import Gln.Results.Clauses.AbelianVarieties.GroupSchemes.BaseChange

noncomputable section
namespace AbelianMotives.ClassicalResults₂.Rosati
open CategoryTheory AlgebraicGeometry MonObj Matrix Polynomial MainClauses.AbelianCuspForms

namespace WeilPairingRosatiWeak

section algebra
variable {k V : Type} [Field k] [AddCommGroup V] [Module k V] {n : ℕ}

def mat (e : V ≃ₗ[k] Fin n → k) : Module.End k V ≃ₐ[k] Matrix (Fin n) (Fin n) k :=
  LinearMap.toMatrixAlgEquiv (Module.Basis.ofEquivFun e)

theorem mat_mulVec (e : V ≃ₗ[k] Fin n → k) (f : Module.End k V) (a : V) : mat e f *ᵥ e a = e (f a) :=
  LinearMap.toMatrix_mulVec_repr (Module.Basis.ofEquivFun e) (Module.Basis.ofEquivFun e) f a

theorem trace_mat (e : V ≃ₗ[k] Fin n → k) (f : Module.End k V) : (mat e f).trace = LinearMap.trace k V f :=
  (LinearMap.trace_eq_matrix_trace k (Module.Basis.ofEquivFun e) f).symm

theorem charpoly_mat [Module.Finite k V] (e : V ≃ₗ[k] Fin n → k) (f : Module.End k V) :
    (mat e f).charpoly = LinearMap.charpoly f :=
  LinearMap.charpoly_toMatrix f (Module.Basis.ofEquivFun e)

def form (e : V ≃ₗ[k] Fin n → k) (Ψ : Matrix (Fin n) (Fin n) k) : LinearMap.BilinForm k V :=
  (Matrix.toBilin' Ψ).comp e.toLinearMap e.toLinearMap

theorem form_apply (e : V ≃ₗ[k] Fin n → k) (Ψ : Matrix (Fin n) (Fin n) k) (a b : V) :
    form e Ψ a b = e a ⬝ᵥ Ψ *ᵥ e b :=
  Matrix.toBilin'_apply' Ψ (e a) (e b)

theorem form_isAlt [CharZero k] (e : V ≃ₗ[k] Fin n → k) {Ψ : Matrix (Fin n) (Fin n) k} (h : Ψᵀ = -Ψ) :
    (form e Ψ).IsAlt := by
  intro a
  have h1 : e a ⬝ᵥ Ψ *ᵥ e a = -(e a ⬝ᵥ Ψ *ᵥ e a) := by
    conv_lhs => rw [dotProduct_mulVec, ← mulVec_transpose, h, neg_mulVec, neg_dotProduct, dotProduct_comm]
  exact (form_apply e Ψ a a).trans (self_eq_neg.1 h1)

theorem form_nondegenerate (e : V ≃ₗ[k] Fin n → k) {Ψ : Matrix (Fin n) (Fin n) k} (h : Ψ.det ≠ 0) :
    (form e Ψ).Nondegenerate := by
  refine ⟨fun a ha => e.map_eq_zero_iff.1 (eq_zero_of_vecMul_eq_zero h (dotProduct_eq_zero _ fun w => ?_)),
    fun a ha => e.map_eq_zero_iff.1 (eq_zero_of_mulVec_eq_zero h (dotProduct_eq_zero _ fun w => ?_))⟩
  · obtain ⟨b, rfl⟩ := e.surjective w
    rw [← dotProduct_mulVec, ← form_apply]
    exact ha b
  · obtain ⟨b, rfl⟩ := e.surjective w
    rw [dotProduct_comm, ← form_apply]
    exact ha b

theorem form_adjoint (e : V ≃ₗ[k] Fin n → k) {Ψ : Matrix (Fin n) (Fin n) k} {f g : Module.End k V}
    (h : (mat e f)ᵀ * Ψ = Ψ * mat e g) (a b : V) : form e Ψ (f a) b = form e Ψ a (g b) := by
  rw [form_apply, form_apply, ← mat_mulVec, ← mat_mulVec, mulVec_mulVec, ← h, ← mulVec_mulVec,
    dotProduct_mulVec (e a), vecMul_transpose]

theorem adjoint_comm {ψ : LinearMap.BilinForm k V} (hψ : ψ.Nondegenerate) {r f g : Module.End k V} {c : k}
    (hr : Function.Surjective r) (hc : ∀ a b, ψ (r a) (r b) = c * ψ a b) (hg : ∀ a b, ψ (f a) b = ψ a (g b))
    (hf : ∀ a, f (r a) = r (f a)) (b : V) : g (r b) = r (g b) := by
  refine sub_eq_zero.1 (hψ.2 _ fun x => ?_)
  obtain ⟨a, rfl⟩ := hr x
  rw [map_sub, ← hg, hf, hc, hc, hg, sub_self]

theorem adjoint_of_nsmul [CharZero k] {m : ℕ} (hm : 0 < m) {Ψ F G : Matrix (Fin n) (Fin n) k}
    (h : m • (Fᵀ * Ψ) = Ψ * G) : Fᵀ * Ψ = Ψ * ((m : k)⁻¹ • G) := by
  rw [Matrix.mul_smul, ← h, ← Nat.cast_smul_eq_nsmul k, smul_smul, inv_mul_cancel₀ (Nat.cast_ne_zero.2 hm.ne'), one_smul]

theorem map_product [CharZero k] (m : ℕ) (P Q : Matrix (Fin n) (Fin n) ℤ) :
    ((m : ℚ)⁻¹ • ((P * Q).map Int.cast : Matrix (Fin n) (Fin n) ℚ)).map (algebraMap ℚ k) =
      (m : k)⁻¹ • (P.map (Int.cast : ℤ → k) * Q.map Int.cast) := by
  ext i j
  simp [Matrix.mul_apply]
end algebra

section coord
variable {ℓ n n' : ℕ} [Fact ℓ.Prime] {M : Type} [Group M]

theorem trace_eq (S : Coord ℓ n M) (T : Coord ℓ n' M) (u : M → M) {F : Matrix (Fin n) (Fin n) ℚ_[ℓ]}
    {G : Matrix (Fin n') (Fin n') ℚ_[ℓ]} (hF : S.Induces S u F) (hG : T.Induces T u G) : F.trace = G.trace := by
  obtain ⟨P, hP⟩ := TateLatticeCoordinates.exists_induces S T (MonoidHom.id M)
  obtain ⟨Q, hQ⟩ := TateLatticeCoordinates.exists_induces T S (MonoidHom.id M)
  have h1 : F = Q * (P * F) := TateLatticeCoordinates.unique S S u _ _ hF fun x => by
    rw [← mulVec_mulVec, hQ, ← mulVec_mulVec, hP, hF]; rfl
  have h2 : G = P * F * Q := TateLatticeCoordinates.unique T T u _ _ hG fun x => by
    rw [← mulVec_mulVec, ← mulVec_mulVec, hP, hF, hQ]; rfl
  rw [h2, trace_mul_comm, ← h1]

theorem induces_mul (S : Coord ℓ n M) {u v : M → M} {F G : Matrix (Fin n) (Fin n) ℚ_[ℓ]} (hF : S.Induces S u F)
    (hG : S.Induces S v G) : S.Induces S (fun y => v (u y)) (G * F) := fun x => by
  rw [← mulVec_mulVec, hG, hF]
end coord

section geometry
variable {K : Type} [Field K] [NumberField K] {A : AbelianVariety K} {B : AbelianVariety (AlgebraicClosure K)}
  {pr : B.X.left ⟶ A.X.left} {ℓ n n' : ℕ} [Fact ℓ.Prime]
  {ρ : Representation ℚ_[ℓ] (GaloisGroup K) (Fin n → ℚ_[ℓ])} {S : TateModule A ρ} {T : Coord ℓ n' B.Pt}
  {e : (Fin n → ℚ_[ℓ]) ≃ₗ[ℚ_[ℓ]] Fin n' → ℚ_[ℓ]}

theorem induces_iff (hB : IsBaseChange (algebraMap _ _) A.X B.X pr) (h : Matches pr S T e) {φ : A.X ⟶ A.X}
    {x : B.X ⟶ B.X} (hx : x.left ≫ pr = pr ≫ φ.left) (f : Module.End ℚ_[ℓ] (Fin n → ℚ_[ℓ])) :
    S.Induces S φ f ↔ T.Induces T (· ≫ x) (mat e f) := by
  have key : ∀ a, (T.p (.ofAdd (e a)) ≫ x).left ≫ pr = (S.point a ≫ φ).left := fun a => by
    rw [Over.comp_left, Over.comp_left, Category.assoc, hx, ← Category.assoc]
    exact congrArg (· ≫ φ.left) (h a)
  constructor
  · intro hf y
    obtain ⟨a, rfl⟩ := e.surjective y
    refine hB.hom_ext ?_
    rw [mat_mulVec]
    exact (h (f a)).trans ((congrArg (·.left) (hf a)).symm.trans (key a).symm)
  · intro hf a
    have h1 := hf (e a)
    rw [mat_mulVec] at h1
    exact Over.OverMorphism.ext ((key a).symm.trans ((congrArg (·.left ≫ pr) h1).symm.trans (h (f a))))

theorem induced_comm (hB : IsBaseChange (algebraMap _ _) A.X B.X pr) (h : Matches pr S T e) {φ : A.X ⟶ A.X}
    {f : Module.End ℚ_[ℓ] (Fin n → ℚ_[ℓ])} (hf : S.Induces S φ f) (σ : GaloisGroup K) (a : Fin n → ℚ_[ℓ]) :
    f (ρ σ a) = ρ σ (f a) := by
  have h1 : mat e (f * ρ σ) = mat e (ρ σ * f) := InducedTateMatrix.matrix_unique (TateLatticeCoordinates.add T) T.ker _ _ fun y => by
    obtain ⟨b, rfl⟩ := e.surjective y
    rw [mat_mulVec, mat_mulVec]
    have h2 : S.point (f (ρ σ b)) = S.point (ρ σ (f b)) := by
      rw [← hf, S.galois, S.galois, ← hf, Category.assoc]
    exact congrArg Additive.ofMul (hB.hom_ext ((h _).trans ((congrArg (·.left) h2).trans (h _).symm)))
  exact LinearMap.congr_fun ((mat e).injective h1) a

theorem surjective_rep (σ : GaloisGroup K) : Function.Surjective (ρ σ) := fun a =>
  ⟨ρ σ⁻¹ a, by rw [← Module.End.mul_apply, ← map_mul, mul_inv_cancel, map_one, Module.End.one_apply]⟩

theorem descend (hB : IsBaseChange (algebraMap _ _) A.X B.X pr) (h : Matches pr S T e) {x : B.X ⟶ B.X}
    (hx : IsMonHom x) {g : Module.End ℚ_[ℓ] (Fin n → ℚ_[ℓ])} (hg : T.Induces T (· ≫ x) (mat e g))
    (hc : ∀ σ a, g (ρ σ a) = ρ σ (g a)) : ∃ φ : A.X ⟶ A.X, IsMonHom φ ∧ x.left ≫ pr = pr ≫ φ.left := by
  refine descend_hom K A A B B pr pr hB hB x hx fun σ s hs hs' => ?_
  obtain ⟨-, c, hc₁, hc₂⟩ := conjugate K (AlgebraicClosure K) A B pr hB
  obtain ⟨x', -, hx'⟩ := (hc₂ A B pr hB σ s hs hs' x hx).exists
  rw [← (hc₁ σ s).2 ⟨hs, hs'⟩] at hx'
  let q : (Fin n → ℚ_[ℓ]) → (Spec (.of (AlgebraicClosure K)) ⟶ B.X.left) := fun a => (T.p (.ofAdd (e a))).left
  have hq : ∀ a, q a ≫ B.X.hom = 𝟙 _ := fun a => (Over.w (T.p (.ofAdd (e a)))).trans (Spec.map_id _)
  have hσ : ∀ a, q (ρ σ a) ≫ pr = spec (σ : AlgebraicClosure K →+* AlgebraicClosure K) ≫ q a ≫ pr := fun a =>
    (h _).trans ((congrArg (·.left) (S.galois σ a)).trans (congrArg (spec _ ≫ ·) (h a).symm))
  have hqx : ∀ a, q a ≫ x.left = q (g a) := fun a => by
    have h1 := hg (e a)
    rw [mat_mulVec] at h1
    exact (congrArg (·.left) h1).symm
  have hqs : ∀ a, q (ρ σ a) ≫ s = spec (σ : AlgebraicClosure K →+* AlgebraicClosure K) ≫ q a := fun a =>
    hB.isPullback.hom_ext (by rw [Category.assoc, hs, hσ, Category.assoc])
      (by rw [Category.assoc, hs', ← Category.assoc, hq, Category.assoc, hq, Category.id_comp, Category.comp_id])
  have hxx : x' = x := torsion_dense _ B ℓ x' x Fact.out (Nat.cast_ne_zero.2 (Fact.out : ℓ.Prime).ne_zero) fun y hy => by
    obtain ⟨z, rfl⟩ := (T.range y).2 hy
    obtain ⟨b, hb⟩ := e.surjective z.toAdd
    obtain ⟨a, rfl⟩ := surjective_rep (ρ := ρ) σ b
    obtain rfl : z = .ofAdd (e (ρ σ a)) := congrArg Multiplicative.ofAdd hb.symm
    refine hB.hom_ext ?_
    change (q (ρ σ a) ≫ x'.left) ≫ pr = (q (ρ σ a) ≫ x.left) ≫ pr
    rw [hqx, hc, hσ, ← hqx, Category.assoc, Category.assoc, ← Category.assoc (spec _), ← hqs, Category.assoc,
      ← Category.assoc s, ← hx', Category.assoc, hs]
  rw [← Category.assoc, ← hx', hxx, Category.assoc, hs]
end geometry

end WeilPairingRosatiWeak
open WeilPairingRosatiWeak

theorem weak : StPolarised → StFormSize → StAdjoint → StPositive → StWeak := by
  intro polarization_condition hsize hadj hpos K _ _ A₀ ℓ _ n ρ S₀
  let A := Bridge.toCol A₀
  let S : TateModule A ρ := Bridge.tateToCol S₀
  obtain ⟨B, pr, hB, -⟩ := base_change.1 K (AlgebraicClosure K) (algebraMap K _) A.X
  obtain ⟨𝓛, h𝓛, H⟩ := polarization_condition K A B pr hB
  obtain ⟨n', T, e, ζ, Ψ, hm, hζ, hΨ, hskew, hgal⟩ := H ℓ n ρ S
  have hnd := form_nondegenerate e (hsize _ B ℓ n' T ζ 𝓛 Ψ hζ h𝓛 hΨ).1
  have hχ : ∀ σ a b, form e Ψ (ρ σ a) (ρ σ b) = Weights.Statement.χ ℓ σ * form e Ψ a b := fun σ a b => by
    rw [form_apply, form_apply]
    exact hgal σ a b
  refine ⟨form e Ψ, form_isAlt e hskew, hnd, hχ, fun φ f hφ hf₀ => ?_⟩
  have hf : S.Induces S φ f := hf₀
  obtain ⟨x, hx⟩ := hB.exists_up B.X (pr ≫ φ.left) (by rw [Category.assoc, Over.w, hB.isPullback.w])
  have hxm : IsMonHom x := hB.isMonHom hB φ x hx
  obtain ⟨x', m, hxm', hm0, hx'⟩ := hadj _ B x 𝓛 hxm h𝓛
  obtain ⟨G, hG⟩ := TateLatticeCoordinates.exists_induces T T (MonoidHom.mk' (fun y : B.Pt => y ≫ x') fun _ _ => MonObj.mul_comp _ _ _)
  obtain ⟨g, rfl⟩ := (mat e).surjective G
  have hG' : T.Induces T (· ≫ x') (mat e g) := hG
  have hF := (induces_iff hB hm hx f).1 hf
  have hmne : (m : ℚ_[ℓ]) ≠ 0 := Nat.cast_ne_zero.2 hm0.ne'
  have hfg : ∀ a b, form e Ψ (f a) b = form e Ψ a (((m : ℚ_[ℓ])⁻¹ • g) b) := form_adjoint e (by
    rw [map_smul]
    exact adjoint_of_nsmul hm0 (hx' ℓ n' T ζ Ψ _ _ hζ hΨ hF hG'))
  have hmg : m • ((m : ℚ_[ℓ])⁻¹ • g) = g := by
    rw [← Nat.cast_smul_eq_nsmul ℚ_[ℓ], smul_smul, mul_inv_cancel₀ hmne, one_smul]
  obtain ⟨φ', hφ', hdown⟩ := descend hB hm hxm' hG' fun σ a => by
    have h1 := adjoint_comm hnd (surjective_rep σ) (hχ σ) hfg (induced_comm hB hm hf σ) a
    rw [LinearMap.smul_apply, LinearMap.smul_apply, map_smul] at h1
    exact smul_right_injective _ (inv_ne_zero hmne) h1
  obtain ⟨d, r, -, hr⟩ := homology_and_weil_holds.homology K A
  let N : Matrix (Fin (2 * d)) (Fin (2 * d)) ℚ := (m : ℚ)⁻¹ • (r φ' * r φ).map Int.cast
  have key : ∀ (p : ℕ) [Fact p.Prime], ∃ (n : ℕ) (T : Coord p n B.Pt) (ζ : ℕ → AlgebraicClosure K)
      (Ψ F G : Matrix (Fin n) (Fin n) ℚ_[p]) (e : (Fin (2 * d) → ℚ_[p]) ≃ₗ[ℚ_[p]] Fin n → ℚ_[p]), IsRootSystem p ζ ∧
      IsForm B T 𝓛 ζ Ψ ∧ T.Induces T (· ≫ x) F ∧ T.Induces T (· ≫ x') G ∧
      (m : ℚ_[p])⁻¹ • (G * F) = mat e (N.map (algebraMap ℚ ℚ_[p])).toLin' := fun p _ => by
    obtain ⟨ρ₁, S₁, -, hS₁⟩ := hr p
    obtain ⟨n₁, T₁, e₁, ζ₁, Ψ₁, hm₁, hζ₁, hΨ₁, -, -⟩ := H p _ ρ₁ S₁
    refine ⟨n₁, T₁, ζ₁, Ψ₁, _, _, e₁, hζ₁, hΨ₁, (induces_iff hB hm₁ hx _).1 (hS₁ φ hφ),
      (induces_iff hB hm₁ hdown _).1 (hS₁ φ' hφ'), ?_⟩
    rw [map_product, map_smul, map_smul, toLin'_mul, ← map_mul]
    rfl
  have h0 : 0 ≤ (-N).charpoly.nextCoeff := hpos _ B 𝓛 x _ h𝓛 hxm fun p _ => by
    obtain ⟨n₁, T₁, ζ₁, Ψ₁, F₁, G₁, e₁, hζ₁, hΨ₁, hF₁, hG₁, hN⟩ := key p
    refine ⟨n₁, T₁, ζ₁, Ψ₁, F₁, (m : ℚ_[p])⁻¹ • (G₁ * F₁), hζ₁, hΨ₁, hF₁, ?_, ?_⟩
    · rw [adjoint_of_nsmul hm0 (hx' p n₁ T₁ ζ₁ Ψ₁ F₁ G₁ hζ₁ hΨ₁ hF₁ hG₁), Matrix.mul_assoc, Matrix.smul_mul]
    · rw [hN, ← map_neg, charpoly_mat, ← map_neg, charpoly_toLin', ← charpoly_map]
      congr 1
  refine ⟨φ', (m : ℚ_[ℓ])⁻¹ • g, m, N.trace, hφ', hm0.ne', ?_, hfg, ?_, ?_⟩
  · rw [hmg]
    exact (induces_iff hB hm hdown g).2 hG'
  · have h1 := trace_eq_neg_charpoly_nextCoeff (-N)
    rw [trace_neg, neg_inj] at h1
    rwa [h1]
  · obtain ⟨n₁, T₁, ζ₁, Ψ₁, F₁, G₁, e₁, -, -, hF₁, hG₁, hN⟩ := key ℓ
    have h1 := trace_eq T T₁ _ (induces_mul T hF hG') (induces_mul T₁ hF₁ hG₁)
    rw [← trace_mat e, map_mul, map_smul, trace_mul_comm, Matrix.smul_mul, trace_smul, h1, ← trace_smul, hN, trace_mat,
      Matrix.trace_toLin'_eq, ← AddMonoidHom.map_trace]
    rfl

end AbelianMotives.ClassicalResults₂.Rosati
