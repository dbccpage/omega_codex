import Gln.Results.Clauses.Motives.Correspondences.AdicCoefficientSteps
import Gln.Reciprocity.AllWeights.Schemes.Bertini.ProjectiveSpace

set_option autoImplicit false

noncomputable section

open AlgebraicGeometry CategoryTheory Limits ReciprocityAllWeights.EtaleCohomologyOfVarieties
open UnitarySimilitudeShimura (Sp spectrumMap₂)

namespace MainClauses.ArithmeticGeometry.Chow.DiagonalIntersection

variable {ℓ : ℕ} [Fact ℓ.Prime] {κ : Type} [Field κ] {T T' S X Y : Scheme.{0}}

theorem pull_comp (f : T ⟶ X) (g : X ⟶ Y) (i : ℕ) (x : H ℓ Y i) : pull (f ≫ g) i x = pull f i (pull g i x) :=
  LinearMap.congr_fun (EtaleCohomologyTheory.W_pull_comp f g i) x

theorem pull_id (i : ℕ) (x : H ℓ X i) : pull (𝟙 X) i x = x := by
  rw [pull, EtaleCohomologyTheory.W_pull_id]; rfl

theorem pull_diag (K : St_cup ℓ) {d : ℕ} {t : H ℓ X (2 * d) →ₗ[ℚ_[ℓ]] ℚ_[ℓ]} (D : Dual d t) (ρ : T' ⟶ T) (a b : T ⟶ X) :
    pull ρ _ (D.diag a b) = D.diag (ρ ≫ a) (ρ ≫ b) := by
  simp only [Dual.diag, map_sum, map_smul, K.pull_cup, pull_comp]

def back {t : S ⟶ Sp κ} (π : T ⟶ S) {z : T ⟶ Sp κ} (h : π ≫ t = z) : Div t →+ Div z :=
  FreeAbelianGroup.map fun f => ⟨f.1, π ≫ f.2.1, by rw [Category.assoc, f.2.2, h]⟩

theorem cl_of (h : Hyper ℓ κ) {t : S ⟶ Sp κ} (n : ℕ) (f : S ⟶ Space κ n) (hf : f ≫ Space.π κ n = t) :
    h.cl (t := t) (FreeAbelianGroup.of ⟨n, f, hf⟩) = pull f 2 (h.h n) := FreeAbelianGroup.lift_apply_of _ _

theorem cl_back (h : Hyper ℓ κ) {t : S ⟶ Sp κ} (π : T ⟶ S) {z : T ⟶ Sp κ} (e : π ≫ t = z) (A : Div t) :
    h.cl (back π e A) = pull π 2 (h.cl A) := by
  have : h.cl.comp (back π e) = (pull π 2).toAddMonoidHom.comp h.cl := by
    refine FreeAbelianGroup.lift_ext _ _ fun f => ?_
    obtain ⟨n, f, hf⟩ := f
    have h₁ : back π e (FreeAbelianGroup.of ⟨n, f, hf⟩) = FreeAbelianGroup.of ⟨n, π ≫ f, by rw [Category.assoc, hf, e]⟩ :=
      FreeAbelianGroup.map_of_apply _
    rw [AddMonoidHom.comp_apply, AddMonoidHom.comp_apply, h₁, cl_of, cl_of, pull_comp]
    rfl
  exact DFunLike.congr_fun this A

theorem pull_point (K : St_cup ℓ) [IsAlgClosed κ] (x : Sp κ ⟶ X) {i : ℕ} (hi : 0 < i) (y : H ℓ X i) : pull x i y = 0 :=
  ((K.point κ).2.2 i hi).elim _ _

theorem eq_zero (K : St_cup ℓ) {d : ℕ} {t : H ℓ X (2 * d) →ₗ[ℚ_[ℓ]] ℚ_[ℓ]} {m r : ℕ} (h : 0 + m = 2 * d) (e : Module.Basis (Fin r) ℚ_[ℓ] (H ℓ X 0))
    (e' : Fin r → H ℓ X m) (he : ∀ p q, t (adicCupProduct _ h (e q) (e' p)) = if p = q then 1 else 0) (w : H ℓ X 0) (h' : 2 * d + 0 = 2 * d)
    (hw : ∀ y : H ℓ X (2 * d), t (adicCupProduct (2 * d) h' y w) = 0) : w = 0 := by
  obtain rfl : m = 2 * d := by omega
  refine e.ext_elem fun p => ?_
  have h₁ : t (adicCupProduct (2 * d) h w (e' p)) = 0 := by rw [K.comm h h', map_smul, hw, smul_zero]
  rw [← e.sum_repr w] at h₁
  simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, he, smul_eq_mul, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq, Finset.mem_univ, ite_true] at h₁
  rw [h₁, map_zero, Finsupp.zero_apply]

theorem eq_one {k V : Type} [Field k] [AddCommGroup V] [Module k V] {v : V} (hv : v ≠ 0) {c : k} (h : c • v = v) : c = 1 :=
  smul_left_injective k hv (h.trans (one_smul _ _).symm)

theorem top_term (K : St_cup ℓ) [IsAlgClosed κ] {d : ℕ} {t : H ℓ X (2 * d) →ₗ[ℚ_[ℓ]] ℚ_[ℓ]} (D : Dual d t) (f : X ⟶ Sp κ) (x : Sp κ ⟶ X)
    {i m r : ℕ} (hi : i = 2 * d) (h : i + m = 2 * d) (e : Module.Basis (Fin r) ℚ_[ℓ] (H ℓ X i)) (e' : Fin r → H ℓ X m)
    (he : ∀ p q, t (adicCupProduct _ h (e q) (e' p)) = if p = q then 1 else 0) :
    ∑ p, t (adicCupProduct _ h (e p) (pull (f ≫ x) m (e' p))) = 1 := by
  subst hi
  obtain rfl : m = 0 := by omega
  choose c hc using fun p => (K.point κ).2.1 (pull x 0 (e' p))
  have h₁ : (∑ p, t (adicCupProduct _ h (e p) (one ℓ X)) • e' p) - one ℓ X = 0 := by
    refine eq_zero K _ (D.e 0) (D.e' 0) (D.dual 0 (Nat.zero_le _)) _ h fun y => ?_
    have : t ∘ₗ (adicCupProduct (2 * d) h).flip ((∑ p, t (adicCupProduct _ h (e p) (one ℓ X)) • e' p) - one ℓ X) = 0 := by
      refine e.ext fun q => ?_
      simp only [LinearMap.comp_apply, LinearMap.flip_apply, map_sub, map_sum, map_smul, LinearMap.sub_apply, LinearMap.sum_apply, LinearMap.smul_apply, he,
        smul_eq_mul, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true, sub_self, LinearMap.zero_apply]
    have h₀ := LinearMap.congr_fun this y
    rwa [LinearMap.comp_apply, LinearMap.flip_apply, LinearMap.zero_apply] at h₀
  have h₂ := congrArg (pull x 0) (sub_eq_zero.1 h₁)
  simp only [map_sum, map_smul, hc, K.pull_one, smul_smul, ← Finset.sum_smul] at h₂
  refine Eq.trans (Finset.sum_congr rfl fun p _ => ?_) (eq_one (K.point κ).1 h₂)
  rw [pull_comp, hc, map_smul, K.pull_one, map_smul, map_smul, smul_eq_mul]
  exact mul_comm _ _

theorem diag_point (K : St_cup ℓ) [IsAlgClosed κ] {d : ℕ} {t : H ℓ X (2 * d) →ₗ[ℚ_[ℓ]] ℚ_[ℓ]} (D : Dual d t) (f : X ⟶ Sp κ) (x : Sp κ ⟶ X) :
    t (D.diag (𝟙 X) (f ≫ x)) = 1 := by
  rw [Dual.diag, Fin.sum_univ_castSucc, Finset.sum_eq_zero, zero_add, map_smul, map_sum]
  · have h₁ := top_term K D f x (Fin.val_last (2 * d)) _ (D.e _) (D.e' _) (D.dual _ (Nat.le_of_lt_succ (Fin.last (2 * d)).2))
    have h₂ : (-1 : ℚ_[ℓ]) ^ (Fin.last (2 * d)).1 = 1 := by rw [Fin.val_last, pow_mul, neg_one_sq, one_pow]
    simp only [pull_id]
    rw [h₂, one_smul]
    exact h₁
  · intro i _
    rw [Finset.sum_eq_zero, smul_zero]
    intro p _
    rw [pull_comp f x, pull_point K x (by have := i.2; simp only [Fin.val_castSucc]; omega), map_zero, map_zero]

theorem exists_point [IsAlgClosed κ] {d : ℕ} {z : S ⟶ Sp κ} (h : IsPrime d z) : ∃ s : Sp κ ⟶ S, s ≫ z = 𝟙 _ := by
  obtain ⟨_, ⟨n, e, _, rfl⟩, -⟩ := h
  have := Space.isProper κ n
  have : JacobsonSpace S := LocallyOfFiniteType.jacobsonSpace (e ≫ Space.π κ n)
  obtain ⟨y, -, hy⟩ := nonempty_inter_closedPoints (X := S) Set.univ_nonempty isClosed_univ.isLocallyClosed
  exact ⟨pointOfClosedPoint (e ≫ Space.π κ n) y hy, pointOfClosedPoint_comp _ _ _⟩

theorem secant_comp {n : ℕ} {f g : T ⟶ Space κ n} {k : T ⟶ Space κ (sq n)} (h : IsSecant f g k) (ρ : T' ⟶ T) : IsSecant (ρ ≫ f) (ρ ≫ g) (ρ ≫ k) := by
  refine ⟨by rw [Category.assoc, Category.assoc, h.1], by rw [Category.assoc, Category.assoc, h.2.1], fun L _ s a b ha hb => ?_⟩
  rw [← Category.assoc] at ha hb ⊢
  exact h.2.2 L _ a b ha hb

theorem exists_secant (maps : St_maps) {n : ℕ} [IsIntegral T] (f g : T ⟶ Space κ n) (h : g ≫ Space.π κ n = f ≫ Space.π κ n) (ne : f ≠ g) :
    ∃ (U : T.Opens) (k : U.toScheme ⟶ Space κ (sq n)), Nonempty U ∧ IsSecant (U.ι ≫ f) (U.ι ≫ g) k := by
  obtain ⟨U, k, hk, hU⟩ := ((maps κ).2.2.1 T n f g h).1
  refine ⟨U, k, ?_, hk⟩
  by_contra hn
  have := Space.isProper κ n
  refine ne (ext_of_fromSpecResidueField_eq f g (Space.π κ n) Set.univ dense_univ (fun y _ => ?_) h.symm)
  by_contra hy
  have := (hU (T.residueField y) (T.fromSpecResidueField y)).2 hy
  exact hn ⟨⟨_, this ⟨IsLocalRing.closedPoint _, rfl⟩⟩⟩

end MainClauses.ArithmeticGeometry.Chow.DiagonalIntersection
