import Gln.Reciprocity.FontaineMazur.Traces.Model

noncomputable section

open Real CatZeroCone EuclideanCone
open scoped NNReal RealInnerProductSpace

namespace FontaineMazurTheory.Traces.Points

variable (P : Points) {Ω A B C D : Type} [Finite Ω] [Nonempty Ω] [Finite A] [Nonempty A] [Finite B]
  [Nonempty B] [Finite C] [Nonempty C] [Finite D] [Nonempty D]

attribute [simp] inner_relabel inner_sum relabel_whole

section Relabel

variable (e : A ≃ B) (x y : P.Point A)

@[simp] theorem dist_relabel : dist (P.relabel e x) (P.relabel e y) = dist x y :=
  (P.isConeEmbedding_relabel e).isometry.dist_eq x y

@[simp] theorem norm_relabel : ‖P.relabel e x‖ = ‖x‖ := (P.isConeEmbedding_relabel e).norm_map x

@[simp] theorem relabel_zero : P.relabel e 0 = 0 := (P.isConeEmbedding_relabel e).map_zero

theorem relabel_coneAdd : P.relabel e (x ∔ y) = P.relabel e x ∔ P.relabel e y :=
  (P.isConeEmbedding_relabel e).map_coneAdd x y

theorem relabel_injective : Function.Injective (P.relabel e) :=
  (P.isConeEmbedding_relabel e).isometry.injective

@[simp] theorem relabel_refl : P.relabel (.refl A) x = x :=
  P.relabel_injective (.refl A) (P.relabel_relabel ..)

@[simp] theorem relabel_one : P.relabel (1 : Equiv.Perm A) x = x := P.relabel_refl x

theorem relabel_mul (g h : Equiv.Perm A) (x) : P.relabel (g * h) x = P.relabel g (P.relabel h x) :=
  (P.relabel_relabel h g x).symm

@[simp] theorem relabel_symm_relabel : P.relabel e.symm (P.relabel e x) = x := by
  simp [relabel_relabel]

@[simp] theorem relabel_relabel_symm (x) : P.relabel e (P.relabel e.symm x) = x := by
  simp [relabel_relabel]

theorem relabel_surjective : Function.Surjective (P.relabel e) :=
  fun x => ⟨_, P.relabel_relabel_symm e x⟩

@[simp] theorem relabel_neg : P.relabel e (P.neg A) = P.neg B := by
  refine (Splits.eq_of_isOpposite (P.isOpposite B) (P.splits _) ?_).symm
  simpa using (P.isConeEmbedding_relabel e).isOpposite (P.isOpposite A)

end Relabel

section Sum

variable (x y : P.Point A) (x' y' : P.Point B)

theorem norm_sum_sq : ‖P.sum x x'‖ ^ 2 = ‖x‖ ^ 2 + ‖x'‖ ^ 2 := by
  simp only [← EuclideanCone.inner_self, inner_sum]

theorem dist_sum_sq : dist (P.sum x x') (P.sum y y') ^ 2 = dist x y ^ 2 + dist x' y' ^ 2 := by
  simp only [dist_sq_eq, norm_sum_sq, inner_sum]
  ring

theorem dist_sum_le : dist (P.sum x x') (P.sum y y') ≤ dist x y + dist x' y' := by
  refine le_of_sq_le_sq ?_ (by positivity)
  nlinarith [P.dist_sum_sq x y x' y', @dist_nonneg _ _ x y, @dist_nonneg _ _ x' y']

@[simp] theorem dist_sum_left : dist (P.sum x x') (P.sum y x') = dist x y :=
  (sq_eq_sq₀ dist_nonneg dist_nonneg).1 (by simp [dist_sum_sq])

@[simp] theorem dist_sum_right : dist (P.sum x x') (P.sum x y') = dist x' y' :=
  (sq_eq_sq₀ dist_nonneg dist_nonneg).1 (by simp [dist_sum_sq])

@[simp] theorem sum_zero : P.sum (0 : P.Point A) (0 : P.Point B) = 0 := by
  simpa using P.norm_sum_sq (0 : P.Point A) (0 : P.Point B)

@[simp] theorem norm_sum_zero : ‖P.sum x (0 : P.Point B)‖ = ‖x‖ := by
  rw [EuclideanCone.norm_def, ← P.sum_zero, dist_sum_left, EuclideanCone.norm_def]

@[simp] theorem norm_zero_sum : ‖P.sum (0 : P.Point A) x'‖ = ‖x'‖ := by
  rw [EuclideanCone.norm_def, ← P.sum_zero, dist_sum_right, EuclideanCone.norm_def]

theorem norm_sum_le : ‖P.sum x x'‖ ≤ ‖x‖ + ‖x'‖ := by
  simpa [EuclideanCone.norm_def] using P.dist_sum_le x 0 x' 0

theorem sum_coneAdd_sum : P.sum x x' ∔ P.sum y y' = P.sum (x ∔ y) (x' ∔ y') := by
  refine (eq_coneAdd_of_norm_sq_add_le_inner ?_).symm
  simp only [norm_sum_sq, inner_sum]
  linarith [norm_coneAdd_sq x y, norm_coneAdd_sq x' y', norm_coneAdd_sq_eq_inner_add_inner x y,
    norm_coneAdd_sq_eq_inner_add_inner x' y']

variable {P x y x' y'} in
theorem isOpposite_sum (h : IsOpposite x y) (h' : IsOpposite x' y') :
    IsOpposite (P.sum x x') (P.sum y y') := by
  rw [IsOpposite] at *
  rw [sum_coneAdd_sum, h, h', sum_zero]

variable (A B) in
theorem sum_neg : P.sum (P.neg A) (P.neg B) = P.neg (A × B) :=
  (Splits.eq_of_isOpposite (P.isOpposite _) (P.splits _)
    (P.sum_whole A B ▸ isOpposite_sum (P.isOpposite A) (P.isOpposite B))).symm

theorem relabel_prodAssoc_symm (x y z) :
    P.relabel (Equiv.prodAssoc A B C).symm (P.sum x (P.sum y z)) = P.sum (P.sum x y) z := by
  rw [← relabel_prodAssoc, relabel_symm_relabel]

theorem relabel_prodProdProdComm (x y z w) :
    P.relabel (Equiv.prodProdProdComm A B C D) (P.sum (P.sum x y) (P.sum z w)) =
      P.sum (P.sum x z) (P.sum y w) := by
  have : Equiv.prodProdProdComm A B C D = (Equiv.prodAssoc ..).trans
      (((Equiv.refl A).prodCongr ((Equiv.prodAssoc ..).symm.trans
        (((Equiv.prodComm B C).prodCongr (.refl D)).trans (.prodAssoc ..)))).trans
        (Equiv.prodAssoc ..).symm) := rfl
  simp only [this, ← relabel_relabel, relabel_prodAssoc, relabel_prodCongr, relabel_prodAssoc_symm,
    relabel_prodComm, relabel_refl]

end Sum

def mass (x : P.Point Ω) : ℝ := ⟪x, P.whole Ω⟫

variable (x y : P.Point Ω) (a : ℝ≥0)

@[simp] theorem inner_whole : ⟪x, P.whole Ω⟫ = P.mass x := rfl

@[simp] theorem whole_inner : ⟪P.whole Ω, x⟫ = P.mass x := EuclideanCone.inner_comm ..

@[simp] theorem inner_neg : ⟪x, P.neg Ω⟫ = -P.mass x := (P.splits x).inner_eq_neg

@[simp] theorem neg_inner : ⟪P.neg Ω, x⟫ = -P.mass x := by rw [EuclideanCone.inner_comm, inner_neg]

@[simp] theorem mass_zero : P.mass (0 : P.Point Ω) = 0 := EuclideanCone.inner_zero_left _

@[simp] theorem mass_whole : P.mass (P.whole Ω) = log (Nat.card Ω) := by
  rw [mass, EuclideanCone.inner_self, norm_whole_sq]

@[simp] theorem mass_neg : P.mass (P.neg Ω) = -log (Nat.card Ω) := by
  rw [mass, neg_inner, mass_whole]

theorem norm_neg_sq : ‖P.neg Ω‖ ^ 2 = log (Nat.card Ω) := by
  rw [(P.isOpposite Ω).norm_eq, norm_whole_sq]

@[simp] theorem mass_smul : P.mass (a • x) = a * P.mass x := CatZeroCone.inner_smul_left ..

@[simp] theorem mass_coneAdd : P.mass (x ∔ y) = P.mass x + P.mass y := by
  simpa using Splits.inner_left_coneAdd (P.isOpposite Ω) (P.splits x) (P.splits y)

@[simp] theorem mass_relabel (e : Ω ≃ A) (x) : P.mass (P.relabel e x) = P.mass x := by
  rw [mass, ← P.relabel_whole e, inner_relabel, mass]

@[simp] theorem mass_sum (x : P.Point A) (y : P.Point B) :
    P.mass (P.sum x y) = P.mass x + P.mass y := by
  rw [mass, ← sum_whole, inner_sum, mass, mass]

theorem abs_mass_sub_le : |P.mass x - P.mass y| ≤ ‖P.whole Ω‖ * dist x y := by
  refine abs_sub_le_iff.2 ⟨?_, ?_⟩
  · simpa only [whole_inner] using inner_sub_inner_le (P.whole Ω) x y
  · simpa only [whole_inner, dist_comm] using inner_sub_inner_le (P.whole Ω) y x

theorem mass_sq_le : P.mass x ^ 2 ≤ log (Nat.card Ω) * ‖x‖ ^ 2 := by
  rw [← P.norm_whole_sq, ← mul_pow, ← sq_abs]
  gcongr
  simpa [EuclideanCone.norm_def] using P.abs_mass_sub_le x 0

@[simp] theorem inner_coneAdd_smul_whole : ⟪y, x ∔ a • P.whole Ω⟫ = ⟪y, x⟫ + a * P.mass y := by
  rw [inner_coneAdd_rotate (by simp [CatZeroCone.inner_smul_left, mul_add]),
    EuclideanCone.inner_smul_right, inner_whole]

@[simp] theorem inner_coneAdd_smul_neg : ⟪y, x ∔ a • P.neg Ω⟫ = ⟪y, x⟫ - a * P.mass y := by
  rw [inner_coneAdd_rotate (by simp [CatZeroCone.inner_smul_left]; ring),
    EuclideanCone.inner_smul_right, inner_neg]
  ring

@[simp] theorem inner_coneAdd_whole : ⟪y, x ∔ P.whole Ω⟫ = ⟪y, x⟫ + P.mass y := by
  simpa using P.inner_coneAdd_smul_whole x y 1

@[simp] theorem inner_coneAdd_neg : ⟪y, x ∔ P.neg Ω⟫ = ⟪y, x⟫ - P.mass y := by
  simpa using P.inner_coneAdd_smul_neg x y 1

@[simp] theorem coneAdd_whole_inner : ⟪x ∔ P.whole Ω, y⟫ = ⟪x, y⟫ + P.mass y := by
  rw [EuclideanCone.inner_comm, inner_coneAdd_whole, EuclideanCone.inner_comm]

@[simp] theorem coneAdd_neg_inner : ⟪x ∔ P.neg Ω, y⟫ = ⟪x, y⟫ - P.mass y := by
  rw [EuclideanCone.inner_comm, inner_coneAdd_neg, EuclideanCone.inner_comm]

@[simp] theorem coneAdd_whole_neg : x ∔ P.whole Ω ∔ P.neg Ω = x :=
  Splits.coneAdd_coneAdd_eq_self (P.isOpposite Ω) (P.splits x)

@[simp] theorem coneAdd_neg_whole : x ∔ P.neg Ω ∔ P.whole Ω = x :=
  Splits.coneAdd_coneAdd_eq_self (P.isOpposite Ω).symm (P.splits x).symm

@[simp] theorem whole_coneAdd_neg : P.whole Ω ∔ P.neg Ω = 0 := P.isOpposite Ω

@[simp] theorem neg_coneAdd_whole : P.neg Ω ∔ P.whole Ω = 0 := (P.isOpposite Ω).symm

theorem coneAdd_whole_assoc : x ∔ y ∔ P.whole Ω = x ∔ (y ∔ P.whole Ω) :=
  Splits.coneAdd_assoc (P.isOpposite Ω) (P.splits x) (P.splits y)

theorem coneAdd_neg_assoc : x ∔ y ∔ P.neg Ω = x ∔ (y ∔ P.neg Ω) :=
  Splits.coneAdd_assoc (P.isOpposite Ω).symm (P.splits x).symm (P.splits y).symm

@[simp] theorem dist_coneAdd_whole : dist (x ∔ P.whole Ω) (y ∔ P.whole Ω) = dist x y :=
  Splits.dist_coneAdd (P.isOpposite Ω) (P.splits x) (P.splits y)

@[simp] theorem dist_coneAdd_neg : dist (x ∔ P.neg Ω) (y ∔ P.neg Ω) = dist x y :=
  Splits.dist_coneAdd (P.isOpposite Ω).symm (P.splits x).symm (P.splits y).symm

end FontaineMazurTheory.Traces.Points
