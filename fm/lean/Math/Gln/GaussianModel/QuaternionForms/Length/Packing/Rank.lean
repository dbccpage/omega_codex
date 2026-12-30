import Gln.GaussianModel.QuaternionForms.Length.Rank.Field

noncomputable section
namespace QuaternionForms.Mx
open GaussianFoundations.Laurent Function MulOpposite Matrix Submodule
open scoped ENNReal

variable {A B K ι κ μ ι' κ' : Type} [NRing A] [HasRank A] [Bezout A] [NRing B] [HasRank B] [Bezout B] [OpField K]
  [Fintype κ] [Fintype μ] [Fintype κ'] {F : Type*} [FunLike F A B] [RingHomClass F A B] {X Y : Submodule Aᵐᵒᵖ (ι → A)} {a : Matrix ι κ A}

section
omit [Bezout A]

@[simp] theorem rk_nonneg (a : Matrix ι κ A) : 0 ≤ rk a := Rk.real_nonneg ..
@[simp] theorem rk_zero : rk (0 : Matrix ι κ A) = 0 := by simp [rk]

@[simp] theorem rk_neg : rk (-a) = rk a :=
  congrArg (Rk.real · ⊥) <| eq_of_forall_ge_iff fun X => by simpa only [Mx.img_le] using! forall_congr' fun j => X.neg_mem_iff (x := fun i => a i j)

end

@[simp] theorem Rk_img (a : Matrix ι κ A) : Rk (Mx.img a) ⊥ = .ofReal (rk a) := (Rk.ofReal_real (Rk_ne_top (fg_img a) _)).symm

@[simp] theorem rk_eq_zero : rk a = 0 ↔ a = 0 :=
  ⟨fun h => ext fun i j => congrFun (Mx.img_le.1 (saturated_bot_pi (X := Mx.img a) (by simp [h])) j) i, by simp +contextual⟩

theorem rk_le_of_le_map {b : Matrix ι' κ' A} (f : (ι → A) →ₗ[Aᵐᵒᵖ] ι' → A) (h : Mx.img b ≤ (Mx.img a).map f) : rk b ≤ rk a := by
  simpa using (Rk.mono_left h).trans (Rk.map_le f _ ⊥)

theorem rk_add_le (a b : Matrix ι κ A) : rk (a + b) ≤ rk a + rk b := by
  simpa [← ENNReal.ofReal_add, add_nonneg] using
    (Rk.mono_left (X := Mx.img (a + b)) (Mx.img_le.2 fun j => add_mem_sup (col_mem a j) (col_mem b j))).trans (Rk.sup_le_add _ _ ⊥)

theorem rk_mul_le_left (a : Matrix ι κ A) (b : Matrix κ μ A) : rk (a * b) ≤ rk a := rk_le_of_le_map .id (by simpa using img_mul_le a b)
theorem rk_mul_le_right (a : Matrix ι κ A) (b : Matrix κ μ A) : rk (a * b) ≤ rk b := rk_le_of_le_map _ (img_mul a b).le

theorem rk_submatrix_le (a : Matrix ι κ A) (f : ι' → ι) (g : κ' → κ) : rk (a.submatrix f g) ≤ rk a :=
  rk_le_of_le_map (.funLeft _ A f) (Mx.img_le.2 fun j => ⟨_, col_mem a (g j), rfl⟩)

@[simp] theorem rk_submatrix (a : Matrix ι κ A) (f : ι' ≃ ι) (g : κ' ≃ κ) : rk (a.submatrix f g) = rk a :=
  (rk_submatrix_le ..).antisymm (by simpa using rk_submatrix_le (a.submatrix f g) f.symm g.symm)

theorem rk_triangular (a : Matrix ι κ A) (b : Matrix ι' κ' A) (c) : rk a + rk b ≤ rk (fromBlocks a c 0 b) := by
  rw [← ENNReal.ofReal_le_ofReal_iff (by simp), add_comm, ENNReal.ofReal_add (by simp) (by simp), ← Rk_img, ← Rk_img, ← Rk_img,
    ← Rk.map_add_ker (.funLeft _ A Sum.inr) (Mx.img (fromBlocks a c 0 b))]
  refine add_le_add (Rk.mono_left (Mx.img_le.2 fun j => ⟨_, col_mem _ (.inr j), rfl⟩)) (le_trans ?_ (Rk.map_le (.funLeft _ A Sum.inl) ..))
  exact Rk.mono (Mx.img_le.2 fun j => ⟨_, ⟨col_mem _ (Sum.inl j), rfl⟩, rfl⟩) (by simp)

@[simp] theorem rk_fromBlocks (a : Matrix ι κ A) (b : Matrix ι' κ' A) : rk (fromBlocks a 0 0 b) = rk a + rk b := by
  let f := (LinearEquiv.sumArrowLequivProdArrow ι ι' Aᵐᵒᵖ A).toLinearMap
  have h : Mx.img (fromBlocks a 0 0 b) ≤ ((Mx.img a).prod (Mx.img b)).comap f :=
    Mx.img_le.2 (Sum.rec (fun j => ⟨col_mem a j, (Mx.img b).zero_mem⟩) fun j => ⟨(Mx.img a).zero_mem, col_mem b j⟩)
  exact (rk_triangular ..).antisymm' (by simpa [f, ← ENNReal.ofReal_add, add_nonneg] using (Rk.mono_left h).trans ((Rk.comap_le f ..).trans (Rk.prod _ ⊥ _ ⊥).le))

variable [Fintype ι]

@[simp] theorem rk_one [DecidableEq ι] : rk (1 : Matrix ι ι A) = Fintype.card ι := by simp [rk, Gauge.real]
theorem rk_le_rows (a : Matrix ι κ A) : rk a ≤ Fintype.card ι := by classical simpa using rk_mul_le_left (1 : Matrix ι ι A) a

omit [Fintype ι] in
theorem rk_le_cols (a : Matrix ι κ A) : rk a ≤ Fintype.card κ := by classical simpa using rk_mul_le_right a (1 : Matrix κ κ A)

@[simp] theorem Rk_top_img (a : Matrix ι κ A) : Rk ⊤ (Mx.img a) = .ofReal (Fintype.card ι - rk a) := by
  simpa [ENNReal.ofReal_sub] using ENNReal.eq_sub_of_add_eq (by simp) (Rk.add_of_le (Y := Mx.img a) le_top bot_le)

omit [Fintype ι] in
@[simp] theorem Rk_ker (a : Matrix ι κ A) : Rk (Mx.ker a) ⊥ = .ofReal (Fintype.card κ - rk a) := by
  simpa [ENNReal.ofReal_sub] using! ENNReal.eq_sub_of_add_eq (c := Rk (Mx.img a) ⊥) (by simp) ((add_comm ..).trans (Rk.range_add_ker (lin a)))

theorem rk_sylvester (a : Matrix ι κ A) (b : Matrix κ μ A) : rk a + rk b ≤ Fintype.card κ + rk (a * b) := by
  have h := Rk.top_map_le (lin a) (Mx.img b)
  have p := sub_nonneg.2 (rk_le_rows a); have q := sub_nonneg.2 (rk_le_rows b)
  rw [← img_mul, ← Mx.img, Rk_top_img, Rk_top_img, Rk_top_img, ← ENNReal.ofReal_add p q, ENNReal.ofReal_le_ofReal_iff (add_nonneg p q)] at h
  linarith

theorem Rk_pi_bot (I : ι → RIdeal A) : Rk (.pi .univ I) ⊥ = ∑ i, Rk (I i) ⊥ := by simpa using Rk.pi I fun _ => ⊥

@[simp] theorem rk_diagonal [DecidableEq ι] (a : ι → A) : rk (diagonal a) = ∑ i, rkOf (a i) := by
  simp [rk, Gauge.real, img_diagonal, Rk_pi_bot, ENNReal.toReal_sum]

theorem rk_le_sum (a : Matrix ι κ A) : rk a ≤ ∑ i, ∑ j, rkOf (a i j) := by
  have h := Rk.mono_left (Y := ⊥) (X := Mx.img a) (X' := .pi .univ fun i => ⨆ j, img (a i j)) (Mx.img_le.2 fun j i _ => mem_iSup_of_mem j (self_mem_img _))
  grw [Rk_pi_bot, Rk.iSup_le_sum] at h
  rw [← ENNReal.ofReal_le_ofReal_iff (by simp [Finset.sum_nonneg])]
  simpa [← ENNReal.ofReal_sum_of_nonneg, Finset.sum_nonneg] using h

theorem rk_unit (a : Matrix Unit Unit A) : rk a = rkOf (a () ()) := (congrArg rk (by ext; simp)).trans ((rk_diagonal (a ())).trans (by simp))

omit [Fintype ι] in
theorem rkOf_le_rk (a : Matrix ι κ A) (i j) : rkOf (a i j) ≤ rk a := (rk_unit _).ge.trans (rk_submatrix_le a (fun _ => i) fun _ => j)

theorem rk_of_spread [DecidableEq ι] {S : Matrix ι ι A} {x} (s : S * S = 1) (h : Mx.img a = spread S (img x)) : rk a = Fintype.card ι * rkOf x := by
  simp [rk, Gauge.real, h, gauge_spread_bot s]

theorem saturated_iff_img : Saturated X ↔ ∃ p : Matrix ι ι A, p * p = p ∧ X = Mx.img p := by
  refine ⟨fun s => ?_, fun ⟨p, i, h⟩ => h ▸ saturated_of_isCompl (LinearMap.IsIdempotentElem.isCompl ((lin_mul p p).symm.trans (congrArg lin i)))⟩
  obtain ⟨Y, c, -⟩ := s.exists_isCompl
  obtain ⟨p, h⟩ := exists_lin (X.projection Y c.symm)
  exact ⟨p, lin_injective (LinearMap.ext (by simp [lin_mul, ← h])), by simp [Mx.img, ← h]⟩

theorem exists_equivalent {p : Matrix ι ι A} {q : Matrix κ κ A} (i : p * p = p) (j : q * q = q) (r : rk p = rk q) :
    ∃ (a : Matrix ι κ A) (b : Matrix κ ι A), a * b = p ∧ b * a = q ∧ p * a = a ∧ q * b = b := by
  have := IsLat.of_fg (fg_img p); have := IsLat.of_fg (fg_img q)
  obtain ⟨e : (lin p).range ≃ₗ[Aᵐᵒᵖ] (lin q).range⟩ := IsLat.nonempty_equiv (A := A) (M := Mx.img p) (N := Mx.img q) (by simp [r])
  obtain ⟨a, h⟩ := exists_lin (Submodule.subtype _ ∘ₗ e.symm.toLinearMap ∘ₗ (lin q).rangeRestrict)
  obtain ⟨b, k⟩ := exists_lin (Submodule.subtype _ ∘ₗ e.toLinearMap ∘ₗ (lin p).rangeRestrict)
  have f {ι : Type} [Fintype ι] {p : Matrix ι ι A} (i : p * p = p) : ∀ x : (lin p).range, lin p x = x ∧ (lin p).rangeRestrict x = x := by
    rintro ⟨_, x, rfl⟩; simp [Subtype.ext_iff, i]
  exact ⟨a, b, by simp [← lin_injective.eq_iff, lin_mul, ← h, ← k, LinearMap.ext_iff, f i, f j, -lin_apply]⟩

theorem exists_conj [DecidableEq ι] {p q : Matrix ι ι A} (i : p * p = p) (j : q * q = q) (r : rk p = rk q) : ∃ u : Matrix ι ι A, IsUnit u ∧ p * u = u * q := by
  have c {p : Matrix ι ι A} (i : p * p = p) : rk (1 - p) = Fintype.card ι - rk p := by
    have : Mx.img (1 - p) = Mx.ker p := le_antisymm (by rintro _ ⟨x, rfl⟩; simp [mul_sub, i]) fun x m => ⟨x, by simpa [sub_mulVec] using m⟩
    rw [rk, Gauge.real, this]; simp [rk_le_rows]
  obtain ⟨a, b, h, k, -⟩ := exists_equivalent i j r
  obtain ⟨a', b', h', k', -⟩ := exists_equivalent (IsIdempotentElem.one_sub i) (IsIdempotentElem.one_sub j) (by rw [c i, c j, r])
  exact Bezout.conj_of_equiv i j h k h' k'

theorem exists_part {p : Matrix ι ι A} (i : p * p = p) {r : ℝ} (h : 0 ≤ r) (l : r ≤ rk p) : ∃ q : Matrix ι ι A, q * q = q ∧ p * q = q ∧ q * p = q ∧ rk q = r := by
  obtain ⟨Z, s, -, m, e⟩ := saturated_bot_pi.exists_between (saturated_iff_img.2 ⟨p, i, rfl⟩) bot_le (r := .ofReal r) (by simpa)
  obtain ⟨q, j, rfl⟩ := saturated_iff_img.1 s
  have k : p * q = q := by obtain ⟨c, rfl⟩ := img_le_img.1 m; rw [← mul_assoc, i]
  have t : q * p * q = q := by rw [mul_assoc, k, j]
  obtain rfl : rk q = r := by simpa [h] using e
  exact ⟨q * p, by rw [← mul_assoc, t], by rw [← mul_assoc, k], by rw [mul_assoc, i], (rk_mul_le_left ..).antisymm (by simpa [t] using rk_mul_le_left (q * p) q)⟩

theorem mul_eq_one_comm [DecidableEq ι] {a b : Matrix ι ι A} (h : a * b = 1) : b * a = 1 :=
  lin_injective <| LinearMap.ext fun _ => IsLat.injective_of_surjective (f := lin a) (fun x => ⟨lin b x, by simp [h]⟩) le_rfl (by simp [← mul_assoc, h])

theorem regular (a : Matrix ι κ K) : ∃ b : Matrix κ ι K, a * b * a = a ∧ b * a * b = b := by
  obtain ⟨p, i, h⟩ := saturated_iff_img.1 (saturated_iff_fg.2 (fg_img a))
  have k : p * a = a := by obtain ⟨c, rfl⟩ := img_le_img.1 h.le; rw [← Matrix.mul_assoc, i]
  obtain ⟨b, rfl⟩ := img_le_img.1 h.ge
  exact ⟨b * a * b, by simp [← Matrix.mul_assoc, k], by simp only [Matrix.mul_assoc] at i ⊢; rw [i, i]⟩

theorem isUnit_iff_rk [DecidableEq ι] {a : Matrix ι ι K} : IsUnit a ↔ rk a = Fintype.card ι := by
  refine ⟨fun u => (rk_le_rows a).antisymm (by simpa using rk_mul_le_left a u.unit⁻¹.1), fun h => ?_⟩
  obtain ⟨b, e⟩ := (img_le_img (b := 1)).1 (Mx.img_one.trans_le (saturated_iff_fg.2 (fg_img a) (X := ⊤) (by simp [h])))
  exact ⟨⟨a, b, e.symm, mul_eq_one_comm e.symm⟩, rfl⟩

theorem exists_rk_map (φ : F) (a : Matrix ι κ A) : ∃ x, rk a = Fintype.card ι * rkOf x ∧ rk (a.map φ) = Fintype.card ι * rkOf (φ x) := by
  classical
  obtain ⟨S, x, s, h⟩ := exists_spread₁ (fg_img a)
  exact ⟨x, rk_of_spread s h, rk_of_spread (involution_map s φ) (by simpa using congrArg (push φ) h)⟩

theorem rk_map_le (φ : F) (a : Matrix ι κ A) : rk (a.map φ) ≤ rk a := by obtain ⟨x, p, q⟩ := exists_rk_map φ a; grw [p, q, rkOf_map_le]
theorem rk_map {φ : F} (h : ∀ a, rkOf (φ a) = rkOf a) (a : Matrix ι κ A) : rk (a.map φ) = rk a := by obtain ⟨x, p, q⟩ := exists_rk_map φ a; rw [p, q, h]
@[simp] theorem rk_copy (g : 𝔖) : rk (g • a) = rk a := rk_map (φ := MulSemiringAction.toRingHom 𝔖 A g) (rkOf_copy g) a

theorem Rk_push {φ : F} (h : ∀ a, rkOf (φ a) = rkOf a) (X Y : Submodule Aᵐᵒᵖ (ι → A)) : Rk (push φ X) (push φ Y) = Rk X Y := by
  classical
  refine Bezout.Rk_of_fg (push_gc φ).choose_spec (fun X Y f g => ?_) X Y
  obtain ⟨S, a, b, s, rfl, rfl⟩ := exists_spread₂ f g
  rw [push_spread, push_spread, gauge_spread s, gauge_spread (involution_map s φ), QuaternionForms.Rk_push h]

theorem saturated_push (φ : F) (s : Saturated X) : Saturated (push φ X) ∧ Rk (push φ X) ⊥ = Rk X ⊥ := by
  classical
  constructor
  · obtain ⟨p, i, rfl⟩ := saturated_iff_img.1 s
    exact saturated_iff_img.2 ⟨_, by rw [← Matrix.map_mul, i], push_img φ p⟩
  · obtain ⟨S, e, t, i, rfl⟩ := exists_spread_idem s
    simp [gauge_spread_bot t, gauge_spread_bot (involution_map t φ), rkOf_map_idem φ i]

end QuaternionForms.Mx
