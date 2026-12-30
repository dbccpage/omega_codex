import Gln.GaussianModel.SteinbergForms.Local.AbsoluteValueTubes
import Gln.GaussianModel.SteinbergForms.Local.PointTubes

noncomputable section
namespace SteinbergForms.Local
open SteinbergRankThree SteinbergRankThree.Half Filter Set Topology Matrix
open SteinbergRankThree.Datum (ℓ)
open SteinbergForms.Leaf SteinbergForms.Leaf.Roots
variable {n : ℕ}

section
variable {A B : Type} [CommRing A] [CommRing B] {M : Matrix (Fin n) (Fin n) A}

def form (M : Matrix (Fin n) (Fin n) A) (j : ℕ) : A := ∑ i : Fin n, ∑ k : Fin n, j ^ i.1 * M i k * j ^ k.1

theorem map_form (f : A →+* B) (j) : f (form M j) = form (f.mapMatrix M) j := by simp [form]

def RankOne (M : Matrix (Fin n) (Fin n) A) : Prop := ∀ i i' k k', M i k * M i' k' = M i k' * M i' k

theorem RankOne.form_mul (h : RankOne M) (j : ℕ) (x k) : form M j * (M *ᵥ x) k = (∑ i : Fin n, j ^ i.1 * (M *ᵥ x) i) * ∑ i, M k i * j ^ i.1 := by
  rw [Finset.sum_mul_sum]; simp only [form, Finset.sum_mul]
  refine Fintype.sum_congr _ _ fun a => Fintype.sum_congr _ _ fun b => ?_
  simp only [mulVec, dotProduct, Finset.mul_sum, Finset.sum_mul]
  exact Fintype.sum_congr _ _ fun c => by linear_combination j ^ a.1 * j ^ b.1 * x c * h a k b c

theorem RankOne.encard_form_eq_zero_le [IsDomain A] [CharZero A] (h : RankOne M) {i k} (z : M i k ≠ 0) : {j | form M j = 0}.encard ≤ 2 * n := by
  classical
  have P (v : Fin n → A) (i) (z : v i ≠ 0) : {j : ℕ | ∑ i, v i * j ^ i.1 = 0}.encard ≤ n := not_lt.1 fun l => by
    obtain ⟨t, s, e⟩ := exists_subset_encard_eq l.le
    lift t to Finset ℕ using finite_of_encard_eq_coe e
    let f := (t.equivFinOfCardEq (n := n) (by simpa using e)).symm
    exact z (congrFun (eq_zero_of_forall_index_sum_mul_pow_eq_zero (f := fun a => ((f a).1 : A))
      (Nat.cast_injective.comp (Subtype.val_injective.comp f.injective)) fun a => s (f a).2) i)
  rw [two_mul]
  refine (encard_le_encard fun j (e : _ = _) => ?_).trans ((encard_union_le ..).trans (add_le_add (P (M · k) i z) (P (M i) k z)))
  simpa [e, mul_comm] using h.form_mul j (Pi.single k 1) i

theorem rankOne_adjugate (h : M.det = 0) : RankOne M.adjugate := fun j k i i' => by
  obtain rfl | z := eq_or_ne k j
  · exact mul_comm ..
  have X (a) : ∑ b, M a b * M.adjugate b i' = 0 := by simpa [h, Matrix.mul_apply] using congr($(M.mul_adjugate) a i')
  have C (j) : M.adjugate j i = (M.updateCol j (Pi.single i 1)).det := by rw [← cramer_apply, cramer_eq_adjugate_mulVec]; simp
  set N := M.updateCol j (Pi.single i 1)
  have a := det_updateCol_sum N k (Function.update (M.adjugate · i') j 0)
  have b : (fun a => ∑ b, Function.update (M.adjugate · i') j 0 b • N a b) = -M.adjugate j i' • (M · j) := funext fun a => by
    have := X a
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j)] at this ⊢
    rw [Finset.sum_congr rfl (g := fun b => M a b * M.adjugate b i') fun b m => by simp [N, Finset.ne_of_mem_erase m, mul_comm]]
    simp only [Function.update_self, smul_eq_mul, Pi.smul_apply]; linear_combination this
  have c : N.updateCol k (M · j) = (M.updateCol k (Pi.single i 1)).submatrix id (Equiv.swap k j) := by
    ext a b; simp only [N, updateCol_apply, submatrix_apply, Equiv.swap_apply_def, id]; grind
  rw [b, det_updateCol_smul, c, det_permute', ← C, ← C] at a
  simpa [z, mul_comm] using a.symm

end

variable [SteinbergRankThree.Datum] [NeZero n] {S α : Type} {Y : Set S} {u : α → S → Cl} {z : S → Shtuka Cl n} {r c : ℝ}

theorem exists_third : ∃ w : ℕ → Roots ℂ_[ℓ], ∀ i j (c d : ℚ_[ℓ]), c • log (w i) = d • log (w j) → c ≠ 0 → i = j := by
  obtain ⟨ξ, a, b⟩ := exists_norm_btwn ℂ_[ℓ] (pow_pos inv_p_pos 2) (pow_lt_self_of_lt_one₀ inv_p_pos inv_p_lt one_lt_two)
  have I (c d : ℚ_[ℓ]) (e : c • ξ = algebraMap _ _ d) : c = 0 := by_contra fun z => by
    rw [← inv_smul_smul₀ z ξ, e, Algebra.smul_def, ← map_mul, norm_algebraMap'] at a b
    exact a.not_ge (by simpa using (Padic.norm_le_pow_iff_norm_lt_pow_add_one (c⁻¹ * d) (-2)).2 (by simpa using b))
  choose w e _ using fun j : ℕ => exists_log (c := ξ + ℓ ^ 2 * j) <| (add_le le_rfl
    (by grw [norm_mul, norm_pow, norm_p, IsUltrametricDist.norm_natCast_le_one, mul_one, a.le])).trans_lt b
  refine ⟨w, fun i j c d k o => ?_⟩
  rw [e, e] at k
  obtain rfl : c = d := sub_eq_zero.1 (I _ (ℓ ^ 2 * (d * j - c * i)) (by
    simp only [Algebra.smul_def, map_sub, map_mul, map_pow, map_natCast] at k ⊢; linear_combination k))
  simpa [NeZero.ne] using smul_right_injective _ o k

def third : ℕ → Roots ℂ_[ℓ] := exists_third.choose

theorem third_inj {i j} {c d : ℚ_[ℓ]} : c • log (third i) = d • log (third j) → c ≠ 0 → i = j := exists_third.choose_spec i j c d
theorem log_third (j) : log (third j) ≠ 0 := fun e => j.succ_ne_self (third_inj (c := 1) (d := 0) (by simpa) one_ne_zero).symm
theorem third_ne (j) : third j ≠ 0 := fun e => log_third j (by simp [e])

def margin (j : ℕ) (z : Shtuka Cl n) : ℝ := ‖form (.of z.log) j‖ * (z.base.leg (form z.mat.adjugate j) * (third j).leg z.mat.det)

theorem margin_nonneg (j) (z : Shtuka Cl n) : 0 ≤ margin j z := by unfold margin; positivity

theorem encard_margin_eq_zero_le {z : Shtuka Cl n} (h : log z.base ≠ 0) : {j | margin j z = 0}.encard ≤ (4 * n + 2 : ℕ) := by
  have y : z.base ≠ 0 := fun e => h (by simp [e])
  obtain ⟨i, k, a⟩ : ∃ i k, z.log i k ≠ 0 := by
    by_contra! e
    obtain ⟨C, l⟩ := Shtuka.norm_log_base_le Cl n (r := ‖z.entry‖) (by simp [pi_norm_lt_iff, norm_lt_one])
    simpa [h, show z.log = 0 from funext₂ e] using l z le_rfl
  obtain ⟨i', k', b⟩ : ∃ i k, z.base.leg (z.mat.adjugate i k) ≠ 0 := by
    by_contra! e
    have s : (Finset.univ.sup fun _ : Fin n => (0 : NNReal)) = 0 := Finset.sup_bot _
    simpa only [Shtuka.second, e, s, div_zero, zero_ne_one] using Shtuka.sup_second h
  let f := Ideal.Quotient.mk z.base.leg.supp
  have F (x) : f x = 0 ↔ z.base.leg x = 0 := Ideal.Quotient.eq_zero_iff_mem
  have : CharZero (Curve ⧸ z.base.leg.supp) := charZero_of_injective_algebraMap (algebraMap ℚ_[ℓ] _).injective
  have B := (rankOne_adjugate (M := f.mapMatrix z.mat) (by rw [← f.map_det, F, leg_det y])).encard_form_eq_zero_le (i := i') (k := k') (by rw [← f.map_adjugate]; exact (F _).not.2 b)
  simp only [← f.map_adjugate, ← map_form, F] at B
  have T (y : Roots ℂ_[ℓ]) (o : y ≠ 0) : {j | (third j).leg (fn y) = 0}.encard ≤ 1 := encard_le_one_iff.2 fun i j a b => by
    obtain ⟨⟨c, rfl⟩, d, k⟩ := And.intro ((leg_eq_zero (third_ne i)).1 a) ((leg_eq_zero (third_ne j)).1 b)
    exact third_inj (by simpa only [map_smul] using congr(log $k)) (left_ne_zero_of_smul o)
  have U {s t : Set ℕ} {a b} (h : s.encard ≤ a) (k : t.encard ≤ b) := (encard_union_le s t).trans (add_le_add h k)
  refine (encard_le_encard fun j e => ?_).trans ((U (RankOne.encard_form_eq_zero_le (M := .of z.log) z.minor a) (U B (U (T unity fun e => by
    simpa [e, size] using size_unity (K := ℂ_[ℓ])) (T _ y)))).trans_eq (by push_cast; ring))
  simp only [margin, z.det_mat, mem_ofPred, mul_eq_zero, norm_eq_zero, NNReal.coe_eq_zero, map_mul, map_pow] at e
  exact e.imp_right (.imp_right (.imp_left eq_zero_of_pow_eq_zero))

variable (Y u z) in
structure Moving : Prop where
  saturated : Saturated Y u
  family (i j : Fin n) : Family (ring u) Y fun s => up ((z s).entry i j)
  tame : Tame (z '' Y)

section
variable {K : Type} [NontriviallyNormedField K] [NormedAlgebra ℚ_[ℓ] K] [InC K] {A : Subalgebra K (S → K)}
omit [NeZero n]

theorem fn_mem {x} (h : Family A Y x) : (fun s => fn (x s)) ∈ families A Y := Algebra.subset_adjoin ⟨x, h, rfl⟩

theorem sum_mem_families {f : Fin n → S → Curve} (h : ∀ i, f i ∈ families A Y) : (fun s => ∑ i, f i s) ∈ families A Y := Finset.sum_fn _ f ▸ sum_mem fun i _ => h i

theorem mul_mem_families {f g : S → Curve} (a : f ∈ families A Y) (b : g ∈ families A Y) : (fun s => f s * g s) ∈ families A Y := mul_mem a b
theorem const_mem_families (c : Curve) : (fun _ => c) ∈ families A Y := Subalgebra.algebraMap_mem _ c

theorem adjugate_mem_families (h : ∀ i j, Family A Y fun s => up ((z s).entry i j)) (i j) : (fun s => (z s).mat.adjugate i j) ∈ families A Y :=
  adjugate_mem (families A Y).toSubring (fun i j => by simpa [Shtuka.mat] using fn_mem (h i j)) i j

end

omit [NeZero n] in
theorem Saturated.abs_leg (h : Saturated Y u) {y} (k : Family (ring u) Y y) (l : ∃ c > 0, ∀ s ∈ Y, c ≤ ‖y s‖) :
    (∀ f ∈ families (ring u) Y, IsAbs (ring u) Y fun s => (y s).leg (f s)) ∧
    ∀ R < 1, ∀ f ∈ families (mixed (Fin n) u) (balls _ Y R), IsAbs (mixed _ u) (balls _ Y R) fun p => (y p.1).leg (f p) := by
  obtain ⟨c, p, l⟩ := l
  obtain ⟨g, i, e⟩ := h.exists_norm_inv (isAbs_family k) p l
  refine ⟨fun f => isAbs_leg k p l i e h.isMap, fun R o f =>
    isAbs_leg ((h.fst _ R).family k) p (fun _ m => l _ m.1) ((h.fst _ R).limit i) (fun _ m => e _ m.1) (.adjoin (mapsTo_id _) ?_)⟩
  rintro _ (⟨a, rfl⟩ | ⟨j, rfl⟩)
  exacts [h.gen_mem a, limits.sub (limits.apply (family_snd o j.2) _) (limits.const 1)]

namespace Moving
variable (h : Moving Y u z) (j : ℕ)
include h

theorem le_base : ∃ c > 0, ∀ s ∈ Y, c ≤ ‖(z s).base‖ := by simpa using h.tame.le_base

theorem log_mem (i k) : (fun s => toC ((z s).log i k)) ∈ limits (ring u) Y := by simpa [Shtuka.log] using limits.log (h.family i k)

theorem abs_first : IsAbs (ring u) Y fun s => ‖form (.of (z s).log) j‖ :=
  (isAbs_norm (limits.sum (t := .univ) fun (i : Fin n) _ => limits.sum (t := .univ) fun (k : Fin n) _ =>
    limits.mul (limits.mul (limits.const (j ^ i.1)) (h.log_mem i k)) (limits.const (j ^ k.1)))).congr fun s _ => by rw [← norm_toC (form ..)]; simp [form]

theorem abs_second : IsAbs (ring u) Y fun s => (z s).base.leg (form (z s).mat.adjugate j) :=
  (h.saturated.abs_leg (n := n) (Shtuka.family_base h.family) h.le_base).1 _ (sum_mem_families fun i => sum_mem_families fun k =>
    mul_mem_families (mul_mem_families (const_mem_families _) (adjugate_mem_families h.family i k)) (const_mem_families _))

theorem abs_third : IsAbs (ring u) Y fun s => (third j).leg (z s).mat.det :=
  (h.saturated.abs_leg (n := n) (.const (third j)) ⟨_, norm_pos_iff.2 (third_ne j), fun _ _ => le_rfl⟩).1 _
    (det_mem (families _ Y).toSubring fun i j => by simpa [Shtuka.mat] using fn_mem (h.family i j))

theorem abs_margin : IsAbs (ring u) Y fun s => margin j (z s) :=
  (h.abs_first j).mul ((h.abs_second j).mul (h.abs_third j) (by simp) (by simp)) (by simp) fun _ => by positivity

end Moving
end SteinbergForms.Local
