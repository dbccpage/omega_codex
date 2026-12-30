import Gln.GaussianModel.MaassForms.HardSubspace.Separating
import Gln.GaussianModel.MaassForms.RichFields.Stack
import Gln.GaussianModel.Foundations.Flag.Map

noncomputable section
namespace Maass.HardSubspace₂
open GaussianFoundations GaussianFoundations.Galois Lin.Sub Filter Set
variable {L : Lin} {ι κ : Type} [Finite ι] [Finite κ]

def Unimodular (g : Mat ι ι) : Prop := ∀ (M : Type) [AddCommGroup M], Function.Bijective (g.app (M := M))

section
variable [Ranked L]

variable (κ) in
def repeats : GaussianFoundations.Flag.Map (L.Sub ι) (L.Sub (κ × ι)) := .ofScale (right κ) (fun _ _ h => pi_mono fun _ => h) (by ext; simp) _ rk_right

def Unimodular.map {g : Mat ι ι} (h : Unimodular g) : GaussianFoundations.Flag.Map (L.Sub ι) (L.Sub ι) :=
  .ofRk (Lin.Sub.map g) (fun _ _ => Lin.Sub.map_mono g) (top_unique fun x _ => by simpa using (h _).2 x)
    fun _ => rk_map_eq fun _ _ e => (h _).1 (by simpa)

def displacement (y : GaussianFoundations.Flag (L.Sub ι)) {g : Mat (κ × ι) (κ × ι)} (h : Unimodular g) : ℝ :=
  (y.map (repeats κ)).d2 ((y.map (repeats κ)).map h.map) / √(Nat.card (κ × ι))

omit [Finite ι] in
theorem unimodular_swap : Unimodular (.pull (Prod.swap : ι × ι → _)) := fun _ _ => Function.Involutive.bijective fun _ => by simp

def SeparatingFlags (P : Class L) : Prop := ∀ j : ℕ, 0 < j → ∃ D₀ : ℕ, ∀ (ι : Type) [Finite ι], max 2 D₀ ≤ Nat.card ι →
  ∀ (J : ℕ) (κ : Fin J → Type) [∀ a, Finite (κ a)] [∀ a, Nonempty (κ a)] (g : ∀ a, Mat (κ a × ι) (κ a × ι)) (h : ∀ a, Unimodular (g a)),
    J ≤ Real.log (Nat.card ι) → ∃ y : GaussianFoundations.Flag (L.Sub ι), (∀ t, P (y t)) ∧ y.LawSupportedIn (Icc (-20) 20) ∧
      (∀ a, displacement y (h a) ≤ 1 / j + 2 * √(Real.log (Nat.card (κ a)) / Real.log (Nat.card ι))) ∧ 1 / 10 ≤ displacement y unimodular_swap

def shear (g : Mat (κ × ι) (κ × ι)) : Mat ((κ ⊕ κ) × ι) ((κ ⊕ κ) × ι) :=
  1 + (Mat.pull (Equiv.sumProdDistrib κ κ ι)).comp (Mat.inl.comp (g.comp (.pull fun p => (.inr p.1, p.2))))

omit [Finite ι] [Finite κ] in
theorem unimodular_shear (g : Mat (κ × ι) (κ × ι)) : Unimodular (shear g) := fun _ _ =>
  Function.bijective_iff_has_inverse.2 ⟨(shear (-g)).app, by constructor <;> intro x <;> ext ⟨_ | _, _⟩ <;> simp [shear]⟩

theorem moved_le_shear (X : L.Sub ι) (g : Mat (κ × ι) (κ × ι)) : moved X g ≤ 2 * moved X (shear g) := by
  rw [moved, moved, Nat.card_sum, Nat.cast_add, ← two_mul, mul_assoc, ← mul_div_assoc, mul_div_mul_left _ _ two_ne_zero]
  gcongr ?_ / _
  refine le_trans (excess_mono₃ (Lin.Sub.map_le_iff.2 fun x m => ?_) (Lin.Sub.map_le_iff.2 fun x m => ?_))
    (excess_map_le₃ (.pull fun p : κ × ι => (.inl p.1, p.2)) ..)
  · exact ⟨_, ⟨fun p => p.1.elim 0 fun k => x (k, p.2), mem_right.2 (by simpa using m), rfl⟩, by simp [shear]⟩
  · simpa using fun _ => mem_right.1 m _

theorem moved_le_one (X : L.Sub ι) (g : Mat (κ × ι) (κ × ι)) : moved X g ≤ 1 :=
  div_le_one_of_le₀ ((excess_le_rk₂ ..).trans ((rk_le_card _).trans (by simp))) (by positivity)

end

variable [Tensor L] [Complete L] {k : SubField L}

theorem exists_stack [Nonempty ι] (p : k.HasPackings) {y : GaussianFoundations.Flag (L.Sub ι)} (m : ∀ t, k (y t)) (s : y.LawSupportedIn (Icc (-20) 20)) :
    ∃ X : L.Sub ι, k X ∧ ∀ {κ : Type} [Finite κ] [Nonempty κ] {g : Mat (κ × ι) (κ × ι)} (h : Unimodular g),
      displacement y h ^ 2 / 3200 ≤ moved X g ∧ moved X g ≤ displacement y h / 80 := by
  have A : Antitone fun t => y (40 * t - 20) := fun _ _ _ => y.antitone (by linarith)
  obtain ⟨S, c, o⟩ := exists_on_of_separable A.stronglyMeasurable.isSeparable_range
  obtain ⟨u, T, w, i, -, d, t⟩ := p.exists_isUniform c
  have I := Label.hasIntegral_of_antitone (u := u) A fun _ => t.off_of_disjoint d (o _ ⟨_, rfl⟩)
  refine ⟨_, I.mem k.closed i fun _ => m _, fun {κ} _ _ g h => ?_⟩
  generalize (u.integral fun t => y (40 * t - 20)) = X at I
  unfold displacement; set z := y.map (repeats κ)
  have a : z.LawSupportedIn _ := s.map _
  have b := a.map h.map
  have n : (0 : ℝ) < Nat.card (κ × ι) := mod_cast Nat.card_pos
  have e : moved X g = dist z (z.map h.map) / Nat.card (κ × ι) / 80 := by
    have e : dist ((X.right κ).map g) (X.right κ) = _ := (dist_comm ..).trans <| (w.dist_eq I.right (I.right.map g)).trans <|
      intervalIntegral.integral_comp_mul_sub (fun t => dist (z t) (z.map h.map t)) (by norm_num : (40 : ℝ) ≠ 0) 20
    rw [intervalIntegral.integral_eq_integral_of_support_subset, (z.integrates_dist _).2, dist_eq_two_mul_excess,
      rk_map_eq fun _ _ e => (h _).1 (by simpa), smul_eq_mul] at e
    · rw [moved, div_right_comm, Nat.card_prod, Nat.cast_mul]; congr 1; linarith
    rw [GaussianFoundations.Flag.lawSupportedIn_Icc_iff] at a
    refine fun t n => ⟨lt_of_not_ge fun l => n ?_, le_of_not_gt fun l => n ?_⟩
    · simp [top_unique (a.1 ▸ z.antitone (by linarith) : ⊤ ≤ z t)]
    · simp [a.2 t (by linarith)]
  rw [e, div_pow, Real.sq_sqrt n.le]; constructor
  · rw [div_right_comm, div_right_comm (dist _ _)]; gcongr ?_ / _; linarith [GaussianFoundations.Flag.d2_sq_le_dist a b]
  gcongr ?_ / _
  refine le_of_sq_le_sq ?_ (div_nonneg (z.d2_nonneg _) (Real.sqrt_nonneg _))
  rw [div_pow, div_pow, Real.sq_sqrt n.le, sq (Nat.card _ : ℝ), ← div_div]; gcongr
  exact (div_le_iff₀' n).2 (rk_top (L := L) (ι := κ × ι) ▸ z.dist_sq_le _)

theorem SeparatingFlags.separating (h : SeparatingFlags k.toClass) (p : k.HasPackings) : Separating k.toClass := by
  refine ⟨1 / 320000, by norm_num, fun J ε e => Eventually.frequently ?_⟩
  obtain ⟨j, l⟩ := exists_nat_one_div_lt e
  obtain ⟨D, h⟩ := h (j + 1) j.succ_pos
  have two := Real.log_pos one_lt_two
  filter_upwards [eventually_ge_atTop (max 2 D), (tendsto_natCast_atTop_atTop.atTop_mul_const two).eventually_ge_atTop (J : ℝ),
    tendsto_one_div_atTop_nhds_zero_nat.eventually_le_const (sq_pos_of_pos e)] with n n₁ n₂ n₃ r g
  obtain ⟨y, m, s, small, far⟩ := h (Fin n → Bool) (n₁.trans (by simpa using n.lt_two_pow_self.le)) J _ _ (fun a => unimodular_shear (g a)) (by simpa)
  obtain ⟨X, m, b⟩ := exists_stack p m s
  refine ⟨X, m, le_trans (by nlinarith) (b unimodular_swap).1, fun a => ?_⟩
  have x : 0 ≤ (r a / n : ℝ) := by positivity
  rcases le_total 1 (r a / n : ℝ) with o | o
  · linarith [moved_le_one X (g a), Real.one_le_rpow o (z := 1 / 320000) (by norm_num)]
  have q : √(Real.log (Nat.card ((Fin (r a) → Bool) ⊕ (Fin (r a) → Bool))) / Real.log (Nat.card (Fin n → Bool))) ≤ √(r a / n) + ε := by
    refine Real.sqrt_le_iff.2 ⟨by positivity, le_trans (b := (r a / n + 1 / n : ℝ)) ?_ (by nlinarith [Real.sq_sqrt x, Real.sqrt_nonneg (r a / n)])⟩
    simp [← mul_two, ← pow_succ, mul_div_mul_right _ _ two.ne', add_div]
  have := Real.rpow_le_rpow_of_exponent_ge' x o (by norm_num : (0 : ℝ) ≤ 1 / 320000) (by norm_num : _ ≤ (1 / 2 : ℝ))
  rw [← Real.sqrt_eq_rpow] at this; rw [Nat.cast_succ] at small
  linarith [small a, moved_le_shear X (g a), (b (unimodular_shear (g a))).2, Real.sqrt_nonneg (r a / n)]

end Maass.HardSubspace₂
