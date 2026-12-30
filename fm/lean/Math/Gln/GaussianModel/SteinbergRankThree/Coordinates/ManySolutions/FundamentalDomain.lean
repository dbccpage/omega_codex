import Gln.GaussianModel.SteinbergRankThree.Coordinates.ManySolutions.LeafChange
import Gln.GaussianModel.SteinbergRankThree.ArithmeticGroup.CocompactLattice
import Gln.GaussianModel.SteinbergRankThree.PadicHalfSpace.Building.Chamber

noncomputable section

namespace SteinbergRankThree.Coordinates.Many
open Filter Topology GaussianFoundations Maass RankTwoForms Half Real Matrix
open scoped MatrixGroups

variable [Datum] {z : Fin 3 → Cl} {B B₀ : ℝ} {𝒞 : Set G}

structure IsDomain (𝒞 : Set G) (B : ℝ) : Prop where
  compact : IsCompact 𝒞
  one : 1 ∈ 𝒞
  cover (g) {z : Fin 3 → Cl} : LinearIndependent ℚ_[ℓ] z → ∃ (γ : Γ) (c : Cl), Γ.toG γ * g ∈ 𝒞 ∧ HasBoundedDistortion (c • site z (matL γ.1)) B

theorem exists_isDomain (B) : ∃ 𝒞, ∃ B₀ ≥ B, IsDomain 𝒞 B₀ := by
  obtain ⟨𝒞, S, c, s, h⟩ := Γ.cocompact
  obtain ⟨B₁, b⟩ := exists_hasBoundedDistortion_region 1
  have e (t : SL(3, ℚ_[ℓ])) : t.1⁻¹ = (t⁻¹).1 := Matrix.inv_eq_left_inv (congrArg Subtype.val (inv_mul_cancel t))
  obtain ⟨B₀, l⟩ := s.bddAbove_image (f := fun t => stretch t.1 * B₁) (Continuous.continuousOn <| by
    have : Continuous fun t : SL(3, ℚ_[ℓ]) => ‖fun i j => t.1 i j‖ := Continuous.norm continuous_subtype_val
    simp only [stretch, e]; exact ((continuous_const.sup this).sup (this.comp continuous_inv)).mul continuous_const)
  refine ⟨insert 1 𝒞, max B B₀, le_sup_left, c.insert 1, by simp, fun g z i => ?_⟩
  obtain ⟨t, k⟩ := exists_smul_mem_chamber (Hs.of z i)
  obtain ⟨γ, m, m'⟩ := h g t⁻¹
  refine ⟨γ, (Hs.factor t.toGL (.of z i))⁻¹ * (z 2)⁻¹, .inr m, .mono ?_ (le_sup_of_le_right (l ⟨_, m', rfl⟩))⟩
  convert (b _ (chamber_subset k)).site (γ := (Γ.toSL γ * t⁻¹).1) (Matrix.SpecialLinearGroup.det_ne_zero _) using 1
  funext j
  change _ = (t.toGL • Hs.of z i).form _
  rw [Hs.form_smul, show (Γ.toSL γ * t⁻¹).1 j ᵥ* t.toGL.1 = (Γ.toSL γ * t⁻¹ * t).1 j from rfl, inv_mul_cancel_right, Pi.smul_apply, smul_eq_mul, mul_assoc]
  exact congrArg _ (dot_smul_left ..).symm

theorem exists_one_le_row (s : SL(3, ℚ_[ℓ])) : ∃ i, 1 ≤ ‖s.1 i‖ := by
  by_contra! h
  obtain ⟨e, -, l⟩ := IsUltrametricDist.exists_norm_finsetSum_le_of_nonempty Finset.univ_nonempty fun e : Equiv.Perm (Fin 3) => e.sign • ∏ i, s.1 (e i) i
  rw [← det_apply, s.2, norm_one, norm_units_zsmul, Fin.prod_univ_three, norm_mul, norm_mul] at l
  have k (i j) := (norm_le_pi_norm _ j).trans_lt (h i)
  exact l.not_gt (lt_of_lt_of_eq (by gcongr <;> apply k) (by simp : (1 * 1 * 1 : ℝ) = 1))

theorem bounded_of_hasBoundedDistortion {s : SL(3, ℚ_[ℓ])} {c : Cl} (b : HasBoundedDistortion z B) (h : HasBoundedDistortion (c • site z s.1) B₀) :
    c ≠ 0 ∧ ‖c‖ ≤ B * B₀ ∧ ∀ i, ‖s.1 i‖ ≤ (B * B₀) ^ 2 := by
  have := b.pos; have := h.pos
  simp only [HasBoundedDistortion, dot_smul_left, dot_site, norm_mul] at h
  have up (i) : ‖c‖ * ‖s.1 i‖ ≤ B * B₀ := by
    have k : ‖c‖ * ‖dot z (s.1 i)‖ ≤ B₀ := by simpa [Pi.norm_single, Matrix.row] using (h (Pi.single i 1)).1
    grw [(b _).2, ← k]; linarith
  have down : 1 ≤ B * B₀ * ‖c‖ := by
    obtain ⟨i, l⟩ := exists_one_le_row s⁻¹
    have e : (s⁻¹).1 i ᵥ* s.1 = Pi.single i 1 := (congrArg (·.1 i) (inv_mul_cancel s)).trans (funext fun _ => one_eq_pi_single)
    grw [l, (h _).2, (b _).1, e, Pi.norm_single, norm_one]; linarith
  refine ⟨by rintro rfl; norm_num at down, let ⟨i, l⟩ := exists_one_le_row s; (le_mul_of_one_le_right (norm_nonneg _) l).trans (up i), fun i => ?_⟩
  grw [le_mul_of_one_le_left (norm_nonneg (s.1 i)) down, mul_assoc _ ‖c‖, up, sq]

variable {σ : Scale} {K : Lin} [Tensor K] [ValuedField K] [AdicField σ K] {α : Type} [Finite α]

def Bounds (Y : α → K.Sub Unit) (A : α → Addr → ℝ) (w M : ℝ) (𝒞 : Set G) (B : ℝ) (m : σ → ℕ) (Φ : ℝ) : Prop :=
  ∀ g ∈ 𝒞, ∀ z, HasBoundedDistortion z B → length Y M (point z m w (seen g A)) ≤ Φ

variable (K) in
theorem IsDomain.bounds (d : IsDomain 𝒞 B₀) (B : ℝ) {H w : ℝ} (h : 0 ≤ H) (p : 0 < w) : ∃ C ≥ 0,
    ∀ {α : Type} [Finite α] (Y : α → K.Sub Unit) {A V M}, (∀ a, IsThickness (A a)) → Window V H A → 0 ≤ M → ∀ᶠ m' : ℕ in atTop, ∃ m₁, ∀ {Φ} {m : σ → ℕ},
      Bounds Y A w M 𝒞 B₀ (fun _ : σ => m') Φ → (σ.Poly fun i => ℓ ^ m i) → (∀ᶠ i in σ.𝒰, m₁ ≤ m i) → Bounds Y A w M 𝒞 B m (Φ + C) := by
  have fin := Γ.finite (d.compact.mul d.compact.inv)
    (SpecialLinearGroup.isClosedEmbedding_val.isCompact_preimage (isCompact_closedBall (0 : ℚ_[ℓ]) ((B * B₀) ^ 2)).matrix)
  obtain ⟨k, cloud⟩ := (fin.eventually_all.2 fun γ _ => eventually_mem_matricesWithRowsInSubgroup (matL γ.1)).exists
  refine ⟨2 * (|B * B₀| * H) + 5, by positivity, fun Y A V M a win n => ?_⟩
  filter_upwards [fin.eventually_all.2 fun γ _ => Change.eventually_length_le Y γ a d.compact B p n] with m' change
  refine ⟨m' + k, fun {Φ m} le P big g mem z b => ?_⟩
  obtain ⟨γ, c, mem', b'⟩ := d.cover g b.indep
  obtain ⟨c₀, c₁, rows⟩ := bounded_of_hasBoundedDistortion (s := Γ.toSL γ) b b'
  have key {Q : Prop} (f : _ ∧ _ → Q) : Q := f ⟨Set.mem_mul.2 ⟨_, mem', _, Set.inv_mem_inv.2 mem, mul_inv_cancel_right ..⟩,
    fun i j => mem_closedBall_zero_iff.2 ((norm_le_pi_norm _ j).trans (rows i))⟩
  linarith [key (change γ) P (big.mono fun _ => .of_le (key (cloud γ))) b g mem, le _ mem' _ b',
    Change.length_le_smul Y (M := M) (m := fun _ : σ => m') (A := seen (Γ.toG γ * g) A) (V := .univ) (.const _) p (b.site (det_matL_ne_zero γ.1))
      (fun a u l => ⟨(win _ _ l).1, trivial⟩) h c₀ (abs_nonneg (B * B₀)) (by linarith [add_one_le_exp |B * B₀|, le_abs_self (B * B₀)])]

end SteinbergRankThree.Coordinates.Many
