import Gln.Reciprocity.FontaineMazur.Boxes.RandomWalk.Defs
import Gln.Reciprocity.FontaineMazur.Boxes.RandomWalk.Generator
import Gln.Reciprocity.FontaineMazur.Boxes.Reading.Basic
import Gln.Reciprocity.FontaineMazur.Boxes.Basic

noncomputable section

open Finset Real Filter NumberField FontaineMazurTheory.Traces CatZeroCone
open scoped NNReal RealInnerProductSpace

namespace FontaineMazurTheory.Boxes.Walk

variable {Γ : Type} [Group Γ] {B : Base} {W : FrobeniusSetting Γ} {L : AdicRep Γ B} (R : L.Reader) {𝒮 : Type} [Finite 𝒮]
  [Nonempty 𝒮] {t N : ℕ} {C ε b : ℝ}

theorem dist_displaced_le (P : Points) [P.Descends] (le : t ≤ N) {g : Γ} (hC : (R.weight g : ℝ) ≤ C)
    {d d' : 𝒮 → B.Torus} (near : ∀ z, ∃ y, d' z = d z + B.toTorus y ∧ ‖y‖ ≤ ε) :
    dist (R.displaced P t N g d) (R.displaced P t N g d') ≤ C * B.modulus (‖B.radix ^ t‖ * ε) := by
  rw [AdicRep.Reader.displaced, AdicRep.Reader.displaced, EuclideanCone.dist_smul_smul]
  refine mul_le_mul hC (P.dist_reading_le (R.fills_displaced le g d) (R.fills_displaced le g d') fun x => ?_)
    dist_nonneg ((R.weight g).2.trans hC)
  obtain ⟨y, eq, small⟩ := near x.2
  rw [sub_sub_sub_cancel_left, eq, add_sub_cancel_left]
  exact (B.len_toTorus_le t y).trans (norm_mul_le_of_le le_rfl small)

theorem exists_perm (P : Points) [P.Descends] (le : t ≤ N) (w : 𝒮 → L.Reg N) :
    ∃ σ : Equiv.Perm (L.Reg N × 𝒮), ∀ g d, P.relabel σ (R.displaced P t N g d) =
      R.displaced P t N g fun z => d z + B.read N (R.form g) (w z) := by
  refine ⟨Equiv.prodCongrLeft fun z => Equiv.addRight (w z), fun g d => ?_⟩
  rw [AdicRep.Reader.displaced, AdicRep.Reader.displaced, P.relabel_smul]
  exact congrArg _ (P.relabel_reading_eq (R.fills_displaced le g d) _ fun ⟨f, z⟩ => by simp)

variable {R} in
theorem exists_vector {ι β a} (h : R.IsRealVector W ι β a) : ∃ (c : ℝ≥0) (C : ℕ), ∀ (N : ℕ) (γ : Γ) (j : ℂ),
    ∃ w : L.Reg N, ∀ {p φ}, W.IsFrob p φ → ∃ y, B.read N (R.form (γ * φ)) w =
      B.toTorus (Pi.single ι (j * (p : ℝ) ^ β • a (γ * φ) p)) + B.toTorus y ∧ ‖y‖ ≤ c * (p : ℝ) ^ C / 2 ^ N := by
  replace h := h.mem_span
  induction h using Submodule.span_induction with
  | mem a h =>
    obtain ⟨e, C, h⟩ := h
    refine ⟨⟨_, B.radius_pos.le⟩, C, fun N γ j => ?_⟩
    obtain ⟨k, hk⟩ : ∃ k, ‖B.radix ^ N * Pi.single ι j - B.emb k‖ ≤ B.radius := ⟨_, B.norm_sub_floor_le _⟩
    refine ⟨Submodule.Quotient.mk (algebraMap _ B.Adic k • L.ρ γ e), fun {p φ} hφ => ?_⟩
    obtain ⟨n, eq, size, value⟩ := h hφ γ
    refine ⟨(B.emb k - B.radix ^ N * Pi.single ι j) * B.emb n / B.radix ^ N, ?_, ?_⟩
    · rw [B.read_mk, LinearMap.map_smul, ← eq, smul_eq_mul, ← map_mul, B.frac_algebraMap, ← map_add, ← value,
        Pi.single_mul_left, map_mul]
      congr 1
      ext w
      have := B.radix_ne_zero w
      simp only [Pi.div_apply, Pi.mul_apply, Pi.add_apply, Pi.sub_apply, Pi.pow_apply]
      field_simp
      ring
    · rw [norm_sub_rev] at hk
      exact (B.norm_div_radix_pow_le _ N).trans (div_le_div_of_nonneg_right (norm_mul_le_of_le hk size) (by positivity))
  | zero => exact ⟨0, 0, fun N γ j => ⟨0, fun _ => ⟨0, by simp⟩⟩⟩
  | add a a' _ _ h h' =>
    obtain ⟨c, C, h⟩ := h
    obtain ⟨c', C', h'⟩ := h'
    refine ⟨c + c', C + C', fun N γ j => ?_⟩
    obtain ⟨w, h⟩ := h N γ j
    obtain ⟨w', h'⟩ := h' N γ j
    refine ⟨w + w', fun {p φ} hφ => ?_⟩
    obtain ⟨y, eq, le⟩ := h hφ
    obtain ⟨y', eq', le'⟩ := h' hφ
    have one : (1 : ℝ) ≤ p := mod_cast (W.prime_of_isFrob hφ).one_le
    refine ⟨y + y', ?_, (norm_add_le_of_le le le').trans ?_⟩
    · simp only [map_add, eq, eq', Pi.add_apply, smul_add, mul_add, Pi.single_add]
      abel
    · rw [NNReal.coe_add, add_mul, add_div]
      gcongr <;> first | exact one | omega
  | smul k a _ h =>
    obtain ⟨c, C, h⟩ := h
    refine ⟨c, C, fun N γ j => ?_⟩
    simpa only [Pi.smul_apply, smul_eq_mul, mul_smul_comm, mul_assoc] using h N γ (j * k)

variable (W 𝒮) in
theorem eventually_isMarking (t m : ℕ) [NeZero m] : ∀ᶠ C : ℝ in atTop, ∀ (S : W.Stage) {N : ℕ}, t ≤ N →
    S.level ≤ L.kernel N → ∀ d : Fin m → Γ ⧸ L.coarse → 𝒮 → B.Torus,
    IsMarking S.toPoints S.level (C * (N + 2)) (C * (N + 2))
      fun u g => R.displaced S.toPoints t N g (d (cellOf m u) g) := by
  obtain ⟨C₁, index⟩ := L.log_index_kernel_le
  obtain ⟨C₂, weight⟩ := R.exists_weight_le
  obtain ⟨C₃, one, tame⟩ := B.exists_isTame_reading
  filter_upwards [eventually_ge_atTop 2, eventually_ge_atTop (C₁ : ℝ), eventually_ge_atTop (L.coarse.index : ℝ),
    eventually_ge_atTop ((1 + C₂) ^ 2 * (C₃ * (t + 1)) : ℝ), eventually_ge_atTop (m : ℝ)]
    with C h₀ h₁ h₂ h₃ h₄ S N le level d
  have big : C ≤ C * (N + 2) := le_mul_of_one_le_right (by positivity) (by linarith [N.cast_nonneg (α := ℝ)])
  have move {k} (hk : k ∈ L.coarse) (i) (g : Γ) : R.displaced S.toPoints t N (k * g) (d i (k * g : Γ)) =
      S.relabel ((L.act N k).prodCongr (.refl 𝒮)) (R.displaced S.toPoints t N g (d i g)) := by
    rw [QuotientGroup.mk_mul, (QuotientGroup.eq_one_iff k).2 hk, one_mul, R.displaced_mul _ le hk]
  refine ⟨h₀.trans big, le_rfl, log_le_self (by positivity),
    ⟨L.kernel N, inferInstance, level, (index N).trans (by gcongr; norm_num), fun k hk u g => ?_⟩,
    ⟨L.coarse, level.trans (L.kernel_le_coarse N), h₂.trans big, fun k hk => ⟨_, fun u g => move hk _ g⟩⟩,
    fun u g => ((tame S.toPoints (R.fills_displaced le g _)).smul _).mono (le_trans ?_ (h₃.trans big)),
    univ.image fun i : Fin m => ((i : ℕ) : ℝ) / m, le_trans (mod_cast card_image_le.trans_eq (card_fin m)) (h₄.trans big),
    fun u u' hu le hu' jumps g => ?_⟩
  · rw [move (L.kernel_le_coarse N hk), L.act_eq_one hk]
    exact S.relabel_refl _
  · gcongr
    exact_mod_cast weight g
  · rw [cellOf_eq hu le hu' fun i => jumps _ (mem_image_of_mem _ (mem_univ i)), dist_self, zero_pow four_ne_zero]
    exact mul_nonneg (by positivity) (sub_nonneg.2 le)

theorem norm_centre_level_le (S : W.Stage) (le : t ≤ N) (hC : ∀ g, (R.weight g : ℝ) ≤ C) (d : ℝ → Γ → 𝒮 → B.Torus)
    (hb : 0 < b) (y : ℝ) (γ : Γ) : ‖S.centre (fun u g => R.displaced S.toPoints t N g (d u g)) b (exp y) γ‖ ≤
      ‖S.centre (fun u g => R.displaced S.toPoints t t g (d u g)) b (exp y) γ‖ + 4 * (C * B.error 0) := by
  have nonneg : 0 ≤ C := (R.weight 1).2.trans (hC 1)
  obtain ⟨e, he⟩ : ∃ e : (L.Reg t × 𝒮) × L.Reg (N - t) ≃ L.Reg N × 𝒮,
      ∀ x, e x = (B.join L.M le (x.1.1, x.2), x.1.2) :=
    ⟨Equiv.trans ⟨fun x => ((x.1.1, x.2), x.1.2), fun x => ((x.1.1, x.2), x.1.2), fun _ => rfl, fun _ => rfl⟩
      ((B.join L.M le).prodCongr (.refl 𝒮)), fun _ => rfl⟩
  have near (g) (h : 𝒮 → B.Torus) :
      dist (S.relabel e.symm (R.displaced S.toPoints t N g h) ∔ R.weight g • S.sum 0 (S.whole _))
        (S.sum (R.displaced S.toPoints t t g h) 0 ∔ R.weight g • S.sum 0 (S.whole _)) ≤ C * B.error 0 := by
    have key := S.dist_reading_add_coneAdd_le (R.fills_displaced (le_refl t) g h) le_rfl
      fun f : L.Reg (N - t) => B.read N (R.form g) (Submodule.Quotient.mk f.out)
    have eq : S.sum (R.displaced S.toPoints t t g h) 0 ∔ R.weight g • S.sum 0 (S.whole (L.Reg (N - t))) =
        R.weight g • S.sum (S.reading t fun x : L.Reg t × 𝒮 => B.read t (R.form g) x.1 - h x.2) (S.whole _) := by
      simp only [S.smul_sum, S.sum_coneAdd_sum, EuclideanCone.smul_zero, EuclideanCone.coneAdd_zero,
        EuclideanCone.zero_coneAdd, AdicRep.Reader.displaced]
    rw [eq, AdicRep.Reader.displaced, S.relabel_smul, ← EuclideanCone.smul_coneAdd, EuclideanCone.dist_smul_smul,
      S.relabel_reading (R.fills_displaced le g h)]
    refine mul_le_mul (hC g) ?_ dist_nonneg nonneg
    simpa only [Equiv.symm_symm, he, B.join_apply, map_add, B.read_levelChange₃ le, add_sub_right_comm, Nat.sub_self]
      using key
  have height {x : S.Point (L.Reg (N - t))} (h : S.HeightLE x 0) :
      S.HeightLE (S.sum (0 : S.Point (L.Reg t × 𝒮)) x) 0 := by
    simpa only [add_zero] using S.height_sum S.height_zero h
  have key := ((S.isBarycentre_centre_exp (fun u g => R.displaced S.toPoints t N g (d u g)) hb y γ).relabel
    e.symm).norm_le_degenerate (a := fun _ v => R.weight (γ⁻¹ * S.frob v))
    (S.isBarycentre_centre_exp (fun u g => R.displaced S.toPoints t t g (d u g)) hb y γ).sum_zero
    (height (S.height_whole _)) (height (S.height_neg _))
    (by simp [EuclideanCone.IsOpposite, S.sum_coneAdd_sum]) (fun _ _ _ => by simp [EuclideanCone.Splits])
    (integral_window_le (mul_nonneg nonneg (B.error_nonneg 0)) fun _ _ _ => near _ _)
    fun _ _ _ => S.height_relabel (R.height_displaced S.toModel le _ _) _
  rwa [S.norm_relabel, S.norm_sum_zero] at key

theorem norm_centre_undisplaced (S : W.Stage) (le : t ≤ N) (hb : 0 < b) (y : ℝ) (γ : Γ) :
    ‖S.centre (fun _ g => R.displaced S.toPoints t N g fun _ : 𝒮 => 0) b (exp y) γ‖ = ‖R.box S t N b (exp y) γ‖ := by
  simp only [R.displaced_zero _ le]
  rw [(S.isBarycentre_centre_exp (fun _ g => S.sum (R.mark S.toPoints t N g) (0 : S.Point 𝒮)) hb y γ).unique
    (R.isBarycentre_box S t N hb (exp_pos y) γ).sum_zero, S.norm_sum_zero]

end FontaineMazurTheory.Boxes.Walk
