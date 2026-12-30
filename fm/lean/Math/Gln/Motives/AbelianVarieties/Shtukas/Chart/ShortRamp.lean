import Gln.Motives.AbelianVarieties.Shtukas.Chart.ShortChart
import Gln.Motives.AbelianVarieties.Shtukas.Chart.Ramp
open scoped FiniteCoverTheory.Flags

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace ShtukaTheory.Short
open FiniteCoverTheory.Flags hiding dist_sq_eq gap_dil displ_second clip_apply₂ step_eq_top step_eq_bot inf_apply_le_add_apply gap_eq_integral d1_eq_integral len_eq_integral pair_eq_integral pair_indic Steps clamp quadrilateral d1_sq_le dist_sq_le_d1 dist_sq_eq_calls excess_add_add_le pair_supermodular dist_sq_clamp tendsto_truncation excess_map_add_independent_of_capped
open AbelianMotives.Flags QuotientAddGroup

variable {X X' J : Type} [AddCommGroup X] [AddCommGroup X']

variable (X) in
def mul (N : ℕ) : AddSubgroup X := (N • AddMonoidHom.id X).range

theorem mem_mul {N : ℕ} {x : X} : x ∈ mul X N ↔ ∃ y, N • y = x := Iff.rfl

theorem mul_anti (L : ℕ) : Antitone fun i => mul X (L ^ i) := antitone_nat_of_succ_le fun i => by
  rintro _ ⟨y, rfl⟩
  exact ⟨L • y, by simp [pow_succ, mul_smul]⟩

theorem map_mul (e : X ≃+ X') (N : ℕ) : (mul X N).map e.toAddMonoidHom = mul X' N := by
  ext x
  simp [mem_mul, e.surjective.exists]

theorem prod_mul (N : ℕ) : (mul X N).prod (mul X' N) = mul (X × X') N := by
  ext x
  simp [mem_mul, AddSubgroup.mem_prod, Prod.ext_iff]

variable [Finite X] [Finite X']

theorem stage {S T : System} (f : S.Hom T) {j : X →+ X'} {r : X' →+ X} (h : ∀ x, r (j x) = x) (N : ℕ) (y : S.Flag X) :
    dist (T.quot (mul X' N) + f.flag (S.along j y)) (T.quot (j.range ⊔ mul X' N)) ≤
      ‖f.flag y + T.quot (mul X N)‖ := by
  obtain ⟨e, he, al⟩ := exists_along j r h
  set K := X' ⧸ j.range
  have zero (u : T.Flag X) : GaussianFoundations.Flag.pair (T.oplus u 0) (T.oplus 0 (T.quot (mul K N))) = 0 := by
    rw [← T.pair_move (.prodComm _ _), T.oplus_comm, T.oplus_comm, GaussianFoundations.Flag.pair_comm, pair_of_indep (T.total_eq _)]
    · simp
    intro s t
    rw [← f.flag_quot, T.cut_oplus_zero, T.cut_zero_oplus, f.cut_flag]
    exact (f.indep _ _).trans (congrArg₂ _ (((T.embed_inl K X).scales.rk_eq _).trans ((one_mul _).trans (f.len_sub _))).symm
      (((T.embed_inr K X).scales.rk_eq _).trans (one_mul _)).symm)
  have sum : (T.oplus (f.flag y) (0 : T.Flag K) + T.oplus (T.quot (mul X N)) 0) =
      T.oplus (f.flag y + T.quot (mul X N)) 0 := by
    simp only [T.oplus_zero]
    exact ((T.embed_inl X K).map_add _ _).symm
  have rot : Rotates (T.oplus (f.flag y) 0) (T.oplus (T.quot (mul X N)) 0) (T.oplus 0 (T.quot (mul K N))) := by
    rw [Rotates, sum, zero, zero, zero, add_zero]
  have b : j.range ⊔ mul X' N = ((⊤ : AddSubgroup X).prod (mul K N)).map e.toAddMonoidHom := by
    refine le_antisymm (sup_le ?_ ?_) ?_
    · rintro _ ⟨x, rfl⟩; exact ⟨(x, 0), ⟨trivial, zero_mem _⟩, he x⟩
    · rw [← map_mul e, ← prod_mul]; exact AddSubgroup.map_mono (AddSubgroup.prod_mono le_top le_rfl)
    · rintro _ ⟨⟨x, _⟩, ⟨-, k, rfl⟩, rfl⟩
      refine AddSubgroup.mem_sup.2 ⟨_, ⟨x, rfl⟩, _, mem_mul.2 ⟨e (0, k), rfl⟩, ?_⟩
      rw [← he, ← map_nsmul, ← map_add]; simp
  rw [b, ← map_mul e, ← prod_mul, ← T.move_quot, ← T.move_quot, ← T.oplus_quot, ← T.oplus_quot, f.flag_along, al,
    ← T.move_add₃, T.dist_move, T.quot_top, FiniteCoverTheory.Flags.coneAdd_comm₂, T.oplus_eq_add₂ (T.quot _), ← rot.assoc, sum, ← T.oplus_eq_add₂]
  exact (T.dist_oplus_le _ _ _ _).trans (by rw [dist_self, add_zero]; exact (FiniteCoverTheory.Flags.norm_eq_dist _).ge)

theorem two_stages {L : Type*} [CompleteLattice L] [GaussianFoundations.RankLattice L] [CompleteSpace L] (Λ x a Q : GaussianFoundations.Flag L) {κ : ℝ} (pos : 0 < κ) (le : ‖x‖ ≤ κ) :
    dist (((1 + κ⁻¹ : ℝ) • (((κ : ℝ) • Λ) + x)) + a) ((((κ : ℝ) • Λ) + x) + Q) ≤ 1 + dist (Λ + a) Q := by
  have i := (inv_pos.2 pos).le
  rw [GaussianFoundations.Flag.add_smul _ zero_le_one i, (rotates_dil _ a 1 κ⁻¹).assoc, GaussianFoundations.Flag.one_smul]
  refine (dist_coneAdd_le₂ _ _ _ _).trans ?_
  rw [dist_self, zero_add]
  refine (dist_triangle _ (Λ + a) _).trans (add_le_add ((dist_coneAdd_le₂ _ _ _ _).trans ?_) le_rfl)
  rw [dist_self, add_zero, flag_smul_add, inv_dil_dil pos, dist_add_left_eq_norm, GaussianFoundations.Flag.norm_smul _ i]
  exact inv_mul_le_one_of_le₀ le pos.le

theorem dist_sup_le (T : System) {N M : ℕ} {A : AddSubgroup X} (lo : mul X (N * M) ≤ A) (hi : A ≤ mul X N) (B : AddSubgroup X) :
    dist (T.quot (B ⊔ A)) (T.quot (B ⊔ mul X N)) ≤ √(Real.log (mul X M).index) := by
  have le : B ⊔ A ≤ B ⊔ mul X N := sup_le_sup_left hi B
  have e : (B ⊔ A).relIndex (B ⊔ mul X N) = ((B ⊔ A).comap (N • .id X)).index := by
    rw [AddSubgroup.index_comap, ← AddSubgroup.relIndex_sup_left (N • AddMonoidHom.id X).range, sup_assoc]
    congr 2
    exact (sup_of_le_right hi).symm
  have pos (H : AddSubgroup X) : (0 : ℝ) < H.index := Nat.cast_pos.2 (Nat.pos_of_ne_zero H.index_ne_zero_of_finite)
  refine Real.le_sqrt_of_sq_le ?_
  rw [T.dist_quot_sq, inf_of_le_left le, sup_of_le_right le, ← AddSubgroup.relIndex_mul_index le, e, Nat.cast_mul,
    Real.log_mul (pos _).ne' (pos _).ne', add_sub_cancel_right]
  refine Real.log_le_log (pos _) (Nat.cast_le.2 (AddSubgroup.index_antitone ?_))
  rintro _ ⟨x, rfl⟩
  exact AddSubgroup.mem_sup_right (lo ⟨x, by simp [mul_smul]⟩)

theorem exists_short_rampFunction [Fintype J] (S : System) {g : J → X →+ X'} {L t e : ℕ} (free : Free g (mul X (L ^ (t - e))))
    (cover : mul X' (L ^ e) ≤ span g ⊤) {K : ℝ} (hK : √(Real.log (mul X' (L ^ e)).index) ≤ K) :
    ∃ (ι : Type) (_ : Fintype ι) (q : ι → Setoid X') (ρ : ι → ℝ) (c : J → ι → ℝ), IsChart q ∧
      (∀ (p : J → ℝ) (a : ℝ), 0 ≤ a → (∀ j, |p j| ≤ a) →
        ‖S.chart q (∑ j, p j • c j)‖ ≤ a * (‖S.quot (mul X' (L ^ t))‖ + 2 * K)) ∧
      ∀ (T : System) (f : S.Hom T) (j : J) (φ : X →+ X') (r : X' →+ X) (y : S.Flag X), (∀ x, r (φ x) = x) →
        Near g (fun i => mul X (L ^ i)) φ j →
        dist (T.chart q ρ + f.flag (S.along φ y) : GaussianFoundations.Flag _) (T.chart q ρ + T.chart q (c j) : GaussianFoundations.Flag _) ≤
          ‖((f.flag y + T.quot (mul X (L ^ t)) : GaussianFoundations.Flag _) : GaussianFoundations.Flag _)‖ + (4 * K + 2) := by
  classical
  set m := t - e
  have anti := mul_anti (X := X) L
  obtain ⟨ι, _, q, hq, hD, s, u, hs, sub, disj, hB⟩ := exists_chart anti free
  let D i := span g (mul X (L ^ i))
  have antiD : Antitone D := (span_mono g).comp_antitone anti
  have near (T : System) (B : AddSubgroup X') : dist (T.quot (B ⊔ D m)) (T.quot (B ⊔ mul X' (L ^ t))) ≤ 2 * K := by
    have a := dist_sup_le T (N := L ^ m) (M := L ^ e) (A := D m) (by
      rintro _ ⟨x, rfl⟩
      obtain ⟨p, -, h⟩ := mem_span.1 (cover (mem_mul.2 ⟨x, rfl⟩))
      exact mem_span.2 ⟨fun j => L ^ m • p j, fun j => ⟨_, rfl⟩, by simp [← Finset.smul_sum, h, mul_smul]⟩) (by
      intro _ h
      obtain ⟨p, hp, rfl⟩ := mem_span.1 h
      exact sum_mem fun j _ => let ⟨x, e⟩ := mem_mul.1 (hp j); mem_mul.2 ⟨g j x, by rw [← e, map_nsmul]⟩) B
    have b := dist_sup_le T (N := L ^ m) (M := L ^ e) (A := mul X' (L ^ t))
      (by rw [← pow_add]; exact mul_anti L (by omega)) (mul_anti L (by omega)) B
    linarith [dist_triangle_right (T.quot (B ⊔ D m)) (T.quot (B ⊔ mul X' (L ^ t))) (T.quot (B ⊔ mul X' (L ^ m)))]
  have near₀ (T : System) : dist (T.quot (D m)) (T.quot (mul X' (L ^ t))) ≤ 2 * K := by simpa using near T ⊥
  have quot (T : System) {B s} (h : leftRel B = joint q s) : T.quot B = T.chart q (s.indicator 1) := by
    rw [Spaces.quot, h, T.read_joint hq]
  have rampEq (k) (le : k ≤ m + 1) : ∃ ρ, ∀ T : System, T.quotientFlagSum D k = T.chart q ρ := by
    induction k with
    | zero => exact ⟨0, fun T => (T.chart_zero hq).symm⟩
    | succ k ih =>
      obtain ⟨ρ, h⟩ := ih (by omega)
      obtain ⟨s, hs⟩ := hD k (by omega)
      exact ⟨_, fun T => by rw [Spaces.quotientFlagSum, h, quot T hs, T.chart_add_chart₂ hq]⟩
  obtain ⟨ρ, hρ⟩ := rampEq _ le_rfl
  set κ : ℝ := (m + 1 : ℕ) * √(Real.log (Nat.card X')) + 1
  have pos : 0 < κ := by positivity
  refine ⟨ι, inferInstance, q, (1 + κ⁻¹) • (κ • s.indicator 1 + ρ), fun j => -(u j).indicator 1, hq, fun p a ha le => ?_,
    fun T f j φ r y retr nr => ?_⟩
  · refine le_trans (b := a * ‖S.quot (D m)‖) ((sq_le_sq₀ (GaussianFoundations.Flag.norm_nonneg _) (mul_nonneg ha (GaussianFoundations.Flag.norm_nonneg _))).1 ?_)
      (mul_le_mul_of_nonneg_left ?_ ha)
    · rw [mul_pow, quot S hs, S.size_chart_sq hq, S.size_chart_sq hq, Finset.mul_sum]
      refine Finset.sum_le_sum fun k _ => ?_
      rw [← mul_assoc, Finset.sum_apply]
      refine mul_le_mul_of_nonneg_right ?_ (ent_nonneg _)
      by_cases h : ∃ j, k ∈ u j
      · obtain ⟨j, h⟩ := h
        rw [Fintype.sum_eq_single j fun j' ne => by simp [show k ∉ u j' from fun h' => ne (disj _ _ _ h' h)]]
        simpa [h, sub j h] using pow_le_pow_left₀ (abs_nonneg _) (le j) 2
      · rw [Finset.sum_eq_zero fun j _ => by simp [not_exists.1 h j], zero_pow two_ne_zero]
        positivity
    · linarith [(le_abs_self _).trans ((abs_size_sub _ _).trans (near₀ S))]
  have eρ : T.chart q ((1 + κ⁻¹) • (κ • s.indicator 1 + ρ)) = ((1 + κ⁻¹ : ℝ) • (((κ : ℝ) • T.quot (D m) : GaussianFoundations.Flag _) + T.quotientFlagSum D (m + 1) : GaussianFoundations.Flag _) : GaussianFoundations.Flag _) := by
    rw [quot T hs, hρ, T.dil_chart hq _ pos.le, T.chart_add_chart₂ hq, T.dil_chart hq _ (by positivity)]
  have le : ‖(T.quotientFlagSum D (m + 1) : GaussianFoundations.Flag _)‖ ≤ κ := (T.norm_ramp_le D _).trans (by linarith)
  have top : mul X (L ^ 0) = ⊤ := eq_top_iff.2 fun x _ => ⟨x, by simp⟩
  have inside {φ} (h : Near g (fun i => mul X (L ^ i)) φ j) : D 0 ⊔ (φ.range ⊔ D m) = D 0 :=
    sup_of_le_left (sup_le (by rintro _ ⟨x, rfl⟩; exact h.mem anti ⟨x, by simp⟩) (antiD m.zero_le))
  have same := T.add_ramp_add_quot_congr (A := .range D) (y := ((κ : ℝ) • T.quot (D m) : GaussianFoundations.Flag _)) (D := D) (m := m) (B := φ.range ⊔ D m)
    (B' := (g j).range ⊔ D m) antiD.isChain_range ((System.OnChain.quot (Set.mem_range_self m)).smul κ) (fun i _ => ⟨i, rfl⟩) antiD
    ((inside nr).trans (inside (near_self _ j)).symm) (by rw [inf_of_le_left le_sup_right, inf_of_le_left le_sup_right])
    fun i lt => (nr.graded anti top free lt).trans ((near_self _ j).graded anti top free lt).symm
  have one := two_stages (T.quot (D m)) _ (f.flag (S.along φ y)) (T.quot (φ.range ⊔ D m)) pos le
  have two := two_stages (T.quot (D m)) _ (T.chart q (-(u j).indicator 1)) (T.quot ((g j).range ⊔ D m)) pos le
  have exact : (T.quot (D m) + T.chart q (-(u j).indicator 1) : GaussianFoundations.Flag _) = T.quot ((g j).range ⊔ D m) := by
    rw [quot T hs, quot T (hB j), T.chart_add_chart₂ hq, Set.indicator_sdiff (sub j), sub_eq_add_neg]
  rw [exact, dist_self, ← same] at two
  have first := dist_triangle4 (T.quot (D m) + f.flag (S.along φ y) : GaussianFoundations.Flag _) (T.quot (mul X' (L ^ t)) + f.flag (S.along φ y) : GaussianFoundations.Flag _)
    (T.quot (φ.range ⊔ mul X' (L ^ t))) (T.quot (φ.range ⊔ D m))
  have a := dist_coneAdd_le₂ (T.quot (D m)) (f.flag (S.along φ y)) (T.quot (mul X' (L ^ t))) (f.flag (S.along φ y))
  rw [dist_self] at a
  rw [eρ]
  refine (dist_triangle_right _ _ ((((κ : ℝ) • T.quot (D m) : GaussianFoundations.Flag _) + T.quotientFlagSum D (m + 1) : GaussianFoundations.Flag _) + T.quot (φ.range ⊔ D m) : GaussianFoundations.Flag _)).trans ?_
  linarith [stage f retr (L ^ t) y, near₀ T, (dist_comm _ _).trans_le (near T φ.range)]

end ShtukaTheory.Short
