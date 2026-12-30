import Gln.GaussianModel.SteinbergRankThree.Frames.TightSystems.Defs
import Gln.GaussianModel.SteinbergRankThree.Frames.Inclusions.ConstantMaps

noncomputable section

namespace SteinbergRankThree.Surface.Var
open GaussianFoundations GaussianFoundations.Galois Lin.Sub Maass Filter Topology MeasureTheory

variable {Ω : Lin} [Tensor Ω] [Complete Ω] [IsRich Ω] {G : HaarGroup} {P : Type} [MulAction G P] {S : Surface Ω G P} {v : S.Var}
  {T : Frame Ω G P} {E E' α β ψ : Profile G} {N A B N' A' B' C Q : Ω.Sub Unit} {X Y Z X' Y' Z' : Sys Ω} {ε δ w σ τ : ℝ}
  {f : Ω.Map Unit Unit}

variable (v) in
def truncatedJetRankCost (E : Profile G) (τ : ℝ) (N A : Ω.Sub Unit) : ℝ := ∫ σ in 0..τ, exc N (v.shade E σ (N ⊓ A))

variable (v) in
def normalisedTruncatedJetCostRank (E : Profile G) (τ : ℝ) (X : Sys Ω) : ℝ := v.truncatedJetRankCost E τ X.source X.kernel / X.rank

section
variable (e : S.IsCell E) (n : v.const N) (a : v.field A)
include e a

theorem integrable_corank (N : Ω.Sub Unit) (σ τ) : IntervalIntegrable (fun t => exc N (v.shade E t A)) volume σ τ :=
  Antitone.intervalIntegrable fun _ _ l => excess_mono₃ le_rfl (v.monotone_shade e a l)

include n

theorem acts_inf_source (l : C ≤ N) : v.acts E C (N ⊓ A) = v.acts E C A := by
  have m := v.const_le n
  have h := v.acts_sup_add_inf e m a C C
  rw [inf_idem, v.acts_const_right e n, excess_eq_zero₂.2 l] at h
  exact le_antisymm (by linarith [v.acts_nonneg E (C ⊔ C) (N ⊔ A)]) (v.acts_mono e a (v.field.inf m a) le_rfl inf_le_right)

theorem truncatedJetRankCost_le (t : τ ∈ Set.Icc 0 1) (C) : v.truncatedJetRankCost E τ N A ≤ τ * exc N C + v.acts E C A := by
  have b := v.field.inf (v.const_le n) a
  have i := integrable_corank e b
  calc _ ≤ ∫ σ in 0..τ, (exc N C + exc (N ⊓ C) (v.shade E σ (N ⊓ A))) :=
        intervalIntegral.integral_mono t.1 (i ..) (intervalIntegrable_const.add (i ..)) fun σ =>
          (excess_triangle₄ N (N ⊓ C) _).trans (by simp [excess_eq_rank_sub_rank_inf₂ N])
    _ ≤ _ := by
      rw [intervalIntegral.integral_add intervalIntegrable_const (i ..), intervalIntegral.integral_const, sub_zero, smul_eq_mul]
      grw [intervalIntegral.integral_mono_interval le_rfl t.1 t.2 (.of_forall fun _ => exc_nonneg ..) (i ..), v.integral_excess_shade_le e b,
        acts_inf_source e n a inf_le_left, v.acts_mono e a a (inf_le_right : N ⊓ C ≤ C) le_rfl]

theorem truncatedJetRankCost_eq (t : τ ∈ Set.Ico 0 1) :
    v.truncatedJetRankCost E τ N A = τ * exc N (v.shade E τ (N ⊓ A)) + v.acts E (v.shade E τ (N ⊓ A)) A := by
  have b := v.field.inf (v.const_le n) a
  have i := integrable_corank e b
  have m := v.monotone_shade e b
  have l := v.shade_le_const e b n inf_le_left t.2
  rw [← acts_inf_source e n a l, v.acts_shade e b, ← intervalIntegral.integral_add_adjacent_intervals (i _ 0 τ) (i _ τ 1),
    intervalIntegral.integral_congr (a := τ) (g := fun _ => 0) fun σ s => excess_eq_zero₂.2 (m (Set.uIcc_of_le t.2.le ▸ s).1),
    intervalIntegral.integral_congr (a := 0) (g := fun σ => exc N (v.shade E σ (N ⊓ A)) - exc N (v.shade E τ (N ⊓ A))),
    intervalIntegral.integral_sub (i ..) intervalIntegrable_const]
  · simp [truncatedJetRankCost]
  · intro σ s
    have k : v.shade E σ _ ≤ v.shade E τ _ := m (Set.uIcc_of_le t.1 ▸ s).2
    simp only [excess_of_ge₂ k, excess_of_ge₂ l, excess_of_ge₂ (k.trans l)]; ring

theorem truncatedJetRankCost_one : v.truncatedJetRankCost E 1 N A = exc N A := by
  have b := v.field.inf (v.const_le n) a
  rw [truncatedJetRankCost, intervalIntegral.integral_congr_Ioo_of_le zero_le_one fun σ s => excess_of_ge₂ (v.shade_le_const e b n inf_le_left s.2),
    intervalIntegral.integral_sub intervalIntegrable_const (Monotone.intervalIntegrable fun _ _ l => rk_mono (v.monotone_shade e b l)),
    v.integral_rk_shade e b]
  simp [excess_eq_rank_sub_rank_inf₂]

theorem normalisedTruncatedJetCostRank_sys (τ) : v.normalisedTruncatedJetCostRank E τ (sys N A) = v.truncatedJetRankCost E τ N A / exc N A := by
  obtain ⟨g, s, k⟩ := Sys.exists_perm N A
  have i : perm g N ⊓ perm g A = perm g (N ⊓ A) := by simp
  simp only [normalisedTruncatedJetCostRank, truncatedJetRankCost, Sys.rank_sys, s, k, i, v.shade_perm e (v.field.inf (v.const_le n) a)]
  simp

theorem truncatedJetRankCost_inf (q : v.const Q) {R} (oN : On R N) (oA : On R A) (o : On Rᶜ Q) (t : τ ∈ Set.Icc 0 1) :
    v.truncatedJetRankCost E τ (N ⊓ Q) A = v.truncatedJetRankCost E τ N A * rk Q := by
  have b := v.field.inf (v.const_le n) a
  have r := (On R).inf oN oA
  rw [truncatedJetRankCost, truncatedJetRankCost, ← intervalIntegral.integral_mul_const, inf_right_comm]
  refine intervalIntegral.integral_congr_Ioo_of_le t.1 fun σ s => ?_
  have h := v.shade_inf_pow e b q (On.indep_compl r o) (s.2.trans_le t.2)
  have k := excess_inf_sup_of_on_compl₂ oN (v.on_shade e b r σ) o (On _).bot
  simp only [pow_unit, sup_bot_eq, excess_bot₂] at h k
  simp only [h, ← k, excess_eq_rank_sub_rank_inf₂ (N ⊓ Q)]
  congr 2; order

theorem le_truncatedJetRankCost_add_dist (n' : v.const N') (a' : v.field A') (c : v.const f.graph) (t : τ ∈ Set.Ico 0 1) :
    v.truncatedJetRankCost E τ N A + τ * (exc N' (v.shade E τ (N' ⊓ A')) - exc (f.image N) (v.shade E τ (N' ⊓ A'))) ≤
      v.truncatedJetRankCost E τ N' A' + dist (N ⊓ A) (N ⊓ f.preimage A') := by
  rw [truncatedJetRankCost_eq e n' a' t, Including.excess_image_eq_excess_preimage₄]
  generalize v.shade E τ (N' ⊓ A') = C
  have b : v.field (f.preimage A') := Class.HasMap.preimage (v.const_le c) a'
  have h := truncatedJetRankCost_le e n a ⟨t.1, t.2.le⟩ (N ⊓ f.preimage C)
  have k := (le_abs_self _).trans (v.abs_acts_sub_le e (v.field.inf (v.const_le n) a) (v.field.inf (v.const_le n) b) (N ⊓ f.preimage C) (N ⊓ f.preimage C))
  rw [acts_inf_source e n a inf_le_left, acts_inf_source e n b inf_le_left, v.acts_preimage e a' c, dist_self] at k
  rw [Hulls.excess_inf_right_of_le₂ le_rfl] at h
  linarith [v.acts_mono e a' a' (f.gc.l_le (inf_le_right : N ⊓ f.preimage C ≤ _)) le_rfl]

end

omit [IsRich Ω] in
theorem exists_apart_const (X : Sys Ω) (q : v.const Q) :
    ∃ (N A C : Ω.Sub Unit) (R : Set Site), v.const C ∧ rk C = rk Q ∧ On R N ∧ On R A ∧ On Rᶜ C ∧ sys N A = X ∧ X * sys Q ⊥ = sys (N ⊓ C) A := by
  obtain ⟨N, A, C, B, R, -, n, a, c, b, rfl, h⟩ := X.exists_pair (sys Q ⊥)
  obtain ⟨g, rfl, rfl⟩ := sys_eq_iff.1 h.symm
  exact ⟨N, A, _, R, v.const.perm_mem g q, by simp, n, a, c, rfl, by rw [← h, sys_mul n a c b]; simp⟩

theorem normalisedTruncatedJetCostRank_nonneg (t : 0 ≤ τ) : 0 ≤ v.normalisedTruncatedJetCostRank E τ X :=
  div_nonneg (intervalIntegral.integral_nonneg t fun _ _ => exc_nonneg ..) X.rank_nonneg

variable (e : S.IsCell E) (x : X.Over v.const v.field)
include e x

theorem normalisedTruncatedJetCostRank_one : v.normalisedTruncatedJetCostRank E 1 X = 1 := by rw [normalisedTruncatedJetCostRank, truncatedJetRankCost_one e x.1 x.2]; exact div_self x.3.ne'

theorem normalisedTruncatedJetCostRank_le_size (t : τ ∈ Set.Icc 0 1) : v.normalisedTruncatedJetCostRank E τ X ≤ X.size / X.rank * τ := by
  have := x.3
  grw [normalisedTruncatedJetCostRank, truncatedJetRankCost_le e x.1 x.2 t ⊥, v.acts_bot e x.2, excess_bot₂, Sys.size]
  exact le_of_eq (by ring)

theorem normalisedTruncatedJetCostRank_le_one (t : τ ∈ Set.Icc 0 1) : v.normalisedTruncatedJetCostRank E τ X ≤ 1 :=
  (div_le_one x.3).2 (by simpa [v.acts_const_left e x.2 x.1, Sys.rank] using truncatedJetRankCost_le e x.1 x.2 t X.source)

theorem cost_jetEnt_eq_integral : v.jetEnt E X = ∫ τ in 0..1, v.normalisedTruncatedJetCostRank E τ X / τ := by
  refine intervalIntegral.integral_congr_Ioo_of_le zero_le_one fun τ t => ?_
  have p := t.1
  simp only [jetHull, normalisedTruncatedJetCostRank, div_right_comm _ X.rank]
  congr 1
  refine IsLeast.csInf_eq ⟨⟨v.shade E τ (X.source ⊓ X.kernel), ?_⟩, Set.forall_mem_range.2 fun C => ?_⟩
  · rw [truncatedJetRankCost_eq e x.1 x.2 ⟨p.le, t.2⟩]; field_simp
  · grw [truncatedJetRankCost_le e x.1 x.2 ⟨p.le, t.2.le⟩ C]; exact le_of_eq (by field_simp)

theorem integrable_normalisedTruncatedJetCostRank : IntervalIntegrable (fun τ => v.normalisedTruncatedJetCostRank E τ X / τ) volume 0 1 := by
  have c := (intervalIntegral.continuous_primitive (integrable_corank e (v.field.inf (v.const_le x.1) x.2) X.source) 0).div_const X.rank
  refine (intervalIntegrable_const (c := X.size / X.rank)).mono_fun' (c.measurable.div measurable_id).aestronglyMeasurable ?_
  rw [Set.uIoc_of_le zero_le_one]
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with τ t
  rw [Real.norm_of_nonneg (div_nonneg (normalisedTruncatedJetCostRank_nonneg t.1.le) t.1.le), div_le_iff₀ t.1]
  exact normalisedTruncatedJetCostRank_le_size e x ⟨t.1.le, t.2⟩

theorem normalisedTruncatedJetCostRank_mul_const (q : v.const Q) (z : Q ≠ ⊥) (t : τ ∈ Set.Icc 0 1) : v.normalisedTruncatedJetCostRank E τ (X * sys Q ⊥) = v.normalisedTruncatedJetCostRank E τ X := by
  obtain ⟨N, A, C, R, c, r, oN, oA, o, rfl, h⟩ := exists_apart_const X q
  have ⟨n, a, _⟩ := Sys.over_sys.1 x
  have k := congrArg Sys.rank h
  simp only [Sys.rank_mul, Sys.rank_sys, excess_bot₂] at k
  rw [h, normalisedTruncatedJetCostRank_sys e (v.const.inf n c) a, normalisedTruncatedJetCostRank_sys e n a, truncatedJetRankCost_inf e n a c oN oA o t, ← k, r, mul_div_mul_right]
  simpa using z

theorem normalisedTruncatedJetCostRank_le_of_into (y : Y.Over v.const v.field) (h : Into v.const ε X Y) (t : τ ∈ Set.Ico 0 1) :
    v.normalisedTruncatedJetCostRank E τ X ≤ v.normalisedTruncatedJetCostRank E τ Y + ε := by
  obtain ⟨Q, Q', N, A, N', A', f, q, q', z, z', s, s', c, l, r, d⟩ := h
  have ⟨n, a, p⟩ := Sys.over_sys.1 (s ▸ x.mul (Sys.over_const q z))
  have ⟨n', a', _⟩ := Sys.over_sys.1 (s' ▸ y.mul (Sys.over_const q' z'))
  rw [← normalisedTruncatedJetCostRank_mul_const e x q z ⟨t.1, t.2.le⟩, ← normalisedTruncatedJetCostRank_mul_const e y q' z' ⟨t.1, t.2.le⟩, ← s, ← s', normalisedTruncatedJetCostRank_sys e n a, normalisedTruncatedJetCostRank_sys e n' a', ← r,
    div_add' _ _ _ p.ne', div_le_div_iff_of_pos_right p]
  linarith [le_truncatedJetRankCost_add_dist e n a n' a' c t, mul_nonneg t.1 (sub_nonneg.2 (excess_mono₃ l (le_refl (v.shade E τ (N' ⊓ A')))))]

theorem jetEnt_le_of_into (y : Y.Over v.const v.field) (h : Into v.const 0 X Y) : v.jetEnt E X ≤ v.jetEnt E Y := by
  rw [cost_jetEnt_eq_integral e x, cost_jetEnt_eq_integral e y]
  exact intervalIntegral.integral_mono_on_of_le_Ioo zero_le_one (integrable_normalisedTruncatedJetCostRank e x) (integrable_normalisedTruncatedJetCostRank e y) fun τ t =>
    div_le_div_of_nonneg_right (by simpa using normalisedTruncatedJetCostRank_le_of_into e x y h ⟨t.1.le, t.2⟩) t.1.le

end SteinbergRankThree.Surface.Var
