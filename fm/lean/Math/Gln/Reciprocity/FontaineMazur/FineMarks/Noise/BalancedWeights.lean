import Gln.Reciprocity.FontaineMazur.FineMarks.Noise.IntegralHullLattice
import Gln.Reciprocity.FontaineMazur.Traces.PrimesInIntervals

noncomputable section

open Function Real Filter CatZeroCone EuclideanCone FontaineMazurTheory.Traces FontaineMazurTheory.Boxes
open scoped NNReal RealInnerProductSpace

namespace FontaineMazurTheory.Fine.FibrePointBoxesNoise

variable {Γ : Type} [Group Γ] {B : Base} {W : FrobeniusSetting Γ} (T : Member B W) (S : W.Stage) {k : ℕ} {b X : ℝ}

theorem eventually_mul_log_pow_le (C a : ℝ) (m : ℕ) : ∀ᶠ X : ℝ in atTop, C * (a * log X ^ 3) ^ m ≤ X := by
  filter_upwards [((isLittleO_pow_log_id_atTop (n := 3 * m)).const_mul_left (C * a ^ m)).eventuallyLE,
    eventually_ge_atTop 0] with X h nonneg
  rw [mul_pow, ← pow_mul, ← mul_assoc]
  exact (le_abs_self _).trans (h.trans_eq (abs_of_nonneg nonneg))

theorem eventually_log_pow_le (a : ℝ) (m : ℕ) : ∀ᶠ X : ℝ in atTop, (a * log X ^ 3) ^ m ≤ X := by
  simpa only [one_mul] using eventually_mul_log_pow_le 1 a m

theorem dist_smul_smul_self {Y : Type} [CatZeroCone Y] (a a' : ℝ≥0) (x : Y) :
    dist (a • x) (a' • x) = |(a - a' : ℝ)| * ‖x‖ := by
  rw [← sq_eq_sq₀ dist_nonneg (mul_nonneg (abs_nonneg _) (EuclideanCone.norm_nonneg _)), dist_sq_eq,
    inner_smul_smul, EuclideanCone.inner_self, EuclideanCone.norm_smul, EuclideanCone.norm_smul, mul_pow |_|, sq_abs]
  ring

theorem dvd_repr_sub {i : Fin T.rank} {g : Γ} (h : (T.marked i)⁻¹ * g ∈ T.coarse) (j) :
    B.gen ∣ T.basis.repr (T.ρ g T.vec) j - if i = j then 1 else 0 := by
  obtain ⟨f, eq⟩ := T.coarse_fixes _ h T.vec
  rw [← mul_inv_cancel_left (T.marked i) g, map_mul, Module.End.mul_apply, eq, map_add, ← T.basis_apply]
  simp [Finsupp.single_apply]

theorem marked_unique {i j : Fin T.rank} {g : Γ} (h : (T.marked i)⁻¹ * g ∈ T.coarse)
    (h' : (T.marked j)⁻¹ * g ∈ T.coarse) : i = j := by
  by_contra ne
  exact B.not_isUnit_gen (isUnit_of_dvd_one (by simpa [ne] using (dvd_repr_sub T h j).sub (dvd_repr_sub T h' j)))

def line (k : ℕ) (g : Γ) : AddSubgroup (T.Reg k) := (B.along k (T.ρ g T.vec)).range

structure IsBalanced (X ε : ℝ) (a : ∀ p, S.Place p → ℝ≥0) : Prop where
  semistable : ∀ k, IsSemistable S.toModel (window 1 X) a fun _ v => line T k (S.frob v)
  total : (S.integral (window 1 X) fun p v => a p v) = T.rank
  near : (S.integral (window 1 X) fun p v => |(T.elementNoiseWeight (S.frob v) - a p v : ℝ)|) ≤ ε

theorem exists_isBalanced (level : S.level ≤ T.coarse) {Λ : ℝ} (large : T.coarse.index + 2 ≤ Λ)
    (hX : Λ ^ W.chebotarev T.coarse ≤ X) : ∃ a, IsBalanced T S X (T.rank * (T.coarse.index / Λ)) a := by
  classical
  have : Nonempty (Fin T.rank) := ⟨⟨0, T.reader.rank_pos⟩⟩
  have index : (0 : ℝ) < T.coarse.index := mod_cast Nat.pos_of_ne_zero Subgroup.FiniteIndex.index_ne_zero
  let share (i) := S.integral (window 1 X) fun _ v => if (T.marked i)⁻¹ * S.frob v ∈ T.coarse then 1 else 0
  have near (i) : |share i - 1 / T.coarse.index| ≤ Λ⁻¹ := S.equidistributed _ level _ (by linarith) hX zero_le_one
  have pos (i) : 0 < share i := by
    linarith [(abs_le.1 (near i)).1, inv_strictAnti₀ index (show _ < Λ by linarith), one_div (T.coarse.index : ℝ)]
  obtain ⟨axis, h⟩ : ∃ axis : Γ → Fin T.rank, ∀ g i, (T.marked i)⁻¹ * g ∈ T.coarse → axis g = i :=
    ⟨fun g => Classical.epsilon fun i => (T.marked i)⁻¹ * g ∈ T.coarse, fun g i h =>
      marked_unique T (Classical.epsilon_spec (p := fun i => (T.marked i)⁻¹ * g ∈ T.coarse) ⟨i, h⟩) h⟩
  let a (g) : ℝ≥0 := if ∃ i, (T.marked i)⁻¹ * g ∈ T.coarse then (share (axis g))⁻¹.toNNReal else 0
  have part (F : ℝ → ℝ → ℝ) (zero : F 0 0 = 0) (i) : (S.integral (window 1 X) fun _ v =>
      if axis (S.frob v) = i then F (T.elementNoiseWeight (S.frob v)) (a (S.frob v)) else 0) =
      share i * F T.coarse.index (share i)⁻¹ := by
    rw [← S.integral_mul_const]
    refine S.integral_congr fun p _ v => ?_
    generalize S.frob v = g
    by_cases marked : ∃ i, (T.marked i)⁻¹ * g ∈ T.coarse
    · have iff : (T.marked i)⁻¹ * g ∈ T.coarse ↔ axis g = i := by grind
      simp +contextual [a, Member.elementNoiseWeight, marked, iff, (pos i).le]
    · simp [a, Member.elementNoiseWeight, not_exists.1 marked, zero]
  have all (F : ℝ → ℝ → ℝ) (zero : F 0 0 = 0) : (S.integral (window 1 X) fun _ v =>
      F (T.elementNoiseWeight (S.frob v)) (a (S.frob v))) = ∑ i, share i * F T.coarse.index (share i)⁻¹ := by
    simp [← part F zero, ← S.integral_sum]
  refine ⟨fun _ v => a (S.frob v), fun k => ?_, (all (fun _ x => x) rfl).trans (by simp [(pos _).ne']),
    (all (fun x y => |x - y|) (by simp)).trans_le ?_⟩
  swap
  · refine (Finset.sum_le_sum (g := fun _ => T.coarse.index / Λ) fun i _ => ?_).trans (by simp)
    have := pos i
    grw [div_eq_mul_inv, ← near i]
    rw [← abs_of_pos this, ← abs_mul, abs_of_pos this, ← abs_of_pos index, ← abs_mul, abs_of_pos index]
    exact le_of_eq (congrArg _ (by field_simp))
  let q := Ideal.Quotient.mk (Ideal.span {B.gen ^ k})
  obtain ⟨e, he⟩ : ∃ e : T.Reg k ≃+ (Fin T.rank → B.Adic ⧸ Ideal.span {B.gen ^ k}),
      ∀ f i, e (Submodule.Quotient.mk f) i = q (T.basis.repr f i) := by
    let F : T.M →ₗ[B.Adic] _ := .pi fun i => (Ideal.span {B.gen ^ k}).mkQ ∘ₗ T.basis.coord i
    have hF (f) : F f = fun i => q (T.basis.repr f i) := rfl
    refine ⟨((Submodule.quotEquivOfEq _ _ (Submodule.ext fun f => ?_)).trans (F.quotKerEquivOfSurjective
      ((Ideal.Quotient.mk_surjective.comp_left).comp T.basis.equivFun.surjective))).toAddEquiv, fun _ _ => rfl⟩
    rw [← Submodule.Quotient.mk_eq_zero, B.mk_eq_zero, LinearMap.mem_ker, hF, funext_iff]
    simp only [q, Pi.zero_apply, Ideal.Quotient.eq_zero_iff_dvd]
    refine ⟨by rintro ⟨f, rfl⟩; simp, fun h => ?_⟩
    choose x hx using h
    exact ⟨∑ i, x i • T.basis i, by simp only [Finset.smul_sum, smul_smul, ← hx, T.basis.sum_repr]⟩
  have nil : IsNilpotent (q B.gen) := ⟨k, by rw [← map_pow]; exact Ideal.Quotient.mk_singleton_self _⟩
  refine isSemistable_of_axes nil (fun p hp => (mem_window.1 hp).1) e (fun _ v => axis (S.frob v))
    (fun i => (part (fun _ x => x) rfl i).trans (mul_inv_cancel₀ (pos i).ne')) fun p _ v ne => ?_
  generalize S.frob v = g at *
  obtain ⟨i, hi⟩ := (ite_ne_right_iff.1 ne).1
  rw [h g i hi]
  have value (c) : e (B.along k (T.ρ g T.vec) (Submodule.Quotient.mk c)) =
      q c • fun j => q (T.basis.repr (T.ρ g T.vec) j) := funext fun j => by rw [B.along_mk, he]; simp
  refine ⟨fun j => q (T.basis.repr (T.ρ g T.vec) j), ?_,
    fun j ne => map_dvd q (by simpa [ne.symm] using dvd_repr_sub T hi j), fun x => ⟨?_, fun ⟨c, hc⟩ => ?_⟩⟩
  · obtain ⟨x, hx⟩ := dvd_repr_sub T hi i
    simpa [sub_eq_iff_eq_add.1 hx] using ((Commute.all _ (q x)).isNilpotent_mul_right nil).isUnit_add_one
  · rintro ⟨c, rfl⟩
    induction c using Base.Level.ind with | mk c => exact ⟨_, value c⟩
  · obtain ⟨c, rfl⟩ := Ideal.Quotient.mk_surjective c
    exact ⟨_, e.injective ((value c).trans hc.symm)⟩

theorem eventually_isBalanced {C : ℝ} (pos : 0 < C) :
    ∀ᶠ X in atTop, ∀ S, T.Sees S X → ∃ a, IsBalanced T S X (C * log X ^ 3)⁻¹ a := by
  filter_upwards [eventually_log_pow_le (T.coarse.index + 2 + T.rank * T.coarse.index * C) (W.chebotarev T.coarse),
    tendsto_log_atTop.eventually_ge_atTop 1] with X h one S sees
  have one : 1 ≤ log X ^ 3 := one_le_pow₀ one
  generalize log X ^ 3 = l at *
  obtain ⟨a, ha⟩ := exists_isBalanced T S sees.coarse
    (le_trans (le_add_of_nonneg_right (by positivity)) (le_mul_of_one_le_right (by positivity) one)) h
  refine ⟨a, ha.1, ha.2, ha.3.trans ?_⟩
  field_simp
  linarith [T.coarse.index.cast_nonneg (α := ℝ)]

variable {Ω : Type} [Finite Ω]

def lowerAt [Nonempty Ω] (b X : ℝ) (z : ℕ → Γ → S.Point Ω) : S.Point Ω :=
  S.barycentre (fun p v => T.elementNoiseWeight (S.frob v) • z p (S.frob v)) 1 b X

variable [AddCommGroup Ω]

structure IsOver (f : Ω →+ T.Reg k) (z : ℕ → Γ → S.Point Ω) : Prop where
  onto : Surjective f
  graph : ∀ p g, ∃ (ρ : T.Reg k →+ B.Digits k) (j : B.Digits k → Ω),
    IsGraph (line T k g) f ρ j ∧ z p g = S.noise fun x => x - j (ρ (f x))

omit [Finite Ω] in
theorem isGraph_line (g : Γ) {f : Ω →+ T.Reg k} {j : B.Digits k → Ω} (h : ∀ c, f (j c) = B.along k (T.ρ g T.vec) c) :
    IsGraph (line T k g) f (B.atLevel k (T.coord g)) j :=
  ⟨fun c => by simp [h], fun c => ⟨c, (h c).symm⟩, by rintro _ ⟨c, rfl⟩; simp +contextual⟩

theorem isOver_graphInfoSubWhole (h : ℕ → Γ → B.Digits k → Ω) : IsOver T S (.fst _ _) fun p g =>
    graphNoiseFibrePoint S.toPoints k (T.ρ g T.vec) (T.coord g) (h p g) :=
  ⟨Prod.fst_surjective, fun p g => ⟨_, fun c => (B.along k (T.ρ g T.vec) c, h p g c), isGraph_line T g fun _ => rfl, rfl⟩⟩

theorem isOver_lineInfoSubWhole {n : ℕ} (le : k ≤ n) : IsOver T S (B.shift n k) fun _ g =>
    lineNoiseFibrePoint S.toPoints k n (T.ρ g T.vec) (T.coord g) :=
  ⟨B.shift_surjective le, fun _ g => ⟨_, fun c => B.along n (T.ρ g T.vec) (B.mul 1 k n c),
    isGraph_line T g fun c => by rw [B.shift_along, shift_mul_one le, mul_one_self], by
      simp only [B.atLevel_shift, lineNoiseFibrePoint]⟩⟩

variable {T S} in
theorem IsOver.mass_eq {f : Ω →+ T.Reg k} {z} (h : IsOver T S f z) (p g) : S.mass (z p g) = -(k * B.unit) := by
  obtain ⟨ρ, j, graph, eq⟩ := h.graph p g
  rw [eq, ← B.log_card_digits]
  exact mass_infoSubWhole_sub_section S.toPoints (ρ.comp f) graph.coord

theorem eventually_areGraphs : ∀ᶠ X in atTop, ∀ S, T.Sees S X → ∀ {k : ℕ}, k ≤ log X ^ 3 →
    ∀ {Ω : Type} [Finite Ω] [AddCommGroup Ω] {f : Ω →+ T.Reg k} {z}, IsOver T S f z →
    ∃ a, AreGraphs (B.Digits k) S.toModel (window 1 X) a f (fun p v => z p (S.frob v)) ∧
      ∀ b > 0, ∃ η, S.IsBarycentre (window 1 X) (b * X) (fun p v => a p v • z p (S.frob v)) η ∧
        dist (lowerAt T S b X z) η ≤ 1 := by
  have unit := B.unit_pos
  filter_upwards [eventually_isBalanced T (C := B.unit + 1) (by positivity), eventually_gt_atTop 0,
    tendsto_log_atTop.eventually_ge_atTop 1] with X h pos one S sees k le Ω _ _ f z hz
  have one : 1 ≤ log X ^ 3 := one_le_pow₀ one
  obtain ⟨a, ha⟩ := h S sees
  refine ⟨a, ⟨hz.onto, _, ha.semistable k, fun p _ v => hz.graph p _⟩, fun b hb =>
    ⟨_, S.isBarycentre _ 1 hb pos, ((S.isBarycentre _ 1 hb pos).dist_le (S.isBarycentre _ 1 hb pos)).trans ?_⟩⟩
  have norm (p g) : ‖z p g‖ ≤ (B.unit + 1) * log X ^ 3 := by
    obtain ⟨ρ, j, graph, eq⟩ := hz.graph p g
    have : ‖z p g‖ ^ 2 = _ := eq ▸ norm_infoSubWhole_sub_section_sq S.toPoints (ρ.comp f) graph.coord
    rw [B.log_card_digits] at this
    nlinarith [sq_nonneg (‖z p g‖ - 1)]
  simp only [dist_smul_smul_self]
  refine (S.integral_mono fun p _ v => mul_le_mul_of_nonneg_left (norm _ _) (abs_nonneg _)).trans ?_
  grw [S.integral_mul_const, ha.near]
  exact inv_mul_le_one

theorem eventually_norm_sq_le : ∃ C, ∀ᶠ X in atTop, ∀ S, T.Sees S X → ∀ {k : ℕ}, 1 ≤ k → k ≤ log X ^ 3 →
    ∀ {Ω : Type} [Finite Ω] [AddCommGroup Ω] {f : Ω →+ T.Reg k} {z}, IsOver T S f z → ∀ b > 0,
    ‖lowerAt T S b X z‖ ^ 2 ≤ log (Nat.card (T.Reg k)) + C * (k : ℝ) ^ (1 / 2 : ℝ) := by
  refine ⟨2 * √(T.rank * B.unit) + 1, ?_⟩
  filter_upwards [eventually_areGraphs T] with X h S sees k one le Ω _ _ f z hz b hb
  obtain ⟨a, graphs, near⟩ := h S sees le hz
  obtain ⟨η, hη, near⟩ := near b hb
  have sq := graphs.norm_sq_le hη
  have root := le_sqrt_of_sq_le sq
  rw [T.log_card_reg, sqrt_mul' _ k.cast_nonneg] at root
  have : ‖lowerAt T S b X z‖ ≤ 1 + ‖η‖ := (dist_triangle _ η 0).trans (add_le_add near le_rfl)
  rw [← sqrt_eq_rpow]
  linarith [pow_le_pow_left₀ (EuclideanCone.norm_nonneg _) this 2, one_le_sqrt.2 (Nat.one_le_cast.2 one)]

end FontaineMazurTheory.Fine.FibrePointBoxesNoise
