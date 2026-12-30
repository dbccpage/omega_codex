import Gln.Reciprocity.AllWeights.PadicHodgeTheory.LocalConstancy.DifferenceModule
import Gln.Reciprocity.AllWeights.PadicHodgeTheory.LocalConstancy.IdentityTheorem
import Gln.Reciprocity.AllWeights.PadicHodgeTheory.LocalConstancy.BoundedPole

noncomputable section

open DeRhamLocal Matrix

namespace ReciprocityAllWeights.EtaleCohomologyOfVarieties.Loc

variable {p : ℕ} [Fact p.Prime]

local notation "𝐪" => (p : ℝ)⁻¹

local notation "⟦" x "⟧ₜ" => WittVector.teichmuller p x

variable {A G : Type} [NormedCommRing A] [IsDomain A] [NormOneClass A] [IsUltrametricDist A] [NormedAlgebra ℂ_[p] A]
  [Group G] [MulSemiringAction G A] (𝒞 : Cover p A G)

variable {B : Type} [NormedCommRing B] [NormOneClass B] [IsUltrametricDist B] [CompleteSpace B] [NormedAlgebra ℚ_[p] B]
  [MulSemiringAction (PadicAbsoluteGaloisGroup₃ p) B] (𝒬 : Periods p B)

variable {d : ℕ} {Γ : Subgroup (PadicAbsoluteGaloisGroup₃ p)} {ρ : G → Matrix (Fin d) (Fin d) ℚ_[p]}

namespace PathAux

section
variable {R S : Type} [NormedCommRing R] [IsUltrametricDist R] [NormedCommRing S] [IsUltrametricDist S]

theorem norm_map_le {F : R → S} (le : ∀ m, ‖F m‖ ≤ ‖m‖) (M : Matrix (Fin d) (Fin d) R) : ‖M.map F‖ ≤ ‖M‖ :=
  (mat_norm_le_iff (norm_nonneg _)).2 fun i j => (le _).trans (mat_norm_entry_le M i j)

variable [NormedAlgebra ℚ_[p] R] [NormedAlgebra ℚ_[p] S] {Φ : Type} [FunLike Φ R S] [RingHomClass Φ R S]

omit [IsUltrametricDist R] [IsUltrametricDist S] in
theorem map_smul_eq (F : Φ) (const : ∀ c, F (algebraMap ℚ_[p] R c) = algebraMap ℚ_[p] S c) (c : ℚ_[p])
    (M : Matrix (Fin d) (Fin d) R) : (c • M).map F = c • M.map F := by
  ext i j
  simp only [Matrix.map_apply, Matrix.smul_apply]
  rw [Algebra.smul_def, Algebra.smul_def, map_mul, const]

omit [IsUltrametricDist R] [IsUltrametricDist S] in
theorem hasSum_map (F : Φ) (le : ∀ m, ‖F m‖ ≤ ‖m‖) (const : ∀ c, F (algebraMap ℚ_[p] R c) = algebraMap ℚ_[p] S c)
    {c : ℕ → ℚ_[p]} {L : ℕ → Matrix (Fin d) (Fin d) R} {M : Matrix (Fin d) (Fin d) R} (h : HasSum (fun n => c n • L n) M) :
    HasSum (fun n => c n • (L n).map F) (M.map F) := by
  have cont : Continuous F := AddMonoidHomClass.continuous_of_bound F 1 fun m => by rw [one_mul]; exact le m
  have := h.map ((F : R →+* S).mapMatrix (m := Fin d)) (continuous_id.matrix_map cont)
  simpa only [Function.comp_def, RingHom.mapMatrix_apply, RingHom.coe_coe, map_smul_eq F const] using this

end

theorem bound_mono {a M C M' C' : ℝ} {n : ℕ} (h : a ≤ M * C ^ n) (c : 0 ≤ C) (m : 0 ≤ M') (hM : M ≤ M') (hC : C ≤ C') :
    a ≤ M' * C' ^ n :=
  h.trans (mul_le_mul hM (pow_le_pow_left₀ c hC n) (pow_nonneg c n) m)

variable {𝒞 𝒬}

theorem kummerCocycle_one₂ : 𝒞.kummerCocycle₅ 1 = 0 := (𝒞.mem_H.1 (one_mem _)).2

theorem ev_rat (x : A →ₐ[ℂ_[p]] ℂ_[p]) (c : ℚ_[p]) :
    (𝒞.eval 𝒬).ev x (algebraMap ℚ_[p] (𝒞.Lam 𝒬) c) = algebraMap ℚ_[p] B c := ((𝒞.eval 𝒬).ev x).commutes _

theorem lzero_le {m : 𝒞.Lam 𝒬} (mem : m ∈ 𝒞.Lzero 𝒬) : m ∈ 𝒞.LambdaInfinity 𝒬 :=
  closure_mono (Algebra.adjoin_mono (R := B) (Set.singleton_subset_iff.2 (Set.mem_range_self 0))) mem

theorem rat_mem (c : ℚ_[p]) : algebraMap ℚ_[p] (𝒞.Lam 𝒬) c ∈ 𝒞.Lzero 𝒬 :=
  (Algebra.adjoin B {𝒞.Y 𝒬 0}).topologicalClosure.algebraMap_mem (algebraMap ℚ_[p] B c)

variable (𝒞 𝒬 d) in
def mats : Submodule ℚ_[p] (Matrix (Fin d) (Fin d) (𝒞.Lam 𝒬)) where
  carrier := {M | ∀ i j, M i j ∈ 𝒞.Lzero 𝒬}
  add_mem' ha hb i j := add_mem (ha i j) (hb i j)
  zero_mem' _ _ := zero_mem _
  smul_mem' c M hM i j := by
    rw [Matrix.smul_apply, Algebra.smul_def]
    exact mul_mem (rat_mem c) (hM i j)

theorem isClosed_mats : IsClosed (mats 𝒞 𝒬 d : Set (Matrix (Fin d) (Fin d) (𝒞.Lam 𝒬))) := by
  have e : (mats 𝒞 𝒬 d : Set (Matrix (Fin d) (Fin d) (𝒞.Lam 𝒬)))
      = ⋂ i, ⋂ j, (fun M => M i j) ⁻¹' (𝒞.Lzero 𝒬 : Set (𝒞.Lam 𝒬)) := by
    ext M
    simp only [Set.mem_iInter]
    rfl
  rw [e]
  exact isClosed_iInter fun i => isClosed_iInter fun j =>
    (isClosed_gen _).preimage ((continuous_apply j).comp (continuous_apply i))

variable (ρ) in
def act (U U' : Matrix (Fin d) (Fin d) (𝒞.Lam 𝒬)) (h : G) : Module.End ℚ_[p] (Matrix (Fin d) (Fin d) (𝒞.Lam 𝒬)) where
  toFun M := U' * Cover.star ρ h U * M.map (MulSemiringAction.toRingHom G _ h)
  map_add' M N := by rw [Matrix.map_add _ (map_add _), mul_add]
  map_smul' c M := by rw [map_smul_eq (MulSemiringAction.toRingHom G _ h) (Cover.act_rat h), mul_smul_comm, RingHom.id_apply]

variable {U U' : Matrix (Fin d) (Fin d) (𝒞.Lam 𝒬)} {η : ℝ} {n : ℕ}

theorem act_apply (h : G) (M) : act ρ U U' h M = U' * Cover.star ρ h U * M.map (h • ·) := rfl

theorem act_eq (h : G) (M) : act ρ U U' h M = U' * Cover.star ρ h (U * M) := by
  rw [act_apply, Cover.star_mul, mul_assoc]

theorem act_mem (b : Cover.IsBasis Γ ρ η U U') {h : G} (mem : 𝒞.gal h ∈ Γ) (M) (hM : M ∈ mats 𝒞 𝒬 d) :
    act ρ U U' h M ∈ mats 𝒞 𝒬 d := fun i j => by
  rw [act_apply, Matrix.mul_apply]
  exact sum_mem fun l _ => mul_mem (b.mem h mem i l) (Cover.act_mem_Lzero h (hM l j))

theorem act_mul (s : 𝒞.IsSystem Γ n ρ) (b : Cover.IsBasis Γ ρ η U U') {h h' : G} (mem : 𝒞.gal h ∈ Γ) (mem' : 𝒞.gal h' ∈ Γ) (M) :
    act ρ U U' (h * h') M = act ρ U U' h (act ρ U U' h' M) := by
  rw [act_eq, act_eq, act_eq, ← mul_assoc U, b.inv, one_mul, s.star_star mem mem']

theorem act_congr (s : 𝒞.IsSystem Γ n ρ) (b : Cover.IsBasis Γ ρ η U U') {σ τ : G} (hσ : 𝒞.gal σ = 1) (hτ : 𝒞.gal τ = 1)
    (e : 𝒞.kummerCocycle₅ σ = 𝒞.kummerCocycle₅ τ) {M} (hM : M ∈ mats 𝒞 𝒬 d) : act ρ U U' σ M = act ρ U U' τ M := by
  obtain ⟨υ, rfl⟩ : ∃ υ, τ = σ * υ := ⟨σ⁻¹ * τ, by group⟩
  rw [map_mul, hσ, one_mul] at hτ
  rw [𝒞.kummerCocycle_mul₇, hσ, map_one, Units.val_one, one_mul, left_eq_add] at e
  have mem := 𝒞.mem_H.2 ⟨hτ, e⟩
  have fix : M.map (υ • ·) = M := Matrix.ext fun i j => Cover.act_eq_of_mem (lzero_le (hM i j)) ⟨υ, mem⟩
  rw [act_eq, act_eq, s.star_star (hσ ▸ one_mem _) (hτ ▸ one_mem _), Cover.star_mul υ, b.fixed υ mem, fix]

theorem act_near (b : Cover.IsBasis Γ ρ η U U') {σ : G} (one : 𝒞.gal σ = 1) {M} (hM : M ∈ mats 𝒞 𝒬 d) :
    ‖act ρ U U' σ M - M‖ ≤ max η 𝒬.r * ‖M‖ := by
  have r0 : 0 ≤ 𝒬.r := TiltAux.q_pos.le.trans 𝒬.le_r
  have e : act ρ U U' σ M - M = (U' * Cover.star ρ σ U - 1) * M.map (σ • ·) + (M.map (σ • ·) - M) := by
    rw [act_apply, sub_mul, one_mul, sub_add_sub_cancel]
  rw [e]
  refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ((norm_mul_le _ _).trans ?_) ?_)
  · exact mul_le_mul ((b.near σ one).trans (le_max_left _ _)) (norm_map_le (fun m => (Cover.norm_act σ m).le) M)
      (norm_nonneg _) (r0.trans (le_max_right _ _))
  · refine (mat_norm_le_iff (mul_nonneg (r0.trans (le_max_right _ _)) (norm_nonneg _))).2 fun i j => ?_
    exact (Cover.norm_act_sub_le one (hM i j)).trans
      (mul_le_mul (le_max_right _ _) (mat_norm_entry_le M i j) (norm_nonneg _) (r0.trans (le_max_right _ _)))

end PathAux

open PathAux

namespace Cover

variable {𝒞 𝒬} {η : ℝ} {n : ℕ} {x : A →ₐ[ℂ_[p]] ℂ_[p]}

variable (ρ x) in
structure IsSeries (U : Matrix (Fin d) (Fin d) (𝒞.Lam 𝒬)) (L : ℕ → Matrix (Fin d) (Fin d) B) (δ : ℝ) : Prop where
  pos : 0 < δ
  bound : ∃ M C : ℝ, 0 < C ∧ C * δ < 1 ∧ ∀ n, ‖L n‖ ≤ M * C ^ n
  sum : ∀ σ, 𝒞.gal σ = 1 → ‖𝒞.kummerCocycle₅ σ‖ ≤ δ → HasSum (fun n => (𝒞.kummerCocycle₅ σ : ℚ_[p]) ^ n • L n) ((star ρ σ U).map ((𝒞.eval 𝒬).ev x))

theorem IsSeries.mono {U : Matrix (Fin d) (Fin d) (𝒞.Lam 𝒬)} {L δ δ'} (h : IsSeries ρ x U L δ) (pos : 0 < δ') (le : δ' ≤ δ) :
    IsSeries ρ x U L δ' := by
  obtain ⟨M, C, hC, lt, bd⟩ := h.bound
  exact ⟨pos, ⟨M, C, hC, (mul_le_mul_of_nonneg_left le hC.le).trans_lt lt, bd⟩, fun σ one hσ => h.sum σ one (hσ.trans le)⟩

variable (x) in
theorem IsBasis.exists_series {U U' : Matrix (Fin d) (Fin d) (𝒞.Lam 𝒬)} (s : 𝒞.IsSystem Γ n ρ) (h : IsBasis Γ ρ η U U') (lt : η < 1) :
    ∃ L δ, IsSeries ρ x U L δ := by
  choose γ one kum using 𝒞.exists_gal_eq_one_and_kummerCocycle_eq
  have mem : ∀ c, 𝒞.gal (γ c) ∈ Γ := fun c => one c ▸ one_mem _
  haveI : @CompleteSpace (mats 𝒞 𝒬 d) PseudoMetricSpace.toUniformSpace :=
    @IsClosed.completeSpace_coe _ PseudoMetricSpace.toUniformSpace matComplete _ isClosed_mats
  have m1 : (1 : Matrix (Fin d) (Fin d) (𝒞.Lam 𝒬)) ∈ mats 𝒞 𝒬 d := fun i j => by
    rw [Matrix.one_apply]
    split_ifs
    exacts [one_mem _, zero_mem _]
  obtain ⟨L, C, δ, hC, hδ, bd, sum⟩ := Loc.exists_series (p := p) (W := mats 𝒞 𝒬 d)
    (fun c => (act ρ U U' (γ c)).restrict (act_mem h (mem c)))
    (fun c c' => LinearMap.ext fun M => Subtype.ext <|
      (act_congr s h (one _) (by rw [map_mul, one, one, one_mul])
        (by rw [𝒞.kummerCocycle_mul₇, one, map_one, Units.val_one, one_mul, kum, kum, kum]) M.2).trans (act_mul s h (mem c) (mem c') _))
    (max_lt lt 𝒬.r_lt) (fun c M => act_near h (one c) M.2) ⟨1, m1⟩
  refine ⟨fun n => (U * (L n).1).map ((𝒞.eval 𝒬).ev x), min δ (2 * C)⁻¹, lt_min hδ (by positivity),
    ⟨‖U‖ * ‖(⟨1, m1⟩ : mats 𝒞 𝒬 d)‖, C, hC, ?_, fun n => ?_⟩, fun σ hσ le => ?_⟩
  · refine (mul_le_mul_of_nonneg_left (min_le_right _ _) hC.le).trans_lt ?_
    rw [← div_eq_mul_inv, div_lt_one (by positivity)]
    linarith
  · rw [mul_assoc]
    exact (norm_map_le ((𝒞.eval 𝒬).norm_ev x) _).trans
      ((norm_mul_le _ _).trans (mul_le_mul_of_nonneg_left (bd n) (norm_nonneg _)))
  · have h1 : HasSum (fun n => (𝒞.kummerCocycle₅ σ : ℚ_[p]) ^ n • (L n).1) (act ρ U U' (γ (𝒞.kummerCocycle₅ σ)) 1) :=
      (sum _ (le.trans (min_le_left _ _))).map (mats 𝒞 𝒬 d).subtype continuous_subtype_val
    have h2 := h1.mul_left U
    rw [act_congr s h (one _) hσ (kum _) m1, act_eq, ← mul_assoc, h.inv, one_mul, mul_one] at h2
    simp only [mul_smul_comm] at h2
    have h3 := hasSum_map (p := p) ((𝒞.eval 𝒬).ev x) ((𝒞.eval 𝒬).norm_ev x) (ev_rat x) h2
    exact h3

theorem IsBasis.star_eq {U U' : Matrix (Fin d) (Fin d) (𝒞.Lam 𝒬)} (s : 𝒞.IsSystem Γ n ρ) (b : IsBasis Γ ρ η U U') {h h₀ σ : G}
    (mem : 𝒞.gal h ∈ Γ) (same : 𝒞.gal h₀ = 𝒞.gal h) (fix : 𝒞.Moves h₀ x x) (one : 𝒞.gal σ = 1) {y} (m : 𝒞.Moves σ y x) :
    (star ρ σ U).map ((𝒞.eval 𝒬).ev x) * (U' * star ρ h U).map ((𝒞.eval 𝒬).ev y) =
      (ρ h₀).map (algebraMap ℚ_[p] B) * ((star ρ (h₀⁻¹ * σ * h) U).map ((𝒞.eval 𝒬).ev x)).map (𝒞.gal h • ·) := by
  have e1 : ∀ N : Matrix (Fin d) (Fin d) (𝒞.Lam 𝒬), N.map ((𝒞.eval 𝒬).ev y) = (N.map (σ • ·)).map ((𝒞.eval 𝒬).ev x) := fun N =>
    Matrix.ext fun i j => by simp only [Matrix.map_apply, ev_act m, one, one_smul]
  have e2 : ∀ N : Matrix (Fin d) (Fin d) (𝒞.Lam 𝒬),
      (N.map ((𝒞.eval 𝒬).ev x)).map (𝒞.gal h • ·) = (N.map (h₀ • ·)).map ((𝒞.eval 𝒬).ev x) := fun N =>
    Matrix.ext fun i j => by simp only [Matrix.map_apply, ev_act fix, same]
  have e3 : (ρ h₀).map (algebraMap ℚ_[p] B) = ((ρ h₀).map (algebraMap ℚ_[p] (𝒞.Lam 𝒬))).map ((𝒞.eval 𝒬).ev x) :=
    Matrix.ext fun i j => (ev_rat x _).symm
  have e4 : σ * h = h₀ * (h₀⁻¹ * σ * h) := by group
  have m' : 𝒞.gal (h₀⁻¹ * σ * h) ∈ Γ := by
    rw [map_mul, map_mul, map_inv, one, same, mul_one, inv_mul_cancel]
    exact one_mem _
  rw [e1, e2, e3, ← Matrix.map_mul, ← Matrix.map_mul, ← star_mul, ← mul_assoc U, b.inv, one_mul,
    ← s.star_star (one ▸ one_mem _) mem, e4, s.star_star (same ▸ mem) m']
  rfl

theorem tiltEval_coordFlat_of_moves {σ : G} (one : 𝒞.gal σ = 1) (base : ∀ n, x (𝒞.T n) = 1) {y} (m : 𝒞.Moves σ y x) :
    𝒞.evT y 𝒞.TiltCoordinate = epsPow (𝒞.kummerCocycle₅ σ) := by
  have e : 𝒞.evT x 𝒞.TiltCoordinate = 1 := ext_sharp fun n => by rw [sharp_root_tiltEval_coordFlat, base, map_one, map_one]
  have := 𝒞.tiltEval_tiltAction m 𝒞.TiltCoordinate
  rw [one, one_smul, tiltAction_coordFlat, map_mul, tiltEval_tiltConst, e, mul_one] at this
  exact this.symm

theorem exists_taylor_matrix {M : Matrix (Fin d) (Fin d) (𝒞.Lam 𝒬)} (mem : ∀ i j, M i j ∈ 𝒞.Lzero 𝒬) : ∃ D : ℕ → Matrix (Fin d) (Fin d) B,
    (∀ n, ‖D n‖ ≤ ‖M‖ * (p : ℝ) ^ n) ∧ ∀ y, ‖𝒬.j ⟦𝒞.evT y 𝒞.TiltCoordinate⟧ₜ - 1‖ ≤ 𝐪 ^ 2 →
      HasSum (fun n => 𝒬.lg (𝒞.evT y 𝒞.TiltCoordinate) ^ n • D n) (M.map ((𝒞.eval 𝒬).ev y)) := by
  choose D bd sum using fun i j => exists_taylor (p := p) (fun b => ((𝒞.eval 𝒬).norm_const b).le) (ortho_Y 0) (mem i j)
  refine ⟨fun n => Matrix.of fun i j => D i j n, fun n => (mat_norm_le_iff (by positivity)).2 fun i j =>
    (bd i j n).trans (mul_le_mul_of_nonneg_right (mat_norm_entry_le M i j) (by positivity)), fun y hy => ?_⟩
  refine Pi.hasSum.2 fun i => Pi.hasSum.2 fun j => ?_
  have e : (𝒞.eval 𝒬).ev y (𝒞.Y 𝒬 0) = 𝒬.j ⟦𝒞.evT y 𝒞.TiltCoordinate⟧ₜ := by rw [ev_Y, TiltAux.root_zero₅]
  have := sum i j ((𝒞.eval 𝒬).ev y)
    (AddMonoidHomClass.continuous_of_bound _ 1 fun m => by rw [one_mul]; exact (𝒞.eval 𝒬).norm_ev y m) (by rwa [e])
  rw [e] at this
  exact this

theorem IsSeries.exists_pole [Γ.FiniteIndex] {U U' : Matrix (Fin d) (Fin d) (𝒞.Lam (periodsI p))} {L δ} (s : 𝒞.IsSystem Γ n ρ)
    (b : IsBasis Γ ρ η U U') (base : ∀ n, x (𝒞.T n) = 1) (h : IsSeries ρ x U L δ) :
    ∃ k, ∀ n, ∃ M : Matrix (Fin d) (Fin d) (ExtendedRobbaInterval p), tI p ^ k • L n = tI p ^ n • M := by
  choose f gal fix using fun g : PadicAbsoluteGaloisGroup₃ p => 𝒞.conj g x x (by rw [base, map_one])
  have mv : ∀ g, 𝒞.Moves (f g) x x := fun g a => by rw [gal, fix]
  obtain ⟨M, C, hC, -, bd⟩ := h.bound
  obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one (pow_pos (TiltAux.q_pos (p := p)) 2) (periodsI p).r_lt
  have r0 : 0 ≤ (periodsI p).r := TiltAux.q_pos.le.trans (periodsI p).le_r
  refine Loc.exists_pole (Γ := Γ) (ρ := fun g => ρ (f g)) (fun g hg => ?_) ?_ fun g hg => ?_
  · refine IsUnit.of_mul_eq_one (ρ (f g)⁻¹) ?_
    rw [← s.mul _ _ (by rwa [gal]) (by rw [map_inv, gal]; exact inv_mem hg), mul_inv_cancel, s.one]
  · have h1 := h.sum 1 (map_one _) (by rw [kummerCocycle_one₂, norm_zero]; exact h.pos.le)
    have h2 := h1.unique (hasSum_single 0 fun n hn => by rw [kummerCocycle_one₂, PadicInt.coe_zero, zero_pow hn, zero_smul])
    rw [pow_zero, one_smul, s.star_one] at h2
    refine IsUnit.of_mul_eq_one (U'.map ((𝒞.eval (periodsI p)).ev x)) ?_
    rw [← h2, ← Matrix.map_mul, b.inv, Matrix.map_one _ (map_zero _) (map_one _)]
  have mem : 𝒞.gal (f g) ∈ Γ := by rwa [gal]
  obtain ⟨D, bD, sum⟩ := exists_taylor_matrix (b.mem _ mem)
  refine ⟨D, fun n => ?_⟩
  have eχ : 1 + cyclotomicCharSubOne g = ((chi p g : ℤ_[p]) : ℚ_[p]) := by simp [cyclotomicCharSubOne]
  have nχ : ∀ (n : ℕ) (N : Matrix (Fin d) (Fin d) (ExtendedRobbaInterval p)), ‖(1 + cyclotomicCharSubOne g) ^ n • N‖ ≤ ‖N‖ := fun n N => by
    refine (norm_smul_le _ _).trans (mul_le_of_le_one_left (norm_nonneg _) ?_)
    rw [_root_.norm_pow, eχ]
    exact pow_le_one₀ (norm_nonneg _) (chi p g : ℤ_[p]).2
  set R := (ρ (f g)).map (algebraMap ℚ_[p] (ExtendedRobbaInterval p))
  set N := U' * star ρ (f g) U
  have m0 : 0 ≤ max (max M ‖N‖) (‖R‖ * M) := (norm_nonneg N).trans ((le_max_right _ _).trans (le_max_left _ _))
  haveI : @CompleteSpace (Matrix (Fin d) (Fin d) (ExtendedRobbaInterval p)) PseudoMetricSpace.toUniformSpace := matComplete
  rw [← coeff_mul_eq (p := p) (a := fun n => (1 + cyclotomicCharSubOne g) ^ n • L n) (b := fun n => (1 + cyclotomicCharSubOne g) ^ n • tI p ^ n • D n)
    (c := fun n => R * (L n).map (g • ·)) (M := max (max M ‖N‖) (‖R‖ * M)) (C := max C (‖tI p‖ * p))
    (lt_min h.pos (pow_pos (TiltAux.q_pos (p := p)) k)) ?_ ?_ ?_ ?_ n, Finset.smul_sum]
  · refine Finset.sum_congr rfl fun ij hij => ?_
    rw [smul_mul_smul_comm, ← pow_add, Finset.HasAntidiagonal.mem_antidiagonal.1 hij]
  · exact fun n => bound_mono ((nχ n _).trans (bd n)) hC.le m0 ((le_max_left _ _).trans (le_max_left _ _)) (le_max_left _ _)
  · refine fun n => bound_mono ((nχ n _).trans ?_) (by positivity) m0 ((le_max_right _ _).trans (le_max_left _ _)) (le_max_right _ _)
    refine (mat_norm_le_iff (by positivity)).2 fun i j => (norm_mul_le _ _).trans ?_
    rw [mul_pow, mul_left_comm]
    exact mul_le_mul (norm_pow_le _ _) ((mat_norm_entry_le _ i j).trans (bD n)) (norm_nonneg _) (by positivity)
  · refine fun n => bound_mono ((norm_mul_le _ _).trans ?_) hC.le m0 (le_max_right _ _) (le_max_left _ _)
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left ((norm_map_le (fun a => ((periodsI p).norm_smul g a).le) _).trans (bd n)) (norm_nonneg _)
  intro z hz
  obtain ⟨σ, one, kum⟩ := 𝒞.exists_gal_eq_one_and_kummerCocycle_eq (chi p g * z)
  obtain ⟨y, m⟩ := 𝒞.exists_moves σ x
  have one' : 𝒞.gal ((f g)⁻¹ * σ * f g) = 1 := by rw [map_mul, map_mul, map_inv, one, mul_one, inv_mul_cancel]
  have kum' : 𝒞.kummerCocycle₅ ((f g)⁻¹ * σ * f g) = z := by
    have e := 𝒞.kummerCocycle_mul₇ (f g) ((f g)⁻¹ * σ * f g)
    rw [show f g * ((f g)⁻¹ * σ * f g) = σ * f g by group, 𝒞.kummerCocycle_mul₇ σ, 𝒞.kummerCocycle_eq_zero base (mv g), mul_zero, add_zero,
      zero_add, kum, gal] at e
    exact ((Units.mul_right_inj _).1 e).symm
  have small : ‖𝒞.kummerCocycle₅ σ‖ ≤ min δ (𝐪 ^ k) := by
    rw [kum, norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) (PadicInt.norm_le_one _)).trans hz
  have eκ : (𝒞.kummerCocycle₅ σ : ℚ_[p]) = z * (1 + cyclotomicCharSubOne g) := by rw [kum, eχ, PadicInt.coe_mul, mul_comm]
  have h1 := h.sum σ one (small.trans (min_le_left _ _))
  have h2 := sum y (by
    rw [tiltEval_coordFlat_of_moves one base m]
    exact ((periodsI p).norm_sub_one_le (nrm_epsPow_sub_one (small.trans (min_le_right _ _)))).trans
      ((pow_le_pow_of_le_one r0 (periodsI p).r_lt.le k.le_succ).trans hk.le))
  have h3 := (hasSum_map (MulSemiringAction.toRingHom (PadicAbsoluteGaloisGroup₃ p) (ExtendedRobbaInterval p) g) (fun a => ((periodsI p).norm_smul g a).le)
    ((periodsI p).smul_const g) (h.sum _ one' (by rw [kum']; exact hz.trans (min_le_left _ _)))).mul_left R
  have e := b.star_eq s mem rfl (mv g) one m
  rw [gal] at e
  rw [tiltEval_coordFlat_of_moves one base m, periodLog_epsPow] at h2
  simp only [eκ, mul_pow, mul_smul, smul_pow, smul_assoc] at h1 h2
  simp only [kum', mul_smul_comm] at h3
  exact ⟨_, _, h1, h2, e ▸ h3⟩

end Cover

end ReciprocityAllWeights.EtaleCohomologyOfVarieties.Loc
