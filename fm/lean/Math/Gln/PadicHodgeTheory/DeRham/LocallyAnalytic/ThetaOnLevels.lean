import Gln.PadicHodgeTheory.DeRham.TateSen.IntervalLevels
import Gln.PadicHodgeTheory.DeRham.LocallyAnalytic.AnalyticVectors

noncomputable section

namespace DeRhamLocal.TaylorAux

open Filter Topology

variable {p : ℕ} [Fact p.Prime]

local notation "𝐪" => (p : ℝ)⁻¹

open TraceIAux in
theorem adjoin_induction (n : ℕ) (S₀ : Subalgebra ℚ_[p] (ExtendedRobbaInterval p)) (hE : CyclotomicTeichmullerInterval p (n + 2) ∈ S₀)
    (hT : Ring.inverse (CyclotomicTeichmullerInterval p 2 - 1) ∈ S₀) (S : AddSubmonoid (ExtendedRobbaInterval p)) (base : ∀ a ∈ S₀, a ∈ S)
    (piece : ∀ N i, n ≤ N → ¬ p ∣ i → ∀ a ∈ S₀, CyclotomicTeichmullerInterval p (N + 3) ^ i * a ∈ S) :
    ∀ b ∈ Algebra.adjoin ℚ_[p] (insert (Ring.inverse (CyclotomicTeichmullerInterval p 2 - 1)) (Set.range (CyclotomicTeichmullerInterval p))), b ∈ S := by
  have mono : ∀ m j, ∀ a ∈ S₀, CyclotomicTeichmullerInterval p (n + 2 + m) ^ j * a ∈ S := by
    intro m
    induction m with
    | zero => exact fun j a ha => base _ (mul_mem (pow_mem hE _) ha)
    | succ m ih =>
      intro j a ha
      by_cases hj : p ∣ j
      · obtain ⟨j, rfl⟩ := hj
        rw [pow_mul, ← add_assoc, EI_succ_pow_p_eq]
        exact ih j a ha
      · have := piece (n + m) j (by omega) hj a ha
        rwa [show n + m + 3 = n + 2 + (m + 1) by omega] at this
  have key : ∀ b ∈ Algebra.adjoin ℚ_[p] (insert (Ring.inverse (CyclotomicTeichmullerInterval p 2 - 1)) (Set.range (CyclotomicTeichmullerInterval p))),
      ∀ m j, ∀ a ∈ S₀, b * (CyclotomicTeichmullerInterval p (n + 2 + m) ^ j * a) ∈ S := by
    intro b hb
    rw [← Subalgebra.mem_toSubmodule, Algebra.adjoin_eq_span] at hb
    induction hb using Submodule.span_induction with
    | zero => intro m j a _; rw [zero_mul]; exact S.zero_mem
    | add x y _ _ hx hy => intro m j a ha; rw [add_mul]; exact S.add_mem (hx m j a ha) (hy m j a ha)
    | smul c x _ hx =>
      intro m j a ha
      rw [smul_mul_assoc, ← mul_smul_comm, ← mul_smul_comm]
      exact hx m j _ (Subalgebra.smul_mem _ ha c)
    | mem x hx =>
      induction hx using Submonoid.closure_induction_left with
      | one => intro m j a ha; rw [one_mul]; exact mono m j a ha
      | mul_left x hx y _ ih =>
        intro m j a ha
        rcases hx with rfl | ⟨l, rfl⟩
        · have := ih m j _ (mul_mem hT ha)
          convert this using 1
          ring
        · have := ih (m + l) (p ^ (n + 2 + m) + p ^ l * j) a ha
          rw [pow_add, pow_mul, ← add_assoc, cyclotomicTeichmullerInterval_add_pow₂, add_comm (n + 2 + m) l, cyclotomicTeichmullerInterval_add_pow₂] at this
          convert this using 1
          ring
  intro b hb
  simpa using key b hb 0 0 1 (one_mem _)

theorem trace_near {n : ℕ} {R : ExtendedRobbaField p → ExtendedRobbaField p} (h : IsTrace n R) {a x : ExtendedRobbaField p} (ha : a ∈ CyclotomicLayerField₂ p (n + 1))
    (hx : x ∈ CyclotomicLimitField p) : ‖a - R x‖ ≤ p * ‖a - x‖ := by
  have m := sub_mem (cyclotomicLevel_le_cyclotomicLimit n ha) hx
  have e := h.add _ m _ hx
  rw [sub_add_cancel, h.id a ha] at e
  rw [sub_eq_iff_eq_add.2 e]
  exact h.norm_le _ m

open TraceIAux in
theorem mem_closure_of_mem_Lam {n : ℕ} (S₀ : Subalgebra ℚ_[p] (ExtendedRobbaInterval p)) (le : S₀ ≤ Lam p (n + 1))
    (hE : CyclotomicTeichmullerInterval p (n + 2) ∈ S₀) (hT : Ring.inverse (CyclotomicTeichmullerInterval p 2 - 1) ∈ S₀) {b : ExtendedRobbaInterval p} (h : b ∈ Lam p (n + 1)) :
    b ∈ closure (S₀ : Set (ExtendedRobbaInterval p)) := by
  obtain ⟨R₁, h₁⟩ := exists_isTrace (p := p) (n + 1)
  obtain ⟨R₂, h₂⟩ := exists_isTrace (p := p) n
  let S : AddSubmonoid (ExtendedRobbaInterval p) :=
    { carrier := {x | x ∈ LamInf p ∧ ∃ y ∈ S₀, res p y = R₁ (res p x) ∧ frob p y = R₂ (frob p x)}
      add_mem' := by
        rintro x x' ⟨m, y, my, e₁, e₂⟩ ⟨m', y', my', e₁', e₂'⟩
        refine ⟨add_mem m m', y + y', add_mem my my', ?_, ?_⟩
        · rw [map_add, map_add, h₁.add _ (res_and_frob_mem_cyclotomicLimit m).1 _ (res_and_frob_mem_cyclotomicLimit m').1, e₁, e₁']
        · rw [map_add, map_add, h₂.add _ (res_and_frob_mem_cyclotomicLimit m).2 _ (res_and_frob_mem_cyclotomicLimit m').2, e₂, e₂']
      zero_mem' := ⟨zero_mem _, 0, zero_mem _, by rw [map_zero, h₁.id _ (zero_mem _)],
        by rw [map_zero, h₂.id _ (zero_mem _)]⟩ }
  have key := adjoin_induction n S₀ hE hT S
    (fun a ha => ⟨Lam_le_LamInf n (le ha), a, ha, (h₁.id _ (le ha).1).symm, (h₂.id _ (le ha).2).symm⟩)
    (fun N i hN hi a ha => by
      have m := Lam_mono hN (le ha)
      refine ⟨mul_mem (pow_mem (EI_mem_intervalLevelLimit _) _) (Lam_le_LamInf n (le ha)), 0, zero_mem _, ?_, ?_⟩
      · rw [map_zero, map_mul, map_pow]
        exact (h₁.zero (N + 1) i (by omega) hi _ m.1).symm
      · rw [map_zero, map_mul, map_pow, frob_cyclotomicTeichmullerInterval]
        exact (h₂.zero N i hN hi _ m.2).symm)
  have hp : (0 : ℝ) < p := zero_lt_one.trans one_lt_p
  rw [Metric.mem_closure_iff]
  intro ε hε
  obtain ⟨x, hx, d⟩ := Metric.mem_closure_iff.1 (Lam_le_LamInf n h) (ε / p) (by positivity)
  obtain ⟨m, y, my, e₁, e₂⟩ := key x hx
  refine ⟨y, my, ?_⟩
  rw [dist_eq_norm, norm_robbaInterval_eq_max, max_lt_iff, map_sub, map_sub] at d ⊢
  rw [lt_div_iff₀' hp, lt_div_iff₀' hp] at d
  rw [e₁, e₂]
  exact ⟨(trace_near h₁ h.1 (res_and_frob_mem_cyclotomicLimit m).1).trans_lt d.1, (trace_near h₂ h.2 (res_and_frob_mem_cyclotomicLimit m).2).trans_lt d.2⟩

theorem continuous_thetaI' : Continuous (thetaI p) :=
  AddMonoidHomClass.continuous_of_bound (thetaI p) 1 fun b => by simpa using norm_thetaI_le b

theorem thetaInterval_cyclotomicTeichmullerInterval (n : ℕ) : thetaI p (CyclotomicTeichmullerInterval p n) = toC p ((eps p).1 n) := by
  rw [CyclotomicTeichmullerInterval, thetaInterval_toInterval, theta_teichmuller, epsF, sharp_root_flat]

theorem isIntegral_eps (n : ℕ) : IsIntegral ℚ_[p] (toC p ((eps p).1 n)) :=
  IsIntegral.of_pow (pow_pos (Fact.out : p.Prime).pos n)
    (by rw [← map_pow, (eps_prim n).pow_eq_one, map_one]; exact isIntegral_one)

open TraceIAux in
theorem theta_mem {n : ℕ} {b : ExtendedRobbaInterval p} (h : b ∈ Lam p (n + 1)) :
    thetaI p b ∈ Algebra.adjoin ℚ_[p] {toC p ((eps p).1 (n + 2))} := by
  set F := Algebra.adjoin ℚ_[p] {toC p ((eps p).1 (n + 2))}
  have fin : FiniteDimensional ℚ_[p] (Subalgebra.toSubmodule F) :=
    Module.Finite.iff_fg.2 (isIntegral_eps (n + 2)).fg_adjoin_singleton
  have cl : IsClosed (F : Set ℂ_[p]) := (Subalgebra.toSubmodule F).closed_of_finiteDimensional
  have hE : thetaI p (CyclotomicTeichmullerInterval p (n + 2)) ∈ F := by rw [thetaInterval_cyclotomicTeichmullerInterval]; exact Algebra.subset_adjoin rfl
  have inv := Ring.mul_inverse_cancel _ (isUnit_cyclotomicTeichmullerInterval_sub_one (p := p) 0)
  have := mem_closure_of_mem_Lam (Lam p (n + 1) ⊓ F.comap (thetaI p)) inf_le_left ⟨cyclotomicTeichmullerInterval_mem_level _, hE⟩
    ⟨Lam_mono (Nat.zero_le n) (inv_mem_Lam (sub_mem (cyclotomicTeichmullerInterval_mem_level 1) (one_mem _)) inv), ?_⟩ h
  · exact closure_minimal (fun x hx => hx.2) (cl.preimage continuous_thetaI') this
  · change thetaI p _ ∈ F
    have e : thetaI p (Ring.inverse (CyclotomicTeichmullerInterval p 2 - 1)) = (thetaI p (CyclotomicTeichmullerInterval p 2) - 1)⁻¹ :=
      eq_inv_of_mul_eq_one_right (by rw [← map_one (thetaI p), ← map_sub, ← map_mul]; exact congrArg _ inv)
    rw [e]
    refine IsIntegral.inv_mem ?_ (sub_mem ?_ (one_mem _))
    · rw [thetaInterval_cyclotomicTeichmullerInterval]; exact (isIntegral_eps 2).sub isIntegral_one
    · rw [← cyclotomicTeichmullerInterval_add_pow₂ 2 n, map_pow, add_comm 2 n]; exact pow_mem hE _

theorem theta_smul_eq {n : ℕ} {b : ExtendedRobbaInterval p} (h : b ∈ Lam p (n + 1)) {g : PadicAbsoluteGaloisGroup₃ p} (hg : ‖cyclotomicCharSubOne g‖ ≤ 𝐪 ^ (n + 2)) :
    thetaI p (g • b) = thetaI p b := by
  rw [thetaI_smul]
  have := theta_mem h
  generalize thetaI p b = c at this
  induction this using Algebra.adjoin_induction with
  | mem x hx => rw [Set.mem_singleton_iff.1 hx, galoisPadicComplex_toPadicComplex, (smul_eps_eq_iff g _).2 hg]
  | algebraMap r => rw [← (thetaI p).commutes, ← thetaI_smul, smul_eq_robbaIntervalMap, (robbaIntervalMap _).commutes]
  | add x y _ _ hx hy => rw [map_add, hx, hy]
  | mul x y _ _ hx hy => rw [map_mul, hx, hy]

variable (p) in
def intervalLevelAction (n : ℕ) : PadicAbsoluteGaloisGroup₃ p →* Module.End ℚ_[p] (Lam p (n + 1)) where
  toFun g :=
    { toFun a := ⟨g • a.1, TraceIAux.smul_mem_Lam g a.2⟩
      map_add' a b := Subtype.ext (smul_add g a.1 b.1)
      map_smul' c a := Subtype.ext ((robbaIntervalMap (.gal g)).toLinearMap.map_smul c a.1) }
  map_one' := LinearMap.ext fun a => Subtype.ext (one_smul _ a.1)
  map_mul' g g' := LinearMap.ext fun a => Subtype.ext (mul_smul g g' a.1)

theorem exists_nabla_Lam (n : ℕ) : ∃ (N : Module.End ℚ_[p] (Lam p (n + 1))) (C δ : ℝ), 1 ≤ C ∧ 0 < δ ∧ C * δ < 1 ∧
    (∀ a i, ‖(bin p N i a).1‖ ≤ ‖a.1‖ * C ^ i) ∧
    ∀ g : PadicAbsoluteGaloisGroup₃ p, ‖cyclotomicCharSubOne g‖ ≤ δ → ∀ a, HasSum (fun i => cyclotomicCharSubOne g ^ i • (bin p N i a).1) (g • a.1) := by
  have : CompleteSpace (Lam p (n + 1)) := (TraceIAux.isClosed_Lam _).completeSpace_coe
  obtain ⟨N, C, δ, h1, h2, h3, h4, h5⟩ := exists_nabla (intervalLevelAction p n)
    (fun h hh => LinearMap.ext fun a => Subtype.ext (ExpansionAux.smul_eq_of_mem_Lam hh a.2))
    (fun v => (continuous_orbit_robbaInterval v.1).subtype_mk _)
    ((ExpansionAux.eventually_smul_Lam n (pow_pos ExpansionAux.q_pos 2)).mono fun g hg v => hg v.1 v.2)
  exact ⟨N, C, δ, h1, h2, h3, fun a i => (h4 i a).trans_eq (mul_comm _ _),
    fun g hg a => (h5 g hg a).map (Lam p (n + 1)).val continuous_subtype_val⟩

theorem eventually_bound {W : Type} [NormedAddCommGroup W] {c : ℕ → W} {A C δ : ℝ} (pos : 0 < δ)
    (bound : ∀ k, ‖c k‖ ≤ A * C ^ k) : ∀ᶠ B : ℝ in atTop, (∀ k, ‖c k‖ ≤ B * B ^ k) ∧ (2 * B)⁻¹ ≤ δ := by
  have hA : 0 ≤ A := by simpa using (norm_nonneg _).trans (bound 0)
  filter_upwards [eventually_ge_atTop A, eventually_ge_atTop |C|, eventually_ge_atTop δ⁻¹] with B h₁ h₂ h₃
  have := inv_pos.2 pos
  refine ⟨fun k => (bound k).trans ?_, inv_le_of_inv_le₀ pos (by linarith)⟩
  calc A * C ^ k ≤ A * |C| ^ k := mul_le_mul_of_nonneg_left ((le_abs_self _).trans_eq (abs_pow _ _)) hA
    _ ≤ _ := by
      have := hA.trans h₁
      gcongr

end DeRhamLocal.TaylorAux
