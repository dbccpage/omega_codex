import Gln.PadicHodgeTheory.DeRham.TateSen.NormalizedTraces
import Gln.PadicHodgeTheory.DeRham.Invariants.AxSenTate

noncomputable section

namespace DeRhamLocal.TraceIAux

variable {p : ℕ} [Fact p.Prime]

local notation "𝐪" => (p : ℝ)⁻¹

theorem exists_add_eq {A : Type} [NormedAddCommGroup A] [CompleteSpace A] (S : AddSubgroup A)
    (closed : IsClosed (S : Set A)) (f : A →+ A) (mem : ∀ x ∈ S, f x ∈ S) {κ : ℝ} (nonneg : 0 ≤ κ) (lt : κ < 1)
    (le : ∀ x ∈ S, ‖f x‖ ≤ κ * ‖x‖) {a : A} (ha : a ∈ S) : ∃ b ∈ S, b + f b = a := by
  have : CompleteSpace S := closed.completeSpace_coe
  let F : S → S := fun x => ⟨a - f x, S.sub_mem ha (mem _ x.2)⟩
  have hF : ContractingWith ⟨κ, nonneg⟩ F := ⟨lt, LipschitzWith.of_dist_le_mul fun x y => by
    rw [Subtype.dist_eq, Subtype.dist_eq, dist_eq_norm, dist_eq_norm]
    change ‖a - f x - (a - f y)‖ ≤ κ * _
    rw [sub_sub_sub_cancel_left, ← map_sub, norm_sub_rev (x : A)]
    exact le _ (S.sub_mem y.2 x.2)⟩
  have e := congrArg Subtype.val (ContractingWith.fixedPoint_isFixedPt hF)
  exact ⟨_, (ContractingWith.fixedPoint F hF).2, (sub_eq_iff_eq_add.1 e).symm⟩

section
variable {A : Type} [NormedRing A] {T T₀ : Subring A} {γ : A →+* A} {R : A → A} {c : ℝ}

theorem proj_sub (h : TateSen T T₀ γ R c) {x y : A} (hx : x ∈ T) (hy : y ∈ T) : R (x - y) = R x - R y := by
  rw [eq_sub_iff_add_eq, ← h.proj_add _ (T.sub_mem hx hy) _ hy, sub_add_cancel]

theorem continuousOn_proj (h : TateSen T T₀ γ R c) : ContinuousOn R T :=
  (LipschitzOnWith.of_dist_le_mul (K := ⟨c, zero_le_one.trans h.one_le⟩) fun x hx y hy => by
    rw [dist_eq_norm, dist_eq_norm, ← proj_sub h hx hy]
    exact h.norm_proj _ (T.sub_mem hx hy)).continuousOn

theorem isClosed_image [CompleteSpace A] (h : TateSen T T₀ γ R c) :
    IsClosed {x | ∃ y ∈ T, R y = 0 ∧ γ y - y = x} := by
  have hK : IsClosed ((T : Set A) ∩ R ⁻¹' {0}) :=
    (continuousOn_proj h).preimage_isClosed_of_isClosed h.closed isClosed_singleton
  have := hK.completeSpace_coe
  let f : ↥((T : Set A) ∩ R ⁻¹' {0}) → A := fun y => γ y - y
  have iso : Isometry γ := AddMonoidHomClass.isometry_of_norm γ h.norm_map
  have uc : UniformContinuous f :=
    (iso.uniformContinuous.comp uniformContinuous_subtype_val).sub uniformContinuous_subtype_val
  have anti : AntilipschitzWith ⟨c, zero_le_one.trans h.one_le⟩ f := AntilipschitzWith.of_le_mul_dist fun x y => by
    rw [Subtype.dist_eq, dist_eq_norm, dist_eq_norm]
    have := h.lower _ (T.sub_mem x.2.1 y.2.1) (by
      rw [proj_sub h x.2.1 y.2.1, show R x = 0 from x.2.2, show R y = 0 from y.2.2, sub_zero])
    rw [map_sub, sub_sub_sub_comm] at this
    exact this
  convert anti.isClosed_range uc using 1
  ext x
  exact ⟨fun ⟨y, m, z, e⟩ => ⟨⟨y, m, z⟩, e⟩, fun ⟨y, e⟩ => ⟨y, y.2.1, y.2.2, e⟩⟩
end

theorem robbaInterval_ext {a b : ExtendedRobbaInterval p} (h₁ : res p a = res p b) (h₂ : frob p a = frob p b) : a = b :=
  Subtype.ext (Prod.ext h₁ h₂)

theorem res_smul (g : PadicAbsoluteGaloisGroup₃ p) (b : ExtendedRobbaInterval p) : res p (g • b) = g • res p b := res_robbaIntervalMap _ b
theorem frob_smul (g : PadicAbsoluteGaloisGroup₃ p) (b : ExtendedRobbaInterval p) : frob p (g • b) = g • frob p b := frob_robbaIntervalMap _ b

theorem mem_LamInf {b : ExtendedRobbaInterval p} : b ∈ LamInf p ↔ res p b ∈ CyclotomicLimitField p ∧ frob p b ∈ CyclotomicLimitField p :=
  ⟨res_and_frob_mem_cyclotomicLimit, fun h => mem_LamInf_iff.2 fun g hg => robbaInterval_ext
    (by rw [res_smul, smul_eq_of_mem_cyclotomicLimit hg h.1]) (by rw [frob_smul, smul_eq_of_mem_cyclotomicLimit hg h.2])⟩

theorem mem_Lam {n : ℕ} {b : ExtendedRobbaInterval p} : b ∈ Lam p n ↔ res p b ∈ CyclotomicLayerField₂ p (n + 1) ∧ frob p b ∈ CyclotomicLayerField₂ p n := Iff.rfl

theorem Lam_le_LamInf (n : ℕ) : Lam p (n + 1) ≤ LamInf p := fun _ h =>
  mem_LamInf.2 ⟨cyclotomicLevel_le_cyclotomicLimit _ h.1, cyclotomicLevel_le_cyclotomicLimit _ h.2⟩

theorem Lam_mono {m n : ℕ} (h : m ≤ n) : Lam p (m + 1) ≤ Lam p (n + 1) := by
  induction h with
  | refl => exact le_rfl
  | step _ ih => exact ih.trans fun _ h => ⟨cyclotomicLevel_le_succ _ h.1, cyclotomicLevel_le_succ _ h.2⟩

theorem smul_mem_Lam (g : PadicAbsoluteGaloisGroup₃ p) {n : ℕ} {b : ExtendedRobbaInterval p} (h : b ∈ Lam p (n + 1)) : g • b ∈ Lam p (n + 1) :=
  mem_Lam.2 ⟨by rw [res_smul]; exact smul_mem_cyclotomicLayerField g h.1, by rw [frob_smul]; exact smul_mem_cyclotomicLayerField g h.2⟩

theorem isClosed_Lam (n : ℕ) : IsClosed (Lam p n : Set (ExtendedRobbaInterval p)) :=
  ((Subalgebra.isClosed_topologicalClosure _).preimage continuous_res).inter
    ((Subalgebra.isClosed_topologicalClosure _).preimage continuous_frob)

theorem cyclotomicTeichmullerRobba_mem_layerField₄ (n : ℕ) : CyclotomicTeichmullerRobba p n ∈ CyclotomicLayerField₂ p n :=
  Subalgebra.le_topologicalClosure _ (Algebra.subset_adjoin (.inl rfl))

theorem cyclotomicTeichmullerInterval_mem_level (n : ℕ) : CyclotomicTeichmullerInterval p (n + 1) ∈ Lam p n :=
  mem_Lam.2 ⟨cyclotomicTeichmullerRobba_mem_layerField₄ _, by rw [frob_cyclotomicTeichmullerInterval]; exact cyclotomicTeichmullerRobba_mem_layerField₄ _⟩

theorem EI_mem_intervalLevelLimit (n : ℕ) : CyclotomicTeichmullerInterval p n ∈ LamInf p :=
  Subalgebra.le_topologicalClosure _ (Algebra.subset_adjoin (.inr ⟨n, rfl⟩))

theorem inv_mem_Lam {n : ℕ} {u w : ExtendedRobbaInterval p} (h : u ∈ Lam p (n + 1)) (e : u * w = 1) : w ∈ Lam p (n + 1) := by
  have e₁ : res p w = (res p u)⁻¹ := eq_inv_of_mul_eq_one_right (by rw [← map_mul, e, map_one])
  have e₂ : frob p w = (frob p u)⁻¹ := eq_inv_of_mul_eq_one_right (by rw [← map_mul, e, map_one])
  exact mem_Lam.2 ⟨by rw [e₁]; exact inv_mem_cyclotomicLayerField h.1, by rw [e₂]; exact inv_mem_cyclotomicLayerField h.2⟩

theorem cyclotomicTeichmullerInterval_add_pow₂ (n m : ℕ) : CyclotomicTeichmullerInterval p (n + m) ^ p ^ m = CyclotomicTeichmullerInterval p n := by
  induction m with
  | zero => simp
  | succ m ih => rw [pow_succ', pow_mul, ← add_assoc, EI_succ_pow_p_eq, ih]

theorem LamInf_induction (n : ℕ) (S : AddSubmonoid (ExtendedRobbaInterval p)) (closed : IsClosed (S : Set (ExtendedRobbaInterval p)))
    (base : ∀ a ∈ Lam p (n + 1), a ∈ S)
    (piece : ∀ N i, n ≤ N → ¬ p ∣ i → ∀ a ∈ Lam p (N + 1), CyclotomicTeichmullerInterval p (N + 3) ^ i * a ∈ S) :
    ∀ b ∈ LamInf p, b ∈ S := by
  have mono : ∀ m j, ∀ a ∈ Lam p (n + 1), CyclotomicTeichmullerInterval p (n + 2 + m) ^ j * a ∈ S := by
    intro m
    induction m with
    | zero => exact fun j a ha => base _ (mul_mem (pow_mem (cyclotomicTeichmullerInterval_mem_level _) _) ha)
    | succ m ih =>
      intro j a ha
      by_cases hj : p ∣ j
      · obtain ⟨j, rfl⟩ := hj
        rw [pow_mul, ← add_assoc, EI_succ_pow_p_eq]
        exact ih j a ha
      · have := piece (n + m) j (by omega) hj a (Lam_mono (by omega) ha)
        rwa [show n + m + 3 = n + 2 + (m + 1) by omega] at this
  have key : ∀ b ∈ Algebra.adjoin ℚ_[p] (insert (Ring.inverse (CyclotomicTeichmullerInterval p 2 - 1)) (Set.range (CyclotomicTeichmullerInterval p))),
      ∀ m j, ∀ a ∈ Lam p (n + 1), b * (CyclotomicTeichmullerInterval p (n + 2 + m) ^ j * a) ∈ S := by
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
        · have : Ring.inverse (CyclotomicTeichmullerInterval p 2 - 1) ∈ Lam p (n + 1) := Lam_mono (Nat.zero_le n)
            (inv_mem_Lam (sub_mem (cyclotomicTeichmullerInterval_mem_level 1) (one_mem _)) (Ring.mul_inverse_cancel _ (isUnit_cyclotomicTeichmullerInterval_sub_one 0)))
          have := ih m j _ (mul_mem this ha)
          convert this using 1
          ring
        · have := ih (m + l) (p ^ (n + 2 + m) + p ^ l * j) a ha
          rw [pow_add, pow_mul, ← add_assoc, cyclotomicTeichmullerInterval_add_pow₂, add_comm (n + 2 + m) l, cyclotomicTeichmullerInterval_add_pow₂] at this
          convert this using 1
          ring
  intro b hb
  refine closure_minimal (fun x hx => ?_) closed hb
  simpa using key x hx 0 0 1 (one_mem _)

theorem one_lt_p : (1 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt

theorem norm_cyclotomicTeichmullerRobba_sub_one_pos₂ (n : ℕ) : 0 < ‖CyclotomicTeichmullerRobba p (n + 1) - 1‖ := by
  rw [norm_cyclotomicTeichmullerRobba_sub_one]
  have := one_lt_p (p := p)
  positivity

theorem norm_cyclotomicTeichmullerRobba_le_one (n : ℕ) : ‖CyclotomicTeichmullerRobba p n‖ ≤ 1 := norm_toRobba_le_one _

theorem norm_cyclotomicTeichmullerRobba_sub_one_le_one (n : ℕ) : ‖CyclotomicTeichmullerRobba p n - 1‖ ≤ 1 := by
  rw [sub_eq_add_neg]
  exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le (norm_cyclotomicTeichmullerRobba_le_one n) (by simp))

theorem norm_cyclotomicTeichmullerRobba_sub_one_lt_mul (j : ℕ) {k : ℕ} (two : 2 ≤ k) :
    ‖CyclotomicTeichmullerRobba p (j + 2) - 1‖ < ‖CyclotomicTeichmullerRobba p (j + 3) - 1‖ * ‖CyclotomicTeichmullerRobba p (j + 1 + k + 1) - 1‖ := by
  have h1 := one_lt_p (p := p)
  have h2 : (2 : ℝ) ≤ p := by exact_mod_cast (Fact.out : p.Prime).two_le
  have hq : (0 : ℝ) < 𝐪 := by positivity
  have hr : 0 < rad p := hq.trans inv_lt_rad
  have h0 : (0 : ℝ) < p - 1 := by linarith
  rw [norm_cyclotomicTeichmullerRobba_sub_one (j + 1), norm_cyclotomicTeichmullerRobba_sub_one (j + 2), norm_cyclotomicTeichmullerRobba_sub_one, ← Real.rpow_add hq]
  refine Real.rpow_lt_rpow_of_exponent_gt hq (inv_lt_one_of_one_lt₀ h1) ?_
  have a : rad p / (((p : ℝ) - 1) * (p : ℝ) ^ (j + 1 + k)) < rad p / (((p : ℝ) - 1) * (p : ℝ) ^ (j + 2)) :=
    div_lt_div_of_pos_left hr (by positivity)
      (mul_lt_mul_of_pos_left (pow_lt_pow_right₀ h1 (by omega)) h0)
  have b : rad p / (((p : ℝ) - 1) * (p : ℝ) ^ (j + 1)) = p * (rad p / (((p : ℝ) - 1) * (p : ℝ) ^ (j + 2))) := by
    field_simp
    ring
  have c : 0 < rad p / (((p : ℝ) - 1) * (p : ℝ) ^ (j + 2)) := by positivity
  nlinarith

theorem exists_contraction {γ : PadicAbsoluteGaloisGroup₃ p} {k : ℕ} (hγ : ‖cyclotomicCharSubOne γ‖ = 𝐪 ^ k) (two : 2 ≤ k) (j : ℕ) :
    ∃ κ : ℝ, 0 ≤ κ ∧ κ < 1 ∧ ∀ a ∈ CyclotomicLayerField₂ p (j + 1 + k + 1), ∀ u w : ExtendedRobbaField p, ‖u‖ = ‖CyclotomicTeichmullerRobba p (j + 3) - 1‖ → u * w = 1 →
      ‖w * (1 + u) * (γ • a - a)‖ ≤ κ * ‖a‖ := by
  have p₁ := norm_cyclotomicTeichmullerRobba_sub_one_pos₂ (p := p) (j + 2)
  have p₂ := norm_cyclotomicTeichmullerRobba_sub_one_pos₂ (p := p) (j + 1 + k)
  refine ⟨‖CyclotomicTeichmullerRobba p (j + 2) - 1‖ / (‖CyclotomicTeichmullerRobba p (j + 3) - 1‖ * ‖CyclotomicTeichmullerRobba p (j + 1 + k + 1) - 1‖), by positivity,
    (div_lt_one (by positivity)).2 (norm_cyclotomicTeichmullerRobba_sub_one_lt_mul j two), fun a ha u w hu e => ?_⟩
  obtain ⟨v, -, -, hv, -, ev⟩ := exists_smul_cyclotomicTeichmullerInterval_pow_eq hγ j (i := 1) (Fact.out : p.Prime).not_dvd_one
  have e₁ : γ • CyclotomicTeichmullerRobba p (j + 1 + k + 1) - CyclotomicTeichmullerRobba p (j + 1 + k + 1) =
      (CyclotomicTeichmullerRobba p (j + 2) - 1) * res p v * CyclotomicTeichmullerRobba p (j + 1 + k + 1) := by
    have := congrArg (res p) ev
    rw [show j + 2 + k = j + 1 + k + 1 by omega] at this
    simp only [res_smul, pow_one, map_mul, map_add, map_sub, map_one] at this
    unfold CyclotomicTeichmullerRobba
    rw [this]
    ring
  have n₁ : ‖γ • CyclotomicTeichmullerRobba p (j + 1 + k + 1) - CyclotomicTeichmullerRobba p (j + 1 + k + 1)‖ ≤ ‖CyclotomicTeichmullerRobba p (j + 2) - 1‖ := by
    rw [e₁, norm_mul, norm_mul, hv, mul_one]
    exact mul_le_of_le_one_right (norm_nonneg _) (norm_cyclotomicTeichmullerRobba_le_one _)
  have n₂ := (norm_smul_sub_le γ ha).trans (mul_le_mul_of_nonneg_right n₁ (norm_nonneg a))
  have n₃ : ‖1 + u‖ ≤ 1 :=
    (IsUltrametricDist.norm_add_le_max _ _).trans (max_le (by simp) (hu.trans_le (norm_cyclotomicTeichmullerRobba_sub_one_le_one _)))
  have n₄ : ‖CyclotomicTeichmullerRobba p (j + 3) - 1‖ * ‖w‖ = 1 := by rw [← hu, ← norm_mul, e, norm_one]
  rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity), norm_mul, norm_mul]
  calc _ = (‖CyclotomicTeichmullerRobba p (j + 3) - 1‖ * ‖w‖) * ‖1 + u‖ * (‖γ • a - a‖ * ‖CyclotomicTeichmullerRobba p (j + 1 + k + 1) - 1‖) := by ring
    _ ≤ 1 * (‖CyclotomicTeichmullerRobba p (j + 2) - 1‖ * ‖a‖) := by
      rw [n₄, one_mul]
      exact mul_le_mul n₃ n₂ (by positivity) zero_le_one
    _ = _ := one_mul _

theorem exists_solve {γ : PadicAbsoluteGaloisGroup₃ p} {k N i : ℕ} (hγ : ‖cyclotomicCharSubOne γ‖ = 𝐪 ^ k) (two : 2 ≤ k) (le : k + 1 ≤ N)
    (cop : ¬ p ∣ i) {a : ExtendedRobbaInterval p} (ha : a ∈ Lam p (N + 1)) :
    ∃ b ∈ Lam p (N + 1), γ • (CyclotomicTeichmullerInterval p (N + 3) ^ i * b) - CyclotomicTeichmullerInterval p (N + 3) ^ i * b = CyclotomicTeichmullerInterval p (N + 3) ^ i * a := by
  obtain ⟨j, rfl⟩ : ∃ j, N = j + 1 + k := ⟨N - (k + 1), by omega⟩
  obtain ⟨v, mv, uv, v₁, v₂, ev⟩ := exists_smul_cyclotomicTeichmullerInterval_pow_eq hγ (j + 2) cop
  rw [show j + 2 + 2 + k = j + 1 + k + 3 by omega] at ev
  obtain ⟨w, hw⟩ := ((isUnit_cyclotomicTeichmullerInterval_sub_one (j + 2)).mul uv).exists_right_inv
  set u := (CyclotomicTeichmullerInterval p (j + 2 + 2) - 1) * v with hu
  have mu : u ∈ Lam p (j + 1 + k + 1) :=
    Lam_mono (by omega) (mul_mem (sub_mem (cyclotomicTeichmullerInterval_mem_level _) (one_mem _)) mv)
  have mw := inv_mem_Lam mu hw
  obtain ⟨κ₁, a₁, b₁, c₁⟩ := exists_contraction hγ two (j + 1)
  obtain ⟨κ₂, a₂, b₂, c₂⟩ := exists_contraction hγ two j
  let f : ExtendedRobbaInterval p →+ ExtendedRobbaInterval p := AddMonoidHom.mk' (fun x => w * (1 + u) * (γ • x - x)) fun x y => by
    rw [smul_add]; ring
  obtain ⟨b, mb, eb⟩ := exists_add_eq (Lam p (j + 1 + k + 1)).toSubring.toAddSubgroup (isClosed_Lam _) f
    (fun x hx => (mul_mem (mul_mem mw (add_mem (one_mem _) mu)) (sub_mem (smul_mem_Lam γ hx) hx) :
      w * (1 + u) * (γ • x - x) ∈ Lam p (j + 1 + k + 1)))
    (le_max_of_le_left a₁) (max_lt b₁ b₂) (fun x hx => by
      change ‖w * (1 + u) * (γ • x - x)‖ ≤ _
      have hx : x ∈ Lam p (j + 1 + k + 1) := hx
      rw [norm_robbaInterval_eq_max, norm_robbaInterval_eq_max]
      simp only [map_mul, map_add, map_sub, map_one, res_smul, frob_smul]
      refine max_le ((c₁ _ ?_ _ _ ?_ ?_).trans ?_) ((c₂ _ hx.2 _ _ ?_ ?_).trans ?_)
      · rw [show j + 1 + 1 + k + 1 = j + 1 + k + 1 + 1 by omega]; exact hx.1
      · rw [hu, map_mul, norm_mul, v₁, mul_one, map_sub, map_one]; rfl
      · rw [← map_mul, hw, map_one]
      · exact mul_le_mul (le_max_left _ _) (le_max_left _ _) (norm_nonneg _) (le_max_of_le_left a₁)
      · rw [hu, map_mul, norm_mul, v₂, mul_one, map_sub, map_one, frob_cyclotomicTeichmullerInterval]
      · rw [← map_mul, hw, map_one]
      · exact mul_le_mul (le_max_right _ _) (le_max_right _ _) (norm_nonneg _) (le_max_of_le_left a₁))
    (a := w * a) (mul_mem mw ha : w * a ∈ Lam p (j + 1 + k + 1))
  refine ⟨b, mb, ?_⟩
  change b + w * (1 + u) * (γ • b - b) = w * a at eb
  rw [smul_mul', ev]
  linear_combination (CyclotomicTeichmullerInterval p (j + 1 + k + 3) ^ i * u) * eb +
    (CyclotomicTeichmullerInterval p (j + 1 + k + 3) ^ i * (a - (1 + u) * (γ • b - b))) * hw

end DeRhamLocal.TraceIAux
