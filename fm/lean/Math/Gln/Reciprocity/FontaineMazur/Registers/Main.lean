import Gln.Reciprocity.FontaineMazur.Registers.Equivariant
import Gln.Reciprocity.FontaineMazur.Registers.Places
import Gln.Reciprocity.FontaineMazur.Registers.Limit
import Gln.Reciprocity.FontaineMazur.Traces.UPlusStatement

noncomputable section

open Finset Real Discrete FontaineMazurTheory.Traces
open scoped NNReal BigOperators

namespace FontaineMazurTheory.Registers

variable {Ω : Type} [Finite Ω] [Nonempty Ω] {C first : ℕ} {γ : ℝ}

section Scaling

variable {M : Traces.Model} {σ : ∀ p, M.Place p → Equiv.Perm Ω} {x : M.Point Ω} {c : ℝ≥0}

theorem eta_smul (pos : 0 < c) (w b X : ℝ) : M.eta σ (c • x) w b X = c • M.eta σ x w (c * b) X := by
  simp only [Model.eta, Model.barycentre, M.relabel_smul, smul_smul, mul_assoc (c : ℝ), mul_div_assoc (c : ℝ),
    Real.toNNReal_inv, Real.toNNReal_mul c.coe_nonneg, Real.toNNReal_coe, mul_inv (a := c),
    mul_inv_cancel_left₀ pos.ne', mul_comm _ c]

theorem hasFibres_smul (h : M.HasFibres C first γ σ x) (pos : 0 < c) : M.HasFibres C first γ σ (c • x) := by
  have hc : (0 : ℝ) < c := pos
  have key {p j : ℕ} {b ν Γ L : ℝ} {y u : M.Point Ω}
      (le : 𝔼 v, (M.atDepth v (c * b * ν / Γ)).dis y (M.relabel (σ p v ^ j) u) ≤ ‖x‖ / L) :
      𝔼 v, (M.atDepth v (b * ν / Γ)).dis (c • y) (M.relabel (σ p v ^ j) (c • u)) ≤ ‖c • x‖ / L := by
    simp only [M.relabel_smul, M.atDepth_dis_smul, ← mul_expect, EuclideanCone.norm_smul, mul_div_assoc, mul_assoc] at le ⊢
    exact mul_le_mul_of_nonneg_left le hc.le
  refine ⟨fun h₁ h₂ h₃ hb hν => ?_, fun h₁ h₂ h₃ hb hν p hp le j hj => ?_⟩ <;> simp only [eta_smul pos]
  · obtain ⟨u, exceptions, ht, few, near⟩ := h.exists_fibre h₁ h₂ h₃ (mul_pos hc hb) hν
    exact ⟨c • u, exceptions, M.height_mono (M.height_smul ht c) (le_of_eq (by rw [EuclideanCone.norm_smul]; ring)),
      few, fun p hp le out j hj => key (near p hp le out j hj)⟩
  · exact key (h.of_large h₁ h₂ h₃ (mul_pos hc hb) hν p hp le j hj)

theorem hasFibres_zero (hγ : 0 ≤ γ) : M.HasFibres C first γ σ 0 := by
  have zero (e : Equiv.Perm Ω) := (M.isConeEmbedding_relabel e).map_zero
  have eta (w b X) : M.eta σ 0 w b X = 0 := by
    have := M.height_nonneg (M.height_gradient (Ω := Ω) (s := window w X) (fun _ h => (mem_window.1 h).1) fun _ _ => 0)
    have : M.gradient (Ω := Ω) (window w X) (fun _ _ => 0) = 0 := by simpa using this
    simp [Model.eta, Model.barycentre, zero, this]
  refine ⟨fun h₁ _ _ _ hν => ⟨0, ∅, ?_, ?_, by simp [eta, zero]⟩, by simp [eta, zero]⟩
  · simpa [EuclideanCone.zero_smul] using M.height_smul (M.height_whole Ω) 0
  · have := hγ.trans h₁
    rw [sum_empty]
    positivity

end Scaling

theorem exists_dist_truncate_le : ∃ T : ℝ, ∀ {Λ : DepthSpace} {G : Ground Λ} [Registers G] (z : PartitionProfile),
    ‖point (G := G) z‖ = 1 → ∀ {R : ℝ}, 0 < R → dist ((point (G := G) z).truncate R.toNNReal) (point z) ≤ T / R := by
  obtain ⟨c, hc⟩ : ∃ c : ℝ, 2 ^ 17 * 1 ^ 2 + 2 = c := ⟨_, rfl⟩
  refine ⟨√(8 * exp c), fun {_ G _} z norm R pos => le_of_sq_le_sq ?_ (by positivity)⟩
  have := (point (G := G) z).dist_truncate_sq_le (tail_le z) R.toNNReal
  rw [norm, hc, dist_comm, Real.coe_toNNReal _ pos.le, exp_sub] at this
  have le : R ^ 2 / 2 ≤ exp R := by linarith [quadratic_le_exp_of_nonneg pos.le]
  rw [div_pow, sq_sqrt (by positivity)]
  grw [this, ← le]
  exact le_of_eq (by field_simp; ring)

theorem exists_parameters (C : ℕ) (T : ℝ) : ∃ C' : ℕ, ∀ {γ L : ℝ}, 2 ≤ γ → γ ≤ L → ∃ M θ : ℝ,
    3 ≤ M ∧ γ ≤ M ∧ 0 ≤ θ ∧ θ ≤ 1 ∧ max 1 T / M ≤ θ ^ 2 ∧ 2 * (1000 * θ) ≤ L⁻¹ ^ 2 ∧ 4 * M ^ (C + 1) ≤ L ^ C' ∧
      C * (γ + log M) ≤ (γ + log L) ^ C' := by
  obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt (max 1 T * 2000 ^ 2) one_lt_two
  refine ⟨(k + 4) * (C + 1) + 2, fun {γ L} hγ le => ?_⟩
  have two : 2 ≤ L := hγ.trans le
  have one : 1 ≤ L := by linarith
  have four : 4 ≤ L ^ 2 := by nlinarith
  have logL := log_nonneg one
  refine ⟨L ^ (k + 4), (2000 * L ^ 2)⁻¹, le_trans (by linarith) (pow_le_pow_right₀ one (show 2 ≤ k + 4 by omega)),
    le.trans (le_self_pow₀ one (by omega)), by positivity, inv_le_one_of_one_le₀ (by linarith), ?_,
    le_of_eq (by field_simp; norm_num), ?_, ?_⟩
  · have := hk.le.trans (pow_le_pow_left₀ zero_le_two two k)
    rw [pow_add]
    field_simp
    linarith
  · rw [pow_add L ((k + 4) * (C + 1)) 2, pow_mul, mul_comm]
    gcongr
  · calc _ ≤ (((k + 4) * C : ℕ) : ℝ) * (γ + log L) := by
          rw [log_pow]
          push_cast
          nlinarith [show 0 ≤ (k + 3 : ℝ) * C * γ by positivity]
      _ ≤ 2 ^ ((k + 4) * C) * (γ + log L) := by gcongr; exact_mod_cast Nat.lt_two_pow_self.le
      _ ≤ (γ + log L) ^ ((k + 4) * C + 1) := by rw [pow_succ]; gcongr; linarith
      _ ≤ _ := pow_le_pow_right₀ (by linarith) (by nlinarith)

section Cover

variable {Λ : DepthSpace} {K : Type} [Fintype K] [Group K] {P : PrimeDepths Λ} {bad : Finset ℕ}
  {law : ℕ → K → ℝ} [UniformLaw bad law] (V : PlaceDepths P bad law) {G : Ground Λ} [Registers G]
  (act : K →* Equiv.Perm Ω)

abbrev onRegister : K →* LocalPerm := (Placement.std Ω 0).perm.comp act

theorem filt_eta (x : Point G Ω) (w : ℝ) {b X : ℝ} (hb : 0 < b) (hX : 0 < X) (good : ∀ p ∈ bad, p < X) :
    Point.filt ((V.model G).eta (fun _ v => act v.1) x w b X) = markEta V (onRegister act) x.filt w b X := by
  refine (Point.filt_smul ..).trans (congrArg _ ?_)
  refine (V.filt_gradient (fun p h => ⟨(mem_window.1 h).1, fun k => (good p k).not_ge (mem_window.1 h).2.1⟩)
    fun p g => (b * X / p).toNNReal • Point.relabel (act g) x).trans (barycentre_eq_barycentre fun y => ?_)
  refine sum_congr rfl fun v _ => ?_
  rw [Point.filt_smul, pairing_smul_right (V.nonneg ..), Real.coe_toNNReal _ (by positivity), Point.filt_relabel_perm]
  rfl

variable {V act} in
theorem Agree.expect_disagreement_le {p j : ℕ} {δ ε c : ℝ} {h y : Point G Ω} (a : Agree V (onRegister act) p j δ ε h.filt y.filt)
    (le : 2 * ε ≤ c ^ 2) (hc : 0 ≤ c) :
    𝔼 v : frobenii bad law p, ((V.model G).atDepth (p := p) v δ).dis y (Point.relabel (act v.1 ^ j) h) ≤ c := by
  have : Nonempty (frobenii bad law p) := V.equalPlaces.nonemptyPlace p
  have jensen (f : frobenii bad law p → ℝ) : (𝔼 v, f v) ^ 2 ≤ 𝔼 v, f v ^ 2 := by
    simpa only [mul_one, one_pow, Fintype.expect_const] using expect_mul_sq_le_sq_mul_sq univ f fun _ => 1
  refine le_of_sq_le_sq ((jensen _).trans (le_trans (le_of_mul_le_mul_left ?_ a.size_pos) le)) hc
  refine (V.expect_disagreement_sq a.prime a.good a.pos (fun _ => y) fun g => Point.relabel (act g ^ j) h).trans_le ?_
  have := a.sum_defect_le
  simp only [Point.filt_relabel_perm, ← map_pow act, MonoidHom.comp_apply] at this ⊢
  linarith

theorem exists_eq_point_of_isMark {x : Point G Ω} (h : G.points.IsMark x) : ∃ z, x.filt = point z := by
  obtain ⟨A, B, _, _, _, _, e, h⟩ := h
  have this (c : ℝ) : ∃ z, (Point.relabel e (.sum (.block G A c) 0)).filt = point z := by
    rw [← Point.read_std, Point.relabel_read, Point.sum_read, Point.zero_read, EuclideanCone.coneAdd_zero,
      Point.block_read]
    exact ⟨_, rfl⟩
  obtain rfl | rfl := h <;> exact this _

end Cover

theorem exists_hasFibres (C : ℕ) : ∃ C' : ℕ, ∀ {Λ : DepthSpace} {K : Type} [Fintype K] [Group K] {P : PrimeDepths Λ}
    {bad : Finset ℕ} {law : ℕ → K → ℝ} [UniformLaw bad law] {V : PlaceDepths P bad law} {G : Ground Λ} [Registers G]
    {first : ℕ} {γ : ℝ}, Fibres.HasFibres V G.toBundle C γ → (∀ p ∈ bad, p < first) → 2 ≤ γ → first ≤ γ →
    ∀ {Ω : Type} [Finite Ω] [Nonempty Ω] (act : K →* Equiv.Perm Ω) (x : Point G Ω), (∃ z, x.filt = point z) →
      (V.model G).HasFibres C' first γ (fun _ v => act v.1) x := by
  obtain ⟨T, tails⟩ := exists_dist_truncate_le
  obtain ⟨C', parameters⟩ := exists_parameters C T
  refine ⟨C', ?_⟩
  intro Λ K _ _ P bad law _ V G _ first γ fibres small hγ first_le Ω _ _ act
  suffices unit : ∀ (x : Point G Ω) z, x.filt = point z → ‖x‖ = 1 →
      (V.model G).HasFibres C' first γ (fun _ v => act v.1) x by
    rintro x ⟨z, hz⟩
    obtain rfl | ne := eq_or_ne x 0
    · exact hasFibres_zero (by linarith)
    obtain ⟨c, hc⟩ : ∃ c : ℝ≥0, ‖x‖ = c := ⟨⟨_, EuclideanCone.norm_nonneg x⟩, rfl⟩
    have pos : 0 < c := pos_iff_ne_zero.2 fun h => ne (by simpa [h] using hc)
    have := hasFibres_smul (unit (c⁻¹ • x) (c⁻¹ • z) (by rw [point_smul, ← hz]; rfl)
      (by simp [EuclideanCone.norm_smul, hc, pos.ne'])) pos
    rwa [smul_inv_smul₀ pos.ne'] at this
  intro x z hz norm
  have setup {L w b ν : ℝ} (le : γ ≤ L) (hw : w ≤ 1) (hb : 0 < b) (hν : 0 < ν) : ∃ M θ,
      MarkSetup V x.filt C γ w b M ν (b * ν / (γ + log L) ^ C') θ ∧ 2 * (1000 * θ) ≤ (‖x‖ / L) ^ 2 ∧
        4 * M ^ (C + 1) ≤ L ^ C' ∧ 0 ≤ M ^ C ∧ M ^ C + 3 * γ ≤ L ^ C' := by
    obtain ⟨M, θ, three, hM, θ₀, θ₁, error, precise, height, depth⟩ := parameters hγ le
    have := log_nonneg (show 1 ≤ L by linarith)
    have one : 1 ≤ M := by linarith
    refine ⟨M, θ, ⟨fibres, norm.le, hz ▸ htLE_point z, hw, hb, hν, by positivity, ?_, three, hM, θ₀, θ₁, ?_, ?_⟩,
      by rwa [norm, one_div], height, by positivity, ?_⟩
    · grw [depth, div_mul_cancel₀ _ (by positivity)]
    · grw [← error, ← le_max_left, one_div]
    · rw [hz]
      exact (tails z (hz ▸ norm) (by linarith)).trans (by grw [← error, ← le_max_right])
    · linarith [le_self_pow₀ one C.add_one_ne_zero, pow_le_pow_right₀ one (C.le_add_right 1)]
  have eta (w) {b X : ℝ} (hb : 0 < b) (le : γ ≤ X) := filt_eta V act x w hb (X := X) (by linarith)
    fun p h => (Nat.cast_lt.2 (small p h)).trans_le (first_le.trans le)
  have good {p} (le : first ≤ p) : p ∉ bad := fun h => (small p h).not_ge le
  have nonneg {L} (le : γ ≤ L) : 0 ≤ ‖x‖ / L := div_nonneg (EuclideanCone.norm_nonneg x) (by linarith)
  refine ⟨fun {L w b ν} le _ hw hb hν => ?_, fun {L w b ν} le _ hw hb large p hp from_first j hj => ?_⟩
  · obtain ⟨M, θ, s, precise, height, -, bound⟩ := setup le hw hb hν
    obtain ⟨u, exceptions, isPoint, ht, few, agree⟩ := s.near (onRegister act) (Q := .std Ω 0)
      fun g => x.filt_relabel_perm (act g) ▸ Point.isPoint _
    let low := (Ioc 0 ⌊γ / ν⌋₊).filter Nat.Prime
    refine ⟨Point.mk u isPoint, exceptions ∪ low, ht.mono ?_, ?_, fun p hp from_first out j hj => ?_⟩
    · grw [height, norm]; simp
    · have h₁ : ∑ p ∈ low, log p ≤ log 4 * (γ / ν) := Chebyshev.theta_le_log4_mul_x (by positivity)
      have h₂ := sum_union_inter (s₁ := exceptions) (s₂ := low) (f := fun p => log p)
      have h₃ : 0 ≤ ∑ p ∈ exceptions ∩ low, log p := sum_nonneg fun p _ => log_natCast_nonneg p
      grw [log_le_sub_one_of_pos four_pos, div_eq_mul_inv] at h₁
      grw [← bound]
      linarith
    · rw [notMem_union] at out
      have : γ / ν < p := Nat.lt_of_floor_lt (by simpa [low, hp, hp.pos] using out.2)
      have far : γ ≤ p ^ j * ν := (div_le_iff₀ hν).1 (this.le.trans (le_self_pow₀ (mod_cast hp.one_le) (by omega)))
      refine Agree.expect_disagreement_le ?_ precise (nonneg le)
      rw [eta w hb far]
      exact agree hp (good from_first) out.1 hj
  · have hν : 0 < ν := (pow_pos (by linarith) _).trans_le large
    obtain ⟨M, θ, s, precise, -, pos, bound⟩ := setup le hw hb hν
    have far : γ ≤ ν := by linarith
    refine Agree.expect_disagreement_le ?_ precise (nonneg le)
    rw [eta w hb far, eta w hb (far.trans (le_mul_of_one_le_left hν.le (one_le_pow₀ (mod_cast hp.one_le))))]
    exact s.far _ (by linarith) hp (good from_first) hj

theorem uPlus_of_hasFibres (C : ℕ) (h : ∀ (F : Type) [Field F] [NumberField F] [IsGalois ℚ F] (γ : ℝ), 2 ≤ γ →
    (∀ p ∈ Primes.ramified F, p ≤ γ) → NumberField.logRootDiscr F ≤ γ →
    ∃ (Λ : DepthSpace) (G : Ground Λ) (P : PrimeDepths Λ) (V : PlaceDepths P (Primes.ramified F) (Primes.law F)),
      Nonempty (Registers G) ∧ Fibres.HasFibres V G.toBundle C γ) : UPlus := by
  obtain ⟨C', main⟩ := exists_hasFibres C
  refine ⟨C', fun F _ _ _ first γ _ small hγ first_le discr => ?_⟩
  obtain ⟨Λ, G, P, V, ⟨_⟩, fibres⟩ := h F γ hγ (fun p h => (Nat.cast_le.2 (small p h).le).trans first_le) discr
  exact ⟨V.model G, fun _ v => v.1, fun p hp le => V.expect_frobenii hp fun h => (small p h).not_ge le,
    fun Ω _ _ act x mark => main fibres small hγ first_le act x (exists_eq_point_of_isMark mark)⟩

end FontaineMazurTheory.Registers
