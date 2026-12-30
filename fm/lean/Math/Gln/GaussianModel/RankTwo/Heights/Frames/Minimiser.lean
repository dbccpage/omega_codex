import Gln.GaussianModel.RankTwo.Heights.Frames.BalanceDescent
import Gln.GaussianModel.RankTwo.Foundations.SampledSystems.ChangeOfBasis

namespace RankTwoForms.Heights.Space
open GaussianFoundations GaussianFoundations.Galois Maass ValuedField Set
variable {K : Lin} [Tensor K] [ValuedField K] {P : Type} {v : Weight P} {R : K.Sub Unit} {N C : Space K P} {J : K.Mod Unit} {θ Θ η ξ μ ρ e d d' : ℝ}

theorem Valid.exists_iso (n : N.Valid) (i : J ≤ N.lat) (w : N.lat ≲ J) : ∃ (Y : _) (U : Set Site), N.toSample₂.Iso Y ∧ U.Countable ∧ ∀ C : Space K P, C.Valid →
    Disjoint (N.sites ∪ U) C.sites → ∀ (v : Weight P) θ η μ, v.Balanced θ η μ (J * C.lat) (N * C).kernel → (Y * C.toSample₂).BalancedAt v θ η μ := by
  have := n.hasLim
  have s : span J = N.source := by simpa using le_antisymm (span.mono i) w.span_le
  obtain ⟨b⟩ := s ▸ nonempty_basis_span J
  have φ := b.iso
  rw [core_eq_bot (by within), s] at φ
  obtain ⟨U, u, o⟩ := Site.exists_large (eventually_on b.rel)
  have iso := Samp.iso_sampled_relImage φ.symm N.kernel
  refine ⟨_, U, iso, u, fun C c d v θ η μ h => ?_⟩
  have := c.hasLim; have := n.source_on; have := c.source_on
  have k {Z : K.Sub Unit} (z : On C.sites Z) : b.rel.relImage (N.source ⊓ Z) = N.source ⊓ Z := by
    simpa [φ.relImage_source] using relImage_inf_pow (Z := Z) φ (by sites) N.source
  have e₁ : (sub b.rel).relImage (ValuedField.lat (N.source ⊓ C.source)) = J * C.lat := by
    have := smul_relImage (I := C.lat) (Y := N.lat) (R := b.rel)
    rw [← Basis.up, b.up_lat, ← mul_eq_smul, ← mul_eq_smul, mul_comm, lat_mul_lat (Q := C.source) (Q' := N.source), inf_comm C.source] at this
    exact (this.trans (inf_of_le_left (by simp [← span_le_iff, k c.source_on]))).symm
  have e₂ (z) : b.rel.relImage (b.rel.relSymm.relImage (N.kernel z) ⊔ C.kernel z) = N.source ⊓ (N * C).kernel z := by
    rw [φ.relImage_sup φ.symm.relImage_le, ← relImage_source_inf φ (C.kernel z), k (c.kernel_on z)]
    simpa [φ.relImage_relPreimage, inf_comm] using
      (Heights.inf_inf_sup (N' := ⊤) n.source_on (n.kernel_on z) (Class.top _) (On.compl (c.kernel_on z) (by sites))).symm
  have := (n.mul c (by sites)).hasLim
  have e₃ := v.hullAt_relImage (M := ValuedField.lat (N.source ⊓ C.source)) φ θ μ (inf_le_left.trans (sub.mono inf_le_left))
    fun z => b.rel.relSymm.relImage (N.kernel z) ⊔ C.kernel z
  simp only [e₁, e₂] at e₃
  rw [Samp.BalancedAt, ← (iso.mul_right _).rank_eq, ← toSample₂, ← toSample_mul n c (by sites), toSample₂, toSample₂,
    sampled_mul_of_disjoint d (On.inl n.source_on) (fun z => by simp; sites [n.kernel_on z]) c.source_on c.kernel_on]
  simp only [Samp.hullAt_sampled, Samp.mean_rank_sampled, ← e₃]
  rw [v.hullAt_inf_kernel θ μ (span_le_iff.1 (by simp [s]))]
  simpa [Weight.Balanced, s] using h

variable [v.IsMean]

theorem Spans.balanced (s : N.Spans C ((N * C).zero (Θ + θ) R) ρ (e * μ)) (r : (N * C).IsRel v R ξ (ρ * μ)) (n : N.Valid) (c : C.Valid)
    (o : Disjoint N.sites C.sites) (i : J ≤ N.lat) (w : twist Θ N.lat ≤ J) (j : Lies N.sites J)
    (gain : len N.lat J ≤ μ * N.rank * (Θ - N.share v (fun _ => Θ) J - Θ * d)) (b : (N * C).toSample₂.BalancedAt v Θ d' (ρ * μ))
    (k : (Θ + θ) * (d' + ξ) + e - Θ * d ≤ θ * η) (p : 0 < θ := by positivity) (p' : 0 < Θ := by positivity) (q : 0 ≤ μ := by positivity)
    (q' : 0 ≤ ρ := by positivity) : v.Balanced θ η (ρ * μ) (J * C.lat) (N * C).kernel := by
  have := n.rank_pos; have := c.rank_pos; have := n.lies; have := c.lies
  have w₁ : N.lat ≲ J := ⟨Θ, w⟩
  have le := mul_le_lat n c o i le_rfl j c.lies
  have w₂ : twist (Θ + θ) (N * C).lat ≤ twist θ (J * C.lat) := by
    rw [add_comm, ← twist_twist, lat_mul n c o, ← twist_mul Θ]; exact (twist θ).mono (mul_le_mul_of_apart w le_rfl)
  rw [Weight.balanced_iff p (by within), span_mul, show span J = N.source by simpa using le_antisymm (span.mono i) w₁.span_le, span_lat, ← mul_source,
    r.valid.mean_share]
  refine le_of_mul_le_mul_left ?_ p
  obtain ⟨Q, m, -⟩ := v.exists_isLenMinimiser (ρ * μ) (J * C.lat) (ValuedField.vanish (J * C.lat) (N * C).kernel fun _ => θ)
  have l := m.le
  have w₃ : (N * C).lat ≲ Q := ⟨_, w₂.trans m.twist_le⟩
  rw [v.mul_deficitAt θ, m.lengthDeficit_eq]
  have h₁ := v.lenShare_mono (X := J * C.lat) (C := fun z => (N * C).vanish (fun _ => Θ + θ) z ⊔ Q)
    (B := fun z => ValuedField.vanish (J * C.lat) (N * C).kernel (fun _ => θ) z ⊔ Q) (fun z => sup_le_sup_right (sup_le_sup_right w₂ _) _) le_rfl
  rw [r.valid.lenShare_quot v l fun _ => Θ + θ, share_mul_right n c o v _ (by sites)] at h₁
  have h₂ : N.share v (fun _ => Θ + θ) J ≤ N.share v (fun _ => Θ) J + θ := by
    have := v.lenShare_mono (X := N.lat) (C := fun z => N.vanish (fun _ => Θ + θ) z ⊔ J) (B := fun z => N.vanish (fun _ => Θ) z ⊔ J)
      (fun z => sup_le_sup_right (vanish_le_vanish (by linarith)) _) le_rfl
    rw [n.lenShare_quot v i fun _ => Θ, n.lenShare_quot v i fun _ => Θ + θ, n.share_self v fun _ => p'.le, n.share_self v fun _ => by positivity] at this
    have := le_of_mul_le_mul_left this n.rank_pos
    simp at this; linarith
  have h₃ := r.valid.le_len (m := fun _ => Θ + θ) (b.mono (θ' := Θ + θ) (by linarith) le_rfl) (fun _ => ⟨by positivity, le_rfl⟩)
    (sup_le (l.trans le) ((N * C).zero_le (Θ + θ) R))
  have h₄ := (r.valid.share_sup_le v (fun _ => Θ + θ) Q ((N * C).zero (Θ + θ) R)).trans (add_le_add le_rfl (r.share_zero fun _ => le_rfl))
  have h₅ := (len_triangle (N * C).lat _ (Q ⊔ (N * C).zero (Θ + θ) R) (by within) (by within)).trans (add_le_add (s J i w₁ j) (len_sup_right (J * C.lat) Q _))
  have u : 0 ≤ ρ * μ * (N.rank * C.rank) := by positivity
  rw [show (v fun _ => Θ + θ) = Θ + θ by simp] at h₃
  rw [mul_rank] at h₁ h₃ ⊢
  linarith [mul_le_mul_of_nonneg_left h₁ (mul_nonneg q' q), mul_le_mul_of_nonneg_left h₂ u, mul_le_mul_of_nonneg_left h₄ u, mul_le_mul_of_nonneg_left k u,
    mul_le_mul_of_nonneg_left gain (mul_nonneg q' c.rank_pos.le)]

end RankTwoForms.Heights.Space
