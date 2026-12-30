import Gln.GaussianModel.SteinbergForms.Legs.Congruences.IntegralSections

noncomputable section

namespace SteinbergForms.Legs.Congr
open Abelian MvPowerSeries Filter Module
open scoped NNReal

variable {V W ι α E J J' : Type} [AddCommGroup V] [Module ℚ V] [AddCommGroup W] [Module ℚ W] [Fintype ι] {P : QPlace} {x : Problem V ι α} {y : Problem W ι α}
  [AddCommGroup E] [Module Qbar E] [Fintype J] [Fintype J'] {n : ℕ}

theorem exists_extend {L : Submodule P.v.integer E} {u : J → E} {s : J' → E} (e : .span _ (Set.range s) = L)
    (o : ∀ l : J → Qbar, ∑ j, l j • u j ∈ L → ∀ j, P.v (l j) ≤ 1) :
    ∃ t : Finset J', LinearIndependent Qbar (Sum.elim u fun j : t => s j) ∧ L ≤ .span _ (Set.range (Sum.elim u fun j : t => s j)) := by
  classical
  obtain ⟨t, h, min⟩ := exists_minimal_of_wellFoundedLT (fun t : Finset J' => L ≤ .span _ (Set.range (Sum.elim u fun j : t => s j)))
    ⟨.univ, e ▸ Submodule.span_mono (Set.range_subset_iff.2 fun j => ⟨.inr ⟨j, by simp⟩, rfl⟩)⟩
  refine ⟨t, Fintype.linearIndependent_iff.2 fun l z => ?_, h⟩
  have Z (c : Qbar) : ∑ j, (c * l (.inl j)) • u j + ∑ j : t, (c * l (.inr j)) • s j = 0 := by
    simpa only [Fintype.sum_sum_type, smul_add, Finset.smul_sum, smul_smul, Sum.elim_inl, Sum.elim_inr, smul_zero] using congr(c • $z)
  have I (c) (k : ∀ j, P.v (c * l (.inr j)) ≤ 1) := o _ (eq_neg_of_add_eq_zero_left (Z c) ▸ neg_mem (sum_mem fun j _ => L.smul_mem ⟨_, k j⟩ (e.le (Submodule.subset_span ⟨_, rfl⟩))))
  have R (j) : l (.inr j) = 0 := by
    by_contra ne
    have : Nonempty t := ⟨j⟩
    obtain ⟨i, m⟩ := Finite.exists_max fun j => P.v (l (.inr j))
    have p := (P.v.pos_iff.2 ne).trans_le (m j)
    have k (j) : P.v ((l (.inr i))⁻¹ * l (.inr j)) ≤ 1 := by simpa only [map_mul, map_inv₀, inv_mul_le_one₀ p] using m j
    refine t.notMem_erase i.1 (min (y := t.erase i) (h.trans (Submodule.span_le.2 (Set.range_subset_iff.2 ?_))) (t.erase_subset _) i.2)
    have A (j) : u j ∈ Submodule.span P.v.integer (Set.range (Sum.elim u fun j : t.erase i => s j)) := Submodule.subset_span ⟨.inl j, rfl⟩
    have B (j : t) (n : j ≠ i) : s j ∈ Submodule.span P.v.integer (Set.range (Sum.elim u fun j : t.erase i => s j)) := Submodule.subset_span ⟨.inr ⟨j, by simpa⟩, rfl⟩
    rintro (j | j)
    · exact A j
    obtain rfl | n := eq_or_ne j i
    · have z := Z (l (.inr j))⁻¹
      rw [← Finset.sum_erase_add _ _ (Finset.mem_univ j), ← add_assoc, inv_mul_cancel₀ (P.v.pos_iff.1 p), one_smul] at z
      rw [Sum.elim_inr, eq_neg_of_add_eq_zero_right z]
      exact neg_mem (add_mem (sum_mem fun j _ => Submodule.smul_mem _ (⟨_, I _ k j⟩ : P.v.integer) (A j))
        (sum_mem fun j m => Submodule.smul_mem _ (⟨_, k j⟩ : P.v.integer) (B j (Finset.ne_of_mem_erase m))))
    · exact B j n
  refine Sum.rec (fun j => by_contra fun ne => ?_) R
  have := I ((P.p : Qbar)⁻¹ / l (.inl j)) (by simp [R]) j
  rw [div_mul_cancel₀ _ ne, map_inv₀, inv_le_one₀ P.v_p_pos] at this
  exact this.not_gt P.v_lt

theorem exists_orthonormal (X : Abelian.Model x.A x.Λ P) (p : 0 < n) {S : Set (V → MvPowerSeries ι Qbar)} (i : S ⊆ integralSections₂ P x n) (h : integralSections₂ P x n ≤ .span _ S) :
    ∃ (J : Type) (_ : Fintype J) (b : Basis J Qbar (x.Θ n)), (∀ j, (b j).1 ∈ S) ∧ ∀ F : x.Θ n, Val P x 1 F → ∀ j, P.v (b.repr F j) ≤ 1 := by
  have e := h.antisymm (Submodule.span_le.2 i)
  obtain ⟨s, m, k⟩ := (Submodule.fg_span_iff_fg_span_finset_subset S).1 (e ▸ integralSections_fg X p)
  obtain ⟨t, li, le⟩ := exists_extend (u := Empty.elim) (s := fun j : s => j.1) (L := integralSections₂ P x n) (by rw [e, k]; exact congrArg _ Subtype.range_coe) (by simp)
  have M : ∀ j, Sum.elim Empty.elim (fun j : t => j.1.1) j ∈ S := Sum.rec (·.elim) fun j => m j.1.2
  generalize Sum.elim Empty.elim (fun j : t => j.1.1) = u at li le M
  have sp : Submodule.span Qbar (Set.range u) = x.Θ n := le_antisymm (Submodule.span_le.2 (Set.range_subset_iff.2 fun j => (i (M j)).1)) fun F f => by
    obtain ⟨r, B, m, H⟩ := exists_frame X p
    obtain ⟨l, rfl, -⟩ := H F f
    exact sum_mem fun j _ => Submodule.smul_mem _ _ (Submodule.span_subset_span _ _ _ (le (m j).1))
  obtain ⟨b, hb⟩ : ∃ b : Basis _ Qbar (x.Θ n), ∀ j, b j = u j := ⟨(Basis.span li).map (.ofEq _ _ sp), by simp⟩
  refine ⟨_, inferInstance, b, fun j => hb j ▸ M j, fun F f j => ?_⟩
  obtain ⟨l, e⟩ := (Submodule.mem_span_range_iff_exists_fun _).1 (le ⟨F.2, f⟩)
  obtain rfl : ∑ j, (l j).1 • b j = F := Subtype.ext (by simp only [Submodule.coe_sum, Submodule.coe_smul, hb]; exact e)
  rw [b.repr_sum_self]; exact (l j).2

theorem card_eq (p : 0 < n) (b : Basis J Qbar (x.Θ n)) : Fintype.card J = x.dim n := by
  rw [← finrank_eq_card_basis b, Torus.finrank_Θ (x.ample.nsmul p).posDef (x.ample.nsmul p).even, Torus.vol_nsmul]; rfl

theorem specialises_of {I I' : Type} [Fintype I] [Nonempty I] [Fintype I'] {σ : Qbar →+* Qbar} (hσ : ∀ z, P.v (σ z) = P.v z) (X : Abelian.Model x.A x.Λ P)
    (K : Finset Qbar) (C : ℝ) {Δ δ s : ℝ} (δ1 : δ ≤ 1) (tm : ∀ a, x.Λ.mkQ (x.site a) ∈ tame x.Λ P.p)
    (h : ∀ᶠ n : ℕ in atTop, ∃ n' : ℕ, |n' - s * n| ≤ δ * (s * n) ∧ |Fintype.card I' * y.dim n' - Fintype.card I * x.dim n| ≤ δ * (Fintype.card I * x.dim n) ∧
      ∃ (J : Type) (_ : Fintype J) (u : I → J → V → MvPowerSeries ι Qbar) (w : I' → J → W → MvPowerSeries ι Qbar),
        (1 - δ) * (Fintype.card I * x.dim n) ≤ Fintype.card J ∧ (∀ i j, u i j ∈ good P x K n) ∧ (∀ i j, w i j ∈ good P y K n') ∧
        (∀ l : J → Qbar, (∀ i, Val P x 1 (∑ j, l j • u i j)) → ∀ j, P.v (l j) ≤ 1) ∧ ∀ l : J → Qbar, (∀ j, P.v (l j) ≤ 1) → ∀ a, 0 < x.order a →
          (∀ i, ∃ G ∈ y.Θ n', y.Vanishes (y.order a * n') (G (y.site a)) ∧ IsDivisible P y.Λ (C * n) (∑ j, σ (l j) • w i j - G)) →
          ∀ i, x.VanishesMod P n a ((1 - δ) * x.order a * n) (Δ * n) (∑ j, l j • u i j)) : y.Specialises P σ x Δ δ s := by
  classical
  obtain ⟨K', k, sp⟩ := ((eventually_ge_atTop K).and (eventually_span X)).exists
  refine ⟨K', Fintype.card I, Fintype.card I', max C Δ, Fintype.card_pos, ?_⟩
  have e := (Fintype.equivFin I).symm
  have e' := (Fintype.equivFin I').symm
  generalize Fintype.card I = m at *
  filter_upwards [h, sp, eventually_gt_atTop 0] with n ⟨n', sc, dim, J, _, u, w, card, mu, mw, o, H⟩ sp p
  obtain ⟨J', _, b, mb, ob⟩ := exists_orthonormal X p (fun _ f => f.1) sp
  let L : Submodule P.v.integer (Fin m → x.Θ n) := .pi .univ fun _ => (integralSections₂ P x n).comap ((x.Θ n).subtype.restrictScalars _)
  have hL {F} : F ∈ L ↔ ∀ i, Val P x 1 (F i) := ⟨fun h i => (h i trivial).2, fun h i _ => ⟨(F i).2, h i⟩⟩
  let s := Pi.basis fun _ : Fin m => b
  have ms (j i) : (s j i).1 ∈ good P x K' n := by rw [Pi.basis_apply, Pi.single_apply]; split_ifs; exacts [mb _, zero_mem _]
  let U (j) (i : Fin m) : x.Θ n := ⟨_, (mu (e i) j).1.1⟩
  let w' (j i) : y.Θ n' := ⟨_, (mw (e' i) j).1.1⟩
  obtain ⟨t, li, le⟩ := exists_extend (u := U) (s := s) (L := L) (le_antisymm (Submodule.span_le.2 (Set.range_subset_iff.2 fun j => hL.2 fun i => (ms j i).1.2))
    fun F f => (Submodule.mem_span_range_iff_exists_fun _).2 ⟨fun j => ⟨s.repr F j, ob _ (hL.1 f j.1) j.2⟩, s.sum_repr F⟩)
    fun l h => o l (e.surjective.forall.2 fun i => by simpa [U] using hL.1 h i)
  obtain ⟨B, hB⟩ : ∃ B : Basis _ Qbar _, ⇑B = Sum.elim U fun j : t => s j := ⟨.mk li (s.span_eq.ge.trans (Submodule.span_le.2 (Set.range_subset_iff.2 fun j =>
    Submodule.span_subset_span _ _ _ (le (hL.2 fun i => (ms j i).1.2))))), Basis.coe_mk ..⟩
  have cd : (Fintype.card J + Fintype.card t : ℝ) = m * x.dim n := by
    rw [← card_eq p b]; norm_cast; simpa using (finrank_eq_card_basis B).symm.trans (finrank_eq_card_basis s)
  obtain ⟨c, hc⟩ : ∃ c : J ⊕ t → (Fin m → x.Θ n) →ₛₗ[σ] Qbar, ∀ j F, c j F = σ (B.repr F j) := ⟨fun j => σ.toSemilinearMap.comp (B.coord j), fun _ _ => rfl⟩
  obtain ⟨g, hg⟩ : ∃ g : (Fin m → x.Θ n) →ₛₗ[σ] Fin (Fintype.card I') → y.Θ n', ∀ F i, (g F i).1 = ∑ j, σ (B.repr F (.inl j)) • w (e' i) j :=
    ⟨∑ j, (LinearMap.toSpanSingleton Qbar _ (w' j)).comp (c (.inl j)), by simp [hc, w']⟩
  have f := (Fintype.equivFin t).symm
  obtain ⟨ρ, hρ⟩ : ∃ ρ : (Fin m → x.Θ n) →ₛₗ[σ] Fin (Fintype.card t) → Qbar, ∀ F i, ρ F i = σ (B.repr F (.inr (f i))) :=
    ⟨⟨⟨fun F i => c (.inr (f i)) F, fun _ _ => funext fun _ => map_add ..⟩, fun _ _ => funext fun i => (c (.inr (f i))).map_smulₛₗ _ _⟩, fun _ _ => hc ..⟩
  refine ⟨n', sc, dim, g, _, ρ, by linarith, ⟨_, B.span_eq, Set.forall_mem_range.2 fun j => ⟨fun i => ?_, fun i => ?_, fun i => ?_⟩⟩, fun F d => ?_⟩
  · rw [hB]; cases j; exacts [(good_mono k (mu ..)).2, (ms ..).2]
  · refine (hg .. ▸ sum_mem fun l _ => ?_ : (g (B j) i).1 ∈ good P y K' n').2
    rw [B.repr_self_apply]; split_ifs <;> simp [good_mono k (mw ..)]
  · rw [hρ, B.repr_self_apply]; split_ifs <;> simp
  have int (j) : P.v (B.repr F j) ≤ 1 := by
    obtain ⟨l, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun _).1 (hB ▸ le (hL.2 fun i a t => by simpa using d i a t))
    exact (congrArg P.v (congrFun (B.repr_sum_self fun j => (l j).1) j)).trans_le (l j).2
  have mono {a} (h : a ≤ max C Δ) := NNReal.rpow_le_rpow_of_exponent_ge P.v_p_pos P.v_lt.le (mul_le_mul_of_nonneg_right h n.cast_nonneg)
  refine ⟨fun i => hg .. ▸ val_sum (fun j => (mw _ j).1.2) (by simp [hσ, int]), by simp [hρ, hσ, int], fun a small van i μ I Z => ?_⟩
  obtain z | z := le_or_gt (x.order a) 0
  · rw [Z _ fun d l => ?_]
    · simp
    have := degree_le_weight (fun i => (x.weight_pos i).le) d
    nlinarith [mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.2 δ1) z, n.cast_nonneg (α := ℝ)]
  have A := H _ (fun j => int (.inl j)) a z (e'.surjective.forall.2 fun i => (van i).imp fun G h =>
    ⟨h.1, h.2.1, fun a t => (hg F i ▸ h.2.2 a t).trans (mono (le_max_left ..))⟩) (e i) μ I Z
  have S : (F i).1 = ∑ j, B.repr F (.inl j) • u (e i) j + ∑ j : t, B.repr F (.inr j) • (s j i).1 := by
    conv_lhs => rw [← B.sum_repr F]
    simp only [Fintype.sum_sum_type, hB, Sum.elim_inl, Sum.elim_inr, Pi.add_apply, Finset.sum_apply, Pi.smul_apply, Submodule.coe_add, Submodule.coe_sum, Submodule.coe_smul, U]
  rw [S, Pi.add_apply, map_add]
  refine P.v.map_add_le A ?_
  rw [Finset.sum_apply, map_sum]
  refine P.v.map_sum_le fun j _ => ?_
  rw [Pi.smul_apply, map_smul, smul_eq_mul, map_mul]
  exact (mul_le_of_le_one_right' (I P.K X _ (le_jet X p (s j i).2 (ms j i).1.2 (tm a)).coeff_le)).trans
    (le_trans (by simpa [hρ, hσ] using small (f.symm j)) (mono (le_max_right ..)))

end SteinbergForms.Legs.Congr
