import Gln.GaussianModel.SteinbergForms.FactorTheorem.Rotation.VanishingOnNet
import Gln.GaussianModel.SteinbergForms.Lamination.Cells.CellPoints

namespace SteinbergForms.Lam.Turn
open Maass SteinbergRankThree.Half SteinbergForms.Rotation Filter Topology
open SteinbergRankThree (ℓ)
open scoped NNReal

variable [Datum]

theorem exists_cover {C : Set LocalSL} (c : IsCompact C) : ∃ B : ℕ, ∀ J ≥ 1, ∃ F : Finset Γ, F.card ≤ B ^ J ∧ ∀ h ∈ C, ∃ γ ∈ F, ∀ j, ((Γ.toSL γ)⁻¹ * h) j ∈ Rotation.level J := by
  classical
  let at' (h : LocalSL) (v : Entry m) := (h v.1).1 v.2.1 v.2.2
  have cont : Continuous at' := continuous_pi fun v => (continuous_subtype_val.comp (continuous_apply v.1)).matrix_elem _ _
  obtain ⟨B, l⟩ := (c.union c.inv).bddAbove_image cont.nnnorm.continuousOn
  obtain ⟨n, lt⟩ := pow_unbounded_of_one_lt B one_lt_ell
  replace l (h) (k : h ∈ C ∪ C⁻¹) : ‖at' h‖₊ < ℓ ^ n := (l ⟨h, k, rfl⟩).trans_lt lt
  have pos := ell_pos
  have ell : ‖(ℓ : ℚ_[ℓ])‖₊ = (ℓ : ℝ≥0)⁻¹ := NNReal.eq (by simp)
  refine ⟨(ℓ ^ (2 * n + 2)) ^ Fintype.card (Entry m), fun J p => ?_⟩
  let O (a : Entry m → Fin (ℓ ^ (J + n + n + 1))) := {h : LocalSL | ‖at' h⁻¹‖₊ < ℓ ^ n} ∩ {h | ‖(ℓ : ℚ_[ℓ]) ^ n • at' h - fun v => ((a v).1 : ℚ_[ℓ])‖₊ < (ℓ : ℝ≥0)⁻¹ ^ (J + n + n)}
  choose! γ mem using fun a => Γ.denseRange_toSL.exists_mem_open (s := O a) ((isOpen_lt (by fun_prop) continuous_const).inter (isOpen_lt (by fun_prop) continuous_const))
  refine ⟨.image γ .univ, Finset.card_image_le.trans ?_, fun h k => ?_⟩
  · rw [Finset.card_univ, Fintype.card_fun, Fintype.card_fin, pow_right_comm _ _ J, ← pow_mul _ _ J]
    exact Nat.pow_le_pow_left (Nat.pow_le_pow_right (by exact_mod_cast pos) (by nlinarith)) _
  let x (v) : ℤ_[ℓ] := ⟨ℓ ^ n * at' h v, show ‖ℓ ^ n * at' h v‖₊ ≤ 1 by grw [nnnorm_mul, nnnorm_le_pi_nnnorm (at' h), l h (.inl k)]; simp [pos.ne', ell]⟩
  let a (v) : Fin (ℓ ^ (J + n + n + 1)) := ⟨_, (x v).appr_lt _⟩
  have o : h ∈ O a := ⟨l _ (.inr (by simpa)), (pi_nnnorm_lt_iff (by positivity)).2 fun v => by
    refine lt_of_le_of_lt ?_ (pow_lt_pow_right_of_lt_one₀ (by positivity) (inv_lt_one_of_one_lt₀ one_lt_ell) (Nat.lt_add_one _))
    exact ((PadicInt.norm_le_pow_iff_mem_span_pow ..).2 (PadicInt.appr_spec (J + n + n + 1) (x v))).trans (by rw [zpow_neg, zpow_natCast]; simp)⟩
  refine ⟨γ a, by simp, fun j r s => ?_⟩
  obtain ⟨inv, close⟩ := mem a ⟨h, o⟩
  rw [show (((Γ.toSL (γ a))⁻¹ * h) j).1 - 1 = (Γ.toSL (γ a) j)⁻¹.1 * ((h j).1 - (Γ.toSL (γ a) j).1) by
    rw [mul_sub, ← Matrix.SpecialLinearGroup.coe_mul _ (Γ.toSL _ _), inv_mul_cancel]; rfl, Matrix.mul_apply]
  refine IsUltrametricDist.nnnorm_sum_le_of_forall_le fun b _ => ?_
  have := (IsUltrametricDist.nnnorm_add_le_max ..).trans (max_le (pi_nnnorm_le_iff.1 (le_of_lt o.2) (j, b, s)) ((nnnorm_neg _).trans_le (pi_nnnorm_le_iff.1 (le_of_lt close) (j, b, s))))
  replace this : ((ℓ : ℝ≥0) ^ n)⁻¹ * ‖((h j).1 - (Γ.toSL (γ a) j).1) b s‖₊ ≤ (ℓ : ℝ≥0)⁻¹ ^ (J + n + n) := by simpa [← mul_sub, at', ell] using this
  refine (nnnorm_mul ..).trans_le ((mul_le_mul' (pi_nnnorm_le_iff.1 (le_of_lt inv) (j, r, b)) ((inv_mul_le_iff₀ (by positivity)).1 this)).trans_eq ?_)
  simp only [inv_pow]; field

theorem exists_nodes {U W : Set LeafGroup} (u : U ∈ 𝓝 1) (c : IsCompact W) : ∃ B : ℕ, ∀ J ≥ 1, ∃ (F : Finset Γ) (S : Finset LeafGroup), F.card ≤ B ^ J ∧ ∃ V ∈ 𝓝 (1 : LeafGroup),
    ∀ g ∈ W, ∃ g₀ ∈ S, ∀ h : LocalSL, ∃ γ : Γ, (∀ j, ((Γ.toSL γ)⁻¹ * h) j ∈ Rotation.level J) ∧ ∃ δ ∈ F, ∀ p, p⁻¹ * g ∈ V →
      ∃ a ∈ U, ∃ b ∈ U, Γ.toGc γ * p * (Γ.toGc δ * g₀)⁻¹ = g * a⁻¹ * b := by
  obtain ⟨C, k, reduce⟩ := exists_compact_toGc u
  refine (exists_cover k).imp fun B h J p => ?_
  obtain ⟨F, card, cover⟩ := h J p
  have near (g₀ : LeafGroup) : ∀ᶠ x : LeafGroup × LeafGroup in 𝓝 (g₀, 1), ∀ δ ∈ F, Γ.toGc δ * (x.1 * x.2⁻¹) * (Γ.toGc δ * g₀)⁻¹ ∈ U :=
    (eventually_all_finset F).2 fun δ _ => Continuous.tendsto' (by fun_prop) _ 1 (by group) |>.eventually_mem u
  choose N n V v sub using fun g => mem_nhds_prod_iff.1 (near g)
  obtain ⟨S, -, all⟩ := c.elim_nhds_subcover N fun g _ => n g
  refine ⟨F, S, card, _, (biInter_finset_mem S).2 fun g _ => v g, fun g w => ?_⟩
  obtain ⟨g₀, s, w⟩ := Set.mem_iUnion₂.1 (all w)
  refine ⟨g₀, s, fun h => ?_⟩
  obtain ⟨γ, a, b⟩ := reduce g h
  obtain ⟨δ, f, l⟩ := cover _ b
  exact ⟨γ⁻¹ * δ, by simpa [mul_assoc] using l, δ, f, fun p k => ⟨_, a, _, sub g₀ (Set.mk_mem_prod w (Set.mem_iInter₂.1 k g₀ s)) δ f, by rw [map_mul, map_inv]; group⟩⟩

end SteinbergForms.Lam.Turn
