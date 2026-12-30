import Gln.GaussianModel.SteinbergRankThree.Frames.ThickPoints.Minimisers.RationalQuotients

namespace SteinbergRankThree.Surface.Var
open GaussianFoundations GaussianFoundations.Galois Lin.Sub Maass SteinbergRankThree.Core Filter Topology

variable {Ω : Lin} [Tensor Ω] [Complete Ω] [IsRich Ω] {G : HaarGroup} {P : Type} [MulAction G P] {S : Surface Ω G P}
  {Φ : Type} [Group Φ] [TopologicalSpace Φ] (v : S.Var) [v.Pointed] {ε c : ℝ}

variable {v} in
theorem Setting.exists_matches (R : v.Setting Φ) (ρ : ℝ) (p : 0 < c) (e : 0 < ε) : ∃ K ≥ 1, ∃ δ > 0,
    ∀ {ψ : Profile G}, S.nhd ∈ 𝓝ˢ (tsupport ψ) → S.nhd ∈ 𝓝ˢ (tsupport ψ.star) → ψ ≠ 0 → ∀ᶠ β in thin G, ∀ᶠ w : ℝ in atTop,
      ∀ {Y A B C : Ω.Sub Unit} {U V V' : Set Site} {σ}, U.Countable → V.Countable → V'.Countable → Disjoint U V → Disjoint (U ∪ V) V' →
        R.field A → R.field B → R.field C → On U Y → On U A → On V B → On V' C → 0 < exc ⊤ (A ⊔ B ⊔ C) →
          v.Isolates δ w ψ β Y A → v.Has δ w β (sys ⊤ B) → v.DegLe (sys ⊤ B) (ρ * w) → v.DegLe (sys ⊤ C) (δ * w) →
            R.IsShade ψ c (A ⊔ B ⊔ C) σ → v.KeepsShares δ V' (A ⊔ B) C σ →
              (∀ Y', On (V ∪ V')ᶜ Y' → ∫ τ in 0..1, exc Y' (σ τ) ≤ (δ * exc ⊤ A + exc Y' Y) * exc ⊤ (B ⊔ C)) →
                v.Matches ε K ψ (A ⊔ B ⊔ C) σ fun τ => v.floor (τ * (ψ.area / w ^ 2)) (B ⊔ C) := by
  obtain ⟨q, q0, q1, descent⟩ := v.exists_gap_le (ρ + 1) (by positivity : 0 < ε / 4)
  obtain ⟨K, K1, big⟩ := ((eventually_ge_atTop 1).and (eventually_ge_atTop (32 * (1 + ε / 2) / (c * q * ε)))).exists
  have K0 : 0 < K := by linarith
  obtain ⟨δ, δ0, count⟩ := v.exists_count K1 (half_pos e)
  refine ⟨K, K1, δ, δ0, fun {ψ} s s' z => (count s s' z).mono fun β count => ?_⟩
  have k : S.IsCell ψ := ⟨subset_of_mem_nhdsSet s, z⟩
  filter_upwards [count, descent k, eventually_gt_atTop 0] with w count descent w0
  intro Y A B C U V V' σ cU cV cV' d d' a b c' oY oA oB oC pos iso has dB dC h keeps eq
  have oBC : On (V ∪ V') (B ⊔ C) := Class.sup _ (On.mono oB Set.subset_union_left) (On.mono oC Set.subset_union_right)
  have oM : On (U ∪ V ∪ V') (A ⊔ B ⊔ C) := by
    rw [sup_assoc, Set.union_assoc]; exact Class.sup _ (On.mono oA Set.subset_union_left) (On.mono oBC Set.subset_union_right)
  have ⟨δ1, count⟩ := count cU cV cV' d d' (R.field_le a) (R.field_le b) (R.field_le c') oY oA oB oC pos iso has dC h.mono
    (h.on oM) keeps eq
  have m := R.field_le (Class.sup _ (Class.sup _ a b) c')
  have mσ : Monotone fun τ => σ (τ / K) := h.mono.comp (monotone_div_right_of_nonneg K0.le)
  have ms := v.monotone_shade k m
  have mz := (v.monotone_floor (B ⊔ C)).monotone_comp_mul_const_price (div_pos k.pos (pow_pos w0 2)).le
  have deg := (dB.mul dC).mono (d' := (ρ + 1) * w) (by rw [add_mul]; gcongr)
  rw [sys_mul_of_disjoint (Set.disjoint_union_left.1 d').2 (Class.top _) oB (Class.top _) oC, top_inf_eq] at deg
  generalize ψ.area / w ^ 2 = u at *
  have one := descent (U := V ∪ V') (R := U ∪ V ∪ V') (X := fun τ => σ (τ * 2 / K)) (R.field_le a) (pos.trans_le (excess_mono₃ le_rfl (le_sup_left.trans le_sup_left)))
    ((cU.union cV).union cV') (Set.union_subset_union_left _ Set.subset_union_right) oBC
    (On.compl oA (d.union_right (Set.disjoint_union_left.1 d').1).symm) (On.mono oA (Set.subset_union_left.trans Set.subset_union_left)) deg
    (mσ.monotone_comp_mul_const_price two_pos.le) (fun _ => h.on oM _)
    (fun a b => (Flags.integrable (monotone_const (c := ⊤)) ((mz.sup mσ).monotone_comp_mul_const_price q0.le) a b).const_mul (4 / (K * c))) ⟨2 / (K * c), fun τ t => ?_⟩ fun τ t => ?_
  · have small := (gap_mono (X := fun _ => ⊤) (Y := (fun τ => v.floor (τ * u) (B ⊔ C)) ⊔ fun τ => σ (τ / K)) monotone_const ((mz.inf ms).sup mσ)
      (fun _ _ => le_rfl) fun _ _ => sup_le_sup_right inf_le_left _).trans count
    grw [intervalIntegral.integral_const_mul, ← gap, price_gap_comp_mul_le_div monotone_const (mz.sup mσ) q0 q1, small] at one
    simp only [div_mul_cancel₀ _ (two_ne_zero' ℝ), ← sup_assoc, gap] at one
    replace one := one.trans (c := ε / 2 * exc ⊤ (A ⊔ B ⊔ C)) (by grw [← big]; apply le_of_eq; field_simp; ring)
    have i₁ := Flags.integrable mσ ms 0 1
    have i₂ := Flags.integrable (monotone_const (c := ⊤)) ((mz.inf ms).sup mσ) 0 1
    have i₃ := v.integrable_excess_shade k m ⊤ 0 1
    refine ⟨one.trans (by gcongr; linarith), (gap_le ((i₁.add i₂).sub i₃) fun τ _ => ?_).trans ?_⟩
    · simp only [Pi.sup_apply, Pi.inf_apply]
      generalize v.floor _ _ = Z, v.shade ψ τ (A ⊔ B ⊔ C) = X, σ _ = Y
      grw [excess_mono₃ (le_refl X) (sup_le (inf_le_left.trans le_sup_right) le_sup_left : Z ⊓ X ⊔ Y ≤ Y ⊔ Z)]
      simp only [exc, top_sup_eq, show X ⊔ (Z ⊓ X ⊔ Y) = Y ⊔ X by rw [← sup_assoc, inf_comm Z, sup_inf_self, sup_comm]]; linarith
    · rw [intervalIntegral.integral_sub (i₁.add i₂) i₃, intervalIntegral.integral_add i₁ i₂, v.integral_excess_shade_source k m (Class.top _) le_top]
      simp only [Pi.sup_apply, Pi.inf_apply]; linarith
  · have s := h.stable (by positivity : 0 ≤ τ * 2 / K) (Class.bot _)
    rw [sup_bot_eq, v.acts_bot k m, sub_zero, excess_bot₂, ← le_div_iff₀' p] at s
    grw [← sup_assoc, s, rk_mono le_top]; apply le_of_eq; simp; field_simp
  · rw [← sup_assoc A]
    grw [(le_div_iff₀' p).2 (h.stable (by positivity) (Class.sup _ (R.le (R.const_floor (Class.sup _ b c') _)) (h.mem _))), excess_mono₃ le_top
      (sup_le_sup_left (mσ (show τ * q ≤ τ / 2 * 2 by linarith [mul_le_of_le_one_right t.le q1])) _)]
    apply le_of_eq; simp only [Pi.sup_apply]; ring

end SteinbergRankThree.Surface.Var
