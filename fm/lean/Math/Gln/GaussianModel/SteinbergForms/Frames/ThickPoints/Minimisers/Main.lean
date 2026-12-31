import Gln.GaussianModel.SteinbergForms.Frames.ThickPoints.Minimisers.RationalQuotients

namespace SteinbergForms.Variety.Var
open GaussianFoundations GaussianFoundations.Galois Lin.Sub Maass SteinbergRankThree.Core Filter Topology Cell

variable {Ω : Lin} [Tensor Ω] [Complete Ω] [IsRich Ω] {G : DimGroup} {P : Type} [MulAction G P] {S : Variety Ω G P}
  (v : S.Var) {ε c : ℝ}

theorem exists_matches {F : SubField Ω} (sub : F ≤ v.field) (floor : ∀ {A}, F A → ∀ τ, F (v.floor τ A)) {ρ L K q η δ : ℝ} (p : 0 < c) (e : 0 < ε)
    (L1 : 1 ≤ L) (wide : 12 * (1 + ρ) ^ (2 * G.m) ≤ ε / 4 * L) (q0 : 0 < q) (qL : q ≤ 1 / (2 * L)) (K1 : 1 ≤ K) (big : 32 * (1 + ε / 2) / (c * q * ε) ≤ K)
    (η0 : 0 < η) (η1 : η ≤ 1) (le : (5 + 10 * K) * η ≤ ε / 2) (δ0 : 0 < δ) (sq : δ ≤ η ^ 2 / 4) : ∃ θ > 0,
    ∀ {ψ : Cell G}, S.nhd ∈ 𝓝ˢ ψ.supp → S.nhd ∈ 𝓝ˢ ψ.star.supp → ψ ≠ 0 → ∀ᶠ β in G.thin, ∀ᶠ w : Width in atTop,
      ∀ {Y A B C : Ω.Sub Unit} {U V V' : Set Site} {σ}, U.Countable → V.Countable → V'.Countable → Disjoint U V → Disjoint (U ∪ V) V' →
        F A → F B → F C → On U Y → On U A → On V B → On V' C → 0 < exc ⊤ (A ⊔ B ⊔ C) →
          v.Isolates δ w ψ β Y A → v.Has δ w β (sys ⊤ B) → v.Spread (ε / 4 / 12) ρ w (sys ⊤ (B ⊔ C)) → v.Spread θ θ w (sys ⊤ C) →
            v.IsShade F ψ c (A ⊔ B ⊔ C) σ → v.KeepsShares δ V' (A ⊔ B) C σ →
              (∀ Y', On (V ∪ V')ᶜ Y' → ∫ τ in 0..1, exc Y' (σ τ) ≤ (δ * exc ⊤ A + exc Y' Y) * exc ⊤ (B ⊔ C)) →
                v.Matches ε K ψ (A ⊔ B ⊔ C) σ fun τ => v.floor (τ * (ψ.area / G.vol w)) (B ⊔ C) := by
  have q1 : q ≤ 1 := qL.trans (div_le_one_of_le₀ (by linarith) (by positivity))
  have K0 : 0 < K := by linarith
  obtain ⟨θ, θ0, count⟩ := v.exists_count K1 η0 η1 le δ0 sq
  refine ⟨θ, θ0, fun {ψ} s s' z => (count s s' z).mono fun β count => ?_⟩
  have k : S.IsCell ψ := ⟨subset_of_mem_nhdsSet s, z⟩
  filter_upwards [count, v.eventually_gap_le (by positivity) L1 wide q0 qL k, Width.eventually_pos] with w count descent w0
  intro Y A B C U V V' σ cU cV cV' d d' a b c' oY oA oB oC pos iso has deg dC h keeps eq
  have oBC : On (V ∪ V') (B ⊔ C) := Class.sup _ (On.mono oB Set.subset_union_left) (On.mono oC Set.subset_union_right)
  have oM : On (U ∪ V ∪ V') (A ⊔ B ⊔ C) := by
    rw [sup_assoc, Set.union_assoc]; exact Class.sup _ (On.mono oA Set.subset_union_left) (On.mono oBC Set.subset_union_right)
  have count := count cU cV cV' d d' (sub a) (sub b) (sub c') oY oA oB oC pos iso has dC h.mono
    (h.on oM) keeps eq
  have m := sub (Class.sup _ (Class.sup _ a b) c')
  have mσ : Monotone fun τ => σ (τ / K) := h.mono.comp (monotone_div_right_of_nonneg K0.le)
  have ms := v.monotone_shade k m
  have mz := (v.monotone_floor (B ⊔ C)).monotone_comp_mul_const_price (div_pos k.pos (G.vol_pos w0)).le
  generalize ψ.area / G.vol w = u at *
  have one := descent (U := V ∪ V') (R := U ∪ V ∪ V') (X := fun τ => σ (τ * 2 / K)) (sub a) (pos.trans_le (excess_mono₃ le_rfl (le_sup_left.trans le_sup_left)))
    ((cU.union cV).union cV') (Set.union_subset_union_left _ Set.subset_union_right) oBC
    (On.compl oA (d.union_right (Set.disjoint_union_left.1 d').1).symm) (On.mono oA (Set.subset_union_left.trans Set.subset_union_left)) deg
    (mσ.monotone_comp_mul_const_price two_pos.le) (fun _ => h.on oM _)
    (fun a b => (SteinbergRankThree.Flags.integrable (monotone_const (c := ⊤)) ((mz.sup mσ).monotone_comp_mul_const_price q0.le) a b).const_mul (4 / (K * c))) ⟨2 / (K * c), fun τ t => ?_⟩ fun τ t => ?_
  · have small := (gap_mono (X := fun _ => ⊤) (Y := (fun τ => v.floor (τ * u) (B ⊔ C)) ⊔ fun τ => σ (τ / K)) monotone_const ((mz.inf ms).sup mσ)
      (fun _ _ => le_rfl) fun _ _ => sup_le_sup_right inf_le_left _).trans count
    grw [intervalIntegral.integral_const_mul, ← gap, price_gap_comp_mul_le_div monotone_const (mz.sup mσ) q0 q1, small] at one
    simp only [div_mul_cancel₀ _ (two_ne_zero' ℝ), ← sup_assoc, gap] at one
    replace one := one.trans (c := ε / 2 * exc ⊤ (A ⊔ B ⊔ C)) (by grw [← big]; apply le_of_eq; field_simp; ring)
    have i₁ := SteinbergRankThree.Flags.integrable mσ ms 0 1
    have i₂ := SteinbergRankThree.Flags.integrable (monotone_const (c := ⊤)) ((mz.inf ms).sup mσ) 0 1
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
    grw [(le_div_iff₀' p).2 (h.stable (by positivity) (Class.sup _ (floor (Class.sup _ b c') _) (h.mem _))), excess_mono₃ le_top
      (sup_le_sup_left (mσ (show τ * q ≤ τ / 2 * 2 by linarith [mul_le_of_le_one_right t.le q1])) _)]
    apply le_of_eq; simp only [Pi.sup_apply]; ring

end SteinbergForms.Variety.Var
