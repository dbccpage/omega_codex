import Gln.GaussianModel.RankTwo.Lift.NearModule.Series.NeutralProjection
import Gln.GaussianModel.RankTwo.Lift.NearModule.Series.FiniteTestsSample

noncomputable section
namespace RankTwoForms.Lift.Near
open GaussianFoundations GaussianFoundations.Galois Maass Filter Topology Lin.Sub ValuedField Heights

variable {Ω E : Lin} [Tensor Ω] [Complete Ω] [Tensor E] [Complete E] [IsRich E] {S : GenericSurface Ω} {j : SitedFieldEmbedding S.const.lin E} {𝓛 : Legs S j}
  (s : Finset (SubspacePairCondition Ω)) (t : Finset (Pad S)) {α : Type} [Fintype α] {θ Θ d ε e : ℝ}

structure Fine (e ε : ℝ) : Prop where
  lt : ε < 1
  le : 2 * ε ≤ e
  errorRatioLe : ∀ Z ∈ t, (2 * ε + (Z.rank * Z.v + ε) / (1 - ε)) / (2 - ε) ≤ Z.rank * Z.v / 2 + e
  share : ∀ Z ∈ t, (Z.err + 2 * ε) / (1 + ε) ≤ Z.err + e
  fills : ∀ q ∈ s, q.rank * q.m / q.Λ - e ≤ (q.rank * q.m - ε) / q.Λ * ((2 - ε) / ((1 + ε) * (2 + 3 * ε)))

theorem eventually_fine (p : 0 < e) : ∀ᶠ ε in 𝓝 0, Fine s t e ε := by
  have k {f g : ℝ → ℝ} (a : ContinuousAt f 0) (b : ContinuousAt g 0) (l : f 0 < g 0) := (a.eventually_lt b l).mono fun _ => le_of_lt
  refine ((eventually_lt_nhds one_pos).and (.and ?_ (.and ?_ (.and ?_ ?_)))).mono fun ε ⟨a, b, c, d, f⟩ => ⟨a, b, c, d, f⟩
  on_goal 1 => exact k (by fun_prop) (by fun_prop) (by simpa)
  all_goals exact (Finset.eventually_all _).2 fun _ _ => k (by fun_prop (disch := simp)) (by fun_prop (disch := simp)) (by simpa)

namespace Frame.Sample
variable {s t} {F : Frame 𝓛 s} {g : α → Lattices.G} {a : Ω.Sub Unit → α → E.Sub Unit} {M} (σ : F.Sample g a M)

theorem exists_generator {r} (p : 0 ≤ r) : ∃ G, On reservedᶜ G ∧ rk G ≤ r ∧ ∀ η > 0, ∀ᶠ d in atTop, ∀ k, 1 - rk (σ.K k) ≤ r →
    1 - rk (σ.K k) - excMod d (𝓛.emb 0 G) (𝓛.emb 0 (σ.K k)) ≤ η := by
  obtain ⟨G, -, -, e, h⟩ := 𝓛.neutral_isRich.exists_general (𝓛.const_compatibility <| σ.K ·) (Class.top _) (t := min r 1) (by positivity) (by simp)
  choose T l c o using fun k => On.exists_countable (σ.off k)
  obtain ⟨U, cU, u⟩ := exists_on G
  obtain ⟨g, f, off⟩ := Site.exists_move_off (Set.countable_iUnion c) cU countable_reserved (Set.subset_compl_iff_disjoint_right.1 (Set.iUnion_subset l))
  refine ⟨perm g G, On.compl (On.image u g) off, by simp [e], fun η p => eventually_all.2 fun k =>
    ((tendsto_excMod_atTop (𝓛.emb 0 (perm g G)) (𝓛.emb 0 (σ.K k))).eventually_const_le (sub_lt_self _ p)).mono fun d x y => ?_⟩
  have i := (perm g).excess_hom_eq G (σ.K k); have := rk_nonneg (σ.K k)
  rw [On.fixed (o k) fun s m => f s (Set.mem_iUnion_of_mem k m), h, show exc ⊤ (σ.K k) = 1 - rk (σ.K k) by simp [exc], min_eq_right (le_min y (by linarith))] at i
  rw [Emb.excess_hom_eq] at x; linarith

variable {σ} in
theorem Passes.exists_stage {V G : E.Sub Unit} {n : ℕ} (h : σ.Passes t ε θ Θ (𝓛.emb 0 V)) (𝒞 : Chart 𝓛 s α) (r : 𝒞.r = (1 + ε) / ((2 - ε) * F.κ)) (γ : 𝒞.Γ = F.Γ)
    (γ' : 𝒞.Γ' = F.Γ') (m : 𝒞.M = M) (fine : Fine s t e ε) (big : 1 ≤ ε * F.κ) (many : 1 ≤ n * (F.κ * F.r)) (oV : On reservedᶜ V) (oG : On reservedᶜ G)
    (oa : ∀ A k, On (zone 1 ∪ zone 3) A → On reserved (a A k)) (small : rk G ≤ F.r * (1 + ε))
    (gen : ∀ k, 1 - rk (σ.K k) - excMod d (𝓛.emb 0 G) (𝓛.emb 0 (σ.K k)) ≤ F.r * ε) (θ0 : 0 < θ) {θ'} (le : θ ≤ θ') (d0 : 0 < d) (deep : 2 * d = ε * Θ) :
    ∃ (p : Equiv.Perm Site) (Ψ : E.Sub _) (N : _) (H : Pad S → _), 𝓛.neutral Ψ ∧ 𝓛.neutral N ∧ (∀ Z, 𝓛.neutral (H Z)) ∧
      letI φ Z : E.Sub Unit := perm p (Ψ.relPreimage (((V ⊔ G) ⊓ Z ⊔ N).left (Fin n)))
      𝒞.IsStage t g a e θ' d (φ <| σ.K ·) fun Z => φ (V ⊓ j Z.N ⊓ (σ.R Z ⊔ H Z)) := by
  have := F.pos; have := F.r_pos; have := fine.lt; have := 𝒞.pos
  have ε0 : 0 < ε := by nlinarith
  have Θ0 : 0 < Θ := by nlinarith
  have : 0 < 1 - ε := by linarith
  have : 0 < 2 - ε := by linarith
  have u : 0 < F.κ * F.r := by positivity
  replace small : rk G ≤ F.κ * F.r * (2 * ε) := by nlinarith
  have size := abs_le.1 h.size; rw [Emb.rk_eq] at size
  have lo : F.κ * F.r * (2 - ε) ≤ rk (V ⊔ G) := by linarith [rk_mono (le_sup_left (a := V) (b := G))]
  have hi : rk (V ⊔ G) ≤ F.κ * F.r * (2 + 3 * ε) := by linarith [rk_sup_le V G]
  have pos : 0 < rk (V ⊔ G) := lo.trans_lt' (by positivity)
  have div {x y} (p : 0 ≤ x) (l : x ≤ y) : x / rk (V ⊔ G) ≤ y / (F.κ * F.r * (2 - ε)) := div_le_div₀ (p.trans l) l (by positivity) lo
  choose H n' zero few using fun Z : Pad S => exists_relations 𝓛 (V ⊓ j Z.N) (σ.R Z) (Θ := Θ) d0 (by nlinarith)
  obtain ⟨A, cA, oK, oR⟩ := Site.exists_large ((eventually_all.2 (eventually_on <| σ.K ·)).and (t.eventually_all.2 fun Z _ => eventually_on (V ⊓ j Z.N ⊓ (σ.R Z ⊔ H Z))))
  obtain ⟨p, Ψ, N, n₁, n₂, k, on⟩ := exists_normal 𝓛 (Class.sup _ oV oG) (many.trans (by gcongr; nlinarith)) cA
  refine ⟨p, Ψ, N, H, n₁, n₂, n', fun i => On.mono (On.inter (on _ (oK i)) (k.off (σ.off i))) fun _ h => h.1.resolve_left h.2,
    fun Z z => Set.union_comm .. ▸ on _ (oR Z z), fun i => ?_, fun Z z => ?_, fun Z z => ?_, fun q z => ?_⟩
  · refine le_trans (by simp [exc]) ((k.excessProjectionEq (Class.top _) (oK i)).trans_le ((div (exc_nonneg ..) ((h.rank i).trans' ?_)).trans_eq (by rw [r]; field_simp)))
    simpa [exc] using rk_le_card (V ⊔ G ⊔ σ.K i)
  · have o : On reserved (j Z.N) := j.on_iff.2 (On.mono Z.on_N (by intro; simp +contextual))
    have i : exc (V ⊓ j Z.N) (σ.R Z ⊔ H Z) ≤ F.κ * F.r * (Z.rank * Z.v + ε) / (1 - ε) := by
      rw [le_div_iff₀ ‹_›]; have := few Z; grw [Hom.map_inf, h.few Z z, deep] at this; exact le_of_mul_le_mul_left (by linarith) Θ0
    refine (k.excessProjectionEq o (oR Z z)).trans_le ((div (exc_nonneg ..) (le_trans ?_ (add_le_add i small))).trans ((fine.errorRatioLe Z z).trans_eq' (by field_simp; ring)))
    grw [(On.indep_compl o oV).symm.sup_inf (On.indep_compl o oG).symm, excess_sup_le₂, excess_le_rk₂ (G ⊓ _), inf_le_left (a := G)]
    simp only [excess_eq_rank_sub_rank_inf₂, inf_left_idem, le_rfl]
  · grw [Finset.sum_le_sum fun i _ => k.share d0 (oR Z z) (oK i) (σ.off i) (oa Z.A i (On.inl Z.on_A)), ← Finset.sum_div, ← fine.share Z z]
    refine le_trans (b := (∑ i, (exc (σ.R Z) (σ.K i ⊔ a Z.A i) + F.r * ε)) / rk (V ⊔ G)) ?_ ((div (y := Fintype.card α * F.r * (Z.err + 2 * ε))
      (Finset.sum_nonneg fun _ _ => add_nonneg (exc_nonneg ..) (by positivity)) ?_).trans_eq (by rw [r]; field_simp))
    · gcongr (∑ i, (?_ + ?_)) / _ with i
      · grw [inf_le_right (a := V ⊔ G), excMod_triangle _ (𝓛.emb 0 (σ.R Z)) _ d0, zero, reducedExcess_le_excess _ _ d0, Emb.excess_hom_eq, zero_add]
      · grw [← le_sup_right (a := V)]; exact gen i
    · rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; linarith [h.share Z z]
  classical
  have ⟨_, _, o₁, o₂, _, _⟩ := F.fits q z; have oM := m ▸ 𝒞.on_M q; have := q.pos
  have i := k.fills (C := (F.Γ q ⊓ F.Γ' q).tens (M q)) (b := fun i => if ↑(g i) ∈ q.U then a (q.A ⊔ q.A') i else ⊤) θ0 (by clear * - o₁ o₂ oM; unfold reserved; sites) oK fun i => by
    split_ifs; exacts [oa _ i (Class.sup _ (On.inl q.on_A) (On.inr q.on_A')), Class.top _]
  rw [γ, γ', m]
  refine le_trans ?_ (i.trans ((excMod_mono _ _ le θ0).trans_eq (by congr! 4; split_ifs <;> simp)))
  grw [fine.fills q z]
  refine le_trans (le_of_eq ?_) (div_le_div₀ (excMod_nonneg _ _) ((h.fills q z).trans (excMod_le_excMod θ0 le_rfl ?_ le_rfl)) pos hi)
  · rw [r]; field_simp
  · rw [Hom.map_inf, Lax.map_pow]; gcongr; simp

end Frame.Sample
end RankTwoForms.Lift.Near
