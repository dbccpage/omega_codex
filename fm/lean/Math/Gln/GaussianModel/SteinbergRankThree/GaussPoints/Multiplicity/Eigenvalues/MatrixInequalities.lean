import Gln.GaussianModel.SteinbergRankThree.GaussPoints.Multiplicity.Eigenvalues.Limits.ConvergenceToArc
import Gln.GaussianModel.SteinbergRankThree.GaussPoints.Multiplicity.Eigenvalues.Limits.LatticeGeneration
import Gln.GaussianModel.SteinbergRankThree.GaussPoints.Multiplicity.Eigenvalues.EigenvalueExistence

noncomputable section
namespace SteinbergRankThree.Gauss.Fibre
open GaussianFoundations GaussianFoundations.Galois Lin.Sub Maass Filter Topology RankTwoForms RankTwoForms.ValuedField Hodge

variable {F E : Lin} [Tensor F] [Complete F] [Tensor E] [ValuedField E] {V : Hodge.Variety F} {B : Fibre V.const} {N A : F.Sub Unit}
  {I K : B.κ.Sub Unit} {θ d ε : ℝ} {R : Set Site}

theorem exists_excMod_sub_le (W : Whole V) (j : SitedFieldEmbedding B.κ E) (t : ∀ {ι : Type} [Finite ι] (X Y : B.κ.Sub ι), red (j (X ⊔ Y)) = red (j X) ⊔ red (j Y))
    (fin : V.Finite (sys N A)) (a : A ≤ N) (i : I ≤ K) (l : K ≤ B.c N) (p : 0 < θ) (e : 0 < ε)
    (h : ∀ w : B.Arc, w.potential θ N A I ≤ w.potential θ N A K + d) (c : R.Countable) (inf : R.Infinite)
    (oN : On Rᶜ N) (oA : On Rᶜ A) (oI : On Rᶜ I) (oK : On Rᶜ K) :
    ∃ (𝒜 : Finset (Σ n, F.Sub (Fin n))) (𝒮 : Finset (F.Sub Unit)), ∃ η > 0, (∀ X ∈ 𝒜, On Rᶜ X.2) ∧ (∀ X ∈ 𝒮, On Rᶜ X ∧ V.Finite (sys ⊤ X)) ∧
      ∀ x : MatrixValuedPoint (B.c.push j) R, (∀ X ∈ 𝒜, |rk (x X.2) - rk X.2| ≤ η) → (∀ X ∈ 𝒮, x.Stable η ⊤ X (ball 0)) →
        x.Stable η N A (cutLat θ (j (B.c N)) (j I)) → x.Stable η N A (cutLat θ (j (B.c N)) (j K)) →
          excMod θ (j K) (x A) - excMod θ (j I) (x A) ≤ (d + ε) * exc N A := by
  classical
  obtain ⟨n, -, pos⟩ := Sys.over_sys.1 fin.over
  by_contra! bad
  let α := (Finset (Σ n, F.Sub (Fin n)) × Finset (F.Sub Unit)) × ℕ
  choose x h₁ h₂ _ h₃ h₄ using fun s : α => bad {X ∈ s.1.1 | On Rᶜ X.2} {X ∈ s.1.2 | On Rᶜ X ∧ V.Finite (sys ⊤ X)} (1 / (s.2 + 1)) (by positivity)
    (fun _ m => (Finset.mem_filter.1 m).2) fun _ m => (Finset.mem_filter.1 m).2
  obtain ⟨𝒰, top⟩ := Ultrafilter.exists_le ((atTop ×ˢ atTop) ×ˢ atTop : Filter α)
  have : Unbounded 𝒰.toFilter := ⟨_, tendsto_snd.mono_left top⟩
  have small {η : ℝ} (q : 0 < η) : ∀ᶠ s : α in 𝒰, 1 / (s.2 + 1) ≤ η :=
    (tendsto_snd.mono_left top).eventually (tendsto_one_div_add_atTop_nhds_zero_nat.eventually_le_const q)
  have near {ι : Type} [Finite ι] {X : F.Sub ι} (o : On Rᶜ X) {η} (q : 0 < η) : ∀ᶠ s in 𝒰, |rk (x s X) - rk X| ≤ η := by
    filter_upwards [small q, (tendsto_fst.mono_left top).fst.eventually_ge_atTop {⟨_, X.reindex (Finite.equivFin ι)⟩}] with s le m
    change _ ≤ η
    simpa [(x s).apply_reindex o] using (h₁ s _ (Finset.mem_filter.2 ⟨Finset.singleton_subset_iff.1 m, Class.comap _ o⟩)).trans le
  obtain ⟨U, -⟩ := exists_valuedPow 𝒰 E one_pos
  have sc := U.isScalingEmbedding₂ one_pos
  have triv : (Tests.of U.K).TrivialAlong ((U.diag one_pos).comp j) := fun _ q _ _ _ _ f X =>
    (sc.test_eq f (j X) q).trans (MatrixValuedPoint.trivial_iff.2 t (by simpa) f X)
  let y := MatrixValuedPoint.power U c x
  have rank {ι : Type} [Finite ι] {X : F.Sub ι} (o : On Rᶜ X) : rk (y X) = rk X :=
    have := MatrixValuedPoint.hasLim c x o
    U.rk_lim_eq (Metric.nhds_basis_closedBall.tendsto_right_iff.2 fun _ => near o)
  have stable (X : F.Sub Unit) (o : On Rᶜ X) : y.Stable 0 ⊤ X (ball 0) := by
    rw [← sc.mod_ball_zero]
    refine MatrixValuedPoint.stable_power U c x o le_rfl fun η q => ?_
    obtain ⟨η, rfl⟩ : ∃ δ, 4 * δ = η := ⟨η / 4, by ring⟩
    replace q : 0 < η := by linarith
    obtain ⟨Y, f, lt⟩ := W.dense.exists_dist_lt X q
    obtain ⟨g, eq, off⟩ := exists_perm_off c o Y
    filter_upwards [small q, near o q, near (Class.sup _ off o) q, (tendsto_fst.mono_left top).snd.eventually_ge_atTop {perm g Y}] with s le u v m
    exact ((h₂ s _ (Finset.mem_filter.2 ⟨Finset.singleton_subset_iff.1 m, off, by rwa [← (perm g).map_top, sys_perm]⟩)).nearly le).of_near o off
      (by rw [← eq]; simpa using lt.le) u v
  have index : (d + ε) * exc N A ≤ excMod θ (U.diag one_pos (j K)) (y A) - excMod θ (U.diag one_pos (j I)) (y A) := by
    have := MatrixValuedPoint.hasLim c x oA
    have lim (Y) := ValuedProd.tendsto_excMod_lim U (.of_forall fun _ => one_pos) (fun _ => j Y) (fun s => x s A) p
    exact ge_of_tendsto' ((lim K).sub (lim I)) fun s => by simpa only [mul_one] using (h₄ s).le
  obtain ⟨w, le⟩ := MatrixValuedPoint.exists_arc (I := I) (K := K) (d := (d + ε / 2) * exc N A) c p oA fun J _ _ X o => by
    obtain ⟨U', z, on, r, le⟩ := y.exists_values (ε := ε / 2 * exc N A) c inf
      (fun ι _ _ => let ⟨Φ, q, m, r⟩ := B.packings.out ι; ⟨Φ, q, m, r.hom ((U.diag one_pos).comp j).toHom, MatrixValuedPoint.isPacking_red triv r⟩)
      rank stable n a ((U.diag one_pos).mono (j.mono i)) ((U.diag _).mono (j.mono l)) oN oA ((U.diag _).on (j.on oI)) ((U.diag _).on (j.on oK)) p
      (by positivity) (by
        simpa [cutLat] using MatrixValuedPoint.stable_power U c x (M := cutLat θ _ _) oA
          (sup_le inf_le_right ((lat_inf_ball _ p.le).ge.trans (inf_le_left.trans inf_le_right))) fun η q => (small q).mono fun s => (h₃ s).nearly) X o
    exact ⟨_, inferInstance, inferInstance, U'.emb.comp ((U.diag one_pos).comp j), ⟨z.toFun, z.le_comap, z.map_perm, z.const⟩,
      fun _ q _ _ _ _ f X => (U'.test_eq f _ q).trans (triv q f X), on, r, le_of_add_le_add_right (le_trans (by linarith) (index.trans le))⟩
  have := h w
  rw [← le_div_iff₀ pos, sub_div] at le
  simp only [Arc.potential, inf_eq_right.2 a] at this
  linarith

end SteinbergRankThree.Gauss.Fibre
