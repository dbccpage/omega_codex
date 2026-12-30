import Gln.GaussianModel.RankTwo.HybridCorrelationCriterion.Degenerations.HardSubspaceWidth.UniformTerm
import Gln.GaussianModel.RankTwo.HybridCorrelationCriterion.ProductOfSurfaces.FlatSystems.Main

noncomputable section
namespace RankTwoForms.Hybrid.Narrow
open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Laurent Maass Maass.Anchored Displacement HardSubspace₂ Lin.Sub Filter

theorem exists_close : ∃ C : ℝ, ∀ {A : Multi} {n m : ℕ} {J : Type} [Finite J] {v : J → _ → Graph A.k} {S : Set Site} {η μ : ℝ} {X N B}, letI V := A.var n
    0 < η → 1 ≤ μ → (μ / η) ^ 2 ≤ m → S.Countable → On S N → On S B → (sys N B).Over V.const V.field → RankTwoForms.Label.Absorbs V.const V.field η μ X (sys N B) →
    (∀ j t, On S (v j t)) → (∀ j, ∃ Z Z' φ, IsRatio V.const V.field S Z Z' N B φ ∧ ulim _ (v j) = φ.1.graph) →
    ∃ s ∈ MultiSurfaceFunctions.tuples (Fun.tuples n) m, ∀ z ∈ s, ∀ z' ∈ s, CloseTables (.id A.k) (C * η) (v · ∘ z) (v · ∘ z') := by
  obtain ⟨C, close⟩ := MultiSurfaceFunctions.exists_close (Unit ⊕ Unit)
  refine ⟨C, fun {A n m J _ v S η μ X N B} pos one le c oN oB w a ov r => ?_⟩
  choose Z Z' φ r lim using r
  obtain ⟨M, D, T, -, d, oM, oD, rfl⟩ := X.exists_off c
  obtain ⟨x, full, cheap⟩ := a
  obtain ⟨k, -, p⟩ := Sys.over_sys.1 x
  have q := (Sys.over_sys.1 w).2.2
  rw [Sys.hull_sys, le_div_iff₀ p] at full
  rw [mul_comm, Sys.hull_eq_div, Sys.rank_mul, sys_mul_of_disjoint d oN oB oM oD, Sys.raw_sys_eq_unnormalisedHull, Sys.rank_sys, Sys.rank_sys, div_le_iff₀ (mul_pos q p), mul_left_comm] at cheap
  replace cheap j := le_of_mul_le_mul_left (((r j).hull k (On.compl oM d) (On.compl oD d) (by positivity)).trans cheap) q
  rw [A.var_const] at k full cheap
  obtain ⟨M, -, rfl⟩ := k
  exact close pos one p ((SitedFieldEmbedding.on_iff _).1 (On.compl oM d)) (On.compl oD d) (fun j => on_ultralimit (.of_forall (ov j))) (fun j => by norm_num [lim])
    (le_trans (by gcongr; nlinarith) full) (fun j => lim j ▸ cheap j) m le

theorem exists_inv_le : ∃ C : ℝ, ∀ {A₀ A : Multi} {b : A₀.Hom A} {n u} [NeZero n] {ℓ : (A.scaled u n).Cl →ₗ[ℝ] ℝ} {η Λ θ H : ℝ} (𝓗 : HardSubspace A₀.k 2)
    (L : Ideals A₀ u n (Fin 𝓗.b × Fin 𝓗.b → Bool)) (Z : Ideals A u n _), letI V := A.var n; letI Γ (X) := ℓ ((A.scaled u n).cls X)
    Monotone ℓ → 0 < η → 0 < θ → C * η ≤ 1 / 𝓗.L → (Λ / η) ^ 2 ≤ 𝓗.m → Disjoint L.sites Z.sites → (∀ y, Γ ((lift L b).sys y) = H) →
    (∀ y y', Γ (pair Z (lift L b) y y') ≤ H + η) →
    (∀ᶠ i in hyperfilter ℕ, ∃ X, ∃ μ ∈ Set.Icc 1 Λ, RankTwoForms.Label.Absorbs V.const V.field η μ X (sys (Z.whole i) (Z.kernel i))) →
    (∀ R : Set Site, R.Countable → R.Infinite → ∃ δ : Deg b.emb b.emb R, ∀ h W p (X : Sheaf n A.k (Fin 𝓗.R)), X.Fits (move L h 𝓗.y) b W R →
      (limUnder (hyperfilter ℕ) fun i => width ((W.image ((MultiSurfaceFunctions.const n _).comp b.emb).toEmb).map (𝓗.y · p)) (δ.upow _ (X.sub i))) ≤
        θ * (X.corank * (Γ (X.twisted (move L h 𝓗.y) b) - H))) → 1 / 𝓗.L ≤ 𝓗.b ^ 2 * (4 * (2 * (θ * η))) := by
  obtain ⟨C, close⟩ := exists_close
  refine ⟨C, fun {A₀ A b n u _ ℓ η Λ θ H} 𝓗 L Z mono e0 t0 small long apart level cheap smooth narrow => ?_⟩
  let j₀ : Fin 𝓗.R := ⟨0, 𝓗.R_pos⟩
  have ratio i j : ∃ φ, ∀ᶠ S in Site.large, (sys (Z.whole i) (Z.kernel i)).Over (A.var n).const (A.var n).field →
      IsRatio (A.var n).const (A.var n).field S (Z.source (𝓗.y j) i) (Z.source (𝓗.y j₀) i) (Z.whole i) (Z.kernel i) φ := by
    simp only [eventually_imp_distrib_left]
    exact Classical.byCases (fun o => (exists_isRatio (A.var n).rich (A.var n).le (A.var n).swaps o (Z.const _ i) (Z.const _ i) (Z.le _ i) (Z.le _ i) (Z.generate _ i)
      (Z.generate _ i)).imp fun _ h _ => h) fun no => ⟨1, fun o => (no o).elim⟩
  choose φ ratio using ratio
  choose v chart lim using fun i j => exists_charts (φ i j)
  obtain ⟨S, cS, sub, ratio, ov⟩ := Site.exists_large ((Site.eventually_subset Z.countable).and ((eventually_countable_forall.2 fun i => eventually_all.2 (ratio i)).and
    (eventually_countable_forall.2 fun i => eventually_all.2 fun j => eventually_countable_forall.2 fun t => eventually_on (v i j t))))
  obtain ⟨g, copies, off⟩ := exists_copies (Fin 𝓗.R) Set.countable_empty cS 𝓗.countable (by simp)
  have cU := 𝓗.countable.union (Set.countable_iUnion fun j => cS.image (g j))
  have sU j : g j '' S ⊆ 𝓗.S₀ ∪ ⋃ j, g j '' S := fun s m => .inr (Set.mem_iUnion_of_mem j m)
  obtain ⟨h, dT⟩ := Site.exists_disjoint L.countable cU
  obtain ⟨R, dR, cR, iR⟩ := Set.Infinite.exists_subset_countable_infinite (s := ((𝓗.S₀ ∪ ⋃ j, g j '' S) ∪ h '' L.sites)ᶜ) fun f =>
    Set.not_countable_univ (Set.union_compl_self _ ▸ (cU.union (L.countable.image h)).union f.countable)
  obtain ⟨dR, d⟩ := Set.disjoint_union_right.1 (Set.subset_compl_iff_disjoint_right.1 dR)
  obtain ⟨δ, narrow⟩ := narrow R cR iR
  obtain rfl : ℓ ((A.scaled u n).cls ((lift (move L h 𝓗.y) b).sys j₀)) = H := by
    rw [← level (𝓗.y j₀)]; congr 2; funext i; simp [Ideals.sys]
  have z j := rational_pair (L := lift L b) apart (𝓗.y j) (𝓗.y j₀)
  have late a p := eventually_width (L := move L h 𝓗.y) (φ := fun i j => perm (g j) (φ i j).1.graph) δ mono j₀ 𝓗.σ_pos t0 e0 d.symm dT.symm dR sU
    ((𝓗.Q_on.subset Set.subset_union_left).map (· a)) (fun j => (𝓗.Q_on.subset (off j).subset_compl_right).map _)
    (fun i j => ⟨(Algebraicity₂.Narrow.isChart_graph _).map _, On.image (lim i j ▸ on_ultralimit (.of_forall (ov i j))) _⟩) z (fun _ => cheap ..) (fun j => by
      filter_upwards [Z.rational.over, (lift L b).rational.over, (z j).over] with i o l z
      refine ⟨SubField.perm_mem _ _ (ratio i j o).field, fun c => ?_⟩
      simpa using (ratio i j o).pairedSystem_le_excess_mul (L := lift L b) apart sub (dT.symm.mono_right (sU j)) (Sys.over_sys.1 l).2.1 z c) (narrow h _ p)
  obtain ⟨i, o, ⟨X, μ, ⟨lo, hi⟩, absorbs⟩, late⟩ := (Z.rational.over.and (smooth.and (eventually_all.2 fun a => eventually_all.2 (late a)))).exists
  exact inv_le 𝓗 δ (A₀.isFunctions n) (by positivity) cS (fun j t => ⟨chart i j t, ov i j t⟩) (fun j => by rw [b.fieldOver_eq, ← A.var_field, lim]; exact (ratio i j o).field)
    off copies.pairwise dR small (close e0 lo (le_trans (by gcongr) long) cS (On.mono (Z.on i).2.1 sub) (On.mono (Z.on i).1 sub) o absorbs (ov i)
      fun j => ⟨_, _, _, ratio i j o, lim i j⟩) (by simpa only [lim] using late)

end RankTwoForms.Hybrid.Narrow
