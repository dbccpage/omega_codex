import Gln.GaussianModel.RankTwo.HybridCorrelationCriterion.Degenerations.Defs
import Gln.GaussianModel.RankTwo.HybridCorrelationCriterion.Degenerations.HardSubspaceWidth.TwistedCost
import Gln.GaussianModel.RankTwo.HybridCorrelationCriterion.Degenerations.HardSubspaceWidth.CostLimit
import Gln.GaussianModel.RankTwo.HybridCorrelationCriterion.Degenerations.HardSubspaceWidth.PairedSystem
import Gln.GaussianModel.RankTwo.HybridCorrelationCriterion.Degenerations.HardSubspaceWidth.WidthOnVariety

noncomputable section
namespace RankTwoForms.Hybrid.Narrow
open GaussianFoundations GaussianFoundations.Galois Maass Maass.Anchored Displacement HardSubspace₂ Lin.Sub Finset Filter Topology
open Algebraicity₂.Narrow (mix_eq_sup rk_graded)

theorem width_le_excess_sup {k : Lin} [Tensor k] {J : Type} [Fintype J] {W : Maass.Partition k J} {G : J → k.Sub Unit} {X} (l : ∀ j, G j ≤ W j) (x : X ≤ univ.sup G) (y : J → Bool) :
    width (W.map y) X ≤ exc (univ.sup G) X := by
  have b s : rk (({j | y j = s} : Finset J).sup G) ≤ rk (X ⊓ W.map y s) + exc (univ.sup G) X := by
    grw [← excess_mono₃ (sup_mono (subset_univ {j | y j = s})) le_rfl, excess_eq_rank_sub_rank_inf₂, W.map_apply, ← rk_mono (inf_le_inf_left X (sup_mono_fun fun j _ => l j)), inf_comm, add_sub_cancel]
  have := sum_fiberwise univ y fun j => rk (G j)
  simp only [← rk_graded l, Fintype.sum_bool] at this
  rw [width, Fintype.sum_bool]
  linarith [b true, b false, excess_of_ge₂ x]

theorem exists_tendsto {f : ℕ → ℝ} {a b : ℝ} (h : ∀ᶠ i in hyperfilter ℕ, f i ∈ Set.Icc a b) : ∃ x ∈ Set.Icc a b, Tendsto f (hyperfilter ℕ) (𝓝 x) :=
  isCompact_Icc.ultrafilter_le_nhds' ((hyperfilter ℕ).map f) h

variable {A₀ A : Multi} {n : ℕ} [NeZero n] {u : ℕ → ℕ} {J : Type} [Fintype J] {b : A₀.Hom A} {L : Ideals A₀ u n J} {R U : Set Site} {S : J → Set Site}
  {W : Maass.Partition A₀.k J} {φ : ℕ → J → Graph (MultiSurfaceFunctions n A.k)} {Z : J → ℕ → Sys (MultiSurfaceFunctions n A.k)} {σ θ η : ℝ} {y : J → Bool}

theorem eventually_width (δ : Deg b.emb b.emb R) {ℓ : (A.scaled u n).Cl →ₗ[ℝ] ℝ} (mono : Monotone ℓ) (j₀ : J) (s0 : 0 < σ) (t0 : 0 < θ) (e0 : 0 < η)
    (d : Disjoint L.sites R) (dT : Disjoint L.sites U) (dR : Disjoint R U) (sub : ∀ j, S j ⊆ U) (w : W.In (On U)) (off : ∀ j, W.In (On (S j)ᶜ))
    (hφ : ∀ i j, IsChart (φ i j) ∧ On (S j) (φ i j)) (z : ∀ j, (A.scaled u n).Rational (Z j)) :
    letI 𝓕 := A.scaled u n; letI M := lift L b; letI V := W.image ((MultiSurfaceFunctions.const n _).comp b.emb).toEmb
    (∀ j, ℓ (𝓕.cls (Z j)) ≤ ℓ (𝓕.cls (M.sys j₀)) + η) →
    (∀ j, ∀ᶠ i in hyperfilter ℕ, (A.var n).field (φ i j) ∧ ∀ c : Cost (A.var n).const (A.var n).field,
      c ((M.source j₀ i).prod (M.source j i) ⊓ (φ i j ⊔ .prod ⊥ (M.kernel i))) ≤ exc (M.whole i) (M.kernel i) * c.sys (Z j i)) →
    (∀ X : Sheaf n A.k J, X.Fits L b W R →
      (limUnder (hyperfilter ℕ) fun i => width (V.map y) (δ.upow _ (X.sub i))) ≤ θ * (X.corank * (ℓ (𝓕.cls (X.twisted L b)) - ℓ (𝓕.cls (M.sys j₀))))) →
    ∀ᶠ i in hyperfilter ℕ, ∀ P : Position (W.image b.emb.toEmb) S U σ, width (V.map y) (δ.upow _ (turn (V.mix (φ i)) (MultiSurfaceFunctions.const n _ P.middle))) < 2 * (θ * η) * σ := by
  set M := lift L b
  set V := W.image ((MultiSurfaceFunctions.const n _).comp b.emb).toEmb
  intro low cheap narrow
  have : Nonempty (Position (W.image b.emb.toEmb) S U σ) := ⟨⊥, ⊥, ⊥, by constructor <;> simp [s0.le], by simp, by simp⟩
  by_contra bad
  simp only [← Ultrafilter.eventually_not, not_forall, not_lt] at bad
  obtain ⟨P, bad⟩ := bad.choice
  let X : Sheaf n A.k J := ⟨fun i => (P i).high, fun i => turn (V.mix (φ i)) (MultiSurfaceFunctions.const n _ (P i).middle)⟩
  have const (X : A.k.Sub Unit) : (A.var n).const (MultiSurfaceFunctions.const n _ X) := A.var_const n ▸ ⟨X, trivial, rfl⟩
  have oV : V.In (On U) := w.emb _
  have oφ i j := On.mono (hφ i j).2 (sub j)
  have t i {F : SubField _} (k : F (M.kernel i)) (f : ∀ j, F (φ i j)) : Twisted (A.var n).const F L.sites V (M.kernel i) (M.source j₀ i) (MultiSurfaceFunctions.const n _ (P i).middle)
      (M.source · i) (fun j => MultiSurfaceFunctions.const n _ ((P i).low j)) (fun j => MultiSurfaceFunctions.const n _ ((P i).high j)) (φ i) σ :=
    ⟨L.countable, ⟨k, (M.on i).1⟩, ⟨M.const .., (M.on i).2.2 _⟩, fun _ => ⟨M.const .., (M.on i).2.2 _⟩, fun _ => by simp only [source_sup], fun _ => const _,
      oV.subset dT.subset_compl_left, (P i).between.map (MultiSurfaceFunctions.const n _).toEmb fun X x => ⟨const X, On.compl (SitedFieldEmbedding.on _ x) dT⟩, ⟨const _, On.compl (SitedFieldEmbedding.on _ (P i).on) dT⟩,
      fun j => (hφ i j).1, fun j => ⟨f j, On.compl (oφ i j) dT⟩, fun j => ((off j).emb _).off_compl (hφ i j).2,
      fun j => ⟨On.indep_compl (hφ i j).2 (SitedFieldEmbedding.on _ ((P i).idle j).1), On.indep_compl (hφ i j).2 (SitedFieldEmbedding.on _ ((P i).idle j).2)⟩⟩
  have t' i := t i (F := ⊤) trivial fun _ => trivial
  have oX i : On U (X.sub i) := turn_mem _ (oV.mix (oφ i)) (SitedFieldEmbedding.on _ (P i).on)
  let κ i := exc (univ.sup fun j => MultiSurfaceFunctions.const n _ ((P i).high j)) (MultiSurfaceFunctions.const n _ (P i).middle)
  let D j i := rk (MultiSurfaceFunctions.const n _ ((P i).high j)) - rk (MultiSurfaceFunctions.const n _ ((P i).low j))
  have D0 j i : 0 ≤ D j i := sub_nonneg.2 (rk_mono ((t' i).between.le j))
  have gap i : ∑ j, D j i ≤ σ := (t' i).between.gap
  have small i : κ i ≤ σ := (le_add_of_nonneg_right (exc_nonneg ..)).trans ((t' i).gap.trans_le (gap i))
  have wd i : width (V.map y) (δ.upow _ (X.sub i)) ≤ κ i := by
    refine le_trans ?_ ((width_le_excess_sup (t' i).between.le_event (t' i).turn_le y).trans_eq (t' i).excess_turn₂)
    refine sub_le_sub ((δ.upow _).rk_eq (On.compl (oX i) dR)).le (sum_le_sum fun s _ => ?_)
    have o := (MultiSurfaceFunctions.const n _).on (On.compl (w.map y s) dR)
    rw [show V.map y s = MultiSurfaceFunctions.map n b.emb (MultiSurfaceFunctions.const n _ (W.map y s)) by simp [V, Partition.map_apply, Partition.image]]
    exact ((δ.upow _).le_rk_inf (On.compl (oX i) dR) ((MultiSurfaceFunctions.map n b.emb).on o)).trans_eq (by rw [(δ.upow _).base o])
  obtain ⟨p, ⟨p0, -⟩, tp⟩ := exists_tendsto (f := κ) (.of_forall fun i => ⟨exc_nonneg .., small i⟩)
  obtain ⟨x, ⟨big, -⟩, tx⟩ := exists_tendsto (bad.mono fun i h => ⟨h, (wd i).trans (small i)⟩)
  choose q q0 tq using fun j => exists_tendsto (f := D j) (.of_forall fun i => ⟨D0 j i, (single_le_sum (fun j _ => D0 j i) (mem_univ j)).trans (gap i)⟩)
  have pos : 0 < p := (big.trans (le_of_tendsto_of_tendsto' tx tp wd)).trans_lt' (by positivity)
  have corank : X.corank = p := (tp.congr fun i => by rw [(MultiSurfaceFunctions.const n _).map_finsetSup]; exact (t' i).excess_turn₂.symm).limUnder_eq
  have twisted i : X.twisted L b i = sys ((V.mix fun j => MultiSurfaceFunctions.const n _ ((P i).high j)) ⊓ V.mix (M.source · i)) (X.sub i ⊔ M.kernel i) := by
    rw [← V.mix_inf, mix_eq_sup fun j => inf_le_of_left_le ((t' i).between.le_event j)]; rfl
  have late := (eventually_all.2 cheap).and ((tp.eventually_const_lt pos).and M.rational.over)
  simp only [Sys.over_sys, ← excess_source_eq_whole M j₀] at late
  obtain ⟨r, le⟩ := cost_rational_and_cls_sub_le_of_sys_le (𝓕 := A.scaled u n) (X := X.twisted L b)
    (late.mono fun i ⟨c, p, _, k, r⟩ => twisted i ▸ (t i k fun j => (c j).1).over (A.var n).le r p) (rational_source M j₀) z tp pos tq (fun j => (q0 j).1)
    (late.mono fun i ⟨h, p, _, k, r⟩ c => twisted i ▸ (t i k fun j => (h j).1).sys_le c r p fun j => (h j).2 c)
  have apart := Set.disjoint_union_left.2 ⟨dT, dR⟩
  replace narrow := narrow X ⟨fun i => (P i).between.le_event, fun i => by rw [(MultiSurfaceFunctions.const n _).map_finsetSup]; exact (t' i).turn_le, corank ▸ pos, r, d,
    w.subset apart.subset_compl_left, fun i j => On.compl ((P i).between.high_mem j) apart, fun i => On.compl (oX i) apart⟩
  replace le := mono le
  simp only [map_sum, map_smul, map_sub, smul_eq_mul] at le
  replace le := le.trans (sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (sub_le_iff_le_add'.2 (low j)) (q0 j).1)
  grw [← sum_mul, le_of_tendsto' (tendsto_finsetSum _ fun j _ => tq j) gap] at le
  grw [tx.limUnder_eq, corank, le] at narrow
  linarith [mul_pos (mul_pos t0 e0) s0]

end RankTwoForms.Hybrid.Narrow
