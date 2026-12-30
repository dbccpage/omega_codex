import Gln.GaussianModel.RankTwo.SignComparison.Cuts.Solutions
import Gln.GaussianModel.RankTwo.SignComparison.Cuts.Defs
import Gln.GaussianModel.RankTwo.Descent.Frames.GenericSurface
import Gln.GaussianModel.RankTwo.Descent.DirectImage.AuxiliarySystems.TestKernels

noncomputable section
namespace RankTwoForms.Same.Cuts
open GaussianFoundations GaussianFoundations.Galois Maass Lin.Sub Hulls Filter Topology Descent

section
variable {Ω Ω' : Lin} [Tensor Ω] [Tensor Ω'] {k : SubField Ω} {R : Set Site} {Γ A B K K' J N Q : Ω.Sub Unit} {C X : Sys Ω} {γ d e s : ℝ}

variable (k) in
def Realises (R : Set Site) (Γ A K : Ω.Sub Unit) (γ e : ℝ) : Prop := ∃ Q Θ, k Q ∧ k Θ ∧ IsPacking Θ ∧ (On R Θ ∧ On R Q ∧ On R (turn Θ A) ∧ On R K) ∧ Indep Q K ∧
  rk Q = γ ∧ turn Θ Γ = Q ∧ dist (Q ⊓ K) (Q ⊓ turn Θ A) ≤ e * γ

theorem HasSol.map {k' : SubField Ω'} {φ : SitedFieldEmbedding Ω Ω'} (h : HasSol k K s e X) (c : ∀ {K : Ω.Sub Unit}, k K → k' (φ K)) : HasSol k' (φ K) s e (φ.sysMap X) := by
  obtain ⟨_, ⟨J, N, A, n, a, j, l, x, rfl, rfl⟩, le⟩ := h
  exact ⟨_, ⟨φ J, φ N, φ A, n.imp fun _ h => ⟨φ.on h.1, φ.on h.2⟩, a.imp fun _ h => ⟨φ.on h.1, φ.on h.2⟩, c j, φ.mono l, by simpa only [← Hom.map_sup, Emb.excess_hom_eq], rfl,
    (φ.sysMap_sys ..).symm⟩, by simpa using le⟩

theorem Realises.map {k' : SubField Ω'} {φ : SitedFieldEmbedding Ω Ω'} (h : Realises k R Γ A K γ e) (c : ∀ {ι : Type} [Finite ι] {K : Ω.Sub ι}, k K → k' (φ K)) : Realises k' R (φ Γ) (φ A) (φ K) γ e := by
  obtain ⟨Q, Θ, q, t, p, o, i, r, eq, d⟩ := h
  have map (X : Ω.Sub Unit) : turn (φ Θ) (φ X) = φ (turn Θ X) := by simp
  refine ⟨φ Q, φ Θ, c q, c t, Change.isPacking_emb (φ.toPartialFieldEmb ⊤) trivial p, ?_, i.imp fun _ h => ⟨φ.on h.1, φ.on h.2⟩, by simpa, by rw [map, eq], by simpa only [map, ← Hom.map_inf, Emb.dist_eq]⟩
  exact ⟨φ.on o.1, φ.on o.2.1, map A ▸ φ.on o.2.2.1, φ.on o.2.2.2⟩

theorem Solves.of_perm [Complete Ω] {g : Equiv.Perm Site} (h : Solves k (g '' R) (perm g Γ) (perm g A) e C X) : Solves k R Γ A e C X := by
  obtain ⟨J, N, B, n, b, c, l, x, e⟩ := h
  have on {N : Ω.Sub Unit} (n : On (g '' R)ᶜ N) : On Rᶜ (perm g⁻¹ N) := by rwa [← on_image_perm (g := g), perm_perm_inv, Set.image_compl_eq g.bijective]
  exact ⟨perm g⁻¹ J, _, _, on n, on b, by simpa, by simpa only [Hom.map_inf, perm_inv_perm] using (perm g⁻¹).mono l,
    by rwa [← perm_inv_perm g A, ← Hom.map_sup, Emb.excess_hom_eq, Emb.excess_hom_eq], by simpa using e⟩

theorem exc_sup_le_add_dist_mul (l : J ≤ N ⊓ Q) (n : On Rᶜ N) (b : On Rᶜ B) (q : On R Q) (o : On R K) (o' : On R K') :
    exc J (B ⊔ K') ≤ exc J (B ⊔ K) + dist (Q ⊓ K) (Q ⊓ K') * exc N B := by
  have := exc_nonneg N B
  grw [excess_le_add_inf₂ J (B ⊔ K') (B ⊔ K), inf_le_inf_right _ l, inf_comm N, sup_comm B K', sup_comm B K, excess_kernel_inf_sup q o o' n b, ← excess_le_dist₂, excess_inf_right_of_le₂ inf_le_left]

theorem Realises.isSol [Complete Ω] (h : Realises k R Γ A K γ e) (c : Solves k R Γ A (d * γ) C X) : ∃ Q D, k Q ∧ rk Q = γ ∧ Sys.Turns k C D ∧ IsSol k K (d + e) D (X * sys Q ⊥) := by
  obtain ⟨Q, Θ, q, t, p, ⟨oT, oQ, oA, oK⟩, i, rfl, eq, near⟩ := h
  obtain ⟨J, N, B, n, b, j, l, x, rfl, rfl⟩ := c
  have fix {N : Ω.Sub Unit} (n : On Rᶜ N) : turnEmb p N = N := turnEmb_of_indep p (On.indep_compl oT n).symm
  replace l := (turnEmb p).mono l
  rw [Hom.map_inf, fix n, turnEmb_apply, turnEmb_apply, eq] at l
  rw [← (turnEmb p).excess_hom_eq J, Hom.map_sup, fix b, turnEmb_apply, turnEmb_apply] at x
  have := exc_nonneg N B
  have oQ' : On Rᶜᶜ Q := by rwa [compl_compl]
  refine ⟨Q, sys (turn Θ J) B, q, rfl, ⟨Θ, J, B, t, p, rfl, by rw [← turnEmb_apply p (X := B), fix b]⟩, turn Θ J, N ⊓ Q, B, (On.indep_compl oK n).symm.inf_left i, (On.indep_compl oK b).symm,
    Class.pack _ (Class.packAlong _ t) (Class.left _ j), l, ?_, rfl, by rw [sys_mul n b oQ' (Class.bot _), sup_bot_eq]⟩
  rw [excess_inf_eq_mul_rk₂ n b oQ']
  linear_combination exc_sup_le_add_dist_mul l n b oQ oA oK + x + exc N B * (dist_comm _ _).trans_le near

theorem Realises.exists_le (h : Realises k R Γ A K γ e) (c : HasSol k K s d (sys N B)) (n : On Rᶜ N) (b : On Rᶜ B) :
    ∃ J, k J ∧ J ≤ N ⊓ Γ ∧ s * γ * exc N B ≤ exc J B ∧ exc J (B ⊔ A) ≤ (d + e) * γ * exc N B := by
  obtain ⟨Q, Θ, q, t, p, ⟨oT, oQ, oA, oK⟩, i, rfl, eq, near⟩ := h
  obtain ⟨C, c, share⟩ := c
  obtain ⟨S, S', s, -, dis, o, o'⟩ := i.exists_countable
  replace o := On.inter o oQ
  have b' : On (S ∩ R)ᶜ B := On.mono b (by grind)
  have k' : On (S ∩ R)ᶜ K := On.mono o' (by grind)
  obtain ⟨J, j, l, x, off, rfl⟩ := c.exists_off (On.indep_compl oK n).symm (On.indep_compl oK b).symm (s.mono Set.inter_subset_left) (On.mono n (by grind)) b' k'
  rw [← compl_compl (S ∩ R)] at o
  have fix {N : Ω.Sub Unit} (n : On Rᶜ N) : turnEmb p N = N := turnEmb_of_indep p (On.indep_compl oT n).symm
  simp only [Sys.rank_sys] at share
  have := rk_nonneg Q; have := exc_nonneg N B
  refine ⟨Θ.relPreimage (J ⊓ Q), Class.relPreimage _ t (k.inf j q), (turnEmb p).le_iff.1 ?_, ?_, ?_⟩
  · rw [Image.turnEmb_relPreimage, Hom.map_inf, fix n, turnEmb_apply, eq]; gcongr
  · rw [← (turnEmb p).excess_hom_eq (relPreimage ..), Image.turnEmb_relPreimage, fix b, excess_inf_eq_mul_rk₂ off b' o]
    linear_combination rk Q * share
  rw [← (turnEmb p).excess_hom_eq (relPreimage ..), Image.turnEmb_relPreimage, Hom.map_sup, fix b, turnEmb_apply]
  linear_combination exc_sup_le_add_dist_mul (inf_le_inf_right Q l) n b oQ oK oA + excess_inf_eq_mul_rk₂ off (Class.sup _ b' k') o + rk Q * x + exc N B * near

end

variable {Ω k : Lin} [Tensor Ω] [Complete Ω] [Tensor k] [Complete k] [IsRich k] {S : GenericSurface Ω} {f : SitedFieldEmbedding S.const.lin k} {K : (Fun k).Sub Unit} {e : ℝ}

theorem exists_realises (m : (S.surf.map f).V.field K) (proper : rk K < 1) (e0 : 0 < e) :
    ∃ R Γ A, ∃ γ > 0, Set.Countable R ∧ On R Γ ∧ On R A ∧ Realises (S.surf.map f).V.const R (Fun.const k Γ) (fn S f A) K γ e := by
  obtain ⟨ε, ε0, le⟩ : ∃ ε > 0, ε ≤ min (e / 2) (1 / 4) := ⟨_, by positivity, le_rfl⟩
  rw [le_min_iff] at le
  obtain ⟨η, η0, h⟩ := exists_embeds_small ε0
  have o : (sys ⊤ K).Over (S.surf.map f).V.const (S.surf.map f).V.field := Sys.over_sys.2 ⟨Class.top _, m, by simpa [excess_of_ge₂]⟩
  obtain ⟨z, z0, tilt⟩ := ((eventually_gt_atTop 0).and (eventually_all.2 fun i => ((S.surf.map f).V.height i).eventually_tilt_lt (sys ⊤ K) η0)).exists
  have := S.variety.pads_neBot z0
  obtain ⟨⟨P, _⟩, h⟩ := (((S.toMap f).tendsto_pads z0).eventually (h _ z0 o fun i => (tilt i).le)).exists
  obtain ⟨N, A, rfl⟩ := P.exists_rep
  obtain ⟨_, _, eq, ⟨E⟩⟩ := h.exists_right Set.countable_empty (Class.top _) (by simp [on_univ])
  obtain ⟨g, -, rfl⟩ := sys_eq_iff.1 (eq.trans (S.toMap_sys f N A)).symm
  have ⟨q, _, t⟩ := E.const
  obtain ⟨Γ, -, hΓ⟩ : (Fun.const k).range (E.Θ.relPreimage E.Q) := by rw [← (S.surf.map f).const_eq]; exact Class.relPreimage _ t q
  obtain ⟨R, r, o₁, o₂, o⟩ := Site.exists_large ((eventually_on Γ).and <| (eventually_on (perm g A)).and <| (eventually_on E.Θ).and <| (eventually_on E.Q).and <|
    (eventually_on (turn E.Θ (fn S f (perm g A)))).and (eventually_on K))
  refine ⟨R, Γ, perm g A, _, E.pos.1, r, o₁, o₂, _, _, q, t, E.packing, o, E.indep.2.1.symm, rfl, by rw [hΓ, ← turnEmb_apply E.packing, Image.turnEmb_relPreimage], ?_⟩
  have near := E.near; have rank := (abs_le.1 E.abs_rank_sub).1
  simp only [top_inf_eq, ← SitedFieldEmbedding.map_perm] at near rank
  refine near.trans ?_
  have one : exc ⊤ K * rk E.Q ≤ rk E.Q := mul_le_of_le_one_left E.pos.1.le (by simp [excess_of_ge₂, rk_nonneg])
  have := nonneg_of_mul_nonneg_right (dist_nonneg.trans near) ε0
  generalize exc (α := (Fun k).Sub Unit) _ _ * rk E.Q' = x at rank this ⊢
  grw [le.1, show x ≤ 2 * rk E.Q by nlinarith only [rank, one, this, le.2]]; linarith only []

end RankTwoForms.Same.Cuts
