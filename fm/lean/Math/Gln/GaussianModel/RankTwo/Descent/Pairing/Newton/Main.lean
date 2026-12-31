import Gln.GaussianModel.RankTwo.Descent.Pairing.Newton.ComplementSum
import Gln.GaussianModel.RankTwo.Descent.Pairing.Newton.LatticeTransport

namespace RankTwoForms.Descent
open GaussianFoundations GaussianFoundations.Galois Maass Lin.Sub Hulls Filter Points Presented Newton
variable {Ω K : Lin} [Tensor Ω] [Complete Ω] [Tensor K] [ValuedField K] {S : GenericSurface Ω} {f : SitedFieldEmbedding S.const.lin K} {Y : Presented K S}
  {M : Y.Fibre f} {Q : Quadrics S f} {α β : Lattices.Lat → ℝ} {e δ Λ c : ℝ} {U : Set Lattices.Lat}

theorem Newton.Bounds.spansAt {P N A Z 𝒜} {T : Set Site} (h : Bounds M P δ Λ c) (l : 0 ≤ Λ)
    (p : ∀ X : Sys (Fun K), X.Over (Fun.const K).range (fnField S f) → P (sys (Fun.const K Z) 𝒜 * X))
    (sub : M.sites ⊆ Y.sites ∪ T) (oA : On (T \ M.sites) A) (oZ : On (T \ M.sites) Z) (o𝒜 : On (T \ M.sites) 𝒜)
    (near : dist (Fun.const K Z ⊓ 𝒜) (Fun.const K Z ⊓ fnOver S f A) ≤ δ * exc N A) (rank : |exc (Fun.const K Z) (fnOver S f A) - exc N A| ≤ δ * exc N A) :
    M.SpansAt T A Z Λ (c * exc N A / (1 - rk A)) := fun T' B G J d dj oB oG t => by
  have := Y.pos
  have zero : Y.unit * (0 - Λ * d) ≤ exc (Y.source ⊓ Z ⊓ G) J := by linear_combination exc_nonneg (Y.source ⊓ Z ⊓ G) J + Y.unit * Λ * M.nonneg t
  obtain z | pos := (exc_nonneg (Fun.const K G) (Fun.map f (S.toFun B))).eq_or_lt
  · rwa [← z, mul_zero]
  obtain z | z := eq_or_ne (1 - rk A) 0
  · rwa [z, mul_zero, zero_mul]
  have cZ := (Fun.const K).on oZ
  have cA : On _ (fnOver S f A) := (fnEmb S f).on oA
  have cG : On (T \ M.sites)ᶜ (Fun.const K G) := (Fun.const K).on (by sites)
  have cB : On (T \ M.sites)ᶜ (fnOver S f B) := (fnEmb S f).on (X := B) (by sites)
  have e : fnOver S f (A ⊔ B) = fnOver S f A ⊔ fnOver S f B := (fnEmb S f).map_sup ..
  rw [div_mul_cancel₀ _ z, inf_assoc, mul_assoc]
  refine h (𝒜 := 𝒜 ⊔ fnOver S f B) ?_ t (by sites) (by sites [show On T' (fnOver S f B) from (fnEmb S f).on oB]) (by sites) ?_ ?_
  · rw [Hom.map_inf, ← sys_mul cZ o𝒜 cG cB]; exact p _ (Sys.over_sys.2 ⟨SitedFieldEmbedding.range_self .., fnOver_mem S f B, pos⟩)
  · rw [Hom.map_inf, e, dist_kernel_inf_sup cZ o𝒜 cA cG cB, ← mul_assoc]; exact mul_le_mul_of_nonneg_right near pos.le
  · rw [Hom.map_inf, e, excess_inf_sup_of_on_compl₂ cZ cA cG cB, ← mul_assoc]
    exact ((congrArg _ (sub_mul ..).symm).trans ((abs_mul ..).trans (congrArg _ (abs_of_pos pos)))).trans_le (mul_le_mul_of_nonneg_right rank pos.le)

theorem Presented.Fibre.HasDegrees.newton {s : ℝ × ℝ} {c : Fin 2 → ℝ} (h : M.HasDegrees Q α β e) (mα : Measurable α) (mβ : Measurable β)
    (bα : Bdd α) (bβ : Bdd β) (e0 : 0 ≤ e) (u : MeasurableSet U) (s₁ : 0 ≤ s.1) (s₂ : 0 ≤ s.2) (c0 : ∀ i, 0 ≤ c i) :
    M.Newton Q s c U (area s c α β U - 2 * (1 + c 0 + 2 * s.1) * (1 + c 1 + 2 * s.2) * e) := by
  have := c0 0; have := c0 1
  obtain ⟨Λ, l, h⟩ := price_exists_newton_inequality_complement (u := c 0 + s.1) (u' := c 1 + 2 * s.2) (v := c 0 + 2 * s.1) (v' := c 1 + s.2) (C := 3)
    (κ := (1 + c 0 + 2 * s.1) * (1 + c 1 + 2 * s.2)) h u (by gcongr ?_ * ?_ <;> linarith) (by gcongr ?_ * ?_ <;> linarith)
    (by refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> positivity)
  rw [← area_eq s c mα mβ bα bβ u, ← mul_assoc] at h
  refine ⟨Λ, l, fun ε pos => ?_⟩
  obtain ⟨δ, h, δ0, small⟩ := ((h _ (sub_lt_self _ pos)).and (Ioo_mem_nhdsGT (show 0 < min 1 ε / 4 by positivity))).exists
  have := min_le_left 1 ε; have := min_le_right 1 ε
  refine ⟨δ, δ0, fun τ τ0 => ?_⟩
  obtain ⟨t, total, splits⟩ := exists_splits Q s c u δ0 τ0
  refine ⟨t, total, h.mono fun a h => h.mono fun p h X F V x x' v thin emb => ?_⟩
  replace splits := splits x x'
  generalize X * F * sysOver S f (S.prod t) = Z at *
  obtain ⟨N, A, T, -, dj, oN, oA, rfl⟩ := V.exists_off M.countable
  rw [sysOver_sys, (S.surf.map f).const_eq] at emb
  have rank : exc (fnOver S f N) (fnOver S f A) = exc N A := (fnEmb S f).excess_hom_eq ..
  obtain ⟨_, 𝒜, P, ⟨C, -, rfl⟩, oC, o𝒜, le, spec, turns, covers, near, gen⟩ := exists_inside emb (Fun.const K).rich_range splits.over M.countable
    ((fnEmb S f).on (On.compl oN dj)) ((fnEmb S f).on (On.compl oA dj)) (by rw [rank]; simpa using v.pos) (by rwa [rank, ← Sys.rank_sys]) (by linarith)
  rw [rank] at near gen
  replace oC := (Fun.const K).on_iff.1 oC
  obtain ⟨W, w, _, _, _, _⟩ := Site.exists_large ((eventually_on N).and ((eventually_on A).and ((eventually_on C).and (eventually_on 𝒜))))
  have := M.subset
  exact ⟨(W ∪ M.sites) \ Y.sites, N, A, C, (w.union M.countable).mono Set.sdiff_subset, by sites, by sites, by sites, by sites, rfl, le,
    (S.surf.map f).const_eq ▸ covers.mono (by linarith),
    h.spansAt l (fun _ => ((splits.mul (spec _)).turns turns).mul) (by sites) (by sites) (by sites) (by sites) near gen⟩

end RankTwoForms.Descent
