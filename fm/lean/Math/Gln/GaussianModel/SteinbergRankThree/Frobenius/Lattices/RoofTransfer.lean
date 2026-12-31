import Gln.GaussianModel.SteinbergRankThree.Frobenius.Lattices.ApproximateIsomorphism
import Gln.GaussianModel.SteinbergRankThree.Frobenius.Lattices.GaussPoints
import Gln.GaussianModel.SteinbergRankThree.Frobenius.Lattices.ReductionCriterion
import Gln.GaussianModel.SteinbergRankThree.Frobenius.Lattices.Roof
import Gln.GaussianModel.RankTwo.Foundations.SampledSystems.Product

namespace SteinbergRankThree.Frobenius.Valuation
open GaussianFoundations GaussianFoundations.Galois Lin.Sub Maass Filter Topology RankTwoForms RankTwoForms.ValuedField
noncomputable section

variable [Datum] {Z : Flow} {K : Lin} [Tensor K] [Complete K] {W : Weil Z} {σ : Action Z K} {𝓕 : Functions W σ} {𝒞 : 𝓕.Classes} {x : Prime W}

section
variable {Ω : Lin} [Tensor Ω] {V : Set Site} {S : Ω.Sub (Unit ⊕ Unit)} {A A' M J : Ω.Sub Unit}

theorem pow_sum_unit {L : Lin} (M : L.Sub Unit) : M.pow (Unit ⊕ Unit) = M.prod M := by
  ext; simp [Unique.forall_iff]

theorem relSymm_inf_pow : (S ⊓ M.pow _).relSymm = S.relSymm ⊓ M.pow _ := rel_ext fun _ _ => by simp [pow_sum_unit, and_comm]

private theorem excess_image_eq_excess_preimage₅ {ι κ : Type} [Finite ι] [Finite κ] (f : Ω.Map ι κ) (X Y) : exc (f.image X) Y = exc X (f.preimage Y) := by
  have k := f.rk_exact (X ⊓ f.preimage Y)
  rw [f.image_inf_preimage, inf_assoc, ← f.preimage_inf, inf_bot_eq] at k
  rw [excess_eq_rank_sub_rank_inf₂, excess_eq_rank_sub_rank_inf₂]; linarith [f.rk_exact X]

theorem excess_relImage_inf_pow_eq_mul (s : On V S) (a : On V A) (a' : On V A') (m : On Vᶜ M) (j : On Vᶜ J) :
    exc ((S ⊓ M.pow _).relImage (A ⊔ J)) (A' ⊔ J) = exc (S.relImage A) A' * exc M J := by
  have k (S : Ω.Sub (Unit ⊕ Unit)) (A A') : exc (S.relImage A) A' = exc S (A.prod A') - exc S (A.prod ⊤) := by
    rw [relImage, ← Lin.Map.image_ofMat, excess_image_eq_excess_preimage₅]; simp [Lin.Sub.prod, excess_eq_rank_sub_rank_inf₂, inf_comm _ S, inf_assoc]
  rw [k, k, sub_mul, ← excess_inf_sup_pow s (by sites) m j, ← excess_inf_sup_pow s (by sites) m j, pow_sum_unit J, ← Lin.Sub.prod_sup, ← Lin.Sub.prod_sup, top_sup_eq]

variable [ValuedField Ω] {Y Γ : Ω.Mod Unit}

theorem relImage_mul_lat (s : On V S) (y : Lies V Y) (m : On Vᶜ M) : (sub (S ⊓ M.pow _)).relImage (Y * lat M) = (sub S).relImage Y * lat M := by
  rw [mul_comm (relImage ..), mul_eq_smul (lat M), smul_relImage, lat_smul, mul_lat, pow_sum_unit]
  simp only [pow_unit, span_lat]
  ext; simp only [Hom.map_inf, Lax.map_prod, mem_relImage, rel_inf, rel_prod, Lin.Sub.mem_inf]; aesop

theorem gens_mul_lat (c : Lies V Γ) (y : Lies V Y) (a : On V A) (m : On Vᶜ M) (j : On Vᶜ J) :
    gens (Γ * lat M) (Y * lat M ⊔ sub (A ⊔ J)) = gens Γ (Y ⊔ sub A) * exc M J :=
  tendsto_nhds_unique (tendsto_gens ..) <| ((tendsto_gens ..).mul_const _).congr fun t => by
    rw [sup_right_comm (Y * _), ← twist_mul, ← sup_mul_eq, mul_comm Γ, mul_comm _ (lat M), sup_comm A, len_mul_target .., lat_sup_sub, sup_right_comm]
    ring

end

variable (η : Valuation 𝒞 x) {V : Set Site} {S : K.Sub (Unit ⊕ Unit)} {N N' M : K.Sub Unit} {A A' J : 𝓕.Fn.Sub Unit} {Λ Λ' Λ₀ Γ E : η.L.Mod Unit}
  {b c e δ ε κ : ℝ}

structure Carries (S : K.Sub (Unit ⊕ Unit)) (A A' : 𝓕.Fn.Sub Unit) (Λ₀ Γ : η.L.Mod Unit) (e : ℝ) : Prop where
  source : Λ₀ ≤ (sub (η.old S)).relPreimage Γ
  target : (sub (η.old S)).relImage Λ₀ ≤ Γ
  onto (g) : gens (η.modAt g Γ) (η.modAt g ((sub (η.old S)).relImage Λ₀) ⊔ sub (η.embAt g A')) ≤ e
  preimage : exc ((𝓕.const S).relPreimage A') A ≤ e
  image : exc ((𝓕.const S).relImage A) A' ≤ e

theorem _root_.SteinbergRankThree.Frobenius.HasNearIdentification.exists_rel {Y} (h : HasNearIdentification 𝓕.const.range c δ (sys (𝓕.const N) A) Y) (y : 𝒞.Good Y) :
    ∃ (N' A' : _) (S : K.Sub (Unit ⊕ Unit)), Y = sys (𝓕.const N') A' ∧ exc (𝓕.const N') A' = exc (𝓕.const N) A ∧ S.relPreimage ⊤ ≤ N ∧
      exc N (S.relPreimage ⊤) ≤ c * exc (𝓕.const N) A ∧ S.relImage ⊤ ≤ N' ∧ S.relImage ⊥ = ⊥ ∧
      exc ((𝓕.const S).relPreimage A') A ≤ δ * exc (𝓕.const N) A ∧ exc ((𝓕.const S).relImage A) A' ≤ δ * exc (𝓕.const N) A ∧
      exc (𝓕.const N') (𝓕.const (S.relImage ⊤) ⊔ A') ≤ δ * exc (𝓕.const N) A := by
  obtain ⟨N₁, A₁, D, N', A', f, eq, rfl, d, kf, l, few, gen, r, into, near⟩ := h
  obtain ⟨N', -, rfl⟩ : 𝓕.const.range N' := 𝒞.const_eq ▸ (Sys.over_sys.1 y.finite.over).1
  obtain ⟨S, -, s⟩ : 𝓕.const.range (f.graph ⊓ D.comap .fst) := Class.inf _ kf (Class.comap _ d)
  have im (X) : (𝓕.const S).relImage X = f.image (D ⊓ X) := by ext; simp [s]; aesop
  have pre (X) : (𝓕.const S).relPreimage X = D ⊓ f.preimage X := by ext; simp [s, and_comm]
  have ex (X) := excess_image_eq_excess_preimage₅ f X A'
  obtain ⟨g, rfl, rfl⟩ := sys_eq_iff.1 eq.symm
  simp only [Sys.rank_sys] at few gen r near
  have a : exc (D ⊓ f.preimage A') (perm g A) ≤ δ * exc (𝓕.const N) A := by grw [← near, dist_comm, ← excess_le_dist₂]; gcongr; simp
  have b : exc (D ⊓ perm g A) (f.preimage A') ≤ δ * exc (𝓕.const N) A := by grw [← near, ← excess_le_dist₂]; gcongr; simp
  let φ := 𝓕.const.toEmb.comp (perm g)
  have φ_eq {ι} [Finite ι] (X : K.Sub ι) : φ X = 𝓕.const (perm g X) := rfl
  refine ⟨perm g⁻¹ N', perm g⁻¹ A', perm g⁻¹ S, by simp, by simpa, φ.le_iff.1 ?_, (φ.excess_hom_eq ..).ge.trans ?_, φ.le_iff.1 ?_, φ.eq_iff.1 ?_,
    ((perm g).excess_hom_eq ..).ge.trans ?_, ((perm g).excess_hom_eq ..).ge.trans ?_, ((perm g).excess_hom_eq ..).ge.trans ?_⟩
  iterate 4 rw [φ_eq, φ_eq]; simp [im, pre, l, few, into]
  all_goals simp only [Hom.map_relImage, Hom.map_relPreimage, Hom.map_sup, SitedFieldEmbedding.map_perm, perm_perm_inv, Lax.map_top, im, pre, ex, a, b, inf_top_eq]
  have u : exc (𝓕.const N') (f.image D ⊔ A') = exc (𝓕.const N') A' - exc (f.image D) A' := by simp [exc, ← sup_assoc, into]
  have v : rk (D ⊓ f.preimage A' ⊓ perm g A) ≤ rk (D ⊓ perm g A) := by gcongr; simp
  linarith [ex D, excess_eq_rank_sub_rank_inf₂ D (perm g A), excess_eq_rank_sub_rank_inf₂ D (f.preimage A'), excess_eq_rank_sub_rank_inf₂ (D ⊓ f.preimage A') (perm g A)]

theorem exists_carries (y : 𝒞.Good (sys (𝓕.const N') A')) (into : S.relImage ⊤ ≤ N') (fn : S.relImage ⊥ = ⊥) (a : exc ((𝓕.const S).relPreimage A') A ≤ e)
    (b : exc ((𝓕.const S).relImage A) A' ≤ e) (gen : exc (𝓕.const N') (𝓕.const (S.relImage ⊤) ⊔ A') < e) (w : Λ ≲ ball 0)
    (sp : span Λ = η.old (S.relPreimage ⊤)) (s : On V S) (n : On V N') (l : Lies V Λ) (p : 0 < c) :
    ∃ Λ₀ Γ, Lies V Λ₀ ∧ Lies V Γ ∧ Λ₀ ≤ Λ ∧ gens Λ Λ₀ ≤ c ∧ Γ ≋ lat (η.old N') ∧ η.Carries S A A' Λ₀ Γ e := by
  obtain ⟨t, few⟩ := ((tendsto_gens_twist w ((sub (η.old S)).relPreimage (ball 0))).eventually_le_const (u := c) (by simpa [sp])).exists
  rw [← gens_twist (-t), twist_twist, neg_add_cancel, twist_zero, ← gens_inf] at few
  simp only [Hom.map_relPreimage, twist_sub, twist_ball] at few
  generalize eq : Λ ⊓ (sub (η.old S)).relPreimage (ball (-t + 0)) = Λ₀ at few
  have := η.old.on s; have := η.old.on n
  have l₀ : Lies V Λ₀ := by rw [← eq]; sites
  have src := eq.ge.trans inf_le_right
  have sp₀ : span ((sub (η.old S)).relImage Λ₀) = η.old (S.relImage ⊤) := by
    simpa [← eq, sp, relPreimage_top] using relImage_inf_source (η.old S) ⊤
  have bd : (sub (η.old S)).relImage Λ₀ ≤ twist (-t + 0) (lat (η.old N')) := by
    rw [twist_lat]; refine le_inf (span_le_iff.1 (by rw [sp₀]; gcongr)) ?_
    have z : (sub (η.old S)).relImage ⊥ = ⊥ := by simpa using congr(sub (η.old $fn))
    grw [src]; simpa [z] using relPreimage_image_sup (sub (η.old S)).relSymm (ball (-t + 0)) ⊥
  obtain ⟨m, m0, level⟩ := y.level
  have lev (g) (h : g ∈ G.level m) : 𝓕.act (ofG W g) A' = A' := by
    obtain ⟨π, -, e⟩ := Sys.exists_perm (𝓕.const N') A'
    simpa [e] using level g h (ofG W g) rfl
  obtain ⟨R, -, pts⟩ := η.exists_points m0
  obtain ⟨u, deep⟩ := (R.eventually_all.2 fun k _ => (((tendsto_gens_twist (lat_within_ball (η.embAt k (𝓕.const N')) 0)
    (η.modAt k ((sub (η.old S)).relImage Λ₀) ⊔ sub (η.embAt k A'))).comp (tendsto_id.const_mul_atTop (Unif.scale_pos k))).eventually_le_const (u := e) (by
      rwa [Hom.map_sup, modAt_apply, conj, IsScalingEmbedding.span_mod, IsScalingEmbedding.span_mod, sp₀, η.frob_compat_base, ← η.emb_const, ← Prime.act_const, ← embAt_apply,
        span_sub, span_lat, ← Hom.map_sup, Emb.excess_hom_eq]))).exists
  refine ⟨Λ₀, twist u (lat (η.old N')) ⊔ (sub (η.old S)).relImage Λ₀, l₀, by sites, eq.ge.trans inf_le_left, few, by within,
    (le_relPreimage_image _ src).trans (by gcongr; simp), le_sup_right, fun g => ?_, a, b⟩
  obtain ⟨k, mem, same⟩ := pts g
  grw [same _ lev, Hom.map_sup, gens_le_lack le_rfl, lack_sup_of_le le_sup_left, modAt_twist, modAt_lat, lack_eq_gens (twist _ (lat _))]
  exact deep k mem

variable {η}

theorem Carries.mul (h : η.Carries S A A' Λ₀ Γ e) (s : On V S) (a : On V A) (a' : On V A') (l : Lies V Λ₀) (c : Lies V Γ) (m : On Vᶜ M) (j : On Vᶜ J) :
    η.Carries (S ⊓ M.pow _) (A ⊔ J) (A' ⊔ J) (Λ₀ * lat (η.old M)) (Γ * lat (η.old M)) (e * exc (𝓕.const M) J) := by
  have u : η.old (S ⊓ M.pow _) = η.old S ⊓ (η.old M).pow _ := by simp
  have v : 𝓕.const (S ⊓ M.pow _) = 𝓕.const S ⊓ (𝓕.const M).pow _ := by simp
  have s' := η.old.on s; have m' := η.old.on m
  have im := relImage_mul_lat s' l m'
  have p := exc_nonneg (𝓕.const M) J
  refine ⟨?_, ?_, fun g => ?_, ?_, ?_⟩
  · rw [u, ← relImage_relSymm, ← Hom.map_relSymm, relSymm_inf_pow, relImage_mul_lat (Class.relSymm _ s') c m', Hom.map_relSymm, relImage_relSymm]
    gcongr; exact h.source
  · rw [u, im]; gcongr; exact h.target
  · grw [u, im, modAt_mul, modAt_mul, modAt_lat, Hom.map_sup (η.embAt g).toHom,
      gens_mul_lat (V := V) (by simpa) ((η.lies_modAt g).2 (by sites)) (by simpa) (by simpa) (by simpa), Emb.excess_hom_eq, h.onto]
  · grw [v, ← relImage_relSymm, relSymm_inf_pow, excess_relImage_inf_pow_eq_mul (Class.relSymm _ (𝓕.const.on s)) a' a (𝓕.const.on m) j, relImage_relSymm, h.preimage]
  · grw [v, excess_relImage_inf_pow_eq_mul (𝓕.const.on s) a a' (𝓕.const.on m) j, h.image]

open Valuation.Metric in
theorem Carries.exists_metric {X X' Y : η.Metric} (h : η.Carries S A A' Λ₀ Γ (4 * ε * X.rank)) (i : X.IsRepresentedBy₃ N A Λ) (i' : X'.IsRepresentedBy₃ N A Λ') (j : Y.IsRepresentedBy₃ N' A' Γ)
    (r : Y.rank = X.rank) (wide : ∀ g : x.unif.group, (g • X).Wide κ ε ∧ (g • X').Wide κ ε) (k : 0 < κ) (p : 0 ≤ b) (l : Λ₀ ≤ Λ) (up : Λ' ≤ Λ)
    (lo : twist b Λ ≤ Λ') (few : gens Λ (Λ₀ ⊔ E) ≤ 2 * ε * κ * X.rank)
    (deep : ∀ g, lack (η.modAt g E) (η.modAt g (twist 1 (twist b Λ)) ⊔ sub (η.embAt g A)) ≤ ε * X.rank) :
    ∃ Y' : η.Metric, base Y' = base Y ∧ ∀ g : x.unif.group, Maps (2 * ε * κ) (13 * ε) (g • X') (g • Y') ∧
      |(g • Y').weight - (g • Y).weight - ((g • X').weight - (g • X).weight)| ≤ 16 * ε * b * x.unif.scale g := by
  have w : Λ ≲ ball 0 := i.comm.1.trans (by simp)
  have r' : X'.rank = X.rank := by rw [i.rank_eq, i'.rank_eq]
  have few' := (gens_cut_le up w).trans few
  have lo₁ : twist b Λ₀ ≤ Λ₀ ⊓ (Λ' ⊔ E) := le_inf (twist_le _ p) (by grw [l, lo]; simp)
  obtain ⟨up₁, back⟩ := le_inf_iff.1 (le_refl (Λ₀ ⊓ (Λ' ⊔ E)))
  generalize Λ₀ ⊓ (Λ' ⊔ E) = Λ₁ at *
  have le : (sub (η.old S)).relImage Λ₁ ⊔ twist b Γ ≤ Γ := sup_le (by grw [up₁, h.target]) (twist_le _ p)
  obtain ⟨Y', j'⟩ := exists_of j.good (Comm.trans ⟨le.within, b, le_sup_right⟩ j.comm)
  refine ⟨Y', Subtype.ext (j'.base_eq.trans j.base_eq.symm), fun g => ?_⟩
  have s := Unif.scale_pos g
  have bd {V : η.Metric} {N A Λ} (i : V.IsRepresentedBy₃ N A Λ) : η.modAt g Λ ≲ ball 0 := ((η.modAt_within g).2 i.comm.1).trans (by simp)
  have d {Λ'} (lo : twist b Λ ≤ Λ') : lack (η.modAt g E) (twist (x.unif.scale g) (η.modAt g Λ') ⊔ sub (η.embAt g A)) ≤ ε * X.rank := by
    grw [← lo, ← deep g, η.modAt_twist g _ 1, mul_one]
  have gen {V : η.Metric} {Λ' Λ₁} (i' : V.IsRepresentedBy₃ N A Λ') (w : (g • V).Wide κ ε) (lo : twist b Λ ≤ Λ') (few : gens Λ' (Λ₁ ⊔ E) ≤ 2 * ε * κ * X.rank) :
      lack (η.modAt g Λ') (η.modAt g Λ₁ ⊔ sub (η.embAt g A)) ≤ 4 * ε * X.rank := by
    have := w.le (Y := η.conj g (Λ' ⊓ (Λ₁ ⊔ E))) (i'.smul g) (by simp)
    rw [gens_conj, gens_inf, ← modAt_apply, ← modAt_apply, ← embAt_apply, rank_smul, i'.rank_eq, ← i.rank_eq] at this
    grw [lack_le_of_deep (E := η.modAt g E) (bd i') s, d lo, ← Hom.map_sup,
      gens_anti _ (sup_le_sup_right (show η.modAt g (Λ' ⊓ (Λ₁ ⊔ E)) ≤ η.modAt g (Λ₁ ⊔ E) by gcongr; simp) _)]
    exact le_of_mul_le_mul_left (by linarith) k
  have push : Pushes (η.embAt g (𝓕.const S)) (η.embAt g A) (η.embAt g A') (η.modAt g Λ) (η.modAt g Λ') (η.modAt g Λ₀) (η.modAt g Λ₁) (η.modAt g Γ)
      (x.unif.scale g * b) (4 * ε * X.rank) := by
    refine ⟨by gcongr, by gcongr, by grw [← lo₁, modAt_twist], by grw [h.source]; simp, gen i (wide g).1 (twist_le _ p) few, gen i' (wide g).2 lo few',
      ?_, ?_, by rw [← Hom.map_relPreimage, Emb.excess_hom_eq]; exact h.preimage, by rw [← Hom.map_relImage, Emb.excess_hom_eq]; exact h.image⟩
    · have := d lo
      grw [twist_le _ s.le] at this
      grw [back, Hom.map_sup, sup_comm, lack_sup_of_le le_sup_left]
      linarith [(lack_nonneg ..).trans this]
    · rw [lack_eq_gens _ _ ((bd j).trans_le le_sup_right)]; simpa using h.onto g
  constructor
  · refine ⟨by simp [j'.rank_eq, ← j.rank_eq, r, r'], _, _, _, _, _, _, η.conj g (sub (η.old S) ⊔ E.prod ⊥), i'.smul g, j'.smul g, ?_, ?_⟩
    · grw [← Hom.map_relPreimage, gens_conj, relPreimage_sup_prod, rank_smul, r', ← few']
      exact gens_anti _ (sup_le_sup_right ((le_relPreimage_image _ (up₁.trans h.source)).trans (by gcongr; simp)) _)
    filter_upwards [Ioc_mem_nhdsGT s] with t m
    have a := (lack_twist t ..).trans_le push.pull
    have c := d lo
    grw [← m.2] at c
    rw [← modAt_apply, ← modAt_apply, ← modAt_apply, ← embAt_apply, ← embAt_apply, rank_smul, r']
    simp only [Hom.map_sup, Lax.map_prod, Lax.map_bot, relPreimage_sup_prod, Hom.map_relPreimage, Hom.map_relImage, twist_sub, modAt_sub, modAt_twist] at a ⊢
    grw [lack_sup_le]; linarith
  have near := push.len_near (by positivity) (by grw [← lo, modAt_twist]) (bd i) (bd j)
  have v {Y Y' : η.L.Mod Unit} (l : Y' ≤ Y) (A) : ValuedField.vol (η.modAt g Y ⊔ sub A) (η.modAt g Y' ⊔ sub A) = len (η.modAt g Y) (η.modAt g Y' ⊔ sub A) := by
    rw [vol_of_ge (by gcongr), len_sup_of_le le_sup_right]
  rw [(j.smul g).weight_sub (j'.smul g), (i.smul g).weight_sub (i'.smul g)]
  simp only [← modAt_apply, ← embAt_apply]
  rw [v le, v up, rank_smul, rank_smul, r, ← sub_div, abs_div, abs_of_pos X.rank_pos, div_le_iff₀ X.rank_pos]
  simp only [Hom.map_sup, Hom.map_relImage, modAt_sub, modAt_twist]
  linarith

end
end SteinbergRankThree.Frobenius.Valuation
