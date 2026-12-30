import Gln.GaussianModel.RankTwo.Heights.Sections.CongruenceSolutions
import Gln.GaussianModel.RankTwo.Heights.Sections.IntermediateBase
import Gln.GaussianModel.RankTwo.GenericSurface.Bases.GroundFieldChange
import Gln.GaussianModel.RankTwo.BaseChange.Functoriality

namespace RankTwoForms.Heights
open GaussianFoundations GaussianFoundations.Galois Maass Lin.Sub Sections

variable {Ω E : Lin} [Tensor Ω] [Complete Ω] [Tensor E] [Complete E] [IsRich E] {S : GenericSurface Ω} {j : SitedFieldEmbedding S.const.lin E} {𝓛 : Legs S j} {C : ℝ}

theorem Sections.exists_hasSize_weight (𝒮 : Sizes S j) : ∃ K > 0, ∀ i s, 𝒮.HasSize i (K * Member.weight s) (prod S j s) := by
  obtain ⟨K, h⟩ := 𝒮.member_weight
  refine ⟨2 * max K 1, by positivity, fun i s => ?_⟩
  rw [Member.weight, ← Multiset.sum_map_mul_left]
  refine .multiset fun m _ => .of_sized ((h i m).mono ?_) (by rw [(fn S j).rk_eq, S.rk_member]; norm_num)
  rw [(fn S j).rk_eq, S.rk_member]
  have := m.size_pos; have := Lattices.size_pos m.g
  linear_combination m.size * Lattices.size m.g * le_max_left K 1

theorem Sections.almost_of_scalar {k : SubField Ω} {N B Γ Z Z' : Ω.Sub Unit} {U T : Set Site} {ν c : ℝ} (r : k.Rich) (p : 0 ≤ ν) (n : k N) (g : k Γ) (z : k Z)
    (z' : k Z') (l : Γ ≤ N) (h : exc N (Γ ⊔ Z) + ν * exc Γ (B ⊔ Z) ≤ (1 - rk Z) * (rawHull k ν N B + c * ν * exc N B))
    (o : On U N ∧ On U B ∧ On (U ∪ T) Γ ∧ On T Z ∧ On (U ∪ T)ᶜ Z') (d : Disjoint U T) :
    Almost k ν (c * ν * exc N (B ⊔ (Z ⊔ Z'))) N (B ⊔ (Z ⊔ Z')) (Γ ⊔ (Z ⊔ Z') ⊓ N) := by
  obtain ⟨oN, oB, _, _, _⟩ := o
  refine ⟨p, n, by in_class, by simpa, ?_⟩
  have e {X Y : Ω.Sub Unit} (x : Indep X Z') (y : Indep Y Z') : exc X (Y ⊔ Z') = exc X Y * (1 - rk Z') :=
    .trans (by simp only [exc, pow_unit]; congr 2; ac_rfl) (excess_sup_pow₂ x y)
  have a := unnormalisedHull_inf_sup_const r p n k.top (Class.sup _ z z') oN oB (by simp) (by sites)
  have b := excess_inf_sup_of_on_compl₂ (N' := ⊤) (A' := Z ⊔ Z') oN oB (by simp) (by sites)
  rw [inf_top_eq, show exc ⊤ (Z ⊔ Z') = (1 - rk Z) * (1 - rk Z') by simp [exc, Indep.rk_sup (R := Z) (Q := Z') (by sites)]] at a b
  rw [a, b, show exc (Γ ⊔ (Z ⊔ Z') ⊓ N) (B ⊔ (Z ⊔ Z')) = exc Γ (B ⊔ (Z ⊔ Z')) by
    rw [exc, sup_assoc, sup_of_le_right (a := _ ⊓ N) (inf_le_left.trans le_sup_right), ← exc], ← sup_inf_assoc_of_le _ l, excess_eq_rank_sub_rank_inf₂ N, inf_comm _ N, ← inf_assoc, inf_idem, ← excess_eq_rank_sub_rank_inf₂,
    ← sup_assoc, ← sup_assoc, e (by sites) (by sites), e (by sites) (by sites)]
  linear_combination mul_le_mul_of_nonneg_right h (sub_nonneg.2 (rk_le_one Z'))

theorem Legs.Sections.hasBases (h : 𝓛.Sections C) : 𝓛.HasBases := fun z z0 ε e0 => by
  obtain ⟨A, eA⟩ : ∃ A : Bases.Spanning (surface S j).height S.entropy.choose, A.prod = prod S j := by
    obtain ⟨e, h⟩ := S.surf.isChange j
    have h (X : Ω.Sub Unit) : (e.comp S.toSurf).toPartialFieldEmb X = fn S j X := by rw [Change.comp_apply _ _ (by trivial), h]; rfl
    exact ⟨(e.comp S.toSurf).spanning, funext fun s => by simp only [Bases.Spanning.prod, Bases.product, Change.spanning, Heights.prod, h]⟩
  obtain ⟨K, k0, size⟩ := exists_hasSize_weight 𝓛.toSizes
  obtain ⟨c, c0, H⟩ := exists_isBaseAt_almost_minimisers A (ε := min 1 (ε / 4)) (by positivity) (by simp)
  obtain ⟨η, η0, η1, ηc⟩ : ∃ η > 0, η ≤ 1 ∧ η ≤ c / 7 := ⟨min 1 (c / 7), by positivity, by simp⟩
  obtain ⟨r, r0, hr⟩ := Degree.exists_small (b := 1) (fun r => max r ((K * r + 18 * C ^ 2 * (K * r) / η ^ 3) / c + K * r)) (by simp)
  rw [max_lt_iff] at hr
  refine ⟨c * (r * z), by positivity, ⟨fun e => ?_⟩⟩
  obtain ⟨t, no⟩ := (Sizes.eventually_iff_isBaseAt_hasSize _).1 (Filter.eventually_false_iff_eq_bot.2 e)
  obtain ⟨s, s', ν, ν', w, w', p, p', H⟩ := H (r * z) (by positivity) t
  replace size {s} (w : Member.weight s ≤ r * z) (i) := (size i s).mono (mul_le_mul_of_nonneg_left w k0.le)
  obtain ⟨N, B, U, cU, -, oN, oB, eq⟩ := (size w 0).exists_off Set.countable_empty
  have x (i) := Sizes.hasSize_sys.1 (eq ▸ size w i)
  obtain ⟨n, -, ρ, -⟩ := x 0
  obtain ⟨T, Z, Γ, d, y, g, l, o, a⟩ := h.exists_near_minimiser n (fun i => (x i).2.2.2) ρ oN oB le_rfl cU (by positivity) p η0 η1
  obtain ⟨T', Z', Γ', d', y', g', l', o', a'⟩ := h.exists_near_minimiser n (fun i => (x i).2.2.2) ρ oN oB Set.subset_union_left (cU.union y.countable)
    (by positivity) p' η0 η1
  have oZ := y.on_sites; have oZ' := y'.on_sites; have y0 := y.pos; have y0' := y'.pos
  grw [pow_unit, pow_unit, ηc, mul_div_cancel₀ _ (by simp), ← (Fun.const E).excess_hom_eq, ← (Fun.const E).rk_eq, Hom.map_sup] at a a'
  have k (X : E.Sub Unit) := const_mem S j X
  replace a := almost_of_scalar A.rich p.le (k _) (k _) (k _) (k Z') ((Fun.const E).mono l) a (by simp [oN, oB, o, oZ]; sites) d
  replace a' := almost_of_scalar (U := U) (T := T') A.rich p'.le (k _) (k _) (k _) (k Z) ((Fun.const E).mono l') a' (by simp [oN, oB, o', oZ']; sites) (by sites)
  rw [sup_comm (Fun.const E Z')] at a'
  rw [← Hom.map_sup] at a a'
  have Y := y.sup y' (by sites)
  have m : prod S j s * sys ⊤ (Fun.const E (Z ⊔ Z')) = sys (Fun.const E N) (B ⊔ Fun.const E (Z ⊔ Z')) := by
    rw [← eq, sys_mul (by simpa) oB (by simp) (by rw [SitedFieldEmbedding.on_iff]; sites), inf_top_eq]
  generalize Z ⊔ Z' = W at *
  obtain ⟨big, κ, b⟩ := H (Sys.over_sys.2 ⟨Class.top _, k W, (Sys.over_sys.1 (Y.hasSize 0).1).2.2⟩) (eA ▸ m) a a' (k Γ) (by ac_rfl)
  refine no _ κ (b.mono le_rfl le_rfl (mul_le_of_le_one_left z0.le hr.1.le) (by linarith [min_le_right 1 (ε / 4)])) fun i => ?_
  obtain ⟨-, f, ρ, x⟩ := Sizes.hasSize_sys.1 (m ▸ (size w i).mul (Y.hasSize i))
  rw [show B ⊔ Fun.const E W ⊔ (Fun.const E Γ' ⊔ Fun.const E W ⊓ Fun.const E N) = B ⊔ Fun.const E W ⊔ Fun.const E Γ' by order] at big ⊢
  replace x := (x.sup_neutral g').neutral_inf g
  rw [inf_sup_assoc_of_le _ ((Fun.const E).mono l'), ← inf_assoc, inf_of_le_left ((Fun.const E).mono l)] at x
  refine ((Sizes.hasSize_sys (H := (K * r + 18 * C ^ 2 * (K * r) / η ^ 3) / c * z).2 ⟨g, Class.sup _ f (const_mem_field ..), (mul_pos c0 ρ).trans_le big, x.mono ?_⟩).mul (eA ▸ size w' i)).mono ?_
  · grw [← big]; exact le_of_eq (by field)
  · linear_combination z * hr.2.le

end RankTwoForms.Heights
