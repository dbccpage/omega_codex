import Gln.GaussianModel.SteinbergRankThree.Frobenius.Lattices.GaussPoints
import Gln.GaussianModel.SteinbergRankThree.Frobenius.Lattices.LangtonPetridis

namespace SteinbergRankThree.Frobenius.Valuation
open GaussianFoundations GaussianFoundations.Galois Lin.Sub Maass Filter Topology RankTwoForms RankTwoForms.ValuedField
noncomputable section

variable [Datum] {Z : Flow} {K : Lin} [Tensor K] [Complete K] {W : Weil Z} {σ : Action Z K} {𝓕 : Functions W σ} {𝒞 : 𝓕.Classes} {x : Prime W}
  (η : Valuation 𝒞 x)

theorem exists_relations {S : Set Site} {N A} {c δ : ℝ} (n : On S N) (a : On S A) (c0 : 0 < c) (d : 0 < δ) (p : 0 < exc (𝓕.const N) A)
    (h : (sys (𝓕.const N) A).hull 𝓕.const.range (c / δ) < c) :
    ∃ R, On S R ∧ exc N R ≤ c * exc (𝓕.const N) A ∧ exc (𝓕.const R) A ≤ δ * exc (𝓕.const N) A := by
  have l := div_pos c0 d
  have m := Maass.isMinimiser (𝓕.const.range_self N) l.le A
  have o := Maass.on_minimiser (k := 𝓕.const.range) l.le (𝓕.const.on n) a
  obtain ⟨R, -, e⟩ := m.mem
  rw [← e] at m o
  rw [Sys.hull_sys, div_lt_iff₀ p] at h
  exact ⟨R, by simpa using o, by simpa using m.corank_le_unnormalisedHull.trans h.le,
    le_of_mul_le_mul_left ((m.mul_share_le.trans h.le).trans_eq (by field_simp)) l⟩

structure Stable (A : 𝓕.Fn.Sub Unit) (F B : η.L.Mod Unit) (b κ e : ℝ) : Prop where
  deep (g) : gens (η.modAt g F) (η.modAt g (twist b B) ⊔ sub (η.embAt g A)) ≤ e
  gens_le (g Y) : κ * gens (η.modAt g B) (η.modAt g (Y ⊔ F) ⊔ sub (η.embAt g A)) ≤ gens B Y

variable {η} in
theorem Stable.wide {P : η.Metric} {N A F B} {b κ ε : ℝ} (s : η.Stable A F B b κ (ε * P.rank)) (h : P.IsRepresentedBy₃ N A B) (l : F ≤ B) (b0 : 0 < b) (p : 0 ≤ κ)
    (g : x.unif.group) : (g • P).Wide κ ε := ⟨_, _, _, h.smul g, fun Y _ => by
  obtain ⟨Y, rfl⟩ : ∃ V, η.conj g V = Y := ⟨η.conj g⁻¹ Y, by simp [← conj_mul]⟩
  have w : η.modAt g B ≲ ball 0 := ((η.modAt_within g).2 h.comm.1).trans (by simp)
  have l : η.modAt g F ≤ η.modAt g B := by gcongr
  have k : gens (η.modAt g B) (η.modAt g Y ⊔ sub (η.embAt g A)) ≤ gens (η.modAt g B) (η.modAt g (Y ⊔ F) ⊔ sub (η.embAt g A)) + ε * P.rank := by
    grw [← s.deep g]
    rw [← gens_sup_twist _ _ (mul_pos (Unif.scale_pos g) b0), ← modAt_twist, ← lack_eq_gens _ _ (w.trans_le le_sup_right),
      ← lack_eq_gens _ _ (w.trans_le le_sup_right), ← lack_eq_gens _ _ ((l.trans_within w).trans_le le_sup_right)]
    refine (lack_triangle ..).trans (add_le_add le_rfl (le_trans (lack_mono ?_ (by order)) (lack_sup_right _ _ (η.modAt g Y ⊔ sub (η.embAt g A)))))
    rw [Hom.map_sup]; order
  rw [← modAt_apply, ← modAt_apply, ← embAt_apply, gens_conj, Metric.rank_smul]
  linarith [s.gens_le g Y, mul_le_mul_of_nonneg_left k p]⟩

theorem exists_stable {ι : Type} [Fintype ι] {n : ℕ} (n0 : n ≠ 0) : ∃ θ > 0, ∀ {S T : Set Site} {N A} (M R : ι → K.Sub Unit) (w : ι → ℝ) {κ ε : ℝ} (b : ℝ),
    S.Countable → T.Countable → Disjoint S T → On S N → On S A → (∀ i, On T (M i)) → (∀ i, On (S ∪ T) (R i)) → 𝒞.Good (sys (𝓕.const N) A) →
    𝓕.AtLevel n (sys (𝓕.const N) A) → 0 < κ → 0 ≤ ε → (∀ i, 0 ≤ w i) → (1 - ε) * κ < (sys (𝓕.const N) A).hull 𝓕.const.range κ →
    ∑ i, w i * exc (N ⊓ M i) (R i) ≤ ε * κ * exc (𝓕.const N) A →
    ∃ t, let F := twist t (lat (η.old N)); ∃ B ∈ Set.Icc F (lat (η.old N)), Lies S B ∧ η.Stable A F B b (θ * κ) (8 * ε * exc (𝓕.const N) A) ∧ ∀ i Y, Lies Tᶜ Y →
      w i * gens (B ⊓ sub (η.old (M i))) (Y ⊓ sub (η.old (M i)) ⊔ (F ⊓ sub (η.old (M i)) ⊔ sub (η.old (R i)))) ≤ gens B Y := by
  obtain ⟨Pts, mem, pts⟩ := η.exists_points n0
  obtain ⟨θ, θ0, few⟩ := exists_pos_mul_lt one_half_pos (Pts.card : ℝ)
  refine ⟨θ, θ0, fun {S T N A} M R w κ ε b cS cT d oN oA oM oR good level p p' w0 hull small => ?_⟩
  have r0 : 0 < exc (𝓕.const N) A := by simpa using good.finite.over.pos
  rw [Sys.hull_sys, lt_div_iff₀ r0] at hull
  have const {k} (h : k ∈ x.unif.K) : 𝓕.act (x.pair k)⁻¹ (𝓕.const N) = 𝓕.const N := by simp [Prime.act_const, Prime.order_of_mem h, Action.one_apply]
  have rank (k : Pts) : exc (η.incl (η.old N)) (η.embAt k A) = exc (𝓕.const N) A := by
    rw [← Emb.excess_hom_eq (η.embAt k).toEmb, embAt_apply η _ (𝓕.const N), const (mem _ k.2), η.emb_const]
  have fix (u) (m : u ∈ G.level n) : 𝓕.act (ofG W u) A = A := by
    obtain ⟨π, -, e⟩ := Sys.exists_perm (𝓕.const N) A
    simpa [e] using level u m (ofG W u) rfl
  have late (k : Pts) := η.hull (N := N) (A := 𝓕.act (x.pair k)⁻¹ A) (by rw [← const (mem _ k.2), ← push_sys]; exact good.move _) p.le <|
    hull.trans_le <| le_rawHull fun _ ⟨Y, _, e⟩ => (rawHull_le p.le (𝓕.const.range_self Y)).trans_eq <| by
      rw [← e, ← Emb.excess_hom_eq (𝓕.act (x.pair k)⁻¹).toEmb _ A, Prime.act_const]; simp [Prime.order_of_mem (mem _ k.2), Action.one_apply]
  obtain ⟨t, late, t0, tb⟩ := ((eventually_all.2 late).and ((eventually_gt_atTop 0).and (eventually_ge_atTop (2 * b)))).exists
  obtain ⟨B, icc, oB, cost, min⟩ := Langton.exists_stable η.scales (α := Pts ⊕ ι) (Sum.elim (fun _ => θ * κ) w) (Sum.elim ⊤ fun i => η.incl (η.old (M i)))
    (Sum.elim (η.embAt · A) fun i => η.incl (η.old (R i))) cS cT d (η.old.on oN) t0.le (by simp [(mul_pos θ0 p).le, w0]) (by simp [oM]) (by simp [oR, On.inl oA])
  have short : len (lat (η.old N)) B ≤ 3 * (t * ε * κ * exc (𝓕.const N) A) := by
    have sum := mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k (_ : k ∈ Finset.univ) => late k B icc) θ0.le
    simp only [Fintype.sum_sum_type, ← add_assoc] at cost
    replace cost := (le_add_of_nonneg_right (Finset.sum_nonneg fun i _ => mul_nonneg (w0 i) (len_nonneg ..))).trans cost
    simp only [Sum.elim_inl, Sum.elim_inr, Pi.top_apply, sub_eq_top.2 rfl, inf_top_eq, rank, ← Hom.map_inf, Emb.excess_hom_eq, IsScalingEmbedding.mod_twist, IsScalingEmbedding.mod_lat,
      div_one, ← embAt_apply, Finset.sum_add_distrib, Finset.sum_const, ← Finset.mul_sum, Finset.card_univ, Fintype.card_coe, nsmul_eq_mul] at cost sum
    linarith [mul_le_mul_of_nonneg_left small t0.le,
      mul_le_mul_of_nonneg_right few.le (add_nonneg (len_nonneg (lat (η.old N)) B) (show 0 ≤ t * ε * κ * exc (𝓕.const N) A by positivity))]
  have at_eq (k : Pts) (Y : η.L.Mod Unit) : η.modAt k Y = η.scales.mod Y := by rw [modAt_apply, η.conj_of_mem (mem _ k.2)]
  refine ⟨t, B, icc, oB, ⟨fun g => ?_, fun g Y => ?_⟩, fun i Y y => ?_⟩
  · obtain ⟨k, m, e⟩ := pts g
    rw [e A fix, at_eq ⟨k, m⟩, at_eq ⟨k, m⟩]
    have deep := Langton.floor_deep (B := η.scales.mod B) (N := η.incl (η.old N)) (s := b)
      ⟨by simpa [-IsScalingEmbedding.mod_le_iff] using η.scales.mod_le_iff.2 icc.1, by simpa [-IsScalingEmbedding.mod_le_iff] using η.scales.mod_le_iff.2 icc.2⟩ t0.le
      (by linarith) (η.embAt k A)
    rw [rank ⟨k, m⟩] at deep
    have late := late ⟨k, m⟩ B icc
    simp only [IsScalingEmbedding.mod_twist, IsScalingEmbedding.mod_lat, div_one, ← embAt_apply] at late ⊢
    have half := mul_le_mul_of_nonneg_right (show t / 2 ≤ t - b by linarith)
      (gens_nonneg (twist t (lat (η.incl (η.old N)))) (twist b (η.scales.mod B) ⊔ sub (η.embAt k A)))
    refine le_of_mul_le_mul_left ?_ (mul_pos p t0)
    linarith [mul_le_mul_of_nonneg_left deep p.le, mul_le_mul_of_nonneg_left half p.le]
  · obtain ⟨k, m, e⟩ := pts g
    rw [e A fix, at_eq ⟨k, m⟩, at_eq ⟨k, m⟩]
    obtain ⟨U, cU, y⟩ := exists_lies Y
    obtain ⟨u, s, off⟩ := exists_perm_disjoint cS cU cT d.symm
    have := min (.inl ⟨k, m⟩) (move u Y) (Lies.compl (Lies.image y u) off)
    rw [← gens_move u B, ← gens_move u (η.scales.mod B)]
    simpa [Lies.fixed oB s, Lies.fixed (η.scales.lies_mod.2 oB) s, On.fixed (η.incl.on (η.old.on oN)) s, On.fixed ((η.embAt k).on oA) s, sup_assoc] using this
  · rw [← η.scales.gens_mod (B ⊓ _)]; simpa using min (.inr i) Y y

theorem lack_deep {S T : Set Site} {N N' M R : K.Sub Unit} {A A' J : 𝓕.Fn.Sub Unit} {B : η.L.Mod Unit} (d : Disjoint S T) (n : On S N) (b : Lies S B) (a : On S A)
    (m : On T M) (j : On T J) (r : On (S ∪ T) R) (n' : On (S ∪ T)ᶜ N') (a' : On (S ∪ T)ᶜ A') (t g) :
    lack (η.modAt g ((twist t (lat (η.old N)) ⊓ sub (η.old M) ⊔ sub (η.old R)) ⊓ sub (η.old N')))
      (η.modAt g (B ⊓ sub (η.old (N' ⊓ M))) ⊔ sub (η.embAt g (A ⊔ (A' ⊔ J)))) ≤ exc (𝓕.const N') A' *
        (exc (𝓕.const M) J * gens (η.modAt g (twist t (lat (η.old N)))) (η.modAt g B ⊔ sub (η.embAt g A)) + exc (𝓕.const R) (A ⊔ J)) := by
  have o {S} {X : 𝓕.Fn.Sub Unit} : On S X → On S (η.embAt g X) := (η.embAt g).on
  have := Langton.lack_deep (F := η.modAt g (twist t (lat (η.old N)))) d (by simpa) (by simp) ((η.lies_modAt g).2 b) (o a) (o (𝓕.const.on m)) (o j)
    (o (𝓕.const.on r)) (o (𝓕.const.on n')) (o a')
  rw [← Emb.excess_hom_eq (η.embAt g).toEmb _ A', ← Emb.excess_hom_eq (η.embAt g).toEmb _ J, ← Emb.excess_hom_eq (η.embAt g).toEmb _ (A ⊔ J)]
  simpa only [Hom.map_inf, Hom.map_sup, modAt_sub] using this

theorem excess_const_inf_sup_eq_mul {S T : Set Site} {N N' : K.Sub Unit} {A A' : 𝓕.Fn.Sub Unit} (d : Disjoint S T) (n : On S N) (a : On S A) (n' : On T N') (a' : On T A') :
    exc (𝓕.const (N ⊓ N')) (A ⊔ A') = exc (𝓕.const N) A * exc (𝓕.const N') A' := by
  rw [Hom.map_inf, Maass.excess_inf_sup_of_on_compl₂ (𝓕.const.on n) a (On.compl (𝓕.const.on n') d) (On.compl a' d)]

theorem exists_lattice {ι : Type} [Finite ι] {n : ℕ} (n0 : n ≠ 0) : ∃ θ > (0 : ℝ), ∀ C > (0 : ℝ), ∀ ε > (0 : ℝ), ∃ δ ∈ Set.Ioc 0 ε,
    ∀ (S T : Set Site) (N A) (M J : ι → _) (κ b : ℝ), S.Countable → T.Countable → Disjoint S T → On S N → On S A → (∀ i, On T (M i)) → (∀ i, On T (J i)) →
      𝒞.Good (sys (𝓕.const N) A) → 𝓕.AtLevel n (sys (𝓕.const N) A) → (∀ i, 0 < exc (𝓕.const (M i)) (J i)) → 0 < κ →
      (1 - δ) * κ < (sys (𝓕.const N) A).hull 𝓕.const.range κ →
      (∀ i, (sys (𝓕.const N) A * sys (𝓕.const (M i)) (J i)).hull 𝓕.const.range (C * κ / δ) < C * κ) →
      ∃ (B : _) (P : η.Metric), Lies S B ∧ P.IsRepresentedBy₃ N A B ∧ (∀ g : x.unif.group, (g • P).Wide (θ * κ) ε) ∧
        ∀ i N' A' D, On (S ∪ T)ᶜ N' → On (S ∪ T)ᶜ A' → On Tᶜ D → D ≤ N ⊓ N' → exc (N ⊓ N') D ≤ δ * κ * exc (𝓕.const (N ⊓ N')) (A ⊔ A') →
          let Λ := B ⊓ sub (η.old (N' ⊓ M i))
          let r := exc (𝓕.const (N ⊓ (N' ⊓ M i))) (A ⊔ (A' ⊔ J i))
          ∃ E, gens Λ (Λ ⊓ sub (η.old D) ⊔ E) ≤ ε * (θ * κ) * r ∧
            ∀ g, lack (η.modAt g E) (η.modAt g (twist b Λ) ⊔ sub (η.embAt g (A ⊔ (A' ⊔ J i)))) ≤ ε * r := by
  have := Fintype.ofFinite ι
  obtain ⟨θ, θ0, stable⟩ := η.exists_stable (ι := ι) n0
  refine ⟨θ, θ0, fun C c ε e => ?_⟩
  obtain ⟨ν, v, small⟩ := exists_pos_mul_lt (show 0 < ε / 16 by positivity) (Fintype.card ι * C)
  obtain ⟨δ, d0, d1, d2⟩ : ∃ δ, 0 < δ ∧ δ ≤ ε / 16 ∧ δ ≤ ε * ν * θ := ⟨_, by positivity, min_le_left .., min_le_right ..⟩
  refine ⟨δ, ⟨d0, by linarith⟩, fun S T N A M J κ b cS cT d oN oA oM oJ good level rM p hull rel => ?_⟩
  have r0 : 0 < exc (𝓕.const N) A := by simpa using good.finite.over.pos
  have cN := 𝓕.const.on oN; have cM (i) := 𝓕.const.on (oM i)
  have rank (i) := excess_const_inf_sup_eq_mul d oN oA (oM i) (oJ i)
  choose R oR corank share using fun i => exists_relations (Class.inf _ (On.inl oN) (On.inr (oM i))) (Class.sup _ (On.inl oA) (On.inr (oJ i))) (mul_pos c p) d0
    (rank i ▸ mul_pos r0 (rM i)) (by rw [Hom.map_inf, ← sys_mul_of_disjoint d cN oA (cM i) (oJ i)]; exact rel i)
  obtain ⟨t, B, icc, oB, st, min⟩ := stable M R (fun i => ν / exc (𝓕.const (M i)) (J i)) (ε := ε / 16) (max b 1) cS cT d oN oA oM oR good level p
    (by positivity) (fun i => (div_pos v (rM i)).le) (hull.trans_le' (by gcongr)) <| by
      grw [← small, Finset.sum_le_card_nsmul _ _ (ν * C * κ * exc (𝓕.const N) A) fun i _ => by have := rM i; grw [corank, rank]; exact le_of_eq (by field_simp)]
      exact le_of_eq (by simp; ring)
  obtain ⟨P, is⟩ := Metric.exists_of (Λ := B) good ⟨icc.2.within, t, icc.1⟩
  refine ⟨B, P, oB, is, Stable.wide ⟨fun g => (st.deep g).trans (by rw [is.rank_eq]; gcongr; linarith), st.gens_le⟩ is icc.1
    (by positivity) (by positivity), fun i N' A' D oN' oA' oD le cor => ?_⟩
  have := rM i
  have ⟨dS, dT⟩ := Set.disjoint_union_left.1 (disjoint_compl_right (a := S ∪ T))
  rw [excess_const_inf_sup_eq_mul dS oN oA oN' oA'] at cor
  rw [excess_const_inf_sup_eq_mul (dS.union_right d) oN oA (Class.inf _ (On.inl oN') (On.inr (oM i))) (Class.sup _ (On.inl oA') (On.inr (oJ i))),
    excess_const_inf_sup_eq_mul dT.symm oN' oA' (oM i) (oJ i)]
  refine ⟨(twist t (lat (η.old N)) ⊓ sub (η.old (M i)) ⊔ sub (η.old (R i))) ⊓ sub (η.old N'), le_of_mul_le_mul_left ?_ (div_pos v this), fun g => ?_⟩
  · rw [Hom.map_inf]
    refine (Langton.gens_spectator (cS.union cT) d oB icc.2 (η.old.on (oM i)) 
      (Class.sup _ (Class.inf _ (Lies.inl (Lies.twist (lies_lat.2 (η.old.on oN)) t)) (Lies.inr (lies_sub.2 (η.old.on (oM i))))) (lies_sub.2 (η.old.on (oR i))))
      (div_pos v this).le (min i)
      (η.old.on oN') (η.old.on oD) (by gcongr; exact le.trans inf_le_right)).trans ?_
    rw [← Hom.map_inf, Emb.excess_hom_eq]
    have := exc_nonneg (𝓕.const N') A'
    grw [cor, d2]; exact le_of_eq (by field_simp)
  · have deep := (gens_anti _ (sup_le_sup_right ((η.modAt g).mono (antitone_twist B (le_max_left b 1))) _)).trans (st.deep g)
    rw [Hom.map_inf (twist b), twist_sub]
    refine (η.lack_deep d oN (Lies.twist oB b) oA (oM i) (oJ i) (oR i) oN' oA' t g).trans ?_
    have := exc_nonneg (𝓕.const N') A'
    grw [deep, share, rank, show δ ≤ ε / 2 by linarith]; exact le_of_eq (by ring)

end
end SteinbergRankThree.Frobenius.Valuation
