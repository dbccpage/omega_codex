import Gln.GaussianModel.RankTwo.Heights.TaylorLayers.TaylorSeriesModule
import Gln.GaussianModel.RankTwo.Square.Reciprocity.FrobeniusCongruence

noncomputable section
namespace RankTwoForms.Heights.Thick
open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Integers Lin.Sub Filter Topology Square Real Maass Finset
variable {L : Lin} [World L] [Sheaves L] [Places L] {ι β : Type} [Finite ι] {Θ : Integers.Theta L} {Q : Square Θ} {F G : Q.Factor} {P : SubField L}
  {χ : Posn → ℝ} {φ : β → Posn → ℝ} {s : Finset β} {δ δ' ε η θ ℓ ℓ' r M : ℝ} {ξ : Posn} {U V : L.Sub ι} {A : Posn → L.Sub ι}

theorem Fills.copy (u : Fills F P M r ε U A) (g) : Fills (F.copy g) P M r ε (perm g U) fun t => perm g (A t) :=
  ⟨u.field, u.pos, u.wide, P.perm_mem g u.mem, fun t => by simpa [Set.image_compl_eq g.bijective] using On.image (u.off t) g, u.follows.copy g,
    by simpa using u.rank, fun c p m => by simpa only [Factor.copy_K, Factor.copy_width, ← Lax.map_pow, ← Hom.map_inf, Emb.excess_hom_eq] using u.layers c p m⟩

theorem sum_cells_le [Fintype β] {a : β → Posn} (t : Tiling ℓ ℓ' a) (p : 0 ≤ δ) : ∑ k, strip (ξ + a k) ℓ' δ ≤ strip ξ ℓ δ := fun σ => by
  simp only [Finset.sum_apply, strip, ← indicator_biUnion_apply _ _ ((t.disjoint ξ).set_pairwise _)]
  exact Set.indicator_le_indicator_of_subset (Set.iUnion₂_subset fun k _ => t.subset ξ k) (fun _ => p) σ

variable [Q.Crossings]

theorem Fills.probe (u : Fills F P M r ε U A) (m : 0 < M) (t : 0 < θ) (R) : ∀ᶠ ℓ in 𝓝[>] 0, ∀ᶠ h in 𝓝[>] 0, ∀ σ : Posn, σ.1 ≤ R → ∀ᶠ x in Q.hugeFor P, ∀ Z, On F.sitesᶜ Z →
    ℓ * h * (Q.reductionRankModulo x θ (A (σ + x.1.frob)) Z - 4 * ε) ≤ F.width * Q.reductionRankModulo x θ U (Z ⊔ (F.K (strip (σ + x.1.frob) ℓ h)).pow ι) := by
  have e := u.pos; have w := F.width_pos; have p := div_pos t (exp_pos R)
  obtain ⟨η, pos, half, small⟩ := ((eventually_le_nhds one_half_pos).and (eventually_le_nhds (by positivity : 0 < ε / (4 * Nat.card ι + 1)))).exists_gt
  filter_upwards [(u.follows.traces u.off).curry, Factor.eventually_scales (F := F) pos half p, Ioc_mem_nhdsGT (div_pos m (mul_pos two_pos p))] with ℓ j s ⟨l, b⟩
  rw [le_div_iff₀ (by positivity)] at b small
  filter_upwards [j, s] with h j s σ le
  have wide := u.wide; have lp := mul_pos l p
  replace s := s 0 .zero (by rw [mass_zero]; linarith)
  have lh := mul_pos l s.pos; have ph := s.pos
  filter_upwards [(Q.tendsto_leg σ).eventually (j 0 .zero).near, Q.eventually_unit, (Factor.tendsto_layerLoss (F := F) (χ := 0) (ψ := strip σ ℓ (θ / exp R))
    (N := ⌈θ / exp R / (η * h)⌉₊) u.field u.mem (by positivity : 0 < h * exp σ.1 / 2)).eventually_le_const e,
    (Q.tendsto_leg σ).eventually u.rank] with x j unit loss rank Z z
  have near : min σ.1 (σ + x.1.frob).1 = σ.1 := by simpa using log_natCast_nonneg _
  have far := s.far_image (ξ := σ) (t := σ + x.1.frob) (U := U) (τ := h * exp σ.1 / 2) unit (by simp) one_ne_zero (by rw [near]; linarith) (by simp)
  have full : r ≤ F.jetsOver 0 (strip σ ℓ (θ / exp R)) U ⊥ := by
    rw [Factor.jetsOver, le_div_iff₀ (by rwa [mass_strip l.le])]
    simpa using u.layers .zero (profile_strip (ξ := σ) (ℓ := ℓ) p.le) (by rw [mass_zero, mass_strip l.le]; linarith)
  grw [← full, loss, Q.reductionRankModulo_mono_depth _ _ (show θ / exp R * exp _ ≤ θ by grw [near, le, div_mul_cancel₀ _ (exp_ne_zero R)])] at far
  simp only [Factor.jetsOver, zero_add, Factor.K_zero, Lin.Sub.pow_top, inf_top_eq, mass_strip l.le] at j far
  have a := u.off (σ + x.1.frob)
  generalize σ + x.1.frob = t at *
  have cork := F.corank_kernel_eq_mass_div_width (profile_strip (ξ := t) (ℓ := ℓ) ph.le) (by simpa using s.mass_add_mass_strip_le_width)
  have := Q.reductionRankModulo_four x θ (A t ⊔ (F.K (strip t ℓ h)).pow ι) (Z ⊔ (F.K (strip t ℓ h)).pow ι) U ((F.K (strip t ℓ h)).pow ι)
  grw [Q.reductionRankModulo_sup_pow x θ a z (F.on_K _), Q.reductionRankModulo_of_le x θ (le_sup_right (a := Z)), Q.reductionRankModulo_le_excess x θ U (A t ⊔ _), Q.reductionRankModulo_le_excess x θ (A t ⊔ _),
    excess_sup_le₂, excess_self₃, exc_pow_eq_rk_mul_one_sub (F.indep_K a _)] at this
  rw [mass_strip l.le, eq_div_iff w.ne'] at cork
  rw [div_le_iff₀ lh] at j
  replace far : rk (A t) - 3 * ε ≤ F.width * Q.reductionRankModulo x θ U ((F.K (strip t ℓ h)).pow ι) / (ℓ * h) := by linear_combination far + rank + small + pos.le
  rw [le_div_iff₀ lh] at far
  rw [← cork] at far j ⊢
  linear_combination F.width * this + far + j

variable [Q.Taylor]

theorem eventually_sum_le_reductionRankModulo (d : Disjoint F.sites G.sites) (t : 0 < θ) (p : ∀ b, Profile (φ b)) (m : ∑ b ∈ s, mass (φ b) < min F.width G.width) (e : 0 < η) :
    ∀ᶠ α in diagonals Q, ∀ᶠ x in Q.hugeFor Θ.field, ∀ V Z : L.Sub ι, On F.sitesᶜ V → On (F.sites ∪ G.sites)ᶜ Z →
      mass α * ∑ b ∈ s, Q.reductionRankModulo x θ V (Z ⊔ (G.K (shift x.1.frob (φ b))).pow ι) ≤
        F.width * Q.reductionRankModulo x θ V (Z ⊔ (F.K (shift x.1.frob (∑ b ∈ s, φ b)) ⊔ F.D G α).pow ι) + η * mass α := by
  have w := F.width_pos
  induction s using Finset.cons_induction generalizing η with
  | empty => exact (eventually_isDiagonal Q e).mono fun α a => .of_forall fun x V Z _ _ => by simpa [Q.reductionRankModulo_of_le] using (mul_pos e a.pos).le
  | cons b s _ ih =>
    have q : Profile (∑ b ∈ s, φ b) := .sum fun b _ => p b
    have sum := mass_sum (s := s) fun b _ => p b
    rw [sum_cons] at m; have m' := lt_min_iff.1 m
    have far (X Y : L.Sub Unit) (a : Θ.field X) (b : Θ.field Y) :
        Tendsto (fun x => Q.loss x θ (Θ.tr x.1.frob X) (Θ.tr x.1.frob Y)) (Q.hugeFor Θ.field) (𝓝 0) := by
      refine tendsto_order.2 ⟨fun _ l => .of_forall fun _ => l.trans_le (Q.loss_nonneg ..), fun ε e => ?_⟩
      obtain ⟨δ, h, -, l⟩ := ((eventually_curry_iff.1 ((Q.tendsto_loss_tr a b).eventually_lt_const e)).and (Ioc_mem_nhdsGT t)).exists
      exact h.mono fun x => (Q.loss_anti _ _ l).trans_lt
    filter_upwards [ih (by linarith [(p b).mass_nonneg]) (half_pos e),
      eventually_restrict (ι := ι) d _ q (p b) (by linarith) (by linarith [q.mass_nonneg]) (half_pos e) far] with α ih h
    filter_upwards [ih, h] with x ih h V Z v z
    specialize ih V Z v z; specialize h V Z v z
    have l := F.K_add_le_left (q.shift x.1.frob) ((p b).shift x.1.frob)
    have step {K K' D : L.Sub Unit} (l : K' ≤ K) : Q.reductionRankModulo x θ V (Z ⊔ (K ⊔ D).pow ι) + Q.reductionRankModulo x θ (V ⊓ K.pow ι) (Z ⊔ (K' ⊔ D).pow ι) ≤
        Q.reductionRankModulo x θ V (Z ⊔ (K' ⊔ D).pow ι) := by
      grw [Q.reductionRankModulo_four, Q.reductionRankModulo_of_le x θ (inf_le_left (a := V)), Q.reductionRankModulo_of_le x θ (X := V ⊓ _), Q.reductionRankModulo_of_le x θ (X := Z ⊔ _), add_zero, add_zero, add_zero]
      exacts [by gcongr, inf_le_of_right_le (le_sup_of_le_right (pow_mono le_sup_left))]
    rw [sum_cons, sum_cons, add_comm (φ b)]
    rw [← shift_add] at l
    linear_combination ih + h + F.width * step (D := F.D G α) l

variable (u : Fills F P M r ε U A) {S : Set Site} (cS : S.Countable) (oS : ∀ t, On S (A t)) (c : Profile χ) (l : 0 < ℓ) (l' : sideOf ℓ ≤ 2⁻¹) (p : 0 < δ) (m : mass χ + ℓ * δ ≤ M) (t : 0 < θ)
include u cS oS c l l' p m t

theorem Fills.sum_testElements_le_layer (q : ∀ b, Profile (φ b)) (n : 0 ≤ δ') (fit : ∑ b ∈ s, φ b ≤ strip ξ ℓ δ') (gap : θ = (δ - δ') * exp ξ.1) :
    ∀ᶠ x in Q.hugeFor P, ∀ Z, On F.sitesᶜ Z → F.width * ∑ b ∈ s, Q.reductionRankModulo x θ U (Z ⊔ (F.K (shift x.1.frob (φ b))).pow ι) ≤
      F.width * Q.reductionRankModulo x θ (U ⊓ (F.K χ).pow ι) (Z ⊔ (F.K (χ + strip ξ ℓ δ)).pow ι) + 13 * ε * (ℓ * δ) := by
  obtain ⟨T, cT, dT, oU, oA⟩ : ∃ T : Set Site, T.Countable ∧ Disjoint T F.sites ∧ On (T ∪ F.sites) U ∧ ∀ t, On T (A t) := by
    obtain ⟨T, cT, o⟩ := exists_on U
    exact ⟨(S ∪ T) \ F.sites, (cS.union cT).mono Set.sdiff_subset, Set.disjoint_sdiff_left, by simpa using On.inl (On.inr o), fun t => On.inter (On.inl (oS t)) (u.off t)⟩
  obtain ⟨g, fix, d⟩ := exists_copy cT F.countable (F.countable.union cT) dT
  have v := u.copy g; have oV := On.copy oU fix; have same := F.copy_width g
  simp only [fun t => On.fixed (oA t) fix] at v
  rw [← F.copy_sites] at d oV
  generalize F.copy g = G at *; generalize perm g U = V at *
  obtain ⟨d, d'⟩ := Set.disjoint_union_left.1 d
  have ou : On G.sitesᶜ U := by sites
  have ov : On F.sitesᶜ V := by sites
  have e := mul_pos u.pos (mul_pos l p); have w := F.width_pos; have wide := u.wide; have := c.mass_nonneg
  have band : Profile (strip ξ ℓ δ) := by profile
  have ms : mass (strip ξ ℓ δ) = ℓ * δ := mass_strip l.le
  have sum : Profile (∑ b ∈ s, φ b) := .sum fun b _ => q b
  have thin : δ' ≤ δ := (sub_pos.1 (pos_of_mul_pos_left (gap ▸ t) (exp_pos ξ.1).le)).le
  have fits := mass_mono sum band (fit.trans (strip_mono thin)); rw [mass_sum fun b _ => q b] at fits
  obtain ⟨α, a, h₁, h₂, h₃, h₄⟩ := ((eventually_isDiagonal Q e).and <| (u.reductionRankModulo_product d v ou ov c l l' p m ξ t).and <|
    (eventually_restrict (ι := ι) (θ := θ) (l := Q.hugeFor P) d (fun _ => 0) c band (by linarith) (by linarith) (div_pos e w) fun X Y a b => by
      simpa only [Θ.tr_zero a, Θ.tr_zero b] using Q.tendsto_loss (u.field a) (u.field b) t).and <|
    (v.reductionRankModulo_product d.symm u ov ou .zero l l' p (by rw [mass_zero]; linarith) ξ t).and <|
    eventually_sum_le_reductionRankModulo (ι := ι) (s := s) d.symm t q (by rw [same, min_self]; linarith) (div_pos e w)).exists
  have pα := a.pos
  filter_upwards [h₁, h₂, h₃, Q.hugeFor_anti u.field h₄, Q.eventually_unit, ((Q.tendsto_loss (u.field (G.K_mem (strip ξ ℓ δ))) (u.field (G.D_mem F α)) t).const_mul
    (F.width * F.width * Nat.card ι)).eventually_le_const ((mul_zero _).trans_lt (mul_pos e pα))] with x h₁ h₂ h₃ h₄ unit loss Z z
  wlog z' : On G.sitesᶜ Z generalizing Z
  · obtain ⟨k, T', fix, -, -, dG, o⟩ := exists_perm_fresh (cT.union F.countable) G.countable Z
    have K (φ) := On.fixed (On.inr (F.on_K φ)) fix
    have h := this (perm k Z) (by simpa [Set.image_compl_eq k.bijective, Site.image_of_fix fun s m => fix s (.inr m)] using On.image z k) (by clear * - o d d' dG; sites)
    simpa only [Hom.map_sup, Hom.map_inf, Lax.map_pow, K, On.fixed oU fix, ← Q.reductionRankModulo_perm x θ _ (Z ⊔ _) k] using h
  have both : On (G.sites ∪ F.sites)ᶜ Z := by sites
  specialize h₁ Z z'; specialize h₂ V Z ov (by sites); specialize h₃ Z z; specialize h₄ U Z ou both
  simp only [zero_shift, Factor.K_zero, Lin.Sub.pow_top, inf_top_eq, zero_add, same] at h₁ h₂ h₃ h₄
  have fermat : Q.reductionRankModulo x θ (G.K (strip ξ ℓ δ)) (G.K (shift x.1.frob (∑ b ∈ s, φ b)) ⊔ G.D F α) ≤ 0 := by
    rw [← G.reductionRankModulo_strips (n := 1) (ξ := ξ) (t := ξ + x.1.frob) (ℓ := ℓ) unit (by simp) .zero n thin, min_eq_left (by simpa using log_natCast_nonneg _), ← gap,
      zero_add, zero_add, ← shift_strip]
    exact Q.reductionRankModulo_mono x θ le_rfl (le_sup_of_le_left (G.K_anti (sum.shift _) (by profile) (shift_mono fit)))
  grw [reductionRankModulo_kernel Q x θ both ((On _).sup (On.inl (G.on_K (strip ξ ℓ δ))) (G.on_D F α)) ((On _).sup (On.inl (G.on_K _)) (G.on_D F α)), Q.reductionRankModulo_sup_le, fermat,
    Q.reductionRankModulo_of_le x θ (le_sup_right (b := G.D F α))] at h₄
  refine le_of_mul_le_mul_left ?_ pα
  linear_combination h₁ + F.width * (h₂ + h₄) + h₃ + loss + 2 * mass α * mul_div_cancel₀ (ε * (ℓ * δ)) w.ne'

theorem Fills.dominates (ξ) : ∀ᶠ ℓ' in 𝓝[>] 0, ∀ ⦃α : Type⦄ [Fintype α] ⦃a : α → Posn⦄, Tiling ℓ ℓ' a →
    ∀ᶠ x in Q.hugeFor P, ∀ Z, On F.sitesᶜ Z → ℓ * δ * (meanRankModulo Q x θ ξ a A Z - 17 * ε) ≤
    F.width * Q.reductionRankModulo x θ (U ⊓ (F.K χ).pow ι) (Z ⊔ (F.K (χ + strip ξ ℓ δ)).pow ι) + ℓ * (θ / exp ξ.1) * Nat.card ι := by
  have e := u.pos; have w := F.width_pos
  have card {α : Type} [Fintype α] (a : α → Posn) (x Z) : meanRankModulo Q x θ ξ a A Z ≤ Nat.card ι := div_le_of_le_mul₀ (by simp) (by simp) (by grw [Q.reductionRankModulo_le_card]; simp [mul_comm])
  obtain h | h := le_or_gt δ (θ / exp ξ.1)
  · refine .of_forall fun _ _ _ _ _ => .of_forall fun x Z _ => ?_
    grw [card, ← e, ← Q.reductionRankModulo_nonneg, ← h]; simp
  obtain ⟨δ', pos, gap⟩ := exists_pos_add_of_lt' h
  filter_upwards [u.probe (by linarith [c.mass_nonneg, mul_pos l p]) t (ξ.1 + sideOf ℓ)] with ℓ' h α _ a T
  obtain ⟨K, h, k⟩ := (((tendsto_cell pos).eventually h).and (eventually_gt_atTop 0)).exists
  have := card_pos T l
  have full : K * (δ' / K) = δ' := by field_simp
  filter_upwards [eventually_all.2 fun j => h (ξ + a j) (fst_cell_le T j),
    u.sum_testElements_le_layer cS oS c l l' p m t (s := univ ×ˢ range K) (φ := fun j => strip (ξ + a j.1) ℓ' (δ' / K)) (ξ := ξ) (fun _ => by profile) pos.le
      (by simpa only [sum_product, sum_const, card_range, ← Nat.cast_smul_eq_nsmul ℝ, smul_strip, full] using
        sum_cells_le (ξ := ξ) T pos.le) (by simp [← gap])] with x h sum Z z
  have : ℓ * δ' * (meanRankModulo Q x θ ξ a A Z - 4 * ε) ≤ _ := le_trans (le_of_eq (by
    rw [← mul_sum, sum_sub_distrib, meanRankModulo, sum_const, card_univ, nsmul_eq_mul, ← T.card_mul]; field_simp))
    (mul_le_mul_of_nonneg_left (univ.sum_le_sum fun j _ => h j Z z) K.cast_nonneg)
  specialize sum Z z
  simp only [sum_product, sum_const, card_range, nsmul_eq_mul, shift_strip, ← mul_sum] at sum this
  have n : 0 ≤ ℓ * (θ / exp ξ.1) := by positivity
  linear_combination this + sum + ℓ * (θ / exp ξ.1) * (card a x Z + 4 * e.le) - ℓ * (meanRankModulo Q x θ ξ a A Z - 4 * ε) * gap

end RankTwoForms.Heights.Thick
