import Gln.GaussianModel.RankTwo.Square.ModerateSize.Kernels

noncomputable section
namespace RankTwoForms.Square.Moderate
open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Integers GaussianFoundations.Places Maass Lin.Sub Filter Topology Set Real

variable {L : Lin} [World L] [Sheaves L] [Places L] {ι μ : Type} [Finite ι] [Finite μ] {Θ : Integers.Theta L} {Q : Square Θ}
  {P : SubField L} {F : Q.Factor} {A : Posn → L.Sub ι} {U : L.Sub ι} {G H : ℝ} {S : Set Site}

theorem Sections.exists_off (u : Sections F H A U) (a : Q.IsFn P A) (c : S.Countable) (d : Disjoint S F.sites) (o : ∀ t, On Sᶜ (A t)) :
    ∃ g, Sections F H A (perm g U) ∧ On Sᶜ (perm g U) := by
  obtain ⟨T, t, on⟩ := a.sites
  obtain ⟨g, R, fix, -, -, r, k⟩ := exists_perm_fresh ((t.mono (inter_subset_left (t := Sᶜ))).union F.countable) c U
  have j (φ X) := F.jets_perm (φ := φ) (fun s h => fix s (.inr h)) U X
  have e (t) : perm g (A t) = A t := On.fixed (On.inter (on t) (o t)) fun s h => fix s (.inl h)
  refine ⟨g, ⟨by simpa using u.bdl, u.off, u.follows.of_le (.of_forall fun t φ _ h => by rwa [← e, j]), by simpa using u.rank, fun ξ _ _ => ?_⟩,
    On.mono k (union_subset (union_subset inter_subset_right d.subset_compl_left) r.subset_compl_left)⟩
  rw [← (perm g).map_bot, j]; exact u.fills ξ

theorem Sections.block {B : Posn → L.Sub μ} {V} (u : Sections F G A U) (v : Sections F G B V) (a : Q.IsFn ⊤ A) (b : Q.IsFn ⊤ B) (κ : Type) [Finite κ] (p : 0 < H)
    (l : (Nat.card κ + 1) * H ≤ G) : Sections F H (fun t => ((A t).right κ).prod (B t)) ((U.right κ).prod V) := by
  have n := Nat.cast_nonneg (α := ℝ) (Nat.card κ)
  have le : H ≤ G := by nlinarith
  have e : Nat.card κ * G⁻¹ + G⁻¹ ≤ H⁻¹ := by grw [← add_one_mul, ← l]; field_simp; rfl
  have r : grk (fun t => ((A t).right κ).prod (B t)) = Nat.card κ * grk A + grk B :=
    tendsto_nhds_unique (a.right.prod b).tendsto_rk (by simpa using (a.tendsto_rk.const_mul _).add b.tendsto_rk)
  have j (φ X Y) : F.jets φ ((U.right κ).prod V) ((Lin.Sub.right κ X).prod Y) = Nat.card κ * F.jets φ U X + F.jets φ V Y := by
    rw [F.jets_prod, Factor.jets, ← pow_right, ← right_sup, excess_right₃, Factor.jets.eq_1 F φ U]; ring
  refine ⟨Class.prod _ (Class.right _ u.bdl) v.bdl, fun t => Class.prod _ (Class.right _ (u.off t)) (v.off t), ?_, ?_, fun ξ ℓ h x y z => ?_⟩
  · filter_upwards [u.follows, v.follows] with φ x y
    filter_upwards [x, y] with t x y; grw [j, x, y, e]
  · grw [r, rk_prod, rk_right, ← u.rank, ← v.rank]; linarith
  · have := j (strip ξ ℓ h) ⊥ ⊥; rw [right_bot, show (⊥ : L.Sub (κ × ι)).prod (⊥ : L.Sub μ) = ⊥ by simp] at this
    grw [this, r, add_sub_add_comm, abs_add_le, ← mul_sub, abs_mul, Nat.abs_cast, u.fills ξ x y (z.trans le), v.fills ξ x y (z.trans le), e]

variable (Q) [Q.Crossings] [Q.Taylor] [Q.Kernels] [Q.FarImages]

theorem taylor_values : ∃ C : ℕ, ∀ {ι κ : Type} [Finite ι] [Finite κ] {F : Q.Factor} {A : Posn → L.Sub ι} {U} {ℓ θ h H : ℝ} (c : Cancel F.sites ⊥ (F.T (ℓ * h)))
    (f : Mat ι κ) (ξ : Posn), Q.IsFn ⊤ A → Sections F H A U → c.In Neutral → On c.newᶜ U → Nat.card ι + 2 ≤ H → F.Strips (H ^ C)⁻¹ ℓ θ h → ℓ * (θ + h) ≤ H →
    |Q.taylor (θ * exp ξ.1) ξ (values c U) (fun _ => ker f) - mean ξ ℓ (Q.taylor (θ * exp ξ.1) · A fun _ => ker f)| ≤ 26 / H ∧ Q.IsFn ⊤ (values c U) := by
  obtain ⟨C, sharp⟩ := Q.frequently_sharp
  obtain ⟨D, huge⟩ := jets_mean Q
  refine ⟨C + D, fun {ι κ _ _ F A U ℓ θ h H} c f ξ a u n off card s m => ?_⟩
  have two : 2 ≤ H := le_trans (by simp) card
  have ⟨l, t, p, short, _, fits⟩ := s
  have fit : Fits F ℓ h := ⟨l, p, by nlinarith⟩
  have o {S} : On S (ker f : L.Sub ι) := Class.comap _ (Class.bot _)
  have v : Q.IsFn ⊤ (values c U) := by unfold values Cancel.down Lin.Map.preimage; have := p.le; is_fn
  have d : 0 < θ * exp ξ.1 := by positivity
  have e : 0 < H⁻¹ := by positivity
  obtain ⟨x, k, b⟩ := ((sharp ι F U _ ξ ℓ θ h H o card (s.mono (by gcongr <;> linarith))).and_eventually (eventually_inf_principal.1
    ((Metric.tendsto_nhds.1 (lim_reductionRankModulo v (isFn_const (ker f)) d ξ) _ e).and
    (((fit.tendsto_loss d ξ).const_mul (F.width / (ℓ * h) * Nat.card ι)).eventually_le_const ((mul_zero _).trans_lt e))))).exists
  obtain ⟨i, j⟩ := b k.regular
  have w := fit.reductionRankModulo_values c k.regular n d off o (ξ + x.1.frob)
  have y := huge ξ a u.off o u.follows card ⟨l, short.trans (by gcongr <;> linarith)⟩ t (by nlinarith)
  have z := u.fills ξ l t (by nlinarith); have z' := u.fills (ξ + x.1.frob) l p (by nlinarith)
  have k1 := k.image; have k2 := k.kernel
  simp only [Real.dist_eq, abs_lt, abs_le, mem_Icc, div_eq_mul_inv _ H] at i w y z z' k1 k2 ⊢
  exact ⟨⟨by linarith, by linarith⟩, v⟩

variable [Q.Interpolation] [HasCopies L]

theorem abs_mean_values_sub_mean_le : ∃ C : ℕ, ∀ {ι : Type} [Finite ι] (T : Q.Probe ι), ∀ ε > 0, ∃ S : Set Site, S.Countable ∧ ∀ᶠ G in atTop,
    ∀ {F : Q.Factor} {A U} {ℓ θ : ℝ} (c : Cancel F.sites ⊥ (F.T (ℓ * ℓ))) (ξ : Posn), Q.IsFn ⊤ A → Sections F G A U → c.In Neutral → On c.newᶜ U →
    Disjoint S (F.sites ∪ c.new) → G ^ (C + 1) ≤ F.width → ℓ ∈ Ioc 0 (G⁻¹ * G⁻¹) → ℓ ≤ volOf G⁻¹ → θ ∈ Icc G⁻¹ G →
    |T.value (θ * exp ξ.1) ξ (values c U) - mean ξ ℓ (T.value (θ * exp ξ.1) · A)| ≤ 10 * ε := by
  obtain ⟨D, key⟩ := taylor_values Q
  refine (exists_sections Q).imp fun C sections ι _ T ε e => ?_
  obtain ⟨B, M, b, near⟩ := Sized.exists_near T.isFn le_top e
  obtain ⟨S, s, on⟩ := b.isFn.sites
  obtain ⟨H, card, small⟩ := ((eventually_ge_atTop (Nat.card (T.κ × ι ⊕ T.μ) + 2 : ℝ)).and ((tendsto_id.const_div_atTop 26).eventually_le_const e)).exists
  have two : 2 ≤ H := le_trans (le_add_of_nonneg_left (Nat.cast_nonneg _)) card
  refine ⟨S, s, ?_⟩
  filter_upwards [eventually_ge_atTop M, eventually_ge_atTop (Nat.card T.μ + 2 : ℝ), eventually_ge_atTop ((Nat.card T.κ + 1) * H), eventually_ge_atTop (H ^ D),
    tendsto_inv_atTop_zero.eventually_le_const (half_pos e)] with G g1 g2 g3 g4 g5 F A U ℓ θ c ξ a u n off d w ⟨l, short⟩ side t
  have big : 2 ≤ G := le_trans (by simp) g2
  have p : 0 < G⁻¹ := by positivity
  have half : G⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
  have l' : ℓ ≤ G⁻¹ := by nlinarith
  have pθ := p.trans_le t.1
  have m : ℓ * (θ + ℓ) ≤ 2 := by nth_grw 1 [l']; rw [inv_mul_le_iff₀] <;> linarith [t.2]
  have w' : 2 ≤ F.width := big.trans ((le_self_pow₀ (by linarith) (by simp)).trans w)
  replace b := b.mono le_rfl g1
  have ⟨d1, d2⟩ := disjoint_union_right.1 d
  obtain ⟨V, -, -, v⟩ := sections F le_top b.isFn b.costs g2 w fun t => On.mono (on t) d1.subset_compl_right
  obtain ⟨g, v, off'⟩ := v.exists_off b.isFn c.countable c.disjoint.symm fun t => On.mono (on t) d2.subset_compl_right
  generalize perm g V = V at v off'
  obtain ⟨k, fn⟩ := key c T.f ξ (a.right.prod b.isFn) (u.block v a b.isFn T.κ (by linarith) g3) n (by in_class) card
    ⟨l, pθ, l, by grw [l', ← g4], by grw [short, ← t.1, g4], by linarith⟩ (by linarith)
  have fn' : Q.IsFn ⊤ (values c U) := by unfold values Cancel.down Lin.Map.preimage; have := l.le; is_fn
  have depth : 0 < θ * exp ξ.1 := by positivity
  have far (ξ) := ((Posn.tendsto_add_atTop ξ).congr (add_comm · ξ)).eventually (near.and (Posn.tendsto_fst_atTop.eventually (tendsto_exp_atTop.eventually_ge_atTop G)))
  have i := abs_taylor_sub (ξ := ξ) (ξ' := ξ) (ε := 8 * ε) ((fn'.right (κ := T.κ)).prod T.isFn) (isFn_const (ker T.f)) fn (isFn_const (ker T.f)) depth <|
    (far ξ).mono fun s ⟨x, y⟩ => by
      grw [values_prod, values_right, dist_prod, dist_self, dist_self, dist_triangle_right _ _ (B (ξ + s)),
        Fits.dist_values c ⟨l, l, by nlinarith⟩ off' (On.mono (on _) d.subset_compl_right), b.jets_le v.off v.follows y ⟨l, side⟩ ⟨l, l'⟩ big]
      linarith [abs_le.1 (v.fills (ξ + s) l l (by nlinarith)), abs_le.1 (abs_grk_sub_rk_le_drift b.isFn p (ξ + s)), b.drift_le y]
  have c1 := continuous_taylor ((a.right (κ := T.κ)).prod T.isFn) (isFn_const (ker T.f)) depth
  have c2 := continuous_taylor ((a.right (κ := T.κ)).prod b.isFn) (isFn_const (ker T.f)) depth
  have j := abs_mean_sub (ξ := ξ) (c := 0) (ε := ε) l (c1.fun_sub c2) fun σ _ => by
    rw [sub_zero]; exact abs_taylor_sub (a.right.prod T.isFn) (isFn_const _) (a.right.prod b.isFn) (isFn_const _) depth ((far σ).mono fun _ h => by simpa using h.1)
  rw [mean_sub c1 c2] at j
  simp only [abs_le, Probe.value, id] at i j k small ⊢; constructor <;> linarith

instance smoothing : Q.Smoothing := by
  obtain ⟨C₁, sections⟩ := exists_sections Q
  obtain ⟨C₂, probe⟩ := abs_mean_values_sub_mean_le Q
  obtain ⟨C₃, sized⟩ := Sized.values Q
  refine ⟨fun {ι α _ _} T ε e => ?_⟩
  choose R r k using fun a => probe (T a) (ε / 10) (by positivity)
  obtain ⟨M, hM⟩ := eventually_atTop.1 ((eventually_all.2 k).and (eventually_ge_atTop (Nat.card ι + 2 : ℝ)))
  let b (G : ℝ) := G ^ (C₁ + 1) + (G ^ (C₁ + 1) + G ^ (C₂ + 1) + 1) + (G * G) ^ boxDim + (G * G) ^ boxDim
  obtain ⟨C, hC⟩ := exists_pow (fun H => b (|M| + H * H)) (by dsimp only [b]; poly)
  refine ⟨(C + 1) * (C₃ + 1), fun H two => ?_⟩
  replace hC := hC H two
  obtain ⟨k, card⟩ := hM (|M| + H * H) (by nlinarith [le_abs_self M])
  have big : H * H ≤ |M| + H * H := by simp
  generalize |M| + H * H = G at hC k card big
  have le : H ≤ G := by nlinarith
  have pG : 0 < G := by linarith
  have ⟨p1, p2, p3⟩ : 1 ≤ G ^ (C₁ + 1) ∧ 0 < G ^ (C₂ + 1) ∧ G ≤ G * G := ⟨one_le_pow₀ (by linarith), by positivity, by nlinarith⟩
  dsimp only [b] at hC
  have wide : G * G ≤ (G * G) ^ boxDim := le_self_pow₀ (by linarith) (by simp)
  have side := (sideOf_le_iff (by positivity)).1 ((sideOf_le_inv (H := G * G) (by linarith) le_rfl le_rfl).trans (inv_anti₀ pG p3))
  generalize (G * G) ^ boxDim = N at hC wide side
  have pN : 0 < N := by linarith
  have short : N⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
  refine ⟨N⁻¹, ⟨inv_anti₀ (by positivity) (le_trans (b := H ^ C) (by linarith) (by gcongr <;> nlinarith)), side.trans (by gcongr)⟩,
    fun P A S l a costs s o => ?_⟩
  obtain ⟨S', s', on⟩ := a.sites
  obtain ⟨F, w, d⟩ := exists_width Q (s'.union (s.union (countable_iUnion r))) (H := G ^ (C₁ + 1) + G ^ (C₂ + 1)) (by positivity)
  simp only [disjoint_union_left, disjoint_iUnion_left] at d
  obtain ⟨U, m, h, u⟩ := sections F l a (costs.mono le le) card (by linarith [w.1]) fun t => On.mono (on t) d.1.subset_compl_right
  obtain ⟨g, u', off⟩ := u.exists_off a s d.2.1 o
  have fit : Fits F N⁻¹ N⁻¹ := ⟨by positivity, by positivity, (mul_le_of_le_one_left (by positivity) short).trans (by linarith [w.1])⟩
  obtain ⟨c, n, new, off'⟩ := fit.exists_cancel (s.union (countable_iUnion r)) (perm g U)
  simp only [disjoint_union_left, disjoint_iUnion_left] at new
  replace m := P.perm_mem g m
  refine ⟨values c (perm g U), fun t => ⟨?_, ?_⟩, fun η ⟨p, q⟩ => ?_, fun i ξ x θ t => ?_⟩
  · exact (n.mono fun _ _ _ x => l (Θ.neutral_mem x)).down (Class.bot _) (Class.sup _ m (Class.pow _ (l (F.K_mem _))))
  · exact c.on_down_of_subset (Class.sup _ off (Class.pow _ (On.mono (F.on_K _) d.2.1.subset_compl_left))) d.2.1.subset_compl_left new.1.subset_compl_left
  · have x : H ≤ H / η := le_div_self (by linarith) p q
    have y : H ^ C ≤ (H / η) ^ (C + 1) := by grw [← x]; gcongr <;> linarith
    refine (sized (G := (H / η) ^ (C + 1)) c l n m u'.bdl off' fit short (by linarith) ?_).mono (inv_le_of_inv_le₀ p ?_) ?_
    · rw [inv_inv, Invariant.ht_perm g u.bdl]; linarith [w.2]
    · exact le_trans (by rw [← one_div]; gcongr; linarith) (le_self_pow₀ (by linarith) (by simp))
    · rw [← pow_mul]; gcongr <;> linarith
  have := k i (θ := θ / exp ξ.1) c ξ a.toTop u' n off' (disjoint_union_right.2 ⟨d.2.2 i, new.2 i⟩) (by linarith [w.1]) ⟨by positivity, by grw [← wide, mul_inv]⟩ side
    ⟨by grw [← big, ← t.1, le_abs_self ξ.1, x]; field_simp; rfl, by grw [t.2, div_eq_mul_inv, ← exp_neg, neg_le_abs, x, big]⟩
  rwa [div_mul_cancel₀ _ (exp_ne_zero _), mul_div_cancel₀ _ (by simp)] at this

end RankTwoForms.Square.Moderate
