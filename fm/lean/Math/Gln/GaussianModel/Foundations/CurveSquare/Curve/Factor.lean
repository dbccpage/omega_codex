import Gln.GaussianModel.Foundations.CurveSquare.Curve.Values
import Gln.GaussianModel.Foundations.CurveSquare.Factor
import Gln.GaussianModel.Foundations.Graphs.Boxes.BoxSymmetries

noncomputable section
namespace GaussianFoundations.Rules
open Lin.Sub Sheaf Places Graphs Filter Topology MeasureTheory GaussianFoundations.Flow
variable {L : Lin} [World L] [Sheaves L] [Places L] {Z : Flow} {c : Curve L Z}

omit [Sheaves L] [Places L] in
theorem Factor.isSeparable_K {C : Square L Z} (F : Factor C) : TopologicalSpace.IsSeparable (F.K '' {φ | IsProfile φ}) := by
  obtain ⟨T, f, e⟩ : ∃ (T : Type) (f : T → Z → ℝ), Set.range f = {φ | IsProfile φ} := ⟨_, _, Subtype.range_coe⟩
  have p t : IsProfile (f t) := e.le ⟨t, rfl⟩
  let _ : PseudoMetricSpace T := .induced (fun t => (p t).integrable.toL1 _) inferInstance
  have : Fact ((1 : ENNReal) ≠ ⊤) := ⟨by simp⟩
  have : SecondCountableTopology T := TopologicalSpace.secondCountableTopology_induced _ _ _
  rw [← e, ← Set.range_comp]
  refine TopologicalSpace.isSeparable_range (LipschitzWith.of_dist_le' (K := F.width⁻¹) fun t t' => ?_).continuous
  refine (le_inv_mul_iff₀ F.width_pos).2 ((F.dist_K_le (p t) (p t')).trans_eq ?_)
  change _ = dist (Integrable.toL1 _ _) (Integrable.toL1 _ _)
  rw [dist_eq_norm, ← Integrable.toL1_sub, L1.norm_of_fun_eq_integral_norm]; rfl

variable [RegularDivisors L] [MovingDivisors c] [PurePlaces c] [Graphs c] [GraphHeights c] [GraphBoxes c]

def Frame.factor (f : Frame c) : Factor c.square :=
  have const A : c.C (f.Γ A) := Class.pack _ f.const (Class.reindex _ (c.σ.const_Γ ..))
  have oT w := f.off (c.σ.on_T f.k w)
  have p := f.packing.packs
  { width := f.k
    sites := f.sites
    T w := pack f.Φ (c.σ.T f.k w)
    Γ := f.Γ
    van J := f.van (Subtype.val J)
    K := f.K
    width_pos := f.pos
    countable := c.σ.countable.union f.countable
    const_T _ := Class.pack c.C.toClass f.const (c.σ.const_T ..)
    on_T _ := f.on_pack (c.σ.on_T ..)
    T_mono _ _ l := pack_mono (c.σ.T_mono _ l)
    T_width := by simp [p.pack_top]
    const_Γ := const
    Γ_inf := f.Γ_inf
    Γ_const x o := (f.Γ_eq ⟨⟨Constants.regular_const x, o⟩, c.C.bundle_of_constant x⟩ le_rfl rfl).trans (f.sec_const x o)
    perm_Γ := f.perm_Γ
    const_van _ := Class.pack c.C.toClass f.const (c.σ.vanLaws.const ..)
    on_van _ := f.on_pack (c.σ.vanLaws.on ..)
    rk_sections {A w} r o l J := by
      have b := f.good_peak r o f.k
      have := f.off_Γ (f.dom_sheaf b); have := f.off_van J.1
      rw [f.Γ_eq b (peak_le ..) (h0_peak _ le_rfl), Frame.van, ← f.place_left_eq_pack, ← f.place_left_eq_pack, Frame.sec, ← f.place_inf₂, ← f.place_inf₂, f.rank_place (by in_class),
        rk_Γ_van c.σ (f.dom (f.dom_sheaf b)) b.2 J.2 l]
      exact h0_peak _ ((sub_le_self _ (c.square.degree_nonneg J)).trans l)
    lead {B X w w'} r b o x oX h l l' := by
      have g : f.Good B := ⟨⟨r, o⟩, b⟩
      rw [f.mul_exc_sections_inf_pack g oX (oT _) (oT _)]
      have (U : L.Sub (Fin f.k × Unit)) : U.map (Mat.right _ 1) = U := by ext; simp
      simpa [b, H1_bot_sheaf b, Sections.Γw, this] using c.σ.generation_mod 1 x (On.mono oX f.sub_σ) (f.dom (f.dom_sheaf g)) h l l'
    excess_le_length r b o x oX J J' := f.mul_exc_le_excMod ⟨⟨r, o⟩, b⟩ x oX J.2 J'.2
    length_le_excess {B X} r b o x oX J := by
      have g : f.Good B := ⟨⟨r, o⟩, b⟩
      refine (excMod_le_exc_sections_add_h1 c.σ (f.dom (f.dom_sheaf g)) b x (On.mono oX f.sub_σ) J.2 f.k).trans (add_le_add ?_ le_rfl)
      simpa [p.pack_top, Frame.van] using (f.mul_exc_sections_inf_pack g oX (Class.top _) (f.off_van J.1)).ge
    alg_K := f.alg_K
    on_K _ := f.on_pack (c.on_K ..)
    K_sup q q' := by simp only [Frame.K, c.K_sup q q', p.pack_inf]
    tr_K := f.tr_K
    val_K := (f.val_K.comap _).mono fun y h φ q => by rw [c.square_graph y q]; exact h φ q
    van_add_graph J := ((Curve.regular_near J.2).comap _).mono fun y h φ q => by
      change f.van (J.1 + Subtype.val (c.square.graph y φ)) = _
      rw [c.square_graph y q, Frame.van, Frame.van, Frame.van, ← p.pack_inf, ← c.σ.vanLaws.sup J.2 (y.2.regular q)]
      congr 1; apply c.σ.vanLaws.congr
      filter_upwards [h, Constants.Regular.nonneg J.2] with v h (l : 0 ≤ J.1 v)
      obtain z | z := (y.1.unit_nonneg v).eq_or_lt
      · simp [Curve.Point.graph, ← z, l]
      · simp [h (Curve.Point.pure_of_unit z).near, y.1.graph_nonneg q]
    ht_bump := by
      rintro _ h w ⟨t, l, l', rfl⟩ q q' k u
      obtain ⟨b, le⟩ := GraphHeights.out (c := c) u l l' q q' k
      have n := c.C.neutral f.const
      rw [Frame.K, ← p.pack_inf, f.packing.ht_pack n b (f.indep (Class.inf _ (f.off (c.on_K ..)) (oT w))), Nat.card_fin, mul_div_cancel₀ _ f.pos.ne', mul_comm w]
      exact ⟨Bdl.pack n.1 b, le⟩
    len_box {ψ α₁ α₂ B} q q₁ q₂ fits _ _ _ l := ((GraphBoxes.Λ_eq (c := c) q q₂ q₁).comap _).mono fun y e => by
      have r := y.2.regular q₂
      change excMod (Subtype.val (c.square.graph y α₂)) _ _ ≤ 0
      rw [c.square_graph y q₁, c.square_graph y q₂]
      refine (excMod_mono r.integrable r.nonneg l le_rfl).trans ((excMod_pack r.integrable r.nonneg f.packing (c.C.neutral f.const) f.countable f.on
        (f.off (c.on_K ..)) (f.off_van _) (c.C.bundle_of_constant (c.σ.vanLaws.const ..))).trans_le (div_nonpos_of_nonpos_of_nonneg ?_ (by simp)))
      rw [← y.2.apply_K q₁]
      refine (Boxes.le_Λ y.2 q₂ q₁ ψ f.k).trans ?_
      simp [e, boxIntegral, fun σ ϑ => (GraphBoxes.symm ..).trans (fits σ ϑ)]
    values a o _ := f.values a o
    of_values {A N} a b o n h := by
      have g : f.Good A := ⟨⟨c.reg_of_alg a, o⟩, b⟩
      refine sup_eq_right.1 (eq_of_le_of_rk_le le_sup_right (le_of_mul_le_mul_left ?_ f.pos)).symm
      refine (f.rk_le_of_values a b o (Class.sup _ n (const A)) fun ε hε => ?_).trans ?_
      · obtain ⟨δ, q, h⟩ := h _ (half_pos hε); obtain ⟨δ', q', h'⟩ := f.values a o (half_pos hε)
        exact ⟨_, lt_min q q', fun α t => (excess_sup_le₂ ..).trans (by linarith [h α (t.mono (by simp)), h' α (t.mono (by simp))])⟩
      · rw [f.Γ_eq g le_rfl rfl, f.rk_sec (f.dom_sheaf g), H0_bot_sheaf b] }

def Factor.copy (F : Factor c.square) (g : Equiv.Perm Site) : Factor c.square :=
  have all {p : L.Sub Unit → Prop} (h : ∀ X, p (perm g X)) X : p X := by simpa using h (perm g⁻¹ X)
  have off {X : L.Sub Unit} : On (g '' F.sites)ᶜ (perm g X) ↔ On F.sitesᶜ X := by rw [← Set.image_compl_eq g.bijective, on_image_perm]
  have mem {P : Class L} (h : P.IsCopyClosedClass) {X : L.Sub Unit} : P (perm g X) ↔ P X := ⟨fun m => by simpa using h.perm g⁻¹ m, h.perm g⟩
  have reg := @mem _ c.square.copious_reg
  have alg := @mem _ c.square.copious_alg
  have const := @mem _ c.square.ample.1
  have len J X Y : c.square.len J (perm g X) (perm g Y) = c.square.len J X Y :=
    excMod_perm (Constants.Regular.integrable J.2) (Constants.Regular.nonneg J.2) g X Y
  have one {B : L.Sub Unit} (w) (b : Bdl B) : h1 ⊥ (perm g B) w = h1 ⊥ B w := by simpa using h1_perm g (isSubbundlePair_bot b) w
  { width := F.width
    sites := g '' F.sites
    T w := perm g (F.T w)
    Γ A := perm g (F.Γ (perm g⁻¹ A))
    van J := perm g (F.van J)
    K φ := perm g (F.K φ)
    width_pos := F.width_pos
    countable := F.countable.image g
    const_T w := const.2 (F.const_T w)
    on_T w := On.image (F.on_T w) g
    T_mono _ _ l := by simpa using F.T_mono l
    T_width := by simp
    const_Γ _ := const.2 (F.const_Γ _)
    Γ_inf := by simp [F.Γ_inf]
    Γ_const := @all _ fun X x o => by simpa using F.Γ_const (const.1 x) (off.1 o)
    perm_Γ {h} e A := by
      simpa [perm_mul] using congrArg (perm g ·) (F.perm_Γ (g := g⁻¹ * h * g) (fun s m => by simp [e _ ⟨s, m, rfl⟩]) (perm g⁻¹ A))
    const_van J := const.2 (F.const_van J)
    on_van J := On.image (F.on_van J) g
    rk_sections := @all _ fun A w r o l J => by simpa only [perm_inv_perm, ← Hom.map_inf, Emb.rk_eq, h0_perm'] using F.rk_sections (reg.1 r) (off.1 o) l J
    lead := @all _ fun B => @all _ fun X w w' r b o x oX => by
      rw [subbundle_perm_iff] at b
      simpa only [perm_inv_perm, ← Hom.map_inf, ← Hom.map_sup, Emb.excess_hom_eq, one _ b] using F.lead (reg.1 r) b (off.1 o) (const.1 x) (off.1 oX)
    excess_le_length := @all _ fun B => @all _ fun X r b o x oX => by
      rw [subbundle_perm_iff] at b
      simpa only [perm_inv_perm, ← Hom.map_inf, ← Hom.map_sup, Emb.excess_hom_eq, len] using F.excess_le_length (reg.1 r) b (off.1 o) (const.1 x) (off.1 oX)
    length_le_excess := @all _ fun B => @all _ fun X r b o x oX => by
      rw [subbundle_perm_iff] at b
      simpa only [perm_inv_perm, ← Hom.map_sup, Emb.excess_hom_eq, len, one _ b] using F.length_le_excess (reg.1 r) b (off.1 o) (const.1 x) (off.1 oX)
    alg_K φ := alg.2 (F.alg_K φ)
    on_K φ := On.image (F.on_K φ) g
    K_sup p q := by simp [F.K_sup p q]
    tr_K p u := by rw [c.square.tr_perm u g (F.alg_K _), F.tr_K p]
    val_K := by
      have := c.eventually_dom_separable (F.isSeparable_K.image (perm g).continuous) (by rintro _ ⟨_, ⟨φ, -, rfl⟩, rfl⟩; exact alg.2 (F.alg_K φ))
      filter_upwards [F.val_K, this.comap Subtype.val] with y h d φ p
      exact ⟨d _ ⟨_, ⟨φ, p, rfl⟩, rfl⟩, (y.1.map_perm g _).trans (congrArg (perm g ·) (h φ p).2)⟩
    van_add_graph J := (F.van_add_graph J).mono fun y h φ p => by simp [h φ p]
    ht_bump b p q l u := by have h := F.ht_bump b p q l u; rwa [← Hom.map_inf, subbundle_perm_iff, ht_perm g h.1]
    len_box {ψ α₁ α₂} := @all _ fun B p p₁ p₂ fits r b o l => by
      simpa only [len] using F.len_box p p₁ p₂ fits (reg.1 r) (by simpa using b) (by simpa using o) (by simpa using l)
    values := @all _ fun A a o => by simpa only [perm_inv_perm, ← Hom.map_sup, Emb.excess_hom_eq] using F.values (alg.1 a) (off.1 o)
    of_values := @all _ fun A => @all _ fun N a b o n => by
      simpa only [perm_inv_perm, ← Hom.map_sup, Emb.excess_hom_eq, Emb.le_iff] using F.of_values (alg.1 a) (by simpa using b) (off.1 o) (const.1 n) }

omit [PurePlaces c] [GraphHeights c] in
theorem Factor.copy_spec (F : Factor c.square) (g) : F.Copy (F.copy g) g :=
  ⟨rfl, rfl, fun _ => rfl, fun A => congrArg (fun A => perm g (F.Γ A)) (perm_inv_perm g A), fun _ => rfl, fun _ => rfl⟩

instance : c.square.Wide :=
  ⟨fun p => (exists_frame c p Set.countable_empty).elim fun f h => ⟨f.factor, congrArg Nat.cast h.1, fun g => ⟨_, Factor.copy_spec _ g⟩⟩⟩

instance : c.square.Sharp := by
  refine ⟨fun {ψ α₁ α₂} fin co q₁ q₂ ε hε w => ?_⟩
  have q := fin.1.profile
  have e : (∫ σ, Z.exp σ * ∫ ϑ, c.square.box (ψ σ) (α₁ (σ * ϑ)) ((Z.exp σ)⁻¹ * α₂ ϑ)) = boxIntegral (GraphBoxes.ℓ c) ψ α₂ α₁ := by
    have mp := measurePreserving_mul_prod (volume : Measure Z) volume
    have m₁ : AEStronglyMeasurable fun p : Z × Z => α₁ (p.1 * p.2) := q₁.2.1.comp_fst.comp_measurePreserving mp
    have m₂ : AEStronglyMeasurable fun p : Z × Z => (Z.exp p.1)⁻¹ * α₂ p.2 := (Measurable.aestronglyMeasurable (by fun_prop)).mul q₂.2.1.comp_snd
    refine .trans ?_ (integral_prod _ ((mp.integrable_comp_of_integrable (q₁.2.mul_prod q₂.2)).mono' ?_ (.of_forall fun p => ?_))).symm
    · simp only [integral_const_mul, c.square.isEven.symm _ (α₁ _)]; rfl
    · exact (Continuous.aestronglyMeasurable (by fun_prop)).mul
        ((GraphBoxes.continuous (c := c)).comp_aestronglyMeasurable (co.fst'.aestronglyMeasurable.prodMk (m₂.prodMk m₁)))
    · have e := Z.exp_pos p.1
      grw [Real.norm_of_nonneg (mul_nonneg e.le (GraphBoxes.nonneg ..)), GraphBoxes.mono (q.1 _) le_rfl le_rfl,
        GraphBoxes.zero (mul_nonneg (by positivity) (q₂.1 _)) (q₁.1 _)]
      apply le_of_eq; dsimp; field_simp
  have : ∃ᶠ y : c.Point in c.generic, ∃ k : ℕ, (0 < k ∧ w ≤ k) ∧ boxIntegral (GraphBoxes.ℓ c) ψ α₂ α₁ - ε ≤ excMod (y.graph α₂) (c.K k ψ) (y (c.K k α₁)) :=
    (Curve.fine.and (GraphBoxes.Λ_eq q q₂ q₁)).frequently.mono fun y h => (((eventually_gt_atTop 0).and (tendsto_natCast_atTop_atTop.eventually_ge_atTop w)).and
      ((h.2 ▸ Boxes.tendsto_Λ h.1 q₂ q₁ ψ).eventually_const_le (sub_lt_self _ hε))).exists
  obtain ⟨k, h⟩ : ∃ k : ℕ, ∃ᶠ y : c.Point in c.generic, (0 < k ∧ w ≤ k) ∧ boxIntegral (GraphBoxes.ℓ c) ψ α₂ α₁ - ε ≤ excMod (y.graph α₂) (c.K k ψ) (y (c.K k α₁)) := by
    contrapose! this; exact eventually_countable_forall.2 this
  rw [frequently_and_distrib_left] at h
  obtain ⟨f, rfl, -⟩ := exists_frame c h.1.1 Set.countable_empty
  refine ⟨f.factor, h.1.2, frequently_comap.2 ((h.2.and_eventually Curve.fine).mono fun y ⟨h, fine⟩ => ⟨⟨y, fine⟩, rfl, ?_⟩)⟩
  have r := fine.regular q₂
  change _ ≤ f.k * excMod (Subtype.val (c.square.graph ⟨y, fine⟩ α₂)) (pack _ _) (pack _ _)
  rwa [e, c.square_graph ⟨y, fine⟩ q₁, c.square_graph ⟨y, fine⟩ q₂,
    excMod_pack r.integrable r.nonneg f.packing (c.C.neutral f.const) f.countable f.on (f.off (c.on_K ..))
    (f.off_van _) (c.C.bundle_of_constant (c.σ.vanLaws.const ..)), Nat.card_fin, mul_div_cancel₀ _ f.pos.ne', ← fine.apply_K q₁]

end GaussianFoundations.Rules
