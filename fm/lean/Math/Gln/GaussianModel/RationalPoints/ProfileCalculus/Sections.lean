import Gln.GaussianModel.RationalPoints.ProfileCalculus.SlopeAdditivityPrice

noncomputable section
namespace GaussianFoundations.Points.Axis
open Lin.Sub Sheaf Rules Filter Topology
variable {L : Lin} [World L] [Sheaves L] [Places L] {Z : Flow} {ι κ : Type} [Finite ι] [Finite κ] {c : Curve L Z} (F : Axis c)
  {A B X : L.Sub ι} {S : Set Site} {w : ℝ}

section
variable (g : Equiv.Perm Site)

@[simp] theorem copy_width : (F.copy g).width = F.width := rfl
@[simp] theorem copy_sites : (F.copy g).sites = g '' F.sites := (Set.image_image g F.g F.frame.sites).symm
@[simp] theorem copy_T : (F.copy g).T w = perm g (F.T w) := perm_mul ..
theorem copy_off : (F.copy g).Off (perm g A) ↔ F.Off A := by
  refine and_congr c.alg_perm ?_; rw [copy_sites, ← Set.image_compl_eq g.bijective]; exact on_image_perm

theorem copy_sec : (F.copy g).sec (perm g A) = perm g (F.sec A) := by
  change pack (packAlong ι (perm (g * F.g) F.frame.Φ)) (((c.σ.copy (g * F.g)).Γ F.n _).reindex _) = _
  simp [sec, put, σ, Φ, Sections.copy_Γ, perm_mul]; rfl

@[simp] theorem copy_Γ : (F.copy g).Γ (perm g A) = perm g (F.Γ A) := by
  refine le_antisymm ?_ ?_
  · obtain ⟨B, o, b, l, e⟩ := (F.copy g).exists_Γ (perm g A)
    obtain ⟨B, rfl⟩ : ∃ B', perm g B' = B := ⟨_, perm_perm_inv g B⟩
    rw [e, copy_sec, Emb.le_iff]; exact F.le_Γ ((F.copy_off g).1 o) (by simpa using b) (by simpa using l)
  · obtain ⟨B, o, b, l, e⟩ := F.exists_Γ A
    rw [e, ← copy_sec]; exact le_Γ _ ((F.copy_off g).2 o) (by simpa) (by simpa)

end

variable (c) in
theorem exists_eq (h : S.Countable) {n : ℕ} (p : 0 < n) : ∃ F : Axis c, F.width = n ∧ Disjoint S F.sites := by
  obtain ⟨f, rfl, -⟩ := exists_frame c p h
  obtain ⟨g, d⟩ := Site.exists_disjoint f.factor.countable h
  exact ⟨⟨f, g⟩, rfl, d⟩

variable (c) in
theorem exists_wide (h : S.Countable) (w : ℝ) : ∃ F : Axis c, w ≤ F.width ∧ Disjoint S F.sites :=
  let ⟨F, e, d⟩ := exists_eq c h ⌈w⌉₊.succ_pos; ⟨F, e ▸ (Nat.le_ceil w).trans (by simp), d⟩

theorem const_T (w) : c.C (F.T w) := F.factor.const_T w
theorem on_T (l : F.sites ⊆ S) : On S (F.T w) := F.factor.on_T' l
theorem T_mono : Monotone F.T := F.factor.T_mono
@[simp] theorem T_width : F.T F.width = ⊤ := F.factor.T_width
theorem T_of_nonpos (l : w ≤ 0) : F.T w = ⊥ := F.factor.T_of_nonpos l
theorem rk_T (l : w ≤ F.width) : F.width * rk (F.T w) = max w 0 := F.factor.rk_T l
theorem eq_of_le (l : A ≤ B) (h : F.width * rk B ≤ F.width * rk A) : A = B := eq_of_le_of_rk_le l (le_of_mul_le_mul_left h F.width_pos)

theorem const_Γ (A : L.Sub ι) : c.C (F.Γ A) := by
  obtain ⟨B, -, -, -, e⟩ := F.exists_Γ A
  rw [e]; exact Class.pack _ (Class.packAlong _ F.const_Φ) (Class.reindex _ (F.σ.const_Γ ..))

@[simp] theorem Γ_comap (f : Mat κ ι) (A : L.Sub ι) : F.Γ (A.comap f) = (F.Γ A).comap f := by
  obtain ⟨B, o, b, l, e⟩ := F.exists_Γ A
  refine (F.Γ.comap_le A f).antisymm ?_
  rw [e, ← F.sec_comap ⟨o, b⟩]; exact F.le_Γ (Class.comap _ o) (Class.comap _ b) (comap_mono f l)

@[simp] theorem Γ_inf (A B : L.Sub ι) : F.Γ (A ⊓ B) = F.Γ A ⊓ F.Γ B := by
  have e (A B : L.Sub ι) : A ⊓ B = (A.prod B).comap (.pair 1 1) := by ext; simp
  rw [e, Γ_comap, Lax.map_prod, ← e]

@[simp] theorem Γ_finsetInf {β : Type*} (s : Finset β) (A : β → L.Sub ι) : F.Γ (s.inf A) = s.inf fun i => F.Γ (A i) := by
  classical induction s using Finset.induction <;> simp [*]

@[simp] theorem Γ_inter (A : κ → L.Sub ι) : F.Γ (inter A) = inter fun i => F.Γ (A i) := F.Γ_finsetInf ..

theorem Γ_const (h : c.C X) (o : On F.sitesᶜ X) : F.Γ X = X := (F.sections_eq_factorSubspace ⟨c.alg_of_const h, o⟩ (c.finiteHeight_of_const h)).trans (F.sec_const h o)

theorem Γ_peak (h : F.Off A) : F.Γ (peak A F.width) = F.Γ A :=
  have o : F.Off (peak A F.width) := ⟨c.alg_peak h.1 _, on_peak h.2 _⟩
  (F.sections_eq_factorSubspace o (subbundle_peak ..)).trans (F.Γ_eq_sec o (subbundle_peak ..) (peak_le ..) (h0_peak A le_rfl)).symm

theorem perm_sec {g : Equiv.Perm Site} (h : ∀ s ∈ F.sites, g s = s) (B : L.Sub ι) : perm g (F.sec B) = F.sec (perm g B) := by
  rw [sites_eq] at h
  rw [sec, sec, ← move_sheaf, F.σ.Γ_move _ _ fun s m => h s (.inl m)]; simp [put, On.fixed F.on_Φ fun s m => h s (.inr m)]

theorem perm_Γ {g : Equiv.Perm Site} (h : ∀ s ∈ F.sites, g s = s) (A : L.Sub ι) : perm g (F.Γ A) = F.Γ (perm g A) := by
  have k {g : Equiv.Perm Site} (h : ∀ s ∈ F.sites, g s = s) (A : L.Sub ι) : perm g (F.Γ A) ≤ F.Γ (perm g A) := by
    obtain ⟨X, o, b, l, e⟩ := F.exists_Γ A
    rw [e, F.perm_sec h]
    refine F.le_Γ ⟨c.alg_perm.2 o.1, ?_⟩ (by simpa) (by simpa)
    simpa only [Set.image_compl_eq g.bijective, Site.image_of_fix h] using On.image o.2 g
  exact (k h A).antisymm (by simpa using (perm g).le_iff.2 (k (g := g⁻¹) (fun s m => Equiv.Perm.inv_eq_iff_eq.2 (h s m).symm) (perm g A)))

theorem on_Γ (l : F.sites ⊆ S) (h : On S A) : On S (F.Γ A) := by
  obtain ⟨T, s, c, e⟩ := h
  exact ⟨_, Set.union_subset l s, F.countable.union c, fun g h => by rw [F.perm_Γ fun s m => h s (.inl m), e g fun s m => h s (.inr m)]⟩

theorem off_perm : F.Off (perm F.g B) ↔ c.Reg B ∧ On F.frame.sitesᶜ B :=
  and_congr (c.alg_perm.trans ⟨c.reg_of_alg, (c.reg_le_alg ·)⟩) (by rw [← on_image_perm (g := F.g) (X := B), Set.image_compl_eq F.g.bijective]; rfl)

theorem σ_Γ (B : L.Sub ι) : F.σ.Γ F.n (sheaf (perm F.g B)) = perm F.g (c.σ.Γ F.n (sheaf B)) := by rw [← move_sheaf, σ, Sections.copy_Γ_move]

@[simp] theorem factor_Γ (A : L.Sub Unit) : F.factor.Γ A = F.Γ A := by
  have k (B : L.Sub Unit) : F.sec (perm F.g B) = perm F.g (F.frame.sec (sheaf B)) := by
    obtain ⟨U, e⟩ : ∃ U : L.Sub (Fin F.n), c.σ.Γ F.frame.k (sheaf B) = U.left Unit :=
      ⟨(c.σ.Γ F.n (sheaf B)).comap (.pull Prod.fst), by ext; simp [Unique.forall_iff]⟩
    rw [sec, σ_Γ, Frame.sec, e, Lax.map_left, place_left_eq_pack, Frame.place_left_eq_pack]; simp [Φ]
  obtain ⟨A, rfl⟩ : ∃ B, perm F.g B = A := ⟨_, perm_perm_inv _ A⟩
  change perm F.g (F.frame.Γ (perm F.g⁻¹ (perm F.g A))) = _
  rw [perm_inv_perm]; apply le_antisymm
  · obtain ⟨B, ⟨b, l⟩, e⟩ := F.frame.exists_Γ A
    rw [e, ← k]; exact F.le_Γ (F.off_perm.2 b.1) ((subbundle_perm_iff _).2 b.2) (by simpa)
  · obtain ⟨B, o, b, l, e⟩ := F.exists_Γ (perm F.g A)
    obtain ⟨B, rfl⟩ : ∃ X, perm F.g X = B := ⟨_, perm_perm_inv _ B⟩
    rw [e, k, Emb.le_iff]; exact F.frame.le_Γ ⟨F.off_perm.1 o, (subbundle_perm_iff _).1 b⟩ (by simpa using l)

theorem rk_Γ (h : F.Off A) : F.width * rk (F.Γ A) = h0 ⊥ A F.width := by
  have o : F.Off (peak A F.width) := ⟨c.alg_peak h.1 _, on_peak h.2 _⟩
  rw [F.Γ_eq_sec o (subbundle_peak ..) (peak_le ..) (h0_peak A le_rfl), F.rk_sec o (subbundle_peak ..), h0_peak A le_rfl]

theorem rk_σ_van (σ : Sections c.C c.A) (d : σ.Dom (sheaf B)) (b : Bdl B) {J} (r : c.Regular J) {k : ℕ} (l : w ≤ k) :
    rk (σ.Γ k (sheaf B) ⊓ (σ.van k J).left ι ⊓ (σ.T k w).left ι) = h0 ⊥ B (w - ∫ v, J v) := by
  obtain ⟨S, cS, o⟩ := exists_on B
  obtain ⟨I, dom, t, off⟩ := Vanishing.exists_dom σ r cS
  obtain p | p := le_total w 0
  · simp [σ.T_eq_bot p, h0_of_nonpos B (sub_nonpos.2 (p.trans (MeasureTheory.integral_nonneg_of_ae t.nonneg)))]
  have a n {X : L.Sub ι} (o : On S X) := (Lies.apart_compl (lies_sheaf o) (off n)).symm
  have lim : Tendsto (fun n => σ.Γ k ((I n).pow ι)) atTop (𝓝 ((σ.van k J).left ι)) := by
    convert tendsto_left (κ := ι) (((continuous_comap (.pull Prod.fst)).tendsto _).comp (σ.vanLaws.tendsto dom t k)) using 2 with n
    · ext; simp [σ.mem_Γ_pow (dom n)]
    · ext; simp
  replace lim : Tendsto (fun n => H0 ⊥ (I n • sheaf B) w) atTop (𝓝 (rk (σ.Γ k (sheaf B) ⊓ (σ.van k J).left ι ⊓ (σ.T k w).left ι))) :=
    ((continuous_rk.tendsto _).comp ((tendsto_const_nhds.inf_nhds lim).inf_nhds tendsto_const_nhds)).congr fun n => by
      rw [smul_sheaf (a n o), ← σ.rk_inf_T (Class.inf _ d (Class.pow _ (dom n))) p l, σ.Γ_inf k d (Class.pow _ (dom n))]; rfl
  apply le_antisymm
  · refine le_of_tendsto_of_tendsto' lim (by simpa using ((t.H0 (∫ v, J v)).const_mul (rk B)).add_const (h0 ⊥ B (w - ∫ v, J v))) fun n => ?_
    have := H0_product_le (I n) (sheaf B) (∫ v, J v) (w - ∫ v, J v)
    rw [← H0_reindex (.punitProd ι) bot_le, ← smul_def, reindex_bot, add_sub_cancel, H0_bot_sheaf b, sat_sheaf b] at this
    nlinarith [rk_le_one (sat (I n)), h0_bot_nonneg B (w - ∫ v, J v)]
  · have x := subbundle_peak B (w - ∫ v, J v); have le := sheaf_mono b (peak_le B (w - ∫ v, J v)); have oX := on_peak o (w - ∫ v, J v)
    rw [h0_eq_peak]; generalize peak B (w - ∫ v, J v) = X at *
    refine le_trans (le_of_eq (by ring)) (le_of_tendsto_of_tendsto' (((t.cork.const_sub 1).mul_const (w * rk X - ht X)).sub (t.height.const_mul (rk X))) lim
      fun n => le_trans (le_of_eq ?_) (le_H0 bot_le (smul_le_smul_right (a n o) le) w))
    rw [rk_smul (a n oX), height_smul (a n oX)]; simp [x, Places.sheafCorank]; ring

theorem van_eq_pack (J) : F.factor.van J = pack F.Φ (perm F.g (c.σ.van F.n (Subtype.val J))) := Hom.map_pack _

theorem rk_Γ_van (h : F.Off A) (l : w ≤ F.width) (J) :
    F.width * rk (F.Γ A ⊓ (F.factor.van J ⊓ F.T w).pow ι) = h0 ⊥ A (w - c.square.degree J) := by
  have o : F.Off (peak A F.width) := ⟨c.alg_peak h.1 _, on_peak h.2 _⟩
  have b := subbundle_peak A F.width
  rw [← F.Γ_peak h, ← h0_peak A ((sub_le_self _ (c.square.degree_nonneg J)).trans l)]
  generalize peak A F.width = B at o b
  have s := F.disjoint_S.subset_compl_left
  rw [F.sections_eq_factorSubspace o b, pow_inf, van_eq_pack, T_eq_pack, ← place_left_eq_pack, ← place_left_eq_pack, ← inf_assoc, ← place_inf₂, ← place_inf₂, F.rank_place (Class.inf _ (Class.inf _ (F.off_σ o.2)
    (Class.left _ (On.mono (On.image (c.σ.vanLaws.on ..) F.g) s))) (Class.left _ (On.mono (F.σ.on_T ..) s)))]
  obtain ⟨B, rfl⟩ : ∃ X, perm F.g X = B := ⟨_, perm_perm_inv _ B⟩
  rw [off_perm] at o
  rw [σ_Γ, h0_perm']
  refine .trans ?_ (rk_σ_van c.σ (c.σ.dom_sheaf o.1 (On.mono o.2 F.frame.sub_σ)) ((subbundle_perm_iff _).1 b) J.2 l)
  simp only [σ, Sections.copy_T, ← Lax.map_left, ← Hom.map_inf, Emb.rk_eq]

theorem rk_Γ_T (h : F.Off A) (l : w ≤ F.width) : F.width * rk (F.Γ A ⊓ (F.T w).pow ι) = h0 ⊥ A w := by simpa using F.rk_Γ_van h l 0

theorem rk_map_Γ_le (h : F.Off A) (f : Mat ι κ) : rk ((F.Γ A).map f) ≤ rk (A.map f) :=
  (rk_mono (F.Γ.map_le A f)).trans (le_of_mul_le_mul_left ((F.rk_Γ (Class.map _ h)).trans_le (h0_bot_le' _ F.width_pos.le)) F.width_pos)

theorem le_rk_map_Γ (h : F.Off B) (b : Bdl B) (f : Mat ι κ) : rk (B.map f) ≤ rk ((F.Γ B).map f) + ht B / F.width := by
  have k := (F.rk_Γ (F.Off.inf h (F.Off.comap (f := f) F.Off.bot))).trans_le (h0_bot_le' _ F.width_pos.le)
  rw [Γ_inf, Γ_comap, Lax.map_bot] at k; rw [← sub_le_iff_le_add', le_div_iff₀ F.width_pos]
  linear_combination k + le_h0_bot b le_rfl F.width - F.rk_Γ h + F.width * (rk_exact f B - rk_exact f (F.Γ B))

theorem Γ_sup_pow {Q : L.Sub Unit} (h : F.Off A) (q : c.C Q) (o : On F.sitesᶜ Q) (i : Indep A Q) : F.Γ (A ⊔ Q.pow ι) = F.Γ A ⊔ Q.pow ι := by
  have n := c.C.neutral q
  have s : IsSubbundlePair Q ⊤ := ⟨n.1, Class.top _, le_top⟩
  have j : Indep (F.Γ A) Q := let ⟨_, a, x⟩ := i; On.indep_compl (F.on_Γ Set.subset_union_left (On.inr a)) (Set.compl_union .. ▸ On.inter o x)
  refine (F.eq_of_le (by simpa [F.Γ_const q o] using F.Γ.sup_le A (Q.pow ι)) (le_of_forall_pos_le_add fun ε p => ?_)).symm
  obtain ⟨b, near⟩ := exists_hp_le A F.width p
  have h₁ := h0_subadd' (isSubbundlePair_bot (Bdl.pow (κ := ι) n.1)) (bot_le (a := A ⊔ Q.pow ι)) F.width
  have h₂ := SmoothingHypothesisPrice.pow c.prices s i.symm (by simp) (le_sup_right (a := A)) (by simp) b 0 F.width
  rw [inf_eq_right.2 le_sup_right, sup_right_idem] at h₁; grw [h0_bot_le' (Q.pow ι) F.width_pos.le, rk_pow] at h₁
  simp [h0_neutral n (Class.top _) le_top, sup_comm _ A] at h₂
  rw [F.rk_Γ (F.Off.sup h (F.Off.pow ⟨c.alg_of_const q, o⟩)), rk_sup_pow j]; rw [← F.rk_Γ h] at near
  nlinarith [rk_nonneg Q, rk_le_one Q]

theorem exc_sections_upper_semicontinuous (h : F.Off A) {ε : ℝ} (p : 0 < ε) : ∃ δ > 0, ∀ B, F.Off B → exc B A ≤ δ → exc (F.Γ B) (F.Γ A) ≤ ε := by
  have p := half_pos (mul_pos F.width_pos p)
  obtain ⟨b, near⟩ := exists_hp_le A F.width p
  obtain ⟨δ, q, l⟩ := exists_pos_mul_lt p |b|
  refine ⟨δ, q, fun B o e => (excess_mono₃ (F.Γ.mono (le_sup_left : B ≤ B ⊔ A)) le_rfl).trans (le_of_mul_le_mul_left ?_ F.width_pos)⟩
  rw [excess_of_ge₂ (F.Γ.mono le_sup_right), mul_sub, F.rk_Γ h, F.rk_Γ (F.Off.sup o h)]
  grw [h0_le_hp b (B ⊔ A), hp_le_hp_add_mul_exc b _ A, excess_sup_le₂, e, excess_self₃]; linarith

theorem tendsto_Γ {β : Type*} {l : Filter β} {B : β → L.Sub ι} (h : ∀ i, F.Off (B i)) (le : ∀ i, A ≤ B i) (t : Tendsto B l (𝓝 A)) :
    Tendsto (fun i => F.Γ (B i)) l (𝓝 (F.Γ A)) := by
  obtain rfl | _ := l.eq_or_neBot
  · exact tendsto_bot
  have o : F.Off A := ((c.closed_alg ι).inter (On.closed F.sitesᶜ ι)).mem_of_tendsto t (.of_forall h)
  refine Metric.tendsto_nhds.2 fun ε p => ?_
  obtain ⟨δ, q, k⟩ := F.exc_sections_upper_semicontinuous o (half_pos p)
  filter_upwards [Metric.tendsto_nhds.1 t δ q] with i near
  rw [dist_eq_excess_add_excess, excess_eq_zero₂.2 (F.Γ.mono (le i))]; linarith [k _ (h i) ((excess_le_dist₂ ..).trans near.le)]

theorem Γ_preimage {f : L.Map κ ι} (h : c.C f.graph) (o : On F.sitesᶜ f.graph) (A : L.Sub ι) : F.Γ (f.preimage A) = f.preimage (F.Γ A) := by
  have e : f.graph ⊓ (f.preimage A).comap .fst = f.graph ⊓ A.comap .snd := by ext; simp +contextual [Lin.Map.mem_graph]
  replace e := congrArg (F.Γ ·) e
  simp only [Γ_inf, Γ_comap, F.Γ_const h o] at e
  ext x; simpa [Lin.Map.mem_graph] using SetLike.ext_iff.1 e (Sum.elim x (f x))

variable {k : Type} [Field k] [Module k L.M] [Scalars k L] [c.C.toClass.HasScalars k]

@[simp] theorem Sections_scalarComap (f : Matrix ι κ k) (A : L.Sub ι) : F.Γ (A.scalarComap f) = (F.Γ A).scalarComap f := by
  simpa using F.Γ_preimage (c.C.hasMap_ofMatrix f) ((On _).hasMap_ofMatrix f) A

instance : F.Γ.KeepsScalars k := ⟨fun l => (F.Γ.mono l).trans (F.Sections_scalarComap ..).le⟩
instance : F.Off.HasScalars k := ⟨fun a => ⟨c.Alg.scalar a, (On _).scalar a⟩⟩

end GaussianFoundations.Points.Axis
