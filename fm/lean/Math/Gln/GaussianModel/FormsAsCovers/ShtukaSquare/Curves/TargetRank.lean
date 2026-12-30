import Gln.GaussianModel.AllRanks.Base.Kernels
namespace FormsAsCovers.Blur.Curves
open Grand Grand.Base GaussianFoundations GaussianFoundations.Galois Lin.Sub Maass Filter Topology
open Maass.Descent (HalfOscillationLe)

section
variable {Ω L : Lin} [Tensor Ω] [Complete Ω] [World L] {G : HaarGroup} {P : Type} [MulAction G P] [Points G P] {C : Curve Ω G P} {v : C.Var} {H : General v L}
  {w m μ κ η δ ε t : ℝ} {T : Frame Ω G P} {A : Ω.Sub Unit} {α : Profile G} {ι : Type} [Finite ι] {𝓑 : Set (Ω.Sub ι)} {B : Ω.Sub ι} [IsRich Ω]

variable (H) in
theorem eventually_tilt (w0 : 0 < w) (p : 0 < η) (μ0 : 0 < μ) (κ0 : 0 ≤ κ) (t1 : 1 ≤ t) : ∀ᶠ α : Profile G in thin G, ∀ {m A T},
    Follows v w m (η * (α.mass / w)) α A T → Sharp v w m η A → HasBoundedHeightMinimisers H μ m κ η A → ∃ S : Set Site, S.Countable ∧ ∀ {B : Ω.Sub Unit}, On Sᶜ B →
      TargetLe v B (t * w) → HalfOscillationLe v B α (η * α.mass) → tiltHt μ (H.emb (v.Γ T B)) ≤ 256 * t * (H.gauge μ B + κ * (1 - rk B)) + (κ + 304 * (1 + t) * μ) * η := by
  filter_upwards [eventually_relations v w0 p] with α rel m A T f sharp ⟨S, cS, oA, cheap⟩
  obtain ⟨U, cU, rel⟩ := rel f
  refine ⟨S ∪ U ∪ T.sites, (cS.union cU).union T.countable, fun {B} o x osc => ?_⟩
  have t0 := zero_le_one.trans t1
  have m0 := f.pos
  have oB : On Sᶜ B := On.mono o (by grind)
  obtain ⟨R, cR, near, rank, share⟩ := rel (On.mono o (by grind)) t0 x osc
  obtain ⟨Λ, ⟨lo, hi⟩, K, cK, cost, tilt⟩ := cheap B x.1.1 oB (8 * (1 + t)) (by linarith)
  have Λ0 : 0 ≤ Λ := by linarith
  have s0 := exc_nonneg K (A ⊔ B)
  have tη := mul_nonneg t0 p.le
  have h₁ : 8 * (1 + t) * (m * exc K (A ⊔ B)) ≤ rk K - rk R + 80 * (1 + t) * η := by
    linear_combination cost + rawHull_le (N := ⊤) (A := A ⊔ B) (mul_nonneg Λ0 m0.le) cR + excess_top_unit₂ R + Λ * share + 3 * η * hi + m * exc K (A ⊔ B) * lo
  have h₂ : exc K R ≤ 15 * (1 + t) * η + 4 * (1 + t) * (m * exc K (A ⊔ B)) := by
    have e := v.rk_Γ f.whole.mem ⟨x.1.1, On.mono o (by grind)⟩
    rw [f.whole.unit, f.whole.width] at e
    linear_combination ((sharp t0 x).trans_eq (pairHull_eq (On.indep_compl oA oB))).trans (rawHull_le (by positivity) (v.const.sup cK cR)) + excess_top_unit₂ (K ⊔ R) +
      4 * (1 + t) * (m * excess_sup_le₂ K R (A ⊔ B) + share) + exc.eq_def K R + rank - e + 2 * tη
  have h₃ : dist K (v.Γ T B) ≤ 304 * (1 + t) * η := by
    linarith [dist_eq_two_mul_excess K (v.Γ T B), excess_triangle₄ K R (v.Γ T B), excess_triangle₄ K R ⊥, excess_bot₂ K, excess_bot₂ R, show 0 ≤ (1 + t) * (m * exc K (A ⊔ B)) by positivity]
  have r0 := sub_nonneg.2 (rk_le_one B)
  have g0 := (H.isGauge μ0).nonneg B
  linear_combination (H.isConvex_tilt μ0.le ⊤).le_add ⟨v.const_Γ T B, le_top⟩ ⟨cK, le_top⟩ + tilt + μ * (h₃ + dist_comm (v.Γ T B) K) +
    128 * (H.gauge μ B + κ * (1 - rk B)) * t1

theorem exists_accuracy {k : SubField Ω} (r : k.Rich) (le : k ≤ neutralConstants H) (u : UniformlyNearlyConstantOnCells v 𝓑) (w0 : 0 < w) (μ0 : 0 < μ) (κ0 : 0 ≤ κ) (t1 : 1 ≤ t) (p : 0 < ε) :
    ∃ η > 0, ∀ᶠ α : Profile G in thin G, ∀ {m A T}, Follows v w m (η * (α.mass / w)) α A T → Sharp v w m η A → HasBoundedHeightMinimisers H μ m κ η A → ∀ g, ∀ B ∈ 𝓑, ∀ s,
      On (T.move g).sitesᶜ B → TargetLe v B (t * w) → H.Le (H.tilt μ B) s → tiltHt μ (H.emb (v.Γ (T.move g) B)) ≤ 256 * t * (2 * s + κ * (Nat.card ι - rk B)) + ε := by
  obtain ⟨η, η0, small⟩ := exists_pos_mul_lt p (Nat.card ι * (κ + 304 * (1 + t) * μ))
  refine ⟨η, η0, ?_⟩
  filter_upwards [eventually_tilt H w0 η0 μ0 κ0 t1, u η η0, thin_mass_pos] with α tilt osc pos m A T f sharp cheap g B mem s o x size
  obtain ⟨S, cS, tilt⟩ := tilt f sharp cheap
  obtain ⟨τ, oB⟩ := exists_on_compl (cS.union T.countable) B
  have t0 := zero_le_one.trans t1
  have oT : On T.sitesᶜ (perm τ B) := On.mono oB (by simp)
  replace size := (H.size_of_tilt x.1.1 μ0 size).perm τ
  replace osc := (osc B mem).perm x.1 pos τ
  replace x := x.perm τ
  rw [← perm_inv_perm τ B] at o ⊢
  rw [tilt_Γ_copy oT o]
  clear o mem
  generalize perm τ B = B at *
  cases isEmpty_or_nonempty ι
  · have := size.size_nonneg
    have := sub_nonneg.2 (rk_le_card (perm τ⁻¹ B))
    rw [show v.Γ T B = ⊤ from rk_eq_card.1 ((rk_le_card _).antisymm (by simp)), tiltHt_neutral μ0.le (by simp)]; positivity
  obtain ⟨U, cU, oU⟩ := exists_on B
  have cR := (cS.union T.countable).union cU
  obtain ⟨Φ, p, kΦ, oΦ⟩ : ∃ Φ : Ω.Sub (ι ⊕ Unit), IsPacking Φ ∧ k Φ ∧ On (S ∪ T.sites ∪ U)ᶜ Φ :=
    let ⟨Φ, p, c⟩ := r.packings ι; let ⟨g, o⟩ := exists_on_compl cR Φ; ⟨_, p.perm g, by simpa, o⟩
  obtain ⟨E, kE, oE, compl⟩ := r.exists_isCompl_off (le_baseConstantPart (k.packBase kΦ)) cR ((On _).packBase oΦ)
  have ⟨c, n⟩ := le kΦ
  have ⟨cQ, nQ⟩ := le (k.packBase kΦ)
  have ⟨cE, nE⟩ := le kE
  have b := (v.const_iff.1 c).1
  have cΓ := v.const_Γ T B
  have i := On.indep_compl (On.inr oU) oΦ
  have oΓ : On (S ∪ T.sites ∪ U) (v.Γ T B) := On.mono (v.on_Γ T oU) (Set.union_subset_union_left _ Set.subset_union_right)
  have oΦ' : On (S ∪ T.sites)ᶜ Φ := On.mono oΦ (Set.compl_subset_compl.2 Set.subset_union_left)
  have oΦT : On T.sitesᶜ Φ := On.mono oΦ' (by simp)
  have osc₀ : HalfOscillationLe v Φ α 0 := fun T m o => by simp [Frame.jets, Frame.mark, v.Γ_const m c o, excess_eq_zero₂.2 (le_sup_right (b := Φ ⊓ _))]
  have h₁ := tilt (On.mono ((On _).pack oΦ' oB) (by simp)) (targetLe_pack p c x i)
    (((osc₀.inf b pos (osc.comap x.1 pos .fst) (v.Subbundle₃.comap x.1)).map (v.Subbundle₃.inf b (v.Subbundle₃.comap x.1)) pos .snd).mono (by simp))
  have h₂ : H.Size (pack Φ (B ⊓ (packBase Φ).pow ι)) _ _ := ((General.Size.neutral c n).inf ((size.inf_pow cQ nQ i.base).comap .fst)).map .snd
  have h₃ := tiltHt_inf_pow μ0.le nQ nE (.of_eq (by simp [← H.emb.map_inf cQ cE, compl.inf_eq_bot]) (by simp [← H.emb.map_sup cQ cE, compl.sup_eq_top]))
    (On.indep_compl (H.emb.on cΓ oΓ) (H.emb.on cQ ((On _).packBase oΦ))) (On.indep_compl (H.emb.on cΓ oΓ) (H.emb.on cE oE))
  have cP := v.const.pack c cΓ
  have h₄ : tiltHt μ (H.emb (unpack Φ (pack Φ (v.Γ T B)))) ≤ tiltHt μ (H.emb (pack Φ (v.Γ T B))) := Theta.tiltHt_le_of_size μ0.le fun z => by
    rw [unpack, H.emb.map_map _ (v.const.inf c (v.const.comap cP)), H.emb.map_inf c (v.const.comap cP), H.emb.map_comap _ cP, inf_comm]
    exact ((z.comap _).inf_neutral n).map _
  rw [p.packs.unpack_pack, H.emb.map_inf cΓ (v.const.pow cQ), H.emb.map_pow cQ, h₃, H.emb.rk_eq cQ,
    f.whole.Γ_pack p c x.1 oT oΦT i (On.indep_compl oΓ oΦ)] at h₄
  rw [p.packs.pack_inf_base] at h₂
  have n0 : (0 : ℝ) < Nat.card ι := Nat.cast_pos.2 Nat.card_pos
  grw [h₁, H.gauge_le μ0.le (h₂.le μ μ0.le), p.rk_base, inv_mul_le_iff₀ n0] at h₄
  grw [h₄, ← small]
  exact le_of_eq (by rw [p.rk_pack i, Emb.rk_eq]; field_simp; ring)

variable (H) in
def IsSharp (c w : ℝ) {I : Type*} (l : Filter I) (T : I → Frame Ω G P) : Prop :=
  ∀ ⦃ι : Type⦄ [Finite ι] ⦃𝓑 : Set (Ω.Sub ι)⦄ ⦃t Λ ε : ℝ⦄, UniformlyNearlyConstantOnCells v 𝓑 → 1 ≤ t → 0 < Λ → 0 < ε → ∀ᶠ i in l, ∀ B ∈ 𝓑, ∀ s,
    On (T i).sitesᶜ B → TargetLe v B (t * w) → H.Le (H.tilt Λ B) s → tiltHt Λ (H.emb (v.Γ (T i) B)) ≤ c * t * (s + w * (Nat.card ι - rk B)) + ε

end

section
variable {Ω : Lin} [Tensor Ω] [Complete Ω] {G : HaarGroup} {P : Type} [MulAction G P] [Points G P] {C : Curve Ω G P} {v : C.Var}
  {φ : Flow v} {𝓗 : Set (View φ)} {E : Ω.Sub Unit}

def IsSatisfied₂ (r : Request 𝓗 E) (T : Frame Ω G P) : Prop := ∀ T', r.view.Takes r.width T T' → ∀ B ∈ r.𝓑, ∀ s, On T'.sitesᶜ B →
  TargetLe r.view.var B (r.t * r.w) → r.view.height.Le (r.view.height.tilt r.μ B) s →
    tiltHt r.μ (r.view.height.emb (r.view.var.Γ T' B)) ≤ 10000 * (1 + r.s / v.ht E) * r.t * (s + r.w * (Nat.card r.ι - rk B)) + r.ε

variable [IsRich Ω] (full : C.IsFull) (dense : ∀ X : Ω.Sub Unit, v.field X → ∀ ε > 0, ∃ Y, v.Subbundle₃ Y ∧ dist Y X ≤ ε ∧ ∀ h ∈ 𝓗, ∃ s, h.Tame Y s)
  (b : v.Subbundle₃ E)
include full dense b

theorem exists_whole_isSatisfied (pos : 0 < v.ht E) (𝓡 : Finset (Request 𝓗 E)) : ∃ T, Whole v 1 T ∧ ∀ r ∈ 𝓡, ∀ g, IsSatisfied₂ r (T.move g) := by
  classical
  have s0 (r : Request 𝓗 E) : 0 ≤ r.s := one_mul r.s ▸ (r.tame.size one_pos).size_nonneg
  have κ0 (r : Request 𝓗 E) : 0 ≤ r.w + 2 * (2 * r.w * r.s / v.ht E) := by have := r.width; have := s0 r; positivity
  choose k le rich using fun r : Request 𝓗 E => r.view.exists_neutral
  choose η η0 serve using fun r => exists_accuracy (rich r) (le r) r.thick r.width r.price (κ0 r) r.one_le r.error
  obtain ⟨α, α0, serve⟩ := (thin_mass_pos.and (𝓡.eventually_all.2 fun r _ => eventually_smul (serve r) r.width)).exists
  obtain ⟨δ, δ0, small⟩ := (𝓡.eventually_all.2 fun r _ => eventually_le_nhds (mul_pos (η0 r) α0)).exists_gt
  choose A field m m0 two sharp ample views using fun i : Finset (Ω.Sub Unit) × ℕ => exists_system (fun r : 𝓡 => r.1.view) (fun r => r.1.width) (fun r => r.1.price)
    (fun X x ε p => (dense X x ε p).imp fun _ h => ⟨h.1, h.2.1, fun r => h.2.2 _ r.1.mem⟩) b pos (fun r => r.1.tame) (ε := (1 / (i.2 + 1)) ^ 2) (by positivity) i.1
  obtain ⟨T₀, h₀⟩ : ∃ T, Whole v 1 T := let ⟨T, m, w, u, _⟩ := v.exists_frame_unit full one_pos one_pos (by simp) Set.countable_empty
    ⟨T, m, w, rk_eq_card.1 (by simp [T.rk_K, w, u])⟩
  obtain ⟨S, cS, inf, sub⟩ : ∃ S : Set Site, S.Countable ∧ S.Infinite ∧ T₀.sites ⊆ S :=
    let ⟨S, _, c, i⟩ := (Set.infinite_univ (α := Site)).exists_subset_countable_infinite; ⟨_, c.union T₀.countable, i.mono (by simp), by simp⟩
  have into (i) : ∃ g, On S (perm g (A i)) :=
    let ⟨_, c, o⟩ := exists_on (A i); let ⟨g, _, h⟩ := Copying.exists_into (Ω := Ω) Set.countable_empty c inf (by simp); ⟨g, by simpa using (h o).1⟩
  choose g into using into
  have t := tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ) |>.comp (tendsto_snd (f := (atTop : Filter (Finset (Ω.Sub Unit)))))
  let N : Net v _ := ⟨atTop ×ˢ atTop, S, _, m, _, cS, into, fun _ => by dsimp; positivity, m0, t, fun i B b p x => by simpa using sharp i p x,
    fun {B} b => (tendsto_fst.eventually (eventually_ge_atTop {B})).mono fun i l Λ p => by simpa using ample i B (by simpa using l) b.1 Λ p⟩
  have : N.l.NeBot := inferInstanceAs (atTop ×ˢ atTop).NeBot
  obtain ⟨U, hU, dU⟩ : ∃ U, Whole v 1 U ∧ Disjoint S U.sites := let ⟨g, d⟩ := Site.exists_disjoint T₀.countable cS; ⟨_, h₀.move g, d⟩
  obtain ⟨i, ⟨T, hT, d, R, cR, near, share⟩, late⟩ := ((eventually_frame (N := N) ⟨h₀.mem, h₀.width, h₀.top, sub⟩ full (v.subbundle_kernel hU.mem α) U.countable (U.on_K _) dU.symm
    (div_pos δ0 three_pos)).and (𝓡.eventually_all.2 fun r _ => (t.pow 2).eventually_le_const (u := η r) (by simpa using η0 r))).exists
  have f : Follows v 1 (m i) δ α (A i) (T.move (g i)⁻¹) := ⟨hT.move _, m0 i, two i, _, hU.move (g i)⁻¹, (Set.disjoint_image_iff (Equiv.injective _)).2 d,
    perm_inv_perm (g i) (A i) ▸ On.compl (On.image (into i) _) ((Set.disjoint_image_iff (Equiv.injective _)).2 dU.symm), _, v.const.perm_mem (g i)⁻¹ cR,
    by rw [Frame.move_K, v.Γ_move, Emb.excess_hom_eq]; linarith,
    by rw [← (perm (g i)).excess_hom_eq]; simp only [Frame.move_K, Hom.map_sup, perm_perm_inv]; exact share.trans (by linarith)⟩
  refine ⟨_, f.whole, fun r mem τ T' k B x s o target size => ?_⟩
  have w0 := r.width
  replace k := k.moved (f.whole.move τ).mem τ⁻¹
  rw [move_move, inv_mul_cancel, move_one] at k
  obtain ⟨σ, f⟩ := k.follows (ε := η r * ((r.w • α).mass / r.w)) f (field i) (by simpa [w0.le, w0.ne'] using small r mem)
  have h := serve r mem r.w ⟨w0, le_rfl⟩ f ((views i ⟨r, mem⟩).1.mono (late r mem)) ((views i ⟨r, mem⟩).2.mono (κ0 r) (late r mem)) (σ * τ⁻¹)⁻¹ B x s
  rw [move_move T', move_move, inv_mul_cancel, move_one] at h
  have t0 := zero_le_one.trans r.one_le
  have z := size.nonneg fun _ => tiltHt_nonneg r.price.le _
  have := s0 r
  have := sub_nonneg.2 (rk_le_card B)
  have e : 0 ≤ r.t * (9488 * s + 9744 * r.w * (Nat.card r.ι - rk B) + r.s / v.ht E * (10000 * s + 8976 * r.w * (Nat.card r.ι - rk B))) := by positivity
  linear_combination h o target size + e

theorem exists_base (n : ¬v.const E) : ∃ l ≤ fresh v, l.NeBot ∧ ∀ h ∈ 𝓗, ∀ s, h.Tame E s → h.IsBase (10000 * (1 + s / v.ht E)) l id ∧
    ∀ w (p : 0 < w) T', (∀ᶠ T in l, h.Takes p T (T' T)) → IsSharp h.height (10000 * (1 + s / v.ht E)) w l T' := by
  classical
  have pos := (v.ht_nonneg b).lt_of_ne' fun e => n (v.const_iff.2 ⟨b, e⟩)
  have key (i : Finset (Request 𝓗 E) × Finset {S : Set Site // S.Countable}) : ∃ T, Whole v 1 T ∧ (∀ r ∈ i.1, IsSatisfied₂ r T) ∧ ∀ S ∈ i.2, Disjoint S.1 T.sites :=
    let ⟨T, h, met⟩ := exists_whole_isSatisfied full dense b pos i.1
    let ⟨g, d⟩ := Site.exists_disjoint T.countable (i.2.countable_toSet.biUnion fun S _ => S.2)
    ⟨_, h.move g, fun r m => met r m g, Set.disjoint_iUnion₂_left.1 d⟩
  choose T whole met dis using key
  refine ⟨.map T (atTop ×ˢ atTop), le_inf (tendsto_principal.2 (.of_forall fun i => ⟨(whole i).mem, (whole i).width, (whole i).top⟩))
    (le_iInf fun S => tendsto_principal.2 ((tendsto_fst.comp tendsto_prod_swap |>.eventually (eventually_ge_atTop {S})).mono fun i l => (dis i S (by simpa using l)).symm)),
    inferInstance, fun h mem s tame => ⟨fun w p T' k => ⟨p, ?_, (eventually_map.1 k).mono fun i k => ?_, fun u t1 μ0 ε0 => ?_⟩, fun w p T' k _ _ _ _ _ _ u t1 μ0 ε0 => ?_⟩⟩
  · linarith [div_nonneg (one_mul s ▸ (tame.size one_pos).size_nonneg) pos.le]
  · have x := mul_one w ▸ k.whole (whole i)
    exact ⟨x.mem, x.width, x.top⟩
  · rw [eventually_map] at k ⊢
    filter_upwards [k, tendsto_fst.eventually (eventually_ge_atTop {Request.mk mem tame p u t1 μ0 ε0})] with i k l B m r o x z
    have : 0 ≤ s := one_mul s ▸ (tame.size one_pos).size_nonneg
    exact (met i _ (Finset.singleton_subset_iff.1 l) _ k B m r o x z).trans (by dsimp only; gcongr; exact sub_le_self _ (rk_nonneg B))
  · rw [eventually_map] at k ⊢
    filter_upwards [k, tendsto_fst.eventually (eventually_ge_atTop {Request.mk mem tame p u t1 μ0 ε0})] with i k l
    exact met i _ (Finset.singleton_subset_iff.1 l) _ k

end

theorem exists_sharp {Ω : Lin} [Tensor Ω] [Complete Ω] [IsRich Ω] {n : ℕ} [HasField n] [NeZero n] {P : Type} [MulAction (FarGroup n) P] [Points (FarGroup n) P]
    {C : Maass.Curve Ω (FarGroup n) P} [C.IsLine] {v : C.Var} {φ : Base.Flow v} (gen : φ.Generated) (full : C.IsFull) (f : φ.Pointed) :
    ∃ l ≤ Base.fresh v, l.NeBot ∧ ∀ h : Lens φ, ∃ c, h.IsBase c l id ∧ ∀ w (p : 0 < w) T', (∀ᶠ T in l, h.Takes p T (T' T)) → IsSharp h.height c w l T' := by
  have dense := gen.limit (𝓗 := {h | h.Ready (smooth n)}) dense_smooth (fun _ => id) full
  obtain ⟨E, ⟨b, tame⟩, ne⟩ := exists_of_dense (v := v) fun X x ε p => (dense X x ε p).imp fun _ => and_left_comm.1
  obtain ⟨l, le, z, base⟩ := exists_base full dense b ne
  exact ⟨l, le, z, fun h => let ⟨_, t⟩ := tame _ (h.ready full f); ⟨_, base _ (h.ready full f) _ t⟩⟩

end FormsAsCovers.Blur.Curves
