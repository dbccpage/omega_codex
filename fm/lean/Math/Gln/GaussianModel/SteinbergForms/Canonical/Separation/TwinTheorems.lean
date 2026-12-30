import Gln.GaussianModel.SteinbergForms.Canonical.Separation.ThinFibreGeneration
import Gln.GaussianModel.SteinbergForms.Canonical.CoveringMap.SingleFibreTarget

noncomputable section
namespace SteinbergForms.Canonical.Labels
open GaussianFoundations GaussianFoundations.Galois Maass RankTwoForms ValuedField Lin.Sub Filter Topology Filling PairedFactors FunctionFieldWithConstants
open SteinbergRankThree (Bop)
open Filling.Divisor (deg std)
open Cover (Framed)
open Cover.Lengths (Reads value)
open Cover.Points (toric above productValuationModule ray std_toric)
open Maass.Reduction.ValuationRanks.Valuations (diag diag_apply)

variable {K : Lin} [Tensor K] [ValuedField K] {P : Type} {S U : Set Site} [SteinbergRankThree.Datum] {n : ℕ} [n.AtLeastTwo] {Y : Fibre n K} {D : Filling.Divisor n}
  {G : DimGroup} [MulAction G P] {V : Variety K G P} {pt : Y.Pt → P} (F : Framed Y V pt) {𝓐 : FunctionFieldWithConstants K Y.Pt}

theorem exists_unpack (ample : D.Ample) (cU : U.Countable) (cS : S.Countable) (d : Disjoint (Y.sites ∪ S) U) :
    ∃ (p : Cover.MultipliedEmbedding Y.sites (Y.frame D)) (R : _) (φ : K.Map Unit (Fin (Y.dim D))), F.IsFrame p R ∧ U ⊆ p.sites ∧ Disjoint S p.sites ∧ On Uᶜ p.Q ∧ On R.sites φ.graph ∧
      φ.act (ball 0) = lat (Y.frame D ⊓ p.Q.pow _) ∧ IsCompl R.space φ.ker ∧ (∀ X ≤ Y.frame D, φ.image (p.app X) ≤ X) ∧
      Y.dim D * rk p.Q = 1 ∧ p.map.act (ball 0) ≤ ball 0 ∧ ∀ x ∈ lat (Y.frame D ⊓ p.Q.pow _), sub.onMap φ (sub.onMap p.map x) = x := by
  have : Nonempty (Fin (Y.dim D)) := Fin.pos_iff_nonempty.1 (by simpa using (Y.rk_frame_pos ample).trans_le (rk_le_card _))
  obtain ⟨B⟩ := FilledFibreForms.nonempty_packing (K := K) (ι := Fin (Y.dim D)) ((Y.countable.union cS).union cU)
  let u : K.Map _ Unit := Bop.toMap (.of fun _ => B.u)
  obtain ⟨T, t, ou, ow, oq⟩ := Site.exists_large ((eventually_on u.graph).and ((eventually_on B.map.graph).and (eventually_on (Bop.val B.q).graph)))
  have wu (x) : B.map (u x) = diag _ (Bop.val B.q) x := funext fun i => by
    have : u x = ∑ j, Bop.val (B.u j) fun _ => x j := by ext; simp [u, Bop.toMap_apply]
    simp only [B.map_apply, this, map_sum, diag_apply]
    rw [Fintype.sum_eq_single i fun j ne => by simpa using congr(Bop.val $(B.w_u_ne ne.symm) fun _ => x j), ← B.w_u i]; simp
  have uw (x) : u (B.map x) = x := funext fun _ => by simpa [u, Bop.toMap_apply] using congr(Bop.val $B.sum x ())
  let φ := (Y.act D D 1).comp B.map
  have back {x} (m : x ∈ Y.frame D ⊓ (Bop.val B.q).range.pow _) : φ (u x) = x := by
    rw [Lin.Map.comp_apply, wu, show diag _ (Bop.val B.q) x = x from funext fun i => by
      obtain ⟨z, -, e⟩ := Lin.Map.mem_image.1 (mem_pow.1 m.2 i); simpa [e, diag_apply] using congr(Bop.val $B.q_q z ())]
    obtain ⟨z, -, rfl⟩ := Lin.Map.mem_image.1 m.1; exact congr($((Frames.Acts.one le_rfl).comp_one) z)
  have oQ := Class.HasMap.image B.on_q (Class.top _)
  let p : Cover.MultipliedEmbedding Y.sites (Y.frame D) := ⟨T ∩ (Y.sites ∪ S ∪ U)ᶜ ∪ U, (Bop.val B.q).range, u, (t.mono Set.inter_subset_left).union cU, by grind,
    On.inl (Class.HasMap.image (On.inter oq B.on_q) (Class.top _)), On.inr (On.inl (On.inter ou (FilledFibreForms.on_toMap fun _ => B.on_u))),
    pos_of_mul_pos_right (one_pos.trans_eq B.rank_q.symm) (by simp),
    bot_unique fun x m => by rw [← back m.1, show u x = 0 by simpa using m.2]; simp only [map_zero, zero_mem]⟩
  obtain ⟨R, is⟩ := F.exists_isFrame ample p
  have int : u.act (ball 0) ≤ ball 0 := Bop.act_toMap_le fun _ i => by simpa using B.norm_u i
  have fix (x) (m : x ∈ lat (Y.frame D ⊓ p.Q.pow _)) : sub.onMap φ (sub.onMap u x) = x := by
    have : Y.frame D ⊓ p.Q.pow _ ≤ (φ.comp u - 1).ker := fun x m => by simpa [sub_eq_zero] using back m
    have := sub.mono this (lat_le_sub _ m)
    rw [← preact_sub, mem_preact] at this; simpa [sub_eq_zero] using this
  have onto : φ.act (ball 0) = lat (Y.frame D ⊓ p.Q.pow _) := by
    have := Y.on_frame D; have := on_one (Y := Y) (le_refl D); have := p.on_Q; have := p.disjoint
    refine le_antisymm ?_ fun x m => (mem_act _).2 ⟨sub.onMap u x, int ((mem_act _).2 ⟨x, lat_le_ball _ m, rfl⟩), fix x m⟩
    · rw [← lat_smul_lat, ← img_self, ← act_times (U := p.sites) _ _ _ (by sites), act_comp, lat_smul]
      refine act_mono _ (le_inf (Bop.act_toMap_le fun i _ => by simpa using B.norm_w i) ?_)
      have : B.map.range ≤ p.Q.pow _ := Lin.Map.image_le_iff.2 fun x _ => Lin.Map.mem_preimage.2 <| by
        rw [← uw x, wu]; exact mem_pow.2 fun i => Lin.Map.mem_image.2 ⟨fun _ => B.map x i, trivial, by simp [diag_apply]⟩
      grw [le_sub_span (ball 0), le_top (a := ValuedField.span _), act_sub, show B.map.image ⊤ ≤ _ from this]; simp
  have range (x) : φ x ∈ Y.frame D ⊓ p.Q.pow _ := by rw [← span_lat (_ ⊓ _), ← onto]; simp
  refine ⟨p, R, φ, is, Set.subset_union_right, by simp only [p]; grind, On.mono oQ (by simp), is.sites ▸ Class.HasMap.comp (On.inl (on_one le_rfl))
    (On.inr (On.inl (On.inter ow (FilledFibreForms.on_toMap fun i _ => B.on_w i)))), onto, is.space ▸ ⟨disjoint_iff_inf_le.2 fun x m => ?_, codisjoint_iff_le_sup.2 fun x _ => ?_⟩,
    fun X l => Lin.Map.image_le_iff.2 (Lin.Map.image_le_iff.2 fun x m => Lin.Map.mem_preimage.2 (Lin.Map.mem_preimage.2 ((back ⟨l m.1, m.2⟩).symm ▸ m.1))),
    by simpa using! B.rank_q, int, fix⟩
  · obtain ⟨z, k, rfl⟩ := Lin.Map.mem_image.1 m.1
    rw [← back k, show φ (u z) = 0 from Lin.Sub.mem_bot.1 (Lin.Map.mem_preimage.1 m.2), map_zero]; exact zero_mem _
  exact Lin.Sub.mem_sup.2 ⟨u (φ x), Lin.Map.mem_image.2 ⟨_, range x, rfl⟩, _, Lin.Map.mem_preimage.2 (by rw [map_sub, back (range x), sub_self]; exact zero_mem _), add_sub_cancel ..⟩

theorem exists_pack (dim : G.m + 1 = n) (ample : D.Ample) (cU : U.Countable) (cS : S.Countable) (d : Disjoint (Y.sites ∪ S) U) {v} (e : F.width (deg D) = v) :
    ∃ p : (Framed.target Y V pt dim).Pack v D, U ⊆ p.sites ∧ Disjoint S p.sites ∧ On Uᶜ p.Q ∧ 0 < rk p.Q ∧ p.R.unit = F.degree * rk p.Q ∧
      ∀ ψ y, p.φ.image (p.Z ψ y) ≤ kern F D ψ y := by
  obtain ⟨p, R, φ, is, l, off, o, oφ, onto, compl, back, -⟩ := exists_unpack F ample cU cS d
  have s : Y.sites ⊆ R.sites := by simp [is.sites]
  refine ⟨⟨Framed.stalk R, p.sites, p.Q, φ, ⟨R, ⟨is.mem, is.algebraic ample⟩, rfl⟩, is.width.trans e, p.disjoint, is.sites, p.on_Q, oφ, onto, compl,
    R, rfl, is.mem, is.algebraic ample, s, fun E => ⟨Class.HasMap.comp (On.mono (Y.gauss.on_jet ..) s) oφ, fun N ψ a d f f' => ?_⟩⟩, l, off, o, p.pos, is.unit, fun ψ y => ?_⟩
  · grw [is.diagonal a d ⟨ample, f.small, is.width ▸ f.wide⟩ f', Lin.Map.image_comp, back (Cover.mixed ..) inf_le_left]
    exact Lin.Map.image_le_iff.2 (inf_le_of_right_le (iInf_le _ E))
  exact Lin.Map.image_le_iff.2 (sup_le ((is.K ..).trans_le (Lin.Map.image_le_iff.1 ((back _ (F.le ..)).trans (le_kern ..)))) (Lin.Map.preimage_mono _ bot_le))

theorem untrapped {dim : G.m + 1 = n} {σ : Scales} (W : Wide (Framed.target Y V pt dim) σ.div) (width : ∀ w, F.width (deg (σ.div (n := n) w)) = w)
    (funs : ∀ {ι : Type} [Finite ι] {A : Y.Pt → K.Sub ι}, 𝓐.Mem A → (Framed.target Y V pt dim).IsFun A) (units : HasUnits Y 𝓐) : Untrapped F 𝓐 := by
  have onto {w} (a : (std n w).Ample) : ∃ v : Width, v.Pos ∧ std n w = σ.div v :=
    ⟨fun k => w (σ.swap⁻¹ k) / σ.scale (σ.swap⁻¹ k), fun k => div_pos (by simpa using a _) (σ.pos _), congrArg _ (by simp [mul_div_cancel₀ _ (σ.pos _).ne'])⟩
  refine ⟨fun {w} a θ one ε p => ?_, fun {w U θ ε κ _ A H N} => ?_, units⟩
  · obtain ⟨v, pos, e⟩ := onto a
    rw [e] at a ⊢
    have θ₀ := one_pos.trans_le one
    have := F.degree_pos
    obtain ⟨C, c, B⟩ := W.generates pos (show 0 < ε / 2 / θ by positivity)
    refine ⟨ε / 2 * F.degree / C, by positivity, fun I i small => ?_⟩
    obtain ⟨U, -, u, o⟩ := Lies.exists_countable (show Lies .univ I by simp)
    obtain ⟨q, l, -, oQ, r, unit, k⟩ := exists_pack F dim a (u.mono (Set.sdiff_subset (t := Y.sites))) Set.countable_empty (by grind) (width v)
    have := q.sites_eq; have := q.on_Q; have := q.disjoint; have := Y.on_frame (σ.div v)
    have int := q.onto.trans_le (lat_le_ball _)
    have e {N} (o : Lies (Y.sites ∪ U) N) : dep θ (q.φ.act (ball 0)) N = rk q.Q * dep θ (lat (Y.frame _)) N := by
      rw [← dep_inf_pow (U := (Y.sites ∪ U)ᶜ) (by sites), q.onto, ← lat_inf_sub]; simp
    filter_upwards [B θ one q, (Scales.reader q v).thin] with ψ B fit
    replace B := B (ball 0 ⊓ q.φ.submodulePreimage (ball θ ⊔ I)) inf_le_left (Class.inf _ (by simp) (lies_preact q.on_φ))
    refine le_of_mul_le_mul_left ((Weight.const_mul ..).ge.trans ((Y.gauss.mean.mono
      (g := fun y => θ * (q.R.unit * ψ.area) - dep θ (ball 0 ⊓ q.φ.submodulePreimage (ball θ ⊔ I)) (sub (q.Z ψ y))) fun y => ?_).trans ?_)) r
    · have := on_kern F (σ.div v) ψ y
      rw [← show exc ⊤ (q.Z ψ y) = q.R.unit * ψ.area from (Scales.reader q v).excess_top_Z_eq_unit_mul_area fit.1 y, ← dep_ball θ₀.le,
        dep_split (inf_le_left (b := q.φ.submodulePreimage (ball θ ⊔ I))) inf_le_left (sub _), add_sub_cancel_right]
      grw [← dep_image_le int le_rfl, act_sup, act_sub, k, act_inf_preact, inf_le_right, sup_assoc, dep_sup_ball, e (by sites),
        dep_le_of_le ((ball_le_kern F _ ψ y).trans (sup_le_sup_left (le_sup_of_le_right le_sup_right) _)) (lat_le_ball _)]
    have : dep θ (ball 0) (ball 0 ⊓ q.φ.submodulePreimage (ball θ ⊔ I)) = rk q.Q * dep θ (lat (Y.frame _)) I := by
      rw [← e (Lies.inr o), dep_act int le_rfl, dep_eq le_rfl, dep_eq le_rfl, inf_comm, ← sup_inf_assoc_of_le _ (ball_le_ball θ₀.le), len_inf']
    grw [Weight.map_sub, mean_const, ← B, this, small, unit]
    exacts [by unfold ν; field_simp; linarith, ψ.area_nonneg]
  intro M a
  obtain ⟨v, pos, e⟩ := onto a
  revert M a; rw [e]
  intro M a one mem weighs u d o oM i jets lt
  have θ₀ := one_pos.trans_le one
  obtain ⟨q, -, off, -, r, unit, k⟩ := exists_pack F dim a Set.countable_empty u (by simp) (width v)
  have := q.sites_eq; have := q.on_Q; have := q.disjoint; have := q.on_φ
  obtain ⟨E, T⟩ := W.transfer (F.packs dim fun w p => ⟨fun k => by simpa [Scales.div] using mul_pos (σ.pos k) (p _), width w⟩) q (funs mem)
    (ε := (ε - Y.gauss.mean fun y => dep θ (H y) (sub (A y))) / θ) (by have := sub_pos.2 lt; simp only [dist_self, mean_const]; positivity) u (by grind) (o · |>.1) one (div_pos (sub_pos.2 lt) θ₀)
  have int : (wide κ q.φ).act (ball 0) ≤ ball 0 := by grw [wide_ball, q.onto, lat_le_ball]; simp
  filter_upwards [T] with ψ T
  replace T := T (M := ball 0 ⊓ (wide κ q.φ).submodulePreimage M) weighs (o · |>.2) inf_le_left (Class.inf _ (by simp) (lies_preact (on_wide (On.inl q.on_φ)))) (by
    grw [← jets E, show wide κ ((Y.gauss.jet _ E).comp q.φ) = ((Y.gauss.jet _ E).right κ).comp (wide κ q.φ) by ext; simp [wide_apply], act_comp, act_inf_preact, inf_le_right])
  refine le_of_mul_le_mul_left ((Weight.const_mul ..).ge.trans ((Y.gauss.mean.mono fun y => ?_).trans (T.trans_eq (by rw [unit, ν]; field_simp; ring)))) r
  have := on_kern F (σ.div v) ψ y; have := (o y).1
  rw [← dep_inf_pow q.on_Q]
  refine le_trans (dep_mono ?_ ?_) (dep_image_le int inf_le_left)
  · rw [act_inf_preact, wide_ball, q.onto, ← lat_inf_sub, right_inf]
    exact le_inf (inf_le_inf i fun x => by simp) inf_le_left
  rw [Hom.map_sup, act_sup, act_wide q.on_φ, act_sub, show (sub (kern F (σ.div v) ψ y)).right κ = sub ((kern F _ ψ y).right κ) by simp]
  exact sup_le_sup (by simpa using product_le_left_span (sub (A y)) (q.φ.act (ball 0))) (sub.mono (Lin.Map.image_le_iff.2 fun x m =>
    Lin.Map.mem_preimage.2 (mem_right.2 fun j => k ψ y (Lin.Map.mem_image.2 ⟨_, mem_pow.1 m j, by simp [wide_apply]⟩))))

end SteinbergForms.Canonical.Labels
