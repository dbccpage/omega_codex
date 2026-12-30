import Gln.GaussianModel.SteinbergForms.Canonical.Purity.Translates.CoreTranslates
import Gln.GaussianModel.SteinbergForms.Canonical.Purity.Translates.Arrays
import Gln.GaussianModel.SteinbergForms.Canonical.Purity.Translates.Kleiman
import Gln.GaussianModel.SteinbergForms.Canonical.CoveringMap.BoundedSplitting
import Gln.GaussianModel.SteinbergForms.Canonical.LimitFibre.Fibre.FrameNormalisation
import Gln.GaussianModel.SteinbergForms.Canonical.CoveringMap.ChartsOnLimitFibres
import Gln.GaussianModel.SteinbergForms.Crossing.Diagonal.PackedFrames
import Gln.GaussianModel.SteinbergForms.Variety.FunctionField.ThickKernels

noncomputable section
namespace SteinbergForms.Canonical.Folding.Based
open GaussianFoundations GaussianFoundations.Galois Maass RankTwoForms ValuedField Lin.Sub Filter Topology Finset Filling Filling.FilledFibreForms Canonical.Limit
open SteinbergRankThree (Bop)
open SteinbergRankThree.Datum (ℓ)
open Filling.Divisor (std)
open SteinbergForms.Sections (Covering)
open scoped MatrixGroups

variable [SteinbergRankThree.Datum] {n : ℕ} [n.AtLeastTwo] {β : Type} {u w w' : Fin 2 → ℝ} {θ : ℝ} {Ω : Lin} [Tensor Ω] [Complete Ω] [IsRich Ω] {G : DimGroup} {P : Type} [MulAction G P]
  {S : Variety Ω G P} {v : S.Var} {ψ : Cell G}
set_option linter.unusedSectionVars false

theorem exists_compact (m) : ∃ H : Set SL(n, ℚ_[ℓ]), IsCompact H ∧ ∀ b, Bound m b → b ∈ H :=
  ⟨_, Matrix.SpecialLinearGroup.isClosedEmbedding_val.isCompact_preimage (isCompact_closedBall (0 : ℚ_[ℓ]) (ℓ ^ m)).matrix, fun _ h i j => mem_closedBall_zero_iff.2 (h 0 i j)⟩

section
variable {K : Lin} [Tensor K] [ValuedField K] {Y : Fibre n K} {f : β → Y.Pt → Bop K}

theorem approx_full (C : Covering v Y) {T} (f : C.V.full.Fits T ψ) : HodgeMetricFramesVote.Approx Y C.φ.good fun y => T.K (C.φ.pt y) ψ := .of_near (fun ε p => by
  obtain ⟨W, mem, width, d⟩ := C.var.exists_frame_off T.countable T.width_pos
  obtain ⟨g, copies, _⟩ := exists_copies (ℕ × ℕ) T.countable W.countable Set.countable_empty d.symm
  obtain ⟨α, near⟩ := (Generation.dist_core f.mem ⟨⟨W, C.var.subset mem, .refl W⟩, f.small, f.wide.trans width.ge⟩ copies p).exists
  obtain ⟨k, near⟩ := near.exists
  refine ⟨fun y => Generation.core g (rk W.space) k (T.D W α ⊔ T.space ⊓ W.K (C.φ.pt y) ψ), ?_, fun w m =>
    have := C.φ.isMean m; (w.mono (g := fun _ => ε) fun y => (_root_.dist_comm ..).trans_le (near _).le).trans (by simp)⟩
  have all {A : ℕ → Y.Pt → K.Sub Unit} (h : ∀ a, HodgeMetricFramesVote.Approx Y C.φ.good (A a)) (s : Finset ℕ) :
      HodgeMetricFramesVote.Approx Y C.φ.good (fun y => s.sup (A · y)) ∧ HodgeMetricFramesVote.Approx Y C.φ.good fun y => s.inf (A · y) := by
    induction s using Finset.cons_induction with
    | empty => exact ⟨.const ⊥, .const ⊤⟩
    | cons a s _ ih => simp only [sup_cons, inf_cons]; exact ⟨(h a).sup ih.1, (h a).inf ih.2⟩
  exact (all (fun a => (all (fun b => Crossing.Diagonal.approx_perm ((HodgeMetricFramesVote.Approx.const (T.D W α)).sup ((HodgeMetricFramesVote.Approx.const T.space).inf (C.φ.approx_K mem ψ))) (g (a, b))) (range k)).2) _).1) le_rfl

theorem col_pad (h : ∀ c, Form Y w (f c)) (l : w ≤ w') (p : 0 ≤ θ) (s) :
    col Y θ w' u f s ≤ col Y θ w u f s + #s * (θ * (Y.unit * (bulk n (u - w) - bulk n (u - w')))) := by
  have one : Form Y (w' - w) 1 := ⟨widen (by simpa using .one) (sub_nonneg.2 l), .one⟩
  grw [col, len_triangle _ (ideal Y θ w u f s) _ (below le_rfl) (below (sup_le (Finset.sup_le fun c _ => (h c).mult_le) (twist_le _ p))), ← col, ideal,
    len_sup_of_le (Z := ideal ..) le_sup_right, len_finsetSup_le _ _ _ fun c _ => below (h c).mult_le, ← nsmul_eq_mul]
  refine add_le_add_right (sum_le_card_nsmul _ _ _ fun c m => (len_push _ (N := mult Y (w' - w) _ 1 ⊔ twist θ (whole Y _)) ?_ ⟨θ, le_sup_right⟩).trans ?_) _
  · rw [act_sup, act_twist, (h c).act_mult one (sub_add_cancel ..), add_sub_cancel, mul_one]
    exact sup_le_sup (le_sup_of_le m le_rfl) ((twist θ).mono (h c).mult_le)
  have a := len_eq_of_le_left (one.mult_le (v := u - w)) _ ⟨θ, le_rfl⟩
  have b := Y.gauss.le_len_act (D := std n (u - w')) (E := std n (u - w)) (by simpa using one.int) one.off θ
  rw [len_twist_self _ p (Y.gauss.bounded _), Y.gauss.span_lattice] at a
  rw [← mult_eq (w := w' - w) (by abel), show Y.gauss.depth _ θ 1 = θ by simpa [Frames.List.depth] using Y.gauss.depth_one p] at b
  rw [Y.rk_frame, volume_eq, Filling.Divisor.deg_std] at a b
  linarith

theorem col_eq {d} (e : Y.dim = d) (h : ∀ c, Form Y w (f c)) (s) : letI im (D E a) := (e ▸ Y.act D E a : K.Map (Fin (d D)) (Fin (d E))).act (ball 0)
    col Y θ w u f s = len (im (std n u) (std n u) 1) ((s.sup fun c => im (std n (u - w)) (std n u) (f c)) ⊔ ball θ) := by
  subst e
  have e (c) : (Y.act (std n (u - w)) (std n u) (f c)).act (ball 0) = mult Y w u (f c) := by rw [← ((h c).acts (sub_add_cancel ..)).comp_one, act_comp, Limit.Plain.proj_ball, mult]
  simp only [e, Limit.Plain.proj_ball]
  rw [← len_inf_of_le (Y.gauss.lattice_le_sub _), sup_inf_assoc_of_le _ (Finset.sup_le fun c _ => (h c).mult_le.trans (Y.gauss.lattice_le_sub _)), inf_comm, ← twist_lat,
    ← Y.gauss_lattice]; rfl

end

variable {I : Type} {𝒰 : Ultrafilter I} {K : I → Lin} [∀ i, Tensor (K i)] [∀ i, ValuedField (K i)] {M : I → ℝ} {V : ValuedProd 𝒰 K M} {𝒴 : Sequence n V} {L : 𝒴.Limit}
  {Φ : Width →L[ℝ] Width} {c : 𝒴.Coverings v Φ}

theorem sites_le (i) : (𝒴.Y i).sites ⊆ L.sites := L.sites_eq ▸ Set.subset_iUnion (𝒴.Y · |>.sites) i

theorem col_lim [Finite β] {f : β → 𝒴.Fun} {F s e} (conv : ∀ c, Conv L (f c) ((F : β → _) c)) (form : ∀ c, Form L.toFibre w (F c))
    (h : ∀ᶠ i in 𝒰, (∀ c, (𝒴.Y i).gauss.Integral (std n w) (f c i) ∧ Off L.sites (f c i)) ∧ col (𝒴.Y i) (θ * M i) w u (f · i) s ≤ e * M i) : col L.toFibre θ w u F s ≤ e := by
  classical
  obtain ⟨t, large, good⟩ := h.exists_mem
  let g (c i) := if i ∈ t then f c i else 0
  have int (c i) : (𝒴.Y i).gauss.Integral (std n w) (g c i) ∧ Off L.sites (g c i) := by simp only [g]; split; exacts [(good i ‹_›).1 c, ⟨.zero, .zero⟩]
  have conv (c) : Conv L (g c) (F c) := by
    filter_upwards [conv c, Above.conv L (t := 0) (q := g c) (.of_forall fun i => by simpa using (int c i).1.vanishes.ae)] with y a b
    rwa [Goes.unique a b (mem_of_superset large fun i m => by simp [g, m])]
  rw [col_eq rfl form]
  refine le_of_tendsto (Fills.tendsto_sup 𝒴.scaled θ (fills (L.tends_act (t := 0) (a := 1) (by simp) (fun i => ⟨by simpa using Frames.List.Integral.one.vanishes, .one⟩)
    (.one le_rfl) (.of_forall fun _ => .one))) (.finsetSup s fun c => fills (L.tends_act (t := 0) (by simp) (fun i => ⟨by simpa using (int c i).1.vanishes, (int c i).2⟩)
      ((form c).acts (sub_add_cancel ..)) (conv c)))) (mem_of_superset large fun i m => (div_le_iff₀ (𝒴.scaled.pos i)).2 ?_)
  exact (col_eq (L.dim_eq i) (fun c => ⟨(int c i).1, (int c i).2.mono (sites_le i)⟩) s).ge.trans (by simpa [g, m] using (good i m).2)

theorem keeps {x bound big g T} (t : Tendsto (fun i => ((c.map i).φ.act ((x : ∀ i, _) i))⁻¹) 𝒰 (𝓝 g)) (f : (c.maps.stalks L).Fits T ψ) (small : ∀ u ∈ ψ.supp, g⁻¹ * u * g ∈ S.nhd) :
    (⟨(c.map · |>.T), x, bound, big⟩ : Motion 𝒴).Keeps (c.maps.target L) T ψ := by
  have := 𝒴.countable
  obtain ⟨N, h⟩ := f.mem
  have good (i) : (𝒴.Y i).gauss.mean ∈ (c.map i).φ.good := (c.map i).T.vertex_zero ▸ (c.map i).φ.vertex_mem 1 0
  obtain ⟨R, k, width, _, sites⟩ := c.maps.exists_isLim L (T := (N · |>.translate g)) T.countable fun i =>
    ⟨(c.map i).V.full.translate_mem (h.mem i) g, fun _ => h.algebraic i _, h.width i, h.unit i, h.sites i⟩
  refine ⟨?_, R, g⁻¹ • ψ.about g, ⟨⟨_, k⟩, fun u m => ?_, by simpa [width, Cell.peak_translate, Cell.peak_about] using f.wide⟩, sites, ?_⟩
  · simp only [← h.K]
    refine Motion.Spans.of_spanning (A := fun i y => (N i).K ((c.map i).φ.pt y) ψ) (h.family f).spanning fun i => ?_
    exact (approx_full (c.map i) (h.fits f i)).mono (Set.pair_subset (good i) ((c.map i).φ.map_mem (good i) _))
  · rw [Cell.supp_translate_eq, Cell.supp_about_eq] at m
    simpa [mul_assoc] using small _ m
  filter_upwards [L.ae_of fun i => (c.map i).φ.ae_move (good i) (x i)] with y e
  simp only [← h.K, ← k.K, Motion.pt, Equiv.apply_symm_apply]
  refine (V.lim_eq_of_tendsto (squeeze_zero' (.of_forall fun _ => dist_nonneg) (e.mono fun i e => ?_) (by simpa using ((ψ.tendsto_areaDist_about g).comp t).const_mul T.unit))).symm
  simpa [e, Frame.K_smul, Frame.translate, h.unit i] using (N i).dist_K_le ((c.map i).φ.pt (L.pt y i)) (ψ.about ((c.map i).φ.act (x i))⁻¹) (ψ.about g)

variable (steady : Map.Steady c.map) (big : Tendsto M 𝒰 atTop)
include steady big

set_option maxHeartbeats 800000 in
theorem exists_pool (β) [Fintype β] {m k W B e b ε κ} {Z : Set Site} (h : ∀ w : Fin 2 → ℝ, (∀ k, w k ∈ Set.Ioc 0 W) → ∀ e > 0, ∀ N ∈ 𝓝 1, Nonempty (Core (c.maps.target L) m w B e N))
    (pW : 0 < W) (pB : 0 ≤ B) (pθ : 0 < θ) (pe : 0 < e) (pb : 0 ≤ b) (pε : 0 < ε) (pκ : 0 < κ) (count : Z.Countable) :
    ∃ w : Fin 2 → ℝ, w k = W ∧ w (k + 1) ∈ Set.Icc 0 κ ∧ ∃ P : Pool m (c.maps.target L) β Z (n * B) θ e fun _ => w,
      ∀ s, #s = n → col L.toFibre θ w (step k b w n) P.F s ≤ θ * L.unit * ε := by
  have := 𝒴.countable
  have ne : k + 1 ≠ k := by omega
  obtain ⟨size, same⟩ := steady.size
  obtain ⟨φ, cont, act⟩ := steady.act
  choose _ H compact mixes using fun j : ℕ => steady.mixes _ (Nat.one_div_pos_of_nat (n := j))
  choose Λ closed bounded using exists_compact (n := n)
  obtain ⟨d, _, tiny, zero⟩ := exists_seq_strictAnti_tendsto' (lt_min pW pθ)
  simp only [Set.mem_Ioo, lt_min_iff] at tiny
  let w (j i) := if i = k then W else 2 * d j
  have whole (j) := (((isCompact_accumulate compact j).prod (closed j)).image (f := fun p => (p.1 * φ p.2)⁻¹) (by fun_prop))
  have C (j) := (h (w j - d j • 1) (fun i => by simp only [w, Pi.sub_apply]; split <;> constructor <;> simp <;> linarith [tiny j]) _ (tiny j).1 _
    ((whole j).eventually_forall_of_forall_eventually (P := fun u g => g⁻¹ * u * g ∈ S.nhd) fun g _ =>
      (Continuous.tendsto' (f := fun p : G × G => p.2⁻¹ * p.1 * p.2) (by fun_prop) (1, g) 1 (by simp)) S.nhd_mem)).some
  choose U q sites on lift move using fun j => exists_movable (C j) big pB (tiny j).1 (tiny j).2.2.le le_rfl
  choose σ copies fresh using fun j => exists_copies β L.countable (sites j).1 count (sites j).2.2
  have error {ε} (p : 0 < ε) := (zero.const_mul (n ^ 2 + 3 + 1 / θ)).eventually_le_const (u := ε) (by simpa)
  have fst : Tendsto Prod.fst ((atTop : Filter ℕ).curry (𝒰 : Filter I)) atTop := tendsto_fst.mono_left curry_le_prod
  have small : Tendsto (w · (k + 1)) atTop (𝓝[>] 0) := tendsto_nhdsWithin_iff.2 ⟨by simpa [w, ne] using zero.const_mul 2, .of_forall fun j => by simp [w, ne, tiny j]⟩
  have off (j a i) := ((copies j).shared a).mono_left (sites_le i)
  obtain ⟨i₀, _⟩ := 𝒰.nonempty_of_mem univ_mem
  obtain ⟨j, fine, thin, gen⟩ := ((error pe).and (Eventually.and (small (Icc_mem_nhdsGT pκ)) (eventually_generate (l := atTop.curry 𝒰) (Y := fun p : ℕ × I => 𝒴.Y p.2) (w := (w ·.1))
    (θ := fun p => θ * M p.2) (k := k) (W := W) (U := fun p a => σ p.1 a '' U p.1) pb
    (.of_forall fun p => ⟨by simp [w], fun i => by simp only [w]; split <;> simp <;> linarith [tiny p.1], mul_pos pθ (𝒴.scaled.pos _)⟩) ((small.comp fst).mono_right nhdsWithin_le_nhds)
    (fun p a => ⟨(sites _).1.image _, off ..⟩) (fun p => (copies _).pairwise) (fun γ pγ => (eventually_all.2 fun a =>
      eventually_kleiman (T := fun p : ℕ × I => (c.map p.2).T) (H := fun p => {g | (c.map p.2).φ.act (g, 1) ∈ Set.accumulate H p.1}) (F := fun p => σ p.1 a • q p.1 p.2)
        (U := fun p => σ p.1 a '' U p.1) (w := (w ·.1)) (same i₀ ▸ (c.map i₀).T.size_pos) pW pb pγ (fun p => ⟨same _, (c.map _).ergodic⟩)
        (fun γ p => by
          obtain ⟨j, lt⟩ := exists_nat_one_div_lt p
          filter_upwards [fst.eventually_ge_atTop j] with p l
          obtain ⟨g, mix, mem⟩ := mixes j p.2
          exact ⟨_, g, fun D a m s t => (mix D a m s t).trans (by gcongr), fun _ => Set.mem_accumulate.2 ⟨j, l, mem _⟩⟩)
        fst ((big.const_mul_atTop pθ).comp (tendsto_snd.mono_left curry_le_prod)) (small.comp fst)
        (fun p => ⟨(sites _).1.image _, (sites _).2.1.image (σ ..).injective.injOn, off ..⟩) fun ε p => (error p).mono fun j l => (lift j).mono fun i h =>
          ⟨by simp [w], h.1.perm _, on_perm (on j i) _, by
            rw [Frames.List.length_perm]; exact h.2.trans' (mul_le_mul_of_nonneg_right (by linarith) (mul_pos pθ (𝒴.scaled.pos i)).le)⟩).mono fun _ h e p a => h a e p) pε))).exists
  obtain ⟨f, gen⟩ := skolem.1 gen
  have each (a) : ∃ F, Conv L (f · a) F ∧ Nonempty (Slider (c.maps.target L) m (σ j a '' U j) (w j) (n * B) θ e F) := by
    have some : ∀ᶠ i in 𝒰, ∃ (x : (c.map i).Γ × SL(n, ℚ_[ℓ])) (ν : (𝒴.Y i).ring), ((c.map i).φ.act (x.1, 1) ∈ Set.accumulate H j ∧ Bound j x.2) ∧
        σ j a • (q j i ∘ (c.map i).T.move x * ν.1) = f i a ∧ ν.1 ∈ (𝒴.Y i).forms (std n (w j) - (std n (w j)).mapDomain (x.2 • ·)) ∧ (∀ y, (ν.1 y).On (U j)) ∧
          ∀ᶠ y in (𝒴.Y i).gauss.mean.ae, ∃ c : ℝ, |c| ≤ j ∧ (ν.1 y).lattice = ball c := gen.mono fun i h => by
      obtain ⟨_, x, t, μ, mem, bound, l, level, on, e⟩ := h.1 a
      have m := (𝒴.Y i).perm_mem (σ j a)⁻¹ ((𝒴.Y i).mul_mem' ((𝒴.Y i).const_mem (Bop.power _ t).1) level.mem (zero_add _))
      refine ⟨x, ⟨_, _, m⟩, ⟨mem, bound⟩, ?_, m, fun y => by simpa using on_perm (fun y => (Bop.on_power _ t).mul (on y)) (σ j a)⁻¹ y,
        level.lattice.mono fun y e => ⟨t, l, by simp [-smul_mul', e]⟩⟩
      rw [← e, smul_mul', smul_inv_smul, power_comm₂ t (_ ∘ _), mul_assoc]; rfl
    have zero (i) : Nonempty (𝒴.Y i).ring := ⟨⟨0, zero_mem _⟩⟩
    obtain ⟨x, some⟩ := skolem.1 some
    obtain ⟨ν, good⟩ := skolem.1 some
    obtain ⟨g, mem, t⟩ := (whole j).ultrafilter_le_nhds' (𝒰.map fun i => ((c.map i).φ.act (x i))⁻¹)
      (good.mono fun i h => ⟨(_, _), ⟨h.1.1, bounded _ _ h.1.2⟩, by simp only [← act i, ← map_mul]; simp⟩)
    have up : Above (𝒴 := 𝒴) 0 (f · a) := gen.mono fun i h => by simpa using (h.1 a).1.int.vanishes.ae
    obtain ⟨F, conv, ⟨slider⟩⟩ := move j ⟨(c.map · |>.T), x, ⟨size, j, good.mono fun i h => ⟨same i, h.1.2⟩⟩, big⟩ (ν · |>.1) j
      (fun l => keeps t ((C j).fits l).1 fun u m => ((C j).fits l).2.1 m g mem) ((good.and up).mono fun i h => by simpa [-smul_mul', ← h.1.2.1, Motion.map] using h.2) (ν · |>.2)
      (good.mono fun _ => (·.2.2))
    refine ⟨_, ?_, ⟨(slider.move ((copies j).fix a)).mono pθ.le le_rfl le_rfl le_rfl fun _ => by simpa using fine⟩⟩
    filter_upwards [conv, up.conv L] with y p r
    rwa [Pi.smul_apply, Goes.unique (Goes.perm p (σ j a)) r (good.mono fun i h => congrFun h.2.1 _)]
  choose F conv slider using each
  refine ⟨w j, by simp [w], thin, ⟨F, _, fun _ => (sites j).1.image _, fun a => ((copies j).shared a).union_left (fresh j a), (copies j).pairwise, (slider · |>.some)⟩, fun s card => ?_⟩
  refine col_lim conv (fun a => ⟨(slider a).some.integral, off_of_on (slider a).some.lies ((copies j).shared a)⟩) (gen.mono fun i h =>
    ⟨fun a => ?_, (h.2 s card).trans_eq (by rw [𝒴.unit_eq, L.unit_eq]; ring)⟩)
  obtain ⟨form, x, t, μ, _, _, _, _, oμ, e⟩ := h.1 a
  exact ⟨form.int, e ▸ off_of_on (fun y => ((Bop.on_power ..).mul (on_perm (on j i) _ _)).mul (oμ y)) ((copies j).shared a)⟩

theorem pools (h : HasCores (c.maps.target L)) : AnyMembersGenerate (c.maps.target L) := by
  obtain ⟨m, h⟩ := h
  refine ⟨m, fun W₀ => ?_⟩
  obtain ⟨B, h⟩ := h W₀
  refine ⟨n * |B|, by positivity, fun β _ k lo hi W θ e ⟨pW, le⟩ pos wide pθ pe => ?_⟩
  have pn : (0 : ℝ) < n := Nat.cast_pos.2 (NeZero.pos n)
  have ne : k + 1 ≠ k := by omega
  have both {P : Fin 2 → Prop} (a : P k) (b : P (k + 1)) (j) : P j := by obtain rfl | rfl : j = k ∨ j = k + 1 := (by omega) <;> assumption
  have reach (u v : Fin 2 → ℝ) (p : ∀ k, 0 < v k) : ∃ p : ℕ, ∀ k, n * (u k - v k) < p * v k :=
    (eventually_all.2 fun k => (tendsto_natCast_atTop_atTop.atTop_mul_const (p k)).eventually_gt_atTop _).exists
  obtain ⟨p, far⟩ := reach hi lo pos
  have skews : Continuous (skew k W) := continuous_pi fun j => by unfold skew; split <;> fun_prop
  filter_upwards [Ioo_mem_nhdsGT (lt_min pW (half_pos pe)), ((Continuous.tendsto (f := fun κ => (n * n) ^ p * (n * (L.unit * (bulk n (lo - (W - κ) • Pi.single k 1) -
    bulk n (lo - skew k W κ))) + κ)) (by fun_prop) 0).eventually_le_const (u := e) (by
      simpa [show skew k W 0 = W • Pi.single k 1 by ext; simp [skew, Pi.single_apply]])).filter_mono nhdsWithin_le_nhds] with κ ⟨pκ, lt⟩ pad Z count
  rw [lt_min_iff] at lt
  have pb := half_pos (pos (k + 1))
  have pW' := sub_pos.2 lt.1
  obtain ⟨q, near⟩ := reach lo (fun j => if j = k then n * (W - κ) else lo (k + 1) / 2) fun j => by split <;> positivity
  obtain ⟨ε, pε, tiny⟩ := exists_pos_mul_lt pκ ((n * n) ^ q * L.unit)
  obtain ⟨w, eW, ⟨pw, small⟩, P, gen⟩ := exists_pool steady big β (m := m) (k := k) (fun w mem e p N k => (h w (fun k => ⟨(mem k).1, by linarith [(mem k).2]⟩) e p N k).map fun C =>
    { C with mem l := (C.mem l).imp_right (.imp_right fun h I => L.forms_mono (add_le_add_left (smul_le_smul_of_nonneg_right (le_abs_self B) (walls_nonneg I)) _) (h I)) })
    pW' (abs_nonneg B) pθ (half_pos pe) pb.le pε (lt_min pκ (div_pos pb pn)) count
  rw [le_min_iff, le_div_iff₀' pn] at small
  have less : w ≤ skew k W κ := both (by simp [skew, eW]) (by simp [skew, ne, small])
  have form (a) : Form L.toFibre w (P.F a) := ⟨(P.slider a).integral, (off_of_on (P.slider a).lies (P.off a)).left⟩
  refine ⟨{ P with slider a := (P.slider a).mono pθ.le le_rfl less le_rfl (both (by simp [skew, eW, pe.le]) (by simp [skew, ne]; linarith)) }, fun s card u mem => ?_⟩
  have base : ∀ j, (if j = k then n * (W - κ) else lo (k + 1) / 2) ≤ step k (lo (k + 1) / 2) w n j := both (by simp [step, eW]) (by simp [step, ne]; positivity)
  have volume := Filling.Divisor.volume_le (D := std n (lo - w)) (E := std n (lo - (W - κ) • Pi.single k 1)) (both (by simp [eW]) (by simp [ne, pw]))
  simp only [volume_eq, Filling.Divisor.deg_std] at volume
  have pu := L.unit_pos
  grw [col_le (p := p) (fun a => ⟨widen (form a).int less, (form a).off⟩) pθ.le mem.1 fun j => (far j).trans_le' (by grw [mem.2 j]), col_pad form less pθ.le,
    col_le (p := q) (v := step k (lo (k + 1) / 2) w n) form pθ.le (both (by simp [step, eW]; nlinarith) (by simp [step]; linarith)) fun j => by grw [← base j]; exact near j,
    gen s card, card, volume, ← pad, mul_left_comm θ (_ ^ p)]
  gcongr _ * ?_; linear_combination θ * tiny

theorem _root_.SteinbergForms.Canonical.Folding.HasCores.arrays (h : HasCores (c.maps.target L)) (s : PairedFactors.Scales) : Arrays (c.maps.target L) s := (pools steady big h).arrays s

end SteinbergForms.Canonical.Folding.Based
