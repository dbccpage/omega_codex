import Gln.Motives.AbelianVarieties.Shtukas.Chart.ReadingFlags
import Gln.Motives.AbelianVarieties.Shtukas.Model.Defs
import Gln.Motives.AbelianVarieties.Shtukas.Model.Reductions
import Gln.Motives.AbelianVarieties.Shtukas.Model.Layers
import Gln.Motives.AbelianVarieties.Model.PrimeMeasureSpace
import Gln.Motives.AbelianVarieties.Model.Average.Size
open scoped FiniteCoverTheory.Flags

set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
noncomputable section
namespace ShtukaTheory
open FiniteCoverTheory.Flags hiding dist_sq_eq gap_dil displ_second clip_apply₂ step_eq_top step_eq_bot inf_apply_le_add_apply gap_eq_integral d1_eq_integral len_eq_integral pair_eq_integral pair_indic Steps clamp quadrilateral d1_sq_le dist_sq_le_d1 dist_sq_eq_calls excess_add_add_le pair_supermodular dist_sq_clamp tendsto_truncation excess_map_add_independent_of_capped
open AbelianMotives.Flags MeasureTheory Filter ModelOverPrimes
open GaussianFoundations (Lin Sheaves Places PrimeDivisors)
open GaussianFoundations.Flag (extendedHeight)
open GaussianFoundations.Motives (Aut)
open GaussianFoundations.Integers (PrimePlace)
open FiniteCoverTheory.DivisibilityMarkings.Host (isEmb_smul)
open scoped ENNReal

namespace Model

variable {W : Lin} [GaussianFoundations.World W] [Sheaves W] [Places W] {S : System} (I : S.In W) {Ω Ω' : Type}

theorem _root_.ShtukaTheory.System.In.exists_map_sub_eq_av {D : PrimeDivisors W Nat.Primes} {m : PrimePlace W → S.Flag Ω} (h : Marks D m) :
    ∃ y : S.Flag Ω, GaussianFoundations.Flag.map y I.sub = av D fun ω => GaussianFoundations.Flag.map (m ω) I.sub := by
  have e := I.embed Ω
  have key (τ : Aut W) (t) : τ • (av D fun ω => GaussianFoundations.Flag.map (m ω) I.sub) t = (av D fun ω => GaussianFoundations.Flag.map (m ω) ((Aut.toMap τ).comp I.sub)) t :=
    (DFunLike.congr_fun (av_map₂ (isEmb_smul τ) (h.map (GaussianFoundations.Flag.map · I.sub) (GaussianFoundations.Flag.map_zero _))).symm t :)
  refine exists_flagMap_eq e fun t => I.full Ω (fun σ τ k => ?_) fun τ T _ k => ?_
  · rw [key, key, show (Aut.toMap σ).comp (I.sub (Ω := Ω)) = (Aut.toMap τ).comp I.sub from DFunLike.ext _ _ k]
  · rw [key]
    exact on_average₂ (h.map (GaussianFoundations.Flag.map · ((Aut.toMap τ).comp I.sub)) (GaussianFoundations.Flag.map_zero _)) (fun ω t => k (m ω t)) t

variable (Z : Zones W) in
def hn (C : AlgebraicPrime → S.Flag Ω) : S.Flag Ω := Function.invFun (GaussianFoundations.Flag.map · I.sub) (Z.hn fun v => GaussianFoundations.Flag.map (C v) I.sub)

variable {Z : Zones W} (G : Sites Z.D)

def law : Measure (ULift.{1} (Site G × GalQ)) := (volume.prod haar).map ULift.up

theorem law_up : MeasurePreserving ULift.up (volume.prod haar) (law G) := ⟨measurable_up, rfl⟩

theorem law_down : MeasurePreserving ULift.down (law G) (volume.prod haar) :=
  MeasurePreserving.symm MeasurableEquiv.ulift.symm (law_up G)

abbrev preworld : Preworld where
  toSystem := S
  ht X := extendedHeight (I.sub X)
  Place := ULift (Site G × GalQ)
  measureSpace := ⟨law G⟩
  char x := x.down.1.pri.p
  anchor x := anchorOf x.down.1.pri x.down.2
  R x Δ := I.system x.down.1 Δ
  red x Δ := I.hom x.down.1 Δ
  hn := hn I Z

theorem underlyingPrime_eq (x : ULift (Site G × GalQ)) : (preworld I G).pri x = x.down.1.pri := anchorOf_smul x.down.1.pri x.down.2

theorem meet_eq (x : ULift (Site G × GalQ)) (Δ) (X Y : S.L Ω) :
    (preworld I G).meet x Δ X Y = x.down.1.share Δ (.inf (.var (I.sub X)) (.var (I.sub Y))) :=
  I.len_eval x.down.1 Δ (.inf (.var X) (.var Y))

theorem integral_eq {f : Site G → AlgebraicPrime → ℝ} {g : Site G → ℝ} (h : ∀ ω, f ω ω.pri = g ω) :
    ∫ x : ULift (Site G × GalQ), f x.down.1 ((preworld I G).pri x) ∂law G = ∫ ω, g ω := by
  rw [← (law_up G).integral_comp MeasurableEquiv.ulift.symm.measurableEmbedding]
  simp [underlyingPrime_eq, h, integral_fun_fst]

variable (Z) in
theorem hn_eq {C : AlgebraicPrime → S.Flag Ω} (h : AlgebraicPrime.Simple C) : GaussianFoundations.Flag.map (hn I Z C) I.sub = av Z.D fun ω => GaussianFoundations.Flag.map (C (Z.pri ω)) I.sub :=
  Function.invFun_eq (I.exists_map_sub_eq_av (Z.marks h))

variable (Z) in
theorem marks_sub {C : AlgebraicPrime → S.Flag Ω} (h : AlgebraicPrime.Simple C) : Marks Z.D fun ω => GaussianFoundations.Flag.map (C (Z.pri ω)) I.sub :=
  Z.marks (simple_flagMap (I.embed Ω) h)

theorem dense (D : PrimeDivisors W Nat.Primes) (Ω) : Dense {X : S.L Ω | extendedHeight (I.sub X) ≠ ∞} := fun X => Metric.mem_closure_iff.2 fun ε p => by
  have e := I.embed Ω
  obtain ⟨c, t, k, b⟩ := exists_dist_av_lt (D := D) (I.sub X) p
  have m := k.map (fun s => ((s : ℝ) • GaussianFoundations.Flag.ind X : GaussianFoundations.Flag _)) (GaussianFoundations.Flag.zero_smul _)
  obtain ⟨y, h⟩ := I.exists_map_sub_eq_av m
  have a := bdl_average₂ (m.map (GaussianFoundations.Flag.map · I.sub) (GaussianFoundations.Flag.map_zero _)) t
  rw [← h, flagMap_apply e.toIsSpec] at a
  simp only [GaussianFoundations.Flag.map_smul, GaussianFoundations.Flag.map_ind] at h
  rw [← h, flagMap_apply e.toIsSpec, (isometry_embed e).dist_eq] at b
  exact ⟨_, GaussianFoundations.Flag.eheight_ne_top.2 a, b⟩

variable {I} in
theorem map_map_sub {f : GaussianFoundations.Flag.Map (S.L Ω) (S.L Ω')} {φ : GaussianFoundations.Flag.Map (W.Sub Unit) (W.Sub Unit)} (a : GaussianFoundations.Flag.Map.IsEmb f) (b : GaussianFoundations.Flag.Map.IsEmb φ)
    (h : ∀ X, I.sub (f X) = φ (I.sub X)) (y) : GaussianFoundations.Flag.map (GaussianFoundations.Flag.map y f) I.sub = GaussianFoundations.Flag.map (GaussianFoundations.Flag.map y I.sub) φ :=
  GaussianFoundations.Flag.ext fun t => h (y t)

attribute [local irreducible] Site.share

set_option maxHeartbeats 400000 in
def world : HeightedPlaceSystem where
  toPreworld := preworld I G
  ht_bot Ω _ _ := I.mem_neutrals.1 (I.neutralSublattice₂ Ω).bot_mem
  ht_top Ω _ _ := I.mem_neutrals.1 (I.neutralSublattice₂ Ω).top_mem
  ht_submod {Ω} _ _ X Y := by simpa only [(I.embed Ω).inf, (I.embed Ω).sup] using GaussianFoundations.Flag.eheight_inf_add_sup (I.sub X) (I.sub Y)
  height_lowerSemicontinuous Ω _ _ := GaussianFoundations.Flag.lowerSemicontinuous_eheight.comp (I.sub (Ω := Ω)).continuous
  ht_dense Ω _ _ := dense I Z.D Ω
  ht_map e := (I.real_map e).ht
  ht_inl {Ω} Ω' _ _ _ _ := (I.real_inl Ω Ω').ht
  ht_chart c t h := I.clear c t h
  law := (measurePreserving_anchorOf.comp (Site.measurePreserving_underlyingPrime.prod (.id haar))).comp (law_down G)
  char_spec x := x.down.1.pri.zero_or_prime
  measurable_meet {Ω} _ _ X Y := by
    simp only [meet_eq]
    exact (Layers.measurable _).comp ((measurable_fst.comp measurable_down).prodMap measurable_id)
  antitone_meet ω X Y := by simpa only [meet_eq] using Layers.antitone _ _ _
  tendsto_meet ω X Y _ h := by simpa only [meet_eq] using Layers.tendsto _ _ h
  meet_neutral {Ω} _ _ ω Δ X Y a b := by rw [meet_eq, Layers.neutral _ _ a b, ← (I.embed Ω).inf, (I.embed Ω).rk_eq]
  liouville {Ω} _ _ X Y Δ m := by
    simp only [meet_eq]
    rw [← (I.embed Ω).rk_eq, (I.embed Ω).inf]
    have m := m.comp measurable_up
    refine ((law_up G).lintegral_comp_emb MeasurableEquiv.ulift.symm.measurableEmbedding _).symm.trans_le ?_
    refine (lintegral_prod_symm _ (Measurable.aemeasurable ?_)).trans_le
      ((lintegral_mono fun g => Layers.liouville _ _ (m.comp (measurable_prodMk_right (y := g)))).trans (by simp))
    exact (m.mul (((Layers.measurable _).comp (measurable_fst.prodMk m)).sub_const _)).ennreal_ofReal
  exact := I.exact
  exact_zero ω _ h := I.exact_zero ω.down.1 _ h
  exact_limit 𝒰 ω Δ Ω Ω' _ _ _ _ p q ε h := by
    choose φ ψ pr a b using fun i => I.prod (Ω i) (Ω' i)
    refine (Layers.exact_limit 𝒰 (fun i => (ω i).down.1) Δ (rename (fun X i => I.sub (X i)) p) (rename (fun X i => I.sub (X i)) q)
      pr ε h).mono fun c h => h.mono fun i h => ?_
    have k := I.len_inl_inf_inr (ω i).down.1 (c * Δ i) (a i) (b i) (rename (· i) p) (rename (· i) q)
    have k₁ := I.len_eval (ω i).down.1 (c * Δ i) (rename (· i) p)
    have k₂ := I.len_eval (ω i).down.1 (c * Δ i) (rename (· i) q)
    simp only [rename_rename, eval_rename] at h k k₁ k₂
    rw [← k, ← k₁, ← k₂] at h
    exact h
  harderNarasimhan_move {Ω Ω'} _ _ e C h := (I.embed Ω').map_injective <| by
    obtain ⟨f, -, k⟩ := I.iso e
    have k := map_map_sub (S.embed_map e) (isEmb_smul f).embed k
    simp only [S.move_eq, k, hn_eq I Z h, hn_eq I Z (simple_flagMap (S.embed_map e) h)]
    exact av_map₂ (isEmb_smul f) (marks_sub I Z h)
  harderNarasimhan_mono {Ω} _ _ C C' h k l := ((I.embed Ω).map_le).1 <| by
    simp only [hn_eq I Z h, hn_eq I Z k]
    exact average_mono_of_ae_le (marks_sub I Z h) (marks_sub I Z k) (.of_forall fun _ => ((I.embed Ω).map_le).2 (l _))
  length_harderNarasimhan {Ω} _ _ C h := by
    simpa only [← hn_eq I Z h, (I.embed Ω).mean, Z.integral_comp_pri (simple_map h GaussianFoundations.Flag.mean GaussianFoundations.Flag.mean_zero)] using mean_av₂ (marks_sub I Z h)
  harderNarasimhan_shift {Ω} _ _ C c h k := (I.embed Ω).map_injective <| by
    simp only [hn_eq I Z (simple_map₂ h k GaussianFoundations.Flag.shift (shift_zero 0)), hn_eq I Z h, GaussianFoundations.Flag.map_shift]
    rw [← Z.integral_comp_pri k]
    exact average_shift_eq (marks_sub I Z h) (Z.marks k)
  harderNarasimhan_oplus {Ω Ω'} _ _ _ _ C C' h k := (I.embed _).map_injective <| by
    obtain ⟨φ, ψ, p, a, b⟩ := I.prod Ω Ω'
    have l := S.embed_inl Ω Ω'
    have r : (S.inrFlagMap₃ (Ω := Ω') Ω).IsEmb := (I.real_inr Ω Ω').1
    refine (hn_eq I Z (simple_map₂ h k S.oplus (by simp [S.oplus_eq_map]))).trans ?_
    simp only [S.oplus_eq_map, (I.embed _).map_add, map_map_sub l p.left.embed a, map_map_sub r p.right.embed b, hn_eq I Z h, hn_eq I Z k]
    exact av_map_add_map p (marks_sub I Z h) (marks_sub I Z k)
  harderNarasimhan_chart {Ω ι} _ _ _ q c h k := (I.embed Ω).map_injective <| by
    have := Fintype.ofFinite ι
    have e := I.embed Ω
    refine (hn_eq I Z (simple_map k _ (chart_zero S h))).trans ((average_linear (fl := fun c => GaussianFoundations.Flag.map (S.chart q c) I.sub)
      (e := fun k => ent (q k)) (fun c t => by rw [flagMap_apply e.toIsSpec]; exact I.clear c t h)
      (fun c c' => by rw [e.pair, S.pair_chart h]) (fun c c' => by rw [← e.map_add, S.chart_add_chart₂ h]) (Z.marks k)).trans ?_)
    exact congrArg (fun c => GaussianFoundations.Flag.map (S.chart q c) I.sub) (funext fun j => Z.integral_comp_pri (simple_map k (· j) rfl))
  le_pair_harderNarasimhan {Ω} _ _ C z h := by
    have e := I.embed Ω
    simpa only [← hn_eq I Z h, e.pair, flagMap_apply e.toIsSpec, Preworld.height,
      Z.integral_comp_pri (simple_map h (GaussianFoundations.Flag.pair · z) (GaussianFoundations.Flag.pair_zero_left z))] using integral_pair_sub_pair_av_le (GaussianFoundations.Flag.map z I.sub) (marks_sub I Z h)
  height_harderNarasimhan {Ω} _ _ C b h k c := by
    have e := I.embed Ω
    simpa only [← hn_eq I Z h, flagMap_apply e.toIsSpec, Preworld.height, Z.integral_comp_pri k] using
      lintegral_eht_av_le (marks_sub I Z h) (Z.marks k) (.of_forall fun _ => inCap_map _ (c _))
  distOne_harderNarasimhan {Ω} _ _ C C' b h h' k c c' := by
    have e := I.embed Ω
    have := dist1_av G (marks_sub I Z h) (marks_sub I Z h') (Z.marks k) (.of_forall fun _ => inCap_map _ (c _))
      (.of_forall fun _ => inCap_map _ (c' _))
    rw [← hn_eq I Z h, ← hn_eq I Z h', e.dist, Z.integral_comp_pri k] at this
    refine this.trans_eq (congrArg (fun x => 100 * √((∫ v, b v) * x)) (integral_eq I G
      (f := fun ω v => dist₁ (flagImage₂ (I.red (Ω := Ω) ω (2 * b v)) (C v)) (flagImage₂ (I.red (Ω := Ω) ω (2 * b v)) (C' v))) fun ω => ?_).symm)
    obtain ⟨f, a, q⟩ := I.exists_embed ω (2 * b ω.pri) Ω
    have q' (y : S.Flag Ω) : (y.map (I.red ω (2 * b ω.pri))).map f = (y.map I.sub).map (ω.red (2 * b ω.pri)) :=
      GaussianFoundations.Flag.ext fun t => q (y t)
    simp only [flagImage_eq_map, ← a.dist, q']
    rfl
  size_harderNarasimhan {Ω} _ _ C C' b n P h h' k c c' z top one sp := by
    have e := I.embed Ω
    have := size_average_bound G (P := fun k => I.sub (P k)) (marks_sub I Z h) (marks_sub I Z h') (Z.marks k) (fun _ => inCap_map _ (c _))
      (fun _ => inCap_map _ (c' _)) z (by rw [← sup_embed e, top, I.sub.top]) (by simpa only [e.rk_eq] using one) (by
        rintro v t _ rfl
        rw [flagMap_apply e.toIsSpec]
        obtain ⟨x, y⟩ := sp (Z.pri v) t _ rfl
        exact ⟨x, (Finset.sum_congr rfl fun k _ => (congrArg GaussianFoundations.rk (e.inf _ _).symm).trans (e.rk_eq _)).trans
          (y.trans (e.rk_eq _).symm)⟩)
    rw [← hn_eq I Z h, ← hn_eq I Z h', e.norm, e.norm, Z.integral_comp_pri k] at this
    refine this.trans_eq (congrArg (fun x => _ + 1000 * (∫ v, b v) * √((∫ v, b v) * x)) (integral_eq I G
      (f := fun ω v => gradedFlagDist n (fun k => I.red ω (2 * b v) ((Finset.range k).sup P)) (flagImage₂ (I.red (Ω := Ω) ω (2 * b v)) (C v))
        (flagImage₂ (I.red (Ω := Ω) ω (2 * b v)) (C' v))) fun ω => ?_).symm)
    obtain ⟨f, a, q⟩ := I.exists_embed ω (2 * b ω.pri) Ω
    have q' (y : S.Flag Ω) : (y.map (I.red ω (2 * b ω.pri))).map f = (y.map I.sub).map (ω.red (2 * b ω.pri)) :=
      GaussianFoundations.Flag.ext fun t => q (y t)
    simp only [flagImage_eq_map, ← grD1_flagMap a, q', q, sup_embed e]
    rfl
  measurable_len {Ω} _ _ p Δ := by
    have := (Layers.measurable (S := G) (rename I.sub p)).comp
      (((measurable_fst (β := GalQ)).comp measurable_down.{0, 1}).prodMk (measurable_const (a := Δ)))
    convert this with x
    exact I.len_eval x.down.1 Δ p

def modelInCategory : (world I G).In G where
  toIn := I
  ht_eq _ := rfl
  hn_eq := hn_eq I Z
  place := ULift.up
  law := law_up G
  onto := ULift.up_surjective
  site x := x.down.1
  site_place _ := rfl
  law_site := measurePreserving_fst.comp (law_down G)
  char_site _ := rfl
  prime_site := underlyingPrime_eq I G
  red_eq x := I.exists_embed x.down.1

end Model

theorem System.In.exists_embedded_placeSystem {L : Lin} [GaussianFoundations.World L] [Sheaves L] [Places L] {T : System} (I : T.In L) {Z : Zones L}
    (S : Sites Z.D) : ∃ 𝒲 : HeightedPlaceSystem, Nonempty (𝒲.In S) := ⟨_, ⟨Model.modelInCategory I S⟩⟩

end ShtukaTheory
