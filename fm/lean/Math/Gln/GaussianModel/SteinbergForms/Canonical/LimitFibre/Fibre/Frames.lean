import Gln.GaussianModel.SteinbergForms.Canonical.LimitFibre.Fibre.Forms
import Gln.GaussianModel.SteinbergForms.Canonical.LimitFibre.Fibre.FrameNormalisation

noncomputable section
namespace SteinbergForms.Canonical.Sequence
open GaussianFoundations Maass RankTwoForms ValuedField Filter Topology Filling Filling.Limit Canonical.Limit
open SteinbergRankThree (Bop)
open SteinbergRankThree.Bop (Deep)
open Divisor (deg volume)
open Maass.Reduction.ValuationRanks.Valuations (diag)
variable [SteinbergRankThree.Datum] {n : ℕ} {I : Type} {𝒰 : Ultrafilter I} {K : I → Lin} [∀ i, Tensor (K i)] [∀ i, ValuedField (K i)] {M : I → ℝ}
  {V : ValuedProd 𝒰 K M} (𝒴 : Sequence n V) {D E : Divisor n} {t : ℝ} {S : Set Site}

def plain (i) : Plain (𝒴.Y i) 𝒴.dim 𝒴.unit := (nonempty_plain _ (𝒴.dim_eq i) (𝒴.unit_eq i)).some

theorem exists_proj (D) : ∃ b, Tends V (fun i => (𝒴.plain i).act D D 1) b :=
  have := 𝒴.countable; Canonical.Limit.exists_limit 𝒴.scaled fun i => ((𝒴.plain i).act_one le_rfl).trans_le (lat_le_ball _)

theorem exists_jet (D E) : ∃ b, Tends V (fun i => (𝒴.plain i).jet D E) b := have := 𝒴.countable
  Canonical.Limit.exists_limit 𝒴.scaled fun i => ((𝒴.plain i).jet_le D E).trans (((𝒴.plain i).jet_self E).choose_spec.trans_le (lat_le_ball _))

def proj (D) := (𝒴.exists_proj D).choose
def jet (D E) := (𝒴.exists_jet D E).choose

theorem tends_proj (D) : Tends V (fun i => (𝒴.plain i).act D D 1) (𝒴.proj D) := Exists.choose_spec _
theorem tends_jet (D E) : Tends V (fun i => (𝒴.plain i).jet D E) (𝒴.jet D E) := Exists.choose_spec _

theorem proj_ball (D) : (𝒴.proj D).act (ball 0) = lat (𝒴.proj D).range ∧ rk (𝒴.proj D).range = 𝒴.unit * volume D := by
  have := ((fills (𝒴.tends_proj D)).congr fun i => (𝒴.plain i).act_one le_rfl).summand 𝒴.scaled
  simp only [span_act, span_ball, (𝒴.plain _).rk_part le_rfl] at this
  exact ⟨this.1, tendsto_nhds_unique this.2 tendsto_const_nhds⟩

theorem proj_proj (D) : (𝒴.proj D).comp (𝒴.proj D) = 𝒴.proj D :=
  ((𝒴.tends_proj D).comp (𝒴.tends_proj D)).unique (𝒴.tends_proj D) (.of_forall fun i => (𝒴.plain i).one_comp (.one le_rfl))

theorem jet_proj (D E) : (𝒴.jet D E).comp (𝒴.proj D) = 𝒴.jet D E :=
  ((𝒴.tends_jet D E).comp (𝒴.tends_proj D)).unique (𝒴.tends_jet D E) (.of_forall fun i => by simp [(𝒴.plain i).jet_act _ (.one le_rfl), val])

theorem jet_lat (D E) : (𝒴.jet D E).act (lat (𝒴.proj D).range) = (𝒴.jet D E).act (ball 0) := by rw [← (𝒴.proj_ball D).1, ← act_comp, jet_proj]

theorem jet_self (D) : (𝒴.jet D D).act (ball 0) = lat (𝒴.jet D D).range := by
  simpa only [span_act, span_ball] using! (((fills (𝒴.tends_jet D D)).congr fun i => ((𝒴.plain i).jet_self D).choose_spec).summand 𝒴.scaled).1

theorem jet_le (D E) : (𝒴.jet D E).act (ball 0) ≤ lat (𝒴.jet E E).range :=
  𝒴.jet_self E ▸ (fills (𝒴.tends_jet D E)).le 𝒴.scaled (fills (𝒴.tends_jet E E)) fun i => (𝒴.plain i).jet_le D E

abbrev jets : Jets n V.K Unit where
  sites := 𝒴.sites
  countable := 𝒴.countable_sites
  dim := 𝒴.dim
  unit := 𝒴.unit
  unit_pos := (nonempty_of_neBot (𝒰 : Filter I)).elim fun i => 𝒴.unit_eq i ▸ (𝒴.Y i).unit_pos
  proj := 𝒴.proj
  proj_proj := 𝒴.proj_proj
  proj_le D := (𝒴.proj_ball D).1.trans_le (lat_le_ball _)
  on_proj D := (𝒴.tends_proj D).on (.of_forall fun i => On.mono ((𝒴.plain i).on_act D) (𝒴.subset_sites i))
  rk_proj D := (𝒴.proj_ball D).2
  height := 0
  jet _ := 𝒴.jet
  jet_proj _ := 𝒴.jet_proj
  on_jet _ D E := (𝒴.tends_jet D E).on (.of_forall fun i => On.mono ((𝒴.plain i).on_jet D E) (𝒴.subset_sites i))
  lattice _ D := lat (𝒴.proj D).range
  comm _ _ := ⟨.rfl, .rfl⟩
  jet_le _ D E := by simpa [jet_lat] using (𝒴.jet_le D E).trans (lat_le_ball _)
  onto _ D E l := by
    simpa [jet_lat, jet_self] using (fills (𝒴.tends_jet D E)).eq 𝒴.scaled (fills (𝒴.tends_jet E E)) fun i => (𝒴.plain i).onto l
  into _ D E l := by
    have := 𝒴.countable
    choose ρ i e using fun i => (𝒴.plain i).into l
    obtain ⟨r, t⟩ := Canonical.Limit.exists_limit 𝒴.scaled i
    simp only [Pi.zero_apply, LinearMap.zero_apply, neg_zero]
    refine le_antisymm (le_inf inf_le_left ?_) (le_inf (lat_le_sub _) (act_le_iff.1 (by grw [jet_lat, jet_le, lat_le_ball])))
    rw [← act_one (_ ⊓ _), act_congr (b := 𝒴.proj D) ((span.mono inf_le_left).trans (by
      rw [span_sub]; exact Lin.Map.image_le_iff.2 fun x _ => by simpa [sub_eq_zero] using congr($((𝒴.proj_proj D).symm) x)))]
    nth_rw 1 [← (t.comp (𝒴.tends_jet D E)).unique (𝒴.tends_proj D) (.of_forall e)]
    rw [act_comp]; exact (act_mono _ (act_le_iff.2 inf_le_right)).trans ((fills t).le_ball 𝒴.scaled i)
  range_le _ D E := by simpa using span.mono (𝒴.jet_le D E)
  gauss := ()
  gauss_lattice _ := rfl

omit [SteinbergRankThree.Datum] in
theorem _root_.SteinbergForms.Canonical.Limit.len_inf_ball_eq_max {L : Lin} [Tensor L] [ValuedField L] {ι : Type} [Finite ι] {A : L.Mod ι} (w : A ≲ ball 0) (s t) :
    len (A ⊓ ball s) (ball t) = max (len A (ball t) - len A (ball s)) 0 := by
  obtain l | l := le_total s t
  · rw [len_eq_of_le_right A (ball_le_ball l)]; simp [len_nonneg]
  · rw [len_of_le (inf_le_of_right_le (ball_le_ball l)), max_eq_right (sub_nonpos.2 (len_mono_right A (ball_le_ball l)))]

theorem _root_.SteinbergForms.Canonical.Limit.tendsto_volume {G : I → Divisor n} (h : Tendsto (fun i => deg (G i)) 𝒰 (𝓝 (deg E))) :
    Tendsto (fun i => volume (G i)) 𝒰 (𝓝 (volume E)) := (tendsto_finsetProd _ fun k _ => (h.apply_nhds k).max tendsto_const_nhds).pow _

abbrev source : Source n V.K Unit where
  toForms := 𝒴.forms
  toJets := 𝒴.jets
  metric := 0
  gauss_metric := rfl
  mean _ := 𝒴.mean
  ae_le _ := ae_le
  height_eq _ _ := by simp [Forms.weight]
  value f _ := 𝒴.value f
  value_add := fun ⟨_, h⟩ ⟨_, k⟩ o p => funext fun _ => by
    obtain ⟨⟨_, a, h, x, o⟩, _, b, k, y, p⟩ := And.intro (exists_regular 𝒴.countable_sites h o) (exists_regular 𝒴.countable_sites k p)
    exact ((h.add' k).goes (x.add y) fun i => (o i).add (p i)).unique ((h.goes x o).add (k.goes y p)) (.of_forall (h.value_add k o p))
  value_mul := fun ⟨_, h⟩ ⟨_, k⟩ o p => funext fun _ => by
    obtain ⟨⟨_, a, h, x, o⟩, _, b, k, y, p⟩ := And.intro (exists_regular 𝒴.countable_sites h o) (exists_regular 𝒴.countable_sites k p)
    exact ((h.mul k).goes (x.mul y) fun i => (o i).mul (p i)).unique ((h.goes x o).mul (k.goes y p)) (.of_forall fun i =>
      (𝒴.Y i).gauss.value_mul (h.ring i).choose_spec (k.ring i).choose_spec ((o i).mono (𝒴.subset_sites i)) ((p i).mono (𝒴.subset_sites i)))
  value_const {c} o := funext fun _ => by
    have := 𝒴.countable
    obtain ⟨t, a, d, k⟩ := exists_goes_to 𝒴.scaled c
    choose R r q using fun i => (a i).exists_on
    obtain ⟨T, s, n, p⟩ := o.exists_countable
    obtain ⟨g, e, l⟩ := exists_perm_away n (Set.countable_iUnion r) 𝒴.countable_sites s
    have off (i) := (((q i).mono (Set.subset_iUnion R i)).perm g).mono l
    replace k : Goes V (fun i => g • a i) c := p.fixed e ▸ k.perm g
    exact ((Regular.const fun i => (d i).perm g).goes (.of_forall fun _ => k) fun i _ => off i).unique k
      (.of_forall fun i => (𝒴.Y i).gauss.value_const ((off i).mono (Set.compl_subset_compl.2 (𝒴.subset_sites i))))
  value_perm := fun {_ g} ⟨_, h⟩ o e => funext fun _ => by
    obtain ⟨_, a, h, x, o⟩ := exists_regular 𝒴.countable_sites h o
    exact ((h.perm g).goes (x.perm g) fun i => (o i).perm e).unique ((h.goes x o).perm g) (.of_forall fun i =>
      (𝒴.Y i).gauss.value_perm (h.ring i).choose_spec ((o i).mono (𝒴.subset_sites i)) fun s m => e s (𝒴.subset_sites i m))
  lenIn_value _ s t h o := 𝒴.lenIn_value h.choose_spec o s t
  rank_value _ h := 𝒴.rank_value h.choose_spec
  len_jets := fun {f} _ E s t ⟨_, h⟩ o => by
    obtain ⟨_, a, r, k, p⟩ := exists_regular 𝒴.countable_sites h o
    have T := (Canonical.Limit.tends_diag (r.goes k p)).comp (𝒴.tends_jet E E)
    dsimp only
    rw [← jet_self, ← act_comp, len_inf_ball_eq_max ((fills T).bounded 𝒴.scaled), 𝒴.lenIn_value h o, (𝒴.proj_ball E).2]
    refine tendsto_nhds_unique (((T.tendsto_len 𝒴.scaled t).sub (T.tendsto_len 𝒴.scaled s)).max tendsto_const_nhds)
      (((tendsto_length (ae_le k) s t).const_mul _).congr' (T.le.choose_spec.mono fun i l => ?_))
    dsimp only
    rw [← mul_div_assoc, ← (𝒴.plain i).len_jets E _ _ (r.ring i) ((p i).mono (𝒴.subset_sites i)), ← act_comp, len_inf_ball_eq_max (within_ball l 0),
      ← max_div_div_right (𝒴.pos i).le, zero_div, sub_div]
  maximum {D f t} _ h o d := by
    simpa [Forms.weight, Deep] using 𝒴.maximum (t := t) h fun s => (𝒴.lenIn_value h o s t).symm.trans
      (len_of_le (inf_le_of_left_le (by simpa using Bop.deep_iff.1 d)))
  exists_act {D E f} h o := by
    have := 𝒴.countable
    obtain ⟨t, a, r, k, p⟩ := exists_regular 𝒴.countable_sites h o
    obtain ⟨G, g, d⟩ := r.poles
    choose A i e using fun i => (𝒴.plain i).exists_near (D := D) (sub_le_iff_le_add.1 (g i).1) ⟨by simpa using (g i).2, (p i).mono (𝒴.subset_sites i), r.deep i⟩
    obtain ⟨B, T⟩ := (tame (.of_forall i)).exists_tends 𝒴.scaled
    refine ⟨_, .of_jet (A := B) fun _ F => ((𝒴.tends_jet E F).comp T).unique (tends_of_rank ((Canonical.Limit.tends_diag (r.goes k p)).comp (𝒴.tends_jet D F))
      ((𝒴.tends_jet E F).comp T).1 (squeeze_zero (fun _ => rk_nonneg _) (e · F) ?_)) (by simp)⟩
    rw [tendsto_sub_nhds_zero_iff]
    have : Tendsto (fun i => deg (G i + D)) 𝒰 (𝓝 (deg E)) := by simpa using d.add_const (deg D)
    exact (tendsto_volume this).const_mul _

variable {𝒴} in
theorem tends_act {a : 𝒴.Fun} {f} (g : ∀ i, Good (𝒴.Y i) (E - D) (t * M i) (a i)) (k : 𝒴.Conv a f) (o : ∀ i, Off 𝒴.sites (a i)) :
    Tends V (fun i => (𝒴.plain i).act D E (a i)) (𝒴.source.act D E f) := by
  have := 𝒴.countable
  obtain ⟨B, T⟩ := (tame (.of_forall fun i => (𝒴.plain i).act_le (g i))).exists_tends 𝒴.scaled
  rwa [𝒴.source.act_eq ⟨((𝒴.tends_proj E).comp T).unique T (.of_forall fun i => (𝒴.plain i).one_comp ⟨(g i).1, (g i).2⟩), fun _ F =>
    ((𝒴.tends_jet E F).comp T).unique ((Canonical.Limit.tends_diag ((Regular.of_mem (g · |>.1) (g · |>.3)).goes k o)).comp (𝒴.tends_jet D F))
      (.of_forall fun i => (𝒴.plain i).jet_act F ⟨(g i).1, (g i).2⟩)⟩]

variable {𝒴} in
theorem Regular.integral {a f} (h : 𝒴.Regular D 0 a) (k : 𝒴.Conv a f) (m : f ∈ 𝒴.forms.forms D) : (𝒴.source.list ()).Integral D f :=
  ⟨m, by filter_upwards [h.large, k] with x h k; simpa [Frames.List.weight, Forms.weight] using k.deep 𝒴.scaled h⟩

theorem graded : (𝒴.source.vertex ()).Graded Wall.coord := by
  classical
  have nn (f) : 0 ≤ Divisor.mono (n := n) .coord f := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg (by simp)
  have one (D f) : Fills V (fun i => lat ((𝒴.plain i).part (D - .mono .coord f) D)) (lat (𝒴.source.frames.part D (.mono .coord f))) := by
    have := (fills (tends_act (𝒴 := 𝒴) (D := D - .mono .coord f) (E := D) (t := 0) (fun i => ⟨(𝒴.Y i).one_mem (by simp [nn]), .one, by simp⟩) .one
      fun _ => .one)).congr fun i => (𝒴.plain i).act_one (sub_le_self _ (nn f))
    rwa [(this.summand 𝒴.scaled).1, span_act, span_ball] at this
  have sp {α : Type} {k} (s : Finset α) (N : α → V.K.Mod (Fin k)) : span (s.sup N) = s.sup fun j => span (N j) :=
    Finset.apply_sup_eq_sup_comp (span ·) (by simp) (by simp)
  have all (D) (s : Finset _) := ((Fills.finsetSup s (one D)).congr fun i => ((𝒴.plain i).saturated D s).symm).summand 𝒴.scaled
  simp only [sp, span_lat] at all
  refine ⟨fun D s e => (eq_of_le_of_rk_le (Finset.sup_le fun f m => le_inf (Finset.le_sup_of_le m ?_) ?_) (le_of_eq ?_)).symm, fun D s => ?_⟩
  iterate 2 exact Frames.part_anti (nn _) (Finset.sum_le_sum fun _ _ => Finset.sum_le_sum (by simp))
  · have T := (((all D s).2.add (all D {e}).2).sub (all D (s ∪ {e})).2)
    simp only [Finset.sup_union, Finset.sup_singleton, ← rk_sup_add_inf (s.sup _), add_sub_cancel_left, (𝒴.plain _).distrib] at T
    exact tendsto_nhds_unique T (by simpa only [Finset.sup_image, Function.comp_def] using (all D (s.image (· ⊔ e))).2)
  · have e {X} (l : X ≤ 𝒴.source.frames.frame D) : (𝒴.source.list ()).lattice D ⊓ sub X = lat X := by
      rw [Source.lattice_eq]; exact (inf_right_comm ..).trans (congrArg (· ⊓ ball 0) (inf_eq_right.2 (sub.mono (by simpa using l))))
    have l (f) := 𝒴.source.frames.part_le D (nn f)
    simpa only [e (l _), e (Finset.sup_le fun f _ => l f)] using (all D s).1.symm

end SteinbergForms.Canonical.Sequence
