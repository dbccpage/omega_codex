import Gln.Reciprocity.FontaineMazur.Ground.Limit.Ultraproduct

noncomputable section

open Filter Topology MetricLattice

namespace FontaineMazurTheory.Scales

variable {ι : Type} {Λ : ι → DepthSpace}

abbrev UltraSub (c : Scales ι) (E : ∀ i, Bundle (Λ i)) : Type :=
  Ultra ⟨c.filter, fun _ => 1, fun _ => one_pos, c.exists_tendsto⟩ fun i => (⊥ : (E i).Sub)

namespace UltraSub

open Ultra

theorem cut_self {Λ : DepthSpace} {E : Bundle Λ} (S : E.Sub) (Y : E.Lat) : S.cut Y Y = Y :=
  (S.cut_eq le_rfl le_rfl le_rfl).trans (sup_eq_right.2 inf_le_right)

variable {c : Scales ι} {E : ∀ i, Bundle (Λ i)} {S T : ∀ i, (E i).Sub} {ξ η : c.UltraSub E} {a b : ℝ}

theorem tendsto_dist (h : Rep S ξ) (k : Rep T η) :
    Tendsto (fun i => dist (S i) (T i)) c.filter (𝓝 (dist ξ η)) :=
  (h.tendsto_dist k).congr fun _ => div_one _

theorem tendsto_val (h : Rep S ξ) : Tendsto (fun i => val (S i)) c.filter (𝓝 (val ξ)) :=
  (h.tendsto_val fun _ => Bundle.val_bot _).congr fun _ => div_one _

theorem tendsto_relVal (h : Rep S ξ) (k : Rep T η) :
    Tendsto (fun i => relVal (S i) (T i)) c.filter (𝓝 (relVal ξ η)) :=
  (h.tendsto_relVal k).congr fun _ => div_one _

def DegGE (ξ : c.UltraSub E) (a : ℝ) : Prop :=
  ∃ S, Rep S ξ ∧ ∀ b < a, ∀ᶠ i in c.filter, (S i).DegGE (b * c.factor i)

def FinDeg (ξ : c.UltraSub E) : Prop := ∃ a, DegGE ξ a

def deg (ξ : c.UltraSub E) : ℝ := sSup {a | DegGE ξ a}

theorem DegGE.mono (h : DegGE ξ a) (le : b ≤ a) : DegGE ξ b :=
  h.imp fun _ h => ⟨h.1, fun _ lt => h.2 _ (lt.trans_le le)⟩

theorem degGE_of_rep (h : Rep S ξ) (le : ∀ᶠ i in c.filter, (S i).DegGE (a * c.factor i)) : DegGE ξ a :=
  ⟨S, h, fun _ lt => le.mono fun i le =>
    ⟨le.1, (mul_le_mul_of_nonneg_right lt.le (c.factor_pos i).le).trans le.2⟩⟩

theorem DegGE.of_approx (h : ∀ ε > 0, ∃ η, dist η ξ < ε ∧ DegGE η (a - ε)) : DegGE ξ a := by
  have key (ε) (pos : ε > 0) : ∀ᶠ i in c.filter,
      ∃ T : (E i).Sub, dist T (ξ.out i) ≤ ε ∧ T.DegGE ((a - ε) * c.factor i) := by
    obtain ⟨η, near, T, hT, le⟩ := h _ (half_pos pos)
    filter_upwards [(tendsto_dist hT ξ.rep).eventually_le_const (near.trans (half_lt_self pos)),
      le (a - ε) (by linarith)] with i h₁ h₂ using ⟨_, h₁, h₂⟩
  obtain ⟨ε, -, small, key⟩ := c.exists_diagonal_pos key
  obtain ⟨T, hT⟩ := skolem.1 key
  refine ⟨T, ξ.rep.near small rfl (hT.mono fun _ h => (div_one _).trans_le h.1), fun b lt => ?_⟩
  filter_upwards [hT, small.eventually_le_const (sub_pos.2 lt)] with i h le
  exact ⟨h.2.1, (mul_le_mul_of_nonneg_right (by linarith) (c.factor_pos i).le).trans h.2.2⟩

theorem isClosed_degGE (a : ℝ) : IsClosed {ξ : c.UltraSub E | DegGE ξ a} :=
  isClosed_of_closure_subset fun ξ h => DegGE.of_approx fun ε pos =>
    have ⟨η, le, near⟩ := Metric.mem_closure_iff.1 h ε pos
    ⟨η, by rwa [dist_comm], DegGE.mono le (by linarith)⟩

theorem degGE_base : DegGE (base _ _ : c.UltraSub E) 0 :=
  degGE_of_rep (rep_base _ _) (.of_forall fun _ => ⟨.bot, by simp⟩)

variable (c) in
def mk (S : ∀ i, (E i).Sub) : c.UltraSub E := of _ _ S

variable [tame : c.IsTame E]

variable (c) in
theorem rep_mk (S : ∀ i, (E i).Sub) : Rep S (mk c S) := by
  obtain ⟨C, h⟩ := tame.dim_le
  refine (rep_base _ _).bounded (tendsto_const_nhds (x := C)) (h.mono fun i h => (div_one _).trans_le ?_)
  rw [dist_comm, dist_of_le bot_le, Bundle.val_bot, sub_zero]
  exact (val_mono le_top).trans h

variable (c E) in
theorem exists_bound : ∃ C, ∀ᶠ i in c.filter, -C * c.factor i ≤ (⊤ : (E i).Sub).deg ∧
    ∀ S : (E i).Sub, S.FinDeg → S.deg ≤ C * c.factor i := by
  obtain ⟨C, h⟩ := tame.dim_le
  obtain ⟨t, k⟩ := tame.deg_le 1 one_pos
  refine ⟨|t| * C + 1, ?_⟩
  filter_upwards [h, k] with i h k
  have le (S : (E i).Sub) : (t * val S + 1) * c.factor i ≤ (|t| * C + 1) * c.factor i :=
    mul_le_mul_of_nonneg_right (add_le_add (mul_le_mul (le_abs_self t) ((val_mono le_top).trans h)
      (CompleteMetricLattice.val_nonneg S) (abs_nonneg t)) le_rfl) (c.factor_pos i).le
  refine ⟨?_, fun S hS => (k S hS).1.trans (le S)⟩
  have := (k ⊥ .bot).2
  rw [Bundle.val_bot, sub_zero, Bundle.Sub.deg_bot, ← Bundle.val_top] at this
  linarith [le ⊤]

variable (c E) in
theorem exists_forall_le : ∃ C, ∀ (ξ : c.UltraSub E) a, DegGE ξ a → a ≤ C := by
  obtain ⟨C, h⟩ := exists_bound c E
  refine ⟨C, fun ξ a ⟨S, _, k⟩ => le_of_forall_lt_imp_le_of_dense fun b lt => ?_⟩
  obtain ⟨i, h, k⟩ := (h.and (k b lt)).exists
  exact le_of_mul_le_mul_right (k.2.trans (h.2 _ k.1)) (c.factor_pos i)

theorem DegGE.le (h : DegGE ξ a) : a ≤ deg ξ :=
  le_csSup ((exists_forall_le c E).imp fun _ h a ha => h ξ a ha) h

omit tame in
theorem FinDeg.degGE (h : FinDeg ξ) : DegGE ξ (deg ξ) := .of_approx fun ε pos =>
  have ⟨_, ha, lt⟩ := exists_lt_of_lt_csSup (s := {a | DegGE ξ a}) h (sub_lt_self (deg ξ) pos)
  ⟨ξ, by simpa, DegGE.mono ha lt.le⟩

theorem degGE_iff : DegGE ξ a ↔ FinDeg ξ ∧ a ≤ deg ξ := ⟨fun h => ⟨⟨a, h⟩, h.le⟩, fun h => h.1.degGE.mono h.2⟩

theorem eventually_deg_lt (h : Rep S ξ) (fin : ∀ i, (S i).FinDeg) (lt : deg ξ < a) :
    ∀ᶠ i in c.filter, (S i).deg / c.factor i < a := by
  by_contra no
  exact lt.not_ge (degGE_of_rep h ((Ultrafilter.eventually_not.2 no).mono fun i h =>
    ⟨fin i, (le_div_iff₀ (c.factor_pos i)).1 (not_lt.1 h)⟩)).le

theorem FinDeg.exists_best (h : FinDeg ξ) : ∃ S, Rep S ξ ∧ (∀ i, (S i).FinDeg) ∧
    Tendsto (fun i => (S i).deg / c.factor i) c.filter (𝓝 (deg ξ)) := by
  obtain ⟨S, hS, le⟩ := h.degGE
  have ex (i : ι) : ∃ T : (E i).Sub, T.FinDeg ∧ ((S i).FinDeg → T = S i) := by
    by_cases h : (S i).FinDeg
    exacts [⟨_, h, fun _ => rfl⟩, ⟨⊥, .bot, fun k => (h k).elim⟩]
  choose T fin eq using ex
  have hT : Rep T ξ := hS.near tendsto_const_nhds rfl
    ((le _ (sub_one_lt _)).mono fun i h => by simp [eq i h.1])
  refine ⟨T, hT, fin, tendsto_order.2 ⟨fun a lt => ?_, fun a => eventually_deg_lt hT fin⟩⟩
  obtain ⟨b, lt, lt'⟩ := exists_between lt
  filter_upwards [le b lt'] with i h
  rw [eq i h.1]
  exact lt.trans_le ((le_div_iff₀ (c.factor_pos i)).2 h.2)

theorem deg_base : deg (base _ _ : c.UltraSub E) = 0 := by
  refine le_antisymm (le_of_forall_pos_le_add fun ε pos => ?_) degGE_base.le
  obtain ⟨S, hS, fin, best⟩ := FinDeg.exists_best (c := c) (E := E) ⟨_, degGE_base⟩
  obtain ⟨t, h⟩ := tame.deg_le ε pos
  have := le_of_tendsto_of_tendsto best (((tendsto_val hS).const_mul t).add_const ε)
    (h.mono fun i h => (div_le_iff₀ (c.factor_pos i)).2 (h _ (fin i)).1)
  rwa [val_base, mul_zero] at this

theorem finDeg_top : FinDeg (mk c fun i => (⊤ : (E i).Sub)) :=
  have ⟨_, h⟩ := exists_bound c E
  ⟨_, degGE_of_rep (rep_mk c _) (h.mono fun _ h => ⟨.top, h.1⟩)⟩

theorem FinDeg.sup_inf (h : FinDeg ξ) (k : FinDeg η) : FinDeg (ξ ⊔ η) ∧ FinDeg (ξ ⊓ η) := by
  obtain ⟨a, S, hS, ha⟩ := h
  obtain ⟨b, T, hT, hb⟩ := k
  obtain ⟨C, hC⟩ := exists_bound c E
  have key : ∀ᶠ i in c.filter, (S i ⊔ T i).DegGE ((a + b - 2 - C) * c.factor i) ∧
      (S i ⊓ T i).DegGE ((a + b - 2 - C) * c.factor i) := by
    filter_upwards [ha _ (sub_one_lt a), hb _ (sub_one_lt b), hC] with i ⟨s, ha⟩ ⟨t, hb⟩ hC
    have := liouville s t le_rfl
    simp [contact, lengthMod, Bundle.Sub.red, cut_self, relVal] at this
    exact ⟨⟨s.sup t, by linarith [hC.2 _ (s.inf t)]⟩, s.inf t, by linarith [hC.2 _ (s.sup t)]⟩
  exact ⟨⟨_, degGE_of_rep (hS.sup hT) (key.mono fun _ h => h.1)⟩, _,
    degGE_of_rep (hS.inf hT) (key.mono fun _ h => h.2)⟩

variable (c E) in
def approximable : Sublattice (c.UltraSub E) where
  carrier := closure {ξ | FinDeg ξ}
  supClosed' _ ha _ hb := map_mem_closure₂ continuous_sup ha hb fun _ h _ k => (FinDeg.sup_inf h k).1
  infClosed' _ ha _ hb := map_mem_closure₂ continuous_inf ha hb fun _ h _ k => (FinDeg.sup_inf h k).2

theorem FinDeg.mem (h : FinDeg ξ) : ξ ∈ approximable c E := subset_closure (s := {ξ | FinDeg ξ}) h

variable (c E) in
@[reducible] def completeMetricLattice : CompleteMetricLattice (approximable c E) :=
  letI : BoundedOrder (approximable c E) :=
    { top := ⟨_, finDeg_top.mem⟩
      bot := ⟨_, FinDeg.mem ⟨_, degGE_base⟩⟩
      le_top ξ := ξ.1.rep.le (rep_mk c _) fun _ => le_top
      bot_le ξ := (rep_base _ _).le ξ.1.rep fun _ => bot_le }
  letI : MetricLattice (approximable c E) :=
    { val a := val a.1
      val_sup_add_val_inf a b := val_sup_add_val_inf a.1 b.1
      dist_eq a b := dist_eq a.1 b.1 }
  haveI : CompleteSpace (approximable c E) :=
    (isClosed_closure (s := {ξ : c.UltraSub E | FinDeg ξ})).completeSpace_coe
  .ofBounded _ val_base

end UltraSub

end FontaineMazurTheory.Scales
