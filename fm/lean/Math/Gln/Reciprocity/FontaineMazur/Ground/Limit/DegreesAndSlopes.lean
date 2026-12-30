import Gln.Reciprocity.FontaineMazur.Ground.Limit.Basic
import Gln.Reciprocity.FontaineMazur.Ground.Limit.Semicontinuity
import Gln.Reciprocity.FontaineMazur.Ground.Slope.HarderNarasimhanSteps
import Gln.Reciprocity.FontaineMazur.Ground.Lattice.BoundedLatticeVolumes

noncomputable section

open Filter Topology MetricLattice

namespace FontaineMazurTheory.Scales

open Bundle

variable {ι : Type} {c : Scales ι} {Λ : ι → DepthSpace} {Λ' : DepthSpace} {D : c.DepthLimit Λ Λ'}
  {E : ∀ i, Bundle (Λ i)} {E' : Bundle Λ'} {a b : ℝ}

variable (c E) in
def SlopesVanish : Prop := ∀ ε > (0 : ℝ), ∀ᶠ i in c.filter,
  -ε * c.factor i ≤ (⊤ : (E i).Sub).deg ∧ ∀ S : (E i).Sub, S.FinDeg → S.deg ≤ ε * c.factor i

theorem SlopesVanish.isTame (h : c.SlopesVanish E) (dim : ∀ᶠ i in c.filter, (E i).dim ≤ a) :
    c.IsTame E := ⟨⟨a, dim⟩, fun ε pos => ⟨0, (h _ (half_pos pos)).mono fun i h S hS => by
  have := mul_pos pos (c.factor_pos i)
  constructor <;> linarith [h.1, h.2 S hS]⟩⟩

theorem isTame_of_slopes {C : ℝ} (dim : ∀ᶠ i in c.filter, (E i).dim ≤ C)
    (ge : ∀ᶠ i in c.filter, SlopesGE Sub.deg (⊥ : (E i).Sub) ⊤ (a * c.factor i))
    (le : ∀ᶠ i in c.filter, SlopesLE Sub.deg (⊥ : (E i).Sub) ⊤ (b * c.factor i)) : c.IsTame E := by
  refine ⟨⟨C, dim⟩, fun ε pos => ⟨max b (-a), ?_⟩⟩
  filter_upwards [ge, le] with i ge le S hS
  have h₁ := le.bound hS bot_le le_top
  have h₂ := ge.bound hS bot_le le_top
  simp only [Sub.deg_bot, Bundle.val_bot, Bundle.val_top] at h₁ h₂
  have p := c.factor_pos i
  have v₁ := mul_nonneg p.le (CompleteMetricLattice.val_nonneg S)
  have v₂ : 0 ≤ c.factor i * ((E i).dim - val S) := mul_nonneg p.le (sub_nonneg.2 (val_mono le_top))
  constructor <;> nlinarith [le_max_left b (-a), le_max_right b (-a)]

theorem isTame_const [c.IsBddBelow] {Λ : DepthSpace} (E : Bundle Λ) : c.IsTame fun _ => E := by
  obtain ⟨m, m_pos, hm⟩ := IsBddBelow.exists_le (c := c)
  refine ⟨⟨_, .of_forall fun _ => le_rfl⟩, fun ε pos => ?_⟩
  obtain ⟨t₁, p₁, h₁⟩ := exists_deg_le_add_dist (⊥ : E.Sub) (mul_pos pos m_pos)
  obtain ⟨t₂, p₂, h₂⟩ := exists_deg_le_add_dist (⊤ : E.Sub) (mul_pos pos m_pos)
  refine ⟨(t₁ + t₂) / m, hm.mono fun i le S hS => ?_⟩
  have key (X : E.Sub) : (t₁ + t₂) * dist S X + ε * m ≤ ((t₁ + t₂) / m * dist S X + ε) * c.factor i :=
    calc _ = ((t₁ + t₂) / m * dist S X + ε) * m := by field_simp
      _ ≤ _ := by gcongr
  rw [← dist_top_eq, ← dist_bot_eq]
  constructor
  · linarith [h₁ S hS, key ⊥, Sub.deg_bot (E := E), mul_nonneg p₂ (dist_nonneg (x := S) (y := ⊥))]
  · linarith [h₂ S hS, key ⊤, mul_nonneg p₁ (dist_nonneg (x := S) (y := ⊤))]

attribute [instance] isTame_const

instance (G : ∀ i, Ground (Λ i)) : c.IsTame fun i => (G i).toBundle :=
  c.isTame_of_isNeutral _ (.of_forall fun i => (G i).dim_eq.le)

namespace BundleLimit

variable (A : c.BundleLimit D E E')

include A in
theorem isNeutral_of_slopesVanish (h : c.SlopesVanish E) : E'.IsNeutral := by
  have le {S' : E'.Sub} (fin : S'.FinDeg) : S'.deg ≤ 0 := by
    obtain ⟨S, -, fin, lim⟩ := A.exists_best fin
    exact le_of_forall_gt_imp_ge_of_dense fun ε pos =>
      le_of_tendsto_div lim ((h ε pos).mono fun i h => h.2 _ (fin i))
  refine ⟨(le .top).antisymm (A.top.degGE_of_forall_lt fun b lt => ?_).le, le⟩
  exact (h _ (neg_pos.2 lt)).mono fun i h => ⟨.top, by simpa using h.1⟩

include A in
theorem isNeutral [∀ i, (E i).IsNeutral] : E'.IsNeutral := A.isNeutral_of_slopesVanish fun ε pos => .of_forall fun i =>
  have p := (mul_pos pos (c.factor_pos i)).le
  ⟨by simpa using p, fun _ h => (IsNeutral.deg_nonpos h).trans p⟩

structure Best (S : ∀ i, (E i).Sub) (S' : E'.Sub) : Prop where
  subLim : A.SubLim S S'
  finDeg : S'.FinDeg
  eventually_finDeg : ∀ᶠ i in c.filter, (S i).FinDeg
  tendsto_deg : Tendsto (fun i => (S i).deg / c.factor i) c.filter (𝓝 S'.deg)

variable {S T : ∀ i, (E i).Sub} {S' T' X' : E'.Sub} {Y : ∀ i, (E i).Lat} {Y' : E'.Lat} {s : ι → ℝ}

theorem exists_best_family (h : S'.FinDeg) : ∃ S, A.Best S S' ∧ ∀ i, (S i).FinDeg :=
  have ⟨S, l, fin, lim⟩ := A.exists_best h; ⟨S, ⟨l, h, .of_forall fin, lim⟩, fin⟩

theorem best_bot : A.Best (fun _ => ⊥) ⊥ := ⟨.bot, .bot, by simp, by simp⟩

variable {A}

theorem SubLim.eventually_deg_le (h : A.SubLim S S') (lt : S'.FinDeg → S'.deg < a) :
    ∀ᶠ i in c.filter, (S i).FinDeg → (S i).deg ≤ a * c.factor i := by
  by_contra no
  have := h.degGE (a := a) <| (Ultrafilter.eventually_not.2 no).mono fun i h => by
    push Not at h; exact ⟨h.1, h.2.le⟩
  exact (lt this.1).not_ge this.2

theorem SubLim.best_of_deg_le (h : A.SubLim S S') (le : S'.FinDeg → S'.deg ≤ a)
    (ge : ∀ b < a, ∀ᶠ i in c.filter, (S i).DegGE (b * c.factor i)) : A.Best S S' := by
  have k := h.degGE_of_forall_lt ge
  have fin := (ge _ (sub_one_lt a)).mono fun _ h => h.1
  refine ⟨h, k.1, fin, tendsto_order.2 ⟨fun b lt => ?_, fun b lt => ?_⟩⟩ <;>
    obtain ⟨m, h₁, h₂⟩ := exists_between lt
  · exact (ge m (h₂.trans_le (le k.1))).mono fun i h => h₁.trans_le ((le_div_iff₀ (c.factor_pos i)).2 h.2)
  · filter_upwards [fin, h.eventually_deg_le fun _ => h₁] with i fin h
    exact ((div_le_iff₀ (c.factor_pos i)).2 (h fin)).trans_lt h₂

theorem SubLim.best_of_degGE_zero [E'.IsNeutral] (h : A.SubLim S S')
    (ge : ∀ᶠ i in c.filter, (S i).DegGE 0) : A.Best S S' :=
  h.best_of_deg_le IsNeutral.deg_nonpos fun _ lt =>
    ge.mono fun i h => ⟨h.1, (mul_neg_of_neg_of_pos lt (c.factor_pos i)).le.trans h.2⟩

theorem SubLim.best_of_forall_le (h : A.SubLim S S') (fin : ∀ᶠ i in c.filter, (S i).FinDeg)
    (le : ∀ ε > (0 : ℝ), ∃ t : ℝ, ∀ᶠ i in c.filter, ∀ X : (E i).Sub, X.FinDeg →
      X.deg ≤ (S i).deg + (t * dist X (S i) + ε) * c.factor i) : A.Best S S' := by
  have fin' : S'.FinDeg := by
    obtain ⟨t, le⟩ := le 1 one_pos
    refine (h.degGE (a := -(t * dist ⊥ S' + 2)) ?_).1
    filter_upwards [fin, le, ((A.bot.tendsto_dist h).const_mul t).eventually_le_const (lt_add_one _)]
      with i fin le near
    exact ⟨fin, by nlinarith [le ⊥ .bot, Sub.deg_bot (E := E i), c.factor_pos i]⟩
  obtain ⟨X, l, finX, lim⟩ := A.exists_best fin'
  refine h.best_of_deg_le (fun _ => le_rfl) fun b lt => ?_
  obtain ⟨ε, pos, eq⟩ : ∃ ε > 0, S'.deg = b + 3 * ε := ⟨(S'.deg - b) / 3, by linarith, by ring⟩
  obtain ⟨t, le⟩ := le ε pos
  filter_upwards [fin, le, eventually_ge_of_tendsto_div lim (b := b + 2 * ε) (by linarith),
    ((l.tendsto_dist h).const_mul t).eventually_le_const (u := ε) (by simpa)] with i fin le ge near
  exact ⟨fin, by nlinarith [le _ (finX i), c.factor_pos i]⟩

theorem Best.eventually_deg_le (h : A.Best S S') {ε : ℝ} (pos : 0 < ε) :
    ∃ t ≥ (0 : ℝ), ∀ᶠ i in c.filter, ∀ X : (E i).Sub, X.FinDeg →
      X.deg ≤ (S i).deg + (t * dist X (S i) + ε) * c.factor i := by
  obtain ⟨t, nonneg, le⟩ := exists_deg_le_add_dist S' (half_pos pos)
  refine ⟨t, nonneg, c.eventually_forall fun X no => ?_⟩
  simp only [Classical.not_imp, not_le] at no
  obtain ⟨X', l⟩ : A.HasLim X := .of_degGE (a := S'.deg - 1) <| by
    filter_upwards [no, eventually_ge_of_tendsto_div h.tendsto_deg (sub_one_lt _)] with i no ge
    have := c.factor_pos i
    exact ⟨no.1, ge.trans ((le_add_of_nonneg_right (by positivity)).trans no.2.le)⟩
  have := l.degGE_of_tendsto (no.mono fun i h => ⟨h.1, h.2.le⟩) (a := S'.deg + (t * dist X' S' + ε)) <| by
    simpa [add_div] using h.tendsto_deg.add (((l.tendsto_dist h.subLim).const_mul t).add_const ε)
  linarith [le X' this.1, this.2]

theorem SubLim.best_of_slopes (h : A.SubLim S S')
    (ge : ∀ᶠ i in c.filter, SlopesGE Sub.deg ⊥ (S i) (a * c.factor i))
    (le : ∀ᶠ i in c.filter, SlopesLE Sub.deg (S i) ⊤ (b * c.factor i)) : A.Best S S' := by
  refine h.best_of_forall_le (ge.mono fun _ h => h.finDeg_right) fun ε pos => ⟨max b (-a), ?_⟩
  filter_upwards [ge, le] with i ge le X hX
  have h₁ := le.bound (hX.sup le.finDeg_left) le_sup_right le_top
  have h₂ := ge.bound (hX.inf le.finDeg_left) bot_le inf_le_right
  have p := c.factor_pos i
  have v₁ := mul_nonneg p.le (sub_nonneg.2 (val_mono (le_sup_right : S i ≤ X ⊔ S i)))
  have v₂ := mul_nonneg p.le (sub_nonneg.2 (val_mono (inf_le_right : X ⊓ S i ≤ S i)))
  rw [MetricLattice.dist_eq]
  nlinarith [le_max_left b (-a), le_max_right b (-a), deg_add_deg_le hX le.finDeg_left]

variable (A) in
theorem best_top [h : c.IsTame E] : A.Best (fun _ => ⊤) ⊤ :=
  A.top.best_of_forall_le (by simp) fun ε pos => (h.deg_le ε pos).imp fun _ h =>
    h.mono fun _ h X hX => dist_top_eq X ▸ (h X hX).2

theorem HasLim.of_slopesGE (ge : ∀ᶠ i in c.filter, SlopesGE Sub.deg ⊥ (S i) (a * c.factor i)) :
    A.HasLim S := by
  refine .of_degGE (a := -(|a| * (E'.dim + 1))) ?_
  filter_upwards [ge, A.tendsto_dim.eventually_le_const (lt_add_one _)] with i ge dim
  have h := ge.bound .bot le_rfl bot_le
  simp only [Sub.deg_bot, Bundle.val_bot, sub_zero] at h
  have le : val (S i) ≤ E'.dim + 1 := (val_mono le_top).trans dim
  have : -(|a| * (E'.dim + 1)) ≤ a * val (S i) := by
    nlinarith [CompleteMetricLattice.val_nonneg (S i), neg_abs_le a, abs_nonneg a]
  exact ⟨ge.finDeg_right, by nlinarith [c.factor_pos i]⟩

namespace Best

theorem deg_eq (h : A.Best S S') (eq : ∀ᶠ i in c.filter, (S i).deg = a * c.factor i) : S'.deg = a :=
  eq_of_tendsto_div h.tendsto_deg eq

theorem tendsto_lat_deg (h : A.Best S S') (k : A.LatLim Y Y') :
    Tendsto (fun i => (Y i).deg (S i) / c.factor i) c.filter (𝓝 (Y'.deg S')) := by
  simpa only [Lat.deg, add_div] using h.tendsto_deg.add (h.subLim.tendsto_vol k)

theorem eventually_degGE (h : A.Best S S') (lt : a < S'.deg) :
    ∀ᶠ i in c.filter, (S i).DegGE (a * c.factor i) := by
  filter_upwards [h.eventually_finDeg, eventually_ge_of_tendsto_div h.tendsto_deg lt] with i h₁ h₂
    using ⟨h₁, h₂⟩

theorem sup_inf (hS : A.Best S S') (hT : A.Best T T')
    (le : (S' ⊔ T').deg + (S' ⊓ T').deg ≤ S'.deg + T'.deg) :
    A.Best (fun i => S i ⊔ T i) (S' ⊔ T') ∧ A.Best (fun i => S i ⊓ T i) (S' ⊓ T') := by
  have key {U V U' V'} (hU : A.SubLim U U') (hV : A.SubLim V V') (le : U'.deg + V'.deg ≤ S'.deg + T'.deg)
      (ge : ∀ i, (S i).FinDeg → (T i).FinDeg →
        (U i).FinDeg ∧ (V i).FinDeg ∧ (S i).deg + (T i).deg ≤ (U i).deg + (V i).deg) : A.Best U U' := by
    refine hU.best_of_deg_le (fun _ => le_rfl) fun b lt => ?_
    obtain ⟨ε, pos, eq⟩ : ∃ ε > 0, U'.deg = b + 3 * ε := ⟨(U'.deg - b) / 3, by linarith, by ring⟩
    filter_upwards [hS.eventually_degGE (sub_lt_self _ pos), hT.eventually_degGE (sub_lt_self _ pos),
      hV.eventually_deg_le fun _ => lt_add_of_pos_right _ pos] with i h₁ h₂ h₃
    obtain ⟨u, v, ge⟩ := ge i h₁.1 h₂.1
    exact ⟨u, by nlinarith [h₁.2, h₂.2, h₃ v, c.factor_pos i]⟩
  have sup := hS.subLim.sup hT.subLim
  have inf := hS.subLim.inf hT.subLim
  exact ⟨key sup inf le fun i s t => ⟨s.sup t, s.inf t, deg_add_deg_le s t⟩,
    key inf sup (by linarith) fun i s t => ⟨s.inf t, s.sup t, by linarith [deg_add_deg_le s t]⟩⟩

theorem sup_of_le (hS : A.Best S S') (hT : A.Best T T') (le : T' ≤ S') : A.Best (fun i => S i ⊔ T i) S' := by
  simpa [le] using (hS.sup_inf hT (by simp [le])).1

theorem inf_of_le (hT : A.Best T T') (hS : A.Best S S') (le : T' ≤ S') : A.Best (fun i => T i ⊓ S i) T' := by
  simpa [le] using (hT.sup_inf hS (by simp [le, add_comm])).2

theorem exists_between (hT : A.Best T T') (hS : A.Best S S') (fin : X'.FinDeg) (h₁ : T' ≤ X')
    (h₂ : X' ≤ S') : ∃ X, A.Best X X' ∧ ∀ i, X i ≤ S i ∧ (T i ≤ S i → T i ≤ X i) :=
  have ⟨_, best, _⟩ := A.exists_best_family fin
  ⟨_, (best.sup_of_le hT h₁).inf_of_le hS h₂, fun _ => ⟨inf_le_right, le_inf le_sup_right⟩⟩

end Best

variable (A) in
theorem exists_best_pair (hT : T'.FinDeg) (hS : S'.FinDeg) (le : T' ≤ S') :
    ∃ T S, A.Best T T' ∧ A.Best S S' ∧ ∀ i, T i ≤ S i ∧ (T i).FinDeg ∧ (S i).FinDeg :=
  have ⟨_, t, ft⟩ := A.exists_best_family hT
  have ⟨_, s, fs⟩ := A.exists_best_family hS
  ⟨_, _, t.inf_of_le s le, s, fun i => ⟨inf_le_right, (ft i).inf (fs i), fs i⟩⟩

variable {f : ∀ i, (E i).Sub → ℝ} {f' : E'.Sub → ℝ} {e : ι → ℝ}

variable (A f f') in
def DegLim : Prop := ∃ Y Y', A.LatLim Y Y' ∧ f = (fun i => (Y i).deg) ∧ f' = Y'.deg

variable (A) in
theorem degLim : A.DegLim (fun _ => Sub.deg) Sub.deg :=
  ⟨_, _, .o, funext fun _ => Sub.deg_eq_o_deg, Sub.deg_eq_o_deg⟩

theorem LatLim.degLim (h : A.LatLim Y Y') : A.DegLim (fun i => (Y i).deg) Y'.deg := ⟨_, _, h, rfl, rfl⟩

namespace DegLim

variable (d : A.DegLim f f')
include d

theorem isDegree (i) : IsDegree (f i) := by obtain ⟨Y, Y', -, rfl, rfl⟩ := d; infer_instance

theorem isDegree_lim : IsDegree f' := by obtain ⟨Y, Y', -, rfl, rfl⟩ := d; infer_instance

theorem tendsto (h : A.Best S S') : Tendsto (fun i => f i (S i) / c.factor i) c.filter (𝓝 (f' S')) := by
  obtain ⟨Y, Y', l, rfl, rfl⟩ := d; exact h.tendsto_lat_deg l

theorem le_of_tendsto (h : A.SubLim S S') (hs : Tendsto s c.filter (𝓝 a))
    (le : ∀ᶠ i in c.filter, (S i).FinDeg ∧ s i * c.factor i ≤ f i (S i)) : S'.FinDeg ∧ a ≤ f' S' := by
  obtain ⟨Y, Y', l, rfl, rfl⟩ := d
  have := h.degGE_of_tendsto (a := a - Y'.vol S') (le.mono fun i h => ⟨h.1, sub_le_iff_le_add.2 h.2⟩)
    (by simpa [sub_div] using hs.sub (h.tendsto_vol l))
  exact ⟨this.1, sub_le_iff_le_add.1 this.2⟩

theorem hasLim (hs : Tendsto s c.filter (𝓝 a))
    (le : ∀ᶠ i in c.filter, (S i).FinDeg ∧ s i * c.factor i ≤ f i (S i)) : A.HasLim S := by
  obtain ⟨Y, Y', l, rfl, rfl⟩ := d
  refine .of_degGE (a := a - 1 - (relVal Y' E'.o + 1)) ?_
  filter_upwards [le, hs.eventually_const_le (sub_one_lt _),
    eventually_le_of_tendsto_div (l.tendsto_relVal .o) (lt_add_one _)] with i h₁ h₂ h₃
  have := congrFun Sub.deg_eq_o_deg (S i)
  simp only [Lat.deg] at this h₁
  exact ⟨h₁.1, by nlinarith [h₁.2, (Y i).vol_sub_vol_le (E i).o (S i), c.factor_pos i]⟩

theorem slopeExcess_le (hS : A.Best S S') (hT : A.SubLim T T') (hs : Tendsto s c.filter (𝓝 a))
    (he : Tendsto e c.filter (𝓝 b)) (h : ∀ᶠ i in c.filter, FinLE (T i) (S i) ∧
      slopeExcess (f i) (T i) (S i) (s i * c.factor i) ≤ e i * c.factor i) :
    FinLE T' S' ∧ slopeExcess f' T' S' a ≤ b := by
  have le : T' ≤ S' := hT.le hS.subLim (h.mono fun _ h => h.1.le)
  have := d.isDegree
  have key (X' : E'.Sub) (fin : X'.FinDeg) (h₁ : T' ≤ X') (h₂ : X' ≤ S') :
      T'.FinDeg ∧ f' X' - a * (val X' - val T') - b ≤ f' T' := by
    obtain ⟨X, best, inside⟩ := A.best_bot.exists_between hS fin bot_le h₂
    have := d.le_of_tendsto (best.subLim.inf hT)
      (((d.tendsto best).sub (hs.mul ((best.subLim.sup hT).tendsto_val.sub hT.tendsto_val))).sub he) <| by
      filter_upwards [h, best.eventually_finDeg] with i h fin
      have t := h.1.finDeg_left
      refine ⟨fin.inf t, ?_⟩
      linarith [h.2, IsDegree.supermodular (f i) fin t,
        le_slopeExcess (f i) (s i * c.factor i) (fin.sup t) le_sup_right (sup_le (inside i).1 h.1.le),
        div_mul_cancel₀ (f i (X i)) (c.factor_ne i)]
    rwa [inf_eq_right.2 h₁, sup_eq_left.2 h₁] at this
  have fin : FinLE T' S' := ⟨le, (key _ hS.finDeg le le_rfl).1, hS.finDeg⟩
  exact ⟨fin, FontaineMazurTheory.slopeExcess_le fin fun X h₀ h₁ h₂ => by linarith [(key X h₀ h₁ h₂).2]⟩

theorem slopeDeficit_le (hT : A.Best T T') (hS : A.SubLim S S') (hs : Tendsto s c.filter (𝓝 a))
    (he : Tendsto e c.filter (𝓝 b)) (h : ∀ᶠ i in c.filter, FinLE (T i) (S i) ∧
      slopeDeficit (f i) (T i) (S i) (s i * c.factor i) ≤ e i * c.factor i) :
    FinLE T' S' ∧ slopeDeficit f' T' S' a ≤ b := by
  have le : T' ≤ S' := hT.subLim.le hS (h.mono fun _ h => h.1.le)
  have := d.isDegree
  have key (X' : E'.Sub) (fin : X'.FinDeg) (h₁ : T' ≤ X') (h₂ : X' ≤ S') :
      S'.FinDeg ∧ f' X' + a * (val S' - val X') - b ≤ f' S' := by
    obtain ⟨X, best, inside⟩ : ∃ X, A.Best X X' ∧ ∀ i, T i ≤ X i :=
      have ⟨_, best, _⟩ := A.exists_best_family fin; ⟨_, best.sup_of_le hT h₁, fun _ => le_sup_right⟩
    have := d.le_of_tendsto (best.subLim.sup hS)
      (((d.tendsto best).add (hs.mul (hS.tendsto_val.sub (best.subLim.inf hS).tendsto_val))).sub he) <| by
      filter_upwards [h, best.eventually_finDeg] with i h fin
      have t := h.1.finDeg_right
      refine ⟨fin.sup t, ?_⟩
      linarith [h.2, IsDegree.supermodular (f i) fin t,
        le_slopeDeficit (f i) (s i * c.factor i) (fin.inf t) (le_inf (inside i) h.1.le) inf_le_right,
        div_mul_cancel₀ (f i (X i)) (c.factor_ne i)]
    rwa [inf_eq_left.2 h₂, sup_eq_right.2 h₂] at this
  have fin : FinLE T' S' := ⟨le, hT.finDeg, (key _ hT.finDeg le_rfl le).1⟩
  exact ⟨fin, FontaineMazurTheory.slopeDeficit_le fin fun X h₀ h₁ h₂ => by linarith [(key X h₀ h₁ h₂).2]⟩

theorem slopesLE (hS : A.Best S S') (hT : A.SubLim T T') (hs : Tendsto s c.filter (𝓝 a))
    (h : ∀ᶠ i in c.filter, SlopesLE (f i) (T i) (S i) (s i * c.factor i)) : SlopesLE f' T' S' a :=
  have := d.isDegree_lim
  (d.slopeExcess_le hS hT hs tendsto_const_nhds
    (h.mono fun _ h => ⟨h.finLE, by simp [h.slopeExcess_eq]⟩)).elim slopesLE_of_slopeExcess_nonpos

theorem slopesGE (hT : A.Best T T') (hS : A.SubLim S S') (hs : Tendsto s c.filter (𝓝 a))
    (h : ∀ᶠ i in c.filter, SlopesGE (f i) (T i) (S i) (s i * c.factor i)) : SlopesGE f' T' S' a :=
  have := d.isDegree_lim
  (d.slopeDeficit_le hT hS hs tendsto_const_nhds
    (h.mono fun _ h => ⟨h.finLE, by simp [h.slopeDeficit_eq]⟩)).elim slopesGE_of_slopeDeficit_nonpos

variable (hT : A.Best T T') (hS : A.Best S S') (le : ∀ᶠ i in c.filter, T i ≤ S i) (a : ℝ)
include hT hS le

omit d in
theorem _root_.FontaineMazurTheory.Scales.BundleLimit.Best.eventually_finLE : ∀ᶠ i in c.filter, FinLE (T i) (S i) := by
  filter_upwards [le, hT.eventually_finDeg, hS.eventually_finDeg] with i h₁ h₂ h₃ using ⟨h₁, h₂, h₃⟩

theorem exists_subLim_harderNarasimhanStep : ∃ X', A.SubLim (fun i => harderNarasimhanStep (f i) (T i) (S i) (a * c.factor i)) X' ∧
    SlopesGE f' T' X' a ∧ SlopesLE f' X' S' a := by
  have := d.isDegree
  have fin := hT.eventually_finLE hS le
  obtain ⟨v, hv⟩ := c.exists_tendsto_of_abs_le (f := fun i => val (harderNarasimhanStep (f i) (T i) (S i) (a * c.factor i))) <|
    (A.tendsto_dim.eventually_le_const (lt_add_one _)).mono fun i h =>
      (abs_of_nonneg (CompleteMetricLattice.val_nonneg _)).trans_le ((val_mono le_top).trans h)
  obtain ⟨X', l⟩ := d.hasLim (S := fun i => harderNarasimhanStep (f i) (T i) (S i) (a * c.factor i))
    ((d.tendsto hT).add ((hv.sub hT.subLim.tendsto_val).const_mul a)) <| fin.mono fun i h =>
      ⟨finDeg_harderNarasimhanStep, by
        linarith [(slopesGE_harderNarasimhanStep (f i) h (a * c.factor i)).le_deg,
          div_mul_cancel₀ (f i (T i)) (c.factor_ne i)]⟩
  exact ⟨X', l, d.slopesGE hT l tendsto_const_nhds (fin.mono fun i h => slopesGE_harderNarasimhanStep _ h _),
    d.slopesLE hS l tendsto_const_nhds (fin.mono fun i h => slopesLE_harderNarasimhanStep _ h _)⟩

theorem tendsto_slopeExcess : Tendsto (fun i => slopeExcess (f i) (T i) (S i) (a * c.factor i) / c.factor i)
    c.filter (𝓝 (slopeExcess f' T' S' a)) := by
  have := d.isDegree
  have := d.isDegree_lim
  have fin := hT.eventually_finLE hS le
  refine tendsto_order.2 ⟨fun b lt => ?_, fun b lt => ?_⟩ <;> by_contra no <;>
    replace no := fin.and (Ultrafilter.eventually_not.2 no)
  · exact lt.not_ge (d.slopeExcess_le hS hT.subLim tendsto_const_nhds tendsto_const_nhds
      (no.mono fun i h => ⟨h.1, (div_le_iff₀ (c.factor_pos i)).1 (not_lt.1 h.2)⟩)).2
  · obtain ⟨X', l, h₁, h₂⟩ := d.exists_subLim_harderNarasimhanStep hT hS le a
    have ge := d.le_of_tendsto l
      (((d.tendsto hT).add ((l.tendsto_val.sub hT.subLim.tendsto_val).const_mul a)).add_const b) <|
      no.mono fun i h => ⟨finDeg_harderNarasimhanStep, by
        linarith [slopeExcess_eq_harderNarasimhanStep (f i) h.1 (a * c.factor i),
          (le_div_iff₀ (c.factor_pos i)).1 (not_lt.1 h.2), div_mul_cancel₀ (f i (T i)) (c.factor_ne i)]⟩
    linarith [le_slopeExcess f' a ge.1 h₁.le h₂.le, ge.2]

theorem tendsto_slopeDeficit : Tendsto (fun i => slopeDeficit (f i) (T i) (S i) (a * c.factor i) / c.factor i)
    c.filter (𝓝 (slopeDeficit f' T' S' a)) := by
  have := d.isDegree
  have := d.isDegree_lim
  rw [slopeDeficit_eq f' ⟨hT.subLim.le hS.subLim le, hT.finDeg, hS.finDeg⟩]
  refine (((d.tendsto_slopeExcess hT hS le a).add ((hS.subLim.tendsto_val.sub
    hT.subLim.tendsto_val).const_mul a)).sub ((d.tendsto hS).sub (d.tendsto hT))).congr' ?_
  filter_upwards [hT.eventually_finLE hS le] with i h
  rw [slopeDeficit_eq _ h]; field_simp [c.factor_ne i]

end DegLim

namespace Best

theorem slopesLE_of_tendsto (hS : A.Best S S') (hT : A.SubLim T T')
    (h : ∀ᶠ i in c.filter, SlopesLE Sub.deg (T i) (S i) (s i))
    (hs : Tendsto (fun i => s i / c.factor i) c.filter (𝓝 a)) : SlopesLE Sub.deg T' S' a :=
  A.degLim.slopesLE hS hT hs (by simpa using h)

theorem slopesGE_of_tendsto (hT : A.Best T T') (hS : A.SubLim S S')
    (h : ∀ᶠ i in c.filter, SlopesGE Sub.deg (T i) (S i) (s i))
    (hs : Tendsto (fun i => s i / c.factor i) c.filter (𝓝 a)) : SlopesGE Sub.deg T' S' a :=
  A.degLim.slopesGE hT hS hs (by simpa using h)

theorem slopesLE (hS : A.Best S S') (hT : A.SubLim T T')
    (h : ∀ᶠ i in c.filter, SlopesLE Sub.deg (T i) (S i) (a * c.factor i)) : SlopesLE Sub.deg T' S' a :=
  hS.slopesLE_of_tendsto hT h (c.tendsto_mul_div a)

theorem slopesGE (hT : A.Best T T') (hS : A.SubLim S S')
    (h : ∀ᶠ i in c.filter, SlopesGE Sub.deg (T i) (S i) (a * c.factor i)) : SlopesGE Sub.deg T' S' a :=
  hT.slopesGE_of_tendsto hS h (c.tendsto_mul_div a)

theorem lat_slopesLE (hS : A.Best S S') (hT : A.SubLim T T') (hY : A.LatLim Y Y')
    (h : ∀ᶠ i in c.filter, SlopesLE (Y i).deg (T i) (S i) (a * c.factor i)) :
    SlopesLE Y'.deg T' S' a := hY.degLim.slopesLE hS hT tendsto_const_nhds h

theorem lat_slopesGE (hT : A.Best T T') (hS : A.SubLim S S') (hY : A.LatLim Y Y')
    (h : ∀ᶠ i in c.filter, SlopesGE (Y i).deg (T i) (S i) (a * c.factor i)) :
    SlopesGE Y'.deg T' S' a := hY.degLim.slopesGE hT hS tendsto_const_nhds h

end Best

theorem SubLim.slopesGE_bot (h : A.SubLim S S')
    (ge : ∀ᶠ i in c.filter, SlopesGE Sub.deg ⊥ (S i) (a * c.factor i)) : SlopesGE Sub.deg ⊥ S' a :=
  A.best_bot.slopesGE h ge

theorem SubLim.slopesLE_top [c.IsTame E] (h : A.SubLim S S')
    (le : ∀ᶠ i in c.filter, SlopesLE Sub.deg (S i) ⊤ (a * c.factor i)) : SlopesLE Sub.deg S' ⊤ a :=
  A.best_top.slopesLE h le

end BundleLimit

end FontaineMazurTheory.Scales
