import Gln.Reciprocity.FontaineMazur.Ground.Limit.DegreesAndSlopes
import Gln.Reciprocity.FontaineMazur.Ground.Slope.Tensor
import Gln.Reciprocity.FontaineMazur.Ground.Slope.Morphism

open Filter Topology MetricLattice

namespace FontaineMazurTheory.Scales

open Bundle

variable {ι : Type} (c : Scales ι) {Λ : ι → DepthSpace} {Λ' : DepthSpace} {E F P : ∀ i, Bundle (Λ i)}
  {E' F' P' : Bundle Λ'}

def TameSub (S : ∀ i, (E i).Sub) : Prop := ∀ ε > (0 : ℝ), ∃ t : ℝ, ∀ᶠ i in c.filter,
  (S i).FinDeg ∧ slopeDeficit Sub.deg ⊥ (S i) (t * c.factor i) ≤ ε * c.factor i

def TameQuot (S : ∀ i, (E i).Sub) : Prop := ∀ ε > (0 : ℝ), ∃ t : ℝ, ∀ᶠ i in c.filter,
  (S i).FinDeg ∧ slopeExcess Sub.deg (S i) ⊤ (t * c.factor i) ≤ ε * c.factor i

variable {c} {S U : ∀ i, (E i).Sub} {T : ∀ i, (F i).Sub} {ε : ℝ}

theorem TameSub.eventually (h : c.TameSub S) (pos : 0 < ε) : ∀ᶠ t : ℝ in atTop, ∀ᶠ i in c.filter,
    (S i).FinDeg ∧ slopeDeficit Sub.deg ⊥ (S i) (-t * c.factor i) ≤ ε * c.factor i := by
  obtain ⟨s, h⟩ := h ε pos
  exact (eventually_ge_atTop (-s)).mono fun t le => h.mono fun i h =>
    ⟨h.1, (monotone_slopeDeficit _ (.bot h.1) (by nlinarith [c.factor_pos i])).trans h.2⟩

theorem TameQuot.eventually (h : c.TameQuot S) (pos : 0 < ε) : ∀ᶠ t : ℝ in atTop, ∀ᶠ i in c.filter,
    (S i).FinDeg ∧ slopeExcess Sub.deg (S i) ⊤ (t * c.factor i) ≤ ε * c.factor i := by
  obtain ⟨s, h⟩ := h ε pos
  exact (eventually_ge_atTop s).mono fun t le => h.mono fun i h =>
    ⟨h.1, (antitone_slopeExcess _ (.top h.1) (by nlinarith [c.factor_pos i])).trans h.2⟩

theorem TameSub.sup (h : c.TameSub S) (k : c.TameSub U) : c.TameSub fun i => S i ⊔ U i := fun ε pos => by
  obtain ⟨t, h, k⟩ := ((h.eventually (half_pos pos)).and (k.eventually (half_pos pos))).exists
  refine ⟨-t, ?_⟩
  filter_upwards [h, k] with i h k
  exact ⟨h.1.sup k.1, (slopeDeficit_sup_le _ (.bot h.1) (.bot k.1) _).trans (by linarith [h.2, k.2])⟩

theorem TameQuot.inf (h : c.TameQuot S) (k : c.TameQuot U) : c.TameQuot fun i => S i ⊓ U i := fun ε pos => by
  obtain ⟨t, h, k⟩ := ((h.eventually (half_pos pos)).and (k.eventually (half_pos pos))).exists
  refine ⟨t, ?_⟩
  filter_upwards [h, k] with i h k
  exact ⟨h.1.inf k.1, (slopeExcess_inf_le _ (.top h.1) (.top k.1) _).trans (by linarith [h.2, k.2])⟩

theorem TameSub.embedding (h : c.TameSub S) (e : ∀ i, Embedding (E i) (F i)) :
    c.TameSub fun i => (e i).sub (S i) := fun ε pos => (h ε pos).imp fun t h => h.mono fun i h =>
  ⟨(e i).finDeg_sub h.1, by simpa using ((e i).slopeDeficit_sub Sub.deg (.bot h.1) _).trans_le h.2⟩

theorem TameQuot.embedding (h : c.TameQuot S) (e : ∀ i, Embedding (E i) (F i)) :
    c.TameQuot fun i => (e i).sub (S i) := fun ε pos => (h ε pos).imp fun t h => h.mono fun i h =>
  ⟨(e i).finDeg_sub h.1, by simpa using ((e i).slopeExcess_sub Sub.deg (.top h.1) _).trans_le h.2⟩

variable (c E) in
theorem tameSub_top [h : c.IsTame E] : c.TameSub fun i => (⊤ : (E i).Sub) := fun ε pos =>
  have ⟨t, h⟩ := h.deg_le ε pos
  ⟨-t, h.mono fun i h => ⟨.top, slopeDeficit_le .bot_top fun X hX _ _ => by
    rw [Bundle.val_top]; linarith [(h X hX).2]⟩⟩

variable (c E) in
theorem tameQuot_bot [h : c.IsTame E] : c.TameQuot fun i => (⊥ : (E i).Sub) := fun ε pos =>
  have ⟨t, h⟩ := h.deg_le ε pos
  ⟨t, h.mono fun i h => ⟨.bot, slopeExcess_le .bot_top fun X hX _ _ => by
    rw [Bundle.val_bot, Sub.deg_bot]; linarith [(h X hX).1]⟩⟩

theorem isTame_of_tame {C : ℝ} (dim : ∀ᶠ i in c.filter, (E i).dim ≤ C)
    (h : c.TameSub fun i => (⊤ : (E i).Sub)) (k : c.TameQuot fun i => (⊥ : (E i).Sub)) : c.IsTame E := by
  refine ⟨⟨C, dim⟩, fun ε pos => ((h.eventually pos).and (k.eventually pos)).exists.imp fun t h => ?_⟩
  filter_upwards [h.1, h.2] with i h k X hX
  have h₁ := (le_slopeDeficit _ _ hX bot_le le_top).trans h.2
  have h₂ := (le_slopeExcess _ _ hX bot_le le_top).trans k.2
  simp only [Bundle.val_top, Bundle.val_bot, Sub.deg_bot] at h₁ h₂
  constructor <;> linarith

section

variable [c.IsTame E] [c.IsTame F] (t : ∀ i, Tensor (E i) (F i) (P i))

variable (c E F) in
private theorem dims_le : ∃ C > 0, ∀ᶠ i in c.filter, (E i).dim ≤ C ∧ (F i).dim ≤ C := by
  obtain ⟨a, h⟩ := IsTame.dim_le (c := c) (E := E)
  obtain ⟨b, k⟩ := IsTame.dim_le (c := c) (E := F)
  exact ⟨max (max a b) 1, by positivity, (h.and k).mono fun i h => by simp [h.1, h.2]⟩

private theorem mix_le {x y u v C r : ℝ} (pos : 0 < C) (hx : x ≤ C) (hy : y ≤ C) (u₀ : 0 ≤ u) (v₀ : 0 ≤ v)
    (hu : u ≤ ε / (2 * C) * r) (hv : v ≤ ε / (2 * C) * r) : x * u + y * v ≤ ε * r :=
  calc _ ≤ C * (ε / (2 * C) * r) + C * (ε / (2 * C) * r) := by gcongr
    _ = _ := by field_simp; ring

theorem TameSub.tensor (h : c.TameSub S) (k : c.TameSub T) :
    c.TameSub fun i => (t i).left (S i) ⊓ (t i).right (T i) := fun ε pos => by
  obtain ⟨C, C_pos, dim⟩ := dims_le c E F
  obtain ⟨a, h⟩ := h (ε / (2 * C)) (by positivity)
  obtain ⟨b, k⟩ := k (ε / (2 * C)) (by positivity)
  refine ⟨a + b, ?_⟩
  filter_upwards [h, k, dim] with i h k dim
  rw [add_mul]
  exact ⟨((t i).finDeg_left h.1).inf ((t i).finDeg_right k.1),
    ((t i).slopeDeficit_bot_le Sub.deg Sub.deg h.1 k.1 _ _).trans (mix_le C_pos ((val_mono le_top).trans dim.2)
      ((val_mono le_top).trans dim.1) slopeDeficit_nonneg slopeDeficit_nonneg h.2 k.2)⟩

theorem TameQuot.tensor (h : c.TameQuot S) (k : c.TameQuot T) :
    c.TameQuot fun i => (t i).left (S i) ⊔ (t i).right (T i) := fun ε pos => by
  obtain ⟨C, C_pos, dim⟩ := dims_le c E F
  obtain ⟨a, h⟩ := h (ε / (2 * C)) (by positivity)
  obtain ⟨b, k⟩ := k (ε / (2 * C)) (by positivity)
  refine ⟨a + b, ?_⟩
  filter_upwards [h, k, dim] with i h k dim
  rw [add_mul]
  exact ⟨((t i).finDeg_left h.1).sup ((t i).finDeg_right k.1),
    ((t i).slopeExcess_top_le Sub.deg Sub.deg h.1 k.1 _ _).trans (mix_le C_pos
      ((sub_le_self _ (CompleteMetricLattice.val_nonneg _)).trans dim.2)
      ((sub_le_self _ (CompleteMetricLattice.val_nonneg _)).trans dim.1)
      slopeExcess_nonneg slopeExcess_nonneg h.2 k.2)⟩

theorem TameSub.left (h : c.TameSub S) : c.TameSub fun i => (t i).left (S i) := by
  simpa using h.tensor t (c.tameSub_top F)

theorem TameQuot.left (h : c.TameQuot S) : c.TameQuot fun i => (t i).left (S i) := by
  simpa using h.tensor t (c.tameQuot_bot F)

variable (c) in
include t in
theorem isTame_of_tensor : c.IsTame P := by
  obtain ⟨C, pos, dim⟩ := dims_le c E F
  exact isTame_of_tame (dim.mono fun i h => (t i).dim_eq.trans_le (mul_le_mul h.1 h.2 (dim_nonneg _) pos.le))
    (by simpa using (c.tameSub_top E).left t) (by simpa using (c.tameQuot_bot E).left t)

end

namespace BundleLimit

variable {D : c.DepthLimit Λ Λ'} {A : c.BundleLimit D E E'} {B : c.BundleLimit D F F'}
  {C : c.BundleLimit D P P'} {S' : E'.Sub} {T' : F'.Sub} {X' : P'.Sub}

theorem Best.tameSub (h : A.Best S S') : c.TameSub S := fun ε pos => by
  obtain ⟨t, -, le⟩ := h.eventually_deg_le pos
  refine ⟨-t, (h.eventually_finDeg.and le).mono fun i h => ⟨h.1, slopeDeficit_le (.bot h.1) fun X hX _ le => ?_⟩⟩
  have := h.2 X hX
  rw [dist_of_le le] at this; linarith

theorem Best.tameQuot (h : A.Best S S') : c.TameQuot S := fun ε pos => by
  obtain ⟨t, -, le⟩ := h.eventually_deg_le pos
  refine ⟨t, (h.eventually_finDeg.and le).mono fun i h => ⟨h.1, slopeExcess_le (.top h.1) fun X hX le _ => ?_⟩⟩
  have := h.2 X hX
  rw [dist_comm, dist_of_le le] at this; linarith

theorem SubLim.best_of_tame (l : A.SubLim S S') (h : c.TameSub S) (k : c.TameQuot S) : A.Best S S' := by
  refine l.best_of_forall_le ((h 1 one_pos).elim fun _ h => h.mono fun _ h => h.1) fun ε pos => ?_
  refine ((h.eventually (half_pos pos)).and (k.eventually (half_pos pos))).exists.imp fun t h => ?_
  filter_upwards [h.1, h.2] with i h k X hX
  rw [dist_eq_relVal_add_relVal]
  linarith [h.2, k.2,
    deg_le_add_slopeExcess Sub.deg (-t * c.factor i) (t * c.factor i) (.bot h.1) (.top h.1) hX bot_le le_top]

theorem HasLim.of_tameSub (h : c.TameSub S) : A.HasLim S := by
  obtain ⟨a, h⟩ := h 1 one_pos
  refine .of_degGE (a := -(|a| * (E'.dim + 1)) - 1) ?_
  filter_upwards [h, A.tendsto_dim.eventually_le_const (lt_add_one _)] with i h dim
  have k := (le_slopeDeficit _ _ .bot le_rfl bot_le).trans h.2
  simp only [Sub.deg_bot, Bundle.val_bot, sub_zero] at k
  have le : val (S i) ≤ E'.dim + 1 := (val_mono le_top).trans dim
  have : -(|a| * (E'.dim + 1)) ≤ a * val (S i) := by
    nlinarith [CompleteMetricLattice.val_nonneg (S i), neg_abs_le a, abs_nonneg a]
  exact ⟨h.1, by nlinarith [c.factor_pos i]⟩

theorem Best.embedding {e : ∀ i, Embedding (E i) (F i)} (h : A.Best S S')
    (l : B.SubLim (fun i => (e i).sub (S i)) T') : B.Best (fun i => (e i).sub (S i)) T' :=
  l.best_of_tame (h.tameSub.embedding e) (h.tameQuot.embedding e)

variable [c.IsTame E] [c.IsTame F] {t : ∀ i, Tensor (E i) (F i) (P i)}

theorem Best.left (h : A.Best S S') (l : C.SubLim (fun i => (t i).left (S i)) X') :
    C.Best (fun i => (t i).left (S i)) X' := l.best_of_tame (h.tameSub.left t) (h.tameQuot.left t)

theorem Best.right (h : B.Best T T') (l : C.SubLim (fun i => (t i).right (T i)) X') :
    C.Best (fun i => (t i).right (T i)) X' := h.left (t := fun i => (t i).swap) l

theorem Best.left_inf_right (h : A.Best S S') (k : B.Best T T')
    (l : C.SubLim (fun i => (t i).left (S i) ⊓ (t i).right (T i)) X') :
    C.Best (fun i => (t i).left (S i) ⊓ (t i).right (T i)) X' :=
  l.best_of_tame (h.tameSub.tensor t k.tameSub) ((h.tameQuot.left t).inf (k.tameQuot.left fun i => (t i).swap))

theorem Best.left_sup_right (h : A.Best S S') (k : B.Best T T')
    (l : C.SubLim (fun i => (t i).left (S i) ⊔ (t i).right (T i)) X') :
    C.Best (fun i => (t i).left (S i) ⊔ (t i).right (T i)) X' :=
  l.best_of_tame ((h.tameSub.left t).sup (k.tameSub.left fun i => (t i).swap)) (h.tameQuot.tensor t k.tameQuot)

end BundleLimit

end FontaineMazurTheory.Scales
