import Gln.Reciprocity.FontaineMazur.Ground.Slope.Basic
import Gln.ForMathlib.ValuedLattice.RealFiltration.Basic

noncomputable section

open Set Filter Topology MetricLattice

namespace FontaineMazurTheory

open Bundle

variable {Λ : DepthSpace} {E : Bundle Λ} {f g : E.Sub → ℝ} {S' S T' T X U K : E.Sub} {a b c s t ε η : ℝ}

theorem harderNarasimhanStep_le : harderNarasimhanStep f S' S t ≤ S := sSup_le fun _ h => h.1

theorem SlopesGE.le_harderNarasimhanStep (h : SlopesGE f S' X t) (le : X ≤ S) : X ≤ harderNarasimhanStep f S' S t := le_sSup ⟨le, h⟩

theorem le_harderNarasimhanStep (h : FinLE S' S) : S' ≤ harderNarasimhanStep f S' S t := (SlopesGE.refl h.2).le_harderNarasimhanStep h.1

theorem antitone_harderNarasimhanStep : Antitone (harderNarasimhanStep f S' S) := fun _ _ le => sSup_le fun _ h => (h.2.mono le).le_harderNarasimhanStep h.1

theorem SlopesGE.harderNarasimhanStep_eq (h : SlopesGE f S' S a) (le : t ≤ a) : harderNarasimhanStep f S' S t = S :=
  harderNarasimhanStep_le.antisymm ((h.mono le).le_harderNarasimhanStep le_rfl)

theorem SlopesLE.harderNarasimhanStep_eq (h : SlopesLE f S' S a) (lt : a < t) : harderNarasimhanStep f S' S t = S' :=
  (le_harderNarasimhanStep h.finLE).antisymm' <| sSup_le fun X p =>
    (eq_of_le_of_val_le p.2.1 (by nlinarith [p.2.le_deg, h.bound p.2.3 p.2.1 p.1])).ge

theorem harderNarasimhanStep_shift (e : ∀ X, g X = f X + c * val X) : harderNarasimhanStep g S' S t = harderNarasimhanStep f S' S (t - c) :=
  le_antisymm (sSup_le fun _ p => SlopesGE.le_harderNarasimhanStep (p.2.shift (c := -c) fun X => by rw [e]; ring) p.1)
    (sSup_le fun _ p => SlopesGE.le_harderNarasimhanStep (by simpa using p.2.shift e) p.1)

theorem slopeExcess_shift (e : ∀ X, g X = f X + c * val X) :
    slopeExcess g S' S t = slopeExcess f S' S (t - c) := by
  unfold slopeExcess; congr 3; funext X; rw [e, e]; ring

theorem slopeDeficit_shift (e : ∀ X, g X = f X + c * val X) :
    slopeDeficit g S' S t = slopeDeficit f S' S (t - c) := by
  unfold slopeDeficit; congr 3; funext X; rw [e, e]; ring

theorem slopeExcess_nonneg : 0 ≤ slopeExcess f S' S t := Real.sSup_nonneg' ⟨0, mem_insert .., le_rfl⟩

theorem slopeDeficit_nonneg : 0 ≤ slopeDeficit f S' S t := Real.sSup_nonneg' ⟨0, mem_insert .., le_rfl⟩

theorem slopeExcess_le (h : FinLE S' S)
    (le : ∀ X : E.Sub, X.FinDeg → S' ≤ X → X ≤ S → f X - f S' - t * (val X - val S') ≤ c) :
    slopeExcess f S' S t ≤ c :=
  csSup_le (insert_nonempty ..) <| forall_mem_insert.2
    ⟨by simpa using le S' h.2 le_rfl h.1, forall_mem_image.2 fun X p => le X p.1 p.2.1 p.2.2⟩

theorem slopeDeficit_le (h : FinLE S' S)
    (le : ∀ X : E.Sub, X.FinDeg → S' ≤ X → X ≤ S → t * (val S - val X) - (f S - f X) ≤ c) :
    slopeDeficit f S' S t ≤ c :=
  csSup_le (insert_nonempty ..) <| forall_mem_insert.2
    ⟨by simpa using le S h.3 h.1 le_rfl, forall_mem_image.2 fun X p => le X p.1 p.2.1 p.2.2⟩

theorem SlopesLE.slopeExcess_eq (h : SlopesLE f S' S a) : slopeExcess f S' S a = 0 :=
  slopeExcess_nonneg.antisymm' <| slopeExcess_le h.finLE fun _ hX p q => sub_nonpos.2 (h.bound hX p q)

theorem SlopesGE.slopeDeficit_eq (h : SlopesGE f S' S a) : slopeDeficit f S' S a = 0 :=
  slopeDeficit_nonneg.antisymm' <| slopeDeficit_le h.finLE fun _ hX p q => sub_nonpos.2 (h.bound hX p q)

@[simp] theorem slopeExcess_self : slopeExcess f S S t = 0 :=
  slopeExcess_nonneg.antisymm' <| Real.sSup_nonpos <| forall_mem_insert.2
    ⟨le_rfl, forall_mem_image.2 fun X h => by simp [h.2.2.antisymm h.2.1]⟩

@[simp] theorem slopeDeficit_self : slopeDeficit f S S t = 0 :=
  slopeDeficit_nonneg.antisymm' <| Real.sSup_nonpos <| forall_mem_insert.2
    ⟨le_rfl, forall_mem_image.2 fun X h => by simp [h.2.2.antisymm h.2.1]⟩

theorem FinLE.of_antitone {A : ℕ → E.Sub} {n : ℕ} (fin : (A 0).FinDeg) (h : ∀ i < n, FinLE (A (i + 1)) (A i)) :
    FinLE (A n) (A 0) := by
  induction n with
  | zero => exact .refl fin
  | succ n ih => exact (h n (by omega)).trans (ih fun i _ => h i (by omega))

variable [IsDegree f]

theorem slopesGE_harderNarasimhanStep_of_le (fin : S'.FinDeg) (le : S' ≤ S) : SlopesGE f S' (harderNarasimhanStep f S' S t) t :=
  ClosedSet.sSup_mem (SlopesGE.isClosed (f := f)) (fun _ h => h.2)
    (SupClosed.directedOn fun _ p _ q => ⟨sup_le p.1 q.1, p.2.sup q.2⟩) ⟨S', le, .refl fin⟩

theorem finDeg_harderNarasimhanStep : (harderNarasimhanStep f S' S t).FinDeg := by
  obtain e | ⟨X, le, h⟩ := eq_empty_or_nonempty {X | X ≤ S ∧ SlopesGE f S' X t}
  · simp [harderNarasimhanStep, e]
  · exact (slopesGE_harderNarasimhanStep_of_le h.2 (h.1.trans le)).3

macro_rules | `(tactic| fin_deg) => `(tactic| with_reducible exact finDeg_harderNarasimhanStep)

theorem SlopesLE.harderNarasimhanStep_le (h : SlopesLE f K T b) (h₁ : S' ≤ K) (h₂ : S ≤ T) (lt : b < t) :
    harderNarasimhanStep f S' S t ≤ K := sSup_le fun _ p => p.2.le_of_slopesLE h h₁ (p.1.trans h₂) lt

theorem harderNarasimhanStep_mono (h : FinLE T' T) (h₁ : S' ≤ T') (h₂ : S ≤ T) : harderNarasimhanStep f S' S t ≤ harderNarasimhanStep f T' T t :=
  sSup_le fun _ p => le_sup_left.trans ((p.2.sup_of_le h.2 h₁).le_harderNarasimhanStep (sup_le (p.1.trans h₂) h.1))

variable (f)

theorem le_slopeExcess (t : ℝ) (hX : X.FinDeg) (h₁ : S' ≤ X) (h₂ : X ≤ S) :
    f X - f S' - t * (val X - val S') ≤ slopeExcess f S' S t := by
  obtain ⟨C, hC⟩ := IsDegree.exists_le fun X => f X + -t * val X
  exact le_csSup (.insert _ ⟨C - f S' + t * val S', forall_mem_image.2 fun Y p => by linarith [hC Y p.1]⟩)
    (.inr ⟨X, ⟨hX, h₁, h₂⟩, rfl⟩)

theorem le_slopeDeficit (t : ℝ) (hX : X.FinDeg) (h₁ : S' ≤ X) (h₂ : X ≤ S) :
    t * (val S - val X) - (f S - f X) ≤ slopeDeficit f S' S t := by
  obtain ⟨C, hC⟩ := IsDegree.exists_le fun X => f X + -t * val X
  exact le_csSup (.insert _ ⟨C - f S + t * val S, forall_mem_image.2 fun Y p => by linarith [hC Y p.1]⟩)
    (.inr ⟨X, ⟨hX, h₁, h₂⟩, rfl⟩)

variable {f} in
theorem slopesLE_of_slopeExcess_nonpos (h : FinLE S' S) (le : slopeExcess f S' S a ≤ 0) : SlopesLE f S' S a :=
  ⟨h.1, h.2, h.3, fun hX p q => sub_nonpos.1 ((le_slopeExcess f a hX p q).trans le)⟩

variable {f} in
theorem slopesGE_of_slopeDeficit_nonpos (h : FinLE S' S) (le : slopeDeficit f S' S a ≤ 0) : SlopesGE f S' S a :=
  ⟨h.1, h.2, h.3, fun hX p q => sub_nonpos.1 ((le_slopeDeficit f a hX p q).trans le)⟩

theorem slopeDeficit_eq (h : FinLE S' S) (t : ℝ) :
    slopeDeficit f S' S t = slopeExcess f S' S t + t * (val S - val S') - (f S - f S') := by
  refine le_antisymm (slopeDeficit_le h fun X hX p q => by linarith [le_slopeExcess f t hX p q]) ?_
  rw [add_sub_assoc, ← le_sub_iff_add_le]
  exact slopeExcess_le h fun X hX p q => by linarith [le_slopeDeficit f t hX p q]

theorem slopesGE_harderNarasimhanStep (h : FinLE S' S) (t : ℝ) : SlopesGE f S' (harderNarasimhanStep f S' S t) t := slopesGE_harderNarasimhanStep_of_le h.2 h.1

theorem slopesLE_harderNarasimhanStep (h : FinLE S' S) (t : ℝ) : SlopesLE f (harderNarasimhanStep f S' S t) S t := by
  refine ⟨harderNarasimhanStep_le, finDeg_harderNarasimhanStep, h.3, fun {X} hX p q => ?_⟩
  obtain ⟨M, le, min⟩ := ClosedSet.exists_minimal ((isClosed_Ici (a := harderNarasimhanStep f S' S t)).inter
    (IsDegree.isClosed (fun X => f X + -t * val X) (f X + -t * val X))) (a := X) ⟨p, hX, le_rfl⟩
  obtain ⟨ge, fin, good⟩ := min.1
  have : SlopesGE f (harderNarasimhanStep f S' S t) M t := ⟨ge, finDeg_harderNarasimhanStep, fin, fun {Y} hY p q => by
    by_contra! lt
    simp [min.eq_of_le ⟨p, hY, by linarith⟩ q] at lt⟩
  rw [le_antisymm ge (((slopesGE_harderNarasimhanStep f h t).trans this).le_harderNarasimhanStep (le.trans q))]
  linarith

theorem slopesGE_harderNarasimhanStep_harderNarasimhanStep (h : FinLE S' S) (le : s ≤ t) :
    SlopesGE f (harderNarasimhanStep f S' S t) (harderNarasimhanStep f S' S s) s :=
  (slopesGE_harderNarasimhanStep f h s).quot finDeg_harderNarasimhanStep (le_harderNarasimhanStep h) (antitone_harderNarasimhanStep le)

theorem slopesLE_harderNarasimhanStep_harderNarasimhanStep (h : FinLE S' S) (le : s ≤ t) :
    SlopesLE f (harderNarasimhanStep f S' S t) (harderNarasimhanStep f S' S s) t :=
  (slopesLE_harderNarasimhanStep f h t).sub finDeg_harderNarasimhanStep (antitone_harderNarasimhanStep le) harderNarasimhanStep_le

variable {f} in
theorem SlopesGE.slopeExcess_eq (h : SlopesGE f S' U t) (h' : SlopesLE f U S t) :
    slopeExcess f S' S t = f U - f S' - t * (val U - val S') :=
  (le_slopeExcess f t h.3 h.1 h'.1).antisymm' <| slopeExcess_le (h.finLE.trans h'.finLE) fun X hX p q => by
    linear_combination h.deg_le_add h' hX p q - t * val_sub_val X U

theorem slopeExcess_eq_harderNarasimhanStep (h : FinLE S' S) (t : ℝ) :
    slopeExcess f S' S t = f (harderNarasimhanStep f S' S t) - f S' - t * (val (harderNarasimhanStep f S' S t) - val S') :=
  (slopesGE_harderNarasimhanStep f h t).slopeExcess_eq (slopesLE_harderNarasimhanStep f h t)

theorem slopeDeficit_eq_harderNarasimhanStep (h : FinLE S' S) (t : ℝ) :
    slopeDeficit f S' S t = t * (val S - val (harderNarasimhanStep f S' S t)) - (f S - f (harderNarasimhanStep f S' S t)) := by
  rw [slopeDeficit_eq f h, slopeExcess_eq_harderNarasimhanStep f h]; ring

theorem iInf_harderNarasimhanStep (h : FinLE S' S) (t : ℝ) : ⨅ s ∈ Iio t, harderNarasimhanStep f S' S s = harderNarasimhanStep f S' S t :=
  le_antisymm ((SlopesGE.of_tendsto (antitone_harderNarasimhanStep.tendsto_nhdsLT_iInf t)
    (tendsto_id.mono_left nhdsWithin_le_nhds) (.of_forall (slopesGE_harderNarasimhanStep f h))).le_harderNarasimhanStep
      (iInf₂_le_of_le (t - 1) (sub_one_lt t) harderNarasimhanStep_le)) (le_iInf₂ fun _ lt => antitone_harderNarasimhanStep (le_of_lt lt))

theorem val_harderNarasimhanStep_le (h : FinLE S' S) (s t : ℝ) :
    (t - s) * (val (harderNarasimhanStep f S' S t) - val S') ≤ slopeExcess f S' S s - slopeExcess f S' S t := by
  linarith [slopeExcess_eq_harderNarasimhanStep f h t, le_slopeExcess f s (X := harderNarasimhanStep f S' S t) finDeg_harderNarasimhanStep (le_harderNarasimhanStep h) harderNarasimhanStep_le]

theorem le_val_harderNarasimhanStep (h : FinLE S' S) (s t : ℝ) :
    (s - t) * (val S - val (harderNarasimhanStep f S' S t)) ≤ slopeDeficit f S' S s - slopeDeficit f S' S t := by
  linarith [val_harderNarasimhanStep_le f h s t, slopeDeficit_eq f h s, slopeDeficit_eq f h t]

theorem antitone_slopeExcess (h : FinLE S' S) : Antitone (slopeExcess f S' S) := fun s t le => by
  nlinarith [val_harderNarasimhanStep_le f h s t, val_mono (le_harderNarasimhanStep (f := f) (t := t) h)]

theorem monotone_slopeDeficit (h : FinLE S' S) : Monotone (slopeDeficit f S' S) := fun s t le => by
  nlinarith [le_val_harderNarasimhanStep f h t s, val_mono (harderNarasimhanStep_le : harderNarasimhanStep f S' S s ≤ S)]

theorem slopeExcess_le_add_mul (h : FinLE S' S) (le : s ≤ t) :
    slopeExcess f S' S s ≤ slopeExcess f S' S t + (t - s) * (val S - val S') := by
  linarith [monotone_slopeDeficit f h le, slopeDeficit_eq f h s, slopeDeficit_eq f h t]

theorem slopeDeficit_le_add_mul (h : FinLE S' S) (le : s ≤ t) :
    slopeDeficit f S' S t ≤ slopeDeficit f S' S s + (t - s) * (val S - val S') := by
  linarith [antitone_slopeExcess f h le, slopeDeficit_eq f h s, slopeDeficit_eq f h t]

theorem tendsto_harderNarasimhanStep_atTop (h : FinLE S' S) : Tendsto (harderNarasimhanStep f S' S) atTop (𝓝 S') := by
  refine tendsto_iff_dist_tendsto_zero.2 (squeeze_zero' (.of_forall fun _ => dist_nonneg) ?_
    (tendsto_id.const_div_atTop (slopeExcess f S' S 0)))
  filter_upwards [eventually_gt_atTop 0] with t pos
  rw [dist_comm, dist_of_le (le_harderNarasimhanStep h), id, le_div_iff₀ pos]
  linarith [val_harderNarasimhanStep_le f h 0 t, (slopeExcess_nonneg : 0 ≤ slopeExcess f S' S t)]

theorem tendsto_harderNarasimhanStep_atBot (h : FinLE S' S) : Tendsto (harderNarasimhanStep f S' S) atBot (𝓝 S) := by
  refine tendsto_iff_dist_tendsto_zero.2 (squeeze_zero' (.of_forall fun _ => dist_nonneg) ?_
    (tendsto_neg_atBot_atTop.const_div_atTop (slopeDeficit f S' S 0)))
  filter_upwards [eventually_lt_atBot 0] with t neg
  rw [dist_of_le harderNarasimhanStep_le, le_div_iff₀ (neg_pos.2 neg)]
  linarith [le_val_harderNarasimhanStep f h 0 t, (slopeDeficit_nonneg : 0 ≤ slopeDeficit f S' S t)]

theorem tendsto_slopeExcess (h : FinLE S' S) : Tendsto (slopeExcess f S' S) atTop (𝓝 0) := by
  refine tendsto_order.2 ⟨fun _ lt => .of_forall fun _ => lt.trans_le slopeExcess_nonneg, fun ε pos => ?_⟩
  obtain ⟨r, hr, lt⟩ := IsDegree.exists_lt_of_dist_le f fun _ => lt_add_of_pos_right (f S') pos
  filter_upwards [eventually_ge_atTop 0, Metric.tendsto_nhds.1 (tendsto_harderNarasimhanStep_atTop f h) r hr] with t ht near
  nlinarith [lt _ finDeg_harderNarasimhanStep near.le, slopeExcess_eq_harderNarasimhanStep f h t, val_mono (le_harderNarasimhanStep (f := f) (t := t) h)]

theorem tendsto_slopeDeficit (h : FinLE S' S) : Tendsto (slopeDeficit f S' S) atBot (𝓝 0) := by
  refine tendsto_order.2 ⟨fun _ lt => .of_forall fun _ => lt.trans_le slopeDeficit_nonneg, fun ε pos => ?_⟩
  obtain ⟨r, hr, lt⟩ := IsDegree.exists_lt_of_dist_le f fun _ => lt_add_of_pos_right (f S) pos
  filter_upwards [eventually_le_atBot 0, Metric.tendsto_nhds.1 (tendsto_harderNarasimhanStep_atBot f h) r hr] with t ht near
  nlinarith [lt _ finDeg_harderNarasimhanStep near.le, slopeDeficit_eq_harderNarasimhanStep f h t, val_mono (harderNarasimhanStep_le : harderNarasimhanStep f S' S t ≤ S)]

theorem slopeExcess_le_add (h : FinLE S' X) (h' : FinLE X S) (t : ℝ) :
    slopeExcess f S' S t ≤ slopeExcess f S' X t + slopeExcess f X S t :=
  slopeExcess_le (h.trans h') fun Y hY p q => by
    linear_combination IsDegree.supermodular f hY h.3 + t * val_sup_add_val_inf Y X +
      le_slopeExcess f t (hY.inf h.3) (le_inf p h.1) inf_le_right +
      le_slopeExcess f t (hY.sup h.3) le_sup_right (sup_le q h'.1)

theorem slopeDeficit_le_add (h : FinLE S' X) (h' : FinLE X S) (t : ℝ) :
    slopeDeficit f S' S t ≤ slopeDeficit f S' X t + slopeDeficit f X S t := by
  rw [slopeDeficit_eq f h, slopeDeficit_eq f h', slopeDeficit_eq f (h.trans h')]
  linarith [slopeExcess_le_add f h h' t]

theorem slopeExcess_le_sum {A : ℕ → E.Sub} {n : ℕ} (h : ∀ i < n, FinLE (A (i + 1)) (A i)) (t : ℝ) :
    slopeExcess f (A n) (A 0) t ≤ ∑ i ∈ .range n, slopeExcess f (A (i + 1)) (A i) t := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h' (i) (lt : i < n) := h i (by omega)
    rw [Finset.sum_range_succ]
    linarith [ih h', slopeExcess_le_add f (h n (by omega)) (.of_antitone (h 0 (by omega)).3 h') t]

theorem slopeDeficit_le_sum {A : ℕ → E.Sub} {n : ℕ} (h : ∀ i < n, FinLE (A (i + 1)) (A i)) (t : ℝ) :
    slopeDeficit f (A n) (A 0) t ≤ ∑ i ∈ .range n, slopeDeficit f (A (i + 1)) (A i) t := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h' (i) (lt : i < n) := h i (by omega)
    rw [Finset.sum_range_succ]
    linarith [ih h', slopeDeficit_le_add f (h n (by omega)) (.of_antitone (h 0 (by omega)).3 h') t]

theorem deg_le_add_slopeExcess (a b : ℝ) (h : FinLE S' U) (h' : FinLE U S) (hX : X.FinDeg) (h₁ : S' ≤ X) (h₂ : X ≤ S) :
    f X ≤ f U + b * relVal X U - a * relVal U X + slopeExcess f U S b + slopeDeficit f S' U a := by
  rw [relVal.eq_1 U, inf_comm, relVal_eq_val_sup_sub]
  linarith [IsDegree.supermodular f hX h.3, le_slopeDeficit f a (hX.inf h.3) (le_inf h₁ h.1) inf_le_right,
    le_slopeExcess f b (hX.sup h.3) le_sup_right (sup_le h₂ h'.1)]

theorem Bundle.Sub.DegGE.exists_slopesGE [E.IsNeutral] (h : S.DegGE (-c)) (ht : 0 ≤ t) :
    ∃ X ≤ S, SlopesGE Sub.deg ⊥ X (-t) ∧ X.DegGE (-c) ∧ t * (val S - val X) ≤ c := by
  have p := slopesLE_harderNarasimhanStep Sub.deg (.bot h.1) (-t)
  exact ⟨_, p.1, slopesGE_harderNarasimhanStep _ (.bot h.1) _, ⟨p.2, by nlinarith [p.deg_le, h.2, val_mono p.1]⟩,
    by linarith [p.deg_le, h.2, IsNeutral.deg_nonpos p.2]⟩

theorem Bundle.Sub.DegGE.exists_slopesLE [E.IsNeutral] (h : S.DegGE (-c)) (ht : 0 ≤ t) :
    ∃ X ≥ S, SlopesLE Sub.deg X ⊤ t ∧ X.DegGE (-c) ∧ t * (val X - val S) ≤ c := by
  have p := slopesGE_harderNarasimhanStep Sub.deg (.top h.1) t
  exact ⟨_, p.1, slopesLE_harderNarasimhanStep _ (.top h.1) _, ⟨p.3, by nlinarith [p.le_deg, h.2, val_mono p.1]⟩,
    by linarith [p.le_deg, h.2, IsNeutral.deg_nonpos p.3]⟩

theorem Bundle.Sub.DegGE.exists_slopes [E.IsNeutral] (h : S.DegGE (-c)) (ht : 0 ≤ t) :
    ∃ X, SlopesGE Sub.deg ⊥ X (-t) ∧ SlopesLE Sub.deg X ⊤ t ∧ X.DegGE (-c) ∧ t * dist X S ≤ c := by
  have p := slopesLE_harderNarasimhanStep Sub.deg (.bot h.1) (-t)
  have q := slopesGE_harderNarasimhanStep Sub.deg (.top p.2) t
  refine ⟨_, (slopesGE_harderNarasimhanStep _ (.bot h.1) _).trans (q.mono (by linarith)), slopesLE_harderNarasimhanStep _ (.top p.2) _,
    ⟨q.3, by nlinarith [p.deg_le, q.le_deg, h.2, val_mono p.1, val_mono q.1]⟩, ?_⟩
  grw [dist_triangle_left _ _ (harderNarasimhanStep Sub.deg ⊥ S (-t)), dist_of_le p.1, dist_of_le q.1]
  linarith [p.deg_le, q.le_deg, h.2, IsNeutral.deg_nonpos q.3]

end FontaineMazurTheory
