import Gln.Reciprocity.FontaineMazur.BaseCurve.Span.Defs
import Gln.Reciprocity.FontaineMazur.Ground.Lattice.Contact

noncomputable section

open Filter Topology Real MeasureTheory MetricLattice CatZeroCone EuclideanCone FontaineMazurTheory.Weil
open scoped NNReal RealInnerProductSpace

namespace FontaineMazurTheory.FirstCurve

theorem tendsto_limUnder_of_mem {f : ℕ → ℝ} (h : ∀ n, f n ∈ Set.Icc 0 1) :
    Tendsto f (hyperfilter ℕ) (𝓝 (limUnder (hyperfilter ℕ) f)) := by
  obtain ⟨a, _, ha⟩ := isCompact_Icc.ultrafilter_le_nhds' ((hyperfilter ℕ).map f)
    (Ultrafilter.mem_map.2 (univ_mem' h))
  exact tendsto_nhds_limUnder ⟨a, ha⟩

theorem limit_le_limit {f g : ℕ → ℝ} {a b : ℝ} (hf : Tendsto f (hyperfilter ℕ) (𝓝 a))
    (hg : Tendsto g (hyperfilter ℕ) (𝓝 b)) (h : ∀ᶠ n in atTop, f n ≤ g n) : a ≤ b :=
  le_of_tendsto_of_tendsto hf hg (Nat.hyperfilter_le_atTop h)

theorem depth_smul_pos {Λ : DepthSpace} {δ : Λ} {a : ℝ} (pos : 0 < a) (h : 0 < δ) : 0 < a • δ :=
  (smul_nonneg pos.le h.le).lt_of_ne' (smul_ne_zero pos.ne' h.ne')

theorem val_red_inf_red {Λ : DepthSpace} {E : Bundle Λ} {δ : Λ} (h : 0 ≤ δ) (R N : E.Sub) :
    val (R.red δ ⊓ N.red δ) = size δ * (val R - E.dim) - lengthMod δ R N := by
  rw [lengthMod, relVal, Bundle.Sub.val_red h]; ring

namespace Span

variable {Λ : DepthSpace} {G : Ground Λ} {P : PrimeDepths Λ} {S : Stairs G.toBundle P} (T : Span S)
  {X X' Y Z N N' A B : ℕ → G.Sub} {δ : Λ}

theorem κ_pos (n : ℕ) : 0 < T.κ n := one_pos.trans_le (T.one_le_κ n)

def dim (N : ℕ → G.Sub) : ℝ := limUnder (hyperfilter ℕ) fun n => val (T.span n ⊓ N n) / val (T.span n)

def AsymptoticallyLEInSpan (X N : ℕ → G.Sub) : Prop :=
  Tendsto (fun n => relVal (T.span n ⊓ X n) (N n) / val (T.span n)) (hyperfilter ℕ) (𝓝 0)

theorem ratio_mem (N : ℕ → G.Sub) (n : ℕ) : val (T.span n ⊓ N n) / val (T.span n) ∈ Set.Icc 0 1 :=
  ⟨div_nonneg (CompleteMetricLattice.val_nonneg _) (T.val_span_pos n).le,
    (div_le_one (T.val_span_pos n)).2 (val_mono inf_le_left)⟩

theorem tendsto_dim (N : ℕ → G.Sub) :
    Tendsto (fun n => val (T.span n ⊓ N n) / val (T.span n)) (hyperfilter ℕ) (𝓝 (T.dim N)) :=
  tendsto_limUnder_of_mem (T.ratio_mem N)

theorem tendsto_dim_of_le (h : X ≤ T.span) :
    Tendsto (fun n => val (X n) / val (T.span n)) (hyperfilter ℕ) (𝓝 (T.dim X)) :=
  (T.tendsto_dim X).congr fun n => by rw [inf_eq_right.2 (h n)]

theorem dim_nonneg (N : ℕ → G.Sub) : 0 ≤ T.dim N := ge_of_tendsto' (T.tendsto_dim N) fun n => (T.ratio_mem N n).1

theorem dim_le_one (N : ℕ → G.Sub) : T.dim N ≤ 1 := le_of_tendsto' (T.tendsto_dim N) fun n => (T.ratio_mem N n).2

@[simp] theorem dim_top : T.dim ⊤ = 1 :=
  tendsto_nhds_unique (T.tendsto_dim ⊤) (by simp [(T.val_span_pos _).ne'])

@[simp] theorem dim_bot : T.dim ⊥ = 0 := tendsto_nhds_unique (T.tendsto_dim ⊥) (by simp)

@[simp] theorem dim_span_inf (N : ℕ → G.Sub) : T.dim (T.span ⊓ N) = T.dim N := by simp [dim]

theorem dim_mono (h : X ≤ Y) : T.dim X ≤ T.dim Y :=
  limit_le_limit (T.tendsto_dim X) (T.tendsto_dim Y) <| .of_forall fun n =>
    div_le_div_of_nonneg_right (val_mono (inf_le_inf_left _ (h n))) (T.val_span_pos n).le

theorem dim_sup_le (hX : X ≤ T.span) (hY : Y ≤ T.span) : T.dim (X ⊔ Y) ≤ T.dim X + T.dim Y :=
  limit_le_limit (T.tendsto_dim_of_le (sup_le hX hY)) ((T.tendsto_dim_of_le hX).add (T.tendsto_dim_of_le hY)) <|
    .of_forall fun n => by
      rw [← add_div]
      exact div_le_div_of_nonneg_right (CompleteMetricLattice.val_sup_le ..) (T.val_span_pos n).le

theorem le_iff : T.AsymptoticallyLEInSpan X N ↔ T.dim X ≤ T.dim (X ⊓ N) := by
  have h : Tendsto (fun n => relVal (T.span n ⊓ X n) (N n) / val (T.span n)) (hyperfilter ℕ)
      (𝓝 (T.dim X - T.dim (X ⊓ N))) :=
    ((T.tendsto_dim X).sub (T.tendsto_dim (X ⊓ N))).congr fun n => by simp [relVal, sub_div, inf_assoc]
  refine ⟨fun le => (sub_eq_zero.1 (tendsto_nhds_unique h le)).le, fun le => ?_⟩
  rwa [le_antisymm le (T.dim_mono inf_le_left), sub_self] at h

theorem le_of_eventually (h : ∀ᶠ n in atTop, T.span n ⊓ X n ≤ N n) : T.AsymptoticallyLEInSpan X N :=
  tendsto_const_nhds.congr' <| Nat.hyperfilter_le_atTop <| h.mono fun n h => by
    simp [relVal_eq_zero_iff.2 h]

theorem le_of_le (h : X ≤ N) : T.AsymptoticallyLEInSpan X N := T.le_of_eventually (.of_forall fun n => inf_le_right.trans (h n))

theorem le_span_inf (N : ℕ → G.Sub) : T.AsymptoticallyLEInSpan N (T.span ⊓ N) := T.le_of_eventually (.of_forall fun _ => le_rfl)

theorem top_le_of_tendsto (h : Tendsto (fun n => relVal (T.span n) (N n) / val (T.span n)) atTop (𝓝 0)) :
    T.AsymptoticallyLEInSpan ⊤ N := by simpa [AsymptoticallyLEInSpan] using h.mono_left Nat.hyperfilter_le_atTop

namespace AsymptoticallyLEInSpan

variable {T}

theorem of_add (h : T.AsymptoticallyLEInSpan X N) (h' : T.AsymptoticallyLEInSpan X' N') (le : ∀ n, relVal (T.span n ⊓ A n) (B n) ≤
    relVal (T.span n ⊓ X n) (N n) + relVal (T.span n ⊓ X' n) (N' n)) : T.AsymptoticallyLEInSpan A B :=
  squeeze_zero (fun n => div_nonneg (relVal_nonneg ..) (T.val_span_pos n).le)
    (fun n => (div_le_div_of_nonneg_right (le n) (T.val_span_pos n).le).trans_eq (add_div ..))
    (by simpa using Tendsto.add h h')

theorem trans (h : T.AsymptoticallyLEInSpan X Y) (h' : T.AsymptoticallyLEInSpan Y Z) : T.AsymptoticallyLEInSpan X Z := h.of_add h' fun n => by
  rw [← relVal_inf_eq_of_le inf_le_left (Y n), inf_comm (Y n)]; exact relVal_triangle ..

theorem inf (h : T.AsymptoticallyLEInSpan X N) (h' : T.AsymptoticallyLEInSpan X N') : T.AsymptoticallyLEInSpan X (N ⊓ N') := h.of_add h' fun _ => MetricLattice.relVal_inf_le ..

theorem sup (h : T.AsymptoticallyLEInSpan X N) (h' : T.AsymptoticallyLEInSpan Y N) : T.AsymptoticallyLEInSpan (T.span ⊓ X ⊔ T.span ⊓ Y) N := h.of_add h' fun n => by
  refine (relVal_mono inf_le_right (sup_idem (N n)).le).trans ?_
  exact (le_add_of_nonneg_left (relVal_nonneg ..)).trans (relVal_inf_add_relVal_sup_le ..)

theorem dim_le (h : T.AsymptoticallyLEInSpan X N) : T.dim X ≤ T.dim N := (T.le_iff.1 h).trans (T.dim_mono inf_le_right)

theorem of_top (h : T.AsymptoticallyLEInSpan ⊤ N) (X : ℕ → G.Sub) : T.AsymptoticallyLEInSpan X N := (T.le_of_le le_top).trans h

theorem tendsto (h : T.AsymptoticallyLEInSpan X N) (le : X ≤ T.span) :
    Tendsto (fun n => relVal (X n) (N n) / val (T.span n)) (hyperfilter ℕ) (𝓝 0) :=
  Tendsto.congr (fun n => by rw [inf_eq_right.2 (le n)]) h

end AsymptoticallyLEInSpan

def capAt (δ : Λ) (N : ℕ → G.Sub) (n : ℕ) : ℝ :=
  1 - lengthMod (T.κ n • δ) (T.span n) (N n) / (T.κ n * size δ * val (T.span n))

def cap (δ : Λ) (N : ℕ → G.Sub) : ℝ := limUnder (hyperfilter ℕ) (T.capAt δ N)

variable (hδ : 0 < δ)
include hδ

theorem unit_pos (n : ℕ) : 0 < T.κ n * size δ * val (T.span n) :=
  mul_pos (mul_pos (T.κ_pos n) (size_pos hδ)) (T.val_span_pos n)

theorem depth_nonneg (n : ℕ) : 0 ≤ T.κ n • δ := smul_nonneg (T.κ_pos n).le hδ.le

theorem capAt_eq (N : ℕ → G.Sub) (n : ℕ) : T.capAt δ N n = val (T.span n ⊓ N n) / val (T.span n) +
    contact (T.κ n • δ) (T.span n) (N n) / (T.κ n * size δ * val (T.span n)) := by
  have := T.κ_pos n; have := size_pos hδ; have := T.val_span_pos n
  simp only [capAt, contact, relVal, size_smul]
  field_simp; ring

theorem ratio_le_capAt (N : ℕ → G.Sub) (n : ℕ) : val (T.span n ⊓ N n) / val (T.span n) ≤ T.capAt δ N n := by
  rw [T.capAt_eq hδ]
  exact le_add_of_nonneg_right (div_nonneg (contact_nonneg (T.depth_nonneg hδ n) ..) (T.unit_pos hδ n).le)

theorem capAt_le_one (N : ℕ → G.Sub) (n : ℕ) : T.capAt δ N n ≤ 1 :=
  sub_le_self _ (div_nonneg (lengthMod_nonneg ..) (T.unit_pos hδ n).le)

theorem tendsto_cap (N : ℕ → G.Sub) : Tendsto (T.capAt δ N) (hyperfilter ℕ) (𝓝 (T.cap δ N)) :=
  tendsto_limUnder_of_mem fun n => ⟨(T.ratio_mem N n).1.trans (T.ratio_le_capAt hδ N n), T.capAt_le_one hδ N n⟩

theorem dim_le_cap (N : ℕ → G.Sub) : T.dim N ≤ T.cap δ N :=
  limit_le_limit (T.tendsto_dim N) (T.tendsto_cap hδ N) (.of_forall (T.ratio_le_capAt hδ N))

theorem cap_le_one (N : ℕ → G.Sub) : T.cap δ N ≤ 1 := le_of_tendsto' (T.tendsto_cap hδ N) (T.capAt_le_one hδ N)

theorem cap_le_cap (h : ∀ᶠ n in atTop, (N n).red (T.κ n • δ) ≤ (N' n).red (T.κ n • δ)) : T.cap δ N ≤ T.cap δ N' :=
  limit_le_limit (T.tendsto_cap hδ N) (T.tendsto_cap hδ N') <| h.mono fun n h =>
    sub_le_sub_left (div_le_div_of_nonneg_right (relVal_mono le_rfl h) (T.unit_pos hδ n).le) _

theorem cap_mono (h : ∀ᶠ n in atTop, N n ≤ N' n) : T.cap δ N ≤ T.cap δ N' :=
  T.cap_le_cap hδ (h.mono fun _ h => Bundle.Sub.red_mono h _)

theorem cap_smul_le {a b : ℝ} (pos : 0 < a) (le : a ≤ b) (N : ℕ → G.Sub) : T.cap (b • δ) N ≤ T.cap (a • δ) N := by
  have ha : 0 < a • δ := depth_smul_pos pos hδ
  have hb : 0 < b • δ := depth_smul_pos (pos.trans_le le) hδ
  refine limit_le_limit (T.tendsto_cap hb N) (T.tendsto_cap ha N) (.of_forall fun n => sub_le_sub_left ?_ _)
  rw [div_le_div_iff₀ (T.unit_pos ha n) (T.unit_pos hb n), size_smul, size_smul, smul_comm _ a, smul_comm _ b]
  linarith [mul_le_mul_of_nonneg_right (mul_lengthMod_smul_le (T.depth_nonneg hδ n) pos.le le (T.span n) (N n))
    (T.unit_pos hδ n).le]

theorem cap_le_dim (h : ∀ᶠ n in atTop, (N n).DegGE 0) : T.cap δ N ≤ T.dim N := by
  have lim := (T.tendsto_dim N).add ((T.tendsto_deg_span.mono_left Nat.hyperfilter_le_atTop).neg.div_const (size δ))
  refine (limit_le_limit (T.tendsto_cap hδ N) lim (h.mono fun n h => ?_)).trans (by simp)
  rw [T.capAt_eq hδ, add_le_add_iff_left, ← neg_div, div_div, mul_right_comm _ (val _)]
  refine div_le_div_of_nonneg_right ?_ (T.unit_pos hδ n).le
  linarith [liouville (T.finDeg_span n) h.1 (T.depth_nonneg hδ n), h.2,
    Bundle.IsNeutral.deg_nonpos ((T.finDeg_span n).sup h.1), Bundle.IsNeutral.deg_nonpos ((T.finDeg_span n).inf h.1)]

theorem cap_add_cap_le (hN : N ≤ A) (hN' : N' ≤ B) (h : ∀ᶠ n in atTop, contact (T.κ n • δ) (A n) (B n) = 0) :
    T.cap δ N + T.cap δ N' ≤ T.cap δ (N ⊔ N') + T.cap δ (A ⊓ B) := by
  refine limit_le_limit ((T.tendsto_cap hδ _).add (T.tendsto_cap hδ _))
    ((T.tendsto_cap hδ _).add (T.tendsto_cap hδ _)) (h.mono fun n h => ?_)
  have key : lengthMod (T.κ n • δ) (T.span n) (A n ⊓ B n) + lengthMod (T.κ n • δ) (T.span n) (N n ⊔ N' n) ≤
      lengthMod (T.κ n • δ) (T.span n) (N n) + lengthMod (T.κ n • δ) (T.span n) (N' n) := by
    refine le_trans (add_le_add (relVal_mono (inf_idem _).ge ?_) (relVal_mono (sup_idem _).ge ?_))
      (relVal_inf_add_relVal_sup_le ..)
    · rw [(contact_eq_zero_iff_inf (T.depth_nonneg hδ n)).1 h]
      exact inf_le_inf (Bundle.Sub.red_mono (hN n) _) (Bundle.Sub.red_mono (hN' n) _)
    · exact sup_le (Bundle.Sub.red_mono le_sup_left _) (Bundle.Sub.red_mono le_sup_right _)
  have := div_le_div_of_nonneg_right key (T.unit_pos hδ n).le
  simp only [capAt, add_div, Pi.sup_apply, Pi.inf_apply] at this ⊢
  linarith

theorem mul_capAt (N : ℕ → G.Sub) (n : ℕ) : T.κ n * size δ * val (T.span n) * T.capAt δ N n =
    val ((T.span n).red (T.κ n • δ) ⊓ (N n).red (T.κ n • δ)) + T.κ n * size δ := by
  rw [val_red_inf_red (T.depth_nonneg hδ n), capAt, mul_sub, mul_div_cancel₀ _ (T.unit_pos hδ n).ne', size_smul,
    G.dim_eq]
  ring

theorem tendsto_lengthMod (hX : X ≤ T.span) (hX' : X' ≤ T.span) (h : ∀ ε > 0, ∃ Y Z, T.AsymptoticallyLEInSpan X Y ∧ T.AsymptoticallyLEInSpan X' Z ∧
    (∀ᶠ n in atTop, (Z n).red (T.κ n • δ) ≤ (Y n).red (T.κ n • δ)) ∧ T.cap δ Y ≤ T.dim X + ε) :
    Tendsto (fun n => lengthMod (T.κ n • δ) (X' n) (X n) / (T.κ n * val (T.span n))) (hyperfilter ℕ) (𝓝 0) := by
  have pos := size_pos hδ
  have unit := fun n => mul_pos (T.κ_pos n) (T.val_span_pos n)
  refine tendsto_order.2 ⟨fun a ha => .of_forall fun n => ha.trans_le (div_nonneg (lengthMod_nonneg ..) (unit n).le),
    fun ε hε => ?_⟩
  obtain ⟨Y, Z, hY, hZ, red, le⟩ := h (ε / size δ / 2) (by positivity)
  have lim := ((T.tendsto_cap hδ Y).sub (T.tendsto_dim_of_le (inf_le_of_left_le hX (b := Y)))).add (hZ.tendsto hX')
  have lt : T.cap δ Y - T.dim (X ⊓ Y) + 0 < ε / size δ := by linarith [T.le_iff.1 hY, div_pos hε pos]
  filter_upwards [lim.eventually_lt_const lt, Nat.hyperfilter_le_atTop red] with n lt red
  have d := T.depth_nonneg hδ n
  have h1 := lengthMod_le_add d (X' n) (X n) (X' n ⊓ Z n) (X n ⊓ Y n)
  rw [relVal_eq_zero_iff.2 (inf_le_left (a := X n)), relVal_of_ge inf_le_left, ← relVal, size_smul] at h1
  have h2 : lengthMod (T.κ n • δ) (X' n ⊓ Z n) (X n ⊓ Y n) ≤ _ :=
    (relVal_mono (le_inf (Bundle.Sub.red_mono (inf_le_left.trans (hX' n)) _)
      ((Bundle.Sub.red_mono inf_le_right _).trans red)) le_rfl).trans_eq
      (relVal_of_ge (le_inf (Bundle.Sub.red_mono (inf_le_left.trans (hX n)) _) (Bundle.Sub.red_mono inf_le_right _)))
  rw [Bundle.Sub.val_red d, size_smul, G.dim_eq] at h2
  have h3 := T.mul_capAt hδ Y n
  have := T.val_span_pos n
  rw [div_lt_iff₀ (unit n)]
  rw [Pi.inf_apply] at lt
  field_simp at lt
  linarith [mul_lt_mul_of_pos_left lt (T.κ_pos n)]

theorem tendsto_contact (hX : X ≤ T.span) (hX' : X' ≤ T.span) (hA : T.AsymptoticallyLEInSpan X A) (hB : T.AsymptoticallyLEInSpan X' B)
    (h : ∀ᶠ n in atTop, contact (T.κ n • δ) (A n) (B n) = 0) (le : T.cap δ (A ⊓ B) ≤ 0) :
    Tendsto (fun n => contact (T.κ n • δ) (X n) (X' n) / (T.κ n * val (T.span n))) (hyperfilter ℕ) (𝓝 0) := by
  have unit := fun n => mul_pos (T.κ_pos n) (T.val_span_pos n)
  have lim := ((T.tendsto_cap hδ (A ⊓ B)).add ((hA.tendsto hX).add (hB.tendsto hX'))).const_mul (size δ)
  rw [le_antisymm le ((T.dim_nonneg _).trans (T.dim_le_cap hδ _)), add_zero, add_zero, mul_zero] at lim
  refine squeeze_zero' (.of_forall fun n => div_nonneg (contact_nonneg (T.depth_nonneg hδ n) ..) (unit n).le)
    (Nat.hyperfilter_le_atTop (h.mono fun n h => ?_)) lim
  have d := T.depth_nonneg hδ n
  have h1 := (abs_le.1 (abs_contact_sub_le d (X n ⊓ A n) (X' n ⊓ B n) (X n) (X' n))).1
  rw [← relVal_eq_dist, ← relVal_eq_dist, contact_eq_inf d, Bundle.Sub.val_red d, size_smul, G.dim_eq] at h1
  have h2 : (X n ⊓ A n).red (T.κ n • δ) ⊓ (X' n ⊓ B n).red (T.κ n • δ) ≤
      (T.span n).red (T.κ n • δ) ⊓ (A n ⊓ B n).red (T.κ n • δ) := by
    rw [(contact_eq_zero_iff_inf d).1 h]
    exact le_inf (inf_le_of_left_le (Bundle.Sub.red_mono (inf_le_left.trans (hX n)) _))
      (inf_le_inf (Bundle.Sub.red_mono inf_le_right _) (Bundle.Sub.red_mono inf_le_right _))
  have h3 := T.mul_capAt hδ (A ⊓ B) n
  have h4 := mul_nonneg (mul_pos (T.κ_pos n) (size_pos hδ)).le
    (CompleteMetricLattice.val_nonneg (X n ⊓ A n ⊓ (X' n ⊓ B n)))
  have := T.val_span_pos n
  have := T.κ_pos n
  rw [Pi.inf_apply] at h3
  show _ / _ ≤ _
  field_simp
  linarith [val_mono h2]

end Span

end FontaineMazurTheory.FirstCurve
