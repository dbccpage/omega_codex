import Gln.Reciprocity.FontaineMazur.DeRham.Sections.JointContact
import Gln.Reciprocity.FontaineMazur.DeRham.Sections.OrderCondition
import Gln.Reciprocity.FontaineMazur.Fibres.Curve.SheetDivisors
import Gln.Reciprocity.FontaineMazur.Cover.WeakCurve.BaseDivisors

noncomputable section

open MeasureTheory Real Set MetricLattice RealFiltration
open scoped BigOperators NNReal

namespace FontaineMazurTheory.DeRham

open Cover Bundle

variable {Λ : DepthSpace} {E W B : Bundle Λ} {K : Type} (t : Tensor E W B) {S : (Pt K → ℝ) → E.Sub}
  {L D D' : Pt K → ℝ} {I : Set ℝ} {a c d s u v w : ℝ} {δ : Λ} {κ κ' : K} {x : Pt K} {X : B.Sub}

theorem cell_of_mem (h : x.u ∈ I) (h' : x.sheet = κ) : cell I κ x = 1 := indicator_of_mem (by exact ⟨h, h'⟩) _

theorem cell_of_notMem (h : x.u ∉ I) : cell I κ x = 0 := indicator_of_notMem (fun h' => h h'.1) _

theorem cell_of_ne (h : x.sheet ≠ κ) : cell I κ x = 0 := indicator_of_notMem (fun h' => h h'.2) _

theorem cell_nonneg (I : Set ℝ) (κ : K) : 0 ≤ cell I κ := indicator_nonneg fun _ _ => zero_le_one

theorem cell_eq_sheetIndicator₂ (I : Set ℝ) (κ : K) : cell I κ = Fibres.sheetIndicator₂ κ (I.indicator 1) := by
  ext x
  by_cases h : x.u ∈ I <;> by_cases h' : x.sheet = κ <;> simp [cell, Fibres.sheetIndicator₂, h, h']

theorem cell_apart (ne : κ ≠ κ') (I I' : Set ℝ) (x : Pt K) : cell I κ x = 0 ∨ cell I' κ' x = 0 :=
  (ne.ne_or_ne x.sheet).imp (fun h => cell_of_ne h.symm) fun h => cell_of_ne h.symm

theorem sum_cell [Fintype K] (I : Set ℝ) : ∑ κ : K, cell I κ = base (I.indicator 1) := by
  ext x
  rw [Finset.sum_apply, Finset.sum_eq_single x.sheet (fun _ _ h => cell_of_ne h.symm) (by simp),
    cell_eq_sheetIndicator₂, Fibres.sheetIndicator₂_of_eq rfl, base_apply]

theorem cell_le_base (I : Set ℝ) (κ : K) : cell I κ ≤ base (I.indicator 1) :=
  (cell_eq_sheetIndicator₂ I κ).trans_le (Fibres.sheetIndicator₂_le_base (indicator_nonneg fun _ _ => zero_le_one) κ)

theorem isDivisor_Ico (u v : ℝ) : BaseCurve.IsDivisor ((Ico u v).indicator 1) :=
  ⟨indicator_nonneg fun _ _ => zero_le_one,
    (integrable_indicator_iff measurableSet_Ico).2 (integrableOn_const (by simp))⟩

theorem isDivisor_smul_block (ha : 0 ≤ a) (u v : ℝ) : BaseCurve.IsDivisor (a • Weil.block u v) :=
  ⟨smul_nonneg ha (indicator_nonneg fun _ _ => zero_le_one), ((Weil.Regular.block u v).smul a).integrable⟩

theorem deg_Ico (le : u ≤ v) : Weil.deg ((Ico u v).indicator 1) = v - u := by
  rw [Weil.deg, integral_indicator_one measurableSet_Ico, volume_real_Ico_of_le le]

theorem admissible_add_Ico (le : u ≤ v) (adm : Admissible (d - a * (v - u)) L) :
    Admissible d (L + a • base ((Ico u v).indicator 1)) := by
  have := adm.base_add ((isDivisor_Ico u v).integrable.smul a)
  rwa [Weil.deg_smul, deg_Ico le, add_sub_cancel, add_comm] at this

theorem admissible_add_cell (ha : 0 ≤ a) (le : u ≤ v) (adm : Admissible (d - a * (v - u)) L) (κ : K) :
    Admissible d (L + a • cell (Ico u v) κ) :=
  (admissible_add_Ico le adm).mono (add_le_add le_rfl (smul_le_smul_of_nonneg_left (cell_le_base _ _) ha))

theorem admissible_cell (ha : 0 ≤ a) (le : u ≤ v) (room : a * (v - u) < d) (κ : K) :
    Admissible d (a • cell (Ico u v) κ) := by
  simpa using admissible_add_cell ha le (admissible_zero (sub_pos.2 room)) κ

section

variable {y y' : RealFiltration W.Sub}

theorem condition_mono (le : y ≤ y') : condition t S D y ≤ condition t S D y' :=
  obeying_mono t (fun _ _ => le_rfl) le

@[simp] theorem condition_inf_zero : condition t S D (y ⊓ const 0) = condition t S D y := obeying_inf_zero ..

theorem condition_smul {c : ℝ≥0} (hc : c ≠ 0) : condition t S D (c • y) = condition t S ((c : ℝ) • D) y := by
  simp only [condition, obeying_smul t hc, mul_smul]

theorem left_le_condition (ha : 0 ≤ a) (ge : const (-a) ≤ y) : t.left (S (a • D)) ≤ condition t S D y :=
  left_le_obeying t (fun s => S (s • D)) ha ge

variable [Fintype K] {y y' : K → RealFiltration W.Sub}

theorem le_sections_iff : X ≤ sections t S I y ↔ ∀ κ, X ≤ condition t S (cell I κ) (y κ) := by simp [sections]

theorem sections_le (κ : K) : sections t S I y ≤ condition t S (cell I κ) (y κ) := (le_sections_iff t).1 le_rfl κ

theorem sections_mono (le : ∀ κ, y κ ≤ y' κ) : sections t S I y ≤ sections t S I y' :=
  Finset.inf_mono_fun fun κ _ => condition_mono t (le κ)

@[simp] theorem sections_inf_zero : (sections t S I fun κ => y κ ⊓ const 0) = sections t S I y := by
  simp only [sections, condition_inf_zero]

theorem sections_comap {W' : Bundle Λ} (f : Embedding W' W) (y : K → RealFiltration W'.Sub) :
    sections (t.comap (.refl E) f) S I y = sections t S I fun κ => f.filt (y κ) := rfl

theorem map_sections {W' B' : Bundle Λ} {t' : Tensor E W' B'} {e : Embedding B B'} {f : Embedding W W'}
    (left : ∀ X, e.sub (t.left X) = t'.left X) (right : ∀ Y, e.sub (t.right Y) = t'.right (f.sub Y)) :
    e.sub (sections t S I y) = sections t' S I fun κ => f.filt (y κ) := by
  simp only [sections, condition, map_finset_inf, Function.comp_def, map_obeying t left right]

variable [Nonempty K]

theorem sheetContact_nonneg : 0 ≤ sheetContact t S δ I y := jointContact_nonneg ..

theorem lengthMod_sections_le (X : B.Sub) : lengthMod δ X (sections t S I y) ≤
    ∑ κ, lengthMod δ X (condition t S (cell I κ) (y κ)) + sheetContact t S δ I y :=
  lengthMod_le_jointContact ..

variable {t} in
theorem IsLoss.sheetContact_eq_zero {ϖ : Λ} {r b : ℝ} (h : IsLoss t S d ϖ 0 0) (ha : 0 ≤ a)
    (hy : ∀ κ, y κ ∈ Icc (const (-a)) (const 0)) (pos : 0 < r) (short : r ≤ 1 / 2) (room : a * r < d)
    (hb : 0 < b) (hδ : 0 ≤ δ) (le : δ ≤ b • ϖ) : sheetContact t S δ (Ico u (u + r)) y = 0 := by
  have hd : d ≠ 0 := (lt_of_le_of_lt (by positivity) room).ne'
  have : sheetContact t S (b • ϖ) (Ico u (u + r)) y = 0 := by
    simpa [hd] using h (u := u) (δ := b) ha hy pos short room (by simpa using hb)
  exact le_antisymm ((jointContact_mono _ hδ le).trans_eq this) (sheetContact_nonneg t)

end

variable [Group K] [SheetGroup K] {P : PrimeDepths Λ} {law : FrobeniusLaw K} {V : Cover.Places P law}

theorem cell_isDivisor [Fintype K] (u v : ℝ) (κ : K) : IsDivisor (cell (Ico u v) κ) := by
  rw [cell_eq_sheetIndicator₂]
  exact Fibres.divisor_sheetIndicator₂ (isDivisor_Ico u v).nonneg (isDivisor_Ico u v).integrable κ

theorem cell_deg [Fintype K] (le : u ≤ v) (κ : K) : deg (cell (Ico u v) κ) = (v - u) / Fintype.card K := by
  rw [cell_eq_sheetIndicator₂, Fibres.degree_sheetIndicator₂, deg_Ico le]

variable (h : IsPrecurve V d S)
include h

theorem antitoneOn_add_orders (hL : IsDivisor L) (hD : IsDivisor D) :
    AntitoneOn (fun s : ℝ => S (L + s • D)) (Ici 0) := fun _ hs _ hs' le =>
  h.anti (hL.add (hD.smul hs)) (hL.add (hD.smul hs')) (add_le_add le_rfl (smul_le_smul_of_nonneg_right le hD.nonneg))

theorem antitoneOn_orders (hD : IsDivisor D) : AntitoneOn (fun s : ℝ => S (s • D)) (Ici 0) := by
  simpa using antitoneOn_add_orders h .zero hD

theorem isRuler_add_orders (hL : IsDivisor L) (hD : IsDivisor D) (ha : 0 ≤ a) (adm : Admissible d (L + a • D)) :
    IsRuler (fun s : ℝ => S (L + s • D)) (deg D / d) a where
  anti := antitoneOn_add_orders h hL hD
  rate_nonneg := div_nonneg hD.deg_nonneg h.pos.le
  nonneg := ha
  val_eq s hs := by
    have := h.relVal_add_of_admissible hL (hD.smul hs.1)
      (adm.mono (add_le_add le_rfl (smul_le_smul_of_nonneg_right hs.2 hD.nonneg)))
    rw [relVal_of_ge (h.add_le_left hL (hD.smul hs.1)), deg_smul] at this
    have hd := h.pos
    simp only [zero_smul, add_zero]
    field_simp
    linarith

theorem isRuler_orders (hD : IsDivisor D) (ha : 0 ≤ a) (adm : Admissible d (a • D)) :
    IsRuler (fun s : ℝ => S (s • D)) (deg D / d) a := by
  simpa using isRuler_add_orders h .zero hD ha (by simpa using adm)

section

variable {y y' : RealFiltration W.Sub} (hD : IsDivisor D)
include hD

theorem condition_le (hs : 0 ≤ s) : condition t S D y ≤ t.left (S (s • D)) ⊔ t.right (y.step (-s)) :=
  obeying_le t (antitoneOn_orders h hD) hs y

theorem condition_le_left (ha : 0 ≤ a) (le : y ≤ const (-a)) : condition t S D y ≤ t.left (S (a • D)) :=
  obeying_le_left t (antitoneOn_orders h hD) ha le

theorem condition_const (ha : 0 ≤ a) : condition t S D (const (-a)) = t.left (S (a • D)) :=
  obeying_const t (antitoneOn_orders h hD) ha

theorem condition_anti (hD' : IsDivisor D') (le : D ≤ D') : condition t S D' y ≤ condition t S D y :=
  obeying_mono t (fun _ hs => h.anti (hD.smul hs) (hD'.smul hs) (smul_le_smul_of_nonneg_left le hs)) le_rfl

theorem left_inf_condition (hL : IsDivisor L) (apart : ∀ x, L x = 0 ∨ D x = 0) :
    t.left (S L) ⊓ condition t S D y = obeying t (fun s => S (L + s • D)) y :=
  (left_inf_obeying t (antitoneOn_orders h hD) ..).trans <| obeying_congr t (fun s hs =>
    (h.map_add hL (hD.smul hs) fun x => (apart x).imp_right fun e => by simp [e]).symm) y

theorem condition_divisor_sup (hD' : IsDivisor D') :
    condition t S (D ⊔ D') y = condition t S D y ⊓ condition t S D' y := by
  refine (obeying_congr t (fun s hs => ?_) y).trans
    (obeying_inf_obeying t (antitoneOn_orders h hD) (antitoneOn_orders h hD') y).symm
  rw [← h.map_sup (hD.smul hs) (hD'.smul hs)]
  exact congrArg S (funext fun x => mul_max_of_nonneg _ _ hs)

variable (ha : 0 ≤ a) (adm : Admissible d (a • D)) (hy : y ∈ Icc (const (-a)) (const 0))
  (hy' : y' ∈ Icc (const (-a)) (const 0))
include ha

theorem relVal_condition_le [IsSpace W] (hD' : IsDivisor D') (ge : const (-a) ≤ y) :
    d * relVal (condition t S D y) (condition t S D' y) ≤ a * ∫ x, max (D' x - D x) 0 := by
  rw [← le_div_iff₀' h.pos]
  refine (relVal_obeying_le t (c := (a * ∫ x, max (D' x - D x) 0) / d) (antitoneOn_orders h hD)
    (antitoneOn_orders h hD') ha ge fun s hs => ?_).trans_eq (by rw [IsSpace.dim_eq, one_mul])
  rw [le_div_iff₀' h.pos]
  refine (h.relVal_le (hD.smul hs.1) (hD'.smul hs.1)).trans (le_trans (le_of_eq ?_)
    (mul_le_mul_of_nonneg_right hs.2 (integral_nonneg fun _ => le_max_right ..)))
  simp [← integral_const_mul, mul_max_of_nonneg _ _ hs.1, mul_sub]

include adm hy

theorem le_condition_iff :
    X ≤ condition t S D y ↔ ∀ s ∈ Ioc 0 a, X ≤ t.left (S (s • D)) ⊔ t.right (y.step (-s)) :=
  ⟨fun le _ hs => le.trans (condition_le t h hD hs.1.le),
    (isRuler_orders h hD ha adm).le_obeying_of_forall t hy (by simp [h.map_zero])⟩

theorem val_condition [IsSpace W] : d * val (condition t S D y) = d + deg D * y.mean := by
  have hd := h.pos
  rw [condition, (isRuler_orders h hD ha adm).val_obeying t hy, zero_smul, h.map_zero,
    show val (⊤ : E.Sub) = 1 from h.dim_eq, IsSpace.dim_eq]
  field_simp

include hy'

theorem condition_inf : condition t S D (y ⊓ y') = condition t S D y ⊓ condition t S D y' :=
  (isRuler_orders h hD ha adm).obeying_inf t hy hy'

theorem relVal_condition : d * relVal (condition t S D y) (condition t S D y') = deg D * relVal y y' := by
  rw [condition, condition, (isRuler_orders h hD ha adm).relVal_obeying t hy hy', ← mul_assoc,
    mul_div_cancel₀ _ h.pos.ne']

theorem lengthMod_condition (hδ : 0 ≤ δ) : d * lengthMod δ (condition t S D y) (condition t S D y') =
    deg D * ∫ b, lengthMod δ (y.step b) (y'.step b) := by
  rw [condition, condition, (isRuler_orders h hD ha adm).lengthMod_obeying t hy hy' hδ, ← mul_assoc,
    mul_div_cancel₀ _ h.pos.ne']

end

theorem independentIn_of_apart {ι : Type*} [Fintype ι] {D : ι → Pt K → ℝ} {U : ι → B.Sub} (hL : IsDivisor L)
    (hD : ∀ i, IsDivisor (D i)) (apart : Pairwise fun i j => ∀ x, D i x = 0 ∨ D j x = 0)
    (adm : Admissible d (L + ∑ i, D i)) (le : ∀ i, t.left (S (L + D i)) ≤ U i) :
    IndependentIn (t.left (S L)) U := by
  intro i s hi
  have hs : IsDivisor (∑ j ∈ s, D j) := .sum fun j _ => hD j
  have single {s : Finset ι} {j} (hj : j ∈ s) : L + D j ≤ L + ∑ j ∈ s, D j :=
    add_le_add le_rfl (Finset.single_le_sum (fun j _ => (hD j).nonneg) hj)
  have meet : (L + D i) ⊓ (L + ∑ j ∈ s, D j) = L := by
    ext x
    by_cases zero : D i x = 0
    · simpa [zero] using hs.apply_nonneg x
    · simpa [Finset.sum_eq_zero fun j (hj : j ∈ s) =>
        (apart (ne_of_mem_of_not_mem hj hi) x).resolve_right zero] using (hD i).apply_nonneg x
  have span := h.map_inf_of_admissible (hL.add (hD i)) (hL.add hs) (adm.mono (sup_le (single (Finset.mem_univ i))
    (add_le_add le_rfl (Finset.sum_le_univ_sum_of_nonneg fun j => (hD j).nonneg))))
  rw [meet] at span
  refine le_antisymm (sup_le inf_le_left inf_le_left) (((congrArg t.left span).trans (map_sup ..)).trans_le ?_)
  exact sup_le_sup (le_inf (t.left_mono (h.add_le_left hL (hD i))) (le i))
    (le_inf (t.left_mono (h.add_le_left hL hs)) (Finset.le_inf fun j hj =>
      (t.left_mono (h.anti (hL.add (hD j)) (hL.add hs) (single hj))).trans (le j)))

theorem base_Ico_eq (ha : 0 ≤ a) (u v : ℝ) :
    S (a • base ((Ico u v).indicator 1)) = S (base (a • Weil.block u v)) :=
  h.congr_ae ((isDivisor_Ico u v).base.smul ha) (isDivisor_smul_block ha u v).base
    ((Pt.measurePreserving_u.quasiMeasurePreserving.ae_eq_comp
      (indicator_ae_eq_of_ae_eq_set (f := (1 : ℝ → ℝ)) (Ico_ae_eq_Ioc (a := u) (b := v)))).const_smul a)

variable [Fintype K] {y y' : K → RealFiltration W.Sub}

theorem sections_split (uv : u ≤ v) (vw : v ≤ w) :
    sections t S (Ico u w) y = sections t S (Ico u v) y ⊓ sections t S (Ico v w) y := by
  have (κ : K) : cell (Ico u w) κ = cell (Ico u v) κ ⊔ cell (Ico v w) κ := by
    classical
    ext x
    simp only [cell, Pi.sup_apply, indicator_apply, mem_setOf_eq, mem_Ico, Pi.one_apply]
    grind
  simp only [sections, this, condition_divisor_sup t h (cell_isDivisor ..) (cell_isDivisor ..)]
  exact Finset.inf_inf

variable (ha : 0 ≤ a)
include ha

theorem sections_scalar (u v : ℝ) :
    (sections t S (Ico u v) fun _ => const (-a)) = t.left (S (base (a • Weil.block u v))) := by
  rw [← base_Ico_eq h ha, ← sum_cell, Finset.smul_sum, h.map_sum (fun κ _ => (cell_isDivisor u v κ).smul ha)
    fun κ _ κ' _ ne x => (cell_apart ne (Ico u v) (Ico u v) x).imp (by simp +contextual) (by simp +contextual),
    map_finset_inf]
  exact Finset.inf_congr rfl fun κ _ => condition_const t h (cell_isDivisor u v κ) ha

theorem left_le_sections (ge : ∀ κ, const (-a) ≤ y κ) :
    t.left (S (base (a • Weil.block u v))) ≤ sections t S (Ico u v) y :=
  (sections_scalar t h ha u v).ge.trans (sections_mono t ge)

theorem sections_le_left (le : ∀ κ, y κ ≤ const (-a)) :
    sections t S (Ico u v) y ≤ t.left (S (base (a • Weil.block u v))) :=
  (sections_mono t le).trans (sections_scalar t h ha u v).le

variable (uv : u ≤ v) (hy : ∀ κ, y κ ∈ Icc (const (-a)) (const 0)) (hy' : ∀ κ, y' κ ∈ Icc (const (-a)) (const 0))
include uv hy

theorem independentIn_sheets (hL : IsDivisor L) (adm : Admissible (d - a * (v - u)) L) :
    IndependentIn (t.left (S L)) fun κ => condition t S (cell (Ico u v) κ) (y κ) :=
  independentIn_of_apart t h hL (fun κ => (cell_isDivisor u v κ).smul ha)
    (fun κ κ' ne x => (cell_apart ne (Ico u v) (Ico u v) x).imp (by simp +contextual) (by simp +contextual))
    (by rw [← Finset.smul_sum, sum_cell]; exact admissible_add_Ico uv adm)
    fun κ => (t.left_mono (h.add_le_right hL ((cell_isDivisor u v κ).smul ha))).trans
      (left_le_condition t ha (hy κ).1)

theorem val_left_inf_sections [IsSpace W] (hL : IsDivisor L) (adm : Admissible (d - a * (v - u)) L)
    (apart : ∀ x, x.u ∈ Ico u v → L x = 0) :
    d * val (t.left (S L) ⊓ sections t S (Ico u v) y) = d - deg L + (v - u) * 𝔼 κ, (y κ).mean := by
  have one (κ) : val (t.left (S L) ⊓ condition t S (cell (Ico u v) κ) (y κ)) - val (t.left (S L)) =
      (v - u) / Fintype.card K / d * (y κ).mean := by
    rw [left_inf_condition t h (cell_isDivisor ..) hL fun x => (em _).imp (apart x) cell_of_notMem,
      (isRuler_add_orders h hL (cell_isDivisor ..) ha (admissible_add_cell ha uv adm κ)).val_obeying t (hy κ),
      cell_deg uv]
    simp
  have hd := h.pos
  rw [sections, (independentIn_sheets t h ha uv hy hL adm).val_inf]
  simp only [one]
  rw [← Finset.mul_sum, Fintype.expect_eq_sum_div_card, t.val_left, IsSpace.dim_eq,
    ← h.val_of_admissible hL (adm.mono_degree (sub_le_self _ (mul_nonneg ha (sub_nonneg.2 uv))))]
  field_simp

variable (room : a * (v - u) < d)
include room

theorem val_sections [IsSpace W] : d * val (sections t S (Ico u v) y) = d + (v - u) * 𝔼 κ, (y κ).mean := by
  simpa [h.map_zero] using
    val_left_inf_sections t h ha uv hy .zero (admissible_zero (sub_pos.2 room)) fun _ _ => rfl

include hy'

theorem sections_inf :
    (sections t S (Ico u v) fun κ => y κ ⊓ y' κ) = sections t S (Ico u v) y ⊓ sections t S (Ico u v) y' :=
  (Finset.inf_congr rfl fun κ _ =>
    condition_inf t h (cell_isDivisor u v κ) ha (admissible_cell ha uv room κ) (hy κ) (hy' κ)).trans Finset.inf_inf

theorem relVal_sections [IsSpace W] :
    d * relVal (sections t S (Ico u v) y) (sections t S (Ico u v) y') = (v - u) * 𝔼 κ, relVal (y κ) (y' κ) := by
  simp only [relVal, val_eq_mean, Finset.expect_sub_distrib]
  rw [← sections_inf t h ha uv hy hy' room, mul_sub, val_sections t h ha uv hy room,
    val_sections t h ha uv (y := fun κ => y κ ⊓ y' κ)
      (fun κ => ⟨le_inf (hy κ).1 (hy' κ).1, inf_le_of_left_le (hy κ).2⟩) room]
  ring

end FontaineMazurTheory.DeRham
