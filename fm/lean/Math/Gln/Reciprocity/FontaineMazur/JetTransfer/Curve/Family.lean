import Gln.Reciprocity.FontaineMazur.JetTransfer.Curve.FarPointFamily
import Gln.Reciprocity.FontaineMazur.JetTransfer.ExactContact.LowFrequencyConditions

open Finset Filter Topology MetricLattice CompleteMetricLattice RealFiltration
open Real (exp log)
open scoped NNReal RealInnerProductSpace
noncomputable section
namespace FontaineMazurTheory.Transfer
open Cover

variable {Λ : DepthSpace} {G : Ground Λ} {K : Type} [Group K] [SheetGroup K] [Fintype K] {P : PrimeDepths Λ}
  {law : FrobeniusLaw K} {V : Cover.Places P law} {Q : Form K}

variable {A : Pt K → G.Sub} {S : (Pt K → ℝ) → G.Sub} {u η a b d t θ σ κ : ℝ} {w : Pt K → RealFiltration G.Sub}
  {D : Pt K → ℝ} {δ : Λ} {p : ℕ}

theorem mark_mem (hσ : 0 ≤ σ) (ht : 0 ≤ t) (le : t + σ ≤ a) (Y : G.Sub) :
    (mark σ Y).translate (-t) ∈ Set.Icc (const (-a)) (const 0) := by
  constructor <;> refine RealFiltration.le_def.2 fun s => ?_ <;> simp only [step_translate, step_mark hσ, step_const] <;>
    split_ifs <;> first | exact le_top | exact bot_le | (exfalso; linarith)

theorem const_mem (ht : 0 ≤ t) (le : t ≤ a) : (const (-t) : RealFiltration G.Sub) ∈ Set.Icc (const (-a)) (const 0) := by
  constructor <;> refine RealFiltration.le_def.2 fun s => ?_ <;> simp only [step_const] <;>
    split_ifs <;> first | exact le_top | exact bot_le | (exfalso; linarith)

theorem translate_neg_zero (y : RealFiltration G.Sub) : y.translate (-0) = y := by ext; simp [step_translate]

theorem pairing_const {W : Bundle Λ} (hδ : 0 ≤ δ) (Y : W.Sub) (c : ℝ) : pairing δ (indicator Y) (const c) = c * size δ * val Y := by
  simp [pairing_indicator_eq_vol hδ (Pairing.isBounded_const c), filtLat_const hδ]

omit [Fintype K] in
theorem condition_mark (h : IsPrecurve V d S) (hD : IsDivisor D) (hσ : 0 ≤ σ) (ht : 0 ≤ t) (Y : G.Sub) :
    DeRham.condition G.tensor S D ((mark σ Y).translate (-t)) =
      G.tensor.left (S ((t + σ) • D)) ⊔ G.tensor.left (S (t • D)) ⊓ G.tensor.right Y := by
  have anti {s s' : ℝ} (hs : 0 ≤ s) (le : s ≤ s') := G.tensor.left_mono
    (h.anti (hD.smul hs) (hD.smul (hs.trans le)) (smul_le_smul_of_nonneg_right le hD.nonneg))
  refine le_antisymm (iSup₂_le fun s _ => ?_) (sup_le (le_iSup₂_of_le (t + σ) (by positivity) ?_) (le_iSup₂_of_le t ht ?_)) <;>
    rw [step_translate, step_mark hσ]
  · split_ifs
    · exact le_sup_of_le_left (inf_le_left.trans (anti (by positivity) (by linarith)))
    · exact le_sup_of_le_right (inf_le_inf_right _ (anti ht (by linarith)))
    · simp
  · simp
  · exact inf_le_inf_left _ (G.tensor.right_mono (by simp; split_ifs <;> simp))

theorem sections_const (h : IsPrecurve V d S) (ht : 0 ≤ t) :
    DeRham.sections G.tensor S (Set.Ico u (u + η)) (fun _ => const (-t)) = G.tensor.left (S (intervalSheetOrder u η fun _ => t)) := by
  have : (const (-t) : RealFiltration G.Sub) = (mark 0 ⊥).translate (-t) := by
    ext s
    simp only [step_const, step_translate, step_mark le_rfl, neg_zero, sub_nonpos, ite_self]
  rw [← inf_cells h (t := fun _ => t) fun _ => ht, map_finset_inf, this]
  exact inf_congr rfl fun γ _ => by simp [condition_mark h (isDivisor_cell ..) le_rfl ht]

def family (A : Pt K → G.Sub) (S : (Pt K → ℝ) → G.Sub) (n n' : ℕ) (σ v : ℝ) : G.Sub :=
  G.tensor.left (S (intervalSheetOrder (v - n' * σ) (n' * σ) fun _ => σ)) ⊓ (range n).inf fun k =>
    DeRham.sections G.tensor S (Set.Ico (v + k * σ) (v + k * σ + σ)) fun γ => mark σ (A ⟨v + k * σ, γ⟩)

variable (G K) in
structure Choice where
  d : ℝ
  S : (Pt K → ℝ) → G.Sub
  Γ : G.Sub

variable (V Q) in
def choices (A : Pt K → G.Sub) : Filter (Choice G K) :=
  atTop.bind fun c : ℝ => atTop.bind fun d => (𝓟 {S | IsCurve V Q d S}).bind fun S => (𝓝[>] 0).bind fun σ =>
    atBot.map fun v => ⟨d, S, family A S ⌈(2 * c + 2) / σ ^ 2⌉₊ ⌊(d - c) / σ ^ 2⌋₊ σ v⟩

theorem eventually_choices {q : Choice G K → Prop} : (∀ᶠ i in choices V Q A, q i) ↔
    ∀ᶠ c : ℝ in atTop, ∀ᶠ d in atTop, ∀ S, IsCurve V Q d S → ∀ᶠ σ in 𝓝[>] 0, ∀ᶠ v in atBot,
      q ⟨d, S, family A S ⌈(2 * c + 2) / σ ^ 2⌉₊ ⌊(d - c) / σ ^ 2⌋₊ σ v⟩ := .rfl

theorem exists_of_choices {q : Choice G K → Prop} (h : ∀ᶠ i in choices V Q A, q i) :
    ∀ᶠ d in atTop, ∀ S, IsCurve V Q d S → ∃ Γ, q ⟨d, S, Γ⟩ :=
  (eventually_choices.1 h).exists.elim fun _ h => h.mono fun _ h S hS =>
    (h S hS).exists.elim fun _ h => h.exists.elim fun _ h => ⟨_, h⟩

variable (V Q A) in
theorem choices_of_degree {q : ℝ → Prop} (h : ∀ᶠ d in atTop, q d) : ∀ᶠ i in choices V Q A, IsCurve V Q i.d i.S ∧ q i.d :=
  eventually_choices.2 (.of_forall fun _ => h.mono fun _ h _ hS => .of_forall fun _ => .of_forall fun _ => ⟨hS, h⟩)

theorem disjoint_intervals (pos : 0 < σ) (v : ℝ) {k k' : ℕ} (ne : k ≠ k') :
    Disjoint (Set.Ico (v + k * σ) (v + k * σ + σ)) (Set.Ico (v + k' * σ) (v + k' * σ + σ)) := by
  refine Set.disjoint_left.2 fun x h h' => ne (le_antisymm ?_ ?_) <;> refine Nat.le_of_lt_add_one ?_ <;> rify <;>
    exact lt_of_mul_lt_mul_right (by linarith [h.1, h.2, h'.1, h'.2]) pos.le

namespace IsMoving

variable (h : IsMoving V κ w) (Q)
include h

theorem eventually_codim {X : Scales ℕ} [X.IsFar] [law.Along X] {Z}
    (lim : (X.farLimit G.toBundle).SubLim (fun n => (w (X.point n)).step 0) Z) (half : val Z = 1 / 2) (u : ℝ) (hη : 0 < η)
    (ha : 0 < a) (hθ : 0 < θ) : ∀ᶠ i in choices V Q fun x => (w x).step 0, ∀ y : K → RealFiltration G.Sub,
    (∀ γ, y γ ∈ Set.Icc (const (-a)) (const 0)) →
      |i.d * relVal i.Γ (DeRham.sections G.tensor i.S (Set.Ico u (u + η)) y) + farWeight V X u η y Z| ≤ θ := by
  obtain ⟨ε, hε, rfl⟩ : ∃ ε > 0, 18 * (a * η) * ε = θ := ⟨θ / _, by positivity, mul_div_cancel₀ _ (by positivity)⟩
  obtain ⟨Z', fin, near⟩ := (Bundle.dense_finDeg _).exists_dist_lt Z hε
  rw [eventually_choices]
  filter_upwards [eventually_ge_atTop 1, eventually_ge_atTop (a * η), (tendsto_id.const_mul_atTop hε).eventually_ge_atTop (-Z'.deg)]
    with c c1 ca (low : _ ≤ ε * c)
  filter_upwards [eventually_gt_atTop (3 * c + 3)] with d hd S hS
  filter_upwards [h.eventually_pairs hε, Ioc_mem_nhdsGT one_pos] with σ pairs ⟨σ0, σ1⟩
  have σ2 : σ ^ 2 ≤ 1 := pow_le_one₀ σ0.le σ1
  have n1 := (div_le_iff₀ (pow_pos σ0 2)).1 (Nat.le_ceil ((2 * c + 2) / σ ^ 2))
  have n2 := (lt_div_iff₀ (pow_pos σ0 2)).1 (sub_lt_iff_lt_add.2 (Nat.ceil_lt_add_one (a := (2 * c + 2) / σ ^ 2) (by positivity)))
  have n3 := (le_div_iff₀ (pow_pos σ0 2)).1 (Nat.floor_le (a := (d - c) / σ ^ 2) (div_nonneg (by linarith) (sq_nonneg σ)))
  have n4 := (div_lt_iff₀ (pow_pos σ0 2)).1 (Nat.lt_floor_add_one ((d - c) / σ ^ 2))
  generalize ⌈(2 * c + 2) / σ ^ 2⌉₊ = n at *
  generalize ⌊(d - c) / σ ^ 2⌋₊ = n' at *
  filter_upwards [eventually_le_atBot (u - n * σ)] with v hv y mem
  have marks (Y : G.Sub) := translate_neg_zero (mark σ Y) ▸ mark_mem σ0.le le_rfl (zero_add σ).le Y
  have above (k : ℕ) : v - n' * σ + n' * σ ≤ v + k * σ := by linarith [mul_nonneg k.cast_nonneg σ0.le]
  have below {k} (hk : k < n) : Disjoint (Set.Ico (v + k * σ) (v + k * σ + σ)) (Set.Ico u (u + η)) :=
    Set.disjoint_left.2 fun x h h' => by nlinarith [h.2, h'.1, show (k + 1 : ℝ) ≤ n from mod_cast hk]
  have first := isLUB_sections X hS (range n) (v + · * σ) (fun _ => σ) (fun _ => σ)
    (fun k γ => mark σ ((w ⟨v + k * σ, γ⟩).step 0)) (v := v - n' * σ) (ρ := n' * σ) (by positivity) σ0 (by linarith)
    (fun k _ => ⟨σ0, above k, σ0.le, fun _ => marks _⟩) (fun _ _ _ _ => disjoint_intervals σ0 v) (by simp; linarith)
  have second := isLUB_sections X hS (cons none ((range n).map .some) (by simp)) (·.elim u (v + · * σ)) (·.elim η fun _ => σ)
    (·.elim a fun _ => σ) (·.elim y fun k γ => mark σ ((w ⟨v + k * σ, γ⟩).step 0)) (v := v - n' * σ) (ρ := n' * σ)
    (by positivity) σ0 (by linarith)
    (by
      rintro (_ | k) -
      exacts [⟨hη, (above n).trans (le_sub_iff_add_le.1 hv), ha.le, mem⟩, ⟨σ0, above k, σ0.le, fun _ => marks _⟩])
    (by
      rintro (_ | k) hk (_ | k') hk' ne
      exacts [(ne rfl).elim, (below (by simpa using hk')).symm, below (by simpa using hk), disjoint_intervals σ0 v (by simpa using ne)])
    (by simp; linarith)
  simp only [sum_cons, sum_map, inf_cons, inf_map, Function.comp_def, Function.Embedding.some_apply, Option.elim_none,
    Option.elim_some, add_comm (farWeight V X u η y _), inf_comm (DeRham.sections G.tensor S _ y), ← add_assoc, ← inf_assoc] at second
  obtain ⟨c', eq, c2, c3⟩ : ∃ c', d - σ * (n' * σ) = c' ∧ c ≤ c' ∧ c' ≤ c + 1 := ⟨_, rfl, by linarith, by linarith⟩
  have c0 : 0 < c' := by linarith
  rw [eq] at first second
  have key := abs_isLUB_sub_le (c := c') (t := a * η / c') (e := c' * (17 * ε)) fin first second (by positivity)
    (div_le_one_of_le₀ (by linarith) c0.le) (fun Y hY => ?_)
    fun Y => by simpa only [div_mul_cancel₀ _ c0.ne'] using abs_farWeight_sub_le hη.le ha.le mem Y Z'
  · have last := abs_farWeight_sub_le (V := V) (u := u) hη.le ha.le mem Z Z'
    grw [near.le] at last
    rw [← mul_assoc (a * η / c'), div_mul_cancel₀ _ c0.ne'] at key
    simp only [relVal, family, abs_le] at key last ⊢
    constructor <;> linarith [key.1, key.2, last.1, last.2]
  let δ (j : ℕ × K) := σ • X.farDepth V (DeRham.cell (Set.Ico (v + j.1 * σ) (v + j.1 * σ + σ)) j.2)
  have nonneg (u η γ) := X.farDepth_nonneg V (isDivisor_cell u η γ)
  have apart : Depth.Apart (range n ×ˢ univ) δ := ⟨fun _ _ => smul_nonneg σ0.le (nonneg ..), fun i _ j _ ne => by
    simp only [δ, ← X.farDepth_smul V σ (isDivisor_cell ..).integrable]
    rw [← X.farDepth_inf V ((isDivisor_cell ..).smul σ0.le).integrable ((isDivisor_cell ..).smul σ0.le).integrable, ← X.farDepth_zero V]
    congr 1
    ext x
    classical
    simp only [Pi.inf_apply, Pi.smul_apply, DeRham.cell, Set.indicator_apply]
    split_ifs with h h' <;> try (simp [σ0.le]; done)
    exact (Set.disjoint_left.1 (disjoint_intervals σ0 v fun e => ne (Prod.ext e (h.2.symm.trans h'.2))) h.1 h'.1).elim⟩
  have total : size (∑ j ∈ range n ×ˢ univ, δ j) = n * σ ^ 2 := by
    simp only [δ, size_sum, size_smul, size_farDepth_cell σ0.le, sum_product, sum_const, card_univ, card_range, nsmul_eq_mul, card_product, Nat.cast_mul]
    field_simp
  have sharp := sharp_maximum (c := c') (h := ε * c) (B := fun j => X.old ((w ⟨v + j.1 * σ, j.2⟩).step 0)) apart near.le ⟨fin, by linarith⟩ hY
    (fun j _ => ⟨by simp [half, h.half], by
      have := (pairs σ ⟨σ0, le_rfl⟩ (v + j.1 * σ) j.2).le_far lim σ0 σ0.le (marks _)
      rw [filtrationInLimit_mark σ0.le, pairing_mark (nonneg ..) σ0.le] at this
      simp only [δ, size_smul, size_farDepth_cell σ0.le]
      linarith⟩) (by linarith)
  rw [total] at sharp
  simp only [δ, sum_product] at sharp
  simp only [farWeight, filtrationInLimit_mark σ0.le, pairing_mark (nonneg ..) σ0.le, sum_neg_distrib]
  linarith [mul_le_mul_of_nonneg_left (show 2 * c + 3 * (n * σ ^ 2) ≤ 17 * c' by linarith) hε.le]

theorem eventually_relVal_le (u : ℝ) (hη : 0 < η) (ha : 0 < a) (hθ : 0 < θ) : ∀ᶠ i in choices V Q fun x => (w x).step 0,
    ∀ γ b, ∀ y ∈ Set.Icc (const (-a)) (const 0), Pairs V (fun x => (w x).step 0) u η γ y b →
      relVal i.Γ (DeRham.condition G.tensor i.S (DeRham.cell (Set.Ico u (u + η)) γ) y) ≤ Short.unit ⟨η, i.d, i.S⟩ * (θ - b) := by
  classical
  obtain ⟨X, _, _⟩ := law.exists_along
  obtain ⟨Z, lim, half⟩ := h.exists_far X
  filter_upwards [h.eventually_codim Q (θ := θ * (η / Fintype.card K)) lim half u hη ha (by positivity),
    choices_of_degree V Q _ (eventually_gt_atTop 0)] with i codim ⟨_, d0⟩ γ b y mem pairs
  have h1 := le_of_abs_le <| codim (fun k => if k = γ then y else const (-0)) fun k => by
    split_ifs
    exacts [mem, const_mem le_rfl ha.le]
  rw [farWeight, sum_eq_single γ (fun k _ ne => by
    rw [if_neg ne, const_compatibility, pairing_const (X.farDepth_nonneg V (isDivisor_cell ..))]; simp) (by simp), DeRham.sections] at h1
  grw [← relVal_mono le_rfl (inf_le (mem_univ γ)), if_pos rfl, ← pairs.le_far lim hη ha.le mem] at h1
  rw [Short.unit, ← div_div, div_mul_eq_mul_div, le_div_iff₀ d0]
  linarith

theorem eventually_contact (u : ℝ) (hη : 0 < η) (ht : 0 ≤ t) (hδ : 0 ≤ δ) (le : δ ≤ b • P p) (hθ : 0 < θ) :
    ∀ᶠ i in choices V Q fun x => (w x).step 0, contact δ i.Γ (G.tensor.left (i.S (intervalSheetOrder u η fun _ => t))) ≤ θ / i.d := by
  refine eventually_choices.2 (.of_forall fun c => ?_)
  filter_upwards [eventually_gt_atTop (η * t), eventually_gt_atTop (Fintype.card K : ℝ)] with d lt lt' S hS
  have hS' : IsCurve V Q d fun D => G.tensor.left (S D) := G.left_eq ▸ hS.map (G.rename IndexRelabelling.even)
  obtain ⟨σ₀, pos, low⟩ := eventually_contact_low (c := fun x => (Set.Ico u (u + η)).indicator 1 x * t) hS'.toIsPrecurve
    ⟨fun _ => mul_nonneg (Set.indicator_nonneg (by simp) _) ht,
      ((MeasureTheory.integrable_indicator_iff measurableSet_Ico).2 (MeasureTheory.integrableOn_const (C := (1 : ℝ)) (by simp))).mul_const t⟩
    (by simpa [Weil.deg, MeasureTheory.integral_mul_const, MeasureTheory.integral_indicator_one, hη.le]) hδ le (div_pos hθ hS.pos)
  filter_upwards [Ioc_mem_nhdsGT pos, Ioc_mem_nhdsGT one_pos] with σ ⟨σ0, small⟩ ⟨_, σ1⟩
  generalize ⌈(2 * c + 2) / σ ^ 2⌉₊ = n
  generalize ⌊(d - c) / σ ^ 2⌋₊ = n'
  let start : ℕ ⊕ ℕ → ℝ := Sum.elim (fun k => -((k + 1) * σ)) fun k => k * σ
  let ψ (j : (ℕ ⊕ ℕ) × K) := σ • DeRham.cell (Set.Ico (start j.1) (start j.1 + σ)) j.2
  have hψ (j) : IsDivisor (ψ j) := (isDivisor_cell ..).smul σ0.le
  have moved (j v) : left (.central v) (ψ j) = σ • DeRham.cell (Set.Ico (v + start j.1) (v + start j.1 + σ)) j.2 := by
    classical
    ext x
    simp [ψ, Cover.left, DeRham.cell, Set.indicator_apply, add_assoc]
  refine (low ((range n').disjSum (range n) ×ˢ univ) ψ (fun j v => G.tensor.left (S (left (.central v) (ψ j))) ⊔
    G.tensor.right (j.1.elim (fun _ => ⊥) fun k : ℕ => (w ⟨v + k * σ, j.2⟩).step 0))
    (fun j _ => ⟨hψ j, fun x => ?_, start j.1, fun x ne => ?_⟩)
    fun j _ => ⟨(isAsymptoticallyHeightZero_left hS' (hψ j) (admissible_of_deg_lt (hψ j) ?_)).sup ?_, fun _ => le_sup_left⟩).mono fun v le => ?_
  · exact (mul_le_of_le_one_right σ0.le (Set.indicator_le_self' (f := (1 : Pt K → ℝ)) (by simp) _)).trans small
  · obtain ⟨⟨h1, h2⟩, -⟩ := Set.mem_of_indicator_ne_zero (right_ne_zero_of_mul ne)
    exact abs_le.2 ⟨by linarith, by linarith⟩
  · rw [deg_smul, deg_cell σ0.le]
    exact lt'.trans_le' (mul_le_of_le_one_right (by positivity) (mul_le_one₀ σ1 (by positivity)
      (div_le_one_of_le₀ (σ1.trans (Nat.one_le_cast.2 Fintype.card_pos)) (by positivity))))
  · rw [G.right_eq]
    refine IsAsymptoticallyHeightZero.map (fun ε hε => ?_) _
    obtain ⟨_ | k, γ⟩ := j
    · exact .of_forall fun _ => ⟨⊥, by simp [hε.le], .bot, by simp [hε.le]⟩
    obtain ⟨C, hC⟩ := h.exists_height γ hε
    filter_upwards [((Real.tendsto_exp_atBot.comp (tendsto_atBot_add_const_right _ (k * σ) tendsto_id)).const_mul C).eventually_le_const
      (show _ < ε by simpa)] with v hv
    exact (hC (v + k * σ)).imp fun Y hY => ⟨(dist_comm ..).trans_le hY.1, hY.2.finDeg, (neg_le_neg hv).trans hY.2.le⟩
  refine le_of_eq_of_le (congrArg (contact δ · _) ?_) le
  simp only [inf_product_left, inf_disjSum, moved, start, Sum.elim_inl, Sum.elim_inr, BotHomClass.map_bot, sup_bot_eq, family]
  congr 1
  · simp only [inf_cells hS'.toIsPrecurve (t := fun _ => σ) fun _ => σ0.le]
    clear le
    induction n' with
    | zero => exact (congrArg (fun D => G.tensor.left (S D)) (by ext; simp [intervalSheetOrder])).trans hS'.toIsPrecurve.map_zero
    | succ k ih =>
      rw [range_add_one, inf_insert, ← ih, ← hS'.map_sup (isDivisor_intervalSheetOrder fun _ => σ0.le) (isDivisor_intervalSheetOrder fun _ => σ0.le)]
      congr 2
      ext x
      have := mul_nonneg k.cast_nonneg σ0.le
      simp only [intervalSheetOrder, Pi.sup_apply, Set.indicator_apply, Set.mem_Ico, Pi.one_apply, Nat.cast_succ, add_mul, one_mul, ite_mul, zero_mul]
      grind
  refine inf_congr rfl fun k _ => inf_congr rfl fun γ _ => ?_
  beta_reduce
  rw [← translate_neg_zero (mark ..), condition_mark hS.toIsPrecurve (isDivisor_cell ..) σ0.le le_rfl]
  simp [hS.toIsPrecurve.map_zero]

theorem eventually_le_lengthMod (u : ℝ) (hη : 0 < η) (ht : 0 < t) (hδ : 0 < δ) (le : δ ≤ b • P p) (hθ : 0 < θ) :
    ∀ᶠ i in choices V Q fun x => (w x).step 0, size δ * (Short.unit ⟨η, i.d, i.S⟩ * (Fintype.card K * t / 2 - θ)) ≤
      lengthMod δ i.Γ (G.tensor.left (i.S (intervalSheetOrder u η fun _ => t))) := by
  obtain ⟨X, _, _⟩ := law.exists_along
  obtain ⟨Z, lim, half⟩ := h.exists_far X
  have := size_pos hδ
  filter_upwards [h.eventually_codim Q (θ := θ * (η / Fintype.card K) / 2) lim half u hη ht (by positivity),
    h.eventually_contact Q (θ := size δ * (θ * (η / Fintype.card K) / 2)) u hη ht.le hδ.le le (by positivity),
    choices_of_degree V Q _ (eventually_gt_atTop 0)] with i codim small ⟨hS, d0⟩
  have h1 := neg_le_of_abs_le <| codim _ fun _ => const_mem ht.le le_rfl
  simp only [sections_const hS.toIsPrecurve ht.le, farWeight, const_compatibility, pairing_const (X.farDepth_nonneg V (isDivisor_cell ..)),
    size_farDepth_cell hη.le, half, sum_const, card_univ, nsmul_eq_mul] at h1
  rw [le_div_iff₀ d0] at small
  rw [lengthMod_eq, Short.unit, ← div_div, div_mul_eq_mul_div, ← mul_div_assoc, div_le_iff₀ d0]
  linear_combination size δ * h1 + small

end IsMoving

end FontaineMazurTheory.Transfer
