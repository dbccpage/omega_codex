import Gln.Reciprocity.FontaineMazur.Cover.Defect.Defs
import Gln.Reciprocity.FontaineMazur.Cover.Defect.Lattice
import Gln.Reciprocity.FontaineMazur.Cover.FarFibre.Rank
import Gln.Reciprocity.FontaineMazur.Cover.WeakCurve.Operations
import Gln.Reciprocity.FontaineMazur.Cover.Divisor.Basic

noncomputable section

open Set Filter Topology MetricLattice

namespace FontaineMazurTheory.Cover

open Bundle

variable {K : Type} [Group K] [SheetGroup K] {Λ : DepthSpace} {P : PrimeDepths Λ} {law : FrobeniusLaw K}
  {E W T : Bundle Λ} {X : Scales ℕ} [X.IsFar] {V : Places P law} {d η η' : ℝ}
  {S : (Pt K → ℝ) → E.Sub} {t : Tensor E W T} {c c' : ℝ → ℝ} {D : Pt K → ℝ} {U U' : T.Sub} {Y Y' : (X.farBundle W).Lat}
  {a ε : ℝ} {δ : X.farDepths Λ}

namespace Defect

theorem thin_neBot : (thin K).NeBot := ⟨fun e => by
  obtain ⟨r, pos, h⟩ := eventually_thin.1 (eventually_false_iff_eq_bot.2 e)
  have b : IsBump fun x : Pt K => max (r - dist x 1) 0 := ⟨fun _ => le_max_right .., by fun_prop,
    .intro (isCompact_closedBall 1 r) fun x hx => max_eq_right (by simp at hx; linarith)⟩
  exact (h _ b (b.deg_pos (x := 1) (by simpa)) fun x hx => by simpa using hx).exists.choose_spec⟩

theorem eventually_bump (pos : 0 < ε) : ∀ᶠ ψ in thin K, IsBump ψ ∧ 0 < deg ψ ∧ deg ψ < ε :=
  eventually_thin.2 ⟨1, one_pos, fun χ b p _ => by
    filter_upwards [Ioo_mem_nhdsGT (div_pos pos p)] with t ht
    rw [deg_smul]
    exact ⟨b.smul ht.1.le, mul_pos ht.1 p, (lt_div_iff₀ p).1 ht.2⟩⟩

theorem unit_le_iff {z x : ℝ} (hd : 0 < d) (hz : 0 < z) : d / z * x ≤ a ↔ x ≤ a * (z / d) := by
  rw [← inv_div, inv_mul_le_iff₀' (div_pos hz hd)]

theorem le_unit_iff {z x : ℝ} (hd : 0 < d) (hz : 0 < z) : a ≤ d / z * x ↔ a * (z / d) ≤ x := by
  rw [← inv_div, le_inv_mul_iff₀' (div_pos hz hd)]

end Defect

open Defect

attribute [local instance] thin_neBot

namespace IsWeakCurve

variable (h : IsWeakCurve V d S) (t)
include h

theorem eventually_fibreLength_nonneg : ∀ᶠ ψ in thin K, ∀ U Y, 0 ≤ X.fibreLength d S t U Y ψ :=
  (eventually_bump one_pos).mono fun _ b _ _ => mul_nonneg (div_pos h.pos b.2.1).le (mapLength_nonneg ..)

theorem eventually_fibreLength_le_add :
    ∀ᶠ ψ in thin K, ∀ U Y Y', X.fibreLength d S t U Y' ψ ≤ X.fibreLength d S t U Y ψ + relVal Y Y' := by
  filter_upwards [eventually_bump one_pos, h.eventually_val_farSections X] with ψ b e U Y Y'
  have := mapLength_le_add_relVal (X.farTensor t) (X.old U) (X.farBundle T).o (X.farSections S ψ) Y Y'
  rw [e, X.dim_farBundle, h.dim_eq] at this
  rw [← sub_le_iff_le_add', Scales.fibreLength, Scales.fibreLength, ← mul_sub, unit_le_iff h.pos b.2.1]
  linarith

theorem farLength_le_iff :
    X.farLength d S t U Y ≤ a ↔ ∀ ε > 0, ∀ᶠ ψ in thin K, X.fibreLength d S t U Y ψ ≤ a + ε := by
  rw [Scales.farLength, limsup_le_iff' (isCoboundedUnder_le_of_eventually_le _
    ((h.eventually_fibreLength_nonneg t).mono fun _ h => h U Y)) (isBoundedUnder_of_eventually_le
      (a := relVal (X.farBundle W).o Y) ((h.eventually_fibreLength_le_add t (X := X)).mono fun ψ le => ?_))]
  · exact ⟨fun h ε pos => h _ (by linarith), fun h b lt => by simpa using h (b - a) (by linarith)⟩
  · refine (le U (X.farBundle W).o Y).trans ?_
    simp [Scales.fibreLength, mapLength_eq_zero_iff.2 (mapsInto_of_lat_le le_rfl _ _)]

theorem eventually_fibreLength_le (U Y) (pos : 0 < ε) :
    ∀ᶠ ψ in thin K, X.fibreLength d S t U Y ψ ≤ X.farLength d S t U Y + ε := (h.farLength_le_iff t).1 le_rfl ε pos

theorem le_farLength (le : ∀ ε > 0, ∀ᶠ ψ in thin K, a ≤ X.fibreLength d S t U Y ψ + ε) : a ≤ X.farLength d S t U Y :=
  le_of_forall_pos_le_add fun ε pos => by
    obtain ⟨ψ, h₁, h₂⟩ := ((le _ (half_pos pos)).and (h.eventually_fibreLength_le t U Y (half_pos pos))).exists
    linarith

theorem farLength_nonneg (U Y) : 0 ≤ X.farLength d S t U Y :=
  h.le_farLength t fun _ pos => (h.eventually_fibreLength_nonneg t).mono fun _ h => add_nonneg (h U Y) pos.le

theorem farLength_le_add (U Y Y') : X.farLength d S t U Y' ≤ X.farLength d S t U Y + relVal Y Y' :=
  (h.farLength_le_iff t).2 fun ε pos => by
    filter_upwards [h.eventually_fibreLength_le t U Y pos, h.eventually_fibreLength_le_add t (X := X)] with ψ h₁ h₂
    linarith [h₂ U Y Y']

theorem farLength_mono (le : U' ≤ U) (Y) : X.farLength d S t U' Y ≤ X.farLength d S t U Y :=
  (h.farLength_le_iff t).2 fun ε pos => by
    filter_upwards [h.eventually_fibreLength_le t U Y pos, eventually_bump one_pos] with ψ h₁ b
    exact (mul_le_mul_of_nonneg_left (mapLength_mono (OrderHomClass.mono _ le) le_rfl le_rfl le_rfl)
      (div_pos h.pos b.2.1).le).trans h₁

theorem farLength_red_le (hδ : 0 ≤ δ) (U) (Z : (X.farBundle W).Sub) :
    X.farLength d S t U (Z.red δ) ≤ size δ * X.farRank d S t U Z :=
  (h.farLength_le_iff t).2 fun ε pos => by
    obtain ⟨ε', pos', lt⟩ := exists_pos_mul_lt pos (size δ)
    filter_upwards [(h.farRank_le_iff t (U := U) (Y := Z)).1 le_rfl ε' pos', eventually_bump one_pos] with ψ h₁ b
    rw [Scales.fibreLength, unit_le_iff h.pos b.2.1, mapLength_red _ hδ]
    refine (lengthMod_le hδ ..).trans ((mul_le_mul_of_nonneg_left h₁ (size_nonneg hδ)).trans ?_)
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (by linarith) (div_pos b.2.1 h.pos).le

theorem farLength_submodular (U U') (hY : Y ≤ (X.farBundle W).o) (hY' : Y' ≤ (X.farBundle W).o) :
    ((∀ ε > 0, ∀ᶠ ψ in thin K, a ≤ X.fibreLength d S t (U ⊓ U') (Y ⊓ Y') ψ + ε) →
      X.farLength d S t (U ⊔ U') (Y ⊔ Y') ≤ X.farLength d S t U Y + X.farLength d S t U' Y' - a) ∧
    ((∀ ε > 0, ∀ᶠ ψ in thin K, a ≤ X.fibreLength d S t (U ⊔ U') (Y ⊔ Y') ψ + ε) →
      X.farLength d S t (U ⊓ U') (Y ⊓ Y') ≤ X.farLength d S t U Y + X.farLength d S t U' Y' - a) := by
  obtain ⟨δ, b, b', -⟩ := Lat.exists_boundedBy₄ Y Y' Y Y
  constructor <;> refine fun le => (h.farLength_le_iff t).2 fun ε pos => ?_
  all_goals
    have pos : 0 < ε / 3 := by positivity
    filter_upwards [le _ pos, h.eventually_fibreLength_le t U Y pos, h.eventually_fibreLength_le t U' Y' pos,
      eventually_bump one_pos] with ψ h₀ h₁ h₂ hψ
    have := mul_le_mul_of_nonneg_left (mapLength_sup_add_inf_le (X.farTensor t) ((X.farLimit T).red_eq_red_const_sup U U' b.nonneg)
      (X.farSections S ψ) ⟨b.ge, hY⟩ ⟨b'.ge, hY'⟩) (div_pos h.pos hψ.2.1).le
    simp only [Scales.fibreLength, SupHomClass.map_sup, InfHomClass.map_inf, Scales.old] at h₀ h₁ h₂ ⊢
    linarith

theorem farLength_sup_le (U U') (hY : Y ≤ (X.farBundle W).o) (hY' : Y' ≤ (X.farBundle W).o) :
    X.farLength d S t (U ⊔ U') (Y ⊔ Y') ≤ X.farLength d S t U Y + X.farLength d S t U' Y' :=
  ((h.farLength_submodular t U U' hY hY').1 fun _ pos =>
    (h.eventually_fibreLength_nonneg t).mono fun _ h => add_nonneg (h _ _) pos.le).trans (sub_zero _).le

theorem farLength_inf_le (U U') (hY : Y ≤ (X.farBundle W).o) (hY' : Y' ≤ (X.farBundle W).o) :
    X.farLength d S t (U ⊓ U') (Y ⊓ Y') ≤ X.farLength d S t U Y + X.farLength d S t U' Y' :=
  ((h.farLength_submodular t U U' hY hY').2 fun _ pos =>
    (h.eventually_fibreLength_nonneg t).mono fun _ h => add_nonneg (h _ _) pos.le).trans (sub_zero _).le

variable [IsSpace W] [law.Along X] (X)

theorem farLength_sections_le (hD : IsDivisor D) :
    X.farLength d S t (t.left (S D)) (-X.farDepth V D +ᵥ (X.farBundle W).o) ≤ 0 :=
  (h.farLength_le_iff t).2 fun ε pos => by
    filter_upwards [h.eventually_lengthMod_le X hD pos, eventually_bump one_pos] with ψ h₁ b
    rwa [Scales.fibreLength, unit_le_iff h.pos b.2.1, Tensor.lat_vadd, Tensor.lat_o, mapLength_o (X.farDepth_nonneg V hD),
      X.farSubspace_left, Tensor.lengthMod_left, IsSpace.dim_eq, one_mul, zero_add]

end IsWeakCurve

namespace HasJets

variable (h : HasJets V d S c)
include h

theorem isDivisor : IsDivisor (base c : Pt K → ℝ) := isDivisor_base h.nonneg h.integrable

theorem val_eq (hD : IsDivisor D) (le : D ≤ base c) : d * val (S D) = d - deg D :=
  h.curve.val_of_admissible hD (.of_le_base le h.integrable h.lt)

theorem val_base : d * val (S (base c)) = d - Weil.deg c := by rw [h.val_eq h.isDivisor le_rfl, deg_base]

theorem left_le (t : Tensor E W T) (hD : IsDivisor D) (le : D ≤ base c) : t.left (S (base c)) ≤ t.left (S D) :=
  OrderHomClass.mono _ (h.curve.anti hD h.isDivisor le)

variable [law.Along X] (X)

omit [X.IsFar] in
theorem depth_nonneg : 0 ≤ X.farDepth V (base c) := X.farDepth_nonneg V h.isDivisor

omit [X.IsFar] in
theorem size_depth : size (X.farDepth V (base c)) = Weil.deg c := by rw [X.size_farDepth V h.isDivisor.2, deg_base]

theorem twist_le (W : Bundle Λ) (hD : IsDivisor D) (le : D ≤ base c) :
    -X.farDepth V (base c) +ᵥ (X.farBundle W).o ≤ -X.farDepth V D +ᵥ (X.farBundle W).o :=
  Lat.vadd_le_vadd (neg_le_neg (X.farDepth_mono V hD.2 h.isDivisor.2 le)) le_rfl

variable [IsSpace W] {X}

theorem eventually_le_fibreLength (ge : t.left (S (base c)) ≤ U) (hY : -X.farDepth V (base c) +ᵥ (X.farBundle W).o ≤ Y) :
    ∀ ε > 0, ∀ᶠ ψ in thin K, -(d * (1 - val U) + val Y) ≤ X.fibreLength d S t U Y ψ + ε := fun ε pos => by
  filter_upwards [(h.curve.tensorLeft t).eventually_le_lengthMod X h.isDivisor (by simpa using h.lt) pos,
    h.curve.eventually_fibreLength_le_add t (X := X), eventually_bump one_pos] with ψ h₁ h₂ b
  have h₁ := (le_unit_iff h.curve.pos b.2.1).2 (h₁ U)
  have h₂ := h₂ U Y (-X.farDepth V (base c) +ᵥ (X.farBundle W).o)
  rw [h.curve.farSections_left X t b.1.isDivisor, relVal_of_ge ge, t.val_left, IsSpace.dim_eq] at h₁
  rw [Scales.fibreLength, Tensor.lat_vadd, Tensor.lat_o, mapLength_o (h.depth_nonneg X), relVal_of_ge hY, Lat.val_vadd,
    size_neg, h.size_depth X, IsSpace.dim_eq, val_o] at h₂
  linarith [h.val_base]

theorem le_farLength (ge : t.left (S (base c)) ≤ U) (hY : -X.farDepth V (base c) +ᵥ (X.farBundle W).o ≤ Y) :
    -(d * (1 - val U) + val Y) ≤ X.farLength d S t U Y := h.curve.le_farLength t (h.eventually_le_fibreLength ge hY)

end HasJets

end FontaineMazurTheory.Cover
