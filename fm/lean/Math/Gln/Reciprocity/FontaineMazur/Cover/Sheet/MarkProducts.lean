import Gln.Reciprocity.FontaineMazur.Cover.Sheet.DiagonalLattices
import Gln.Reciprocity.FontaineMazur.Cover.Sheet.RelativePosition
import Gln.Reciprocity.FontaineMazur.Cover.Sheet.SpanningReductions
import Gln.Reciprocity.FontaineMazur.Cover.Sheet.Window

noncomputable section

open MeasureTheory Real Set Filter Topology MetricLattice

namespace FontaineMazurTheory.Cover.Sheet

open Bundle

variable {K : Type} [Group K] [SheetGroup K] {Λ : DepthSpace} {P : PrimeDepths Λ} {law : FrobeniusLaw K}
  {V : Places P law} {E W T : Bundle Λ}

variable {r ra rb ε : ℝ} {Na : Net K ra} {Nb : Net K rb}

theorem abs_sum_val_sub_one_le {N : Net K r} {m : K → W.Sub} (g : IsGrading N ε m) : |∑ κ ∈ N.points, val (m κ) - 1| ≤ ε := by
  have one : ∑ κ ∈ N.points, N.weight κ = 1 := by simpa using N.sum_weight_mul fun _ => 1
  rw [← one, ← Finset.sum_sub_distrib]
  exact (Finset.abs_sum_le_sum_abs ..).trans g.sum_le

theorem spansMod_of_degGE [IsSpace W] {h : ℝ} {N : Net K r} {m : K → W.Sub} (g : IsGrading N ε m)
    (low : ∀ κ ∈ N.points, (m κ).DegGE (-h)) {δ : Λ} (hδ : 0 ≤ δ) :
    SpansMod δ N.points m (ε * size δ + N.points.card * h) := fun Y ge le => by
  have h₁ := relVal_red_finsetSup_le (h := fun _ => h) hδ low ge
  rw [Finset.sum_congr rfl fun κ hκ => by rw [relVal_eq_zero_iff.2 (le κ hκ), zero_add]] at h₁
  have h₂ := relVal_triangle W.o ((N.points.sup m).red δ) Y
  rw [relVal_of_ge (Sub.red_le_o hδ _), Sub.val_red hδ, IsSpace.dim_eq, val_o] at h₂
  simp only [Finset.sum_const, nsmul_eq_mul] at h₁
  nlinarith [g.span, size_nonneg hδ]

theorem cut_floor (U : W.Sub) (δ Δ : Λ) : U.cut (δ +ᵥ (-Δ +ᵥ W.o)) (-Δ +ᵥ W.o) = (δ + -Δ) +ᵥ U.red δ := by
  simp only [Sub.red, Sub.vadd_cut, vadd_vadd, add_neg_cancel_comm]

theorem relVal_cut_red_le {δ Δ : Λ} (le : δ ≤ Δ) (U Y : W.Sub) :
    relVal (U.cut (δ +ᵥ (-Δ +ᵥ W.o)) (-Δ +ᵥ W.o)) (Y.red Δ) ≤ lengthMod δ U Y := by
  have : Y.cut (δ +ᵥ (-Δ +ᵥ W.o)) (-Δ +ᵥ W.o) ≤ Y.red Δ :=
    Sub.cut_mono le_rfl ((Lat.vadd_le_vadd le le_rfl).trans (vadd_neg_vadd ..).le) le_rfl
  exact (relVal_mono le_rfl this).trans (by rw [cut_floor, cut_floor, Lat.relVal_vadd]; rfl)

namespace Window

variable (w : Window) (q : ℕ)

def room (j : ℕ × K × K) : Pt K → ℝ := base (w.order • w.block q j.1)

theorem isDivisor_smul_block {s : ℝ} (hs : 0 ≤ s) (m : ℕ) : IsDivisor (base (s • w.block q m) : Pt K → ℝ) :=
  (w.isDivisor_block q m).base.smul hs

theorem deg_smul_block (s : ℝ) (m : ℕ) : deg (base (s • w.block q m) : Pt K → ℝ) = s * (w.width / q) := by
  rw [base_smul, deg_smul, deg_base, deg_block]

theorem isDivisor_room (j : ℕ × K × K) : IsDivisor (w.room q j) := w.isDivisor_smul_block q w.order_pos.le _

def part (Θ : Set K) (j : ℕ × K × K) : Pt K → ℝ := {y : Pt K | j.2.1⁻¹ * (y.sheet⁻¹ * j.2.2) ∈ Θ}.indicator (w.room q j)

theorem measurable_position (κ β : K) : Measurable fun y : Pt K => κ⁻¹ * (y.sheet⁻¹ * β) :=
  Continuous.measurable (by fun_prop)

variable {Θ : Set K}

theorem isDivisor_part (hΘ : MeasurableSet Θ) (j : ℕ × K × K) : IsDivisor (w.part q Θ j) :=
  (w.isDivisor_room q j).indicator (measurable_position _ _ hΘ)

theorem part_le (Θ : Set K) : w.part q Θ ≤ w.room q := fun j => indicator_le_self' fun y _ => (w.isDivisor_room q j).1 y

theorem part_eq (Θ : Set K) (j : ℕ × K × K) : w.part q Θ j =
    fun y => (w.order • w.block q j.1) y.u * {s | j.2.1⁻¹ * (s⁻¹ * j.2.2) ∈ Θ}.indicator 1 y.sheet := by
  ext y
  by_cases h : j.2.1⁻¹ * (y.sheet⁻¹ * j.2.2) ∈ Θ <;> simp [part, room, h]

theorem deg_part (hΘ : MeasurableSet Θ) (j : ℕ × K × K) : deg (w.part q Θ j) = volume.real Θ * deg (w.room q j) := by
  rw [part_eq, deg, Pt.integral_mul, room, deg_base, mul_comm, ← integral_indicator_one hΘ,
    ← integral_mul_left_eq_self (Θ.indicator 1) j.2.1⁻¹,
    ← integral_mul_right_eq_self (fun s => Θ.indicator 1 (j.2.1⁻¹ * s)) j.2.2,
    ← integral_inv_eq_self fun s => Θ.indicator 1 (j.2.1⁻¹ * (s * j.2.2))]
  rfl

def windowRemainderAbove (D : Pt K → ℝ) (i : ℕ × K) : Pt K → ℝ := base ((w.order - D ⟨w.point q i.1, i.2⟩) • w.block q i.1)

def aboveFar (D : Pt K → ℝ) (κ : K) : Pt K → ℝ := base w.cap - right ⟨0, κ⟩ D

def aboveFarOn (D : Pt K → ℝ) (j : ℕ × K × K) (y : Pt K) : ℝ := w.block q j.1 y.u * w.aboveFar D j.2.1 y

variable {w} {D : Pt K → ℝ} (hD : w.Holds D)
include hD

theorem Holds.isDivisor_windowRemainderAbove (i : ℕ × K) : IsDivisor (w.windowRemainderAbove q D i) :=
  w.isDivisor_smul_block q (sub_nonneg.2 (hD.le _)) _

theorem Holds.windowRemainderAbove_le (j : ℕ × K × K) : w.windowRemainderAbove q D (j.1, j.2.2) ≤ w.room q j := fun _ =>
  mul_le_mul_of_nonneg_right (sub_le_self _ (hD.nonneg _)) (w.block_nonneg ..)

theorem Holds.isDivisor_aboveFar (κ : K) : IsDivisor (w.aboveFar D κ) :=
  w.isDivisor_cap.base.sub (hD.right κ).isDivisor (hD.right κ).le_cap

theorem Holds.aboveFar_le (κ : K) : w.aboveFar D κ ≤ base w.cap := sub_le_self _ (hD.right κ).nonneg

theorem Holds.deg_aboveFar (κ : K) : deg (w.aboveFar D κ) = w.order * w.width - deg D := by
  simp [aboveFar, w.isDivisor_cap.base.deg_sub (hD.right κ).isDivisor]

theorem Holds.aboveFarOn_le (j : ℕ × K × K) : w.aboveFarOn q D j ≤ w.aboveFar D j.2.1 := fun y =>
  mul_le_of_le_one_left ((hD.isDivisor_aboveFar _).1 y) (w.block_le_one ..)

theorem Holds.isDivisor_aboveFarOn (j : ℕ × K × K) : IsDivisor (w.aboveFarOn q D j) :=
  (hD.isDivisor_aboveFar j.2.1).of_le ((w.isDivisor_block q j.1).base.2.1.mul (hD.isDivisor_aboveFar _).2.1)
    (fun y => mul_nonneg (w.block_nonneg _ _ _) ((hD.isDivisor_aboveFar _).1 y)) (hD.aboveFarOn_le q j)

theorem Holds.aboveFarOn_le_room : w.aboveFarOn q D ≤ w.room q := fun j y =>
  (mul_comm ..).trans_le (mul_le_mul_of_nonneg_right ((hD.aboveFar_le _ y).trans (w.cap_le _)) (w.block_nonneg _ _ _))

theorem Holds.sum_deg_aboveFarOn (hq : 0 < q) :
    ∑ m ∈ Finset.range q, deg (w.aboveFarOn q D (m, 1, 1)) = w.order * w.width - deg D := by
  rw [← deg_sum fun m _ => (hD.isDivisor_aboveFarOn q _).2, ← hD.deg_aboveFar 1]
  congr 1; ext y
  simp only [Finset.sum_apply, aboveFarOn, mul_comm (w.block _ _ _)]
  by_cases zero : w.cap y.u = 0
  · simp [le_antisymm ((hD.aboveFar_le 1 y).trans zero.le) ((hD.isDivisor_aboveFar 1).1 y)]
  · obtain ⟨m, lt, ne⟩ := w.exists_block hq zero
    simp [w.sum_mul_block _ _ ne, lt]

omit hD in
theorem deg_aboveFarOn (j : ℕ × K × K) : deg (w.aboveFarOn q D j) = deg (w.aboveFarOn q D (j.1, 1, 1)) := by
  have : w.aboveFarOn q D j = right ⟨0, j.2.1⟩ (w.aboveFarOn q D (j.1, 1, 1)) := by
    ext y; simp [aboveFarOn, aboveFar, show (⟨0, 1⟩ : Pt K) = 1 from rfl]
  simp [this]

end Window

variable {X : Scales ℕ} [law.Along X] {Wa Wb W' : Bundle (X.farDepths Λ)} [IsSpace Wa] [IsSpace Wb]
  (t : Tensor Wa Wb W') {w : Window} {q : ℕ} {a : K → Wa.Sub} {b : ℕ → K → Wb.Sub}

variable (a b) in
def cell (j : ℕ × K × K) : W'.Sub := t.left (a j.2.1) ⊓ t.right (b j.1 j.2.2)

variable (Na Nb ε w q a b) in
structure AreCells : Prop where
  pos : 0 < q
  small : ε ≤ 1
  left : IsGrading Na ε a
  right : ∀ m, IsGrading Nb ε (b m)
  low : ∃ h, (∀ κ ∈ Na.points, (a κ).DegGE (-h)) ∧ Na.points.card * h ≤ ε * (w.order * (w.width / q))
  neutral : ∀ m β, (b m β).DegGE 0

local notation "𝐬" => SProd.sprod (Finset.range q) (SProd.sprod (Net.points Na) (Net.points Nb))
local notation "𝐁" => -Scales.farDepth X V (base (Window.cap w)) +ᵥ Bundle.o W'
local notation "𝐧" => (Window.order w * Window.width w)

namespace AreCells

variable (h : AreCells ε Na Nb w q a b)
include h

omit [IsSpace Wa] [IsSpace Wb] in
theorem nonneg : 0 ≤ ε := (abs_nonneg _).trans (abs_sum_val_sub_one_le h.left)

omit [IsSpace Wa] [IsSpace Wb] in
theorem count : q * (w.order * (w.width / q)) = 𝐧 := by have := h.pos; field_simp

theorem abs_mass_sub_le {F : ℕ × K × K → Pt K → ℝ} {f : ℕ → ℝ} (eq : ∀ j, deg (F j) = f j.1) (hf : ∀ m, 0 ≤ f m) :
    |diagMass 𝐬 (cell t a b) F - ∑ m ∈ Finset.range q, f m| ≤ 3 * ε * ∑ m ∈ Finset.range q, f m := by
  simp only [diagMass, Finset.sum_product, cell, t.val_inf, eq, ← Finset.sum_mul, ← Finset.mul_sum]
  rw [← Finset.sum_sub_distrib, Finset.mul_sum]
  refine (Finset.abs_sum_le_sum_abs ..).trans (Finset.sum_le_sum fun m _ => ?_)
  rw [← sub_one_mul, abs_mul, abs_of_nonneg (hf m)]
  have h₁ := abs_le.1 (abs_sum_val_sub_one_le h.left)
  have h₂ := abs_le.1 (abs_sum_val_sub_one_le (h.right m))
  exact mul_le_mul_of_nonneg_right (abs_le.2 ⟨by nlinarith [h.small], by nlinarith [h.small]⟩) (hf m)

theorem abs_mass_room : |diagMass 𝐬 (cell t a b) (w.room q) - 𝐧| ≤ 3 * ε * 𝐧 := by
  simpa [h.count] using h.abs_mass_sub_le t (F := w.room q) (f := fun _ => w.order * (w.width / q))
    (fun j => w.deg_smul_block ..) fun _ => mul_nonneg w.order_pos.le (w.mesh_nonneg q)

theorem mass_room_le : diagMass 𝐬 (cell t a b) (w.room q) ≤ 4 * 𝐧 := by
  nlinarith [(abs_le.1 (h.abs_mass_room t)).2, h.small, mul_pos w.order_pos w.width_pos]

omit h in
include t in
theorem val_floor : val 𝐁 = -𝐧 := by
  simp [t.dim_eq, IsSpace.dim_eq, X.size_farDepth V w.isDivisor_cap.base.2]

variable (V) in
theorem isFrame : IsFrame V 𝐁 𝐬 (cell t a b) (w.room q) (6 * ε * 𝐧) := by
  refine ⟨w.isDivisor_room q, ?_⟩
  set Y := diag V 𝐁 𝐬 (cell t a b) (w.room q)
  have div := w.isDivisor_smul_block (K := K) q w.order_pos.le
  have one : ∀ m < q, relVal (X.farDepth V (base (w.order • w.block q m)) +ᵥ 𝐁) Y ≤ 3 * ε * (w.order * (w.width / q)) := by
    intro m lt
    obtain ⟨k, low, le⟩ := h.low
    have hδ := X.farDepth_nonneg V (div m)
    have span := (spansMod_of_degGE h.left low hδ).tensor t
      (spansMod_of_degGE (h := 0) (h.right m) (fun β _ => by simpa using h.neutral m β) hδ) hδ
    rw [X.size_farDepth V (div m).2, w.deg_smul_block] at span
    rw [vadd_vadd, ← Lat.relVal_vadd (-(X.farDepth V (base (w.order • w.block q m)) + -X.farDepth V (base w.cap))),
      neg_vadd_vadd]
    refine (span _ ?_ fun i hi => ?_).trans (by linarith)
    · rw [Lat.le_neg_vadd_iff, vadd_vadd, add_neg_cancel_comm]; exact le_diag
    · rw [Lat.le_neg_vadd_iff, ← cut_floor]
      exact cut_le_diag (e := cell t a b) (F := w.room q) (j := (m, i)) (Finset.mem_product.2 ⟨Finset.mem_range.2 lt, hi⟩)
  have all : ∀ k ≤ q, relVal (X.farDepth V (∑ m ∈ Finset.range k, base (w.order • w.block q m)) +ᵥ 𝐁) Y ≤
      k * (3 * ε * (w.order * (w.width / q))) := by
    intro k le
    induction k with
    | zero => simpa using relVal_nonpos_iff.2 le_diag
    | succ k ih =>
      have sum := IsDivisor.sum (s := Finset.range k) fun m _ => div m
      have eq : ∑ m ∈ Finset.range (k + 1), (base (w.order • w.block q m) : Pt K → ℝ) =
          (∑ m ∈ Finset.range k, base (w.order • w.block q m)) ⊔ base (w.order • w.block q k) := by
        ext y
        rw [Finset.sum_range_succ]
        by_cases zero : w.block q k y.u = 0
        · simpa [zero] using sum.1 y
        · simpa [w.sum_mul_block _ _ zero] using (div k).1 y
      rw [eq, X.farDepth_sup V sum.2 (div k).2, Lat.sup_vadd]
      exact (relVal_sup_le_add ..).trans (by push_cast; linarith [ih (by omega), one k le])
  have := all q le_rfl
  rw [← base_sum, ← w.cap_eq_sum h.pos, vadd_neg_vadd, mul_left_comm, h.count] at this
  rw [val_floor t]
  linarith [val_sub_val W'.o Y, relVal_nonneg Y W'.o, W'.val_o, (abs_le.1 (h.abs_mass_room t)).2]

variable {D : Pt K → ℝ}

theorem dist_markedSections_diagonal_le (hD : w.Holds D) :
    dist (diag V 𝐁 (Finset.range q ×ˢ Nb.points) (fun i => t.right (b i.1 i.2)) (w.windowRemainderAbove q D))
      (diag V 𝐁 𝐬 (cell t a b) fun j => w.windowRemainderAbove q D (j.1, j.2.2)) ≤ 50 * ε * 𝐧 := by
  have div := hD.isDivisor_windowRemainderAbove q
  refine ((h.isFrame V t).dist_le (fun _ => div _) (hD.windowRemainderAbove_le q) _).trans ?_
  rw [relVal_eq_zero_iff.2 (diag_le_diag (e := cell t a b) (e' := fun i => t.right (b i.1 i.2))
    (F := fun j => w.windowRemainderAbove q D (j.1, j.2.2)) (fun _ => div _) div fun j hj =>
    ⟨(j.1, j.2.2), by simp_all, inf_le_right, le_rfl⟩)]
  have up := val_diag_le (V := V) (B := 𝐁) (s := Finset.range q ×ˢ Nb.points) (e := fun i => t.right (b i.1 i.2)) div
  set M := diagMass (Finset.range q ×ˢ Nb.points) (fun i => t.right (b i.1 i.2)) (w.windowRemainderAbove q D) with hM
  have eq : diagMass 𝐬 (cell t a b) (fun j => w.windowRemainderAbove q D (j.1, j.2.2)) = (∑ κ ∈ Na.points, val (a κ)) * M := by
    simp only [hM, diagMass, Finset.sum_product, cell, t.val_inf, t.val_right, IsSpace.dim_eq, one_mul, mul_assoc,
      ← Finset.mul_sum, ← Finset.sum_mul]
  have le : M ≤ ∑ _m ∈ Finset.range q, 2 * (w.order * (w.width / q)) := by
    simp only [hM, diagMass, Finset.sum_product, t.val_right, IsSpace.dim_eq, one_mul]
    refine Finset.sum_le_sum fun m _ => le_trans ?_ (mul_le_mul_of_nonneg_right (a := w.order * (w.width / q))
      (b := ∑ β ∈ Nb.points, val (b m β)) (by linarith [(abs_le.1 (abs_sum_val_sub_one_le (h.right m))).2, h.small])
      (mul_nonneg w.order_pos.le (w.mesh_nonneg q)))
    rw [Finset.sum_mul]
    exact Finset.sum_le_sum fun β _ => mul_le_mul_of_nonneg_left
      (((div _).deg_mono (w.isDivisor_room q (m, β, β)) (hD.windowRemainderAbove_le q (m, β, β))).trans (w.deg_smul_block ..).le)
      (CompleteMetricLattice.val_nonneg _)
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_left_comm, h.count] at le
  rw [eq]
  nlinarith [(abs_le.1 (abs_sum_val_sub_one_le h.left)).1, show 0 ≤ M from diagMass_nonneg div, h.nonneg]

theorem val_far_le (hD : w.Holds D) :
    val (diag V 𝐁 Na.points (fun κ => t.left (a κ)) (w.aboveFar D)) ≤ ε * 𝐧 - deg D := by
  refine (val_diag_le hD.isDivisor_aboveFar).trans ?_
  have := (hD.isDivisor_aboveFar 1).deg_nonneg
  simp only [val_floor t, diagMass, hD.deg_aboveFar, t.val_left, IsSpace.dim_eq, mul_one, ← Finset.sum_mul] at this ⊢
  nlinarith [(abs_le.1 (abs_sum_val_sub_one_le h.left)).2, h.nonneg, hD.isDivisor.deg_nonneg]

theorem dist_far_le (hD : w.Holds D) : dist (diag V 𝐁 Na.points (fun κ => t.left (a κ)) (w.aboveFar D))
    (diag V 𝐁 𝐬 (cell t a b) (w.aboveFarOn q D)) ≤ 50 * ε * 𝐧 := by
  have div := hD.isDivisor_aboveFarOn q
  refine ((h.isFrame V t).dist_le div (hD.aboveFarOn_le_room q) _).trans ?_
  rw [relVal_eq_zero_iff.2 (diag_le_diag (e := cell t a b) (e' := fun κ => t.left (a κ)) div hD.isDivisor_aboveFar fun j hj =>
    ⟨j.2.1, by simp_all, inf_le_left, hD.aboveFarOn_le q j⟩), val_floor t]
  have mass := h.abs_mass_sub_le t (f := fun m => deg (w.aboveFarOn q D (m, 1, 1))) (Window.deg_aboveFarOn q)
    fun _ => (div _).deg_nonneg
  rw [hD.sum_deg_aboveFarOn q h.pos] at mass
  nlinarith [(abs_le.1 mass).1, h.val_far_le (V := V) t hD, h.nonneg, hD.isDivisor.deg_nonneg,
    mul_pos w.order_pos w.width_pos]

theorem dist_relative_le {C : Net K r} {b' : K → Wb.Sub} (far : IsGrading Nb ε b') (le : ra ≤ rb) (pos : 0 < rb)
    (edge : volume.real (C.edge (100 * rb)) ≤ ε)
    (cong : ∀ m, ∀ β ∈ Nb.points, ∀ Ω : Set K, MeasurableSet Ω → ∀ Y,
      (∀ s ∈ Ω, ∀ κ' ∈ Nb.points, dist (s * κ') β ≤ 8 * rb → b' κ' ≤ Y) →
      lengthMod (X.farDepth V fun y => (w.order • w.block q m) y.u * Ω.indicator 1 y.sheet) (b m β) Y ≤
        ε / Nb.points.card * (w.order * (w.width / q))) (γ : K) :
    dist ((relative t C Na Nb a b' γ).red (X.farDepth V (base w.cap)))
      (diag V 𝐁 𝐬 (cell t a b) (w.part q (C.cell γ))) ≤ 50 * ε * 𝐧 := by
  classical
  have mC : MeasurableSet (C.cell γ) := C.measurable_round (measurableSet_singleton γ)
  have mE := C.measurableSet_edge (100 * rb)
  have cap := w.isDivisor_cap.base (K := K)
  refine ((h.isFrame V t).dist_le (w.isDivisor_part q mC) (w.part_le q _) _).trans ?_
  have h₁ := relVal_diag_le (V := V) (B := 𝐁) (s := 𝐬) (e := cell t a b) (w.isDivisor_part q mC)
    (w.isDivisor_part q (mC.diff mE)) (w.isDivisor_part q mE) fun j _ y => by
      have := (w.isDivisor_room q j).1 y
      simp only [Window.part, Pi.add_apply, indicator_apply, mem_setOf_eq, Set.mem_diff, Pi.zero_apply] at this ⊢
      grind
  have h₂ : relVal (diag V 𝐁 𝐬 (cell t a b) (w.part q (C.cell γ \ C.edge (100 * rb))))
      ((relative t C Na Nb a b' γ).red (X.farDepth V (base w.cap))) ≤
      ∑ j ∈ 𝐬, val (a j.2.1) * (ε / Nb.points.card * (w.order * (w.width / q))) := by
    refine (relVal_diag_le_sum (Sub.le_red ..)).trans (Finset.sum_le_sum fun j hj => ?_)
    obtain ⟨hm, hκ, hβ⟩ : j.1 < q ∧ j.2.1 ∈ Na.points ∧ j.2.2 ∈ Nb.points := by simpa using hj
    have div := w.isDivisor_part q (mC.diff mE) j
    have sub : t.left (a j.2.1) ⊓ t.right ({β ∈ Nb.points | C.round (j.2.1⁻¹ * β) = γ}.sup b') ≤ relative t C Na Nb a b' γ := by
      refine Finset.sup_induction (p := fun Z => t.left (a j.2.1) ⊓ t.right Z ≤ relative t C Na Nb a b' γ) (by simp)
        (fun Z hZ Z' hZ' => ?_) fun β hβ => Finset.le_sup_of_le (b := (j.2.1, β)) (by simpa [hκ] using hβ) le_rfl
      rw [t.left_inf_right_sup]; exact sup_le hZ hZ'
    refine (relVal_cut_red_le (X.farDepth_mono V div.2 cap.2
      ((w.part_le q _ j).trans (base_mono (w.smul_block_le_cap hm le_rfl)))) _ _).trans
      ((lengthMod_mono le_rfl le_rfl sub).trans ?_)
    rw [cell, t.lengthMod_inf_inf (X.farDepth_nonneg V div), w.part_eq]
    refine mul_le_mul_of_nonneg_left (cong _ _ hβ _ (Continuous.measurable (by fun_prop) (mC.diff mE)) _
      fun s hs κ' hκ' near => Finset.le_sup (Finset.mem_filter.2 ⟨hκ', ?_⟩)) (CompleteMetricLattice.val_nonneg _)
    by_contra ne
    refine hs.2 ⟨j.2.1⁻¹ * κ', ?_, fun e => ne (e.trans hs.1)⟩
    rw [dist_mul_left, ← dist_mul_left s, mul_inv_cancel_left, dist_comm]
    linarith
  have card : 0 < Nb.points.card := Finset.card_pos.2 ⟨_, Nb.round_mem 1⟩
  have sum : ∑ j ∈ 𝐬, val (a j.2.1) * (ε / Nb.points.card * (w.order * (w.width / q))) =
      (∑ κ ∈ Na.points, val (a κ)) * (ε * 𝐧) := by
    have := h.pos
    rw [← Finset.sum_mul]
    simp only [Finset.sum_product, Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum, Finset.card_range]
    field_simp
  have h₃ := (relVal_triangle ..).trans (add_le_add h₁ h₂)
  rw [sum, diagMass_eq_mul (w.deg_part q mE)] at h₃
  rw [diagMass_eq_mul (w.deg_part q mC), val_floor t, Sub.val_red (X.farDepth_nonneg V cap), X.size_farDepth V cap.2,
    deg_base, w.deg_cap, t.dim_eq, IsSpace.dim_eq, IsSpace.dim_eq]
  have n := (mul_pos w.order_pos w.width_pos).le
  have εn := mul_nonneg h.nonneg n
  have e₁ := mul_le_mul edge (h.mass_room_le t) (diagMass_nonneg (w.isDivisor_room q)) h.nonneg
  have e₂ := mul_le_mul_of_nonneg_right ((abs_le.1 (abs_sum_val_sub_one_le h.left)).2.trans h.small) εn
  have e₃ := mul_le_mul_of_nonneg_right (abs_le.1 (abs_val_relative_sub_le t h.left far le pos h.small edge γ)).2 n
  have e₄ := mul_le_mul_of_nonneg_left (abs_le.1 (h.abs_mass_room t)).1 (measureReal_nonneg (μ := volume) (s := C.cell γ))
  have e₅ := mul_le_mul_of_nonneg_right (measureReal_le_one (μ := volume) (s := C.cell γ)) εn
  rw [Net.weight] at e₃
  linarith

end AreCells

end FontaineMazurTheory.Cover.Sheet
