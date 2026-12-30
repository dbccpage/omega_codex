import Gln.Reciprocity.FontaineMazur.Local.Fibres.GaugeCurves

noncomputable section

open MeasureTheory Set Real Filter Topology MetricLattice

namespace FontaineMazurTheory.Local

open Cover

variable {K : Type} [Group K] [TowerGroup K]

theorem isCompact_u_mem (a b : ℝ) : IsCompact {x : Pt K | x.u ∈ Icc a b} := by
  convert ((isCompact_Icc (a := a) (b := b)).prod (isCompact_univ (X := K))).image
    (TowerGroup.isometryProd (K := K)).symm.continuous using 1
  ext x
  exact ⟨fun h => ⟨(x.u, x.sheet), ⟨h, trivial⟩, rfl⟩, by rintro ⟨y, h, rfl⟩; exact h.1⟩

theorem integral_base (N : ℝ → ℝ) : ∫ x : Pt K, base N x = Weil.deg N := by
  simpa [base, Weil.deg] using TowerGroup.integral_mul (K := K) N fun _ => 1

namespace Gauge

variable (g : Gauge K) (x y w : Pt K) {D D' : Pt K → ℝ} {A A' r a : ℝ}

@[simp] protected theorem dist_self : g.dist x x = 0 := by simp [Gauge.dist, g.len_one]

protected theorem dist_comm : g.dist x y = g.dist y x := by rw [Gauge.dist, ← g.len_inv]; simp [Gauge.dist]

protected theorem dist_triangle : g.dist x w ≤ g.dist x y + g.dist y w := by
  simpa [Gauge.dist, mul_assoc] using g.len_mul (x⁻¹ * y) (y⁻¹ * w)

theorem abs_u_sub_le : |y.u - x.u| ≤ g.dist x y := by
  simpa [Gauge.dist, neg_add_eq_sub] using g.abs_u_le (x⁻¹ * y)

protected theorem dist_nonneg : 0 ≤ g.dist x y := (abs_nonneg _).trans (g.abs_u_sub_le x y)

@[simp] protected theorem dist_mul_left : g.dist (w * x) (w * y) = g.dist x y := by simp [Gauge.dist, mul_assoc]

@[simp] protected theorem dist_mul_right : g.dist (x * w) (y * w) = g.dist x y := by
  rw [Gauge.dist, g.len_comm, Gauge.dist, g.len_comm x⁻¹]; simp [mul_assoc]

@[fun_prop] protected theorem continuous_dist {X : Type*} [TopologicalSpace X] {f f' : X → Pt K} (h : Continuous f)
    (h' : Continuous f') : Continuous fun a => g.dist (f a) (f' a) := g.continuous.comp (h.inv.mul h')

protected theorem isOpen_ball (r : ℝ) : IsOpen (g.ball x r) := isOpen_lt (by fun_prop) continuous_const

theorem volume_ball (r : ℝ) : volume (g.ball x r) = volume (g.ball 1 r) := by
  rw [← measure_preimage_mul volume x]; congr 1; ext; simp [ball, Gauge.dist]

variable {g x y}

theorem u_mem_of_dist_le (h : g.dist x y ≤ r) : y.u ∈ Icc (x.u - r) (x.u + r) := by
  have := abs_le.1 ((g.abs_u_sub_le x y).trans h)
  constructor <;> linarith

theorem frequency_le_of_dist_le₂ (h : g.dist x y ≤ r) (le : r ≤ 1) : y.freq ≤ (1 + 2 * r) * x.freq := by
  have r0 := (g.dist_nonneg x y).trans h
  have := (abs_le.1 (abs_exp_sub_one_le (x := r) (by rwa [abs_of_nonneg r0]))).2
  rw [abs_of_nonneg r0] at this
  grw [Pt.freq, (u_mem_of_dist_le h).2, exp_add, mul_comm, Pt.freq]
  gcongr; linarith

theorem le_frequency_of_dist_le (h : g.dist x y ≤ r) : (1 - r) * x.freq ≤ y.freq := by
  grw [Pt.freq, Pt.freq, ← (u_mem_of_dist_le h).1, sub_eq_neg_add x.u, exp_add, one_sub_le_exp_neg]

theorem Lipschitz.mono (h : g.Lipschitz A D) (le : A ≤ A') : g.Lipschitz A' D := fun x y =>
  (h x y).trans (mul_le_mul_of_nonneg_right le (g.dist_nonneg x y))

theorem Lipschitz.continuous (h : g.Lipschitz A D) : Continuous D := continuous_iff_continuousAt.2 fun x => by
  refine tendsto_iff_dist_tendsto_zero.2 (squeeze_zero (fun _ => dist_nonneg) (fun y => h y x) ?_)
  exact (by fun_prop : Continuous fun y => A * g.dist y x).tendsto' _ _ (by simp)

theorem Lipschitz.add (h : g.Lipschitz A D) (h' : g.Lipschitz A' D') : g.Lipschitz (A + A') (D + D') := fun x y => by
  grw [Pi.add_apply, Pi.add_apply, add_sub_add_comm, abs_add_le, h x y, h' x y, add_mul]

theorem Lipschitz.sub (h : g.Lipschitz A D) (h' : g.Lipschitz A' D') : g.Lipschitz (A + A') (D - D') := fun x y => by
  grw [Pi.sub_apply, Pi.sub_apply, sub_sub_sub_comm, abs_sub, h x y, h' x y, add_mul]

theorem Lipschitz.smul (h : g.Lipschitz A D) (ha : 0 ≤ a) : g.Lipschitz (a * A) (a • D) := fun x y => by
  simp only [Pi.smul_apply, smul_eq_mul]
  grw [← mul_sub, abs_mul, abs_of_nonneg ha, h x y, mul_assoc]

theorem Lipschitz.sup (h : g.Lipschitz A D) (h' : g.Lipschitz A D') : g.Lipschitz A (D ⊔ D') := fun x y =>
  (abs_max_sub_max_le_max ..).trans (max_le (h x y) (h' x y))

theorem Lipschitz.inf (h : g.Lipschitz A D) (h' : g.Lipschitz A D') : g.Lipschitz A (D ⊓ D') := fun x y =>
  (abs_min_sub_min_le_max ..).trans (max_le (h x y) (h' x y))

theorem lipschitz_const (a : ℝ) (h : 0 ≤ A) : g.Lipschitz A fun _ => a := fun x y => by
  simpa using mul_nonneg h (g.dist_nonneg x y)

theorem lipschitz_dist (x : Pt K) : g.Lipschitz 1 (g.dist x) := fun y w => by
  rw [abs_le]
  constructor <;> linarith [g.dist_triangle x y w, g.dist_triangle x w y, g.dist_comm y w]

theorem lipschitz_base {N : ℝ → ℝ} {A : NNReal} (h : LipschitzWith A N) : g.Lipschitz A (base N) := fun x y => by
  grw [← g.abs_u_sub_le x y, abs_sub_comm y.u]; exact h.dist_le_mul _ _

theorem isDivisor_base {N : ℝ → ℝ} (h : Weil.IsTest N) (nonneg : 0 ≤ N) : g.IsDivisor (base N) := by
  obtain ⟨A, hA⟩ := h.contDiff.lipschitzWith_of_hasCompactSupport h.hasCompactSupport (by simp)
  obtain ⟨a, b, sub⟩ := bddBelow_bddAbove_iff_subset_Icc.1
    ⟨h.hasCompactSupport.isCompact.bddBelow, h.hasCompactSupport.isCompact.bddAbove⟩
  exact ⟨fun _ => nonneg _, .intro (isCompact_u_mem a b) fun x hx =>
    image_eq_zero_of_notMem_tsupport (f := N) fun m => hx (sub m), _, lipschitz_base hA⟩

namespace IsDivisor

theorem zero : g.IsDivisor 0 := ⟨le_rfl, .zero, 0, lipschitz_const 0 le_rfl⟩

variable (h : g.IsDivisor D) (h' : g.IsDivisor D')
include h

theorem continuous : Continuous D := h.lipschitz.elim fun _ => Lipschitz.continuous

theorem integrable : Integrable D := h.continuous.integrable_of_hasCompactSupport h.hasCompactSupport

theorem smul (ha : 0 ≤ a) : g.IsDivisor (a • D) :=
  ⟨smul_nonneg ha h.nonneg, h.hasCompactSupport.smul_left (f := fun _ => a), _, h.lipschitz.choose_spec.smul ha⟩

include h'

theorem exists_lipschitz : ∃ A, g.Lipschitz A D ∧ g.Lipschitz A D' :=
  ⟨_, h.lipschitz.choose_spec.mono le_sup_left, h'.lipschitz.choose_spec.mono le_sup_right⟩

theorem add : g.IsDivisor (D + D') := ⟨add_nonneg h.nonneg h'.nonneg, h.hasCompactSupport.add h'.hasCompactSupport, _,
  h.lipschitz.choose_spec.add h'.lipschitz.choose_spec⟩

theorem sub (le : D' ≤ D) : g.IsDivisor (D - D') := ⟨sub_nonneg.2 le, h.hasCompactSupport.sub h'.hasCompactSupport, _,
  h.lipschitz.choose_spec.sub h'.lipschitz.choose_spec⟩

theorem sup : g.IsDivisor (D ⊔ D') := ⟨le_sup_of_le_left h.nonneg, h.hasCompactSupport.sup h'.hasCompactSupport,
  (h.exists_lipschitz h').imp fun _ k => k.1.sup k.2⟩

theorem inf : g.IsDivisor (D ⊓ D') := ⟨le_inf h.nonneg h'.nonneg, h.hasCompactSupport.inf h'.hasCompactSupport,
  (h.exists_lipschitz h').imp fun _ k => k.1.inf k.2⟩

omit h h' in
theorem sum {ι : Type*} {s : Finset ι} {D : ι → Pt K → ℝ} (h : ∀ i ∈ s, g.IsDivisor (D i)) :
    g.IsDivisor (∑ i ∈ s, D i) := Finset.sum_induction _ _ (fun _ _ => add) zero h

end IsDivisor

variable (g) in
def plateau (x : Pt K) (r : ℝ) (y : Pt K) : ℝ := max 0 (min 1 (2 - r⁻¹ * g.dist x y))

theorem plateau_nonneg : 0 ≤ g.plateau x r y := le_max_left ..

theorem plateau_le_one : g.plateau x r y ≤ 1 := max_le zero_le_one (min_le_left ..)

theorem plateau_eq_one (hr : 0 < r) (h : g.dist x y ≤ r) : g.plateau x r y = 1 := by
  have := (inv_mul_le_one₀ hr).2 h
  grind [plateau]

theorem dist_lt_of_plateau_ne (hr : 0 < r) (h : g.plateau x r y ≠ 0) : g.dist x y < 2 * r := by
  rw [← inv_mul_lt_iff₀' hr]; grind [plateau]

theorem lipschitz_plateau (hr : 0 < r) : g.Lipschitz r⁻¹ (g.plateau x r) :=
  have h := (inv_pos.2 hr).le
  (lipschitz_const 0 h).sup ((lipschitz_const 1 h).inf
    (((lipschitz_const 2 le_rfl).sub ((lipschitz_dist x).smul h)).mono (by simp)))

theorem isDivisor_plateau (hr : 0 < r) : g.IsDivisor (g.plateau x r) :=
  ⟨fun _ => plateau_nonneg, .intro (isCompact_u_mem _ _) fun _ h =>
    by_contra fun ne => h (u_mem_of_dist_le (dist_lt_of_plateau_ne hr ne).le), _, lipschitz_plateau hr⟩

namespace Form

variable (Q : g.Form)

protected theorem map_add (h : g.IsDivisor D) (h' : g.IsDivisor D') (x : Pt K) : Q (D + D') x = Q D x + Q D' x :=
  Q.map_add' h h' x

protected theorem map_smul (h : g.IsDivisor D) (ha : 0 ≤ a) (x : Pt K) : Q (a • D) x = a * Q D x := Q.map_smul' h ha x

@[simp] protected theorem map_zero (x : Pt K) : Q 0 x = 0 := by simpa using Q.map_smul .zero le_rfl x

variable {Q} in
theorem ConductorLE.le {γ : ℝ} (c : Q.ConductorLE γ) (h : g.IsDivisor D) (le : ∀ x, D x ≤ A) (lip : g.Lipschitz A D)
    (x : Pt K) : -(γ * A * x.freq) ≤ Q D x := by
  obtain rfl | pos := ((h.nonneg x).trans (le x) : (0 : ℝ) ≤ A).eq_or_lt
  · obtain rfl : D = 0 := le_antisymm le h.nonneg
    simp
  · replace pos : 0 < A := pos
    have k := (inv_pos.2 pos).le
    have := c (h.smul k) (fun x => (inv_mul_le_one₀ pos).2 (le x)) ((lip.smul k).mono inv_mul_le_one) x
    rw [Q.map_smul h k, le_inv_mul_iff₀ pos] at this
    linarith

end Form

end Gauge

namespace Sites.IsCurve

variable {Λ : DepthSpace} {E : Bundle Λ} {T : Sites K Λ} {g : Gauge K} {bad : Finset ℕ} {Q : g.Form} {d : ℝ}
  {S : (Pt K → ℝ) → E.Sub} {D D' : Pt K → ℝ} (h : T.IsCurve bad Q d S)
include h

theorem anti (hD : g.IsDivisor D) (hD' : g.IsDivisor D') (le : D ≤ D') : S D' ≤ S D := by
  rw [← sup_eq_right.2 le, h.map_sup hD hD']; exact inf_le_left

protected theorem map_zero : S 0 = ⊤ := by
  have := h.val_eq .zero
  simp [h.pos.le, h.pos.ne'] at this
  exact eq_of_le_of_val_le le_top (by simp [this, h.dim_eq])

theorem eq_bot (hD : g.IsDivisor D) (le : d ≤ ∫ x, D x) : S D = ⊥ := by
  have := h.val_eq hD
  simp [le, h.pos.ne'] at this
  exact CompleteMetricLattice.eq_bot_of_val_nonpos this.le

theorem relVal_le (hD : g.IsDivisor D) (hD' : g.IsDivisor D') (le : D ≤ D') :
    d * relVal (S D) (S D') ≤ (∫ x, D' x) - ∫ x, D x := by
  have := integral_mono hD.integrable hD'.integrable le
  rw [relVal_of_ge (h.anti hD hD' le), mul_sub, h.val_eq hD, h.val_eq hD']
  grind

theorem map_add (hD : g.IsDivisor D) (hD' : g.IsDivisor D') (disj : ∀ x, D' x = 0 ∨ D x = 0) :
    S (D + D') = S D ⊓ S D' := by
  rw [← h.map_sup hD hD']
  congr 1; ext x
  have a : 0 ≤ D x := hD.nonneg x
  have b : 0 ≤ D' x := hD'.nonneg x
  obtain e | e := disj x <;> simp [e, a, b]

end Sites.IsCurve

end FontaineMazurTheory.Local
