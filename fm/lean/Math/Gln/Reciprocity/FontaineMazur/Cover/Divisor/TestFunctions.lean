import Gln.Reciprocity.FontaineMazur.Cover.Divisor.Basic

noncomputable section

open MeasureTheory Real Set Filter Topology
open scoped ContDiff

namespace FontaineMazurTheory

variable {K : Type} [Group K] [SheetGroup K]

namespace Pt

@[fun_prop] theorem continuous_coord : Continuous fun x : Pt K => x.coord :=
  continuous_u.prodMk (SheetGroup.continuous_rep.comp continuous_sheet)

theorem isClosedEmbedding_coord : IsClosedEmbedding fun x : Pt K => x.coord := by
  have h := (SheetGroup.continuous_rep (K := K)).isClosedEmbedding SheetGroup.injective_rep
  exact (IsClosedEmbedding.id.prodMap h).comp (isometryProd (K := K)).toHomeomorph.isClosedEmbedding

def ambientMul (a b : Ambient K) : Ambient K := (a.1 + b.1, fun i j => ∑ l, a.2 i l * b.2 l j)

def ambientInv (a : Ambient K) : Ambient K := (-a.1, fun i j => a.2 j i)

theorem coord_mul (x y : Pt K) : (x * y).coord = ambientMul x.coord y.coord := by
  simp [coord, ambientMul, Matrix.mul_apply]

theorem coord_inv (x : Pt K) : x⁻¹.coord = ambientInv x.coord := by simp [coord, ambientInv, SheetGroup.rep_inv]

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] {f g : X → Ambient K}

@[fun_prop] theorem contDiff_ambientMul (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) :
    ContDiff ℝ ∞ fun x => ambientMul (f x) (g x) :=
  (hf.fst.add hg.fst).prodMk (contDiff_pi.2 fun i => contDiff_pi.2 fun j => .sum fun l _ =>
    (contDiff_pi.1 (contDiff_pi.1 hf.snd i) l).mul (contDiff_pi.1 (contDiff_pi.1 hg.snd l) j))

@[fun_prop] theorem contDiff_ambientInv (hf : ContDiff ℝ ∞ f) : ContDiff ℝ ∞ fun x => ambientInv (f x) :=
  hf.fst.neg.prodMk (contDiff_pi.2 fun i => contDiff_pi.2 fun j => contDiff_pi.1 (contDiff_pi.1 hf.snd j) i)

end Pt

namespace Cover

variable {D D' L : Pt K → ℝ} {c : ℝ → ℝ} {a : ℝ} {ι : Type*} {s : Finset ι} {F : ι → Pt K → ℝ}

def Smooth (D : Pt K → ℝ) : Prop := ∃ f : Pt.Ambient K → ℝ, ContDiff ℝ ∞ f ∧ ∀ x, D x = f x.coord

theorem smooth_const (a : ℝ) : Smooth fun _ : Pt K => a := ⟨_, contDiff_const, fun _ => rfl⟩
theorem smooth_base (h : ContDiff ℝ ∞ c) : Smooth (base c : Pt K → ℝ) := ⟨_, h.comp contDiff_fst, fun _ => rfl⟩
theorem smooth_frequency : Smooth (Pt.freq : Pt K → ℝ) := smooth_base contDiff_exp

theorem smooth_rep (i j) : Smooth fun x : Pt K => SheetGroup.rep x.sheet i j :=
  ⟨fun a => a.2 i j, by fun_prop, fun _ => rfl⟩

namespace Smooth

theorem continuous : Smooth D → Continuous D := fun ⟨_, h, e⟩ => (h.continuous.comp Pt.continuous_coord).congr fun x => (e x).symm

protected theorem add : Smooth D → Smooth D' → Smooth (D + D') := fun ⟨_, h, e⟩ ⟨_, h', e'⟩ => ⟨_, h.add h', by simp [e, e']⟩
protected theorem sub : Smooth D → Smooth D' → Smooth (D - D') := fun ⟨_, h, e⟩ ⟨_, h', e'⟩ => ⟨_, h.sub h', by simp [e, e']⟩
protected theorem mul : Smooth D → Smooth D' → Smooth (D * D') := fun ⟨_, h, e⟩ ⟨_, h', e'⟩ => ⟨_, h.mul h', by simp [e, e']⟩
protected theorem comp : Smooth D → ContDiff ℝ ∞ c → Smooth fun x => c (D x) := fun ⟨_, h, e⟩ h' => ⟨_, h'.comp h, by simp [e]⟩
protected theorem neg (h : Smooth D) : Smooth (-D) := h.comp contDiff_neg
protected theorem smul (h : Smooth D) (a : ℝ) : Smooth (a • D) := (smooth_const a).mul h

protected theorem sum (h : ∀ i ∈ s, Smooth (F i)) : Smooth (∑ i ∈ s, F i) :=
  Finset.sum_induction _ _ (fun _ _ => .add) (smooth_const 0) h

theorem comp_mul_left : Smooth D → ∀ x, Smooth fun y => D (x * y) := fun ⟨f, h, e⟩ x =>
  ⟨fun a => f (Pt.ambientMul x.coord a), by fun_prop, by simp [e, Pt.coord_mul]⟩

theorem comp_mul_right : Smooth D → ∀ x, Smooth fun y => D (y * x) := fun ⟨f, h, e⟩ x =>
  ⟨fun a => f (Pt.ambientMul a x.coord), by fun_prop, by simp [e, Pt.coord_mul]⟩

theorem comp_inv : Smooth D → Smooth fun y => D y⁻¹ := fun ⟨f, h, e⟩ =>
  ⟨fun a => f (Pt.ambientInv a), by fun_prop, by simp [e, Pt.coord_inv]⟩

theorem contDiff_sheet : Smooth D → ∀ κ, ContDiff ℝ ∞ fun u => D ⟨u, κ⟩ := fun ⟨f, h, e⟩ κ => by
  simp only [e, Pt.coord]; fun_prop

end Smooth

theorem isTest_base (h : Weil.IsTest c) : IsTest (base c : Pt K → ℝ) := ⟨smooth_base h.1, hasCompactSupport_base h.2⟩

theorem isTestDivisor_base (h : Weil.IsTest c) (h0 : 0 ≤ c) : IsTestDivisor (base c : Pt K → ℝ) := ⟨isTest_base h, base_nonneg h0⟩

namespace IsTest

protected theorem zero : IsTest (0 : Pt K → ℝ) := ⟨smooth_const 0, .zero⟩

variable (h : IsTest D) (h' : IsTest D')
include h

theorem isSmooth : Smooth D := h.1
theorem continuous : Continuous D := h.isSmooth.continuous
theorem integrable : Integrable D := h.continuous.integrable_of_hasCompactSupport h.2
theorem integrable_mul {f : Pt K → ℝ} (hf : Continuous f) : Integrable fun x => f x * D x := integrable_continuous_mul hf h.integrable h.2
theorem integrable_wt : Integrable fun x => x.freq * D x := h.integrable_mul Pt.continuous_frequency
theorem isBump_abs : IsBump |D| := ⟨fun _ => abs_nonneg _, h.continuous.abs, h.2.abs⟩
theorem exists_abs_le : ∃ C > 0, ∀ x, |D x| ≤ C := h.isBump_abs.exists_le
protected theorem exists_livesNear : ∃ R > 0, LivesNear 0 R D := exists_livesNear h.2
protected theorem mul_left (hL : Smooth L) : IsTest (L * D) := ⟨hL.mul h.1, h.2.mul_left⟩
protected theorem mul_right (hL : Smooth L) : IsTest (D * L) := mul_comm L D ▸ h.mul_left hL
protected theorem smul (a : ℝ) : IsTest (a • D) := h.mul_left (smooth_const a)
protected theorem neg : IsTest (-D) := by simpa using h.smul (-1)
theorem comp_mul_left (x : Pt K) : IsTest fun y => D (x * y) := ⟨h.isSmooth.comp_mul_left x, h.2.comp_homeomorph (.mulLeft x)⟩
theorem comp_mul_right (x : Pt K) : IsTest fun y => D (y * x) := ⟨h.isSmooth.comp_mul_right x, h.2.comp_homeomorph (.mulRight x)⟩
theorem comp_inv : IsTest fun y => D y⁻¹ := ⟨h.isSmooth.comp_inv, h.2.comp_homeomorph (.inv _)⟩
protected theorem left (x : Pt K) : IsTest (left x D) := h.comp_mul_left _
protected theorem right (k : Pt K) : IsTest (right k D) := (h.comp_mul_right k).smul _
protected theorem reflect : IsTest (reflect D) := h.comp_inv.mul_left (by simpa using (smooth_frequency (K := K)).comp_inv)

theorem sheet (κ : K) : Weil.IsTest fun u => D ⟨u, κ⟩ :=
  let ⟨R, _, near⟩ := h.exists_livesNear
  ⟨h.isSmooth.contDiff_sheet κ, .intro (isCompact_closedBall 0 R) fun _ hu => by_contra fun ne => hu (near _ ne)⟩

include h'

protected theorem add : IsTest (D + D') := ⟨h.isSmooth.add h'.1, h.2.add h'.2⟩
protected theorem sub : IsTest (D - D') := ⟨h.isSmooth.sub h'.1, h.2.sub h'.2⟩
protected theorem mul : IsTest (D * D') := h.mul_right h'.1
protected theorem deg_add : deg (D + D') = deg D + deg D' := deg_add h.integrable h'.integrable
protected theorem deg_sub : deg (D - D') = deg D - deg D' := deg_sub h.integrable h'.integrable
protected theorem wt_add : wt (D + D') = wt D + wt D' := wt_add h.integrable_wt h'.integrable_wt
protected theorem wt_sub : wt (D - D') = wt D - wt D' := wt_sub h.integrable_wt h'.integrable_wt

omit h h' in
protected theorem sum (h : ∀ i ∈ s, IsTest (F i)) : IsTest (∑ i ∈ s, F i) :=
  Finset.sum_induction _ _ (fun _ _ => .add) .zero h

end IsTest

namespace IsTestDivisor

protected theorem zero : IsTestDivisor (0 : Pt K → ℝ) := ⟨.zero, le_rfl⟩

variable (h : IsTestDivisor D) (h' : IsTestDivisor D')
include h

theorem apply_nonneg (x : Pt K) : 0 ≤ D x := h.nonneg x
theorem isBump : IsBump D := ⟨h.2, h.continuous, h.hasCompactSupport⟩
theorem isDivisor : IsDivisor D := h.isBump.isDivisor
protected theorem mul_left (hL : Smooth L) (h0 : 0 ≤ L) : IsTestDivisor (L * D) := ⟨h.1.mul_left hL, mul_nonneg h0 h.2⟩
protected theorem smul (ha : 0 ≤ a) : IsTestDivisor (a • D) := ⟨h.1.smul a, smul_nonneg ha h.2⟩
protected theorem left (x : Pt K) : IsTestDivisor (left x D) := ⟨h.1.left x, left_nonneg x h.2⟩
protected theorem right (k : Pt K) : IsTestDivisor (right k D) := ⟨h.1.right k, right_nonneg k h.2⟩
protected theorem reflect : IsTestDivisor (reflect D) := ⟨h.1.reflect, reflect_nonneg h.2⟩

include h'

protected theorem add : IsTestDivisor (D + D') := ⟨h.1.add h'.1, add_nonneg h.2 h'.2⟩
protected theorem sub (le : D' ≤ D) : IsTestDivisor (D - D') := ⟨h.1.sub h'.1, sub_nonneg.2 le⟩
protected theorem mul : IsTestDivisor (D * D') := h'.mul_left h.smooth h.2
protected theorem deg_add : deg (D + D') = deg D + deg D' := h.1.deg_add h'.1
protected theorem wt_add : wt (D + D') = wt D + wt D' := h.1.wt_add h'.1

omit h h' in
protected theorem sum (h : ∀ i ∈ s, IsTestDivisor (F i)) : IsTestDivisor (∑ i ∈ s, F i) :=
  Finset.sum_induction _ _ (fun _ _ => .add) .zero h

end IsTestDivisor

end Cover

end FontaineMazurTheory
