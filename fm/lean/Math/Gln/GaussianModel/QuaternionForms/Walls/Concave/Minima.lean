import Gln.GaussianModel.QuaternionForms.Walls.Smooth.Main
import Gln.GaussianModel.QuaternionForms.Walls.Brackets.Defs

noncomputable section
namespace QuaternionForms.Walls.Concave
open Set Filter Topology
open scoped ENNReal NNReal

set_option linter.unusedSectionVars false

variable {X : Type} [TopologicalSpace X] (H : Set (X → ℝ≥0∞))

class IsCone : Prop where
  const (c : ℝ≥0) : (fun _ => (c : ℝ≥0∞)) ∈ H
  add {h k} : h ∈ H → k ∈ H → (fun x => h x + k x) ∈ H
  mul {h} (c : ℝ≥0) : h ∈ H → (fun x => c * h x) ∈ H

def inside (K : Set X) : Set X := {x | K ∈ boxes H x}

def tr (h : X → ℝ≥0∞) (R : ℝ≥0) (x : X) : ℝ := (min (h x) R).toReal

inductive IsMin : (X → ℝ) → Prop
  | tr {h} (R) : h ∈ H → IsMin (tr h R)
  | add {u w} : IsMin u → IsMin w → IsMin fun x => u x + w x
  | min {u w} : IsMin u → IsMin w → IsMin fun x => min (u x) (w x)
  | mul {u} {r : ℝ} : IsMin u → 0 ≤ r → IsMin fun x => r * u x

def Term (K : Set X) (w : X → ℝ) : Prop := ∃ h ∈ H, ContinuousOn h K ∧ ∀ x ∈ K, h x ≠ ⊤ ∧ (h x).toReal = w x

def Poly (K : Set X) (f : X → ℝ) : Prop := ∃ u w, IsMin H u ∧ Term H K w ∧ ∀ x ∈ K, u x = f x + w x

def IsUniformLimitOfMinima (K : Set X) (f : X → ℝ) : Prop := ∀ δ > 0, ∃ p, Poly H K p ∧ ∀ x ∈ K, |f x - p x| ≤ δ

def Near (K : Set X) (δ : ℝ) (f g : X → ℝ) : Prop := ∃ l ∈ linearOn H K, ∀ x ∈ K, |f x - l x - g x| ≤ δ

variable {H} {K U : Set X} {x : X} {f f' g g' u w l : X → ℝ} {h : X → ℝ≥0∞} {R : ℝ≥0} {r δ ε : ℝ}

theorem inside_subset : inside H K ⊆ K := fun _ => mem_of_mem_boxes
theorem isOpen_inside : IsOpen (inside H K) := isRegion_interior.isOpen
theorem inside_mem (m : K ∈ boxes H x) : inside H K ∈ boxes H x := isRegion_interior x m
theorem inside_mono (s : U ⊆ K) : inside H U ⊆ inside H K := fun _ m => mem_of_superset m s

theorem tr_of_le (l : h x ≤ R) : tr h R x = (h x).toReal := by rw [tr, min_eq_left l]

theorem le_tr (l : .ofReal r ≤ h x) (k : r ≤ R) : r ≤ tr h R x :=
  (ENNReal.ofReal_le_iff_le_toReal (by simp)).1 (le_min l (by simpa using k))

namespace Near

theorem of_eq (r : ℝ) (e : ∀ x ∈ K, f x = r + g x) : Near H K 0 f g :=
  ⟨r • 1, Submodule.smul_mem _ _ Elem.one_mem_linearOn, fun x m => by simp [e x m]⟩

theorem le : Near H K δ f g → δ ≤ ε → Near H K ε f g := fun ⟨l, m, h⟩ k => ⟨l, m, fun x n => (h x n).trans k⟩
theorem refl (p : 0 ≤ δ) : Near H K δ f f := (of_eq 0 (by simp)).le p
theorem mono : Near H K δ f g → U ⊆ K → Near H U δ f g := fun ⟨l, m, h⟩ s => ⟨l, Elem.linearOn_mono s m, fun x n => h x (s n)⟩
theorem congr : Near H K δ f g → EqOn g g' K → Near H K δ f g' := fun ⟨l, m, h⟩ e => ⟨l, m, fun x n => e n ▸ h x n⟩

theorem symm : Near H K δ f g → Near H K δ g f := fun ⟨l, m, h⟩ => ⟨-l, neg_mem m, fun x n => by have := h x n; simp only [Pi.neg_apply]; grind⟩

theorem trans : Near H K δ f g → Near H K ε g u → Near H K (δ + ε) f u := fun ⟨l, m, h⟩ ⟨l', m', k⟩ =>
  ⟨l + l', add_mem m m', fun x n => by have := h x n; have := k x n; simp only [Pi.add_apply]; grind⟩

theorem add : Near H K δ f g → Near H K ε f' g' → Near H K (δ + ε) (f + f') (g + g') := fun ⟨l, m, h⟩ ⟨l', m', k⟩ =>
  ⟨l + l', add_mem m m', fun x n => by have := h x n; have := k x n; simp only [Pi.add_apply]; grind⟩

theorem smul (p : 0 ≤ r) : Near H K δ f g → Near H K (r * δ) (r • f) (r • g) := fun ⟨l, m, h⟩ =>
  ⟨r • l, Submodule.smul_mem _ _ m, fun x n => by simpa [← mul_sub, abs_of_nonneg p] using mul_le_mul_of_nonneg_left (h x n) p⟩

end Near

theorem Term.linear : Term H K w → ∃ l ∈ linearOn H K, ∀ x ∈ K, l x = w x := fun ⟨_, m, c, e⟩ =>
  ⟨_, Elem.coord_mem_linearOn m c fun x n => (e x n).1, fun x n => (e x n).2⟩

theorem Term.near (t : Term H K w) (e : ∀ x ∈ K, |f x - w x - g x| ≤ δ) : Near H K δ f g :=
  let ⟨l, m, h⟩ := t.linear
  ⟨l, m, fun x n => h x n ▸ e x n⟩

theorem Term.exists_tr (k : IsCompact K) : Term H K w → ∃ h ∈ H, ∃ R : ℝ≥0, ContinuousOn h K ∧ ∀ x ∈ K, h x < R ∧ tr h R x = w x := by
  rintro ⟨h, m, c, e⟩
  obtain rfl | n := K.eq_empty_or_nonempty
  · exact ⟨h, m, 0, c, by simp⟩
  obtain ⟨y, a, b⟩ := k.exists_isMaxOn n c
  obtain ⟨R, l⟩ := ENNReal.exists_nat_gt (e y a).1
  refine ⟨h, m, R, c, fun x n => ?_⟩
  have : h x < (R : ℝ≥0) := lt_of_le_of_lt (b n) l
  exact ⟨this, (tr_of_le this.le).trans (e x n).2⟩

variable [IsCone H]

theorem isMin_const (p : 0 ≤ r) : IsMin H fun _ => r := by
  lift r to ℝ≥0 using p
  convert IsMin.tr r (IsCone.const (H := H) r); simp [tr]

theorem term_const (p : 0 ≤ r) : Term H K fun _ => r := by
  lift r to ℝ≥0 using p
  exact ⟨_, IsCone.const r, continuousOn_const, by simp⟩

theorem Term.add : Term H K u → Term H K w → Term H K fun x => u x + w x := fun ⟨h, m, c, e⟩ ⟨k, m', c', e'⟩ =>
  ⟨_, IsCone.add m m', c.add c', fun x n => by simp [e x n, e' x n, ENNReal.toReal_add]⟩

theorem Term.mul (p : 0 ≤ r) : Term H K u → Term H K fun x => r * u x := fun ⟨h, m, c, e⟩ => by
  lift r to ℝ≥0 using p
  exact ⟨_, IsCone.mul r m, (ENNReal.continuous_const_mul (by simp)).comp_continuousOn c, fun x n => by simp [e x n, ENNReal.mul_eq_top]⟩

theorem exists_terms (m : l ∈ linearOn H K) : ∃ u w, Term H K u ∧ Term H K w ∧ ∀ x, l x = u x - w x := by
  refine Elem.linearOn_induction m ⟨_, _, term_const zero_le_one, term_const le_rfl, by simp⟩
    (fun h m c n => ⟨_, _, ⟨h, m, c, fun x k => ⟨n x k, rfl⟩⟩, term_const le_rfl, by simp⟩) ?_ ?_
  · rintro f g ⟨u, w, a, b, e⟩ ⟨u', w', a', b', e'⟩
    exact ⟨_, _, a.add a', b.add b', fun x => by simp only [Pi.add_apply, e, e']; ring⟩
  · rintro r f ⟨u, w, a, b, e⟩
    obtain p | p := le_total 0 r
    · exact ⟨_, _, a.mul p, b.mul p, fun x => by simp [e, mul_sub]⟩
    · exact ⟨_, _, b.mul (neg_nonneg.2 p), a.mul (neg_nonneg.2 p), fun x => by simp only [Pi.smul_apply, smul_eq_mul, e]; ring⟩

theorem IsMin.poly (a : IsMin H u) : Poly H K u := ⟨u, _, a, term_const le_rfl, by simp⟩

theorem Term.exists_min (t : Term H K w) (k : IsCompact K) : ∃ u, IsMin H u ∧ ∀ x ∈ K, u x = w x :=
  let ⟨_, m, R, _, e⟩ := t.exists_tr k
  ⟨_, .tr R m, fun x n => (e x n).2⟩

namespace Poly

theorem isUniformLimitOfMinima₂ (a : Poly H K f) : IsUniformLimitOfMinima H K f := fun δ p => ⟨f, a, fun _ _ => by simpa using p.le⟩
theorem congr : Poly H K f → EqOn g f K → Poly H K g := fun ⟨u, w, a, t, h⟩ e => ⟨u, w, a, t, fun x n => e n ▸ h x n⟩

theorem add : Poly H K f → Poly H K g → Poly H K fun x => f x + g x := fun ⟨u, w, a, t, e⟩ ⟨u', w', a', t', e'⟩ =>
  ⟨_, _, a.add a', t.add t', fun x n => by simp only [e x n, e' x n]; ring⟩

theorem common (k : IsCompact K) : Poly H K f → Poly H K g →
    ∃ u u' w, IsMin H u ∧ IsMin H u' ∧ Term H K w ∧ ∀ x ∈ K, u x = f x + w x ∧ u' x = g x + w x := by
  rintro ⟨u, w, a, t, e⟩ ⟨u', w', a', t', e'⟩
  obtain ⟨v, b, h⟩ := t.exists_min k
  obtain ⟨v', b', h'⟩ := t'.exists_min k
  exact ⟨_, _, _, a.add b', a'.add b, t.add t', fun x n => by simp only [e x n, e' x n, h x n, h' x n]; constructor <;> ring⟩

protected theorem min (k : IsCompact K) (a : Poly H K f) (b : Poly H K g) : Poly H K fun x => min (f x) (g x) :=
  let ⟨_, _, _, a, b, t, e⟩ := a.common k b
  ⟨_, _, a.min b, t, fun x n => by simp only [e x n, min_add_add_right]⟩

end Poly

theorem poly_of_polyhedral (k : IsCompact K) : PolyhedralOn H f K → Poly H K f := by
  rintro ⟨n, l, m, e⟩
  refine Poly.congr (f := Finset.univ.inf' Finset.univ_nonempty l) ?_ fun x n => by rw [e x n, Finset.inf'_apply, Finset.inf'_univ_eq_ciInf]
  refine Finset.inf'_induction _ _ (fun _ a _ b => a.min k b) fun i _ => ?_
  obtain ⟨u, w, a, b, e⟩ := exists_terms (m i)
  obtain ⟨v, c, h⟩ := a.exists_min k
  exact ⟨v, w, c, b, fun x n => by simp [e, h x n]⟩

theorem conc_of_polyhedralLimitOn (k : IsCompact K) (a : PolyhedralLimitOn H f K) : IsUniformLimitOfMinima H K f := fun δ p =>
  let ⟨g, m, e⟩ := a δ p
  ⟨g, poly_of_polyhedral k m, e⟩

theorem IsUniformLimitOfMinima.add (a : IsUniformLimitOfMinima H K f) (b : IsUniformLimitOfMinima H K g) : IsUniformLimitOfMinima H K (f + g) := fun δ p =>
  let ⟨u, a, e⟩ := a _ (half_pos p)
  let ⟨w, b, h⟩ := b _ (half_pos p)
  ⟨_, a.add b, fun x n => by have := e x n; have := h x n; simp only [Pi.add_apply]; grind⟩

theorem IsUniformLimitOfMinima.inf (k : IsCompact K) (a : IsUniformLimitOfMinima H K f) (b : IsUniformLimitOfMinima H K g) : IsUniformLimitOfMinima H K (f ⊓ g) := fun δ p =>
  let ⟨_, a, e⟩ := a δ p
  let ⟨_, b, h⟩ := b δ p
  ⟨_, a.min k b, fun x n => (abs_min_sub_min_le_max ..).trans (max_le (e x n) (h x n))⟩

theorem conc_and_continuousOn_of_tented (k : IsCompact K) (s : K ⊆ U) (a : Tented H U f) : IsUniformLimitOfMinima H K f ∧ ContinuousOn f K := by
  induction a with
  | conc a => exact ⟨conc_of_polyhedralLimitOn k (a.mono s), (a.mono s).continuousOn⟩
  | coord r R m c => exact ⟨((IsMin.tr R m).mul r.2).poly.isUniformLimitOfMinima₂,
      continuousOn_const.mul (ENNReal.continuousOn_toReal.comp (c.min continuous_const).continuousOn fun _ _ => by simp)⟩
  | add _ _ a b => exact ⟨a.1.add b.1, a.2.add b.2⟩
  | inf _ _ a b => exact ⟨a.1.inf k b.1, a.2.inf b.2⟩

theorem exists_tilted (m : U ∈ boxes H x) (r : ℝ≥0) : ∃ h ∈ H, Continuous h ∧ ∃ b : X → ℝ≥0, IsMin H (b ·) ∧ (∀ y, b y ≤ h y) ∧
    (∀ᶠ y in boxes H x, h y = b y) ∧ ∀ y ∉ U, b y + r ≤ h y := by
  let P (U : Set X) (r : ℝ≥0) := ∃ h ∈ H, Continuous h ∧ ∃ b : X → ℝ≥0, IsMin H (b ·) ∧ (∀ y, b y ≤ h y) ∧
    (∀ᶠ y in boxes H x, h y = b y) ∧ ∀ y ∉ U, b y + r ≤ h y
  suffices ∃ δ > 0, P U δ by
    obtain ⟨δ, p, h, m, c, b, a, l, e, o⟩ := this
    obtain ⟨s, rfl⟩ : ∃ s, r = s * δ := ⟨r / δ, by field_simp⟩
    refine ⟨_, IsCone.mul s m, (ENNReal.continuous_const_mul (by simp)).comp c, fun y => s * b y, a.mul s.2, fun y => ?_,
      e.mono fun y e => by simp [e], fun y n => ?_⟩
    · push_cast; gcongr; exact l y
    · push_cast; rw [← mul_add]; gcongr; exact o y n
  have t (h) (m : h ∈ H) (R : ℝ≥0) : ∃ b : X → ℝ≥0, IsMin H (b ·) ∧ ∀ y, b y = min (h y) R :=
    ⟨fun y => (min (h y) R).toNNReal, .tr R m, fun y => ENNReal.coe_toNNReal (by simp)⟩
  refine Elem.boxes_induction (P := fun U => ∃ δ > 0, P U δ) m ⟨1, one_pos, _, IsCone.const 0, continuous_const, 0, isMin_const le_rfl, by simp⟩ ?_ ?_ ?_ ?_
  · rintro U V ⟨δ, p, h, m, c, b, a, l, e, o⟩ s
    exact ⟨δ, p, h, m, c, b, a, l, e, fun y n => o y fun k => n (s k)⟩
  · rintro U V ⟨δ, p, h, m, c, b, a, l, e, o⟩ ⟨δ', p', h', m', c', b', a', l', e', o'⟩
    refine ⟨min δ δ', lt_min p p', _, IsCone.add m m', c.add c', fun y => b y + b' y, a.add a', fun y => by simpa using add_le_add (l y) (l' y),
      by filter_upwards [e, e'] with y e e'; simp [e, e'], fun y n => ?_⟩
    push_cast
    obtain n | n := not_and_or.1 n
    · grw [min_le_left, add_right_comm, o y n, l' y]
    · grw [min_le_right, add_assoc, o' y n, l y]
  · intro h m c a l
    obtain ⟨δ, p, l⟩ := ENNReal.lt_iff_exists_add_pos_lt.1 l
    lift a to ℝ≥0 using (le_self_add.trans_lt l).ne_top
    obtain ⟨b, i, e⟩ := t h m (a + δ)
    refine ⟨δ, p, _, IsCone.const (a + δ), continuous_const, b, i, by simp [e], ((tendsto_coord m c).eventually_const_le l).mono (by simp [e]), fun y n => ?_⟩
    grw [e, min_le_left, not_lt.1 (show ¬a < h y from n), ENNReal.coe_add]
  · intro h m c a l
    obtain ⟨R, k, l⟩ := ENNReal.lt_iff_exists_nnreal_btwn.1 l
    obtain ⟨δ, p, l⟩ := ENNReal.lt_iff_exists_add_pos_lt.1 l
    obtain ⟨b, i, e⟩ := t h m R
    refine ⟨δ, p, h, m, c, b, i, by simp [e], ((tendsto_coord m c).eventually_le_const k).mono (by simp [e]), fun y n => ?_⟩
    grw [e, min_le_right, l.le]
    exact not_lt.1 n

theorem exists_isMin_pair_separating (bdd : ∀ u, IsMin H u → ∃ C : ℝ≥0, ∀ x, u x ≤ C) (k : IsCompact K) (s : K ⊆ inside H U) (r : ℝ≥0) :
    ∃ a b, IsMin H a ∧ IsMin H b ∧ (∀ x, b x ≤ a x) ∧ (∀ x ∉ U, a x = b x) ∧ ∀ x ∈ K, b x + r ≤ a x := by
  refine k.induction_on ⟨_, _, isMin_const le_rfl, isMin_const le_rfl, by simp⟩ ?_ ?_ fun x m => ?_
  · rintro A B s ⟨a, b, p, q, l, e, o⟩
    exact ⟨a, b, p, q, l, e, fun x m => o x (s m)⟩
  · rintro A B ⟨a, b, p, q, l, e, o⟩ ⟨a', b', p', q', l', e', o'⟩
    refine ⟨_, _, p.add p', q.add q', fun x => add_le_add (l x) (l' x), fun x n => by simp [e x n, e' x n], ?_⟩
    rintro x (m | m)
    · linarith [o x m, l' x]
    · linarith [o' x m, l x]
  obtain ⟨h, m, -, b, q, l, e, o⟩ := exists_tilted (s m) r
  obtain ⟨C, c⟩ := bdd _ q
  have p := q.add (isMin_const r.coe_nonneg)
  refine ⟨_, mem_nhdsWithin_of_mem_nhds (nhds_le_boxes e), _, _, p, p.min (.tr (C + r) m), fun _ => min_le_left .., fun y n => ?_, fun y e => ?_⟩
  · exact (min_eq_left (le_tr (by simpa [ENNReal.ofReal_add] using o y n) (by simpa using c y))).symm
  · have e : h y = b y := e
    grw [min_le_right, tr_of_le (e ▸ mod_cast le_add_right (c y)), e, ENNReal.coe_toReal]

theorem exists_between [T2Space X] [Boxed H] (k : IsCompact K) (s : K ⊆ inside H U) :
    ∃ L, IsCompact L ∧ IsRegion H Lᶜ ∧ K ⊆ inside H L ∧ L ⊆ inside H U := by
  obtain ⟨φ, ⟨-, -, L, a, l, o, t⟩, e⟩ := exists_bump k fun x m => inside_mem (s m)
  exact ⟨L, l, o, fun x m => (e x m).mono fun y h => t (subset_tsupport _ (by simp [h])), a⟩

end QuaternionForms.Walls.Concave
