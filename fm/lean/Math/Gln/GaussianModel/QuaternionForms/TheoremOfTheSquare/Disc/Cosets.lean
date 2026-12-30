import Gln.GaussianModel.QuaternionForms.TheoremOfTheSquare.Disc.Profiles
import Gln.GaussianModel.QuaternionForms.Tree.Results

noncomputable section
namespace QuaternionForms.Square
open Finset MeasureTheory Local Ram
open scoped ENNReal Pointwise

variable {D : Type} [Group D] {H A J : Subgroup D} {x : D}

variable (H J) in
abbrev Quo := J ⧸ H.subgroupOf J

def coset (σ : Quo H J) : Set D := {x | ∃ h : x ∈ J, ((⟨x, h⟩ : J) : Quo H J) = σ}

theorem coset_mk (l : H ≤ J) (a : J) : coset (a : Quo H J) = (a : D) • (H : Set D) := Set.ext fun x => by
  simp only [coset, Set.mem_ofPred, eq_comm (b := (a : Quo H J)), QuotientGroup.eq, Subgroup.mem_subgroupOf, mem_leftCoset_iff]
  exact ⟨fun h => h.2, fun h => ⟨by simpa using J.mul_mem a.2 (l h), h⟩⟩

theorem disjoint_coset : Pairwise (Function.onFun Disjoint (coset (H := H) (J := J))) :=
  fun _ _ n => Set.disjoint_left.2 fun _ p q => n (p.2.symm.trans q.2)

theorem iUnion_coset [(H.subgroupOf J).Normal] (l : A ≤ J) {B : Finset (Quo H J)} (hB : ∀ a : J, (a : Quo H J) ∈ B ↔ ↑a ∈ A) (τ : J) :
    ⋃ ρ ∈ B, coset ((τ : Quo H J) * ρ) = (τ : D) • (A : Set D) := Set.ext fun x => by
  simp only [Set.mem_iUnion, mem_leftCoset_iff]
  refine ⟨fun ⟨ρ, m, h, e⟩ => (hB (τ⁻¹ * ⟨x, h⟩)).1 (by simpa [e]), fun h => ?_⟩
  have m : x ∈ J := by simpa using J.mul_mem τ.2 (l h)
  exact ⟨_, (hB (τ⁻¹ * ⟨x, m⟩)).2 h, m, by simp⟩

variable {F : Type} [VField F] [VComplete F] [TopologicalSpace D] [MeasurableSpace D] [Scaled D] {S : Scaling F D} {Δ : Disc S} {m : ℕ} {r s : ℝ}

def sheet (m : ℕ) (σ : Quo H J) : Profile D := (m * H.relIndex (inertia D) : ℝ) • .ind (coset σ)

structure Layer (H J : Subgroup D) : Prop where
  isOpen : IsOpen (H : Set D)
  le : H ≤ J
  inert : J ≤ inertia D

namespace Layer
variable (h : Layer H J)
include h

theorem finite : Finite (Quo H J) := Nat.finite_of_card_ne_zero (relIndex_ne_zero_of_isOpen h.isOpen
  (isCompact_inertia.of_isClosed_subset (J.isClosed_of_isOpen (Subgroup.isOpen_mono h.le h.isOpen)) h.inert))

theorem index_pos : 0 < H.relIndex (inertia D) := Nat.pos_of_ne_zero (relIndex_ne_zero_of_isOpen h.isOpen isCompact_inertia)

theorem open_coset (σ : Quo H J) : IsOpen (coset σ) := by induction σ using QuotientGroup.induction_on; exact coset_mk h.le _ ▸ h.isOpen.smul _

theorem compact_coset (σ : Quo H J) : IsCompact (coset σ) := by
  induction σ using QuotientGroup.induction_on
  exact coset_mk h.le _ ▸ (isCompact_inertia.of_isClosed_subset (H.isClosed_of_isOpen h.isOpen) (h.le.trans h.inert)).smul _

theorem sum_apply (B : Finset (Quo H J)) : (∑ σ ∈ B, sheet m σ) x = m * H.relIndex (inertia D) * (⋃ σ ∈ B, coset σ).indicator 1 x := by
  rw [indicator_biUnion_apply _ _ (disjoint_coset.set_pairwise _), mul_sum, Profile.sum_apply]
  exact sum_congr rfl fun σ _ => by rw [sheet, Profile.smul_apply, max_eq_left (by positivity), Profile.ind_apply (h.compact_coset _) (h.open_coset _)]

theorem sum_measure [(H.subgroupOf J).Normal] (l : A ≤ J) {B : Finset (Quo H J)} (hB : ∀ a : J, (a : Quo H J) ∈ B ↔ ↑a ∈ A) (τ : J) (μ : Measure D) :
    ∑ ρ ∈ B, μ (coset ((τ : Quo H J) * ρ)) = μ ((τ : D) • (A : Set D)) := by
  rw [← iUnion_coset l hB, measure_biUnion_finset (f := fun ρ => coset ((τ : Quo H J) * ρ)) (fun _ _ _ _ n => disjoint_coset (by simpa))
    fun _ _ => (h.open_coset _).measurableSet]

variable [Scaled.Discrete D]

theorem haar_eq : H.relIndex (inertia D) * haar D H = 1 := by
  have k : Layer H (inertia D) := ⟨h.isOpen, h.le.trans h.inert, le_rfl⟩
  have := k.finite; have := Fintype.ofFinite (Quo H (inertia D))
  have e (σ : Quo H (inertia D)) : haar D (coset σ) = haar D H := by induction σ using QuotientGroup.induction_on; simp [coset_mk k.le]
  have u : ⋃ σ : Quo H (inertia D), coset σ = inertia D := Set.ext fun x => Set.mem_iUnion.trans ⟨fun ⟨_, m, _⟩ => m, fun m => ⟨_, m, rfl⟩⟩
  obtain ⟨_, c⟩ := Scaled.Discrete.cyclic D
  rw [← c.haar_inertia, ← u, measure_iUnion disjoint_coset fun _ => (k.open_coset _).measurableSet]
  simp [e, Subgroup.relIndex, Subgroup.index]

theorem card_mul [(H.subgroupOf J).Normal] (k : Layer A J) {B : Finset (Quo H J)} (hB : ∀ a : J, (a : Quo H J) ∈ B ↔ ↑a ∈ A) :
    #B * A.relIndex (inertia D) = H.relIndex (inertia D) := by
  have e (σ : Quo H J) : haar D (coset σ) = haar D H := by induction σ using QuotientGroup.induction_on; simp [coset_mk h.le]
  have : #B * haar D H = haar D A := by simpa [e] using h.sum_measure k.le hB 1 (haar D)
  rw [← Nat.cast_inj (R := ℝ≥0∞), ← mul_one (H.relIndex _ : ℝ≥0∞), ← k.haar_eq, ← this, ← mul_assoc _ (#B : ℝ≥0∞), mul_left_comm, h.haar_eq]
  push_cast; ring

theorem system [(H.subgroupOf J).Normal] (pm : 0 < m) : System (sheet (H := H) (J := J) m) m := by
  have := h.index_pos
  have ap (σ : Quo H J) (x) : sheet m σ x = m * H.relIndex (inertia D) * (coset σ).indicator 1 x := by simpa using h.sum_apply (m := m) (x := x) {σ}
  refine ⟨fun {A B C} o a b c pa pb l x y p q => ?_, fun σ => Profile.ext fun x => ?_, fun σ => ?_, fun σ a b l x o => ?_⟩
  · simp only [Profile.smul_apply, h.sum_apply] at p q ⊢
    have mx := Set.mem_of_indicator_ne_zero (right_ne_zero_of_mul (right_ne_zero_of_mul p.ne'))
    have my := Set.mem_of_indicator_ne_zero (right_ne_zero_of_mul (right_ne_zero_of_mul q.ne'))
    obtain ⟨_, p, jx, rfl⟩ := Set.mem_iUnion₂.1 mx; obtain ⟨_, q, jy, rfl⟩ := Set.mem_iUnion₂.1 my
    have mz : x * y ∈ ⋃ σ ∈ C, coset σ := Set.mem_iUnion₂.2 ⟨_, o _ p _ q, J.mul_mem jx jy, rfl⟩
    rw [Set.indicator_of_mem mx, Set.indicator_of_mem my, Set.indicator_of_mem mz,
      discExp_eq_one_iff_pos_eq_zero.2 (mem_inertia.1 (h.inert jx)), max_eq_left pa, max_eq_left pb]
    simp only [Pi.one_apply, div_one, ← add_mul]; gcongr; exact le_max_of_le_left l
  · have inv {σ : Quo H J} {x} (o : x ∈ coset σ) : x⁻¹ ∈ coset σ⁻¹ := ⟨J.inv_mem o.1, congrArg (·⁻¹) o.2⟩
    by_cases o : x ∈ coset σ⁻¹
    · simp [ap, o, show x⁻¹ ∈ coset σ by simpa using inv o, discExp_eq_one_iff_pos_eq_zero.2 (mem_inertia.1 (h.inert o.1))]
    · simp [ap, o, show x⁻¹ ∉ coset σ from fun p => o (by simpa using inv p)]
  · induction σ using QuotientGroup.induction_on
    have e := congrArg ENNReal.toReal h.haar_eq; simp only [ENNReal.toReal_mul, ENNReal.toReal_natCast] at e
    rw [sheet, Profile.mass_smul, max_eq_left (by positivity), Profile.mass_ind (h.compact_coset _) (h.open_coset _), coset_mk h.le]
    simp [Measure.real, mul_assoc, e]
  · have pa : 0 < a := by_contra fun n => by simp [tsupport, Function.support, not_lt.1 n] at o
    have o : x ∈ coset σ := closure_minimal (fun x o => by_contra fun n => by simp [ap, n] at o) (h.compact_coset σ).isClosed o
    simp only [Profile.smul_apply, ap, Set.indicator_of_mem o, Pi.one_apply, max_eq_left pa.le]; gcongr; exact lt_max_of_lt_left l

variable (p : Δ.Plain)
include p

theorem G_sheet (a : J) : Δ.G (sheet m (a : Quo H J)) (.id F) (.id F) = m * lower Δ.ram H a := by
  rw [sheet, Δ.G_smul, PreDisc.G, Profile.lintegral_ind (h.compact_coset _) (h.open_coset _), coset_mk h.le,
    p.lower_eq h.isOpen (h.le.trans h.inert) (mem_inertia.1 (h.inert a.2))]
  simp [mul_assoc]

omit p [Scaled.Discrete D] in
theorem G_one [(H.subgroupOf J).Normal] (pm : 0 < m) : Δ.G (sheet m (1 : Quo H J)) (.id F) (.id F) = ∞ :=
  Δ.G_pole (σ := 1) (by simp [depth_id]) (by simp) <| by
    simp [sheet, Profile.ind_apply (h.compact_coset _) (h.open_coset _), show (1 : D) ∈ coset (1 : Quo H J) from ⟨J.one_mem, rfl⟩, pm, h.index_pos]

theorem sum_min [(H.subgroupOf J).Normal] (k : Layer A J) {B : Finset (Quo H J)} (hB : ∀ a : J, (a : Quo H J) ∈ B ↔ ↑a ∈ A) (τ : J) (r : ℝ) :
    ∑ ρ ∈ B, min (.ofReal (psi Δ.ram H r)) (Δ.G (sheet 1 ((τ : Quo H J) * ρ)) (.id F) (.id F)) = #B * min (.ofReal (psi Δ.ram A r)) (lower Δ.ram A τ) := by
  rw [min_lower p.isFiltration k.isOpen (by simpa using k.le.trans k.inert), ← h.sum_measure k.le hB, ← mul_assoc, ← Nat.cast_mul, Δ.ram_zero,
    h.card_mul k hB, mul_sum]
  refine sum_congr rfl fun ρ _ => ?_
  induction (τ : Quo H J) * ρ using QuotientGroup.induction_on
  simp [h.G_sheet p, coset_mk h.le, min_lower p.isFiltration h.isOpen (by simpa using h.le.trans h.inert)]

theorem mem_iff (m : x ∈ J) : x ∈ Δ.ram r ⊔ H ↔ .ofReal (psi Δ.ram H r) ≤ lower Δ.ram H x :=
  mem_iff_le_lower p.isFiltration h.isOpen (by simpa using h.le.trans h.inert) (Δ.ram_zero ▸ h.inert m)

theorem lower_lt (b : Below (Local.up Δ.ram J) H s) (l : s < psi Δ.ram J r) (m : x ∈ J) (n : x ∉ H) : lower Δ.ram H x < .ofReal (psi Δ.ram H r) := by
  rw [← not_le, ← h.mem_iff p m, p.isFiltration.mem_sup (by simpa using h.le.trans h.inert)]
  rintro ⟨a, ma, c, mc, rfl⟩
  exact n (H.mul_mem (b _ l (p.isFiltration.up_psi (Subgroup.isOpen_mono h.le h.isOpen) r ▸ ⟨(J.mul_mem_cancel_right (h.le mc)).1 m, ma⟩)) mc)

theorem lower_eq (b : OneBreak (Local.up Δ.ram J) H s) (m : x ∈ J) (n : x ∉ H) : lower Δ.ram H x = .ofReal s := by
  have f := p.isFiltration; have o := Subgroup.isOpen_mono h.le h.isOpen; have l : J ≤ Δ.ram 0 := Δ.ram_zero ▸ h.inert
  obtain ⟨r, rfl⟩ := f.psi_surjective o s
  have e := b.psi_low (f.up o l) le_rfl; rw [f.psi_psi o l h.isOpen h.le] at e
  refine le_antisymm (le_of_not_gt fun lt => ?_) (e ▸ (h.mem_iff p m).1 ?_)
  · obtain ⟨t, -, lo, hi⟩ := ENNReal.lt_iff_exists_real_btwn.1 lt
    obtain ⟨t, rfl⟩ := f.psi_surjective h.isOpen t
    exact hi.not_gt (h.lower_lt p b.below (f.psi_strictMono o ((f.psi_strictMono h.isOpen).lt_iff_lt.1
      (e ▸ (ENNReal.ofReal_lt_ofReal_iff'.1 lo).1))) m n)
  · have := b.sup; rw [f.up_zero o l, f.up_psi o] at this
    exact sup_le_sup_right inf_le_right H (this.ge m)

end Layer
end QuaternionForms.Square
