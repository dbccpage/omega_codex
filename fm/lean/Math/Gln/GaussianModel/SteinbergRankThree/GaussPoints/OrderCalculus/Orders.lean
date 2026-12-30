import Gln.GaussianModel.SteinbergRankThree.GaussPoints.OrderCalculus.Defs
import Gln.GaussianModel.SteinbergRankThree.GaussPoints.PointTypes.Basic
import Gln.GaussianModel.RankTwo.Foundations.LatticeBases.ReducedTests

noncomputable section
namespace SteinbergRankThree.Gauss
open GaussianFoundations GaussianFoundations.Galois Lin.Sub Maass Filter Topology RankTwoForms RankTwoForms.ValuedField Hodge
open scoped ENNReal NNReal

variable {F : Lin} [Tensor F] {k : SubField F} {B : Fibre k} {A A' N : F.Sub Unit} {Y Y' : B.κ.Sub Unit} {r r' θ : ℝ} {a b : Letters F}
  {g h : B.Arc → ℝ≥0∞} {I : Type*}

namespace Fibre.Arc
variable {w : B.Arc}

theorem le_ord (p : 0 < θ) : ENNReal.ofReal (θ * (r - excMod θ (w.j Y) (w.x A))) ≤ w.ord r A Y :=
  le_iSup₂_of_le θ p le_rfl

theorem ord_le_iff {c} : w.ord r A Y ≤ c ↔ ∀ θ > 0, ENNReal.ofReal (θ * (r - excMod θ (w.j Y) (w.x A))) ≤ c := iSup₂_le_iff

theorem ord_eq_zero : w.ord r A Y = 0 ↔ r ≤ w.centre.type (A, Y) := by
  rw [← nonpos_iff_eq_zero, ord_le_iff]; simp only [nonpos_iff_eq_zero, ENNReal.ofReal_eq_zero]
  refine ⟨fun h => ge_of_tendsto (tendsto_excMod_zero (w.j Y) (w.x A)) ?_, fun h θ p => ?_⟩
  · filter_upwards [self_mem_nhdsWithin] with θ (p : 0 < θ) using by nlinarith [h θ p]
  · exact mul_nonpos_of_nonneg_of_nonpos p.le (sub_nonpos.2 (h.trans (red_le_excMod (w.j Y) (w.x A) p)))

theorem ord_ne_zero : w.ord r A Y ≠ 0 ↔ w.centre.type (A, Y) < r := by rw [Ne, ord_eq_zero, not_le]

theorem ord_eq_top (h : w.type (A, Y) < r) : w.ord r A Y = ⊤ := by
  refine top_unique (le_of_tendsto (ENNReal.tendsto_ofReal_atTop.comp (tendsto_id.atTop_mul_const (sub_pos.2 h))) ?_)
  filter_upwards [eventually_gt_atTop 0] with θ p
  exact (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (sub_le_sub_left (reducedExcess_le_excess (w.j Y) (w.x A) p) r) p.le)).trans (le_ord p)

theorem ord_le_ord {c : ℝ} (p : 0 < c) (h : ∀ θ > 0, excMod θ (w.j Y) (w.x A) < r →
    r - excMod θ (w.j Y) (w.x A) ≤ r' - excMod (c * θ) (w.j Y') (w.x A')) : w.ord r A Y ≤ .ofReal c⁻¹ * w.ord r' A' Y' := ord_le_iff.2 fun θ q => by
  obtain l | l := lt_or_ge (excMod θ (w.j Y) (w.x A)) r
  · grw [← le_ord (mul_pos p q), ← ENNReal.ofReal_mul (by positivity), mul_assoc, inv_mul_cancel_left₀ p.ne', h θ q l]
  · simp [ENNReal.ofReal_eq_zero.2 (mul_nonpos_of_nonneg_of_nonpos q.le (sub_nonpos.2 l))]

theorem ord_le_mul {c η : ℝ} (p : 0 < c) (e : 0 < η) (h : ∀ θ > 0, excMod θ (w.j Y) (w.x A) < r → excMod (c * θ) (w.j Y') (w.x A') + η ≤ r') :
    w.ord r A Y ≤ .ofReal (r / (c * η)) * w.ord r' A' Y' := ord_le_iff.2 fun θ q => by
  obtain l | l := lt_or_ge (excMod θ (w.j Y) (w.x A)) r
  · have n := excMod_nonneg (w.j Y) (w.x A) q.le
    have := n.trans_lt l
    grw [← le_ord (mul_pos p q), ← ENNReal.ofReal_mul (by positivity), ← le_sub_iff_add_le'.2 (h θ q l), ← n]
    exact ENNReal.ofReal_le_ofReal (le_of_eq (by field_simp; ring))
  · simp [ENNReal.ofReal_eq_zero.2 (mul_nonpos_of_nonneg_of_nonpos q.le (sub_nonpos.2 l))]

theorem ord_mono (h : r + exc Y' Y ≤ r') : w.ord r A Y ≤ w.ord r' A Y' := by
  refine (ord_le_ord (r' := r') (A' := A) (Y' := Y') one_pos fun θ p _ => ?_).trans (by simp)
  have d : exc (w.j Y') (w.j Y) = exc Y' Y := by simp
  rw [one_mul]; linarith [excMod_triangle (w.j Y') (w.j Y) (w.x A) p, reducedExcess_le_excess (w.j Y') (w.j Y) p]

@[simp] theorem ord_down {z : B.Pt} (w : z.fibre.Arc) : w.down.ord r A Y = w.ord r A (z.j Y) := rfl

end Fibre.Arc

theorem inf_eq_zero_iff : g ⊓ h = 0 ↔ ∀ w, h w ≠ 0 → g w = 0 := by
  simp only [funext_iff, Pi.inf_apply, Pi.zero_apply]
  exact forall_congr' fun w => (min_eq_bot (a := g w) (b := h w)).trans or_iff_not_imp_right

namespace Fibre.Order

theorem bot : B.Order a 0 := zero.mono zero_le

theorem test (l : r ≤ exc ⊤ A) : B.Order (.single (sys ⊤ A) (exc ⊤ A).toNNReal) (·.ord r A Y) := ord k.top le_top (by simp) l

theorem sum {s : Finset I} {a : I → Letters F} {g : I → B.Arc → ℝ≥0∞} (h : ∀ i ∈ s, B.Order (a i) (g i)) : B.Order (∑ i ∈ s, a i) (∑ i ∈ s, g i) := by
  induction s using Finset.cons_induction with
  | empty => exact zero
  | cons i s n ih => rw [Finset.sum_cons, Finset.sum_cons]; exact (h i (by simp)).add (ih fun j m => h j (by simp [m]))

theorem inf_add (x : B.Order a g) (y : B.Order b h) : B.Order (a + b) (g ⊓ h) := (x.mono le_self_add).inf (y.mono le_add_self)

theorem down (o : B.Order a h) (z : B.Pt) : z.fibre.Order a fun w => h w.down := by
  induction o with
  | zero => exact zero
  | sub n y r => exact sub (B := z.fibre) n ((z.j.mono y).trans (z.const n).ge) r
  | add _ _ x y => exact x.add y
  | smul t _ x => exact x.smul t
  | inf _ _ x y => exact x.inf y
  | mono _ l x => exact x.mono l
  | split p q _ x => exact x.split p q

end Fibre.Order

theorem Cell.Valid.isOrder {V : Polarised F} {Γ : Cell F} (v : Γ.Valid V) {B : Fibre V.const} (y : B.Rat) : B.Order Γ.letters (Γ.order y) := by
  induction Γ with
  | piece N A C r => exact .ord v.1 v.2.1 ((y.x.mono v.2.2.1).trans (y.const v.1).le) v.2.2.2.1
  | add _ _ p q => exact (p v.1).add (q v.2)
  | inf _ _ p q => exact (p v.1).inf_add (q v.2)
  | smul t _ p => exact (p v).smul t

variable [Complete F] {V : Hodge.Variety F}

namespace Letters.Finite

protected theorem zero : Letters.Finite V 0 := by simp [Letters.Finite]

protected theorem single {X} (h : V.Finite X) (t) : Letters.Finite V (.single X t) := fun _ m =>
  Finset.mem_singleton.1 (Finsupp.support_single_subset m) ▸ h

protected theorem add (x : a.Finite V) (y : b.Finite V) : (a + b).Finite V := fun X m => by
  classical exact (Finset.mem_union.1 (Finsupp.support_add m)).elim (x X) (y X)

protected theorem smul (x : a.Finite V) (t : ℝ≥0) : (t • a).Finite V := fun X m => x X (Finsupp.support_smul m)

protected theorem anti (x : b.Finite V) (l : a ≤ b) : a.Finite V := fun X m => x X (Finsupp.support_mono l m)

protected theorem sum {s : Finset I} {a : I → Letters F} (h : ∀ i ∈ s, (a i).Finite V) : (∑ i ∈ s, a i).Finite V :=
  Finset.sum_induction _ (Letters.Finite V) (fun _ _ => .add) .zero h

end Letters.Finite

theorem Cell.Valid.finite_letters {Γ : Cell F} (v : Γ.Valid V.toPolarised) : Γ.letters.Finite V := by
  induction Γ with
  | piece N A C r => exact .single v.2.2.2.2 _
  | add _ _ p q | inf _ _ p q => exact (p v.1).add (q v.2)
  | smul t _ p => exact (p v).smul t

end SteinbergRankThree.Gauss
