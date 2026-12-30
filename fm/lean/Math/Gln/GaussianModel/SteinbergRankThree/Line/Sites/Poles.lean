import Gln.GaussianModel.SteinbergRankThree.Line.Sites.VanishingOrders
import Gln.GaussianModel.MaassForms.Line.Sites.Poles

noncomputable section
namespace SteinbergRankThree.Line
open GaussianFoundations.Ideles (Place pnorm pnorm_pos one_lt_pnorm one_lt_pnorm')
open Maass Filter Topology
set_option linter.unusedSectionVars false
variable {K : Type} [Field K] [NumberField K] {v : Place K} {σ : Scale} {m r : σ → ℤ} {w : ℝ} {ι κ : σ → Type}

export Maass.Line (Slots slotsEquiv card_slots)

theorem IsLevel.of_le (h : IsLevel v σ m) {j : ℤ} (l : ∀ᶠ i in σ.𝒰, r i ≤ m i + j) (t : Tendsto r σ.𝒰 atTop) : IsLevel v σ r :=
  ⟨t, (h.poly.mul (.const (pnorm v ^ j.toNat))).mono (l.mono fun i l => by rw [← pow_add]; exact Nat.pow_le_pow_right (one_lt_pnorm v).le (by omega))⟩

theorem IsLevel.of_eq (h : IsLevel v σ m) {j : ℤ} (e : ∀ᶠ i in σ.𝒰, r i = m i + j) : IsLevel v σ r :=
  h.of_le (e.mono fun _ => le_of_eq) ((h.tendsto.atTop_add (tendsto_const_nhds (x := j))).congr' (EventuallyEq.symm e))

theorem IsLevel.add (h : IsLevel v σ m) (j : ℤ) : IsLevel v σ fun i => m i + j := h.of_eq (.of_forall fun _ => rfl)

theorem IsLevel.poly_of_tendsto (h : IsLevel v σ r) {d : σ → ℕ} (t : Tendsto (fun i => d i / ((pnorm v : ℝ) ^ r i * σ.N i)) σ.𝒰 (𝓝 w)) : σ.Poly d := by
  obtain ⟨C, l⟩ := exists_nat_gt w
  refine ((Scale.Poly.const C).mul (h.poly.mul .N)).mono ?_
  filter_upwards [t.eventually_le_const l, h.tendsto.eventually_ge_atTop 0] with i l p
  have := pnorm_pos v; have := σ.N_pos i
  lift r i to ℕ using p with n
  rw [div_le_iff₀ (by positivity)] at l; exact_mod_cast l

theorem IsLevel.poly_slots (h : IsLevel v σ r) (D : Div v) : σ.Poly fun i => Fintype.card (Slots (orders (r i) (σ.N i) D)) := by
  simpa only [card_slots] using h.poly_of_tendsto (tendsto_degree_orders h.tendsto D)

theorem exists_isLevel : ∃ m, IsLevel v σ m := by
  obtain ⟨m, t, h⟩ := σ.exists_slow fun m => σ.tendsto_N.eventually_ge_atTop (pnorm v ^ m)
  exact ⟨(m ·), tendsto_natCast_atTop_atTop.comp t, Scale.Poly.N.mono h⟩

namespace Poles

def ofDivisor (h : IsLevel v σ r) (D : Div v) : Poles v r D.mass fun i => Slots (orders (r i) (σ.N i) D) where
  order i := orders (r i) (σ.N i) D
  coord _ := .subtype _
  mem_range := by simp
  bounded :=
    let ⟨C, l⟩ := exists_orders_le D
    ⟨_, C, hasCompactSupport_div D, .of_forall fun i a z =>
      ⟨(of_orders_ne_zero z).1, subset_tsupport D (of_orders_ne_zero z).2.ne', by simpa using l (r i) (σ.N i) 1 a⟩⟩
  even ε p := by
    obtain ⟨n, e⟩ := exists_degree_filter_orders D p
    filter_upwards [eventually_ge_atTop n] with j l
    filter_upwards [σ.tendsto_N.eventually_ge_atTop n, h.tendsto.eventually_ge_atTop j] with i x y
    simpa only [one_smul] using e j l _ x _ y 1

variable (v) in
def _root_.SteinbergRankThree.Line.standardOrder (r : ℤ) (d : ℕ) : K →₀ ℕ := ∑ c ∈ centres v 0 r, .single c d

open Classical in
theorem _root_.SteinbergRankThree.Line.standardOrder_apply (r d a) : standardOrder v r d a = if a ∈ centres v 0 r then d else 0 := by
  simp [standardOrder, Finsupp.single_apply]

theorem _root_.SteinbergRankThree.Line.degree_standardOrder (r d) : (standardOrder v r d).degree = pnorm v ^ r.toNat * d := by simp [standardOrder, card_centres]

open Classical in
theorem _root_.SteinbergRankThree.Line.degree_filter_standardOrder {j r : ℤ} {c} (p : 0 ≤ j) (l : j ≤ r) (m : c ∈ disc v r) (d) :
    (((standardOrder v r d).filter (· - c ∈ disc v j)).degree : ℕ) = (pnorm v : ℝ) ^ j * d := by
  have this a : ((Finsupp.single a d).filter (· - c ∈ disc v j)).degree = if a - c ∈ disc v j then d else 0 := by split <;> simp [*]
  simp only [standardOrder, Finsupp.filter_sum, map_sum, this, ← Finset.sum_filter, Finset.sum_const, smul_eq_mul, Nat.cast_mul]
  rw [card_filter_centres p l m, cast_card_centres p, zpow_zero, div_one]

def standard (h : IsLevel v σ r) {d : σ → ℕ} (t : Tendsto (fun i => (d i / σ.N i : ℝ)) σ.𝒰 (𝓝 w)) :
    Poles v r w fun i => Slots (standardOrder v (r i) (d i)) where
  order i := standardOrder v (r i) (d i)
  coord _ := .subtype _
  mem_range := by simp
  bounded := by
    obtain ⟨C, l⟩ := exists_nat_gt w
    obtain ⟨S, c, k⟩ := exists_compact_centres v
    refine ⟨S, C, c, ?_⟩
    filter_upwards [t.eventually_le_const l] with i l a
    rw [standardOrder_apply]; split; swap; · simp
    exact fun _ => ⟨mem_disc_of_centre ‹_›, k _ _ ‹_›, mod_cast (div_le_iff₀ (Nat.cast_pos.2 (σ.N_pos i))).1 l⟩
  even ε p := .of_forall fun j => by
    filter_upwards [t.eventually (Metric.closedBall_mem_nhds w p), h.tendsto.eventually_ge_atTop j] with i x l c m
    rw [degree_filter_standardOrder (by simp) l m, ← zpow_natCast, mul_div_mul_left _ _ (zpow_pos (pnorm_pos v) _).ne']; exact x

variable (P : Poles v r w ι)

def reindex (e : ∀ i, κ i ≃ ι i) : Poles v r w κ where
  order := P.order
  coord i := (e i).toEmbedding.trans (P.coord i)
  mem_range {i _ _} := (e i).surjective.exists.symm.trans P.mem_range
  bounded := P.bounded
  even := P.even

def equivSlots (i) : ι i ≃ Slots (P.order i) := .ofBijective (fun u => ⟨P.coord i u, P.mem_range.1 ⟨u, rfl⟩⟩)
  ⟨fun _ _ h => (P.coord i).injective congr($h.1), fun p => (P.mem_range.2 p.2).imp fun _ h => Subtype.ext h⟩

@[simp] theorem ofDivisor_order (h : IsLevel v σ r) (D i) : (ofDivisor h D).order i = orders (r i) (σ.N i) D := rfl
@[simp] theorem ofDivisor_coord (h : IsLevel v σ r) (D i u) : (ofDivisor h D).coord i u = u.1 := rfl
@[simp] theorem standard_order (h : IsLevel v σ r) {d} (t i) : (standard (w := w) h (d := d) t).order i = standardOrder v (r i) (d i) := rfl
@[simp] theorem standard_coord (h : IsLevel v σ r) {d} (t i u) : (standard (w := w) h (d := d) t).coord i u = u.1 := rfl
@[simp] theorem reindex_order (e : ∀ i, κ i ≃ ι i) : (P.reindex e).order = P.order := rfl
@[simp] theorem reindex_coord (e : ∀ i, κ i ≃ ι i) (i u) : (P.reindex e).coord i u = P.coord i (e i u) := rfl
@[simp] theorem coe_equivSlots (i u) : (P.equivSlots i u).1 = P.coord i u := rfl

theorem tendsto_degree (h : Tendsto r σ.𝒰 atTop) : Tendsto (fun i => ((P.order i).degree : ℕ) / ((pnorm v : ℝ) ^ r i * σ.N i)) σ.𝒰 (𝓝 w) := by
  classical
  refine Metric.nhds_basis_closedBall.tendsto_right_iff.2 fun ε p => ?_
  obtain ⟨j, e⟩ := (P.even ε p).exists
  obtain ⟨K, C, -, b⟩ := P.bounded
  filter_upwards [e, b, h.eventually_ge_atTop j] with i e b l
  have := pnorm_pos v
  convert (convex_closedBall w ε).sum_mem (t := centres v j (r i)) (w := fun _ => (pnorm v : ℝ) ^ j / (pnorm v : ℝ) ^ r i) (fun _ _ => by positivity) ?_
    fun c m => e c (mem_disc_of_centre m) using 1
  · conv_lhs => rw [← sum_filter_centres j fun a z => (b a z).1, map_sum, Nat.cast_sum, Finset.sum_div]
    congr with c; rw [smul_eq_mul]; field_simp
  · rw [Finset.sum_const, nsmul_eq_mul, cast_card_centres l]; field_simp; norm_cast

include P
theorem finite (i) : Finite (ι i) := .of_equiv _ (P.equivSlots i).symm

variable [∀ i, Fintype (ι i)]

theorem card_eq (i) : Fintype.card (ι i) = (P.order i).degree := (Fintype.card_congr (P.equivSlots i)).trans (card_slots _)

theorem tendsto_card (h : Tendsto r σ.𝒰 atTop) : Tendsto (fun i => Fintype.card (ι i) / ((pnorm v : ℝ) ^ r i * σ.N i)) σ.𝒰 (𝓝 w) := by
  simpa only [P.card_eq] using P.tendsto_degree h

theorem poly (h : IsLevel v σ r) : σ.Poly fun i => Fintype.card (ι i) := h.poly_of_tendsto (P.tendsto_card h.tendsto)

end Poles
end SteinbergRankThree.Line
