import Gln.GaussianModel.MaassForms.Line.Sites.VanishingOrders

noncomputable section
namespace Maass.Line
open Adelic Filter Topology
set_option linter.unusedSectionVars false
variable {ℓ : ℕ} [Fact ℓ.Prime] {σ : Scale} {m r : σ → ℤ} {w : ℝ} {ι κ : σ → Type}

abbrev Slots {α : Type} (n : α →₀ ℕ) := {p : α × ℕ // p.2 < n p.1}

def slotsEquiv {α : Type} (n : α →₀ ℕ) : Slots n ≃ Σ a : n.support, Fin (n a) where
  toFun p := ⟨⟨p.1.1, Finsupp.mem_support_iff.2 (Nat.ne_zero_of_lt p.2)⟩, p.1.2, p.2⟩
  invFun p := ⟨(p.1, p.2), p.2.2⟩

instance fintypeSlots {α : Type} (n : α →₀ ℕ) : Fintype (Slots n) := .ofEquiv _ (slotsEquiv n).symm

@[simp] theorem card_slots {α : Type} (n : α →₀ ℕ) : Fintype.card (Slots n) = n.degree := by
  simpa [Fintype.card_congr (slotsEquiv n)] using! n.support.sum_attach n

theorem IsLevel.of_le (h : IsLevel ℓ σ m) {j : ℤ} (l : ∀ᶠ i in σ.𝒰, r i ≤ m i + j) (t : Tendsto r σ.𝒰 atTop) : IsLevel ℓ σ r :=
  ⟨t, (h.poly.mul (.const (ℓ ^ j.toNat))).mono (l.mono fun i l => by rw [← pow_add]; exact Nat.pow_le_pow_right (NeZero.pos ℓ) (by omega))⟩

theorem IsLevel.of_eq (h : IsLevel ℓ σ m) {j : ℤ} (e : ∀ᶠ i in σ.𝒰, r i = m i + j) : IsLevel ℓ σ r :=
  h.of_le (e.mono fun _ => le_of_eq) ((h.tendsto.atTop_add (tendsto_const_nhds (x := j))).congr' (EventuallyEq.symm e))

theorem IsLevel.add (h : IsLevel ℓ σ m) (j : ℤ) : IsLevel ℓ σ fun i => m i + j := h.of_eq (.of_forall fun _ => rfl)

theorem IsLevel.poly_of_tendsto (h : IsLevel ℓ σ r) {d : σ → ℕ} (t : Tendsto (fun i => d i / ((ℓ : ℝ) ^ (2 * r i) * σ.N i)) σ.𝒰 (𝓝 w)) : σ.Poly d := by
  obtain ⟨C, l⟩ := exists_nat_gt w
  refine ((Scale.Poly.const C).mul ((h.poly.pow 2).mul .N)).mono ?_
  filter_upwards [t.eventually_le_const l, h.tendsto.eventually_ge_atTop 0] with i l p
  have := prime_pos (ℓ := ℓ); have := σ.N_pos i
  lift r i to ℕ using p with n
  rw [div_le_iff₀ (by positivity), zpow_mul'] at l; exact_mod_cast l

theorem IsLevel.poly_slots (h : IsLevel ℓ σ r) (D : Div ℓ) : σ.Poly fun i => Fintype.card (Slots (orders (r i) (σ.N i) D)) := by
  simpa only [card_slots] using h.poly_of_tendsto (tendsto_degree_orders h.tendsto D)

theorem exists_isLevel : ∃ m, IsLevel ℓ σ m := by
  obtain ⟨m, t, h⟩ := σ.exists_slow fun m => σ.tendsto_N.eventually_ge_atTop (ℓ ^ m)
  exact ⟨(m ·), tendsto_natCast_atTop_atTop.comp t, Scale.Poly.N.mono h⟩

namespace Poles

def ofDivisor (h : IsLevel ℓ σ r) (D : Div ℓ) : Poles ℓ r D.mass fun i => Slots (orders (r i) (σ.N i) D) where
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

variable (ℓ) in
def _root_.Maass.Line.standardOrder (r : ℤ) (d : ℕ) : (Fin 2 → ℚ) →₀ ℕ := ∑ c ∈ centres ℓ 0 r, .single c d

theorem _root_.Maass.Line.standardOrder_apply (r d a) : standardOrder ℓ r d a = if a ∈ centres ℓ 0 r then d else 0 := by
  simp [standardOrder, Finsupp.single_apply]

theorem _root_.Maass.Line.degree_standardOrder (r d) : (standardOrder ℓ r d).degree = ℓ ^ (2 * r.toNat) * d := by simp [standardOrder, card_centres]

open Classical in
theorem _root_.Maass.Line.degree_filter_standardOrder {j r : ℤ} {c} (p : 0 ≤ j) (l : j ≤ r) (m : c ∈ disc ℓ r) (d) :
    (((standardOrder ℓ r d).filter (· - c ∈ disc ℓ j)).degree : ℕ) = (ℓ : ℝ) ^ (2 * j) * d := by
  have this a : ((Finsupp.single a d).filter (· - c ∈ disc ℓ j)).degree = if a - c ∈ disc ℓ j then d else 0 := by split <;> simp [*]
  simp only [standardOrder, Finsupp.filter_sum, map_sum, this, ← Finset.sum_filter, Finset.sum_const, smul_eq_mul, Nat.cast_mul]
  rw [← ncard_sites_square p (addr ℓ c), ← Set.ncard_coe_finset, ← Set.ncard_image_of_injective _ (add_right_injective (-c))]
  congr 3; ext a
  simpa +contextual [mem_centres_zero (p.trans l), and_comm] using fun k _ => add_mem m (disc_mono l k)

def standard (h : IsLevel ℓ σ r) {d : σ → ℕ} (t : Tendsto (fun i => (d i / σ.N i : ℝ)) σ.𝒰 (𝓝 w)) :
    Poles ℓ r w fun i => Slots (standardOrder ℓ (r i) (d i)) where
  order i := standardOrder ℓ (r i) (d i)
  coord _ := .subtype _
  mem_range := by simp
  bounded := by
    obtain ⟨C, l⟩ := exists_nat_gt w
    refine ⟨_, C, isCompact_closure_square, ?_⟩
    filter_upwards [t.eventually_le_const l, h.tendsto.eventually_ge_atTop 0] with i l p a
    rw [standardOrder_apply]; split; swap; · simp
    obtain ⟨x, y⟩ := (mem_centres_zero p).1 ‹_›
    exact fun _ => ⟨x, subset_closure y, mod_cast (div_le_iff₀ (Nat.cast_pos.2 (σ.N_pos i))).1 l⟩
  even ε p := .of_forall fun j => by
    filter_upwards [t.eventually (Metric.closedBall_mem_nhds w p), h.tendsto.eventually_ge_atTop j] with i x l c m
    rw [degree_filter_standardOrder (by simp) l m, ← zpow_natCast, Nat.cast_mul, Nat.cast_two, mul_div_mul_left _ _ (zpow_pos prime_pos _).ne']; exact x

variable (P : Poles ℓ r w ι)

def reindex (e : ∀ i, κ i ≃ ι i) : Poles ℓ r w κ where
  order := P.order
  coord i := (e i).toEmbedding.trans (P.coord i)
  mem_range {i _ _} := (e i).surjective.exists.symm.trans P.mem_range
  bounded := P.bounded
  even := P.even

def equivSlots (i) : ι i ≃ Slots (P.order i) := .ofBijective (fun u => ⟨P.coord i u, P.mem_range.1 ⟨u, rfl⟩⟩)
  ⟨fun _ _ h => (P.coord i).injective congr($h.1), fun p => (P.mem_range.2 p.2).imp fun _ h => Subtype.ext h⟩

@[simp] theorem ofDivisor_order (h : IsLevel ℓ σ r) (D i) : (ofDivisor h D).order i = orders (r i) (σ.N i) D := rfl
@[simp] theorem ofDivisor_coord (h : IsLevel ℓ σ r) (D i u) : (ofDivisor h D).coord i u = u.1 := rfl
@[simp] theorem standard_order (h : IsLevel ℓ σ r) {d} (t i) : (standard (w := w) h (d := d) t).order i = standardOrder ℓ (r i) (d i) := rfl
@[simp] theorem standard_coord (h : IsLevel ℓ σ r) {d} (t i u) : (standard (w := w) h (d := d) t).coord i u = u.1 := rfl
@[simp] theorem reindex_order (e : ∀ i, κ i ≃ ι i) : (P.reindex e).order = P.order := rfl
@[simp] theorem reindex_coord (e : ∀ i, κ i ≃ ι i) (i u) : (P.reindex e).coord i u = P.coord i (e i u) := rfl
@[simp] theorem coe_equivSlots (i u) : (P.equivSlots i u).1 = P.coord i u := rfl

theorem tendsto_degree (h : Tendsto r σ.𝒰 atTop) : Tendsto (fun i => ((P.order i).degree : ℕ) / ((ℓ : ℝ) ^ (2 * r i) * σ.N i)) σ.𝒰 (𝓝 w) := by
  classical
  refine Metric.nhds_basis_closedBall.tendsto_right_iff.2 fun ε p => ?_
  obtain ⟨j, e⟩ := (P.even ε p).exists
  obtain ⟨K, C, -, b⟩ := P.bounded
  filter_upwards [e, b, h.eventually_ge_atTop j] with i e b l
  have := prime_pos (ℓ := ℓ)
  convert (convex_closedBall w ε).sum_mem (t := centres ℓ j (r i)) (w := fun _ => (ℓ : ℝ) ^ (2 * j) / (ℓ : ℝ) ^ (2 * r i)) (fun _ _ => by positivity) ?_
    fun c m => e c (mem_disc_of_centre m) using 1
  · conv_lhs => rw [← sum_filter_centres j fun a z => (b a z).1, map_sum, Nat.cast_sum, Finset.sum_div]
    congr with c; rw [smul_eq_mul]; field_simp
  · rw [Finset.sum_const, nsmul_eq_mul, cast_card_centres l]; field_simp; norm_cast

include P
theorem finite (i) : Finite (ι i) := .of_equiv _ (P.equivSlots i).symm

variable [∀ i, Fintype (ι i)]

theorem card_eq (i) : Fintype.card (ι i) = (P.order i).degree := (Fintype.card_congr (P.equivSlots i)).trans (card_slots _)

theorem tendsto_card (h : Tendsto r σ.𝒰 atTop) : Tendsto (fun i => Fintype.card (ι i) / ((ℓ : ℝ) ^ (2 * r i) * σ.N i)) σ.𝒰 (𝓝 w) := by
  simpa only [P.card_eq] using P.tendsto_degree h

theorem poly (h : IsLevel ℓ σ r) : σ.Poly fun i => Fintype.card (ι i) := h.poly_of_tendsto (P.tendsto_card h.tendsto)

end Poles
end Maass.Line
