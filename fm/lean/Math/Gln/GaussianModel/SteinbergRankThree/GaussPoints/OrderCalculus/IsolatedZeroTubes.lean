import Gln.GaussianModel.SteinbergRankThree.GaussPoints.OrderCalculus.Bezout
import Gln.GaussianModel.SteinbergRankThree.GaussPoints.OrderCalculus.Separation
import Gln.GaussianModel.SteinbergRankThree.GaussPoints.PointTypes.BlockRanks

noncomputable section
namespace SteinbergRankThree.Gauss
open GaussianFoundations GaussianFoundations.Galois Lin.Sub Maass Filter Topology RankTwoForms RankTwoForms.ValuedField Hodge
open scoped ENNReal NNReal
open Fibre Finset

variable {I : Type*}

def most (s : ℕ → Finset I) : Filter I where
  sets := {T | ∀ ε > (0 : ℝ), ∀ᶠ n in atTop, ((s n : Set I) \ T).ncard ≤ ε * #(s n)}
  univ_sets ε p := .of_forall fun n => by simp; positivity
  sets_of_superset h l ε p := (h ε p).mono fun n => le_trans (mod_cast Set.ncard_le_ncard (Set.sdiff_subset_sdiff_right l))
  inter_sets {T R} h k ε p := by
    filter_upwards [h _ (half_pos p), k _ (half_pos p)] with n a b
    grw [Set.sdiff_inter, Set.ncard_union_le, Nat.cast_add]; linarith

theorem eventually_most {s : ℕ → Finset I} {P : I → Prop} [DecidablePred P] :
    (∀ᶠ i in most s, P i) ↔ ∀ ε > (0 : ℝ), ∀ᶠ n in atTop, #{i ∈ s n | ¬P i} ≤ ε * #(s n) := by
  simp only [← Set.ncard_coe_finset (filter ..), coe_filter]; rfl

theorem most_neBot {s : ℕ → Finset I} (h : ∃ᶠ n in atTop, (s n).Nonempty) : (most s).NeBot := ⟨fun e => by
  obtain ⟨n, p, l⟩ := (h.and_eventually (eventually_most.1 (eventually_false_iff_eq_bot.2 e) _ one_half_pos)).exists
  have : (0 : ℝ) < #(s n) := mod_cast p.card_pos
  simp at l; linarith⟩

variable {F : Lin} [Tensor F] [Complete F] {V : Hodge.Variety F} {M : Multiplicity V} {B : Fibre V.const} {A : F.Sub Unit} {δ δ' : ℝ} {d : Letters F}

theorem Multiplicity.Fills.add_le {Δ : Cell F} {m} (fills : M.Fills Δ m) (v : Δ.Valid V.toPolarised) (pk : B.HasPackings) {z z' : B.Pt}
    (l : z.type ≤ z'.type) {a b φ χ} (fin : a.Finite V) (top : B.Order a ⊤) (o : B.Order b φ) (p : B.Order a χ) (le : b + Δ.letters ≤ a)
    (x : ∀ w : z.fibre.Arc, φ w.down + Δ.order z.rat w ≤ χ w.down) (y : ∀ w : z'.fibre.Arc, Δ.order z'.rat w ≠ 0 → φ w.down = 0) :
    M.mult a φ + m ≤ M.mult a χ := by
  have oa := o.mono (le_self_add.trans le)
  have sum (z : B.Pt) := ((o.down z).add (v.isOrder z.rat)).mono le
  have h₁ := M.mult_mono fin (sum z) (p.down z) x
  have h₂ := M.specialise fin top o v le (pk.leOn l _)
  have h₃ := M.add_le_of_disjoint fin (o.down z') (v.isOrder z'.rat) (sum z') le (inf_eq_zero_iff.2 y) (fun _ => le_self_add) fun _ => le_add_self
  rw [M.extend z fin p] at h₁
  simp only [Pi.top_apply, top_inf_eq] at h₂
  rw [M.extend z' fin oa] at h₃
  linarith [fills _ z'.rat a fin (le_add_self.trans le), show M.mult a (_ + _) ≤ _ from h₂.trans h₁]

namespace Multiplicity.HasCells
variable (cells : M.HasCells) (pk : B.HasPackings) (fd : d.Finite V) (od : ∀ y : B.Rat, B.Order d (·.ord δ' A (y.x A))) (lt : δ < δ')
include cells pk fd od lt

theorem exists_card_le_of_jump {A' : F.Sub Unit} (fin : V.Finite (sys ⊤ A')) (Y) (r : ℝ) {η : ℝ} (p : 0 < η) (C : ℝ) : ∃ K : ℝ,
    ∀ (s : Finset I) (y : I → B.Rat) (τ : ℝ≥0) (a b : Letters F), τ ∈ Set.Ioc 0 1 → a.Finite V → b.Finite V → ‖a.cls V‖ ≤ C →
      B.Isolated a b s (fun i => τ • (·.ord δ' A ((y i).x A))) →
      (∀ i ∈ s, ∃ z z' : B.Pt, z.gap (y i) A ≤ δ ∧ z.type ≤ z'.type ∧ z.type (A', Y) + η ≤ r ∧ r + η ≤ z'.type (A', Y)) → τ * #s ≤ K := by
  classical
  obtain ⟨Δ, m, pm, v, fills, near⟩ := cells.cell {A, A'} (lt_min p (sub_pos.2 lt))
  refine ⟨(2 * ‖(letter A').cls V‖ + (C + 1 + (‖d.cls V‖ + ‖Δ.letters.cls V‖))) ^ 2 / m, fun s y τ a b ⟨pτ, lτ⟩ fa fb norm iso bad => ?_⟩
  obtain ⟨t, pt, small⟩ := exists_pos_mul_lt one_pos ‖b.cls V‖
  lift t to ℝ≥0 using pt.le
  let c := (2 : ℝ≥0) • letter A' + (a + t • b + τ • (d + Δ.letters))
  have fc : c.Finite V := .add (.smul (.single fin _) _) ((fa.add (fb.smul _)).add ((fd.add v.finite_letters).smul _))
  let φ (j : ℕ) : B.Arc → ℝ≥0∞ := (j * τ) • (·.ord r A' Y)
  let n := ⌈τ⁻¹⌉₊
  have oφ {j} (l : j ≤ n) : B.Order ((2 : ℝ≥0) • letter A') (φ j) := ((order_test fin r Y).smul _).mono fun X => mul_le_mul_left (by
    grw [l, (Nat.ceil_lt_add_one (zero_le (a := τ⁻¹))).le, add_mul, inv_mul_cancel₀ pτ.ne', lτ]; norm_num) _
  have oc {j} (l : j ≤ n) : B.Order c (φ j) := (oφ l).mono le_self_add
  have succ (j) : φ (j + 1) = φ j + τ • (·.ord r A' Y) := by simp [φ, add_mul, add_smul]
  have og (i) : B.Order (τ • (d + Δ.letters)) (τ • (·.ord δ' A ((y i).x A))) := ((od _).mono le_self_add).smul τ
  have step (j) (l : j < n) : #s * (τ ^ 2 * m) ≤ M.mult c (φ (j + 1)) - M.mult c (φ j) := by
    refine le_trans ?_ (M.sum_layer_le fc iso (fun i _ => og i) (t := t) pt (oφ l.le) (oc (j := j + 1) l) (succ j ▸ fun _ => le_self_add) (add_assoc ..).le)
    rw [← nsmul_eq_mul]; refine card_nsmul_le_sum _ _ _ fun i mem => le_sub_iff_add_le'.2 ?_
    obtain ⟨z, z', g, le, lo, hi⟩ := bad i mem
    refine (fills.scale v pτ).add_le v pk le fc ((order_top fin).mono (le_trans (by rw [two_smul]; exact le_self_add) le_self_add)) (oφ l.le)
      ((oc l).inf ((oφ l.le).add ((og i).mono le_add_self))) (add_le_add le_rfl (le_trans (by rw [smul_add]; exact le_add_self) le_add_self)) (fun w => ?_) fun w h => ?_
    · rw [succ]
      have x := (near _ z.rat w A' (by simp)).trans (w.ord_le_down (r := r) (Y := Y) (by linarith [min_le_left η (δ' - δ)]))
      have y := (near _ z.rat w A (by simp)).trans (w.ord_le_down (r := δ') (Y := (y i).x A) (by linarith [min_le_right η (δ' - δ)]))
      exact le_inf (add_le_add le_rfl (mul_le_mul_right x _)) (add_le_add le_rfl (mul_le_mul_right y _))
    · have x : w.centre.gap z'.rat A' < min η (δ' - δ) := Arc.ord_ne_zero.1 fun e => h (by
        simp [Cell.order, nonpos_iff_eq_zero.1 ((near _ z'.rat w A' (by simp)).trans e.le)])
      have : w.down.ord r A' Y = 0 := Arc.ord_eq_zero.2 (by
        change _ ≤ (z'.down w.centre).type (A', Y); linarith [(abs_le.1 (z'.abs_type_down_sub A' Y w.centre)).1, min_le_left η (δ' - δ)])
      simp only [φ, Pi.smul_apply, this, smul_zero]
  have sum := sum_le_sum fun j m => step j (mem_range.1 m)
  rw [sum_range_sub fun j => M.mult c (φ j), sum_const, card_range, nsmul_eq_mul] at sum
  have size : ‖c.cls V‖ ≤ 2 * ‖(letter A').cls V‖ + (C + 1 + (‖d.cls V‖ + ‖Δ.letters.cls V‖)) := by
    simp only [c, map_add, map_smul]
    refine norm_add_le_of_le ?_ (norm_add_le_of_le (norm_add_le_of_le (by linarith) ?_) ?_) <;> rw [NNReal.smul_def, norm_smul, NNReal.norm_eq]
    · simp
    · linarith
    · exact (mul_le_of_le_one_left (norm_nonneg _) (mod_cast lτ)).trans (norm_add_le ..)
  have one : (1 : ℝ) ≤ n * τ := mod_cast (inv_le_iff_one_le_mul₀ pτ).1 (Nat.le_ceil _)
  grw [le_div_iff₀ pm, ← size]
  have := le_mul_of_one_le_left (show 0 ≤ τ * #s * m by positivity) one
  linarith [M.le_volume fc (oc le_rfl), M.mult_nonneg fc (oc n.zero_le), le_of_abs_le (abs_dot_le (c.cls V) (c.cls V))]

theorem exists_card_le (t : B.Test) {ε : ℝ} (p : 0 < ε) (C : ℝ) : ∃ K : ℝ,
    ∀ (s : Finset I) (y : I → B.Rat) (τ : ℝ≥0) (a b : Letters F), τ ∈ Set.Ioc 0 1 → a.Finite V → b.Finite V → ‖a.cls V‖ ≤ C →
      B.Isolated a b s (fun i => τ • (·.ord δ' A ((y i).x A))) →
      (∀ i ∈ s, ∃ z z' : B.Pt, z.gap (y i) A ≤ δ ∧ z.type ≤ z'.type ∧ z.type t + ε < z'.type t) → τ * #s ≤ K := by
  classical
  obtain ⟨η, rfl⟩ : ∃ η, ε = 5 * η := ⟨ε / 5, by ring⟩
  have p : 0 < η := by linarith
  obtain ⟨A', fin, e⟩ := cells.dense.exists_dist_lt t.1 p
  choose K h using fun j : ℕ => cells.exists_card_le_of_jump (I := I) pk fd od lt fin t.2 (j * η + η) p C
  refine ⟨∑ j ∈ range (⌈1 / η⌉₊ + 1), K j, fun s y τ a b l fa fb norm ⟨g, G, o, d, iso⟩ bad => ?_⟩
  have : s ⊆ (range (⌈1 / η⌉₊ + 1)).biUnion fun j => {i ∈ s | ∃ z z' : B.Pt, z.gap (y i) A ≤ δ ∧ z.type ≤ z'.type ∧
      z.type (A', t.2) + η ≤ j * η + η ∧ j * η + η + η ≤ z'.type (A', t.2)} := fun i m => by
    obtain ⟨z, z', g, le, lt⟩ := bad i m
    have x := (div_le_iff₀ p).1 (Nat.le_ceil (z.type (A', t.2) / η))
    have y := mul_lt_mul_of_pos_right (Nat.ceil_lt_add_one (div_nonneg (z.type_mem (A', t.2)).1 p.le)) p
    rw [add_mul, div_mul_cancel₀ _ p.ne'] at y
    refine mem_biUnion.2 ⟨⌈z.type (A', t.2) / η⌉₊, mem_range_succ_iff.2 (by grw [(z.type_mem _).2]), mem_filter.2 ⟨m, z, z', g, le, by linarith, ?_⟩⟩
    linarith [(abs_le.1 (z.abs_type_sub t.1 A' t.2)).1, (abs_le.1 (z'.abs_type_sub t.1 A' t.2)).2]
  grw [card_le_card this, card_biUnion_le, Nat.cast_sum, mul_sum]
  exact sum_le_sum fun j _ => h j _ y τ a b l fa fb norm ⟨g, G, o, d.mono (coe_subset.2 (filter_subset ..)), fun i m => iso i (mem_filter.1 m).1⟩
    fun i m => (mem_filter.1 m).2

theorem steady {s : ℕ → Finset I} {y : I → B.Rat} {τ : ℕ → ℝ≥0} {C : ℝ} (many : Tendsto (fun n => (τ n * #(s n) : ℝ)) atTop atTop)
    (iso : ∀ᶠ n in atTop, τ n ≤ 1 ∧ ∃ a b : Letters F, a.Finite V ∧ b.Finite V ∧ ‖a.cls V‖ ≤ C ∧
      B.Isolated a b (s n) fun i => τ n • (·.ord δ' A ((y i).x A))) : Steady ((most s).map y) A δ := fun t ε p => by
  classical
  obtain ⟨K, h⟩ := cells.exists_card_le (I := I) pk fd od lt t p C
  rw [eventually_map, eventually_most]; intro η q
  filter_upwards [iso, many.eventually_ge_atTop (K / η), many.eventually_gt_atTop 0]
  rintro n ⟨l, a, b, fa, fb, norm, g, G, o, d, iso⟩ big pos
  have pτ : (0 : ℝ) < τ n := pos_of_mul_pos_left pos (by positivity)
  refine le_of_mul_le_mul_left ((h _ y (τ n) a b ⟨pτ, l⟩ fa fb norm
    ⟨g, G, o, d.mono (coe_subset.2 (filter_subset ..)), fun i m => iso i (mem_filter.1 m).1⟩ fun i m => ?_).trans ?_) pτ
  · simpa using (mem_filter.1 m).2
  · linarith [(div_le_iff₀ q).1 big]

end Multiplicity.HasCells
end SteinbergRankThree.Gauss
