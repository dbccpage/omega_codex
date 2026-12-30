import Gln.GaussianModel.TensorProducts.Windows.Period.Basic
import Gln.GaussianModel.FormsAsCovers.SheafTests.Tubes.Basic

noncomputable section
namespace GaussianTensorProducts.Window.Period
open Grand Grand.𝔸 MeasureTheory Set Filter Topology Module
open FormsAsCovers.Boundary
open FormsAsCovers.Tube (diag finite_diag_mem)

theorem measure_eq_card {X W : Type} [MeasurableSpace X] {μ : Measure X} (A : Finset W) (K : W → Set X) {S T : Set X} (m : ∀ w, MeasurableSet (K w))
    (d : ∀ {x v w}, x ∈ K v → x ∈ K w → v = w) (sub : ∀ w ∈ A, K w ⊆ S) (cover : ∀ᵐ x ∂μ, x ∈ S → ∃ w ∈ A, x ∈ K w) (e : ∀ w ∈ A, μ (K w) = μ T) :
    μ.real S = A.card * μ.real T := by
  have : μ S = μ (⋃ w ∈ A, K w) := (measure_mono_ae (cover.mono fun x h o => let ⟨_, a, b⟩ := h o; mem_biUnion a b)).antisymm (measure_mono (iUnion₂_subset sub))
  rw [measure_biUnion_finset (fun v _ w _ ne => disjoint_left.2 fun x a b => ne (d a b)) fun w _ => m w, Finset.sum_congr rfl e] at this
  simp [Measure.real, this]

variable {n p k j : ℕ} {c : Chain n} {a b r s L : ℝ} {x y : Fin n → 𝔸} {v w : Fin n → ZMod p} {m : Fin n → ℤ}

variable (p) in
def red : (Fin n → ℤ) →+ Fin n → ZMod p := (Int.castAddHom _).compLeft _

@[simp] theorem red_apply (i) : red p m i = m i := rfl

theorem red_surjective : Function.Surjective (red (n := n) p) := ZMod.intCast_surjective.comp_left

def Res (x : Fin n → 𝔸) (w : Fin n → ZMod p) : Prop := ∃ m, red p m = w ∧ finite (x - diag m) ∈ lattice (Fin n) p

theorem diag_mem_iff : finite (diag m) ∈ lattice (Fin n) p ↔ red p m = 0 := by
  rw [FormsAsCovers.Tube.diag_eq, finite_rat, ratToFinite_mem_lattice, funext_iff]
  refine forall_congr' fun i => ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).trans (exists_congr fun _ => ?_)).symm
  rw [eq_comm]; norm_cast

theorem res_diag : Res (diag m) (red p m) := ⟨m, rfl, by simp⟩

theorem res_zero_iff : Res x (0 : Fin n → ZMod p) ↔ finite x ∈ lattice (Fin n) p :=
  ⟨fun ⟨_, a, b⟩ => by simpa using add_mem b (diag_mem_iff.2 a), fun h => ⟨0, by simpa⟩⟩

namespace Res

protected theorem zero : Res 0 (0 : Fin n → ZMod p) := ⟨0, by simp⟩

protected theorem add : Res x v → Res y w → Res (x + y) (v + w)
  | ⟨m, a, b⟩, ⟨m', a', b'⟩ => ⟨m + m', by simp [a, a'], by simpa [add_sub_add_comm] using add_mem b b'⟩

protected theorem neg : Res x v → Res (-x) (-v)
  | ⟨m, a, b⟩ => ⟨-m, by simp [a], by simpa [neg_add_eq_sub] using neg_mem b⟩

protected theorem sub (h : Res x v) (k : Res y w) : Res (x - y) (v - w) := by simpa only [sub_eq_add_neg] using h.add k.neg

theorem int : Res x v → x ∈ integralVectors₃ n | ⟨m, _, b⟩ => by simpa [Bars.mem_integers_iff₂] using add_mem (lattice_le_one b) (finite_diag_mem m)

theorem unique (h : Res x v) (k : Res x w) : v = w := by
  obtain ⟨m, a, b⟩ := h.sub k
  exact sub_eq_zero.1 (a ▸ diag_mem_iff.1 (by simpa using b))

end Res

variable [Fact p.Prime]

theorem exists_res (h : x ∈ integralVectors₃ n) : ∃ w : Fin n → ZMod p, Res x w := by
  choose m e using fun i => exists_int_sub_mem (mem_lattice.1 h i) (NeZero.ne p)
  exact ⟨_, m, rfl, mem_lattice.2 fun i => by simpa using e i⟩

theorem res_zero : Res x (0 : Fin n → ZMod p) ↔ (p : ℚ)⁻¹ • x ∈ integralVectors₃ n := by
  rw [res_zero_iff, Bars.mem_integers_iff₂, map_smul, smul_mem_lattice_iff (inv_ne_zero (NeZero.ne _)), inv_inv, mul_one]

theorem measurableSet_res : MeasurableSet {x | Res x w} := measurableSet_setOfPred.2 <| .exists fun m => measurable_const.and <|
  measurableSet_setOfPred.1 ((isOpen_lattice (NeZero.ne (p : ℚ))).preimage (continuous_finite.comp (continuous_sub_right (diag m)))).measurableSet

variable (c p) in
def addr (k : ℕ) (r : ℝ) : Submodule (ZMod p) (Fin n → ZMod p) := AddSubgroup.toZModSubmodule p
  { carrier := {w | ∃ x ∈ c.fwd.stab r, Low k (re x) ∧ Res x w}
    zero_mem' := ⟨0, zero_mem _, fun _ _ => rfl, .zero⟩
    add_mem' := fun ⟨x, a, b, d⟩ ⟨y, a', b', d'⟩ => ⟨x + y, add_mem a a', fun i l => by simp [b i l, b' i l], d.add d'⟩
    neg_mem' := fun ⟨x, a, b, d⟩ => ⟨-x, neg_mem a, fun i l => by simp [b i l], d.neg⟩ }

theorem addr_mono : Monotone (addr p c k) := fun _ _ l _ ⟨x, a, b⟩ => ⟨x, c.stab_mono l a, b⟩

theorem measure_eq_pow {X : Type} [MeasurableSpace X] {μ : Measure X} (A : Submodule (ZMod p) (Fin n → ZMod p)) (K : (Fin n → ZMod p) → Set X) {S T : Set X}
    (m : ∀ w, MeasurableSet (K w)) (d : ∀ {x v w}, x ∈ K v → x ∈ K w → v = w) (sub : ∀ w, K w ⊆ S) (cover : ∀ᵐ x ∂μ, x ∈ S → ∃ w ∈ A, x ∈ K w)
    (e : ∀ w ∈ A, μ (K w) = μ T) : μ.real S = p ^ finrank (ZMod p) A * μ.real T := by
  have f := (A : Set (Fin n → ZMod p)).toFinite
  rw [measure_eq_card f.toFinset K m d (fun w _ => sub w) (by simpa using cover) (by simpa using e), ← Nat.card_eq_card_finite_toFinset]
  simp [natCard_eq_pow_finrank (K := ZMod p) (V := A)]

variable (n p) in
def wide (k : ℕ) : Set (Fin n → 𝔸) := cube n k p ∩ {x | Res x (0 : Fin n → ZMod p)}

theorem real_next : (c.fwd.green (next c p a) (next c p b)).real (cube n k 1) = (c.fwd.green a b).real (wide n p k) := by
  have z : (0 : ℝ) < p := mod_cast NeZero.pos p
  rw [Measure.real, green_next measurableSet_cube]
  congr 2; ext x
  simp only [mem_preimage, wide, cube, Low, mem_ofPred, mem_inter_iff, re_smul, res_zero, Rat.cast_inv, Rat.cast_natCast, mul_eq_zero, inv_eq_zero, z.ne', false_or,
    mem_Ico, le_inv_mul_iff₀ z, inv_mul_lt_iff₀ z, mul_zero, mul_one]
  exact ⟨fun h => ⟨⟨(res_zero.2 h.1).int, h.2⟩, h.1⟩, fun h => ⟨h.2, h.1.2⟩⟩

theorem Born.real_cube (h : Born c k a) : (c.fwd.green a b).real (cube n k p) = p ^ min n k * (c.fwd.green a b).real (cube n k 1) := by
  let A := Fintype.piFinset fun i : Fin n => Finset.Ico (0 : ℤ) (if i < k then p else 1)
  have one : (1 : ℤ) ≤ p := mod_cast NeZero.pos p
  have mem {m} : m ∈ A ↔ (∀ i : Fin n, k ≤ i → m i = 0) ∧ ∀ i, 0 ≤ m i ∧ m i < p := by simp only [A, Fintype.mem_piFinset, Finset.mem_Ico]; grind
  rw [measure_eq_card A (fun m => cube n k p ∩ {x | ∀ i, ⌊re x i⌋ = m i}) (T := cube n k 1)
    (fun m => measurableSet_cube.inter (measurableSet_setOfPred.2 (.forall fun i => (continuous_re i).measurable.floor.eq_const _)))
    (fun a b => funext fun i => (a.2 i).symm.trans (b.2 i)) (fun _ _ => inter_subset_left) (.of_forall fun x o => ⟨_, mem.2 ⟨?_, ?_⟩, o, fun _ => rfl⟩) fun m o => ?_]
  · simp [A, apply_ite Int.toNat, Finset.prod_ite, Fin.card_filter_val_lt]
  · intro i l; simp [o.2.1 i l]
  · exact fun i => ⟨Int.floor_nonneg.2 (o.2.2 i).1, Int.floor_lt.2 (o.2.2 i).2⟩
  obtain ⟨low, bd⟩ := mem.1 o
  obtain ⟨y, ⟨s, int⟩, e⟩ := h.mem (u := fun i => m i) (fun i l => by simp [low i l]) fun _ => ⟨_, rfl⟩
  rw [← green_add s]
  congr 1; ext x
  simp only [mem_preimage, mem_inter_iff, cube, Low, mem_ofPred, map_add, e, Pi.add_apply, Int.floor_intCast_add, add_eq_left, Int.floor_eq_zero_iff,
    add_mem_cancel_left (show y ∈ integralVectors₃ n from int), mem_Ico]
  have bd' (i) : (0 : ℝ) ≤ m i ∧ (m i + 1 : ℝ) ≤ p := by exact_mod_cast bd i
  have low' (i) (l) : (m i : ℝ) = 0 := mod_cast low i l
  clear mem o bd low
  grind

theorem Born.real_wide (h : Born c k a) (s : Sharp c b) (e : addr p c k b ≤ addr p c k a) :
    (c.fwd.green a b).real (cube n k p) = p ^ finrank (ZMod p) (addr p c k a) * (c.fwd.green a b).real (wide n p k) := by
  have z : (0 : ℝ) < p := mod_cast NeZero.pos p
  have me (w : Fin n → ZMod p) : MeasurableSet (cube n k p ∩ {x | Res x w}) := measurableSet_cube.inter measurableSet_res
  choose γ m g using fun v : {v : Fin n → ℤ // Low k fun i => (v i : ℝ)} => h.mem v.2 fun _ => ⟨_, rfl⟩
  have le {v w} (o : w - v ∈ addr p c k a) : c.fwd.green a b (cube n k p ∩ {x | Res x v}) ≤ c.fwd.green a b (cube n k p ∩ {x | Res x w}) := by
    obtain ⟨y, st, low, res⟩ := o
    have val (t x i) : re (y + p • γ t + x) i = re y i + p * t.1 i + re x i := by simp only [map_add, map_nsmul, g]; simp
    refine Bars.packing (fun t => y + p • γ t) (me v) (me w) (fun t => add_mem st (AddSubgroup.nsmul_mem _ (m t).1 p) _ _ le_rfl) (.of_forall fun x o => ?_)
      fun x o x' o' t t' e => Subtype.ext (funext fun i => ?_)
    · let t : {v : Fin n → ℤ // Low k fun i => (v i : ℝ)} := ⟨fun i => -⌊(re y i + re x i) / p⌋, fun i l => by simp [low i l, o.1.2.1 i l]⟩
      have R : Res (y + p • γ t + x) w := by
        have : Res (p • γ t) (0 : Fin n → ZMod p) := res_zero.2 (by rw [← Nat.cast_smul_eq_nsmul ℚ, inv_smul_smul₀ (NeZero.ne _)]; exact (m t).2)
        simpa only [add_zero, sub_add_cancel] using (res.add this).add o.2
      refine ⟨t, ⟨R.int, fun i l => by rw [val]; simp [low i l, o.1.2.1 i l, t], fun i => ?_⟩, R⟩
      have := Int.sub_floor_div_mul_nonneg (re y i + re x i) z
      have := Int.sub_floor_div_mul_lt (re y i + re x i) z
      simp only [val, t, Int.cast_neg]; constructor <;> linarith
    have e := congrArg (re · i) e
    simp only [val] at e
    obtain ⟨_, _⟩ := o.1.2.2 i; obtain ⟨_, _⟩ := o'.1.2.2 i
    refine eq_of_sub_eq_zero (Int.abs_lt_one_iff.1 ?_)
    rify; rw [abs_lt]; constructor <;> nlinarith
  exact measure_eq_pow _ _ me (fun a b => a.2.unique b.2) (fun _ => inter_subset_left)
    ((s a).mono fun x m o => (exists_res o.1).imp fun w r => ⟨e ⟨x, m, o.2.1, r⟩, o, r⟩) fun w o => (le (by simpa)).antisymm (le (by simpa))

end GaussianTensorProducts.Window.Period
