import Gln.GaussianModel.Foundations.CostComplexityMeasures.Main
import Gln.GaussianModel.Foundations.PlanarCrossing.Main
import Gln.GaussianModel.MaassForms.HardSubspace.Cost.MatrixCost

noncomputable section
namespace Maass.HardSubspace₂.MatrixWeightRulesCost
open GaussianFoundations.Cost GaussianFoundations.Cube.CubeVolumes Filter
open Fintype (card)
open Real (log exp)
open Matrix (fromBlocks blockDiagonal)
variable {K A P ι ι' κ α β : Type} [Field K] [CharZero K] [Ring A] [Fintype P] [Fintype ι] [DecidableEq ι] [Nonempty ι] [Fintype α] [Fintype β]
  {Φ : Coeffs K A} {T : Letters ι} {q : ℝ} {v : P → AbsoluteValue K ℝ}

variable (ι Φ) in
def compared (v : AbsoluteValue K ℝ) (ε : ℝ) : AddSubmonoid (Cls (Entry A ι) × Cls (Entry A ι)) where
  carrier := {x | ∃ (a : Mx (Entry A ι)) (b : a.ι → ℝ), (∀ i k, a.m i k ∈ sizeLe ι Φ v (b i)) ∧ x = (cls a.m, cls (.of fun i k => shift _ _ (-(ε * b i)) * a.m i k))}
  zero_mem' := ⟨⟨(0 : Matrix Empty Empty _)⟩, 0, nofun, Prod.ext rfl (congrArg cls (Matrix.ext nofun))⟩
  add_mem' := by
    rintro _ _ ⟨a, b, h, rfl⟩ ⟨a', b', k, rfl⟩
    exact ⟨⟨fromBlocks a.m 0 0 a'.m⟩, Sum.elim b b', by simp [h, k], Prod.ext rfl (congrArg cls (Matrix.ext (by simp)))⟩

theorem mem_compared {v ε} {m : Matrix α β (Entry A ι)} (b : α → ℝ) (h : ∀ i k, m i k ∈ sizeLe ι Φ v (b i)) :
    (cls m, cls (.of fun i k => shift _ _ (-(ε * b i)) * m i k)) ∈ compared ι Φ v ε := ⟨⟨m⟩, b, h, rfl⟩

theorem short_compared {v ε} {m : Matrix α β (Entry A ι)} (s : ∀ i j, ∃ g, m i j = ofInt A g) : (cls m, cls m) ∈ compared ι Φ v ε := by
  convert mem_compared (Φ := Φ) (v := v) (ε := ε) (m := m) 0 fun i j => ?_ using 3
  · exact Matrix.ext (by simp)
  · obtain ⟨g, e⟩ := s i j; rw [e]; exact ofInt_sizeLe Φ g

theorem linked (h : Φ.Covers v) {ε} (e : 0 < ε) : Linked (fun p => compared ι Φ (v p) ε) (isRaw (T := T) (q := q) Φ.bounded_zero one_pos).lift
    fun p => (isRaw (T := T) (q := q) (h.bounded p) e).lift where
  product a := by induction a; simp only [Mono.lift_cls]; exact card_mul_raw_zero_le_sum h e
  compare := by rintro p _ ⟨a, b, k, rfl⟩; simp only [Mono.lift_cls]; exact raw_compare_shift_rows e b k

theorem exists_matrixWeightDataCost (h : Φ.Covers v) (m : Matrix α β (Entry A ι)) (s : ∀ i j, ∃ g, m i j = ofInt A g) :
    ∃ X : HardSubspace₂.MatrixWeightDataCost Φ T q v, mean (isRaw (T := T) (q := q) Φ.bounded_zero one_pos).lift (cls m) ≤ X.cost m := by
  have a := isRaw (T := T) (q := q) Φ.bounded_zero one_pos
  have b p {ε} (e : 0 < ε) := isRaw (T := T) (q := q) (h.bounded p) e
  have L {ε} (e : 0 < ε) := (linked (T := T) (q := q) h e).final (m := cls m) (u := cls (1 : Matrix Unit Unit (Entry A ι))) a.gauge (fun p => (b p e).gauge)
    (fun _ => short_compared s) fun _ => short_compared fun _ _ => ⟨1, by simp⟩
  refine ⟨⟨a.cost (cls m), fun p ε => if e : 0 < ε then (b p e).cost (cls m) else 0, a.isWeight_matrixWeight _, fun p ε e => ?_, fun ε _ _ _ _ x e => ?_, fun p ε _ _ _ _ x y e _ k => ?_⟩,
    a.mean_le_matrixWeight m fun i j => by obtain ⟨g, e⟩ := s i j; rw [e]; exact ofInt_left Φ g⟩ <;> simp only [e, ↓reduceDIte]
  · exact (b p e).isWeight_matrixWeight _
  · exact (L e).product (cls x)
  · have := (L e).compare p _ (mem_compared y k); exact this

variable [Fintype κ] [DecidableEq κ] [Fintype ι'] [DecidableEq ι'] (e : ι ≃ κ × ι')

variable (A) in
def onFactor : Matrix κ κ ℤ →+* Entry A ι := (ofInt A).comp <|
  (Matrix.reindexAlgEquiv ℤ ℤ e.symm).toRingHom.comp <| (Matrix.blockDiagonalRingHom κ ι' ℤ).comp (Pi.constRingHom ..)

omit [Nonempty ι] in
theorem onFactor_apply (g) : onFactor A e g = term (.map (.of fun i j => if (e i).2 = (e j).2 then g (e i).1 (e j).1 else 0) Int.cast) 1 0 := rfl

theorem le_mean {Z : ℕ} (hZ : T.mass ≤ Z) (Z0 : 0 < Z) (hq : 0 ≤ q) {B : Type} [Fintype B] (f : κ ≃ B) {Y : Arr α B β B ℤ} {x : ℝ}
    (h : ¬Rough q 0 (x + log (card κ) + q * log Z) Y) :
    exp x ≤ mean (isRaw (T := T) (q := q) Φ.bounded_zero one_pos).lift (cls (ofIntArray (onFactor A e) (Y.submatrix (.map id f) (.map id f)))) := by
  obtain ⟨_, _⟩ := nonempty_prod.1 e.symm.nonempty
  refine ge_of_tendsto ((isRaw Φ.bounded_zero one_pos).gauge.tendsto _) ((eventually_gt_atTop 0).mono fun r p => ?_)
  have : NeZero r := ⟨p.ne'⟩
  rw [le_div_iff₀ (by positivity)]
  conv_rhs => rw [← Fintype.card_fin r, ← cls_copies]
  refine le_least (exists_within Φ.bounded_zero one_pos) fun y k => ?_
  rw [← Real.exp_log (x := r) (by positivity), ← Real.exp_add, Real.exp_le_exp]
  contrapose! h
  have k := LinearExpansionBound.found k hZ Z0 hq
  let g (b : B × ι') := e.symm (f.symm b.1, b.2)
  refine HasComplexityLe.rough (K := K) (Q := (matrices ι Φ).base 1) Φ.U.neBot <| HasComplexityLe.cancel (C := fun n => Fin r × Index ι Φ n) (D := fun _ => ι')
    ((k.pull fun n => ⟨⊤, ⊤, (Equiv.prodAssoc ..).symm, g, (Equiv.prodAssoc ..).symm, g, rfl⟩).weaken (fun δ p => .of_forall fun _ => le_add_of_nonneg_right p.le) ?_ le_rfl) fun n => ?_
  · filter_upwards [eventually_all.2 fun b => eventually_all.2 fun a => op_int Φ (.of fun i j => if (e i).2 = (e j).2 then Y (b, f (e i).1) (a, f (e j).1) else 0)] with n h
    refine Matrix.ext fun i j => ?_
    by_cases a : i.1.2.1 = j.1.2.1 <;> by_cases b : i.2.2 = j.2.2 <;>
      simp [pull, tens, Matrix.blockDiagonal_apply, Matrix.one_apply, Prod.ext_iff, ofIntArray, onFactor_apply, g, a, b, h, AddMonoidAlgebra.intCast_def]
  · simp [Fintype.card_congr e, Real.log_mul, p.ne']; linarith

theorem exists_mul_sq_mul_bits_le_one (z : Sizes) : ∃ c > 0, ∀ᶠ i in atTop, c * z.ρ i ^ 2 * (4 ^ i * z.q i) ≤ 1 := by
  obtain ⟨c, p, h⟩ := MonotoneAdditiveFunctionalsPrice.swapArrayLowerBound_of_claim GaussianFoundations.Seed.claim
  obtain ⟨ρ, ⟨r, -⟩, h⟩ := h 1 one_pos
  refine ⟨c, p, (z.tendsto.eventually_le_const r).mono fun i l => ?_⟩
  have a := z.ρ_pos i
  have := z.q_pos i
  have u := z.upper i _ ((one_le_div a).2 l)
  rw [div_mul_cancel₀ _ a.ne'] at u
  have := h _ u
  field_simp at this; linarith

theorem rough_empty (X : Type) [Fintype X] [DecidableEq X] {x : ℝ} (h : 0 ≤ x) : Rough q 0 x (mergeArray X 0) :=
  HasComplexityLe.rough (K := ℚ) (Q := .plain) (inferInstanceAs (NeBot ⊤)) <| ((HasComplexityLe.one (fun _ => Unit) fun _ => Unit).le (by simpa) fun _ => rfl).pull fun _ =>
    ⟨⊤, ⊤, 0, 0, 0, 0, Matrix.ext (by simp [mergeArray, pull, funext_iff])⟩

instance : HasCostBitMergeColengthBound := by
  obtain ⟨z⟩ := exists_sizes (MonotoneAdditiveFunctionalsPrice.swapArrayLowerBound_of_claim GaussianFoundations.Seed.claim) MonotoneAdditiveFunctionalsPrice.freeMerging batches_holds
  obtain ⟨n, δ, d, low⟩ := z.lower
  obtain ⟨c, p, few⟩ := exists_mul_sq_mul_bits_le_one z
  have n0 : 0 < n := Nat.pos_of_ne_zero <| by rintro rfl; exact low.exists.choose_spec (rough_empty _ (by simpa using d.le))
  let G := Equiv.Perm (Fin n ⊕ Fin n)
  refine ⟨min (c / n) (δ / 2 / card G), by positivity, fun Z => frequently_atTop.2 fun N => ?_⟩
  obtain ⟨i, low, few, small, large⟩ := (low.and <| few.and <| (z.talk (log (Z + 1 : ℕ)) (half_pos d)).and (eventually_ge_atTop N)).exists
  refine ⟨n * (4 ^ i * z.q i), large.trans <| (Nat.lt_pow_self (a := 4) (by simp)).le.trans <| (Nat.le_mul_of_pos_right _ (z.q_pos i)).trans (Nat.le_mul_of_pos_left _ n0),
    z.ρ i, z.ρ_pos i, ?_, fun K A P ι ι' _ _ _ _ _ _ _ Φ v T e h m _ => ?_⟩
  · grw [min_le_left, ← few]; push_cast; field_simp; rfl
  have : Finite ι' := have := Finite.of_equiv _ e; .prod_right (Bits (n * (4 ^ i * z.q i)))
  have := Fintype.ofFinite ι'
  have := Classical.decEq ι'
  rw [show (4 ^ i * z.q i : ℝ) = (4 ^ i * z.q i : ℕ) by simp] at low
  generalize 4 ^ i * z.q i = b at *
  obtain ⟨f⟩ : Nonempty (Bits (n * b) ≃ (Fin n → Bits b)) := Fintype.card_eq.1 (by simp [pow_mul'])
  let Y := (mergeArray (Bits b) n).submatrix (Prod.map id f) (Prod.map id f)
  obtain ⟨X, l⟩ := exists_matrixWeightDataCost (T := T) (q := z.ρ i) h (ofIntArray (onFactor A e) Y) fun _ _ => ⟨_, rfl⟩
  have l : (1 + δ / 2) * 2 ^ (n * b) ≤ X.cost (ofIntArray (onFactor A e) Y) := by
    refine le_trans ?_ ((le_mean e (Z := Z + 1) (x := δ - z.ρ i * log (Z + 1 : ℕ) + log (2 ^ (n * b))) (m.trans (by simp)) (by simp) (z.ρ_pos i).le f ?_).trans l)
    · rw [Real.exp_add, Real.exp_log (by positivity)]; grw [← Real.add_one_le_exp, small]; linarith
    · convert low using 2; simp; ring
  have k := excess_le X.weightCondition₅Cost (onFactor A e) (fun _ => ofInt_left Φ _) Y (lt_of_lt_of_le (by positivity) l)
  rw [show Matrix.fromCols 1 (ofIntArray (onFactor A e) (swapArray _)) = merge A e 0 from congrArg _ <| Matrix.ext fun _ _ => congrArg (term · 1 0) <| Matrix.ext fun _ _ => by
    simp [swapArray, Matrix.blockDiagonal_apply]; grind] at k
  rw [Fintype.card_prod, ← Fintype.card_congr f, show card (Bits (n * b)) = 2 ^ (n * b) by simp] at k
  push_cast at k
  rw [mul_comm (card G : ℝ), mul_assoc, mul_le_mul_iff_right₀ (by positivity)] at k
  refine ⟨X, ?_⟩
  have : (0 : ℝ) < card G := by positivity
  grw [min_le_right]; field_simp; linarith

end Maass.HardSubspace₂.MatrixWeightRulesCost
