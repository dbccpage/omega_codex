import Gln.GaussianModel.TensorProducts.Windows.Period.Count

noncomputable section
namespace GaussianTensorProducts.Window.Period
open Grand Grand.𝔸 MeasureTheory Set Filter Topology Module

theorem le_of_steps {f : ℝ → ℝ} {N : ℝ → ℕ} (c : Continuous f) (m : Monotone N) {a b} (l : a ≤ b)
    (h : ∀ u v, a ≤ u → u ≤ v → v ≤ b → N u = N v → f v ≤ f u) : f b ≤ f a := by
  induction e : N b using Nat.strong_induction_on generalizing b with | _ k ih
  let S := {u | a ≤ u ∧ u ≤ b ∧ N u = N b}
  have mem : b ∈ S := ⟨l, le_rfl, rfl⟩
  have bd : BddBelow S := ⟨a, fun _ h => h.1⟩
  have first : f b ≤ f (sInf S) :=
    closure_minimal (fun u (o : u ∈ S) => h u b o.1 o.2.1 le_rfl o.2.2) (isClosed_le continuous_const c) (csInf_mem_closure ⟨b, mem⟩ bd)
  obtain eq | lt := (le_csInf ⟨b, mem⟩ fun _ h => h.1).eq_or_lt
  · rwa [eq]
  refine first.trans (le_of_tendsto (c.continuousWithinAt (s := Iio (sInf S))) ?_)
  filter_upwards [Ioo_mem_nhdsLT lt] with u o
  have le : u ≤ b := o.2.le.trans (csInf_le bd mem)
  exact ih (N u) (e ▸ (m le).lt_of_ne fun e => (csInf_le bd ⟨o.1.le, le, e⟩).not_gt o.2) o.1.le (fun x y a b c => h x y a b (c.trans le)) rfl

variable {n p k j : ℕ} {c : Chain n} {a b r s L : ℝ} {v w : Fin n → ZMod p} {m : Fin n → ℤ} {γ : ℝ → ℤ}

def Rate (c : Chain n) (p : ℕ) (γ : ℝ → ℤ) (a b : ℝ) : Prop := ∀ {u v} (α β : ℝ), a ≤ u → u ≤ v → v ≤ b → (∀ r ∈ Icc u v, α * p ^ γ r ≤ β) →
  α * (timeOfRadius c (next c p v) - timeOfRadius c (next c p u)) ≤ β * (timeOfRadius c v - timeOfRadius c u)

variable [Fact p.Prime]

theorem Rate.of_steps {e d : ℝ → ℕ} (me : Monotone e) (md : Monotone d) (h : ∀ u v, a ≤ u → u ≤ v → v ≤ b → e u = e v → d u = d v →
    p ^ d u * (timeOfRadius c (next c p v) - timeOfRadius c (next c p u)) = p ^ e u * (timeOfRadius c v - timeOfRadius c u)) : Rate c p (fun r => e r - d r) a b := by
  intro u v α β x y z le
  have p0 : (p : ℝ) ≠ 0 := NeZero.ne _
  have := le_of_steps (f := fun r => α * timeOfRadius c (next c p r) - β * timeOfRadius c r) (by fun_prop) (me.add md) y fun s t x' y' z' eq => by
    have := me y'; have := md y'
    have eq := (eq_inv_mul_iff_mul_eq₀ (pow_ne_zero _ p0)).2 (h s t (x.trans x') y' (z'.trans z) (by omega) (by omega))
    have := mul_le_mul_of_nonneg_right (le s ⟨x', y'.trans z'⟩) (sub_nonneg.2 (timeOfRadius_mono c y'))
    rw [zpow_sub₀ p0, zpow_natCast, zpow_natCast] at this
    linear_combination this + α * eq
  linarith

theorem monotone_finrank {A : ℝ → Submodule (ZMod p) (Fin n → ZMod p)} (m : Monotone A) : Monotone fun r => finrank (ZMod p) (A r) :=
  fun _ _ l => Submodule.finrank_mono (m l)

theorem Born.rate (o : Born c k a) (h : HasIntegralTailCovectors c k b) (h' : HasIntegralTailCovectors c k (next c p b)) (s : ∀ r, Sharp c r) :
    Rate c p (fun r => (min n k : ℕ) - finrank (ZMod p) (addr p c k r)) a b :=
  Rate.of_steps monotone_const (monotone_finrank addr_mono) fun u v x y z _ e => by
    rw [(h.mono z).timeOfRadius_sub_of_sharp (s _) y, (h'.mono ((next c p).monotone z)).timeOfRadius_sub_of_sharp (s _) ((next c p).monotone y), real_next, ← (o.mono x).real_cube,
      (o.mono x).real_wide (s _) (Submodule.eq_of_le_of_finrank_eq (addr_mono y) e).ge]

variable (p c) in
def pairs (j : ℕ) (r : ℝ) : Submodule (ZMod p) ((Fin n → ZMod p) × (Fin n → ZMod p)) := AddSubgroup.toZModSubmodule p
  { carrier := {w | ∃ x ∈ c.fwd.stab r, Low j (re x) ∧ Res x w.2 ∧ ∃ m : Fin n → ℤ, (∀ i, re x i = m i) ∧ red p m = w.1}
    zero_mem' := ⟨0, zero_mem _, fun _ _ => rfl, .zero, 0, by simp⟩
    add_mem' := fun ⟨x, a, b, d, m, e, f⟩ ⟨y, a', b', d', m', e', f'⟩ => ⟨x + y, add_mem a a', fun i l => by simp [b i l, b' i l], d.add d', m + m', by simp [e, e', f, f']⟩
    neg_mem' := fun ⟨x, a, b, d, m, e, f⟩ => ⟨-x, neg_mem a, fun i l => by simp [b i l], d.neg, -m, by simp [e, f]⟩ }

variable (p c) in
def quot (j : ℕ) (r : ℝ) : Submodule (ZMod p) (Fin n → ZMod p) := (pairs p c j r).comap (.inl ..)

theorem pairs_mono : Monotone (pairs p c j) := fun _ _ l _ ⟨x, a, b⟩ => ⟨x, c.stab_mono l a, b⟩

theorem quot_mono : Monotone (quot p c j) := fun _ _ l => Submodule.comap_mono (pairs_mono l)

theorem quot_apply (h : v ∈ quot p c j a) {i : Fin n} (o : i < j → Entire c j i (next c p a)) : v i = 0 := by
  obtain ⟨x, s, low, res, m, e, rfl⟩ := h
  obtain l | l := le_or_gt j i
  · have : m i = 0 := mod_cast (e i).symm.trans (low i l)
    simp [this]
  obtain ⟨z, f⟩ := o l _ (re_mem (mem_next.2 (by rwa [← Nat.cast_smul_eq_nsmul ℚ, smul_inv_smul₀ (NeZero.ne _)])) (res_zero.1 res))
    fun i l => by rw [re_smul, low i l, mul_zero]
  rw [re_smul, e, Rat.cast_inv, Rat.cast_natCast, inv_mul_eq_iff_eq_mul₀ (NeZero.ne _)] at f
  exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).2 ⟨z, mod_cast f⟩

theorem Born.lift (o : Born c j (next c p a)) (h : (red p m, w) ∈ pairs p c j a) (l : ∀ i : Fin n, j ≤ i → m i = 0) :
    ∃ x ∈ c.fwd.stab a, Res x w ∧ ∀ i, re x i = m i := by
  obtain ⟨x, s, low, res, m', e, f⟩ := h
  choose t g using fun i => (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ p).1 (congrFun f i)
  replace g (i) : (m i - re x i : ℝ) = p * t i := by rw [e]; exact_mod_cast g i
  obtain ⟨y, ⟨st, int⟩, k⟩ := o.mem (u := fun i => t i) (fun i h => by simpa [l i h, low i h, NeZero.ne p] using g i) fun _ => ⟨_, rfl⟩
  have : Res (p • y) (0 : Fin n → ZMod p) := res_zero.2 (by rwa [← Nat.cast_smul_eq_nsmul ℚ, inv_smul_smul₀ (NeZero.ne _)])
  exact ⟨x + p • y, add_mem s (mem_next.1 st), add_zero w ▸ res.add this, fun i => by rw [map_add, map_nsmul, k]; simp [← g]⟩

namespace Std
variable (S : Std c j r s L)
include S

theorem born_next (h : v ∈ quot p c j a) (z : v ≠ 0) : Born c j (next c p a) :=
  S.born.mono (S.lt.le.trans (not_lt.1 fun l => z (funext fun i => quot_apply h fun _ => S.before i l)))

omit [Fact p.Prime] in
theorem hasIntegralTailCovectors_zero (l : a < s) : HasIntegralTailCovectors c 0 a := fun i _ => (le_or_gt j i).elim (S.first (by linarith [timeOfRadius_mono c l.le, S.pos]) i) ((S.before i l).mono le_rfl ·)

theorem real_wide (l : b < s) (e : quot p c j b ≤ quot p c j a) :
    (c.fwd.green a b).real (wide n p j) = p ^ finrank (ZMod p) (quot p c j a) * (c.fwd.green a b).real (wide n p 0) := by
  refine measure_eq_pow _ (fun v => wide n p j ∩ {x | ∀ i, re x i = (v i).val})
    (fun v => (measurableSet_cube.inter measurableSet_res).inter (measurableSet_setOfPred.2 (.forall fun i => (continuous_re i).measurable.eq_const _)))
    (fun a b => funext fun i => ZMod.val_injective p (Nat.cast_injective ((a.2 i).symm.trans (b.2 i)))) (fun _ => inter_subset_left)
    ((S.sharp b a).mono fun x m o => ?_) fun v o => ?_
  · choose t f using fun i => S.before i l _ (re_mem m o.1.1) o.1.2.1
    refine ⟨red p t, e ⟨x, m, o.1.2.1, o.2, t, f, rfl⟩, o, fun i => ?_⟩
    obtain ⟨lo, hi⟩ := f i ▸ o.1.2.2 i
    rw [f, ← Int.cast_natCast, red_apply, ZMod.val_intCast, Int.emod_eq_of_lt (mod_cast lo) (mod_cast hi)]
  have low (i : Fin n) (h : j ≤ i) : ((v i).val : ℝ) = 0 := by simp [quot_apply o (i := i) (by omega)]
  obtain ⟨y, st, res, f⟩ : ∃ y ∈ c.fwd.stab a, Res y (0 : Fin n → ZMod p) ∧ ∀ i, re y i = ((v i).val : ℤ) := by
    obtain rfl | z := eq_or_ne v 0
    · exact ⟨0, zero_mem _, .zero, by simp⟩
    exact (S.born_next o z).lift (by rwa [show red p (fun i => (v i).val) = v by ext; simp]) fun i h => by exact_mod_cast low i h
  rw [← green_add st]
  congr 1; ext x
  have R : Res (y + x) (0 : Fin n → ZMod p) ↔ Res x (0 : Fin n → ZMod p) := ⟨fun h => by simpa using h.sub res, fun h => by simpa using res.add h⟩
  have val (i) : re (y + x) i = (v i).val + re x i := by rw [map_add, Pi.add_apply, f, Int.cast_natCast]
  have pos : (0 : ℝ) < p := mod_cast NeZero.pos p
  refine ⟨fun h => ?_, fun h => ?_⟩
  · have z (i) : re x i = 0 := add_eq_left.1 ((val i).symm.trans (h.2 i))
    exact ⟨⟨(R.1 h.1.2).int, fun i _ => z i, fun i => by rw [z]; exact ⟨le_rfl, pos⟩⟩, R.1 h.1.2⟩
  simp only [h.1.2.1.eq_zero, Pi.zero_apply, add_zero] at val
  exact ⟨⟨⟨(R.2 h.2).int, fun i l => (val i).trans (low i l), fun i => val i ▸ ⟨Nat.cast_nonneg _, mod_cast (v i).val_lt⟩⟩, R.2 h.2⟩, val⟩

theorem rate (l : b < s) (h : HasIntegralTailCovectors c j (next c p b)) : Rate c p (fun r => finrank (ZMod p) (quot p c j r) - finrank (ZMod p) (addr p c 0 r)) a b :=
  Rate.of_steps (monotone_finrank quot_mono) (monotone_finrank addr_mono) fun u v _ y z e d => by
    have := (born_zero.real_cube (p := p) (c := c)).symm.trans (born_zero.real_wide (S.sharp _) (Submodule.eq_of_le_of_finrank_eq (addr_mono y) d).ge)
    rw [Nat.min_zero, pow_zero, one_mul] at this
    rw [(S.hasIntegralTailCovectors_zero (z.trans_lt l)).timeOfRadius_sub_of_sharp (S.sharp _) y, (h.mono ((next c p).monotone z)).timeOfRadius_sub_of_sharp (S.sharp _) ((next c p).monotone y), real_next,
      S.real_wide (z.trans_lt l) (Submodule.eq_of_le_of_finrank_eq (quot_mono y) e).ge, this, mul_left_comm]

theorem rise (l : a ≤ b) (W : Finset (Fin n)) (h : ∀ i : Fin n, i < j → i ∉ W → Pi.single i 1 ∈ ball c a ∨ Entire c j i (next c p b)) :
    finrank (ZMod p) (quot p c j b) + finrank (ZMod p) (addr p c 0 a) ≤ finrank (ZMod p) (quot p c j a) + finrank (ZMod p) (addr p c 0 b) + W.card := by
  have (i : Fin n) (o : i < j) : Pi.single i 1 ∈ ball c a → ∃ w, (Pi.single i 1, w) ∈ pairs p c j a := fun ⟨x, ⟨st, int⟩, e⟩ => (exists_res int).imp fun w res =>
    ⟨x, st, e ▸ fun k h => Pi.single_eq_of_ne (by omega) _, res, Pi.single i 1, by simp [e, Pi.single_apply], by ext; simp [Pi.single_apply]⟩
  choose! w m using this
  let R := LinearMap.funLeft (ZMod p) (ZMod p) (Subtype.val : W → _) ∘ₗ (quot p c j b).subtype
  let f := Fintype.linearCombination (ZMod p) w
  have mem (v : R.ker) : (v.1.1, f v.1.1) ∈ pairs p c j a := by
    rw [show (v.1.1, f v.1.1) = ∑ i, v.1.1 i • (Pi.single i 1, w i) by
      ext <;> simp [Prod.fst_sum, Prod.snd_sum, f, Fintype.linearCombination_apply, Pi.single_apply]]
    refine sum_mem fun i _ => ?_
    by_cases z : v.1.1 i = 0
    · simp only [z, zero_smul, zero_mem]
    obtain ⟨lt, no⟩ := Classical.not_imp.1 (mt (quot_apply v.1.2) z)
    exact Submodule.smul_mem _ _ (m i lt ((h i lt fun o => z (congrFun v.2 ⟨i, o⟩)).resolve_right no))
  let g := (f ∘ₗ (quot p c j b).subtype ∘ₗ R.ker.subtype).coprod (addr p c 0 a).subtype
  have range : g.range ≤ addr p c 0 b := by
    rintro _ ⟨⟨v, d⟩, rfl⟩
    refine add_mem (?_ : f v.1.1 ∈ _) (addr_mono l d.2)
    by_cases z : v.1.1 = 0
    · simp [z]
    obtain ⟨x, st, res, e⟩ := (S.born_next v.1.2 z).lift (m := 0) (w := f v.1.1)
      (by simpa using sub_mem (pairs_mono l (mem v)) (Submodule.mem_comap.1 v.1.2)) fun _ _ => rfl
    exact ⟨x, st, fun i _ => by simp [e], res⟩
  have ker (x : g.ker) : f x.1.1.1.1 + x.1.2.1 = 0 := x.2
  let k : g.ker →ₗ[ZMod p] quot p c j a := ((quot p c j b).subtype ∘ₗ R.ker.subtype ∘ₗ .fst .. ∘ₗ g.ker.subtype).codRestrict _ fun x => by
    obtain ⟨y, st, low, res⟩ := x.1.2.2
    have : (0, x.1.2.1) ∈ pairs p c j a := ⟨y, st, low.mono (Nat.zero_le _), res, 0, by simp [low.eq_zero]⟩
    exact show (x.1.1.1.1, 0) ∈ pairs p c j a by simpa [ker] using add_mem (mem x.1.1) this
  have inj := k.finrank_le_finrank_of_injective fun x y e => by
    have e : x.1.1.1.1 = y.1.1.1.1 := (congrArg Subtype.val e :)
    exact Subtype.ext (Prod.ext (Subtype.ext (Subtype.ext e)) (Subtype.ext (add_left_cancel ((ker x).trans (e ▸ ker y).symm))))
  have A := R.finrank_range_add_finrank_ker
  have B := LinearMap.finrank_range_add_finrank_ker (K := ZMod p) (V := R.ker × addr p c 0 a) (V₂ := Fin n → ZMod p) g
  have : Free (ZMod p) R.ker := Free.of_divisionRing (ZMod p) R.ker
  rw [finrank_prod] at B
  have C : finrank (ZMod p) R.range ≤ W.card := R.range.finrank_le.trans (by simp)
  have := Submodule.finrank_mono range
  omega

end Std
end GaussianTensorProducts.Window.Period
