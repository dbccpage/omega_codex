import Gln.Motives.AbelianVarieties.Shtukas.Shtuka.Notation
import Gln.Motives.AbelianVarieties.Shtukas.Shtuka.GaloisLevels
import Gln.Motives.AbelianVarieties.Shtukas.Basic.Size
import Gln.Motives.AbelianVarieties.Shtukas.Basic.Places

noncomputable section
namespace ShtukaTheory
open MeasureTheory Filter Topology Real

variable {I : Index} {x y m : I → ℝ}

namespace Shtuka.Large

theorem poly (h : Large x) (p : I.Poly m) : ∀ᶠ i in I.𝒰, m i ≤ x i := by
  obtain ⟨k, p⟩ := p
  filter_upwards [p, h k] with i a b using (le_abs_self _).trans (a.trans b)

theorem ge (h : Large x) (C : ℝ) : ∀ᶠ i in I.𝒰, C ≤ x i := h.poly (.const C)

theorem pos (h : Large x) : ∀ᶠ i in I.𝒰, 0 < x i := (h.ge 1).mono fun _ => one_pos.trans_le

theorem tendsto (h : Large x) : Tendsto x I.𝒰 atTop := tendsto_atTop.2 h.ge

theorem mono (h : Large x) (le : ∀ᶠ i in I.𝒰, x i ≤ y i) : Large y := fun k => by
  filter_upwards [h k, le] with i a b using a.trans b

theorem mul_left (h : Large x) (le : ∀ᶠ i in I.𝒰, 1 ≤ m i) : Large fun i => m i * x i :=
  h.mono <| by filter_upwards [h.pos, le] with i a b using le_mul_of_one_le_left a.le b

theorem div_poly (h : Large x) (p : I.Poly m) (pos : ∀ᶠ i in I.𝒰, 0 < m i) : Large fun i => x i / m i := fun k => by
  filter_upwards [h.poly ((Index.Poly.unit.pow k).mul p), pos] with i a b using (le_div_iff₀ b).2 a

theorem sqrt (h : Large x) : Large fun i => √(x i) := fun k => by
  filter_upwards [h (k * 2)] with i a using le_sqrt_of_sq_le (by rwa [← pow_mul])

theorem div_log (h : Large x) : Large fun i => x i / (1 + log (x i)) :=
  (h.sqrt.div_poly (.const 2) (.of_forall fun _ => two_pos)).mono <| by
    filter_upwards [h.ge 1] with i a
    have l := log_nonneg a
    have u := log_le_sub_one_of_pos (sqrt_pos.2 (one_pos.trans_le a))
    rw [log_sqrt (by linarith)] at u
    rw [div_le_div_iff₀ two_pos (by linarith)]
    nlinarith [mul_self_sqrt (zero_le_one.trans a), sqrt_nonneg (x i)]

end Shtuka.Large

open Shtuka

namespace Index

theorem Admissible.toLarge (h : I.Admissible x) : Large x := h.large

theorem Admissible.hasSize (h : I.Admissible x) : I.HasSize x 0 := h.negligible.hasSize (h.toLarge.ge 1)

theorem Admissible.mul_left (h : I.Admissible x) (n : I.Negligible m) (le : ∀ᶠ i in I.𝒰, 1 ≤ m i) :
    I.Admissible fun i => m i * x i := ⟨n.mul h.negligible, h.toLarge.mul_left le⟩

theorem admissible_exp_sqrt (I : Index) : I.Admissible fun i => exp √(I.U i) :=
  ⟨I.hasSize_exp_sqrt.sizeLE, fun k => (Poly.unit.pow k).le_exp_sqrt.mono fun _ => (le_abs_self _).trans⟩

theorem Negligible.exists_admissible (n : I.Negligible m) :
    ∃ x, I.Admissible x ∧ ∀ i, (|m i| + 1) * exp √(I.U i) ≤ x i :=
  ⟨_, I.admissible_exp_sqrt.mul_left ((SizeLE.abs n).add (.const 1)) (.of_forall fun _ => by simp), fun _ => le_rfl⟩

theorem Modulus.admissible_window_of_modulus {n : I → ℕ} (h : I.Modulus n) {c : ℝ} (pos : 0 < c) (le : ∀ᶠ i in I.𝒰, c * I.U i ≤ n i) :
    I.Admissible fun i => GalRep.win (n i) := by
  obtain ⟨C, hC⟩ := h
  have top : Tendsto (fun i => (n i : ℝ)) I.𝒰 atTop := tendsto_atTop_mono' _ le (I.tendsto.const_mul_atTop pos)
  refine ⟨(HasSize.of_log (f := fun i => log (n i) ^ 2) ?_).sizeLE, fun k => ?_⟩
  · have t := ((tendsto_pow_log_div_mul_add_atTop 1 0 2 one_ne_zero).comp top).mul_const C
    rw [zero_mul] at t
    refine squeeze_zero' (.of_forall fun i => div_nonneg (sq_nonneg _) (I.U_nonneg i)) ?_ t
    filter_upwards [hC, top.eventually_gt_atTop 0] with i a b
    simp only [Function.comp, one_mul, add_zero]
    rw [div_mul_eq_mul_div, div_le_div_iff₀ (I.U_pos i) b, mul_assoc]
    gcongr
  · filter_upwards [le, (tendsto_log_atTop.comp top).eventually_ge_atTop (Max.max (2 * k) (-log c))] with i a b
    obtain ⟨b, b'⟩ := max_le_iff.1 b
    have l := log_le_log (mul_pos pos (I.U_pos i)) a
    rw [log_mul pos.ne' (I.U_ne_zero i)] at l
    rw [GalRep.win, ← log_le_iff_le_exp (pow_pos (I.U_pos i) k), log_pow]
    simp only [Function.comp] at b b'
    have : (0 : ℝ) ≤ k := k.cast_nonneg
    nlinarith

theorem Modulus.admissible_or {n : I → ℕ} (h : I.Modulus n) :
    (I.Admissible fun i => GalRep.win (n i)) ∨ Tendsto (fun i => n i / I.U i) I.𝒰 (𝓝 0) := by
  refine or_iff_not_imp_left.2 fun no => tendsto_order.2 ⟨fun a lt => .of_forall fun i =>
    lt.trans_le (div_nonneg (Nat.cast_nonneg _) (I.U_nonneg i)), fun c pos => ?_⟩
  filter_upwards [Ultrafilter.eventually_not.2 (mt (h.admissible_window_of_modulus pos) no)] with i a
  exact (div_lt_iff₀ (I.U_pos i)).2 (not_le.1 a)

theorem Modulus.admissible_or_hasSize {n : I → ℕ} (h : I.Modulus n) {L : ℝ} (pos : 0 < L) :
    (I.Admissible fun i => GalRep.win (n i)) ∨ I.HasSize (fun i => L ^ n i) 0 :=
  h.admissible_or.imp_right fun t => ⟨.of_forall fun _ => pow_pos pos _, by
    simpa [div_mul_eq_mul_div] using t.mul_const (log L)⟩

variable {B B' : I → Set ℕ}

theorem rare_iff : I.Rare x B ↔
    Tendsto (fun i => ∑ q ∈ Galois.window ∅ (x i), (B i).indicator (fun q => log q / q) q) I.𝒰 (𝓝 0) := by
  simp only [Rare, Finset.sum_filter, Set.indicator]

private theorem indicator_nonneg (B : Set ℕ) (q : ℕ) : 0 ≤ B.indicator (fun q => log q / q) q :=
  Set.indicator_nonneg (fun _ _ => by positivity) q

theorem Rare.empty : I.Rare x fun _ => ∅ := by simp [rare_iff]

theorem Rare.mono (h : I.Rare x B) (le : ∀ᶠ i in I.𝒰, ∀ q ∈ Galois.window ∅ (x i), q ∈ B' i → q ∈ B i) : I.Rare x B' := by
  refine rare_iff.2 (squeeze_zero' (.of_forall fun _ => Finset.sum_nonneg fun _ _ => indicator_nonneg _ _) ?_ (rare_iff.1 h))
  filter_upwards [le] with i a
  refine Finset.sum_le_sum fun q w => ?_
  by_cases b : q ∈ B' i
  · simp [b, a q w b]
  · simpa [b] using indicator_nonneg (B i) q

theorem Rare.union (h : I.Rare x B) (h' : I.Rare x B') : I.Rare x fun i => B i ∪ B' i := by
  refine rare_iff.2 (squeeze_zero (fun _ => Finset.sum_nonneg fun _ _ => indicator_nonneg _ _) (fun i => ?_)
    (add_zero (0 : ℝ) ▸ (rare_iff.1 h).add (rare_iff.1 h')))
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun q _ => ?_
  rw [← Set.indicator_union_add_inter_apply]
  exact le_add_of_nonneg_right (indicator_nonneg _ _)

theorem Rare.of_logSum {S : I → Finset ℕ} (pos : ∀ᶠ i in I.𝒰, 0 < x i)
    (h : Tendsto (fun i => Galois.logSum (S i) / x i) I.𝒰 (𝓝 0)) : I.Rare x fun i => S i := by
  refine rare_iff.2 (squeeze_zero' (.of_forall fun _ => Finset.sum_nonneg fun _ _ => indicator_nonneg _ _) ?_ h)
  filter_upwards [pos] with i a
  rw [Finset.sum_indicator_eq_sum_inter, Galois.logSum, Finset.sum_div]
  refine le_trans (Finset.sum_le_sum fun q w => ?_)
    (Finset.sum_le_sum_of_subset_of_nonneg Finset.inter_subset_right fun _ _ _ => by positivity)
  exact div_le_div_of_nonneg_left (log_natCast_nonneg q) a (window_bounds (Finset.mem_inter.1 w).1).2.1

theorem Rare.of_le {S : I → Finset ℕ} (pos : ∀ᶠ i in I.𝒰, 0 < x i) (h : ∀ᶠ i in I.𝒰, Galois.logSum (S i) * I.U i ≤ x i) :
    I.Rare x fun i => S i := by
  refine .of_logSum pos (squeeze_zero' (pos.mono fun _ a => div_nonneg (Galois.logSum_nonneg _) a.le) ?_ (I.tendsto_div 1))
  filter_upwards [pos, h] with i a b using (div_le_div_iff₀ a (I.U_pos i)).2 (by linarith)

theorem Rare.of_poly {S : I → Finset ℕ} (hx : Large x) (h : I.Poly fun i => Galois.logSum (S i)) : I.Rare x fun i => S i :=
  .of_le hx.pos (hx.poly (h.mul .unit))

theorem Negligible.exists_rare {S : I → Finset ℕ} (h : I.Negligible fun i => Galois.logSum (S i)) :
    ∃ x, I.Admissible x ∧ I.Rare x fun i => S i := by
  obtain ⟨x, hx, le⟩ := h.exists_admissible
  refine ⟨x, hx, .of_le hx.toLarge.pos ?_⟩
  filter_upwards [I.admissible_exp_sqrt.toLarge.poly .unit] with i a
  exact (mul_le_mul (by linarith [le_abs_self (Galois.logSum (S i))]) a (I.U_nonneg i) (by positivity)).trans (le i)

end Index

variable {R O : Type} [CommRing R] [Adic R] [Ring O] [Algebra R O]

theorem Shtuka.frobShare_le (A : Set GalQ) (p : ℕ) : Galois.frobShare A p ≤ 1 :=
  ENNReal.toReal_le_of_le_ofReal zero_le_one <| by
    simpa using (measure_mono fun _ (m : _ ∈ {v : AlgebraicPrime | v.p = p ∧ v.frob ∈ A}) => m.1).trans (AlgebraicPrime.volume_over_le p)

namespace GalRep.Stable
variable {V : GalRep R O} {n : ℕ} {A A' : Set GalQ} {x : ℝ} (s : V.Stable n A)
include s

theorem above_real (W : HeightedPlaceSystem) {p : ℕ} (hp : p.Prime) (hS : p ∉ V.S) :
    (W.above p).real {ω | W.frob ω ∈ A} = Galois.frobShare A p := by
  have meas := (s.locConst (P := (· = p)) fun _ e => e ▸ ⟨hp, hS⟩).measurableSet
  refine congrArg ENNReal.toReal ?_
  rw [W.above_apply, ← W.measurePreserving_underlyingPrime.measure_preimage meas.nullMeasurableSet]
  congr 1; ext ω
  simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_ofPred_eq, W.underlyingPrime_p_eq_char]
  rw [and_comm]
  exact and_congr_right fun e => (s.place (e ▸ hp) (e ▸ hS)).symm

theorem weight_ne_zero (pos : 0 < ∫ v, V.raw A x v) {v : AlgebraicPrime} :
    (V.weight A x).d v ≠ 0 ↔ v.p ∈ Galois.window V.S x ∧ v.frob ∈ A := by
  rw [s.weight_d pos, div_ne_zero_iff, V.raw_ne_zero_iff_mem_window, and_iff_left pos.ne']

theorem law_frob (pos : 0 < ∫ v, V.raw A x v) (s' : V.Stable n A') (sub : A' ⊆ A) :
    (V.weight A x).law.real {v | v.frob ∈ A'} = (∫ v, V.raw A' x v) / ∫ v, V.raw A x v := by
  have e : {v : AlgebraicPrime | v.frob ∈ A'} =ᵐ[(V.weight A x).law] {v : AlgebraicPrime | v.p ∈ Galois.window V.S x ∧ v.frob ∈ A'} := by
    filter_upwards [(V.weight A x).ae_ne_zero] with v h
    exact propext (and_iff_right ((s.weight_ne_zero pos).1 h).1).symm
  rw [measureReal_congr e, Weight.law_real, ← integral_indicator (s'.locConst_window x).measurableSet, ← integral_div]
  congr 1; ext v
  by_cases m : v.p ∈ Galois.window V.S x ∧ v.frob ∈ A'
  · rw [Set.indicator_of_mem (by exact m), s.weight_d pos, V.primeWeight_eq m.1 m.2, V.primeWeight_eq m.1 (sub m.2)]
  · rw [Set.indicator_of_notMem (by exact m), not_not.1 (mt V.raw_ne_zero_iff_mem_window.1 m), zero_div]

theorem law_p_le (pos : 0 < ∫ v, V.raw A x v) (B : Set ℕ) : (V.weight A x).law.real {v | v.p ∈ B} ≤
    (∑ q ∈ Galois.window ∅ x, B.indicator (fun q => log q / q) q) / ∫ v, V.raw A x v := by
  rw [Weight.law_real, ← integral_indicator (AlgebraicPrime.measurableSet_p (· ∈ B)),
    ← AlgebraicPrime.integral_p fun _ w => .inr (Galois.mem_window.1 w).1, ← integral_div]
  refine integral_mono ((V.weight A x).simple.integrable.indicator (AlgebraicPrime.measurableSet_p (· ∈ B)))
    (((AlgebraicPrime.locConst_p (B.indicator fun q => log q / q)).simple_ite _).div_const _).integrable fun v => ?_
  by_cases b : v.p ∈ B
  · simp only [Set.indicator_of_mem b, Set.indicator_of_mem (s := {v : AlgebraicPrime | v.p ∈ B}) b, s.weight_d pos]
    gcongr
    by_cases m : V.raw A x v = 0
    · rw [m]; positivity
    · obtain ⟨w, m⟩ := V.raw_ne_zero_iff_mem_window.1 m
      have w' : v.p ∈ Galois.window ∅ x := by simp_all [Galois.mem_window]
      simp [V.primeWeight_eq w m, w']
  · simp [b]

end GalRep.Stable

namespace Shtuka
variable {V : I → GalRep R O} {tr : O →ₗ[R] R} {A A' : I → Set GalQ} {B : I → Set ℕ} {n e : ℕ} {p : I → ℕ} {c : ℝ}

theorem window_sizeLE {S : I → Finset ℕ} {a : ℝ} (w : ∀ᶠ i in I.𝒰, p i ∈ Galois.window (S i) (x i)) (h : I.SizeLE x a) :
    I.SizeLE (fun i => p i) a :=
  (h.const_mul 2).of_le (w.mono fun _ w => by simpa using (window_bounds w).2.2)

theorem window_large {S : I → Finset ℕ} (w : ∀ᶠ i in I.𝒰, p i ∈ Galois.window (S i) (x i)) (h : Large x) :
    Large fun i => (p i : ℝ) := h.mono (w.mono fun _ w => (window_bounds w).2.1)

theorem window_good (w : ∀ᶠ i in I.𝒰, p i ∈ Galois.window (V i).S (x i)) (h : I.Moderate x) : Good V p :=
  ⟨w.mono fun _ w => (Galois.mem_window.1 w).1, w.mono fun _ w => (Galois.mem_window.1 w).2.1,
    h.imp fun _ => window_sizeLE w⟩

theorem Frames.of {g : I → Fin (Module.finrank R O) → GalQ} (h : ∀ᶠ i in I.𝒰, (V i).IsFrame e (g i)) :
    Frames V fun i => ⋃ j, (V i).cls e (g i j) := ⟨e, h.mono fun _ f => ⟨_, f, rfl⟩⟩

theorem Frames.exists_frame (h : Frames V A) : ∃ (e : ℕ) (g : I → Fin (Module.finrank R O) → GalQ),
    ∀ᶠ i in I.𝒰, (V i).IsFrame e (g i) ∧ A i = ⋃ j, (V i).cls e (g i j) := h.imp fun _ h => I.skolem h

theorem Frames.congr (h : Frames V A) (eq : ∀ᶠ i in I.𝒰, A i = A' i) : Frames V A' :=
  h.imp fun _ h => by filter_upwards [h, eq] with i a b using b ▸ a

theorem Frames.stable (h : Frames V A) : ∃ n, ∀ᶠ i in I.𝒰, (V i).Stable n (A i) := by
  obtain ⟨e, h⟩ := h
  exact ⟨e + 1, h.mono fun i ⟨g, _, eq⟩ => eq ▸ (V i).stable_iUnion e g⟩

theorem Frames.sub (h : Frames V A) : ∀ᶠ i in I.𝒰, ∀ g ∈ A i, g ∈ (V i).G := h.stable.choose_spec.mono fun _ s => s.sub

theorem Frames.translate (h : Frames V A) {a b : I → GalQ} (ha : ∀ᶠ i in I.𝒰, a i ∈ (V i).G)
    (hb : ∀ᶠ i in I.𝒰, b i ∈ (V i).G) : Frames V fun i => {σ | a i * σ * b i ∈ A i} :=
  h.imp fun e h => by
    filter_upwards [h, ha, hb] with i ⟨g, f, eq⟩ ha hb
    have f' := f.translate (inv_mem ha) (inv_mem hb)
    refine ⟨_, f', Set.ext fun σ => ?_⟩
    simp only [eq, Set.mem_ofPred_eq, Set.mem_iUnion]
    refine exists_congr fun j => ?_
    rw [← (V i).cls_translate ha hb (f'.mem j)]
    simp [mul_assoc]

theorem Frames.mul_right (h : Frames V A) {b : I → GalQ} (hb : ∀ᶠ i in I.𝒰, b i ∈ (V i).G) :
    Frames V fun i => {σ | σ * b i ∈ A i} := by simpa using h.translate (a := 1) (.of_forall fun _ => one_mem _) hb

theorem Frames.mul_left (h : Frames V A) {a : I → GalQ} (ha : ∀ᶠ i in I.𝒰, a i ∈ (V i).G) :
    Frames V fun i => {σ | a i * σ ∈ A i} := by simpa using h.translate (b := 1) ha (.of_forall fun _ => one_mem _)

namespace Small
variable (hV : Small V tr)
include hV

theorem frames : Frames V fun i => (V i).frame := by
  obtain ⟨e, h⟩ := hV.frame
  obtain ⟨k, hk⟩ := I.exists_eq_const fun i => Fin.ofNat (e + 1) (V i).expo
  refine ⟨k, ?_⟩
  filter_upwards [h, hk] with i ⟨g, f⟩ eq
  have : (k : ℕ) = (V i).expo := eq ▸ Nat.mod_eq_of_lt (Nat.lt_succ_of_le f.expo.1)
  exact this ▸ ⟨_, f.expo.2, rfl⟩

theorem rank_pos : 0 < Module.finrank R O := by
  have := hV.free; have := hV.finite; have := hV.nontrivial
  exact Fin.pos_iff_nonempty.2 (Module.finBasis R O).index_nonempty

theorem index_ker (n : ℕ) : ∃ C : ℕ, ∀ᶠ i in I.𝒰, ((V i).ker n).index ≤ C := by
  have := hV.free; have := hV.finite
  obtain ⟨C, h⟩ := hV.degree
  exact ⟨_, h.mono fun i le => ((V i).index_ker_le n).trans (Nat.mul_le_mul_left _ le)⟩

theorem index_ker_eq (n : ℕ) : ∃ d > 0, ∀ᶠ i in I.𝒰, ((V i).ker n).index = d := by
  obtain ⟨C, h⟩ := hV.index_ker n
  obtain ⟨k, hk⟩ := I.exists_eq_const fun i => Fin.ofNat (C + 1) ((V i).ker n).index
  have : ∀ᶠ i in I.𝒰, ((V i).ker n).index = k := by
    filter_upwards [h, hk] with i le eq using eq ▸ (Nat.mod_eq_of_lt (Nat.lt_succ_of_le le)).symm
  obtain ⟨i, hi⟩ := this.exists
  exact ⟨k, hi ▸ Nat.pos_of_ne_zero Subgroup.FiniteIndex.index_ne_zero, this⟩

theorem cost_poly_level_of_poly {n : I → ℕ} (h : I.Poly fun i => n i) : I.Poly fun i => ((V i).level (n i)).cost := by
  have := hV.free; have := hV.finite
  obtain ⟨C, hC⟩ := hV.degree
  have d : I.Poly fun i => (V i).G.index := (Index.Poly.const C).of_le (hC.mono fun _ le => by simpa using le)
  exact ((d.mul (((h.mul (.const _)).mul (.const _)).add d)).add hV.ramified).of_le
    (.of_forall fun i => (abs_of_nonneg ((V i).cost_level_bound_nonneg _)).trans_le ((V i).cost_level_complexity_le _))

theorem smallOn (hx : I.Admissible x) : SmallOn V tr x 0 := by
  obtain ⟨C, h⟩ := hV.traces
  refine ⟨_, .empty, fun v hv => ?_⟩
  have w := hv.mono fun _ h => h.1
  have N := Index.Negligible.pow (window_sizeLE w hx.negligible) C
  have : ∀ᶠ i in I.𝒰, ∃ m u : ℤ, m ≠ 0 ∧ |m| ≤ (v i).p ^ C ∧ |u| ≤ (v i).p ^ C ∧ m * tr ((V i).ρ (v i).frob) = u := by
    filter_upwards [h, hv, (window_large w hx.large).ge C] with i h ⟨w, _, m⟩ le
    exact h _ (Galois.mem_window.1 w).1 (mod_cast le) (Galois.mem_window.1 w).2.1 m
  obtain ⟨m, this⟩ := I.skolem this
  obtain ⟨u, this⟩ := I.skolem this
  exact ⟨m, u, Index.SizeLE.of_le N (this.mono fun _ h => mod_cast h.2.1),
    Index.SizeLE.of_le N (this.mono fun _ h => mod_cast h.2.2.1), this.mono fun _ h => ⟨h.1, h.2.2.2⟩⟩

end Small

theorem smallOn_of_rpow {l : O →ₗ[R] R} {θ a : ℝ} (hx : Large x) (ha : I.SizeLE x a) (hθ : 0 ≤ θ)
    (h : ∃ C : ℝ, ∀ᶠ i in I.𝒰, ∀ v : AlgebraicPrime, v.p.Prime → C ≤ v.p → v.p ∉ (V i).S → v.frob ∈ (V i).G →
      ∃ u : ℤ, l ((V i).ρ v.frob) = u ∧ |(u : ℝ)| ≤ C * (v.p : ℝ) ^ θ) : SmallOn V l x (θ * a) := by
  obtain ⟨C, h⟩ := h
  refine ⟨_, .empty, fun v hv => ?_⟩
  have w := hv.mono fun _ h => h.1
  obtain ⟨b, -, hb⟩ := (window_sizeLE w ha).moderate.exists_hasSize ((window_large w hx).ge 1)
  have : ∀ᶠ i in I.𝒰, ∃ u : ℤ, l ((V i).ρ (v i).frob) = u ∧ |(u : ℝ)| ≤ C * ((v i).p : ℝ) ^ θ := by
    filter_upwards [h, hv, (window_large w hx).ge C] with i h ⟨w, _, m⟩ le
    exact h _ (Galois.mem_window.1 w).1 le (Galois.mem_window.1 w).2.1 m
  obtain ⟨u, this⟩ := I.skolem this
  exact ⟨fun _ => 1, u, .const _, (((hb.rpow θ).sizeLE.const_mul C).of_le (this.mono fun _ h => h.2)).mono
    (mul_le_mul_of_nonneg_left (hb.sizeLE_iff.1 (window_sizeLE w ha)) hθ), this.mono fun _ h => by simp [h.1]⟩

theorem Frames.exists_haar (h : Frames V A) (hV : Small V tr) : ∃ c > 0, ∀ᶠ i in I.𝒰, haar.real (A i) = c := by
  have := hV.free; have := hV.finite; have := hV.rank_pos
  obtain ⟨e, h⟩ := h
  obtain ⟨d, pos, hd⟩ := hV.index_ker_eq (e + 1)
  refine ⟨Module.finrank R O / d, by positivity, ?_⟩
  filter_upwards [h, hd] with i ⟨g, f, eq⟩ hd
  rw [eq, f.haar_eq, hd]

variable [Chebotarev]

theorem Large.chebotarev (hx : Large x) {H : I → Subgroup GalQ} {S : I → Finset ℕ} (hH : I.Poly fun i => (H i).index)
    (hS : I.Poly fun i => Galois.logSum (S i)) (o : ∀ i, IsOpen (H i : Set GalQ)) (u : ∀ i, Galois.Unram (S i) (H i))
    (k : ℕ) : ∀ᶠ i in I.𝒰, ∀ A : Set GalQ, (∀ g ∈ A, ∀ k ∈ H i, g * k ∈ A) →
      |∑ p ∈ Galois.window (S i) (x i), log p / p * Galois.frobShare A p - haar.real A / 2| ≤ (I.U i ^ k)⁻¹ := by
  obtain ⟨C, -, h⟩ := Chebotarev.window
  filter_upwards [hx.poly (((((Index.Poly.const C).mul hH).mul ((Index.Poly.const 1).add hS)).mul
    (Index.Poly.unit.pow k)).pow 12)] with i le A inv
  exact h _ _ _ _ _ (o i) (u i) inv (inv_pos.2 (pow_pos (I.U_pos i) k))
    (inv_le_one_of_one_le₀ (one_le_pow₀ (I.one_le i))) (by rwa [div_inv_eq_mul])

theorem Large.tendsto_window (hx : Large x) {S : I → Finset ℕ} (hS : I.Poly fun i => Galois.logSum (S i)) :
    Tendsto (fun i => ∑ p ∈ Galois.window (S i) (x i), log p / p) I.𝒰 (𝓝 (1 / 2)) := by
  refine tendsto_sub_nhds_zero_iff.1 (squeeze_zero_norm' ?_ (I.tendsto_div 1))
  filter_upwards [hx.chebotarev (H := fun _ => ⊤) (.const _) hS (by simp) (fun _ _ _ _ _ => trivial) 1] with i h
  have := h .univ (by simp)
  rw [Finset.sum_congr rfl (g := fun p : ℕ => log p / p) fun p w => by
    simp [Galois.frobShare, Measure.real, AlgebraicPrime.volume_over (.inr (Galois.mem_window.1 w).1)]] at this
  simpa using this

namespace Small
variable (hV : Small V tr) (hx : Large x)
include hV hx

theorem eventually_abs_integral_raw_sub_half_haar_le (n k : ℕ) : ∀ᶠ i in I.𝒰, ∀ A, (V i).Stable n A →
    |(∫ v, (V i).raw A (x i) v) - haar.real A / 2| ≤ (I.U i ^ k)⁻¹ := by
  obtain ⟨C, hC⟩ := hV.index_ker n
  filter_upwards [hx.chebotarev (H := fun i => (V i).ker n) ((Index.Poly.const C).of_le (hC.mono fun _ le => by simpa using le))
    hV.ramified (fun i => (V i).isOpen_ker n) (fun i => (V i).unram_ker n) k] with i h A s
  exact s.integral_raw_eq_sum_frobShare _ ▸ h A s.right

theorem tendsto_integral_raw_of_stable (s : ∀ᶠ i in I.𝒰, (V i).Stable n (A i)) (h : ∀ᶠ i in I.𝒰, haar.real (A i) = c) :
    Tendsto (fun i => ∫ v, (V i).raw (A i) (x i) v) I.𝒰 (𝓝 (c / 2)) := by
  refine tendsto_sub_nhds_zero_iff.1 (squeeze_zero_norm' ?_ (I.tendsto_div 1))
  filter_upwards [hV.eventually_abs_integral_raw_sub_half_haar_le hx n 1, s, h] with i a s h
  simpa [h] using a _ s

theorem exists_prime (s : ∀ᶠ i in I.𝒰, (V i).Stable n (A i)) (pos : 0 < c) (h : ∀ᶠ i in I.𝒰, haar.real (A i) = c)
    (r : I.Rare x B) : ∃ p : I → ℕ, ∀ᶠ i in I.𝒰,
      p i ∈ Galois.window (V i).S (x i) ∧ p i ∉ B i ∧ c / 2 ≤ Galois.frobShare (A i) (p i) := by
  refine I.skolem (P := fun i p => p ∈ Galois.window (V i).S (x i) ∧ p ∉ B i ∧ c / 2 ≤ Galois.frobShare (A i) p) ?_
  filter_upwards [s, (((hx.tendsto_window hV.ramified).mul_const (c / 2)).add (Index.rare_iff.1 r)).eventually_lt
    (hV.tendsto_integral_raw_of_stable hx s h) (by linarith)] with i s lt
  by_contra! no
  refine lt.not_ge ?_
  have nn (q : ℕ) : 0 ≤ (B i).indicator (fun q => log q / q) q := Set.indicator_nonneg (fun _ _ => by positivity) q
  have sub : Galois.window (V i).S (x i) ⊆ Galois.window ∅ (x i) := fun q w => by
    obtain ⟨a, -, b⟩ := Galois.mem_window.1 w
    exact Galois.mem_window.2 ⟨a, by simp, b⟩
  refine le_trans ?_ (add_le_add le_rfl (Finset.sum_le_sum_of_subset_of_nonneg sub fun q _ _ => nn q))
  rw [s.integral_raw_eq_sum_frobShare, Finset.sum_mul, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun q w => ?_
  by_cases b : q ∈ B i
  · rw [Set.indicator_of_mem b]
    exact le_add_of_nonneg_of_le (by positivity) (mul_le_of_le_one_right (by positivity) (frobShare_le _ _))
  · exact le_add_of_le_of_nonneg (mul_le_mul_of_nonneg_left (no q w b).le (by positivity)) (nn q)

theorem exists_prime_cls (e : ℕ) {g : I → GalQ} (hg : ∀ᶠ i in I.𝒰, g i ∈ (V i).G) (r : I.Rare x B) :
    ∃ c > 0, ∃ v : I → AlgebraicPrime, ∀ᶠ i in I.𝒰, (v i).p ∈ Galois.window (V i).S (x i) ∧ (v i).p ∉ B i ∧
      (v i).frob ∈ (V i).cls e (g i) ∧ ∀ W : HeightedPlaceSystem, c ≤ (W.above (v i).p).real {ω | W.frob ω ∈ (V i).cls e (g i)} := by
  obtain ⟨d, pos, hd⟩ := hV.index_ker_eq (e + 1)
  obtain ⟨p, hp⟩ := hV.exists_prime hx (A := fun i => (V i).cls e (g i)) (c := (d : ℝ)⁻¹)
    (.of_forall fun i => (V i).stable_cls e _) (by positivity)
    (by filter_upwards [hg, hd] with i a b; rw [(V i).haar_cls a, b]) r
  have pos' : 0 < (d : ℝ)⁻¹ / 2 := by positivity
  have : ∀ᶠ i in I.𝒰, ∃ v : AlgebraicPrime, v.p = p i ∧ v.frob ∈ (V i).cls e (g i) :=
    hp.mono fun i h => nonempty_of_measureReal_ne_zero (pos'.trans_le h.2.2).ne'
  obtain ⟨v, hv⟩ := I.skolem this
  refine ⟨_, pos', v, ?_⟩
  filter_upwards [hp, hv] with i ⟨w, b, le⟩ ⟨eq, m⟩
  rw [eq]
  exact ⟨w, b, m, fun W => le.trans_eq
    (((V i).stable_cls e _).above_real W (Galois.mem_window.1 w).1 (Galois.mem_window.1 w).2.1).symm⟩

theorem exists_frame_primes (r : I.Rare x B) : ∃ (e : ℕ) (v : Fin (Module.finrank R O) → I → AlgebraicPrime),
    (∀ᶠ i in I.𝒰, (V i).IsFrame e fun j => (v j i).frob) ∧
      ∀ j, ∀ᶠ i in I.𝒰, (v j i).p ∈ Galois.window (V i).S (x i) ∧ (v j i).p ∉ B i := by
  obtain ⟨e, h⟩ := hV.frame
  obtain ⟨g, h⟩ := I.skolem h
  choose c _ v hv using fun j => hV.exists_prime_cls hx e (g := (g · j)) (h.mono fun _ f => f.mem j) r
  refine ⟨e, v, ?_, fun j => (hv j).mono fun _ h => ⟨h.1, h.2.1⟩⟩
  filter_upwards [h, eventually_all.2 hv] with i f hv using f.of_mem_cls fun j => (hv j).2.2.1

end Small

namespace Frames
variable (h : Frames V A) (hV : Small V tr) (hx : Large x)
include h hV hx

theorem tendsto_integral_raw (eq : ∀ᶠ i in I.𝒰, haar.real (A i) = c) :
    Tendsto (fun i => ∫ v, (V i).raw (A i) (x i) v) I.𝒰 (𝓝 (c / 2)) := hV.tendsto_integral_raw_of_stable hx h.stable.choose_spec eq

theorem le_integral : ∃ c > 0, ∀ᶠ i in I.𝒰, c ≤ (∫ v, (V i).raw (A i) (x i) v) ∧ ∫ v, (V i).raw (A i) (x i) v ≤ 1 := by
  obtain ⟨c, pos, eq⟩ := h.exists_haar hV
  have one : c ≤ 1 := eq.exists.choose_spec ▸ measureReal_le_one
  exact ⟨c / 4, by positivity, h.tendsto_integral_raw hV hx eq (Icc_mem_nhds (by linarith) (by linarith))⟩

theorem integral_pos : ∀ᶠ i in I.𝒰, 0 < ∫ v, (V i).raw (A i) (x i) v := by
  obtain ⟨c, pos, le⟩ := h.le_integral hV hx
  exact le.mono fun _ le => pos.trans_le le.1

theorem weight_d : ∀ᶠ i in I.𝒰, ∀ v,
    ((V i).weight (A i) (x i)).d v = (V i).raw (A i) (x i) v / ∫ u, (V i).raw (A i) (x i) u := by
  filter_upwards [h.stable.choose_spec, h.integral_pos hV hx] with i s pos using s.weight_d pos

theorem weight_ne_zero : ∀ᶠ i in I.𝒰, ∀ v,
    ((V i).weight (A i) (x i)).d v ≠ 0 ↔ v.p ∈ Galois.window (V i).S (x i) ∧ v.frob ∈ A i := by
  filter_upwards [h.stable.choose_spec, h.integral_pos hV hx] with i s pos v using s.weight_ne_zero pos

theorem le_weight : ∀ᶠ i in I.𝒰, ∀ v, ((V i).weight (A i) (x i)).d v ≠ 0 → 1 / (4 * x i) ≤ ((V i).weight (A i) (x i)).d v := by
  obtain ⟨c, pos, le⟩ := h.le_integral hV hx
  filter_upwards [le, h.weight_d hV hx] with i le eq v ne
  rw [eq] at ne ⊢
  exact ((V i).le_primeWeight (div_ne_zero_iff.1 ne).1).trans (le_div_self ((V i).unnormalised_nonneg ..) (pos.trans_le le.1) le.2)

theorem weight_le : ∃ C > 0, ∀ᶠ i in I.𝒰, ∀ v, ((V i).weight (A i) (x i)).d v ≤ C * ((1 + log (x i)) / x i) := by
  obtain ⟨c, pos, le⟩ := h.le_integral hV hx
  refine ⟨c⁻¹, by positivity, ?_⟩
  filter_upwards [le, h.weight_d hV hx, hx.ge 1] with i le eq one v
  have := (V i).primeWeight_le (A := A i) one v
  rw [eq, inv_mul_eq_div]
  exact div_le_div₀ (((V i).unnormalised_nonneg ..).trans this) this pos le.1

theorem weight_le_pow (k : ℕ) : ∀ᶠ i in I.𝒰, ∀ v, ((V i).weight (A i) (x i)).d v ≤ (I.U i ^ k)⁻¹ := by
  obtain ⟨C, pos, le⟩ := h.weight_le hV hx
  filter_upwards [le, hx.div_log.div_poly (.const C) (.of_forall fun _ => pos) k] with i le big v
  refine (le v).trans (le_of_eq_of_le ?_ (inv_anti₀ (pow_pos (I.U_pos i) k) big))
  rw [inv_div, div_div_eq_mul_div, mul_div_assoc]

theorem tendsto_rare (r : I.Rare x B) : Tendsto (fun i => ((V i).weight (A i) (x i)).law {v | v.p ∈ B i}) I.𝒰 (𝓝 0) := by
  obtain ⟨c, pos, eq⟩ := h.exists_haar hV
  have t := (Index.rare_iff.1 r).div (h.tendsto_integral_raw hV hx eq) (by positivity)
  rw [zero_div] at t
  refine (ENNReal.tendsto_toReal_zero_iff).1 (squeeze_zero' (.of_forall fun _ => ENNReal.toReal_nonneg) ?_ t)
  filter_upwards [h.stable.choose_spec, h.integral_pos hV hx] with i s pos using s.law_p_le pos (B i)

theorem nearly (r : I.Rare x B) : ∀ᶠ v in I.nearly fun i => ((V i).weight (A i) (x i)).law,
    ∀ᶠ i in I.𝒰, (v i).p ∈ Galois.window (V i).S (x i) ∧ (v i).p ∉ B i ∧ (v i).frob ∈ A i := by
  refine ⟨fun i => {v | v.p ∈ B i} ∪ {v | ¬ ((V i).weight (A i) (x i)).d v ≠ 0}, ?_, fun v hv => ?_⟩
  · refine (h.tendsto_rare hV hx r).congr fun i => le_antisymm (measure_mono Set.subset_union_left) ?_
    exact (measure_union_le _ _).trans (by rw [ae_iff.1 (Weight.ae_ne_zero _), add_zero])
  · filter_upwards [hv, h.weight_ne_zero hV hx] with i a b
    have := (b _).1 fun z => a (.inr (not_not.2 z))
    exact ⟨this.1, fun m => a (.inl m), this.2⟩

end Frames

theorem Small.tendsto_class_probability_inv_finrank (hV : Small V tr) (hx : Large x) {g : I → Fin (Module.finrank R O) → GalQ}
    (f : ∀ᶠ i in I.𝒰, (V i).IsFrame e (g i)) (j) :
    Tendsto (fun i => (∫ v, (V i).raw ((V i).cls e (g i j)) (x i) v) / ∫ v, (V i).raw (⋃ j, (V i).cls e (g i j)) (x i) v)
      I.𝒰 (𝓝 (Module.finrank R O : ℝ)⁻¹) := by
  have := hV.free; have := hV.finite; have := hV.rank_pos
  obtain ⟨d, pos, hd⟩ := hV.index_ker_eq (e + 1)
  have a := hV.tendsto_integral_raw_of_stable hx (A := fun i => (V i).cls e (g i j)) (c := (d : ℝ)⁻¹) (.of_forall fun i => (V i).stable_cls e _)
    (by filter_upwards [f, hd] with i a b; rw [(V i).haar_cls (a.mem j), b])
  have b := (Frames.of f).tendsto_integral_raw hV hx (c := Module.finrank R O / d) (by filter_upwards [f, hd] with i a b; rw [a.haar_eq, b])
  have eq : (Module.finrank R O : ℝ)⁻¹ = (d : ℝ)⁻¹ / 2 / (Module.finrank R O / d / 2) := by field_simp
  exact eq ▸ a.div b (by positivity)

theorem Small.tendsto_law_cls (hV : Small V tr) (hx : Large x) {g : I → Fin (Module.finrank R O) → GalQ}
    (f : ∀ᶠ i in I.𝒰, (V i).IsFrame e (g i)) (j) :
    Tendsto (fun i => ((V i).weight (⋃ j, (V i).cls e (g i j)) (x i)).law.real {v | v.frob ∈ (V i).cls e (g i j)})
      I.𝒰 (𝓝 (Module.finrank R O : ℝ)⁻¹) := by
  refine (hV.tendsto_class_probability_inv_finrank hx f j).congr' ?_
  filter_upwards [(Frames.of f).integral_pos hV hx] with i pos
  exact (((V i).stable_iUnion e _).law_frob pos ((V i).stable_cls e _) (Set.subset_iUnion (fun j => (V i).cls e (g i j)) j)).symm

end Shtuka
end ShtukaTheory
