import Gln.GaussianModel.TensorProducts.Crossing.OneCuspFormFactor
import Gln.GaussianModel.TensorProducts.Crossing.DenseTests
import Gln.GaussianModel.TensorProducts.Base.GoodBands
import Gln.GaussianModel.TensorProducts.Base.Label

noncomputable section
namespace GaussianTensorProducts
open Grand Grand.Limit Real _root_.GaussianTensorProducts.Cross Finset

variable {I P ι : Type} {n N : I → ℕ} [Fintype I] [Setting I n P] {R α β ω : ι → ℝ} {𝒯 : Theory R P} {F : ∀ k, GL (Fin (n k)) 𝔸 → ℂ}
  {A : ∀ k, GaussianFoundations.Ideles.Place ℚ → Fin (n k) → ℂ} {ρ v : ℝ} {X X' : ι → Loc P} {q j : ι → ℕ} {a : ι → ℝ → ℂ} {B W : ι → P → ℝ} {y : ι → Cls P}

theorem Cross.five_le {k} (h : 𝒯.Sharp fun _ => chain k) {i p} {q : ℕ} (o : p ∈ 𝒯.good i) (pr : q.Prime) (z : 0 < zp q p) : 5 ≤ q := by
  have := (FormsAsCovers.Tube.zParameter_mul (c := det p) (d := 2) (M := 3) (z_eq_zero_of_zp_pos z) (by simp)).symm.trans ((chain_fibreAt k p 6).symm.trans (h.six i p o))
  exact pr.five_le_of_ne_two_of_ne_three (by rintro rfl; linarith [fibreWeight_nonneg 3 p]) (by rintro rfl; linarith [fibreWeight_nonneg 2 p])

theorem Cross.good_subset {k} (h : 𝒯.Sharp fun _ => chain k) (i) : 𝒯.good i ⊆ placesOver {q | 5 ≤ q} := fun p o => by
  obtain ⟨d, z⟩ := h.pos i p o
  rw [chain_fibreAt] at z
  induction d using induction_on_primes with
  | zero => simp [zp, Chain.zp, z_eq_zero_of_zp_pos z, Chain.anomaly, Chain.shrink, Chain.G_origin] at z
  | one => simp [zp] at z
  | prime_mul q d pr ih =>
    obtain rfl | ne := eq_or_ne d 0
    · exact ih z
    obtain l | l := lt_or_ge 0 (zp q p)
    · exact ⟨q, five_le h o pr l, pr, l⟩
    exact ih (by linarith [FormsAsCovers.Tube.zParameter_mul (c := det p) (z_eq_zero_of_zp_pos z) (mul_ne_zero pr.ne_zero ne)])

theorem Cross.squares_eq [Nonempty I] {p : P} {a : ℝ → ℂ} {α t} (o : ∀ k, Obeys (chain k p) (tau p)) (r : 0 < ρ) (r' : ρ ≤ 1 / 8) (h : ∀ s, a s ≠ 0 → |s - α| ≤ ρ / 2) :
    squares (fun k => trunc (F k) t) a p = a (spot α p) * ∏ k, starRingEnd ℂ (cuspLabel F ρ t α k p) * cuspLabel F ρ t α k p := by
  obtain ⟨k⟩ := ‹Nonempty I›
  rw [squares, finsum_spot (F := trunc (F k) t) (α := α) (o k) fun s z => ⟨by linarith [h s (left_ne_zero_of_mul z)], fun e => z (by rw [prod_eq_zero (mem_univ k) (by simp [e])]; simp)⟩]
  refine mul_eq_mul_left_iff.2 (or_iff_not_imp_right.2 fun z => ?_)
  simp [cuspLabel, fun k => weight_spot (F := F k) (α := α) (t := t) (o k) fun _ z => (abs_of_factorCutoff r z).trans (by linarith), factorCutoff_one r (h _ z), Complex.conj_mul']

theorem HasVolume.hasNum [Nonempty I] {B : I → ι → ℝ} {x E : I → ι → P → ℝ} (vol : HasVolume P N F v) (vec : ∀ k, IsVector (N k) (A k) (F k))
    (w : ∀ k, 𝒯.Weighs (fun _ => chain k) (B k) α (x k) (E k) fun i => cuspWeight (F k) (factorCutoff ρ) (R i) (α i)) (level : ∀ k i, N k ∈ 𝒯.levels (fun _ => chain k) i)
    (r : 0 < ρ) (r' : ρ ≤ 1 / 8) (f : IsFibre 𝒯 fun i => zp (q i)) (ne : ∀ i, q i ≠ 0) (bq : Bounded R fun i => (q i : ℝ)) (prime : Volume.HasPrime R 𝒯.good) (ha : Volume.Profiles R (ρ / 2) α a)
    (obeys : ∀ k i, ∀ p ∈ 𝒯.good i, Obeys (chain k p) (tau p)) {c t : ι → ℂ} (b : Bounded R c) {u : ι → P → ℂ}
    (e : ∀ i p, u i p = c i * (a i (spot (α i) p) * ∏ k, starRingEnd ℂ (cuspLabel F ρ (R i) (α i) k p) * cuspLabel F ρ (R i) (α i) k p))
    (h : HasNum 𝒯 (fun i => zp (q i)) (fun i => divisorCondition (fun p => u i p * least (E · i) p) * ∏ k, (dv (x k i) * (dv (x k i) - dv (E k i))) ^ (n k - 1)) (fun i => zp (q i)) t) :
    Negligible R fun i => t i - (-1) ^ (half n - 1) * log (q i) * c i * (v * ∫ σ, a i σ * exp (-(half n * σ))) := by
  classical
  have hμ := Cross.slim_least_of_forall fun k => (w k).slim
  have sq (i p o) := squares_eq (F := F) (t := R i) (obeys · i p o) r r' fun _ => ha.short (i := i)
  have low {k u} (l : 𝒯.Label (E k) u) : 𝒯.Label _ u := lower_test l hμ fun _ _ _ => Cross.le_least.1 le_rfl k
  have label : 𝒯.Label (fun i => least (E · i)) fun i => squares (fun k => trunc (F k) (R i)) (a i) := by
    obtain ⟨⟨k⟩, K, bK, lip⟩ := And.intro ‹Nonempty I› ha.lipschitz
    have := Factors.neZero P k
    have short {i s} (z : a i (s + α i) ≠ 0) : |s| ≤ ρ / 2 := by simpa using ha.short z
    have w' : 𝒯.Weighs _ _ _ _ _ _ := ⟨(w k).ends, (vec k).weights (χ := fun i s => a i (s + α i)) ha.position (level k) bK (fun i s t => by simpa using lip i (s + α i) (t + α i))
      fun _ _ z => by linarith [short z], fun i _ z => (w k).height i (mul_ne_zero (by simp [factorCutoff_one r (short (left_ne_zero_of_mul z))]) (right_ne_zero_of_mul z))⟩
    refine ((low (w'.label.mul (w k).label.conj)).mul (.prod (s := univ.erase k) hμ fun k _ => low ((w k).label.conj.mul (w k).label))).congr fun i p o _ => ?_
    rw [sq i p o, ← mul_prod_erase _ _ (mem_univ k), cuspLabel, weight_spot (obeys k i p o) fun _ z => (short z).trans_lt (by linarith),
      weight_spot (obeys k i p o) fun _ z => (abs_of_factorCutoff r z).trans (by linarith), sub_add_cancel]
    by_cases z : a i (spot (α i) p) = 0
    · simp [z]
    rw [factorCutoff_one r (ha.short z)]; ring
  have test {ϑ} (s : 𝒯.Slim ϑ) : 𝒯.IsTest ϑ fun i => volumeClass (x · i) (E · i) :=
    .prod s fun k _ => .pow (.mul (.neg (.dv s (w k).isCut.good)) (.sub (.dv s (w k).isCut.good) (.dv s (w k).slim.1))) _
  let σ := f.site f.fibre fun _ _ _ => le_rfl
  obtain ⟨t', k⟩ := Site.Small.exists_val (σ := σ) ⟨f.fibre.1, .refl f.fibre⟩ (.mul (.divisorCondition f.fibre (good_label label hμ fun _ _ _ => le_rfl)) (test f.fibre))
  replace k := (k.num f.fibre.1 .refl fun _ _ _ => rfl).congr fun _ => mul_one _
  obtain ⟨_, y, ev, near⟩ := f.exists_evals label test k
  replace ev := vol prime level { ha with short := fun z => by linarith [ha.short z] } (fun k => (w k).ends)
    (fun k i _ z => (w k).height i (mul_ne_zero (by simp [factorCutoff_one r (ha.short (left_ne_zero_of_mul z))]) (right_ne_zero_of_mul z))) ev
  replace b := (Bounded.const ((-1 : ℂ) ^ (half n - 1))).mul b
  obtain ⟨y', k, near'⟩ := k
  have same := h.eq f.lies ((k.smul b).null f.fibre (((Theory.Null.divisorCondition (w := fun i p => c i * (squares (fun k => trunc (F k) (R i)) (a i) p * least (E · i) p) - u i p * least (E · i) p)
    (.of_eq_zero fun i p o => by rw [e, sq i p o]; ring)).mul ((test f.fibre).smul (.const ((-1 : ℂ) ^ (half n - 1)))).tame).congr fun i => by
      have : (-1 : ℂ) ^ (half n - 1) • volumeClass (x · i) (E · i) = ∏ k, (dv (x k i) * (dv (x k i) - dv (E k i))) ^ (n k - 1) := by
        rw [half, Nat.add_sub_cancel_left, ← prod_pow_eq_pow_sum, volumeClass, ← prod_smul]; simp only [← smul_pow, neg_one_smul, neg_mul, neg_neg]
      rw [mul_comm _ (c i), mul_smul, ← mul_smul_comm ((-1 : ℂ) ^ _), this, complexDivisor_sub, complexDivisor_mul, ← smul_mul_assoc]; ring) .refl)
  refine (((b.mul_negligible (near'.sub near)).sub same).add ((b.mul (Base.bounded_log bq).ofReal).mul_negligible ev)).congr fun i => ?_
  simp only [class_fibreAt (ne i), smul_mul_assoc, map_smul, smul_eq_mul]; ring

theorem Theory.IsProduct.crossing [Nonempty I] (x : 𝒯.full.IsProduct F ρ α X) (x' : 𝒯.full.IsProduct F ρ β X') (vec : ∀ k, IsVector (N k) (A k) (F k))
    (vol : HasVolume P N F v) (level : ∀ k i, N k ∈ 𝒯.levels (fun _ => chain k) i) (r : 0 < ρ) (r' : ρ ≤ 1 / 8)
    (prime : ∀ i, (q i).Prime) (bq : Bounded R fun i => (q i : ℝ)) (good : ∀ i p, 0 < zp (q i) p → p ∈ 𝒯.good i) (away : ∀ i k, ¬q i ∣ N k)
    (apart : ∀ i, |α i - β i - j i * log (q i)| ≤ 1 / 2) (ha : Volume.Profiles R (ρ / 2) α a) (hb : ∀ i σ, a i σ ≠ 0 → |σ - j i * log (q i) - β i| ≤ ρ / 2)
    (bω : Bounded R ω) (two : ∀ i, 2 ≤ ω i) (g : 𝒯.full.Good W) (le : 𝒯.full.Below W fun i => zp (q i))
    (eq : ∀ i p, 0 < zp (q i) p → ω i * zp (q i) p < strip ρ (α i) p → a i (spot (α i) p) ≠ 0 → W i p = zp (q i) p) (lies : Over R 𝒯.good B)
    (h : Evals R 𝒯.good B (fun i => dv (fun p => max (strip ρ (α i) p - ω i * zp (q i) p) 0) *
      (cut (strip ρ (α i)) * lab (fun p => a i (spot (α i) p)) * (Loc.conj (X i) * X' i))) W y) (bβ : Bounded R fun i => exp |β i|) :
    Negligible R fun i => deg (y i) -
      (-1) ^ (half n - 1) * log (q i) * (∏ k, Cross.power (q i) (j i) (A k (place (q i)))) * (v * ∫ σ, a i σ * exp (-(half n * σ))) := by
  wlog cases : j = 0 ∨ ∀ i, j i ≠ 0 generalizing ι
  · replace this {κ} (e : κ → ι) := this (𝒯 := 𝒯.comp e) (j := (j <| e ·)) (a := (a <| e ·))
      (let ⟨_, _, _, w, h⟩ := x; ⟨_, _, _, fun k => weighs_comp (w k) e, congrArg (· ∘ e) h⟩) (let ⟨_, _, _, w, h⟩ := x'; ⟨_, _, _, fun k => weighs_comp (w k) e, congrArg (· ∘ e) h⟩)
      (fun k _ => level k _) (prime <| e ·) (bq.comp e) (good <| e ·) (away <| e ·) (apart <| e ·) ⟨ha.1.comp e, ha.2, let ⟨_, b, l⟩ := ha.3; ⟨_, b.comp e, (l <| e ·)⟩⟩ (hb <| e ·)
      (bω.comp e) (two <| e ·) (g.comp e) (le.comp e) (eq <| e ·) (NegligibleOn.comp lies e) (h.comp e) (bβ.comp e)
    exact .by_cases (j · = 0) (this Subtype.val (.inl (funext (·.2)))) (this Subtype.val (.inr (·.2)))
  obtain ⟨⟨H, x, E, w, rfl⟩, ⟨H', x', E', w', rfl⟩, ⟨k₀⟩⟩ := And.intro x (And.intro x' ‹Nonempty I›)
  have primes := good_subset (w k₀).isCut.sharp
  have obeys (k i p) (o : p ∈ 𝒯.good i) : Obeys (chain k p) (tau p) := let ⟨_, _, _, z⟩ := primes i o; Factors.obeys k z
  have big {i p} (o : p ∈ 𝒯.good i) (z : 0 < zp (q i) p) : 4 / 3 < log (q i) := by
    have := log_le_log (x := 2 ^ (2 : ℕ)) (y := q i) (by simp) (mod_cast (five_le (w k₀).isCut.sharp o (prime i) z).trans' (by simp))
    rw [log_pow] at this; push_cast at this; linarith [log_two_gt_d9]
  have roof : 𝒯.full.HasVerticalGraphs fun i => |α i| + 1 := hasVerticalGraphs_full (fun i _ o => z_of_over (primes i o)) (fun _ => by positivity) ((ha.1.mul (.const (exp 1))).congr fun _ => (exp_add ..).symm)
  have inside (i) : |α i| + 2 * ρ ≤ |α i| + 1 := by linarith
  have ne (i) := (prime i).ne_zero
  have f : IsFibre 𝒯.full fun i => zp (q i) := have k := roof.actual_fibreAt bq ne
    ⟨.refl, k.normed, .of_zero fun i p o => (not_lt.1 (mt (good i p) o)).antisymm (fibreWeight_nonneg ..), ⟨k.good, k.good.size, fun _ _ _ => fibreWeight_nonneg ..⟩, roof.null_dv_zp bq ne⟩
  have hZ := f.fibre
  have hU := roof.slim_strip_of_le r inside
  have pow : Bounded R fun i => (q i : ℝ) ^ j i := ((ha.1.mul bβ).mul (.const (exp 1))).of_nonneg (by simp) fun i => by
    rw [← exp_add, ← exp_add, ← log_le_iff_le_exp (pow_pos (mod_cast (prime i).pos) _), log_pow]; linarith [abs_le.1 (apart i), le_abs_self (α i), neg_abs_le (β i)]
  have power (k) : Bounded R fun i => Cross.power (q i) (j i) (A k (place (q i))) :=
    cases.elim (fun e => by simpa [e, Cross.power] using Bounded.const _) fun e => (exists_hecke (vec k) r prime (away · k) e pow).1
  have label := label_full (𝒯 := 𝒯) (χ := a) ha.1 primes r r' (let ⟨K, b, l⟩ := ha.3; ⟨_, b.big, fun i σ o => ⟨by
    have := l i σ (α i + 1 / 4)
    grw [not_imp_comm.1 (ha.short (i := i) (σ := α i + 1 / 4)) (by norm_num; linarith), sub_zero, le_big (K i)] at this
    exact this.trans (mul_le_of_le_one_right (big_pos _).le (by clear * - o; grind)), fun _ _ => by grw [l, ← add_one_le_exp]; gcongr; linarith [le_big (K i)]⟩⟩)
  obtain ⟨ϑ, hϑ, e⟩ : ∃ ϑ, 𝒯.full.Slim ϑ ∧ ∀ i p, 2 * ϑ i p = min (zp (q i) p) (max (strip ρ (α i) p - zp (q i) p) 0) :=
    ⟨_, (hZ.min (.posPart (hU.1.sub hZ.1) (hU.2.sub hZ.2))).div_const (c := fun _ => 2) (.const _) (by simp), fun _ _ => mul_div_cancel₀ _ two_ne_zero⟩
  have hΓ := Slim.posPart (hU.1.sub (hZ.1.const_mul bω)) (hU.2.sub (hZ.2.const_mul bω))
  have order (i) (p : P) := And.intro (e i p) (And.intro (fibreWeight_nonneg (q i) p) (mul_le_mul_of_nonneg_right (two i) (fibreWeight_nonneg (q i) p)))
  have under {γ} (l : ∀ i, γ i ≤ α i + 1 / 2) : 𝒯.full.Under γ ϑ := ⟨hϑ, fun i p o s near z => by
    by_contra! lt
    obtain ⟨pos, deep, lt⟩ : 0 < zp (q i) p ∧ zp (q i) p < strip ρ (α i) p ∧ tau p s < zp (q i) p := by have := e i p; have z := tau_nonneg p s; clear * - this lt z; grind
    obtain ⟨σ, near', z', le⟩ := exists_of_strip r r' (pos.trans deep).ne'
    obtain ⟨d, k⟩ := (tau_ne_zero_iff (prime i) pos z').1 z
    have : d < 1 := by rify; nlinarith [abs_le.1 near, abs_lt.1 near', l i, big o pos]
    have : s ≤ σ := by nlinarith [Int.cast_nonpos (R := ℝ).2 (Int.le_sub_one_of_lt this), big o pos]
    simp [tau_of_branch (prime i) pos (deep.trans_le le) z (by rintro rfl; linarith), this] at lt⟩
  have left (k) := ((w k).isTest (under (by simp)) (obeys k)).conj
  have right (k) := (w' k).isTest (under fun i => by linarith [abs_le.1 (apart i), mul_nonneg (j i).cast_nonneg (log_natCast_nonneg (q i))]) (obeys k)
  have top {k i g} {p : P} (z : cuspWeight (F k) (factorCutoff ρ) (R i) (α i) g ≠ 0) (t : tau p (position g) ≠ 0) := strip_eq r r' t (abs_of_factorCutoff r (left_ne_zero_of_mul z)).le
  simp only [map_prod, conj_test] at left h
  obtain ⟨t, one, other⟩ := dense f label hϑ hΓ bω (roof.null_strip r inside hU fun _ _ _ z => (z_eq_zero_of_band_ne_zero z).2) (fun k => (w k).label.conj)
    (fun k => .mul (.const (w k).slim (power k)) (w k).label) (fun k => (w k).isCut.good) left right
    (fun k i p o z => let ⟨_, z, _, _, l⟩ := exists_lattice (w k) o ((map_ne_zero _).1 z); have l := l _ (obeys k i p o); l.2.trans (top z (l.1.trans_le l.2).ne').ge)
    (fun i p _ => ⟨(order i p).2.2, rfl, e i p⟩)
    (fun k => by simpa [conj_first] using (wall (w k) (obeys k) hΓ (.of_tame (S := fun _ => .univ) .one (by simp)) fun i p _ _ g z t =>
      max_le (by linarith [top z t, (order i p).2]) (tau_nonneg ..)).conj)
    fun k _ _ _ σ hW hu l s => factor hW hu (vec k) (Factors.neZero P k).1 r r' (w k) (w' k) (lower_test (right k) σ.isCuttingDivisor_theta fun i p o => (l i p o).1) prime (away · k) bq pow (obeys k)
      (cases.imp_right fun z => ⟨obeys k, by simp, z, fun i p o z => by linarith [big o z, apart i]⟩) (fun i p o => (l i p o).2) (fun i p o => (s i p o).2.2)
      fun i p o => ⟨(map_ne_zero _).1 (s i p o).2.1, ha.short (s i p o).1, hb _ _ (s i p o).1⟩
  refine .triangle ?_ (vol.hasNum vec w level r r' f ne bq ⟨q, bq, fun i => ⟨prime i, good i⟩⟩ ha obeys (.prod (s := univ) fun k _ => power k)
    (fun _ _ => by simp only [prod_mul_distrib]; ring) other)
  have lives := (f.dv hΓ.1).mul ((lives_label label).mul_right (.mul (.prod (s := univ) fun k _ => ((w k).label.conj.lives_test (w k).isCut.good (n k)).tame)
    (.prod (s := univ) fun k _ => ((w' k).label.lives_test (w' k).isCut.good (n k)).tame)))
  have low (i p) (o : p ∈ 𝒯.good i) : ϑ i p ≤ strip ρ (α i) p := by have := order i p; have z := hU.3 i p o; clear * - this z; grind
  have test := (IsTest.mul (.dv hϑ hΓ.1) (((lower_test label hϑ low).congr_null (Y := fun i => cut (strip ρ (α i)) * lab fun p => a i (spot (α i) p)) (.of_zero (by tame) fun i p o s => by
      by_cases l : s < ϑ i p; simp [cut_apply, l.trans_le (low i p o)]; simp [cut_apply, l])).mul (.mul (.prod (s := univ) hϑ fun k _ => left k) (.prod (s := univ) hϑ fun k _ => right k)))).of_lives
    (hZ.div_const (c := fun _ => 2) (.const _) (by simp)) lives fun i p _ ⟨(z : max _ _ ≠ _), _⟩ => by have := order i p; clear * - this z; grind
  have half : 𝒯.full.Below (fun i => zp (q i)) fun i p => zp (q i) p / 2 := .of_le_mul (.const 2) fun _ _ _ => by rw [abs_of_nonneg (fibreWeight_nonneg ..)]; linarith
  have rest := (half.of_le (u := fun i p => 2 * ϑ i p) fun i p _ => by have := order i p; clear * - this; grind).sub (le.trans half)
  replace h := (Evals.add_right test (le.trans half) rest h (test.evals_lives rest ((hϑ.1.const_mul (.const 2)).sub g) (lives.mul_left (.cut test.slim)) <|
    let ⟨Q, δ, _, d, l⟩ := le; ⟨_, d.abs, fun i p ⟨o, (z : max _ _ ≠ _), k⟩ => by
      have a := order i p; have b := fun x y => eq i p x y k; have c := l i p o
      have d : zp (q i) p = 0 → Q i * |zp (q i) p| = 0 := by simp +contextual
      rw [← abs_of_pos (majorant_pos p), ← abs_mul, norm_eq_abs]; clear * - a b c d z; grind⟩)).congr (W' := fun i p => 2 * ϑ i p) (fun _ => rfl) (by simp) fun _ => add_zero _
  obtain ⟨y', k, near⟩ := one
  exact .triangle ((((h.mono (B' := fun i p => |B i p| + |zp (q i) p|) (.of_le (by simp))).unique (k.mono (.of_le (by simp)))).negligible_of_error_of_over
    (NegligibleOn.add (.of_le lies (by simp)) (.of_le f.lies (by simp)))).deg.congr fun _ => map_sub ..) near

end GaussianTensorProducts
