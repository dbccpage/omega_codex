import Gln.GaussianModel.TensorProducts.CutsAndConvexity.ActualCut
import Gln.GaussianModel.TensorProducts.CutsAndConvexity.RoughFunctions
import Gln.GaussianModel.TensorProducts.CutsAndConvexity.ConvexDivisors

noncomputable section
namespace GaussianTensorProducts.Ages
open Grand Grand.𝔸 Grand.Limit Real Finset Theory

variable {I P ι κ : Type} {r : I → ℕ} [Fintype I] [Setting I r P] {R Q W B K δ : ι → ℝ} {𝒯 : Theory R P} {n : ℕ} {c : ι → P → Chain n}
  {x H : ι → P → ℝ} {N : ι → ℕ} {φ φ' : ι → (Fin n → 𝔸) → ℝ} {ψ : ι → Test (Fin n) ℝ}

structure IsCleanCutAtScale (𝒯 : Theory R P) (c : ι → P → Chain n) (K : ι → ℝ) (x H : ι → P → ℝ) : Prop where
  chains : Chains R c
  sharp : 𝒯.Sharp c
  bounded : Bounded R K
  one_le (i) : 1 ≤ K i
  clean {i p} : p ∈ 𝒯.good i → Clean (c i p) (K i)⁻¹ (x i p)
  anchor : 𝒯.Cvx H
  cvx : 𝒯.Cvx fun i p => H i p - x i p

namespace IsCleanCutAtScale
variable (h : IsCleanCutAtScale 𝒯 c K x H)
include h

theorem pos (i) : 0 < K i := one_pos.trans_le (h.one_le i)

theorem comp (e : κ → ι) : IsCleanCutAtScale (𝒯.comp e) (fun k => c (e k)) (fun k => K (e k)) (fun k => x (e k)) fun k => H (e k) :=
  ⟨h.chains.comp e, ⟨fun _ => h.sharp.1 _, fun _ => h.sharp.2 _⟩, h.bounded.comp e, fun _ => h.one_le _, h.clean, h.anchor.comp e, h.cvx.comp e⟩

theorem eq {i p u u'} (m : p ∈ 𝒯.good i) (a : 0 < ageOf (c i p) (x i p) u) (b : 0 < ageOf (c i p) (x i p) u') (e)
    (l : 2 * K i * ‖u - e‖ ≤ 1) (l' : 2 * K i * ‖u' - e‖ ≤ 1) : u = u' := (h.clean m).eq a b <| by
  grw [norm_sub_le_norm_sub_add_norm_sub u e, norm_sub_rev e, ← one_div, le_div_iff₀ (h.pos i)]; linarith

theorem summable (k : 𝒯.Rough c Q φ) {i p} (m : p ∈ 𝒯.good i) : Summable fun u => φ i (located (c i p) u) * ageOf (c i p) (x i p) u :=
  (h.clean m).summable_mul (inv_pos.2 (h.pos i)) k.support id rfl

theorem ages_sub (k : 𝒯.Rough c Q φ) (k' : 𝒯.Rough c W φ') {i p} (m : p ∈ 𝒯.good i) :
    ages (c i p) (x i p) (fun v => φ i v - φ' i v) = ages (c i p) (x i p) (φ i) - ages (c i p) (x i p) (φ' i) := by
  simpa only [ages, sub_mul] using (h.summable k m).tsum_sub (h.summable k' m)

theorem age_le_pow : ∃ (k : ℕ) (M : ι → ℝ), Bounded R M ∧ (∀ i, 0 ≤ M i) ∧
    ∀ i, ∀ p ∈ 𝒯.good i, ∀ u, ageOf (c i p) (x i p) u ≤ M i * (1 + ‖u‖) ^ k * majorant p := by
  obtain ⟨C, M, hM, E⟩ := h.chains.estimates
  obtain ⟨A, hA, a⟩ := h.anchor.exists_le
  obtain ⟨B, hB, b⟩ := h.cvx.exists_le
  refine ⟨C, fun i => |A i + B i| + 2 ^ C * |M i|, by bounded, fun _ => by positivity, fun i p m u => ?_⟩
  have := majorant_pos p
  obtain l | l := le_or_gt (ageOf (c i p) (x i p) u) 0
  · exact l.trans (by positivity)
  obtain ⟨T⟩ : Nonempty (Entry.Atoms (c i p) (.sym 1)) := inferInstance
  obtain ⟨t, e, le⟩ := (T.sharp (h.sharp.off isLevel_one m).sharp _ (h.clean m _ (sub_lt_self _ l)).1 (u, 0)).1 (FormsAsCovers.Tube.mem_atoms.2 (mem_points_of_ageOf l))
  have z : t ≠ 0 := by rintro rfl; exact ne_zero_of_ageOf l (by simpa using congrArg Prod.fst e.symm)
  have early := ((E i p).le_time T (R := 2 * (1 + ‖u‖)) (by simp) (by norm_num; linarith [norm_nonneg u]) z (by rw [e]; linarith [norm_nonneg u])).trans (le z)
  have : x i p ≤ |A i + B i| * (1 + ‖u‖) ^ C * majorant p := by
    grw [← one_le_pow₀ (by simp : 1 ≤ 1 + ‖u‖), ← le_abs_self]; linarith [abs_le.1 (a i p m), abs_le.1 (b i p m)]
  grw [le_abs_self (M i), mul_pow] at early
  linarith

theorem age_le (b : Bounded R Q) : ∃ M : ι → ℝ, Bounded R M ∧ (∀ i, 0 ≤ M i) ∧ ∀ i, ∀ p ∈ 𝒯.good i, ∀ u, ‖u‖ ≤ Q i → ageOf (c i p) (x i p) u ≤ M i * majorant p :=
  let ⟨k, M, _, z, l⟩ := h.age_le_pow
  ⟨fun i => M i * (1 + |Q i|) ^ k, by bounded, fun i => mul_nonneg (z i) (by positivity), fun i p m u s => by
    have := majorant_pos p; have := z i; grw [l i p m, s.trans (le_abs_self _)]⟩

theorem exists_plateau (a : 𝒯.IsLevel c N) {v : ι → Fin n → 𝔸} (bv : Bounded R fun i => ‖real (v i)‖) (b : Bounded R B) (small : ∀ i, 4 * K i * exp (-B i) ≤ 1) :
    ∃ A : ι → P → ℝ, (𝒯.Cvx fun i p => H i p - x i p + A i p) ∧ ∀ i, ∀ p ∈ 𝒯.good i, IsPlateau (c i p) (x i p) (N i) (exp (-B i)) (v i) (A i p) := by
  have clean {i p} (m : p ∈ 𝒯.good i) := (h.clean m).mono (w' := 4 * exp (-B i)) (by rw [← one_div, le_div_iff₀ (h.pos i)]; linarith [small i]) le_rfl
  obtain ⟨M, hM, probe⟩ := h.chains.exists_isPlateau_entryTime (fun i => (a.2 i).1) a.1 bv b fun i =>
    neg_nonpos.1 (exp_le_one_iff.1 (by nlinarith [small i, h.one_le i, exp_pos (-B i)]))
  obtain ⟨F, cF, ⟨S, hS, sF⟩, δ, d, eF⟩ := h.anchor
  obtain ⟨G, cG, ⟨S', hS', sG⟩, δ', d', eG⟩ := h.cvx
  have (i : ι) : ∃ A Y : P → ℝ, IsConvex Y ∧ SizeLE Y (max (S' i) (S i + M i)) ∧ ∀ p ∈ 𝒯.good i, |H i p - x i p + A p - Y p| ≤ max (δ' i) (δ i) * majorant p ∧
      IsPlateau (c i p) (x i p) (N i) (exp (-B i)) (v i) (A p) := by
    by_cases ok : finite (v i) ∈ lattice (Fin n) 1 ∧ 3 * exp (-B i) < ‖real (v i)‖
    swap
    · exact ⟨0, _, cG i, (sG i).mono (le_max_left ..), fun p m => ⟨by
        have := majorant_pos p; grw [← le_max_left, ← eG i p m]; simp, isPlateau_zero (clean m) ok⟩⟩
    obtain ⟨y, cv, k⟩ := probe i ok
    refine ⟨fun p => max (x i p - y p) 0, _, (cG i).max ((cF i).add cv), fun p => ?_, fun p m => ⟨?_, (k p).2 _ (h.sharp.off a m) (clean m)⟩⟩ <;>
      rw [max_mul_of_nonneg _ _ (majorant_pos p).le]
    · exact abs_le.2 ⟨le_max_of_le_left ((neg_le_neg (le_max_left ..)).trans ((sG i).neg_le p)), max_le_max ((sG i).le p) (by linarith [(sF i).le p, (k p).1])⟩
    dsimp only; grw [max_comm _ 0, ← max_add_add_left, abs_max_sub_max_le_max, ← eG i p m, ← eF i p m]
    exact le_of_eq (by simp only [norm_eq_abs]; ring_nf)
  choose A Y cv size k using this
  exact ⟨A, ⟨Y, cv, ⟨_, by bounded, size⟩, _, d'.max d, fun i p m => (k i p m).1⟩, fun i p m => (k i p m).2⟩

theorem convex_add_ages_of_cell (k : 𝒯.Rough c Q φ) (b : Bounded R Q) (z : ∀ i v, φ i v ∈ Set.Icc 0 1) (e : ι → Euc (Fin n)) (cell : ∀ i v, φ i v ≠ 0 → 2 * K i * ‖real v - e i‖ ≤ 1) :
    𝒯.Cvx fun i p => H i p - x i p + ages (c i p) (x i p) (φ i) := by
  obtain ⟨N, L, lev, hL, rough⟩ := id k
  obtain ⟨M, hM, M0, age⟩ := h.age_le (b.add (.const 1))
  have := h.bounded
  let B (i) := max (L i + big (R i)) (4 * K i)
  have small (i) : 4 * K i * exp (-B i) ≤ 1 := by
    rw [exp_neg, mul_inv_le_iff₀ (exp_pos _)]; linarith [add_one_le_exp (B i), show 4 * K i ≤ B i from le_max_right ..]
  have lip {i u v} (l : Close (N i) (2 * exp (-B i)) u v) : φ i u ≤ φ i v + 2 * exp (-big (R i)) := by
    grw [← sub_le_iff_le_add', le_abs_self (φ i u - _), (rough i).lipschitz l, mul_left_comm, ← exp_add, ← show L i + big (R i) ≤ B i from le_max_left ..]; simp
  choose s sub net using fun i => exists_boxes (lev.2 i).1 (exp_pos (-B i)) {v : Unit → _ | ∀ j, finite (v j) ∈ lattice (Fin n) 1 ∧ ‖real (v j)‖ ≤ Q i} fun _ => id
  obtain ⟨A, cv, pl⟩ := (h.comp (Sigma.fst (β := (s ·)))).exists_plateau (isLevel_comp lev _) (v := fun k => k.2.1 ())
    ((b.comp _).of_nonneg (fun _ => norm_nonneg _) fun k => (sub k.1 k.2.2 ()).2) (Bounded.comp (f := B) (by unfold B; bounded) _) (small ·.1)
  have one : Bounded (fun k : Σ i, s i => R k.1) fun k => φ k.1 (k.2.1 ()) := (Bounded.const 1).of_nonneg (fun _ => (z ..).1) fun _ => (z ..).2
  have err (i p) : 0 ≤ 2 * exp (-big (R i)) * M i * majorant (P := P) p := by have := majorant_pos p; have := M0 i; positivity
  have near {i p u} (m : p ∈ 𝒯.good i) (l : ‖u‖ ≤ Q i + 1) := mul_le_mul_of_nonneg_left (age i p m u l) (by positivity : 0 ≤ 2 * exp (-big (R i)))
  have nonneg (i p) := ages_nonneg (c := c i p) (x := x i p) (z i · |>.1)
  refine h.cvx.of_sup ((cv.const_mul one fun _ => (z ..).1).add ((h.cvx.comp _).const_mul ((Bounded.const 1).sub one) fun _ => sub_nonneg.2 (z ..).2))
    (idle (((Bounded.const 2).mul_negligible (negligible_exp R)).mul_bounded hM)) (fun i p m => ⟨by linarith [err i p, nonneg i p], fun a => ?_⟩) fun i p m => ?_
  · dsimp only
    obtain e | pos := (pl ⟨i, a⟩ p m).nonneg.eq_or_lt'
    · rw [e]; linarith [err i p, nonneg i p]
    obtain ⟨u, l, le⟩ := (pl ⟨i, a⟩ p m).ge pos
    have := mul_le_mul (lip l.symm) le pos.le (add_nonneg (z ..).1 (by positivity))
    have up : _ ≤ ages (c i p) (x i p) (φ i) := (h.summable k m).le_tsum u fun _ _ => mul_nonneg (z ..).1 (ageOf_nonneg ..)
    have short : ‖u‖ ≤ Q i + 1 := by
      nlinarith only [show ‖u - real (a.1 ())‖ ≤ 2 * exp (-B i) from l.le, (sub i a.2 ()).2, norm_le_insert' u (real (a.1 ())), small i, h.one_le i, exp_pos (-B i)]
    linarith [near m short]
  by_cases! ex : ∃ u, 0 < ageOf (c i p) (x i p) u ∧ φ i (located (c i p) u) ≠ 0
  swap
  · exact .inl (by rw [ages_eq_zero ex]; linarith [err i p])
  obtain ⟨u, pos, ne⟩ := ex
  obtain ⟨a, mem, l⟩ := net i (fun _ => located (c i p) u) fun _ => ⟨(located_mem_of_ageOf pos).1, k.support (v := located (c i p) u) ne⟩
  refine .inr ⟨⟨a, mem⟩, ?_⟩
  rw [ages_eq_single fun u' a b => h.eq m a pos (e i) (cell i (located (c i p) u') b) (cell i (located (c i p) u) ne)]
  linarith [mul_le_mul_of_nonneg_left ((pl ⟨i, a, mem⟩ p m).le (l ())) (z i (a ())).1, near (u := u) m ((k.support (v := located (c i p) u) ne).trans (by simp)),
    mul_le_mul_of_nonneg_right (lip ((l ()).mono (by linarith [exp_pos (-B i)]))) pos.le]

theorem ages_share (k : 𝒯.Rough c Q φ) {s} (net : Net R Q B s) {i p} (m : p ∈ 𝒯.good i) (f : ℝ → ℝ) (z : f 0 = 0) :
    ∑ e ∈ s i, ∑' u, φ i (located (c i p) u) * share (B i) (s i) e (located (c i p) u) * f (ageOf (c i p) (x i p) u) =
      ∑' u, φ i (located (c i p) u) * f (ageOf (c i p) (x i p) u) := by
  rw [← Summable.tsum_finsetSum fun e _ => (h.clean m).summable_mul (φ := fun v => φ i v * share (B i) (s i) e v) (inv_pos.2 (h.pos i))
    (fun z => k.support (left_ne_zero_of_mul z)) f z]
  refine tsum_congr fun u => ?_
  by_cases e : φ i (located (c i p) u) = 0
  · simp [e]
  rw [← sum_mul, ← mul_sum, net.sum_share (k.support e), mul_one]

theorem exists_convex_mul_add_ages (k : 𝒯.Rough c Q φ) (b : Bounded R Q) (z : ∀ i v, 0 ≤ φ i v) :
    ∃ M : ι → ℝ, Bounded R M ∧ (∀ i, 0 ≤ M i) ∧ 𝒯.Cvx fun i p => M i * (H i p - x i p) + ages (c i p) (x i p) (φ i) := by
  obtain ⟨B, hB, one, le⟩ := k.bound
  have B0 (i) := one_pos.trans_le (one i)
  have hK := (Bounded.const 4).mul h.bounded
  obtain ⟨s, net⟩ := exists_cells n b hK fun i => by linarith [h.pos i]
  have := (h.comp _).convex_add_ages_of_cell (((k.comp _).mul (net.lip hK) fun _ _ => abs_share_le).const_mul (.inv_of_le one_pos (one ·.1))) (b.comp _)
    (fun a v => ⟨mul_nonneg (inv_nonneg.2 (B0 _).le) (mul_nonneg (z ..) share_nonneg),
      inv_mul_le_one_of_le₀ ((mul_le_of_le_one_right (z ..) share_le_one).trans (le_of_abs_le (le ..))) (B0 _).le⟩) (·.2)
    fun a v ne => by linarith [of_hat (left_ne_zero_of_mul (right_ne_zero_of_mul (right_ne_zero_of_mul ne)))]
  refine ⟨_, hB.mul net.card, fun i => mul_nonneg (B0 i).le (by simp), ((Cvx.sum_finset net.card
    (u := fun i e p => H i p - x i p + ages (c i p) (x i p) fun v => (B i)⁻¹ * (φ i v * share (4 * K i) (s i) e v)) this).const_mul hB (B0 · |>.le)).congr fun i p m => ?_⟩
  simp only [sum_add_distrib, ages_const_mul, ← mul_sum, mul_add, mul_inv_cancel_left₀ (B0 i).ne', sum_const, nsmul_eq_mul, mul_assoc]
  exact congrArg _ (h.ages_share k net m id rfl)

theorem good_ages (g : 𝒯.Good fun i p => H i p - x i p) (k : 𝒯.Rough c Q φ) (k' : 𝒯.Rough c Q φ') (b : Bounded R Q) (hB : Bounded R B)
    (g' : 𝒯.Good fun i p => ages (c i p) (x i p) (φ' i)) (l : ∀ i v, |φ i v| ≤ B i * φ' i v) : 𝒯.Good fun i p => ages (c i p) (x i p) (φ i) := by
  have one := k'.const_mul hB
  have neg := k.const_mul (.const (-1))
  obtain ⟨M, hM, -, a⟩ := h.exists_convex_mul_add_ages (one.sub neg) b fun i v => by linarith [abs_le.1 (l i v)]
  obtain ⟨M', hM', -, a'⟩ := h.exists_convex_mul_add_ages (one.sub k) b fun i v => by linarith [abs_le.1 (l i v)]
  refine ((a.good_of_add a' (((g.const_mul (hM.add hM')).add (g'.const_mul (hB.add hB))).congr fun i p m => ?_)).sub
    ((g.const_mul hM).add (g'.const_mul hB))).congr fun i p m => ?_ <;> simp only [h.ages_sub one neg m, h.ages_sub one k m, ages_const_mul] <;> ring

theorem near_before (lev : 𝒯.IsLevel c fun i => (ψ i).level) (b : ∀ k, Bounded R fun i => (ψ i).seminorm k) (k : 𝒯.Rough c Q φ) (d : Negligible R δ)
    (l : ∀ i v, finite v ∈ lattice (Fin n) 1 → |cleared (ψ i) v - φ i v| ≤ min (δ i) |cleared (ψ i) v|) :
    𝒯.Near (fun i p => (c i p).before 1 (x i p) (ψ i)) (fun i p => ψ i 0 * x i p + ages (c i p) (x i p) (φ i)) ∧
      ∃ ε : ι → ℝ, Negligible R ε ∧ ∀ i, ∀ p ∈ 𝒯.good i, ∀ t < x i p,
        |(c i p).mass 1 t (ψ i) - ψ i 0 - ∑' u, φ i (located (c i p) u) * if x i p - t ≤ ageOf (c i p) (x i p) u then 1 else 0| ≤ ε i := by
  obtain ⟨j, M, hM, M0, age⟩ := h.age_le_pow
  have := h.bounded
  have := lev.1
  let ε (j i) := √(δ i * (((ψ i).level : ℝ) ^ (j + j) * (ψ i).seminorm (j + j)))
  have small (j) : Negligible R (ε j) := by have := b (j + j); unfold ε; bounded
  have tail (j) {i p u} (a : 0 < ageOf (c i p) (x i p) u) : (1 + ‖u‖) ^ j * |cleared (ψ i) (located (c i p) u) - φ i (located (c i p) u)| ≤ ε j i := by
    obtain ⟨one, two⟩ := le_min_iff.1 (l i _ (located_mem_of_ageOf a).1)
    have := (abs_nonneg _).trans one
    have e : 1 + ‖u‖ ≤ (ψ i).level * (1 + ‖real (((ψ i).level : ℚ)⁻¹ • located (c i p) u)‖) := by
      simp [← Rat.cast_smul_eq_qsmul ℝ, norm_smul, mul_add, (ψ i).one_le_level]
    refine le_sqrt_of_sq_le ?_
    grw [← (ψ i).le_seminorm _ (((ψ i).level : ℚ)⁻¹ • located (c i p) u), ← mul_assoc (_ ^ _), ← mul_pow, ← e, norm_eq_abs, ← cleared, ← two, ← one]
    exact le_of_eq (by ring)
  refine ⟨⟨fun i => M i * ε (n + 2 + j) i * (2 * (2 * K i + 1) ^ n), by have := small (n + 2 + j); bounded, fun i p m => ?_⟩,
    fun i => ε (n + 2) i * (2 * (2 * K i + 1) ^ n), by have := small (n + 2); bounded, fun i p m t lt => ?_⟩
  · have := majorant_pos p
    have := M0 i
    obtain ⟨s, le⟩ := (h.clean m).summable (inv_pos.2 (h.pos i)) (ε := M i * ε (n + 2 + j) i * majorant p) (by positivity)
      (f := fun u => (cleared (ψ i) (located (c i p) u) - φ i (located (c i p) u)) * ageOf (c i p) (x i p) u) (by simp +contextual) fun u a => by
        grw [abs_mul, abs_of_pos a, age i p m, ← tail _ a]; exact le_of_eq (by ring)
    simp only [sub_mul, div_inv_eq_mul] at s le
    have s' := (s.add (h.summable k m)).congr fun _ => sub_add_cancel ..
    rw [s'.tsum_sub (h.summable k m)] at le
    dsimp only; rw [(h.sharp.off lev m).before (h.clean m) s', add_sub_add_left_eq_sub]
    exact le.trans_eq (by ring)
  have z : ¬x i p - t ≤ 0 := by simpa
  rw [← (((h.sharp.off lev m).hasSum (h.clean m t lt).1 lt).sub ((h.clean m).summable_mul (inv_pos.2 (h.pos i)) k.support
    (fun a => if x i p - t ≤ a then 1 else 0) (ite_eq_right z)).hasSum).tsum_eq]
  refine ((h.clean m).summable (inv_pos.2 (h.pos i)) (ε := ε (n + 2) i) (sqrt_nonneg _) (fun u e => by simp [e, lt.not_ge]) fun u a => ?_).2.trans (by simp)
  split_ifs; exacts [by simpa using tail _ a, by simp [ε]]

end IsCleanCutAtScale

def trimmed (δ : ℝ) (ψ : Test (Fin n) ℝ) (v : Fin n → 𝔸) : ℝ := cleared ψ v - clip δ (cleared ψ v)

theorem abs_sub_trimmed {δ : ℝ} (z : 0 ≤ δ) (ψ : Test (Fin n) ℝ) (v) : |cleared ψ v - trimmed δ ψ v| ≤ min δ |cleared ψ v| := by
  simp [trimmed, abs_clip_le z, abs_clamp_le_abs z]

theorem of_trimmed {δ : ℝ} {ψ : Test (Fin n) ℝ} {v} (h : trimmed δ ψ v ≠ 0) : δ < |cleared ψ v| := lt_of_not_ge fun l => h (by simp [trimmed, clamp_eq_self_of_abs_le l])

omit [Fintype I] [Setting I r P] in
theorem exists_trimmed (h : 𝒯.Probes c Q ψ) (d : Negligible R δ) :
    ∃ ε : ι → ℝ, Negligible R ε ∧ (∀ i, 0 ≤ ε i ∧ δ i ≤ ε i) ∧ 𝒯.Rough c Q fun i => trimmed (ε i) (ψ i) := by
  obtain ⟨ε, e, tail⟩ := h.tail
  have lip := lip_cleared h.level (h.seminorm 1)
  refine ⟨_, d.max e.abs, fun i => by simp, (lip.sub (lip.of_le (χ := fun i v => clip (max (δ i) |ε i|) (cleared (ψ i) v)) (huge (.const 1))
    fun _ _ _ => (abs_clamp_sub_clamp_le ..).trans (by simp))).rough (Q := Q) (h.seminorm 0) (fun i v => ?_) fun i v z => ?_⟩
  · exact (abs_sub_clamp (by simp)).trans_le ((max_le (sub_le_self _ (by simp)) (abs_nonneg _)).trans ((ψ i).norm_le_seminorm 0 _))
  refine le_of_not_gt fun l => (of_trimmed z).not_ge (le_max_of_le_right ((tail i _ ?_).trans (le_abs_self _)))
  simp [← Rat.cast_smul_eq_qsmul ℝ, norm_smul]; linarith

end GaussianTensorProducts.Ages
