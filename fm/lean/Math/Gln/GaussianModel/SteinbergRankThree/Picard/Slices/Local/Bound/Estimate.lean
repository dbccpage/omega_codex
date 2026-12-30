import Gln.GaussianModel.SteinbergRankThree.Picard.Slices.Cover.Main
import Gln.GaussianModel.SteinbergRankThree.Picard.Slices.Local.Bound.ComplexDerivatives
import Gln.GaussianModel.SteinbergRankThree.Picard.Slices.Local.FineSliceRelations

namespace SteinbergRankThree.Picard.Local.Bound
open Cox Filter Finset MvPolynomial Topology

variable {Λ S ι : Type} [AddCommMonoid Λ] [CommRing S] {C : Cox Λ S} {P : Λ → ℝ} {T : Finset ι} {t : ι → MvPolynomial C.Net ℝ}

variable (T t) in
def Near (r : MvPolynomial C.Net ℝ) : Prop :=
  ∀ p, ∃ J, p ∈ C.zeros J ∧ ∃ c : ι → ℝ, (∀ i, |c i| ≤ 1) ∧ rename Net.line (r - ∑ i ∈ T, c i • t i) ∈ C.relations (C.zeros J)

variable (P) in
def Agrees {F : Finset C.Net} (p : MvPolynomial F ℝ) : Prop := ∀ a : F → ℕ, P (∑ j, a j • j.1.line) = eval (fun j => (a j : ℝ)) p

theorem twist_le (h : C.IsHilbert P) {δ : C.Net → ℝ} (nonneg : ∀ j, 0 ≤ δ j) (pos : ∀ i ∈ T, ∀ j ∈ (t i).vars, 0 < δ j) :
    ∃ K, ∀ r, Near T t r → ∀ᶠ F : Finset C.Net in atTop, ∃ p : MvPolynomial F ℝ, Agrees P p ∧ ∀ (b v D : C.Net → ℝ) M,
      (∀ j : F, 0 < b j ∧ 0 < v j ∧ 0 < D j) → 2000 * ∑ j : F, j.1.n * v j / b j ≤ 1 → 2000 * ∑ j : F, j.1.n * D j / v j ≤ 1 → δ ≤ D →
        (∀ y ∈ Set.Icc 0 δ, (aeval (fun j : F => (y j + (b j + v j * Complex.I) : ℂ)) p).re ≤ M) →
          |twist (fun j => b j + v j * Complex.I) (rename (↑) p) r| ≤ K * M := by
  choose! K hK using fun i m => exists_controls Net.n nonneg (pos i m)
  refine ⟨∑ i ∈ T, K i, fun r near => ?_⟩
  filter_upwards [eventually_ge_atTop r.vars, exists_stage (B := (fun c : ι → ℝ => r - ∑ i ∈ T, c i • t i) '' {c | ∀ i, |c i| ≤ 1})
    (.image _ ⟨0, by simp⟩) fun p => (near p).imp fun J ⟨z, c, b, e⟩ => ⟨z, _, ⟨c, b, rfl⟩, e⟩] with F sub ⟨T', N, valid, stage⟩
  obtain ⟨p, agree, slices⟩ := h.exists_slices fun j : F => j.1.isNet
  refine ⟨p, agree, fun b v D M pos small small' le size => ?_⟩
  set τ := fun j => (b j + v j * Complex.I : ℂ)
  obtain ⟨K', hK'⟩ := exists_controls (fun j => max ((shift τ (rename (↑) p)).degreeOf j) j.n) (fun j => (nonneg j).trans (le j)) (g := r)
    fun j m => (pos ⟨j, sub m⟩).2.2
  suffices ∀ ε > 0, |twist τ (rename (↑) p) r| ≤ (∑ i ∈ T, K i) * (M + ε) + K' * ε from
    ge_of_tendsto (x := 𝓝[>] 0) (tendsto_nhdsWithin_of_tendsto_nhds (Continuous.tendsto' (by fun_prop) _ _ (by simp))) (eventually_nhdsWithin_of_forall this)
  intro ε ε0
  obtain ⟨s, ⟨Y, good, u, u0, close⟩, s0, wide, hK, hK'⟩ := (slices _ _ _ pos small small' T' 2 valid ε ε0).and_eventually
    ((eventually_gt_atTop 0).and <| (eventually_all.2 fun j => (tendsto_id.atTop_mul_const (pos j).2.2).eventually_ge_atTop (N : ℝ)).and <|
      ((eventually_all_finset T).2 hK).and hK') |>.exists
  obtain ⟨n, E, rfl⟩ : ∃ (n : ℕ) (E : Fin n → _), .ofFn E = Y := ⟨_, _, Y.ofFn_get⟩
  choose Q poly g mem ann using fun k => have g := good (E k) (List.mem_ofFn.2 ⟨k, rfl⟩); stage _ _ g.1 g.2.1 (fun j => Nat.le_floor (wide j)) g.2.2
  have deg k j : (Q k).degreeOf j ≤ j.n := ((poly k).degree j).trans (by split <;> simp)
  have rank (a : C.Net → ℕ) (l : ∀ j, a j ≤ s * D j) k : eval (fun j => (a j : ℝ)) (Q k) = (E k).rank fun j => a j := by
    simpa [Slice.rank] using ((poly k).rank (a ·) fun j => ⟨by simp, by simpa using Nat.le_floor (l j)⟩).symm
  have total (a : C.Net → ℕ) (l : ∀ j, a j ≤ s * D j) :
      |u * (aeval (fun j : F => a j / s + τ j) p).re - ∑ k, eval (fun j => (a j : ℝ)) (Q k)| ≤ u * ε := by
    have := close (a ·) (l ·)
    rw [abs_sub_comm, sub_div' u0.ne', abs_div, abs_of_pos u0, div_le_iff₀' u0, mul_comm _ u, List.map_ofFn, List.sum_ofFn] at this
    simpa only [rank a l, add_assoc, Function.comp] using this
  obtain ⟨R, degR, evalR, jetR⟩ := exists_rescaled τ (rename (↑) p) s0.ne' u
  have far := hK' 1 (fun _ => R - ∑ k, Q k) (u * ε)
    (fun _ j => (degreeOf_sub_le ..).trans (max_le_max (degR j) ((degreeOf_sum_le ..).trans (Finset.sup_le fun k _ => deg k j))))
    fun a l => by simpa [evalR, aeval_rename, Function.comp_def] using total a l
  have lin g : jet s (R - ∑ k, Q k) g = jet s R g - ∑ k, jet s (Q k) g := by
    induction g using MvPolynomial.induction_on' with
    | add f g a b => simp only [map_add, a, b, sum_add_distrib]; ring
    | monomial m c => simp [jet_monomial, coeff_sum, mul_sub, mul_sum]
  have each k : |jet s (Q k) r| ≤ ∑ i ∈ T, |jet s (Q k) (t i)| := by
    obtain ⟨c, b, e⟩ := mem k
    have := ann k s 1
    rw [one_mul, ← e, map_sub, sub_eq_zero, map_sum] at this
    grw [this, abs_sum_le_sum_abs]
    exact sum_le_sum fun i _ => by grw [map_smul, smul_eq_mul, abs_mul, b i, one_mul]
  have all : |∑ k, jet s (Q k) r| ≤ (∑ i ∈ T, K i) * (u * (M + ε)) := by
    grw [abs_sum_le_sum_abs, sum_le_sum fun k _ => each k, sum_comm, sum_mul]
    refine sum_le_sum fun i m => hK i m _ Q _ deg fun a l => ?_
    have l' j : a j ≤ s * D j := by grw [l j, le j]
    have := size (a · / s) ⟨fun j => by dsimp; positivity, fun j => (div_le_iff₀' s0).2 (l j)⟩
    push_cast at this
    rw [sum_congr rfl fun k _ => abs_of_nonneg (by rw [rank a l']; exact sub_nonneg.2 (GaussianFoundations.rk_mono (Graded.bot_le ..)))]
    linarith [(abs_le.1 (total a l')).1, mul_le_mul_of_nonneg_left this u0.le]
  rw [Fin.sum_univ_one, lin, jetR] at far
  refine le_of_mul_le_mul_left ?_ u0
  have := abs_sub_abs_le_abs_sub (u * twist τ (rename (↑) p) r) (∑ k, jet s (Q k) r)
  rw [abs_mul, abs_of_pos u0] at this
  linarith

noncomputable def ratio (F : Finset C.Net) : ℝ := (4000 * (∑ j ∈ F, (j.n : ℝ) + 1))⁻¹

theorem ratio_pos (F : Finset C.Net) : 0 < ratio F := by unfold ratio; positivity

theorem sum_ratio {F G : Finset C.Net} (h : G ⊆ F) : ∑ j ∈ G, j.n * ratio F ≤ 1 / 4000 := by
  rw [← sum_mul, ratio, mul_inv_le_iff₀ (by positivity)]
  linarith [sum_le_sum_of_subset_of_nonneg (f := fun j => (j.n : ℝ)) h (by simp)]

theorem Agrees.aeval_eq {F G : Finset C.Net} {p : MvPolynomial F ℝ} {q : MvPolynomial G ℝ} (hp : Agrees P p) (hq : Agrees P q) (sub : G ⊆ F)
    {z : C.Net → ℂ} (off : ∀ j ∉ G, z j = 0) : aeval (fun j : F => z j) p = aeval (fun j : G => z j) q := by
  obtain rfl : q = aeval (fun j : F => if h : j.1 ∈ G then X ⟨j, h⟩ else 0) p := ext_nat fun a => by
    let b j := if h : j ∈ G then a ⟨j, h⟩ else 0
    rw [← hq, ← aeval_eq_eval, comp_aeval_apply, aeval_eq_eval]
    convert hp (b ·) using 2
    · rw [sum_coe_sort F fun j => b j • j.line, ← sum_subset sub (by simp +contextual [b]), ← sum_coe_sort G]; simp [b]
    · congr! with j; unfold b; split <;> simp
  rw [comp_aeval_apply]; congr! with j; split <;> simp [*]

noncomputable def first (G : Finset C.Net) (j : C.Net) : ℂ := if j ∈ G then 1 + ratio G * Complex.I else 0

variable (T t P) in
def Bounded (G : Finset C.Net) : Prop :=
  ∃ K, ∀ r, Near T t r → ∀ᶠ F : Finset C.Net in atTop, ∃ p : MvPolynomial F ℝ, Agrees P p ∧ |twist (first G) (rename (↑) p) r| ≤ K

variable {G : Finset C.Net} (sub : ∀ i ∈ T, (t i).vars ⊆ G)
include sub

theorem bounded (h : C.IsHilbert P) : Bounded P T t G := by
  let δ j := if j ∈ G then ratio G * ratio G else 0
  have r0 := ratio_pos G
  obtain ⟨K, hK⟩ := twist_le (T := T) (t := t) h (δ := δ) (fun j => by positivity) fun i m j v => by simp [δ, sub i m v, r0]
  obtain ⟨q, hq, -⟩ := h.exists_slices fun j : G => j.1.isNet
  have cont {F : Finset C.Net} (p : MvPolynomial F ℝ) : Continuous fun z : F → ℂ => (aeval z p).re := by
    simp only [aeval_def, eval₂_eq]; fun_prop
  obtain ⟨M, hM⟩ := (isCompact_Icc (a := 0) (b := δ)).bddAbove_image
    ((cont q).comp (f := fun (y : C.Net → ℝ) (j : G) => y j + first G j) (by fun_prop)).continuousOn
  refine ⟨K * (M + 1), fun r near => ?_⟩
  filter_upwards [hK r near, eventually_ge_atTop G] with F ⟨p, hp, le⟩ (big : G ⊆ F)
  let b (x : ℝ) j := if j ∈ G then 1 else if j ∈ F then x else 0
  let c j := if j ∈ G then ratio G else ratio F
  let τ x j : ℂ := b x j + (b x j * c j : ℝ) * Complex.I
  have c0 j : 0 < c j := by have := ratio_pos F; positivity
  have cτ j : Continuous (τ · j) := by unfold τ b; split_ifs <;> fun_prop
  have τ0 : τ 0 = first G := by ext j; by_cases m : j ∈ G <;> simp [τ, b, c, first, m]
  have small : 2000 * ∑ j : F, j.1.n * c j ≤ 1 := by
    rw [sum_coe_sort F fun j => j.n * c j]
    simp only [c, mul_ite, sum_ite]
    linarith [sum_ratio (F := G) (G := F.filter (· ∈ G)) (by grind), sum_ratio (filter_subset (· ∉ G) F)]
  have size : ∀ᶠ x in 𝓝 0, ∀ y ∈ Set.Icc 0 δ, (aeval (fun j : F => y j + τ x j) p).re < M + 1 := by
    refine isCompact_Icc.eventually_forall_of_forall_eventually fun y m => ?_
    refine ((cont p).comp (f := fun (z : ℝ × (C.Net → ℝ)) (j : F) => z.2 j + τ z.1 j)
      (continuous_pi fun j => .add (by fun_prop) (cτ j).fst')).continuousAt.eventually_lt_const ?_
    dsimp only [Function.comp]
    rw [τ0, hp.aeval_eq hq big (z := fun j => y j + first G j) fun j n => by simpa [first, n] using (m.1 j).antisymm' (by simpa [δ, n] using m.2 j)]
    exact (hM ⟨y, m, rfl⟩).trans_lt (lt_add_one M)
  have lim := (continuous_twist (p := rename (↑) p) (F := F) r cτ fun x j n => by simp [τ, b, n, mt (big ·) n]).tendsto 0
  refine ⟨p, hp, τ0 ▸ le_of_tendsto (x := 𝓝[>] 0) (tendsto_nhdsWithin_of_tendsto_nhds lim.abs) ?_⟩
  filter_upwards [nhdsWithin_le_nhds size, self_mem_nhdsWithin] with x size (x0 : 0 < x)
  have b0 (j : F) : 0 < b x j := by simp only [b, j.2, ite_true]; positivity
  refine le (b x) (fun j => b x j * c j) (fun j => b x j * c j * c j) _ (fun j => by simp [b0, c0]) ?_ ?_ (fun j => ?_) fun y m => (size y m).le
  iterate 2 (convert small using 3 with j; have := b0 j; have := c0 j; field_simp)
  by_cases m : j ∈ G
  · simp [δ, b, c, m]
  · have := c0 j
    simp only [δ, m, ite_false]; positivity

theorem bounded_of_mem (h : P ∈ Submodule.span ℝ {P | C.IsHilbert P}) : Bounded P T t G := by
  induction h using Submodule.span_induction with
  | mem P h => exact bounded sub h
  | zero => exact ⟨0, fun _ _ => .of_forall fun _ => ⟨0, fun _ => by simp, by simp⟩⟩
  | add P P' _ _ h h' =>
    obtain ⟨⟨K, h⟩, K', h'⟩ := And.intro h h'
    refine ⟨K + K', fun r near => ?_⟩
    filter_upwards [h r near, h' r near] with F ⟨p, e, l⟩ ⟨p', e', l'⟩
    exact ⟨p + p', fun a => by rw [Pi.add_apply, e, e', map_add], by grw [map_add, map_add, LinearMap.add_apply, abs_add_le, l, l']⟩
  | smul c P _ h =>
    obtain ⟨K, h⟩ := h
    refine ⟨|c| * K, fun r near => (h r near).mono fun F ⟨p, e, l⟩ => ⟨c • p, fun a => by rw [Pi.smul_apply, e, smul_eval]; rfl, ?_⟩⟩
    grw [map_smul, map_smul, LinearMap.smul_apply, smul_eq_mul, abs_mul, l]

end SteinbergRankThree.Picard.Local.Bound
