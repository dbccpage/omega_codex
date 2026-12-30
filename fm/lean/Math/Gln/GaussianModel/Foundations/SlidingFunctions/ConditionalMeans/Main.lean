import Gln.GaussianModel.Foundations.SlidingFunctions.ConditionalMeans.Defs
import Gln.GaussianModel.Foundations.SlidingFunctions.ConditionalMeans.Responses
import Gln.GaussianModel.Foundations.SlidingFunctions.Digits.Styles
import Gln.GaussianModel.Foundations.SlidingFunctions.FunctionSpace.Defs

noncomputable section
namespace GaussianFoundations.SlidingFunctions.Means
open GaussianFoundations.Flag GaussianFoundations.Motives Filter Topology MeasureTheory Set
variable {L : Lin} [World L] {ℓ : ℕ} [Fact ℓ.Prime] {R : Digits L ℓ} [Sheaves L] [Places L] {D : PrimeDivisors L Nat.Primes} {Z : Flow}
  (T : Tower D Z) (c : Lead R) {M : Coefs ℓ} (A : Style M Z) {u : Controls ℓ → ℝ} {τ : Z → ℝ} {N n : ℕ} {B : ℝ} {Λ : ℝ → ℝ}

def moved (f : Finitary u) (m : Measurable τ) : Style M Z := A.addShift (fun _ ζ x => u x * τ ζ) fun _ => .mul f m

def mark (u : Controls ℓ → ℝ) (N n : ℕ) (ζ : Z) (t : ℝ) : L.SubspaceFlag :=
  A.strength ζ • c.mark N n (M.form (A.type ζ) (T.galois ζ)) fun x => A.shift ζ x + ↑(u x * t)

variable (f : Finitary u) (p : 0 < N) (b : ∀ ζ, A.strength ζ ≤ B ∧ (A.strength ζ ≠ 0 → |Z.pos ζ| ≤ B))

include f b in
theorem norm_mark_le (ζ t) : ‖mark T c A u N n ζ t‖ ≤ B :=
  ((moved A f (measurable_const (a := t))).norm_marks_le c N n T.galois ζ).trans (b ζ).1

include f p b in
theorem exists_modulus {K : ℝ} (K₀ : 0 ≤ K) (η) : ∃ a ≥ 0, 0 < η → ∀ n ≥ N + M.slack, ∀ ζ s t,
    d2 (mark T c A u N n ζ s) (mark T c A u N n ζ t) * K ≤ η + a * (s - t) ^ 2 := by
  obtain e | e := le_or_gt η 0
  · exact ⟨0, le_rfl, fun h => (e.not_gt h).elim⟩
  have B₀ := (A.nonneg 1).trans (b 1).1
  obtain ⟨ε, pε, hε⟩ := exists_pos_mul_lt e (B * K)
  obtain ⟨δ, d, h⟩ := c.exists_d2_mark_le N pε
  obtain ⟨U, hU⟩ := f.finite_range.isBounded.exists_norm_le
  obtain ⟨ρ, r, hρ⟩ := exists_pos_mul_lt d U
  refine ⟨(B + B) * K / ρ ^ 2, by positivity, fun _ n l ζ s t => ?_⟩
  obtain k | k := le_total |s - t| ρ
  · have fin (t : ℝ) := (moved A f (measurable_const (a := t))).finitary_shift ζ
    have := h (M.ample p l (A.type ζ) (T.galois ζ)) (fin s) (fin t) fun x => by
      simp only [moved, Style.addShift_shift, dist_eq_norm, add_sub_add_left_eq_sub, ← AddCircle.coe_sub, ← mul_sub]
      exact QuotientAddGroup.norm_mk_le_norm.trans ((norm_mul_le_of_le (hU _ (mem_range_self x)) k).trans hρ.le)
    rw [mark, mark, d2_smul _ _ (A.nonneg ζ)]
    exact le_add_of_le_of_nonneg ((mul_le_mul_of_nonneg_right (mul_le_mul (b ζ).1 this (d2_nonneg ..) B₀) K₀).trans (by linarith)) (by positivity)
  · grw [d2_le_norm_add, norm_mark_le T c A f b, norm_mark_le T c A f b, ← sq_abs (s - t), ← e, zero_add, div_mul_eq_mul_div, le_div_iff₀ (by positivity), k]

variable [Averaging L] [Values T] {X : Type*} {l : Filter X} {z : X → Z}

def energy (t : Tendsto z l (generic Z)) (slack : N + M.slack ≤ n) (Λ₀ : ∀ η, 0 ≤ Λ η)
    (mod : ∀ η > 0, ∀ ζ s t, d2 (mark T c A u N n ζ s) (mark T c A u N n ζ t) * (B * (8 * B + 4)) ≤ η + Λ η * (s - t) ^ 2) (a : (Z → ℝ) → ℝ)
    (lim : ∀ τ (m : Measurable τ), Tendsto (fun z => ‖T.narrow c N n (moved A f m) 0 z‖ ^ 2) (generic Z) (𝓝 (a τ))) :
    Energy l (fun x => near D B (Z.pos (z x))) (fun x ω => T.θ ω * (z x)⁻¹) (vol Z B) Λ :=
  have h {τ : Z → ℝ} (m : Measurable τ) : IsMarking _ B fun ζ => mark T c A u N n ζ (τ ζ) :=
    (moved A f m).isMarking c p slack T.galois.continuous (fun ζ => (b ζ).1) fun ζ => (b ζ).2
  { spreads := spreads T t B
    val τ x := ‖T.avg (fun ζ => mark T c A u N n ζ (τ ζ)) 0 (z x)‖ ^ 2 / 2
    lim τ := a τ / 2
    resp τ x ω s := response ω.2 (D.thick 1 (Z.pos (z x) - Real.log ω.1) ω) (mark T c A u N n (T.θ ω * (z x)⁻¹) s)
      (T.avg (fun ζ => mark T c A u N n ζ (τ ζ)) 0 (z x))
    tendsto m := ((lim _ m).comp t).div_const 2
    bdd τ x σ m := ((h m).marked.1.comp (T.measurable_θ.mul_const _)).response (.const _) measurable_snd (by fun_prop)
    nonneg := Λ₀
    modulus m e := .of_forall fun x ω s t => (le_of_abs_le (abs_rampPairing_sub_left ..)).trans <| le_trans (mul_le_mul (rampDist_le_l2Dist ..)
      ((T.norm_avg_le (h m).marked ..).trans (T.total_le (fun _ => (abs_of_nonneg (Flag.norm_nonneg _)).trans_le (norm_mark_le T c A f b ..))
        ((A.nonneg 1).trans (b 1).1)
        (fun ζ n => (b ζ).2 fun e => by simp [mark, e] at n) _)) (Flag.norm_nonneg _) (d2_nonneg ..)) (mod _ e ..)
    C := B + B
    rise {τ σ U} x m m' o sub := by
      have resp {m C} (h : IsMarking C B m) (y) : T.resp m 0 (z x) y =
          ∫ ω, response ω.2 (D.thick 1 (Z.pos (z x) - Real.log ω.1) ω) (m (T.θ ω * (z x)⁻¹)) y ∂near D B (Z.pos (z x)) := by
        rw [Frobenius.resp, sub_zero]
        exact (setIntegral_eq_integral_of_forall_compl_eq_zero fun ω n => by
          rw [not_not.1 (mt h.support (by rwa [pos_div])), rampPairing_zero_left]).symm
      have rise := T.avg_rise (h m).marked (h (m.add m')).marked 0 (z x)
      have le : T.total (fun ζ => d2 (mark T c A u N n ζ (τ ζ)) (mark T c A u N n ζ ((τ + σ) ζ))) (z x) ≤
          (B + B) * ∫ ω, U.indicator 1 (T.θ ω * (z x)⁻¹) ∂near D B (Z.pos (z x)) := by
        have i : BddReal (U.indicator 1) := (BddReal.const 1).indicator o
        rw [integral_near, ← T.total_const_mul]
        refine T.total_mono ((h m).marked.d2 (h (m.add m')).marked) ((within_cut i.1 (of_bddReal i) B).confined.mul_left (.const _)) (fun ζ => ?_) _
        by_cases k : |Z.pos ζ| ≤ B
        · by_cases j : ζ ∈ U
          · grw [d2_le_norm_add, norm_mark_le T c A f b, norm_mark_le T c A f b]; simp [cut, k, j]
          · simp [cut, k, j, Function.support_subset_iff'.1 sub ζ j]
        · simp [cut, k, mark, not_not.1 (mt (b ζ).2 k)]
      rw [resp (h m), resp (h (m.add m')), ← integral_sub (μ := near ..) (T.integrable_resp (h (m.add m')).marked ..).restrict
        (T.integrable_resp (h m).marked ..).restrict] at rise
      have sq := pow_le_pow_left₀ (T.total_nonneg (fun _ => d2_nonneg ..) _) le 2
      constructor <;> linarith! [(sq_nonneg _).trans rise.1, rise.2]
    settles m m' := settles T t (h m) (h m') }

include f p in
theorem coh_le [Space T c M] {x} {ξ a : ℕ → ℝ} {φ : M.TypeIndex → Z → ℝ} {A'} (int : M.IsIntegral x)
    (h : ∀ i, T.HasMean ξ (fun n θ => a n * M.int x i (T.galois θ)) (φ i)) (s : A.Shifted A' fun i ζ x => u x * φ i ζ) : T.coh c N A' ≤ T.coh c N A := by
  have := neBot_along (Z := Z) (h 0).1
  obtain ⟨B, b⟩ := A.narrow.bounded
  have B₀ := (A.nonneg 1).trans (b 1).1
  choose Λ Λ₀ mod using exists_modulus T c A f p b (K := B * (8 * B + 4)) (by positivity)
  obtain ⟨F, fits⟩ := A.exists_fits
  obtain ⟨ε, tε, close⟩ := Space.near (T := T) (c := c) (M := M) F
  obtain ⟨ε', tε', push⟩ := Space.push (T := T) (c := c) F int
  choose C bound using fun i => near_along (h i) B
  obtain ⟨K, hK⟩ := Finite.exists_le C
  have m := A.measurable_ofType fun i => (h i).4
  have w := within_cut m (fun B => by
    choose C k using fun i => (h i).5 B
    exact (Finite.exists_le C).imp fun _ l ζ m => (k _ ζ m).trans (l _)) B
  let V := (vol Z B).real univ
  let Q := V * |K| ^ 2 + ∫ ζ, cut B (fun ζ => φ (A.type ζ) ζ) ζ ^ 2 ∂vol Z B
  suffices ∀ η > 0, ∀ J : ℕ, 0 < J → (T.coh c N A' - T.coh c N A) / 2 - V * η ≤ Λ η * Q / J from le_of_forall_pos_le_add fun δ d => by
    obtain ⟨η, e, l⟩ := exists_pos_mul_lt d (2 * V)
    linarith [ge_of_tendsto (tendsto_const_div_atTop_nhds_zero_nat _) ((eventually_gt_atTop 0).mono (this η e))]
  intro η e J J₀
  refine sub_nonpos.1 (ge_of_tendsto (x := atTop) (f := fun n => ε n + J * (ε' n / 2))
    (by simpa using tε.tendsto.add ((tε'.tendsto.div_const 2).const_mul (J : ℝ))) ?_)
  filter_upwards [fits, close, push, eventually_ge_atTop (10 * N), eventually_ge_atTop (N + M.slack)] with n fits close push ten slack
  have (τ : Z → ℝ) (m : Measurable τ) : ∃ a, |a - T.coh c N (moved A f m)| ≤ ε n ∧
      Tendsto (fun z => ‖T.narrow c N n (moved A f m) 0 z‖ ^ 2) (generic Z) (𝓝 a) := by
    obtain ⟨a, l, t⟩ := close N p ten (moved A f m) (fits.congr rfl)
    obtain ⟨_, _, k⟩ := (moved A f m).exists_isMarking c p slack T.galois.continuous
    exact ⟨a, l, tendsto_generic ((T.bddFlags_avg k.marked measurable_const measurable_id).norm.pow 2) <| tendsto_of_abs 1 fun η e =>
      (t η e).mono fun _ k => by rw [sub_zero, abs_of_nonneg (by positivity), one_mul]; exact k 0⟩
  choose! lim hl t using this
  let E := energy T c A f p b (tendsto_point (ξ := ξ)) slack Λ₀ (fun η e => mod η e n slack) lim t
  have mψ (y : ℕ × Z) : Measurable fun ζ => a y.1 * M.int x (A.type ζ) (T.galois (ζ * point ξ y)) :=
    A.measurable_ofType fun i => ((h i).2 y.1).comp (measurable_mul_const _)
  have key : lim _ / 2 ≤ lim 0 / 2 + V * η + J * (ε' n / 2) + Λ η * Q / J := E.lim_mean_le e J₀ (abs_nonneg K) mψ
    ((eventually_all.2 bound).mono fun y k => (eventually_all.2 k).mono fun ω k => by
      rw [inv_mul_cancel_right]; exact (k _).trans ((hK _).trans (le_abs_self K)))
    w.confined.1 (fun g b => by simpa only [inv_mul_cancel_right] using tendsto_types A.measurable_type h b) fun τ m =>
      ((tendsto_point.mono_right generic_le).eventually (push N p ten)).mono fun y k => by
        refine (sub_div ..).ge.trans (div_le_div_of_nonneg_right (le_of_abs_le (k (moved A f m) (moved A f (m.add ((mψ y).div_const J)))
          (u · * (a y.1 / J)) 0 (fits.congr rfl) (f.imp fun _ d _ _ e => by simp only [d e]) ⟨rfl, rfl, fun ζ x => ?_⟩)) zero_le_two)
        simp only [moved, Style.addShift_shift, Style.addShift_type, add_assoc, ← AddCircle.coe_add, Pi.add_apply]
        congr 2; ring
  have same : lim (cut B fun ζ => φ (A.type ζ) ζ) / 2 = lim (fun ζ => φ (A.type ζ) ζ) / 2 :=
    tendsto_nhds_unique (E.tendsto w.1) <| (E.tendsto m).congr fun y => congrArg (‖T.avg · 0 _‖ ^ 2 / 2) <| funext fun ζ => by
      by_cases k : A.strength ζ = 0
      exacts [by simp [mark, k], by simp [cut, (b ζ).2 k]]
  have h₀ := abs_le.1 (hl 0 measurable_const)
  have h₁ := abs_le.1 (hl _ m)
  rw [← (Style.Shifted.refl A).unique (A'' := moved A f (τ := 0) _) ⟨rfl, rfl, by simp [moved]⟩] at h₀
  rw [← s.unique (A'' := moved A f m) ⟨rfl, rfl, fun _ _ => rfl⟩] at h₁
  linarith

end Means

instance meansSlide {L : Lin} [World L] {ℓ : ℕ} [Fact ℓ.Prime] {R : Digits L ℓ} [Sheaves L] [Places L] {D : PrimeDivisors L Nat.Primes} {Z : Flow}
    (T : Tower D Z) (c : Lead R) (M : Coefs ℓ) [Averaging L] [Values T] [Space T c M] : MeansSlide T c M :=
  ⟨fun int h => ⟨fun i => (h i).4, fun i => (h i).5, fun {_ A A' u} p f s => (Means.coh_le T c A f p int h s).antisymm <|
    Means.coh_le T c A' (u := -u) (f.imp fun _ d _ _ e => by simp [d e]) p int h (s.symm.congr (by simp))⟩⟩

end GaussianFoundations.SlidingFunctions
