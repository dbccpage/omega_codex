import Gln.GaussianModel.TensorProducts.Volume.Independence
import Gln.GaussianModel.TensorProducts.Volume.Haar

noncomputable section
namespace GaussianTensorProducts.Volume
open Grand Grand.𝔸 Grand.Limit Real Filter Topology Theory Finset

variable {I P ι : Type} {n N : I → ℕ} [Fintype I] [Nonempty I] [Setting I n P] {R α : ι → ℝ} {𝒯 : Theory R P} {B : I → ι → ℝ} {x E : I → ι → P → ℝ} {p : P} {ρ : ℝ}
  {F : ∀ j, GL (Fin (n j)) 𝔸 → ℂ} {A : ∀ j, GaussianFoundations.Ideles.Place ℚ → Fin (n j) → ℂ} {a : ι → ℝ → ℝ} {b : ℝ → ℝ}

theorem slim_least_of_forall (h : ∀ j, 𝒯.Slim (E j)) : 𝒯.Slim fun i => least (E · i) := by
  have pos (i p m) : 0 ≤ least (E · i) p := le_ciInf fun j => (h j).nonneg i p m
  have v : 𝒯.Vertical fun i => least (E · i) := (h (Classical.arbitrary I)).vertical.of_le fun i p m => (abs_of_nonneg (pos i p m)).trans_le (Finite.ciInf_le ..)
  exact ⟨(Good.inf' univ_nonempty (fun j _ => (h j).good) (v.congr fun _ _ _ => (inf'_univ_eq_ciInf _).symm)).congr fun _ _ _ => inf'_univ_eq_ciInf _, v, pos⟩

omit [Nonempty I] in
theorem mul_least (e : ∀ j, 𝒯.Ends (fun _ => chain j) (B j) α (x j) (E j)) {i} (height : ∀ j, HeightLE (B j i) fun h => b (position h) * F j h) (m : p ∈ 𝒯.good i) :
    b (spot (α i) p) * (∏ j, ‖valueAt (F j) (chain j p) (spot (α i) p)‖ ^ 2) * least (E · i) p = weighted F (α i) b p :=
  mul_eq_mul_left_iff.2 <| or_iff_not_imp_right.2 fun ne => iInf_congr fun j => let ⟨q, pos⟩ := (e j).isCut.sharp.pos i p m
    ((e j).eq i p m _ ((abs_spot_sub ..).le.trans (by norm_num)) (reaches_of_value (q := q) (a := (b ·)) (by simpa using pos) (height j)
      (mod_cast left_ne_zero_of_mul ne) (by simpa using prod_ne_zero_iff.1 (right_ne_zero_of_mul ne) j (mem_univ _)))).2

theorem good_mul {U w : ι → P → ℝ} (l : 𝒯.Label U fun i p => w i p) : 𝒯.Good fun i p => w i p * U i p := by
  simpa using (l.good l.slim.good (.const 1) fun i p m => by simp [abs_of_nonneg (l.slim.nonneg i p m)]).re

theorem profiles_of_short (R : ι → ℝ) : b ∈ shorts ρ → Profiles R ρ (fun _ => 0) fun _ => b
  | ⟨z, K, l⟩ => ⟨.const _, fun h => by simpa using mt (z _) h, _, .const (K : ℝ), fun _ => l.dist_le_mul⟩

theorem mul_exp_mem (m : b ∈ shorts ρ) (r : 0 ≤ ρ) (c : ℝ) : (fun σ => b σ * exp (c * σ)) ∈ shorts ρ := by
  have s : HasCompactSupport fun σ => plateau (-ρ) ρ 1 σ * exp (c * σ) := (plateau_compact (by linarith) one_pos).mul_right
  obtain ⟨L, l⟩ := ContDiff.lipschitzWith_of_hasCompactSupport (𝕂 := ℝ) s ((contDiff_plateau (k := 1)).mul (by fun_prop)) one_ne_zero
  obtain ⟨C, top⟩ := l.continuous.bounded_above_of_compact_support s
  obtain ⟨D, -, top'⟩ := (profiles_of_short (fun _ : Unit => 0) m).bound
  obtain ⟨z, K, k⟩ := m
  have e (σ) : b σ * exp (c * σ) = b σ * (plateau (-ρ) ρ 1 σ * exp (c * σ)) := by
    obtain h | h := lt_or_ge ρ |σ|; exacts [by simp [z σ h], by rw [plateau_eq_one one_pos (abs_le.1 h).1 (abs_le.1 h).2, one_mul]]
  refine ⟨fun σ h => by simp [z σ h], _, .of_dist_le' (K := D () * L + K * C) fun σ τ => ?_⟩
  rw [e, e, dist_eq_norm]
  convert norm_add_le_of_le (norm_mul_le_of_le (top' () σ) (l.norm_sub_le σ τ)) (norm_mul_le_of_le (k.norm_sub_le σ τ) (top τ)) using 1
  exacts [congrArg _ (by ring), by rw [dist_eq_norm]; ring]

variable (P N F) in
def Tends (α : ℝ) (a : ℝ → ℝ) (v : ℝ) : Prop := Measures Nat.cast (fun _ => α) (fun _ => v) (fun _ => sound (P := P) N) fun _ => weighted F α a

theorem Tends.recentre {α β v} (h : Tends P N F α b v) (short : ∀ σ, b σ ≠ 0 → |σ - α| < 1 / 4 ∧ |σ - β| < 1 / 4) : Tends P N F β b v := by
  have same {γ} {p : P} (m : p ∈ sound N) (ne : weighted F γ b p ≠ 0) : spot α p = spot β p :=
    have l := short _ (left_ne_zero_of_mul (left_ne_zero_of_mul ne))
    have k {α} := spot_of_dwell (α := α) m.choose_spec.2.2 (dwell_of_weighted ne (Classical.arbitrary I))
    (k l.1).trans (k l.2).symm
  obtain ⟨V, X, Y, f, k⟩ := Measures.recentre (α' := fun _ => β) h fun _ _ => same
  have e : (whole Nat.cast fun _ => sound (P := P) N).Near (fun _ => weighted F β b) fun _ => weighted F α b := .of_eq fun _ p m => by_contra fun ne =>
    ne (by rw [weighted, weighted, (Ne.ne_or_ne 0 ne).elim (same m) (same m)])
  exact ⟨V, X, Y, ⟨f.1, e.trans f.2, fun j => (f.3 j).of_near e, fun j => (f.4 j).of_near e⟩, k⟩

theorem Tends.flow {α v} (h : Tends P N F α b v) (vec : ∀ j, IsVector (N j) (A j) (F j)) (t) : Tends P N F (α + t) (fun σ => b (σ - t)) (exp (-(half n * t)) * v) := by
  obtain ⟨V, X, Y, f, k⟩ := Measures.flow (t := fun _ => t) h (.const _) (fun _ p m => ⟨(flow_mem_over t).2 m, _, m.choose_spec.2.2⟩) fun _ _ => dwell_of_weighted
  have e : (whole Nat.cast fun _ => sound (P := P) N).Near (fun _ => weighted F (α + t) fun σ => b (σ - t)) fun _ p => weighted F α b (GaussianTensorProducts.flow t p) := .of_eq fun _ p m => by
    simp only [weighted, spot_flow, chain_flow, dwell_dilation, sub_add_cancel]
    refine congrArg (_ * · * _) (prod_congr rfl fun j _ => congrArg (· ^ 2) ?_)
    have := Factors.neZero P j
    have away : N j ∈ away (chain j p) := ⟨(vec j).level_ne, by simpa using Hodge.fibreWeight_eq_zero (over_mono (fun _ => mt (·.mul_left 6)) (sound_le j m))⟩
    obtain ⟨q, -, -, pos⟩ := m
    rw [← chain_fibreAt j] at pos
    generalize chain j p = c, spot (α + t) p = σ at pos away
    have iff {h} := (Hodge.framed_dilation (-t)).1.at_iff (h := h) pos (Cycle.Tube.one_away pos)
    simp only [← dilation_neg, neg_neg] at iff
    by_cases ex : ∃ h, At (dilation (n j) t • c) h ∧ position h = σ - t
    · obtain ⟨h, k, e⟩ := ex
      rw [← e, k.valueAt_eq (q := q) (by simpa) (vec j).right (vec j).level (by simpa), ← (vec j).norm_dilation (-t),
        ← (iff.1 k).valueAt_eq pos (vec j).right (vec j).level away, position_mul, (Hodge.framed_dilation _).2, e]
      simp
    rw [valueAt, valueAt, dite_eq_right ex, dite_eq_right]
    exact fun ⟨h, k, e⟩ => ex ⟨dilation _ t * h, iff.2 (by simpa [dilation_neg]), by rw [position_mul, (Hodge.framed_dilation _).2, e]; ring⟩
  exact ⟨V, X, Y, ⟨f.1, e.trans f.2, fun j => (f.3 j).of_near e, fun j => (f.4 j).of_near e⟩, k⟩

variable (vec : ∀ j, IsVector (N j) (A j) (F j))
include vec

omit [Nonempty I] in
theorem above_sound (i : ι) : above (fun _ => (∑ j, 6 * N j : ℕ)) i ⊆ sound (P := P) N := over_mono fun _ l j =>
  Nat.not_dvd_of_pos_of_lt (by have := (vec j).level_ne; omega) ((single_le_sum (f := (6 * N ·)) (by simp) (mem_univ j)).trans_lt (Nat.cast_lt.1 l.out))

omit [Nonempty I] in
theorem hasPrime_sound (R : ι → ℝ) : HasPrime R fun _ => sound (P := P) N :=
  (hasPrime_above (.const _)).imp fun _ => .imp_right fun h i => ⟨(h i).1, fun p k => above_sound vec i ((h i).2 p k)⟩

variable (P) in
theorem good_weighted (h : Profiles R (9 / 40) α a) : (whole R fun _ => sound (P := P) N).Good (fun i => weighted (fun j => trunc (F j) (R i)) (α i) (a i)) ∧
    ∀ᶠ B in wide R, ∀ j i, HeightLE (B i) fun g => a i (position g) * trunc (F j) (R i) g := by
  classical
  have := Factors.neZero P
  let χ (σ) : ℂ := plateau (-(9 / 40)) (9 / 40) (1 / 40) σ
  have short (σ) (h : χ σ ≠ 0) : |σ| < 1 / 4 := by
    have := plateau_ne_zero (by norm_num) (by norm_num) (Complex.ofReal_ne_zero.1 h); exact abs_lt.2 ⟨by linarith [this.1], by linarith [this.2]⟩
  have one {i σ} (ne : a i σ ≠ 0) : χ (σ - α i) = 1 := have l := abs_le.1 (h.short ne); Complex.ofReal_eq_one.2 (plateau_eq_one (by norm_num) l.1 l.2)
  have level (j) := Hodge.mem_levels (𝒯 := whole R fun _ => sound (P := P) N) (fun _ => sound_le j) (vec j).level_ne j
  have w (j) := Hodge.weights (χ := χ) (vec j) (Complex.ofRealCLM.contDiff.comp contDiff_plateau) (fun σ h => (short σ h).le) h.position (level j)
  have wide := eventually_all.2 fun j => Hodge.wide_height (w j)
  refine ⟨?_, wide.mono fun B k j i g ne => k j i (mul_ne_zero (by simp [one (Complex.ofReal_ne_zero.1 (left_ne_zero_of_mul ne))]) (right_ne_zero_of_mul ne))⟩
  obtain ⟨B, bB, -, height⟩ := Hodge.exists_wide wide
  choose x E e using fun j => exists_whole_ends P N α j bB
  obtain ⟨⟨k⟩, K, bK, lip⟩ := And.intro ‹Nonempty I› h.lipschitz
  have short' (i s) (z : (a i (s + α i) : ℂ) ≠ 0) : |s| < 1 / 4 := lt_of_le_of_lt (b := 9 / 40) (by simpa using h.short (Complex.ofReal_ne_zero.1 z)) (by norm_num)
  have low (j i) : HeightLE (B i) fun g => a i (position g) * trunc (F j) (R i) g := fun g ne =>
    height j i (mul_ne_zero (by simp [one (Complex.ofReal_ne_zero.1 (left_ne_zero_of_mul ne))]) (right_ne_zero_of_mul ne))
  have slim := slim_least_of_forall fun j => (e j).slim
  have label {j G} (w k) := (Weighs.label (F := G) ⟨e j, w, k⟩).mono slim (.const 1) fun _ _ _ => (Finite.ciInf_le _ j).trans (one_mul _).ge
  have first := label (j := k) ((vec k).weights (χ := fun i s => a i (s + α i)) h.position (level k) bK
    (fun i s t => by simpa [← Complex.ofReal_sub] using lip i (s + α i) (t + α i)) fun i s z => (short' i s z).le) fun i g ne => low k i (by simpa [cuspWeight] using ne)
  replace label (j) := label (w j) (height j)
  refine (good_mul (((first.mul (label k).conj).mul (.prod (s := univ.erase k) slim fun j _ => (label j).mul (label j).conj)).congr fun i p m _ => ?_)).congr
    fun i _ => mul_least e (low · i)
  simp only [weight_spot m.choose_spec.2.2 short, weight_spot m.choose_spec.2.2 (short' i), sub_add_cancel]
  obtain z | ne := eq_or_ne (a i (spot (α i) p)) 0; · simp [z]
  simp [one ne, mul_assoc, Complex.mul_conj', ← mul_prod_erase _ _ (mem_univ k)]

variable (P) in
theorem exists_fits {J : Type} [Finite J] {a : J → ι → ℝ → ℝ} (h : ∀ k, Profiles R (9 / 40) α (a k)) : ∃ B X Y, Bounded R B ∧
    letI S j i := {p : P | Reaches (B i) (chain j p) (spot (α i) p)}
    ((α = fun _ => 0) → ∀ j, Times R B (fun _ => sound N) (S j) (X j) (Y j) j) ∧ ∀ k, ∃ V, Fit R α (fun _ => sound (P := P) N) V (fun i => weighted F (α i) (a k i)) X Y ∧
      ∀ j, (whole R fun _ => sound N).Below V fun i => (S j i).indicator fun p => densityTime (chain j p) (spot (α i) p) := by
  obtain ⟨B, bB, -, height⟩ := Hodge.exists_wide (eventually_all.2 fun k => (good_weighted P vec (h k)).2)
  choose x E e using fun j => exists_whole_ends P N α j bB
  choose X Y bX bY _ _ eX eY using fun j => exists_actual (e j)
  refine ⟨B, X, Y, bB, by rintro rfl j; exact ⟨bX j, bY j, fun _ _ => (·.2), eX j, eY j⟩, fun k => ?_⟩
  obtain ⟨V, b, e⟩ := (good_weighted P vec (h k)).1
  exact ⟨V, fit_of_truncated_weights vec (h k) (fun _ _ m => ⟨_, m.choose_spec.2.2⟩) (height k) b.normed e bX bY eX eY⟩

variable (P) in
theorem exists_tends (h : Profiles R (9 / 40) α a) : ∃ v, Measures R α v (fun _ => sound (P := P) N) (fun i => weighted F (α i) (a i)) ∧ ∀ i, Tends P N F (α i) (a i) (v i) := by
  have b : Bounded (fun x : ι × ℕ => big (R x.1) + x.2) fun x => R x.1 := Bounded.self.of_abs_le fun _ => (abs_le_big _).trans (by simp)
  obtain ⟨K, bK, lip⟩ := h.lipschitz
  obtain ⟨_, _, _, -, -, k⟩ := exists_fits P vec (J := Unit) (a := fun _ (x : ι × ℕ) => a x.1) fun _ =>
    ⟨(h.position.comp Prod.fst).trans b, h.short, _, (bK.comp Prod.fst).trans b, fun x => lip x.1⟩
  exact exists_limit (hasPrime_sound vec) (k ()).choose_spec.1.measures

omit [Nonempty I] in
theorem Tends.unique {α v v'} (h : Tends P N F α b v) (k : Tends P N F α b v') : v = v' :=
  sub_eq_zero.1 ((Measures.unique h (hasPrime_sound vec _) k).eq_zero exists_nat_ge)

variable (P) in
theorem exists_multiple_integral : ∃ v ≥ 0, ∀ b ∈ shorts (1 / 5), Tends P N F 0 b (v * ∫ σ, b σ * exp (-(half n * σ))) := by
  choose! L tends using fun b (m : b ∈ shorts (9 / 40)) => show ∃ v, Tends P N F 0 (fun σ => b σ * exp (half n * σ)) v from
    let ⟨_, _, h⟩ := exists_tends P vec (profiles_of_short (fun _ : Unit => 0) (mul_exp_mem m (by norm_num) _)); ⟨_, h ()⟩
  have prime := hasPrime_sound (P := P) vec Nat.cast
  have profile {b} (m : b ∈ shorts (9 / 40)) := profiles_of_short Nat.cast (mul_exp_mem m (by norm_num) (half n))
  have linear {a b} (s t : ℝ) (m : a ∈ shorts (9 / 40)) (k : b ∈ shorts (9 / 40)) : L (s • a + t • b) = s * L a + t * L b := by
    have sum := add_mem (Submodule.smul_mem _ s m) (Submodule.smul_mem _ t k)
    obtain ⟨_, X, Y, -, -, h⟩ := exists_fits P vec fun j : Fin 3 => profile (b := ![a, b, s • a + t • b] j) (by fin_cases j <;> assumption)
    choose V f _ using h
    refine (tends _ sum).unique vec ⟨_, X, Y, ⟨((f 0).1.const_mul (.const s)).add ((f 1).1.const_mul (.const t)),
      .trans (.of_eq fun _ _ _ => by simp [weighted]; ring) (((f 0).2.const_mul (.const s)).add ((f 1).2.const_mul (.const t))), (f 2).3, (f 2).4⟩, ?_⟩
    refine (((Bounded.const (s : ℂ)).mul_negligible (Measures.eq (tends a m) prime (f 0))).add
      ((Bounded.const (t : ℂ)).mul_negligible (Measures.eq (tends b k) prime (f 1)))).congr fun _ => ?_
    simp only [cl_add, cl_mul, add_mul, mul_add, smul_mul_assoc, mul_smul_comm, map_add, map_smul, smul_eq_mul]; push_cast; ring
  have haar : IsHaar (9 / 40) L := by
    refine ⟨fun m k => by simpa using linear 1 1 m k, fun c m => by simpa using linear c 0 m m, fun {a} m pos => ?_, fun {a} t m k => ?_⟩
    · obtain ⟨B, X, Y, bB, times, h⟩ := exists_fits P vec fun _ : Unit => profile m
      obtain ⟨V, f, c⟩ := h ()
      have sub := above_sound (P := P) (ι := ℕ) vec
      obtain ⟨v, z, e⟩ := volume_nonneg (J := univ) (.const _) (fun _ => bB) (fun j => (times rfl j).mono fun i => Set.inter_subset_inter_left _ (sub i)) .one f.1
        (fun j _ => (c j).shrink sub) (NegligibleOn.mono f.2 sub) fun _ p _ =>
          mul_nonneg (mul_nonneg (mul_nonneg (pos _) (exp_nonneg _)) (by positivity)) (le_ciInf fun _ => FormsAsCovers.Graph.GraphBandOrders.densityTime_nonneg ..)
      refine min_eq_right_iff.1 (Negligible.eq_zero (((Measures.eq (tends a m) prime f).sub e).mono fun i => ?_) exists_nat_ge)
      have := z i
      simp only [mul_one, sub_sub_sub_cancel_left, ← Complex.ofReal_sub, Complex.norm_real, norm_eq_abs]; clear * - this; grind
    have moved := (tends _ (Submodule.smul_mem _ (exp (half n * t)) m)).flow vec t
    have e (σ) : (exp (half n * t) • a) (σ - t) * exp (half n * (σ - t)) = a (σ - t) * exp (half n * σ) := by
      rw [Pi.smul_apply, smul_eq_mul, mul_sub, exp_sub]; field_simp
    rw [show L (exp (half n * t) • a) = exp (half n * t) * L a by simpa using linear (exp (half n * t)) 0 m m, exp_neg, inv_mul_cancel_left₀ (exp_ne_zero _), funext e] at moved
    refine (tends _ k).unique vec (moved.recentre fun σ ne => ?_)
    rw [zero_add, sub_zero]
    exact ⟨by linarith [not_lt.1 (mt (m.1 _) (left_ne_zero_of_mul ne))], by linarith [not_lt.1 (mt (k.1 σ) (left_ne_zero_of_mul ne))]⟩
  obtain ⟨v, e⟩ := haar.exists_eq (ρ' := 1 / 5) (by norm_num) (by norm_num)
  have one : profileTentFunction (1 / 5) ∈ shorts (1 / 5) := by simpa using profileTentFunction_sub_mem_shorts (t := 0) (h := 1 / 5) (ρ := 1 / 5) (by simp)
  refine ⟨v, nonneg_of_mul_nonneg_left (e _ one ▸ haar.nonneg (shorts_mono (by norm_num) one) profileTentFunction_nonneg) (integral_profileTentFunction_pos (by norm_num)), fun b m => ?_⟩
  have m := mul_exp_mem m (by norm_num) (-half n)
  have := e _ m ▸ tends _ (shorts_mono (by norm_num) m)
  simpa [mul_assoc, ← exp_add] using this

omit vec in
variable (P N F) in
def Integrates (v : ℝ) : Prop := ∀ ⦃ι : Type⦄ ⦃R α : ι → ℝ⦄ ⦃a : ι → ℝ → ℝ⦄, Profiles R (1 / 5) α a →
  Measures R α (fun i => v * ∫ σ, a i σ * exp (-(half n * σ))) (fun _ => sound (P := P) N) fun i => weighted F (α i) (a i)

variable (P) in
theorem exists_integrates : ∃ v ≥ 0, Integrates P N F v := by
  obtain ⟨v, z, e⟩ := exists_multiple_integral P vec
  refine ⟨v, z, fun ι R α a h => ?_⟩
  obtain ⟨w, k, tends⟩ := exists_tends P vec { h with short := fun ne => (h.short ne).trans (by norm_num) }
  obtain ⟨K, -, lip⟩ := h.lipschitz
  convert k using 2 with i
  have := (e (fun σ => a i (σ + α i)) ⟨fun σ l => by_contra fun ne => l.not_ge (by simpa using h.short ne), _,
    .of_dist_le' (K := K i) fun s t => by simpa [Real.dist_eq] using lip i (s + α i) (t + α i)⟩).flow vec (α i)
  simp only [zero_add, sub_add_cancel] at this
  rw [← this.unique vec (tends i), mul_left_comm, ← MeasureTheory.integral_const_mul (exp _), ← MeasureTheory.integral_add_right_eq_self _ (α i)]
  simp only [mul_add, neg_add, exp_add]
  congr 2 with σ; ring

end GaussianTensorProducts.Volume
