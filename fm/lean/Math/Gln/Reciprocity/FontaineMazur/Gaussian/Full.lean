import Gln.Reciprocity.FontaineMazur.Gaussian.ProfileDigitReading
import Gln.Reciprocity.FontaineMazur.Gaussian.DigitPointCongruences
import Gln.Reciprocity.FontaineMazur.WeilPairing.Fold

noncomputable section

open Filter Topology NumberField Discrete CatZeroCone EuclideanCone ModP DigitProfile FiltrationCone
  LatticeBox HeightUpperBound FontaineMazurTheory.Weil
open scoped NNReal RealInnerProductSpace

namespace FontaineMazurTheory.Gaussian

open MeasureTheory LocalFrame ResiduePoint

variable {F : Type} [Field F] [NumberField F] {X : FiltrationCone F} {D E : ℝ → ℝ} {a b : ℝ → ℝ → ℝ}
  {V : Vec} {n s t c : ℝ} {p : ℕ} {κ : Type} [Fintype κ]

variable (X κ) in
abbrev intFrame (P : ResiduePoint (𝓞 F)) : LocalFrame X (κ → ℤ) κ κ :=
  ⟨.intCoordinates F κ, P, Pi.basisFun ℤ κ⟩

theorem full_ofCount {θ : ℝ → ℕ} (hθ : Measurable θ) {w n : ℕ} (hp : p.Prime) (ht : 0 < t)
    (support : ∀ μ, θ μ ≠ 0 → t < μ ∧ μ ≤ p ^ w * t)
    (fold : ∀ μ, ∑ i : Fin w, θ (p ^ (i : ℕ) * μ) ≤ n) {V : SampleSpace → κ → ℤ}
    (hV : UniformMod (Pi.basisFun ℤ κ) (p ^ n) V) : Full X (ofCount θ hθ) V := by
  classical
  obtain ⟨P, rfl⟩ := exists_p_eq F hp
  let φ : Frobenius κ P.p := ⟨1, P.prime.out.one_lt⟩
  have one : (1 : ℝ) < P.p := φ.one_lt_cast
  let pat (μ : ℝ) (i : Fin w) : ℕ := θ (P.p ^ (i : ℕ) * μ)
  have mp : Measurable pat := measurable_pi_iff.2 fun i => hθ.comp (measurable_id.const_mul _)
  obtain ⟨ι, hι⟩ : ∃ ι : Finset (Fin w → ℕ), ∀ f, f ∈ ι ↔ ∑ i, f i ≤ n :=
    ⟨(Finset.Iic n).biUnion (Finset.Nat.antidiagonalTuple w), by simp [Finset.Nat.mem_antidiagonalTuple]⟩
  let cl (μ : ℝ) : ι := ⟨pat μ, (hι _).2 (fold _)⟩
  let u : ℝ≥0 := t.toNNReal
  have hu : (u : ℝ) = t := Real.coe_toNNReal _ ht.le
  have u0 : u ≠ 0 := (Real.toNNReal_pos.2 ht).ne'
  let γ (f : ι) (_ : κ) : Profile :=
    u • (1 : Profile).indicator (pat ⁻¹' {f.1}) (mp (measurableSet_singleton _))
  have γ_apply (f k μ) : γ f k μ = if cl μ = f then u else 0 := by
    simp [γ, Set.indicator_apply, cl, Subtype.ext_iff]
  let K (f : ι) : Multiset ℕ := ∑ i : Fin w, .replicate (f.1 i) (i : ℕ) + .replicate (n - ∑ i, f.1 i) w
  have count (f) (i : Fin w) : (K f).count (i : ℕ) = f.1 i := by
    simp [K, Multiset.count_sum', Multiset.count_replicate, Fin.val_inj, i.2.ne']
  have full := tight_full (A := X) (Φ := intFrame X κ P) (s := u) (isFrobenius_intCoordinates P) ht
    (γ := γ) (K := K) (n := n) (fun f => by simp [K, (hι _).1 f.2])
    (fun f k μ lt => by rw [γ_apply f k]; split_ifs <;> simp [hu] <;> linarith)
    (fun f f' k μ ne h => by rw [γ_apply _ k] at h ⊢; grind)
    (by
      funext k
      refine Profile.ext fun μ => ?_
      rw [Finset.sum_apply, Profile.sum_apply]
      simp [γ_apply]) hV
  refine full.of_le_smul (c := u⁻¹) fun k => le_def.2 fun j μ => ?_
  rw [ofCount_apply]
  split_ifs with lt
  swap
  · exact zero_le
  obtain ⟨lo, hi⟩ := support μ (by omega)
  obtain ⟨i, mem⟩ : ∃ i, μ ∈ period P.p t i := ⟨_, (φ.mem_period_iff ht).2 ⟨lo, rfl⟩⟩
  have iw : i < w := (pow_lt_pow_iff_right₀ one).1 (lt_of_mul_lt_mul_right (mem.1.trans_le hi) ht.le)
  let f := cl (μ / P.p ^ i)
  have digits : (K f).count i = θ μ := by
    rw [count f ⟨i, iw⟩]
    simp only [f, cl, pat, mul_div_cancel₀ _ (φ.pow_pos i).ne']
  have term : φ.weightedDigits ht (K f) (γ f) k j μ = u := by
    rw [Frobenius.weightedDigits_apply_of_mem mem, digits, γ_apply f k]
    simp [lt, f]
  have le : φ.weightedDigits ht (K f) (γ f) ≤ ∑ g, φ.weightedDigits ht (K g) (γ g) :=
    Finset.single_le_sum (f := fun g => φ.weightedDigits ht (K g) (γ g)) (fun _ _ => zero_le)
      (Finset.mem_univ f)
  change 1 ≤ u⁻¹ * (∑ g, φ.weightedDigits ht (K g) (γ g)) k j μ
  grw [← le_def.1 (le k) j μ, term, inv_mul_cancel₀ u0]

theorem full_of_fold (hD : IsStep D) (nonneg : 0 ≤ D) (hp : p.Prime) (le : ∀ u, fold p D u ≤ n)
    {N : ℕ} (pos : 0 < N) {V : SampleSpace → κ → ℤ}
    (hV : UniformMod (Pi.basisFun ℤ κ) (p ^ ⌊n * N⌋₊) V) : Full X (atDigits N (count D)) V := by
  obtain ⟨_, lo, hlo, hi, inside⟩ := (under_count hD).isCompactlySupported pos
  have one : (1 : ℝ) < p := mod_cast hp.one_lt
  obtain ⟨w, hw⟩ := pow_unbounded_of_one_lt (hi / lo) one
  rw [atDigits_count hD pos] at inside ⊢
  refine full_ofCount _ (w := w) hp hlo (fun μ ne => ?_) (fun μ => ?_) hV
  · have := (@inside 0 μ (by simp [ofCount_apply, ne])).2
    exact ⟨this.1, this.2.trans ((div_le_iff₀ hlo).1 hw.le)⟩
  have sign (i : ℕ) : 0 < (p : ℝ) ^ i * μ ↔ 0 < μ := mul_pos_iff_of_pos_left (by positivity)
  by_cases hμ : 0 < μ
  swap
  · simp [digits, sign, hμ]
  refine Nat.le_floor ?_
  grw [← le (Real.log μ), ← sum_le_fold hD.regular nonneg hp.two_le
    ((Finset.range w).map Nat.castEmbedding)]
  rw [Finset.sum_map, Finset.sum_range, Finset.sum_mul, Nat.cast_sum]
  gcongr with i
  rw [digits, if_pos ((sign _).2 hμ), Real.log_mul (by positivity) hμ.ne', Real.log_pow, add_comm]
  exact Nat.floor_le (mul_nonneg (nonneg _) N.cast_nonneg)

theorem isFull_of_fold (hD : IsStep D) (nonneg : 0 ≤ D) (hp : p.Prime) (le : ∀ u, fold p D u ≤ n)
    (hV : ∀ᶠ i in stages, UniformMod (Pi.basisFun ℤ _) (p ^ ⌊n * i.N⌋₊) (V i)) : IsFull X D V :=
  hV.mono fun i => full_of_fold hD nonneg hp le i.N_pos

theorem Under.tendsto_profileInner (ha : Under D a) (hb : Under E b) :
    Tendsto (fun i : Index => profileInner (fun _ : Fin i.m => atDigits i.N a) (fun _ => atDigits i.N b) /
      (i.m * i.N)) stages (𝓝 (mass (a * b))) :=
  ((ha.tendsto_logInner hb).comp tendsto_N).congr fun i => by
    simp [profileInner, mul_div_mul_left, i.m_pos.ne']

theorem Under.tendsto_profileMass (ha : Under D a) :
    Tendsto (fun i : Index => profileMass (fun _ : Fin i.m => atDigits i.N a) / (i.m * i.N)) stages
      (𝓝 (mass a)) :=
  (ha.tendsto_logMass.comp tendsto_N).congr fun i => by simp [profileMass, mul_div_mul_left, i.m_pos.ne']

theorem rep_of_tendsto {x : Index → X} {f : Index → ℝ} (le : ∀ i, ‖x i‖ ^ 2 ≤ f i)
    (lim : Tendsto (fun i => f i / (i.m * i.N)) stages (𝓝 c)) : Rep x (limit x) :=
  rep_limit ((lim.eventually_le_const (lt_add_one c)).mono fun i h =>
    (le i).trans ((div_le_iff₀' (by simp [i.m_pos, i.N_pos])).1 h))

variable (X V) in
theorem Under.rep (ha : Under D a) : Rep (fun i => digit X (atDigits i.N a) (V i)) (zeta X V a) :=
  rep_of_tendsto (fun i => (Real.le_sqrt (EuclideanCone.norm_nonneg _) (profileInner_nonneg ..)).1
    (X.norm_digitPoint_le fun _ => ha.isCompactlySupported i.N_pos)) (ha.tendsto_profileInner ha)

theorem IsFull.full (h : IsFull X D V) (ha : Under D a) : ∀ᶠ i in stages, Full X (atDigits i.N a) (V i) :=
  ha.exists_le_smul.elim fun _ le => h.mono fun i h => h.of_le_smul fun _ => le _ i.N_pos

theorem Under.zeta_smul (ha : Under D a) (c : ℝ≥0) : zeta X V ((c : ℝ) • a) = c • zeta X V a :=
  ((ha.smul c.coe_nonneg).rep X V).unique ((ha.rep X V).smul c) (.of_forall fun i => by
    rw [ha.atDigits_smul c i.N_pos]
    exact X.digitPoint_smul (a := fun _ => atDigits i.N a) c)

@[simp] theorem zeta_zero : zeta X V 0 = 0 := by
  simpa [EuclideanCone.zero_smul] using (Under.zero .zero).zeta_smul (X := X) (V := V) 0

theorem IsFull.zeta_add (h : IsFull X D V) (ha : Under D a) (hb : Under D b) :
    zeta X V (a + b) = zeta X V a ∔ zeta X V b :=
  ((ha.add hb).rep X V).unique ((ha.rep X V).coneAdd (hb.rep X V)) <|
    (h.full (ha.add hb)).mono fun i h => by
      rw [ha.atDigits_add hb i.N_pos] at h ⊢
      exact HasFullNorm.digitPoint_add (a := fun _ => atDigits i.N a) (b := fun _ => atDigits i.N b) h

theorem IsFull.inner_zeta (h : IsFull X D V) (ha : Under D a) (hb : Under D b) :
    ⟪zeta X V a, zeta X V b⟫ = mass (a * b) :=
  tendsto_nhds_unique_of_eventuallyEq ((ha.rep X V).tendsto_inner (hb.rep X V))
    (ha.tendsto_profileInner hb) <| (h.full (ha.add hb)).mono fun i h => by
      rw [ha.atDigits_add hb i.N_pos] at h
      exact congrArg (· / _)
        (HasFullNorm.inner_digitPoint (a := fun _ => atDigits i.N a) (b := fun _ => atDigits i.N b) h)

theorem dist_digit_sq_le {α β θ : DigitProfile} {V : SampleSpace → κ → ℤ} (full : Full X θ V)
    (hθ : θ.IsCompactlySupported) {C C' : ℝ≥0} (hα : α ≤ C • θ) (hβ : β ≤ C' • θ)
    (le : ∀ j μ, ((α j μ : ℝ) - β j μ) ^ 2 ≤ c * θ j μ) :
    dist (digit X α V) (digit X β V) ^ 2 ≤ c * profileMass fun _ : κ => θ := by
  have both : X.HasFullNorm ((fun _ => α) + fun _ => β) fun o k => (V o k : 𝓞 F) :=
    full.of_le_smul (c := C + C') fun _ => add_smul C C' θ ▸ add_le_add hα hβ
  have iα := ((hθ.smul C).of_le hα).integrable_mul
  have iβ := ((hθ.smul C').of_le hβ).integrable_mul
  have key : logInner α α + logInner β β ≤ c * logMass θ + 2 * logInner α β := by
    simp only [logInner, logMass, ← integral_const_mul]
    rw [← integral_add (iα α) (iβ β), ← integral_add (hθ.integrable.const_mul c) ((iα β).const_mul 2)]
    exact integral_mono ((iα α).add (iβ β)) ((hθ.integrable.const_mul c).add ((iα β).const_mul 2))
      fun x => by dsimp only; linarith [le x.1 x.2]
  rw [dist_sq_eq, both.inner_digitPoint, (full.of_le_smul fun _ => hα).norm_sq_eq,
    (full.of_le_smul fun _ => hβ).norm_sq_eq]
  simp only [profileInner, profileMass, Finset.sum_const, nsmul_eq_mul]
  linear_combination ((Finset.univ : Finset κ).card : ℝ) * key

theorem IsFull.dist_zeta_sq_le (h : IsFull X D V) (ha : Under D a) (hb : Under D b)
    (le : ∀ j > 0, ∀ u, |a j u - b j u| ≤ c) :
    dist (zeta X V a) (zeta X V b) ^ 2 ≤ c ^ 2 * mass (count D) := by
  have hD := under_count ha.isStep
  obtain ⟨C, hC⟩ := ha.exists_le_smul
  obtain ⟨C', hC'⟩ := hb.exists_le_smul
  refine le_of_tendsto_of_tendsto (((ha.rep X V).tendsto_dist (hb.rep X V)).pow 2)
    (hD.tendsto_profileMass.const_mul _) (h.mono fun i h => ?_)
  have pos := i.N_pos
  simp only [div_pow, i.unit_sq, ← mul_div_assoc]
  gcongr
  refine dist_digit_sq_le h (hD.isCompactlySupported pos) (hC _ pos) (hC' _ pos) fun j μ => ?_
  have hj : (0 : ℝ) < (j + 1) / i.N := by positivity
  rw [ha.atDigits_apply pos, hb.atDigits_apply pos, hD.atDigits_apply pos, count]
  split_ifs with _ under
  · grw [← sq_abs, le _ hj, mul_one]
  · simp [ha.eq_zero hj (not_le.1 under), hb.eq_zero hj (not_le.1 under)]
  · simp

theorem IsFull.rep_stair (h : IsFull X (n • block s t) V) (c : ℝ≥0) :
    Rep (fun i => (i.N : ℝ≥0)⁻¹ • X.digitPoint (stair (Fin i.m) c (Real.exp s) (Real.exp t) ⌊n * i.N⌋₊)
      fun o k => (V i o k : 𝓞 F)) (c • zeta X V (stairs n s t)) := by
  let β (N : ℕ) := (N : ℝ≥0)⁻¹ • stair Unit 1 (Real.exp s) (Real.exp t) ⌊n * N⌋₊ ()
  suffices Rep (fun i => digit X (β i.N) (V i)) (zeta X V (stairs n s t)) by
    refine (this.smul c).congr (.of_forall fun i => ?_)
    rw [← X.digitPoint_smul, ← X.digitPoint_smul]
    congr 1 with k j μ
    simp [β, stair_apply, mul_left_comm]
  have ha := under_stairs n s t
  have hD := under_count ha.isStep
  obtain ⟨C, hC⟩ := ha.exists_le_smul
  have small := (((tendsto_inv_atTop_nhds_zero_nat (𝕜 := ℝ)).comp tendsto_N).pow 2).mul
    hD.tendsto_profileMass
  rw [zero_pow two_ne_zero, zero_mul] at small
  refine (ha.rep X V).of_dist (h.mono fun i h => ?_) small
  have pos := i.N_pos
  have hN : (0 : ℝ) < i.N := by positivity
  have key (j μ) : (β i.N j μ : ℝ) ≤ n * atDigits i.N (count (n • block s t)) j μ ∧
      ((atDigits i.N (stairs n s t) j μ : ℝ) - β i.N j μ) ^ 2 ≤
        (i.N : ℝ)⁻¹ ^ 2 * atDigits i.N (count (n • block s t)) j μ := by
    have hj : (0 : ℝ) < (j + 1) / i.N := by positivity
    rw [ha.atDigits_apply pos, hD.atDigits_apply pos]
    by_cases hμ : 0 < μ
    swap
    · simp [β, stair_apply, hμ, mt (Real.exp_pos s).trans hμ]
    obtain ⟨u, rfl⟩ : ∃ u, Real.exp u = μ := ⟨_, Real.exp_log hμ⟩
    by_cases hu : s < u ∧ u ≤ t
    swap
    · simp [β, stair_apply, hu, stairs, count, block_apply, hj.not_ge]
    have value : (β i.N j (Real.exp u) : ℝ) = (⌊n * i.N⌋₊ - j : ℕ) / i.N := by
      simp [β, stair_apply, hu, -Nat.cast_tsub, inv_mul_eq_div]
    simp only [value, hμ, if_true, Real.log_exp, stairs, count, Pi.smul_apply, block_apply, hu,
      and_self, smul_eq_mul, mul_one]
    split_ifs with le
    · have lo := Nat.floor_le (mul_pos (hj.trans_le le) hN).le
      have hi := Nat.lt_floor_add_one (n * i.N)
      rw [Nat.cast_sub ((lt_floor_iff_div_le pos).2 le).le, max_eq_left (sub_nonneg.2 le)]
      constructor <;> field_simp <;> nlinarith [j.cast_nonneg (α := ℝ)]
    · simp [Nat.sub_eq_zero_of_le (not_lt.1 (mt (lt_floor_iff_div_le pos).1 le)), (not_le.1 le).le]
  refine (dist_digit_sq_le h (hD.isCompactlySupported pos) (hC _ pos) (C' := n.toNNReal)
    (le_def.2 fun j μ => ?_) fun j μ => (key j μ).2).trans_eq ?_
  · exact NNReal.coe_le_coe.1 ((key j μ).1.trans
      (mul_le_mul_of_nonneg_right n.le_coe_toNNReal (NNReal.coe_nonneg _)))
  · have := i.m_pos
    simp only [Function.comp_apply]
    field_simp

end FontaineMazurTheory.Gaussian
