import Gln.GaussianModel.Foundations.SlidingFunctions.Packets.Means

noncomputable section
namespace GaussianFoundations.SlidingFunctions.Packets
open GaussianFoundations.Motives Systems Filter Topology MeasureTheory Set
open Integers (PrimePlace placesOver window HoldsForMostPlaces)
open scoped ENNReal
variable {Z : Flow} {l : Filter ℝ} {t φ ψ χ : Z → ℂ} {H : Subgroup Z}

variable (Z) in
def periodic : Submodule ℂ (Z → ℂ) where
  carrier := {φ | φ ∈ bounded Z ∧ FiniteDimensional ℂ (translates ⊤ φ)}
  zero_mem' := ⟨zero_mem _, Submodule.finiteDimensional_of_le (S₂ := ⊥) (translates_le.2 fun _ _ => rfl)⟩
  add_mem' := fun {φ ψ} ⟨a, _⟩ ⟨b, _⟩ => ⟨add_mem a b, Submodule.finiteDimensional_of_le (S₂ := translates ⊤ φ ⊔ translates ⊤ ψ)
    (translates_le.2 fun _ m => Submodule.add_mem_sup (translate_mem φ m) (translate_mem ψ m))⟩
  smul_mem' := fun c φ ⟨a, _⟩ => ⟨Submodule.smul_mem _ c a, Submodule.finiteDimensional_of_le (S₂ := translates ⊤ φ)
    (translates_le.2 fun _ m => Submodule.smul_mem _ c (translate_mem φ m))⟩

theorem translates_le_periodic (h : φ ∈ periodic Z) : translates H φ ≤ periodic Z := fun _ m =>
  have := h.2
  ⟨translates_le_bounded h.1 m, Submodule.finiteDimensional_of_le (translates_le_of_mem (translates_mono le_top m))⟩

theorem IsUnitary.periodic [Characters Z] [H.FiniteIndex] (h : IsUnitary H χ) (o : IsOpen (H : Set Z)) : χ ∈ periodic Z := by
  refine ⟨?_, (Characters.finrank_translates h.isIrr.isChar le_top (relIndex_ne_zero H ⊤)).1⟩
  obtain ⟨n, π, -, rfl⟩ := h
  refine ⟨continuous_iff_continuousAt.2 fun z => ?_, n, fun z => ?_⟩ <;> by_cases m : z ∈ H
  · exact (o.isOpenEmbedding_subtypeVal.continuousAt_iff (x := ⟨z, m⟩)).1
      (π.continuous.subtype_val.matrix_trace.congr fun g => (char_coe (fun g => (π g).1) g).symm).continuousAt
  · exact EventuallyEq.continuousAt (y := 0) (mem_of_superset ((H.isClosed_of_isOpen o).compl_mem_nhds m) fun _ => char_of_notMem _)
  · rw [char_of_mem _ m]
    exact (norm_sum_le_of_le _ fun i _ => entry_norm_bound_of_unitary (π ⟨z, m⟩).2 i i).trans (by simp)
  · simp [char_of_notMem _ m]

theorem exists_lim (h : φ ∈ periodic Z) (u : Ultrafilter ℝ) : ∃ ψ, Lim u φ ψ := by
  obtain ⟨n, ρ, M, C, compact, mem, eq⟩ := exists_bounded_rep h.1 h.2
  obtain ⟨A, -, lim⟩ := compact.ultrafilter_le_nhds' (u.map fun ξ => ρ (Z.real ξ)) (Ultrafilter.mem_map.2 (Ultrafilter.mem_coe.1 (univ_mem' fun ξ => mem (Z.real ξ))))
  refine ⟨fun z => (M * (ρ z * A)).trace, lim_iff.2 fun ε pos => ?_⟩
  refine (Tendsto.eventually lim (compact.eventually_forall_of_forall_eventually (P := fun B X => ‖(M * (X * B)).trace - (M * (X * A)).trace‖ < ε)
    fun X _ => ContinuousAt.eventually_lt (by fun_prop) continuousAt_const (by simpa))).mono fun ξ h z => by simpa [eq] using h _ (mem z)

theorem Lim.symm (h : Lim l φ ψ) : Lim (l.map (-·)) ψ φ := lim_iff.2 fun ε pos => eventually_map.2 <|
  (lim_iff.1 h ε pos).mono fun ξ h z => by simpa [Z.real_neg, norm_sub_rev] using h (z * Z.real (-ξ))

theorem Lim.mem (h : Lim l φ ψ) (p : φ ∈ periodic Z) {V : Submodule ℂ (Z → ℂ)} [l.NeBot] (m : ∀ ξ, (fun z => φ (z * Z.real ξ)) ∈ V) :
    ψ ∈ translates ⊤ φ ⊓ V :=
  have := p.2
  (translates ⊤ φ ⊓ V).closed_of_finiteDimensional.mem_of_tendsto (tendsto_pi_nhds.2 h.tendsto_at) (.of_forall fun ξ => ⟨translate_mem φ trivial, m ξ⟩)

theorem Lim.periodic (h : Lim l φ ψ) (p : φ ∈ periodic Z) [l.NeBot] : ψ ∈ periodic Z := translates_le_periodic p (h.mem p (V := ⊤) fun _ => trivial).1

theorem Lim.integral_positionSlab_norm_sq_mem (h : Lim l φ ψ) (p : φ ∈ Packets.periodic Z) [l.NeBot] {S len} (closed : IsClosed S) (m : ∀ a, ∫ z in positionSlab Z a len, ‖φ z‖ ^ 2 ∈ S) (a) :
    ∫ z in positionSlab Z a len, ‖ψ z‖ ^ 2 ∈ S := by
  obtain ⟨c, C, le⟩ := p.1
  choose ξ near using fun n : ℕ => (lim_iff.1 h (1 / (n + 1)) (by positivity)).exists
  have lim (z) := tendsto_sub_nhds_zero_iff.1 (squeeze_zero_norm (fun n => (near n z).le) tendsto_one_div_add_atTop_nhds_zero_nat)
  refine closed.mem_of_tendsto (tendsto_integral_filter_of_norm_le_const (F := fun n z => ‖φ (z * Z.real (ξ n))‖ ^ 2)
    (.of_forall fun _ => Continuous.aestronglyMeasurable (by fun_prop)) ⟨C ^ 2, .of_forall fun _ => .of_forall fun _ => ?_⟩
    (.of_forall fun z => (lim z).norm.pow 2)) (.of_forall fun ξ => (integral_positionSlab_mul_right (‖φ ·‖ ^ 2) ..).symm ▸ m _)
  simpa using pow_le_pow_left₀ (norm_nonneg _) (le _) 2

variable {L : Lin} [World L] [Sheaves L] [Places L] {D : PrimeDivisors L Nat.Primes} (T : Tower D Z)

theorem unramified (h : φ ∈ periodic Z) : ∀ᶠ p in cofinite, T.inertia p ≤ kernel φ :=
  have ⟨_, ρ, _, _, _, _, eq⟩ := exists_bounded_rep h.1 h.2
  (T.eventually_good ρ).mono fun _ h u m z => by simp [eq, h u m]

theorem exists_approach (z : Z) : ∃ f ≤ cofiniteFrobeniusFilter T, f.NeBot ∧ Tendsto T.galois f (𝓝 (T.galois z)) ∧ ∀ φ ∈ periodic Z, Tendsto φ f (𝓝 (φ z)) := by
  obtain ⟨u, le⟩ := Ultrafilter.exists_le (atTop : Filter ℝ)
  let b := u.bind fun a => u.map (· - a)
  have ev {Q : ℝ → Prop} : (∀ᶠ ξ in b, Q ξ) ↔ ∀ᶠ a in u, ∀ᶠ ξ in u, Q (ξ - a) := .rfl
  have top : ↑b ≤ (atTop : Filter ℝ) := fun _ m => ev.2 (.of_forall fun a => le (tendsto_atTop_add_const_right _ (-a) tendsto_id m))
  refine ⟨cofiniteFrobeniusFilter T ⊓ map (fun x => x.2 * Z.real x.1) (b ×ˢ 𝓝 z), inf_le_left, inf_neBot_iff.2 fun S m W k => by_contra fun no => ?_,
    tendsto_inf_right (tendsto_map' ?_), fun φ h => tendsto_inf_right (tendsto_map' ?_)⟩
  · obtain ⟨B, i, V, near, sub⟩ := mem_prod_iff.1 k
    have := (Mean.one (T := T) top).le_re (c := 2) near m <| mem_of_superset i fun ξ i y m j => (no ⟨y, m, by simpa using @sub (ξ, _) ⟨i, j⟩⟩).elim
    norm_num at this
  · simpa [Function.comp_def] using ((map_continuous T.galois).tendsto z).comp (tendsto_snd (f := (b : Filter ℝ)))
  obtain ⟨ψ, lim⟩ := exists_lim h u
  refine ((h.1.1.tendsto z).comp tendsto_snd).congr_dist (tendsto_of_norm 2 fun ε pos => ?_)
  have near := lim_iff.1 lim ε pos
  have : ∀ᶠ ξ in b, ∀ y, dist (φ y) (φ (y * Z.real ξ)) ≤ 2 * ε := ev.2 <| near.mono fun a h => near.mono fun ξ k y => by
    have := (dist_triangle_right ..).trans (add_le_add ((dist_eq_norm ..).trans_le (h (y * Z.real (-a))).le) ((dist_eq_norm ..).trans_le (k _).le))
    simpa [mul_assoc, ← Z.real_add, neg_add_eq_sub, two_mul] using this
  exact (this.prod_inl _).mono fun x h => by simpa using h x.2

def err (t : Z → ℂ) (B ξ : ℝ) : ℝ≥0∞ := ∫⁻ ω, .ofReal (‖t (T.θ ω)‖ ^ 2) ∂window D (2 * B) (ξ + -B)

def TendsToZeroInMeanSquare (l : Filter ℝ) (t : Z → ℂ) : Prop := ∀ B > 0, Tendsto (err T t B) l (𝓝 0)

variable {T}

theorem window_mono {a b a' b' : ℝ} (h : a' ≤ a) (k : a + b ≤ a' + b') : window D b a ≤ window D b' a' := by
  rw [Means.window_eq, Means.window_eq]
  exact Measure.restrict_mono (fun _ m => by exact Ico_subset_Ico h k m) le_rfl

theorem err_mono {B B' ξ ξ' : ℝ} (h : B + |ξ - ξ'| ≤ B') : err T t B ξ ≤ err T t B' ξ' :=
  lintegral_mono' (window_mono (by linarith [neg_abs_le (ξ - ξ')]) (by linarith [le_abs_self (ξ - ξ')])) le_rfl

theorem Bdd.tendsto_err (h : Bdd T t) (le : l ≤ atTop) {B} :
    Tendsto (err T t B) l (𝓝 0) ↔ Tendsto (fun ξ => ∫ ω, ‖t (T.θ ω)‖ ^ 2 ∂window D (2 * B) (ξ + -B)) l (𝓝 0) := by
  rw [← tendsto_congr' (f₁ := fun ξ => .ofReal (∫ ω, ‖t (T.θ ω)‖ ^ 2 ∂window D (2 * B) (ξ + -B))) (le _)]
  · exact ⟨fun h => ((ENNReal.tendsto_toReal (by simp)).comp h).congr fun _ => ENNReal.toReal_ofReal (by positivity),
      fun h => by simpa using ENNReal.tendsto_ofReal h⟩
  filter_upwards [(h.op h fun x _ => (‖x‖ ^ 2 : ℝ)).integrable continuous_one (-B) (2 * B)] with ξ i
  simp only [Pi.one_apply, mul_one] at i
  exact ofReal_integral_eq_lintegral_ofReal i.re (.of_forall fun _ => sq_nonneg _)

theorem TendsToZeroInMeanSquare.lim {u : Ultrafilter ℝ} (h : TendsToZeroInMeanSquare T u (t - φ)) (mean : Mean T u t ψ) (p : φ ∈ periodic Z) (q : ψ ∈ periodic Z) : Lim u φ ψ := by
  obtain ⟨χ, lim⟩ := exists_lim p u
  have r := sub_mem q (lim.periodic p)
  have k := mean.sub ((Mean.one mean.le).mul p.1 lim (lim.periodic p).1.1)
  rw [one_mul, one_mul] at k
  obtain ⟨f, back⟩ := exists_lim r (u.map (-·))
  convert lim
  refine funext fun z => by_contra fun no => ?_
  have := ge_of_tendsto' (b := 0) (k.defect (back.periodic r).1 (by simpa [-Filter.map_neg, Function.comp_def] using back.symm)
    ((k.bdd.tendsto_err k.le).1 (h (|Z.pos z| + 1) (by positivity)))) fun _ => by positivity
  exact (sub_nonneg.1 this).not_gt (positionSlab_pos z (fun _ => sq_nonneg _) (by simpa [sub_eq_zero]) (r.1.1.norm.fun_pow 2))

theorem TendsToZeroInMeanSquare.eq_zero (h : TendsToZeroInMeanSquare T l φ) (p : φ ∈ periodic Z) (le : l ≤ atTop) [l.NeBot] : φ = 0 := by
  obtain ⟨u, sub⟩ := Ultrafilter.exists_le l
  have := TendsToZeroInMeanSquare.lim (T := T) (t := 0) (fun B b => by simpa using (h B b).mono_left sub) (by simpa using (Mean.one (sub.trans le)).smul 0) (neg_mem p) (zero_mem _)
  exact neg_eq_zero.1 (this.symm.mem (zero_mem _) (V := ⊥) fun _ => rfl).2

variable (T) in
theorem le_err (p : φ ∈ periodic Z) (ne : φ ≠ 0) : ∀ᶠ n : ℕ in atTop, ∀ᶠ ξ in atTop, 4 * (n : ℝ≥0∞)⁻¹ < err T φ n ξ := by
  by_contra! no
  choose n large ξ late le using fun i : ℕ => (frequently_atTop.1 no i).imp fun _ => And.imp_right (frequently_atTop.1 · (i : ℝ))
  have top := tendsto_atTop_mono large tendsto_id
  refine ne (TendsToZeroInMeanSquare.eq_zero (T := T) (l := map ξ atTop) (fun B _ => tendsto_map' ?_) p (tendsto_atTop_mono late tendsto_natCast_atTop_atTop))
  refine tendsto_nhds_bot_mono (f := fun i => 4 * (n i : ℝ≥0∞)⁻¹)
    (by simpa using ENNReal.Tendsto.const_mul (a := 4) (ENNReal.tendsto_inv_nat_nhds_zero.comp top) (by simp)) ?_
  exact ((tendsto_natCast_atTop_atTop.comp top).eventually_ge_atTop B).mono fun i h => (err_mono (by simpa using h)).trans (le i)

theorem exists_tendsToZeroInMeanSquare {P : Set (Z → ℂ)} (m : Measurable t) (fin : P.Finite) (per : P ⊆ periodic Z)
    (h : ∀ S : Set ℝ, (∃ᶠ ξ in atTop, ξ ∈ S) → ∃ l ≤ atTop, l.NeBot ∧ S ∈ l ∧ ∃ φ ∈ P, TendsToZeroInMeanSquare T l (t - φ)) : ∃ φ ∈ P, TendsToZeroInMeanSquare T atTop (t - φ) := by
  obtain ⟨l, top, _, -, φ, mem, fade⟩ := h univ (.of_forall mem_univ)
  refine ⟨φ, mem, fun B pos => ENNReal.tendsto_nhds_zero.2 fun ε e => ?_⟩
  obtain ⟨n, far, (long : B ≤ n), small⟩ := (((fin.sdiff (t := {φ})).eventually_all.2 fun ψ k => le_err T (sub_mem (per k.1) (per mem)) (sub_ne_zero.2 k.2)).and <|
    (tendsto_natCast_atTop_atTop.eventually_ge_atTop B).and (ENNReal.tendsto_inv_nat_nhds_zero.eventually_le_const e)).exists
  have inv : 0 < (n : ℝ≥0∞)⁻¹ := by simp
  have step : ∀ᶠ ξ in atTop, err T (t - φ) n ξ ≤ (n : ℝ≥0∞)⁻¹ → err T (t - φ) (n + 1) ξ ≤ (n : ℝ≥0∞)⁻¹ := by
    by_contra! no
    obtain ⟨l, top, _, bad, ψ, mem, fade⟩ := h {ξ | _} no
    obtain ⟨ξ, ⟨a, b⟩, c, far⟩ := (Eventually.and bad (((fade (n + 1) (by positivity)).eventually_le_const inv).and (top (fin.sdiff.eventually_all.2 far)))).exists
    refine (far ψ ⟨mem, by rintro rfl; exact b.not_ge c⟩).not_ge ?_
    calc _ ≤ 2 * (err T (t - ψ) n ξ + err T (t - φ) n ξ) := ?_
      _ ≤ 2 * ((n : ℝ≥0∞)⁻¹ + (n : ℝ≥0∞)⁻¹) := by gcongr; exact (err_mono (by simp)).trans c
      _ = _ := by ring
    rw [err, err, err, ← lintegral_add_left (by exact (((m.sub (per mem).1.1.measurable).comp T.measurable_θ).norm.pow_const 2).ennreal_ofReal),
      ← lintegral_const_mul' _ _ (by simp)]
    refine lintegral_mono fun ω => ?_
    rw [← ENNReal.ofReal_add (sq_nonneg _) (sq_nonneg _), ← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_mul zero_le_two]
    refine ENNReal.ofReal_le_ofReal ((pow_le_pow_left₀ (norm_nonneg _) ?_ 2).trans add_sq_le)
    simpa only [dist_eq_norm] using! dist_triangle_left (ψ (T.θ ω)) (φ (T.θ ω)) (t (T.θ ω))
  obtain ⟨a, start, step⟩ := (((fade n (pos.trans_le long)).eventually_le_const inv).and (top (eventually_forall_ge_atTop.2 step))).exists
  have all (i : ℕ) : ∀ ξ ∈ Icc a (a + i), err T (t - φ) n ξ ≤ (n : ℝ≥0∞)⁻¹ := by
    induction i with
    | zero => simpa only [Nat.cast_zero, add_zero, Icc_self, mem_singleton_iff, forall_eq]
    | succ i h => exact fun ξ m => (err_mono (by grind)).trans (step (max a (ξ - 1)) (le_max_left ..) (h _ (by grind)))
  filter_upwards [eventually_ge_atTop a] with ξ le
  exact (err_mono (by simpa)).trans ((all ⌈ξ - a⌉₊ ξ ⟨le, by linarith [Nat.le_ceil (ξ - a)]⟩).trans small)

theorem TendsToZeroInMeanSquare.most (h : TendsToZeroInMeanSquare T atTop t) (m : Measurable t) {ε : ℝ} (pos : 0 < ε) : HoldsForMostPlaces D fun ω => ‖t (T.θ ω)‖ ≤ ε := fun len => by
  have e : ENNReal.ofReal (ε ^ 2) ≠ 0 := by positivity
  have := ENNReal.Tendsto.div_const (h (|len| + 1) (by positivity)) (.inr e)
  rw [ENNReal.zero_div] at this
  refine tendsto_nhds_bot_mono' this fun ξ => .trans ?_ (meas_ge_le_lintegral_div ((m.comp T.measurable_θ).norm.pow_const 2).ennreal_ofReal.aemeasurable e (by simp))
  exact (window_mono (by linarith [abs_nonneg len]) (by linarith [le_abs_self len]) _).trans
    (measure_mono fun ω n => ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ pos.le (not_le.1 n).le 2))

end GaussianFoundations.SlidingFunctions.Packets
