import Gln.GaussianModel.RankTwo.Automorphic.Ideals.Basic
import Gln.GaussianModel.Foundations.Hecke.Equidistribution
import Gln.GaussianModel.Foundations.Ideles.Main

noncomputable section
namespace Automorphic
open NumberField Finset Filter Topology ComplexConjugate
variable {F : Type} [Field F] [NumberField F] {v : Place F} {ℓ ℓ' P P' : ℝ}

variable (F) in
def primeWindow (ℓ P : ℝ) : Finset (Place F) := {v ∈ primes F (Real.exp (P + ℓ)) | (pnorm v).Prime ∧ Real.log (pnorm v) ∈ Set.Ico P (P + ℓ)}

theorem mem_primeWindow : v ∈ primeWindow F ℓ P ↔ (pnorm v).Prime ∧ P ≤ Real.log (pnorm v) ∧ Real.log (pnorm v) < P + ℓ := by
  rw [primeWindow, mem_filter, mem_primes]; exact and_iff_right_of_imp fun h => Real.le_exp_of_log_le h.2.2.le

theorem weight_pos (v : Place F) : 0 < Real.log (pnorm v) / pnorm v := div_pos (Real.log_pos (mod_cast one_lt_pnorm v)) (pnorm_pos v)

theorem eventually_degOne {p : Place F → Prop} : (∀ᶠ v in degOne F, p v) ↔ ∀ᶠ v in cofinite, (pnorm v).Prime → p v := eventually_inf_principal

theorem degOne_le : degOne F ≤ cofinite := inf_le_left

theorem eventually_prime : ∀ᶠ v in degOne F, (pnorm v).Prime := eventually_degOne.2 (.of_forall fun _ => id)

theorem tendsto_pnorm : Tendsto (fun v : Place F => (pnorm v : ℝ)) cofinite atTop :=
  tendsto_atTop.2 fun X => (primes F X).eventually_cofinite_notMem.mono fun _ h => le_of_not_ge (mt mem_primes.2 h)

theorem eventually_primeWindow {p : Place F → Prop} (h : ∀ᶠ v in degOne F, p v) : ∀ᶠ P in atTop, ∀ ℓ, ∀ v ∈ primeWindow F ℓ P, p v := by
  filter_upwards [(eventually_cofinite.1 (eventually_degOne.1 h)).eventually_all.2 fun v _ => eventually_gt_atTop (Real.log (pnorm v))] with P k ℓ v m
  rw [mem_primeWindow] at m
  exact by_contra fun n => (k v fun i => n (i m.1)).not_ge m.2.1

section Linear
variable {E E' : Type} [AddCommGroup E] [Module ℝ E] [AddCommGroup E'] [Module ℝ E'] {g h : Place F → E}

theorem primeSum_eq (ℓ P) (g : Place F → E) : primeSum ℓ P g = ∑ v ∈ primeWindow F ℓ P, (Real.log (pnorm v) / pnorm v) • g v := rfl

theorem primeSum_congr (e : ∀ v ∈ primeWindow F ℓ P, g v = h v) : primeSum ℓ P g = primeSum ℓ P h := sum_congr rfl fun v m => by rw [e v m]

theorem primeSum_eventuallyEq (e : g =ᶠ[degOne F] h) (ℓ) : (primeSum ℓ · g) =ᶠ[atTop] (primeSum ℓ · h) :=
  (eventually_primeWindow e).mono fun _ k => primeSum_congr (k ℓ)

@[simp] theorem primeSum_zero : primeSum ℓ P (fun _ : Place F => (0 : E)) = 0 := by simp [primeSum_eq]

theorem primeSum_add : primeSum ℓ P (fun v => g v + h v) = primeSum ℓ P g + primeSum ℓ P h := by simp [primeSum_eq, sum_add_distrib]

theorem primeSum_neg : primeSum ℓ P (fun v => -g v) = -primeSum ℓ P g := by simp [primeSum_eq]

theorem primeSum_sub : primeSum ℓ P (fun v => g v - h v) = primeSum ℓ P g - primeSum ℓ P h := by simp [primeSum_eq, smul_sub]

theorem primeSum_sum {ι : Type} (s : Finset ι) (g : ι → Place F → E) : primeSum ℓ P (fun v => ∑ i ∈ s, g i v) = ∑ i ∈ s, primeSum ℓ P (g i) := by
  simp only [primeSum_eq, smul_sum]; exact sum_comm

theorem primeSum_map (L : E →ₗ[ℝ] E') : primeSum ℓ P (fun v => L (g v)) = L (primeSum ℓ P g) := by simp [primeSum_eq]

theorem primeSum_const (x : E) : primeSum ℓ P (fun _ : Place F => x) = primeSum ℓ P (fun _ : Place F => (1 : ℝ)) • x := by simp [primeSum_eq, sum_smul]

theorem primeSum_split (h : 0 ≤ ℓ) (h' : 0 ≤ ℓ') : primeSum (ℓ + ℓ') P g = primeSum ℓ P g + primeSum ℓ' (P + ℓ) g := by
  rw [primeSum_eq, ← sum_filter_add_sum_filter_not _ fun v => Real.log (pnorm v) < P + ℓ, primeSum_eq, primeSum_eq]
  congr 2 <;> ext v <;> simp only [mem_filter, mem_primeWindow] <;> grind

theorem primeSum_range (h : 0 ≤ ℓ) (n : ℕ) : primeSum (n * ℓ) P g = ∑ i ∈ range n, primeSum ℓ (P + i * ℓ) g := by
  induction n with
  | zero => simp [primeSum]
  | succ n ih => rw [sum_range_succ, ← ih, ← primeSum_split (by positivity) h, Nat.cast_succ, add_one_mul]

end Linear

theorem primeSum_const_mul {A : Type} [Ring A] [Algebra ℝ A] (c : A) (g : Place F → A) : primeSum ℓ P (fun v => c * g v) = c * primeSum ℓ P g :=
  primeSum_map (.mulLeft ℝ c)

theorem primeSum_mul_const {A : Type} [Ring A] [Algebra ℝ A] (c : A) (g : Place F → A) : primeSum ℓ P (fun v => g v * c) = primeSum ℓ P g * c :=
  primeSum_map (.mulRight ℝ c)

theorem primeSum_ofReal (g : Place F → ℝ) : primeSum ℓ P (fun v => (g v : ℂ)) = (primeSum ℓ P g : ℝ) := primeSum_map Complex.ofRealCLM.1

theorem primeSum_re (g : Place F → ℂ) : primeSum ℓ P (fun v => (g v).re) = (primeSum ℓ P g).re := primeSum_map Complex.reLm

theorem primeSum_conj (g : Place F → ℂ) : primeSum ℓ P (fun v => conj (g v)) = conj (primeSum ℓ P g) := primeSum_map Complex.conjAe.toLinearMap

section Order
variable {g h : Place F → ℝ}

theorem primeSum_le (le : ∀ v ∈ primeWindow F ℓ P, g v ≤ h v) : primeSum ℓ P g ≤ primeSum ℓ P h :=
  sum_le_sum fun v m => mul_le_mul_of_nonneg_left (le v m) (weight_pos v).le

@[gcongr] theorem primeSum_mono (le : ∀ v, g v ≤ h v) : primeSum ℓ P g ≤ primeSum ℓ P h := primeSum_le fun v _ => le v

theorem primeSum_eventuallyLE (le : ∀ᶠ v in degOne F, g v ≤ h v) (ℓ) : ∀ᶠ P in atTop, primeSum ℓ P g ≤ primeSum ℓ P h :=
  (eventually_primeWindow le).mono fun _ k => primeSum_le (k ℓ)

theorem primeSum_nonneg (le : ∀ v, 0 ≤ g v) : 0 ≤ primeSum ℓ P g := primeSum_zero.ge.trans (primeSum_mono le)

theorem primeSum_subset (le : ∀ v, 0 ≤ g v) (l : P' ≤ P) (u : P + ℓ ≤ P' + ℓ') : primeSum ℓ P g ≤ primeSum ℓ' P' g := by
  rw [primeSum_eq, primeSum_eq]
  exact sum_le_sum_of_subset_of_nonneg (fun v => by simp only [mem_primeWindow]; grind) fun v _ _ => mul_nonneg (weight_pos v).le (le v)

theorem norm_primeSum_le {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] (g : Place F → E) : ‖primeSum ℓ P g‖ ≤ primeSum ℓ P (‖g ·‖) :=
  norm_sum_le_of_le _ fun v _ => (norm_smul_of_nonneg (weight_pos v).le _).le

theorem primeSum_mul_sq_le (g h : Place F → ℝ) : primeSum ℓ P (fun v => g v * h v) ^ 2 ≤ primeSum ℓ P (g · ^ 2) * primeSum ℓ P (h · ^ 2) :=
  sum_sq_le_sum_mul_sum_of_sq_le_mul _ (fun v _ => mul_nonneg (weight_pos v).le (sq_nonneg _)) (fun v _ => mul_nonneg (weight_pos v).le (sq_nonneg _))
    fun v _ => le_of_eq (by simp only [smul_eq_mul]; ring)

theorem norm_primeSum_mul_le {𝕜 : Type} [RCLike 𝕜] (g h : Place F → 𝕜) :
    ‖primeSum ℓ P fun v => g v * h v‖ ≤ √(primeSum ℓ P (‖g ·‖ ^ 2)) * √(primeSum ℓ P (‖h ·‖ ^ 2)) := by
  grw [norm_primeSum_le, ← Real.sqrt_mul (primeSum_nonneg fun _ => sq_nonneg _)]
  simpa only [norm_mul] using Real.le_sqrt_of_sq_le (primeSum_mul_sq_le (‖g ·‖) (‖h ·‖))

theorem norm_primeSum_mul_conj_le (g h : Place F → ℂ) :
    ‖primeSum ℓ P fun v => g v * conj (h v)‖ ≤ √(primeSum ℓ P (‖g ·‖ ^ 2)) * √(primeSum ℓ P (‖h ·‖ ^ 2)) := by
  simpa using norm_primeSum_mul_le g (conj <| h ·)

end Order

theorem MeanSquare.congr {t t' : Place F → ℂ} {m : ℝ} (h : MeanSquare t m) (e : ∀ᶠ v in degOne F, ‖t v‖ = ‖t' v‖) : MeanSquare t' m :=
  fun ℓ l => (h ℓ l).congr' (primeSum_eventuallyEq (e.mono fun _ k => congrArg (· ^ 2) k) ℓ)

variable (F)

open GaussianFoundations Ideles in
theorem primeSum_one : primeSum ℓ P (fun _ : Place F => (1 : ℝ)) = primeMass {v : DegOne F | Real.log (pnorm v.1) ∈ Set.Ico P (P + ℓ)} := by
  rw [primeMass, ← finsum_mem_image (f := fun v : Place F => Real.log (pnorm v) / pnorm v) Subtype.val_injective.injOn, primeSum_eq, ← finsum_mem_coe_finset]
  exact finsum_mem_congr (by ext; simp [mem_primeWindow]; tauto) (by simp)

open GaussianFoundations Ideles in
theorem primeMass_mono {s t : Set ℝ} (h : s ⊆ t) (b : BddAbove t) :
    primeMass {v : DegOne F | Real.log (pnorm v.1) ∈ s} ≤ primeMass {v : DegOne F | Real.log (pnorm v.1) ∈ t} := by
  obtain ⟨y, b⟩ := b
  have f : {v : DegOne F | Real.log (pnorm v.1) ∈ t}.Finite := (finite_log_le F y).subset fun _ m => b m
  have g : {v : DegOne F | Real.log (pnorm v.1) ∈ s}.Finite := f.subset fun _ m => h m
  rw [primeMass, primeMass, finsum_mem_eq_finite_toFinset_sum _ f, finsum_mem_eq_finite_toFinset_sum _ g]
  exact sum_le_sum_of_subset_of_nonneg (Set.Finite.toFinset_subset_toFinset.2 fun _ m => h m) fun v _ _ => (weight_pos v.1).le

theorem tendsto_primeSum_one (h : 0 ≤ ℓ) : Tendsto (fun P => primeSum ℓ P fun _ : Place F => (1 : ℝ)) atTop (𝓝 ℓ) := by
  refine Metric.tendsto_nhds.2 fun ε p => ?_
  obtain ⟨δ, d, l⟩ := (((by fun_prop : Continuous fun δ : ℝ => δ * (ℓ + δ + 2)).tendsto' 0 0 (by simp)).eventually_lt_const p).exists_gt
  have m := (GaussianFoundations.HeckeCharacters₂.instPrimeFacts F).mertens δ d
  filter_upwards [m, (tendsto_atTop_add_const_right _ (-δ) tendsto_id).eventually m] with P a b
  have u := abs_le.1 (b (P + ℓ) (by dsimp; linarith))
  have v := primeMass_mono F (s := .Ico P (P + ℓ)) (t := .Ioc (P + -δ) (P + ℓ)) (by grind) bddAbove_Ioc
  rw [Real.dist_eq, abs_lt]
  refine ⟨?_, by rw [primeSum_one]; dsimp only [id] at u; nlinarith [u.2]⟩
  obtain k | k := le_total ℓ δ
  · nlinarith [primeSum_nonneg (F := F) (ℓ := ℓ) (P := P) fun _ => zero_le_one]
  have w := primeMass_mono F (s := .Ioc P (P + ℓ - δ)) (t := .Ico P (P + ℓ)) (by grind) bddAbove_Ico
  rw [primeSum_one]; nlinarith [(abs_le.1 (a (P + ℓ - δ) (by linarith))).1]

theorem primeSum_one_le : ∃ C > 0, ∀ ℓ ≥ 0, ∀ P, primeSum ℓ P (fun _ : Place F => (1 : ℝ)) ≤ C * (ℓ + 1) :=
  (GaussianFoundations.HeckeCharacters₂.chebyshev F).imp fun C ⟨p, b⟩ => ⟨p, fun ℓ l P => by
    grw [primeSum_one, primeMass_mono F Set.Ico_subset_Icc_self bddAbove_Icc, b _ _ (by simpa), add_sub_cancel_left]⟩

instance : (degOne F).NeBot := ⟨fun e => by
  obtain ⟨P, a, b⟩ := (((tendsto_primeSum_one F zero_le_one).eventually_ne one_ne_zero).and
    (primeSum_eventuallyEq (F := F) (g := fun _ => (1 : ℝ)) (h := fun _ => 0) (e ▸ eventually_bot) 1)).exists
  exact a (b.trans primeSum_zero)⟩

theorem le_card_moduli {ε : ℝ} (h : 0 < ε) : ∀ᶠ Q : ℝ in atTop, Q ^ (1 - ε) ≤ #(moduli F Q) := by
  have two := Real.log_pos one_lt_two
  filter_upwards [((tendsto_primeSum_one F two.le).comp Real.tendsto_log_atTop).eventually_const_le (half_lt_self two), eventually_ge_atTop 2,
    (isLittleO_log_rpow_atTop h).bound (c := Real.log 2 / 4) (by positivity)] with Q a l b
  have p : 0 < Q := by positivity
  have s : primeWindow F (Real.log 2) (Real.log Q) ⊆ moduli F Q := fun v m => by
    rw [mem_primeWindow, ← Real.log_mul p.ne' two_ne_zero, Real.log_le_log_iff p (pnorm_pos v), Real.log_lt_log_iff (pnorm_pos v) (by positivity)] at m
    exact mem_moduli.2 ⟨m.1, m.2.1, by linarith⟩
  rw [Real.norm_of_nonneg (Real.log_nonneg (by linarith)), Real.norm_of_nonneg (by positivity)] at b
  grw [Function.comp_apply, primeSum_eq, sum_le_card_nsmul _ _ (Real.log 2 / 2 * Q ^ ε / Q) fun v m => ?_, nsmul_eq_mul, s] at a
  · rw [Real.rpow_sub p, Real.rpow_one]; field_simp at a ⊢; linarith
  rw [smul_eq_mul, mul_one]; gcongr
  exacts [by linarith [(mem_primeWindow.1 m).2.2, Real.log_le_log two_pos l], (mem_moduli.1 (s m)).2.1]

variable {F}

theorem meanSquare_unit {t : Place F → ℂ} (h : ∀ᶠ v in degOne F, ‖t v‖ = 1) : MeanSquare t 1 :=
  MeanSquare.congr (t := 1) (fun ℓ l => by simpa using tendsto_primeSum_one F l.le) (h.mono fun _ e => by simp [e])

variable {E H : Type} [Field E] [NumberField E] [Algebra F E] [Field H] [NumberField H] [Algebra F H] [Algebra E H] {w : Place E}

@[simp] theorem below_asIdeal (w : Place E) : (below F w).asIdeal = w.asIdeal.under (𝓞 F) := rfl

@[simp] theorem below_below [IsScalarTower F E H] (w : Place H) : below F (below E w) = below F w := IsDedekindDomain.HeightOneSpectrum.ext (Ideal.under_under _)

@[simp] theorem below_self (v : Place F) : below F v = v := rfl

instance (w : Place E) : w.asIdeal.LiesOver (below F w).asIdeal := ⟨rfl⟩

variable (F) in
theorem pnorm_below_pow (w : Place E) : pnorm (below F w) ^ w.asIdeal.inertiaDeg (𝓞 F) = pnorm w := Ideal.absNorm_pow_inertiaDeg ..

variable (F) in
theorem pnorm_below (h : (pnorm w).Prime) : pnorm (below F w) = pnorm w := (h.pow_eq_iff.1 (pnorm_below_pow F w)).1

variable (F E) in
theorem tendsto_below_cofinite : Tendsto (below F : Place E → _) cofinite cofinite := .cofinite_of_finite_preimage_singleton fun v =>
  ((IsDedekindDomain.primesOver_finite v.asIdeal (𝓞 E)).preimage IsDedekindDomain.HeightOneSpectrum.asIdeal_injective.injOn).subset
    (by rintro w rfl; exact ⟨w.isPrime, ⟨rfl⟩⟩)

variable (F E) in
theorem tendsto_below : Tendsto (below F) (degOne E) (degOne F) :=
  (tendsto_below_cofinite F E).inf (tendsto_principal_principal.2 fun w (h : (pnorm w).Prime) => (congrArg Nat.Prime (pnorm_below F h)).mpr h)

open Classical in
variable (E) in
def above (v : Place F) : Finset (Place E) := {w ∈ primes E (pnorm v) | below F w = v ∧ pnorm w = pnorm v}

theorem mem_above : w ∈ above E v ↔ below F w = v ∧ pnorm w = pnorm v := by
  simp only [above, mem_filter, mem_primes]; exact and_iff_right_of_imp fun h => by rw [h.2]

variable {M : Type} [AddCommGroup M] [Module ℝ M]

variable (F) in
theorem primeSum_above (g : Place E → M) : primeSum ℓ P g = primeSum ℓ P fun v : Place F => ∑ w ∈ above E v, g w := by
  classical
  rw [primeSum_eq, primeSum_eq, ← sum_fiberwise_of_maps_to (g := below F) (t := primeWindow F ℓ P) fun w m => by
    rw [mem_primeWindow] at m ⊢; rwa [pnorm_below F m.1]]
  refine sum_congr rfl fun v m => ?_
  rw [smul_sum]
  refine sum_congr (Finset.ext fun w => ?_) fun w k => by rw [(mem_above.1 k).2]
  simp only [mem_filter, mem_above, mem_primeWindow] at m ⊢
  exact ⟨fun h => ⟨h.2, h.2 ▸ (pnorm_below F h.1.1).symm⟩, fun h => ⟨h.2 ▸ m, h.1⟩⟩

variable (E) in
theorem primeSum_below (g : Place F → M) : primeSum ℓ P (fun w : Place E => g (below F w)) = primeSum ℓ P fun v => #(above E v) • g v :=
  (primeSum_above F _).trans (primeSum_congr fun _ _ => sum_eq_card_nsmul fun _ m => congrArg g (mem_above.1 m).1)

variable (F E) in
theorem card_above [IsGalois F E] : ∀ᶠ v : Place F in cofinite, #(above E v) = 0 ∨ #(above E v) = Module.finrank F E := by
  let _ := FractionRing.liftAlgebra (𝓞 F) (FractionRing (𝓞 E))
  filter_upwards [((Ideal.finite_factors (differentIdeal_ne_bot (A := 𝓞 F) (B := 𝓞 E))).image (below F)).eventually_cofinite_notMem] with v n
  refine or_iff_not_imp_left.2 fun z => ?_
  obtain ⟨w, m⟩ := card_ne_zero.1 z
  obtain ⟨rfl, e⟩ := mem_above.1 m
  have := not_dvd_differentIdeal_iff.1 fun d => n ⟨w, d, rfl⟩
  have f : w.asIdeal.inertiaDeg (𝓞 F) = 1 := (Nat.pow_eq_self_iff (one_lt_pnorm _)).1 ((pnorm_below_pow F w).trans e)
  rw [← IsGalois.card_aut_eq_finrank, ← Ideal.ncard_primesOver_mul_ramificationIdxIn_mul_inertiaDegIn (below F w).asIdeal (𝓞 E) Gal(E/F),
    Ideal.ramificationIdxIn_eq_ramificationIdx _ w.asIdeal Gal(E/F), Ideal.inertiaDegIn_eq_inertiaDeg _ w.asIdeal Gal(E/F), f,
    Ideal.ramificationIdx_eq_one, mul_one, mul_one, ← Set.ncard_coe_finset]
  refine Set.ncard_congr (fun u _ => u.asIdeal) (fun u m => ⟨u.isPrime, (mem_above.1 m).1 ▸ inferInstance⟩)
    (fun _ _ _ _ => IsDedekindDomain.HeightOneSpectrum.ext) fun 𝔭 ⟨p, o⟩ => ?_
  refine ⟨⟨𝔭, p, Ideal.ne_bot_of_liesOver_of_ne_bot (below F w).ne_bot 𝔭⟩, mem_above.2 ⟨IsDedekindDomain.HeightOneSpectrum.ext o.over.symm, ?_⟩, rfl⟩
  rw [pnorm, ← Ideal.absNorm_pow_inertiaDeg (below F w).asIdeal 𝔭, ← Ideal.inertiaDegIn_eq_inertiaDeg (below F w).asIdeal 𝔭 Gal(E/F),
    Ideal.inertiaDegIn_eq_inertiaDeg _ w.asIdeal Gal(E/F), f, pow_one]

variable (F E) in
theorem primeSum_below_galois [IsGalois F E] : ∀ᶠ P in atTop, ∀ ℓ (g : Place F → M), primeSum ℓ P (fun w : Place E => g (below F w)) =
    Module.finrank F E • primeSum ℓ P fun v => if (above E v).Nonempty then g v else 0 := by
  filter_upwards [eventually_primeWindow ((card_above F E).filter_mono degOne_le)] with P h ℓ g
  rw [primeSum_below]
  refine (primeSum_congr fun v m => ?_).trans (primeSum_map (Module.finrank F E • .id))
  obtain e | e := h ℓ v m <;> simp [← card_pos, e, Module.finrank_pos]

end Automorphic
