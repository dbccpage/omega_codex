import Gln.GaussianModel.RankTwo.Points.Blocks.NearLegValues
import Gln.GaussianModel.RankTwo.Points.Blocks.RankOfPower
import Gln.GaussianModel.RankTwo.Points.Line.BlockRank
import Gln.GaussianModel.RankTwo.Planes.Polynomials.Level

noncomputable section
namespace RankTwoForms.Points.Blocks
open GaussianFoundations GaussianFoundations.Galois Maass Lattices Planes Filter Topology MeasureTheory Finset Real Line
open GaussianFoundations.Motives (Qbar)
variable {τ : Scale} {L : Lin} [World L] {W : AllFields τ L} (Y : Rules W) (Λ : Levels W) {Q : Width τ} (Φ : Frame W Q) {l : Leg × Leg} {j k n : ℕ} {M v γ : ℝ}
  {g : Fin j → Equiv.Perm Site}

theorem prob_collide (p : RayPrime) (T : Finset Qbar) :
    ((slopes p).pow k).prob {ζ | ¬((fun c => ((ζ c % p : ℕ) : Qbar)).Injective ∧ ∀ c, ((ζ c % p : ℕ) : Qbar) ∉ T)} ≤ k * (#T + k) / p := by
  classical
  induction k generalizing T with
  | zero => simp [Function.Injective]
  | succ k h =>
    have one : (slopes p).prob {x | ((x % p : ℕ) : Qbar) ∈ T} ≤ #T / p := by
      rw [← mul_one (Weight.prob ..), ← Weight.ite_const, slopes_mod p fun x => if (x : Qbar) ∈ T then 1 else 0, sum_boole, inv_mul_eq_div]
      gcongr 2; exact card_le_card_of_injOn Nat.cast (by simp [Set.MapsTo]) Nat.cast_injective.injOn
    have split s : ((slopes p).pow (k + 1)).prob s = slopes p fun x => ((slopes p).pow k).prob {ζ | Fin.cons x ζ ∈ s} := rfl
    rw [split]
    refine (Weight.le_add_prob _ (g := fun _ => k * (#T + 1 + k) / p) (c := 1) {x | ((x % p : ℕ) : Qbar) ∈ T} (fun x n => ?_)
      fun _ _ => le_add_of_nonneg_of_le (by positivity) (by simp)).trans ?_
    · refine le_trans (Weight.prob_mono _ fun ζ => mt fun ⟨a, b⟩ => ?_) ((h (insert ((x % p : ℕ) : Qbar) T)).trans (by gcongr; exact_mod_cast card_insert_le ..))
      simp only [mem_insert, not_or] at b
      refine ⟨?_, Fin.cases n fun c => (b c).2⟩
      exact (Fin.comp_cons (fun x => ((x % p : ℕ) : Qbar)) x ζ ▸ Fin.cons_injective_of_injective (fun ⟨c, e⟩ => (b c).1 e) a :)
    · grw [one]; simp [← add_div]; gcongr; linarith [k.cast_nonneg (α := ℝ)]

def zero (n ζ : ℕ) : L.Sub Unit := Φ.kernel Unit 1 ζ (n : ℝ)⁻¹

theorem on_zero (M n ζ) : On Λ.sites (zero (Λ.frame M) n ζ) := Λ.on_kernel

theorem rk_zero (M n ζ) : rk (zero (Λ.frame M) n ζ) = 1 - (n : ℝ)⁻¹ := Acts.rk_kernel _ (.adm _) (by positivity) n.cast_inv_le_one (by simp)

theorem data (M n) (ζ : Fin k → ℕ) (P : Fin k → Problem) : Data Y.sites Λ.sites (n : ℕ)⁻¹ (fun c => zero (Λ.frame M) n (ζ c)) fun c => Y.val (P c) :=
  ⟨fun _ => on_zero .., fun _ => rk_zero .., fun _ => Y.on _, fun _ => Y.rk_val _⟩

def nearRank (g : Fin j → Equiv.Perm Site) (l : Leg × Leg) (v : ℝ) (n : ℕ) (B : G) (ζ : Fin k → ℕ) : ℝ :=
  jetRank (Φ.polys Unit v) (fun c => zero Φ n (ζ c)) fun c => powKer g (Y.val (onLine B l (ζ c)))

def nearSum (g : Fin j → Equiv.Perm Site) (l : Leg × Leg) (v : ℝ) (n k : ℕ) (B : G) (ζ : Fin k → ℕ) :=
  jetSum (Φ.polys Unit v) (fun c => zero Φ n (ζ c)) fun c => powKer g (Y.val (onLine B l (ζ c)))

theorem rankOn_le [Q.Linear] {A : Qbar → L.Sub Unit} (o : ∀ z, On Φ.sitesᶜ (A z)) (ζ : Fin k → ℕ) :
    rankOn Φ.toActs Unit v ⊤ A univ (ζ ·) (fun _ => (n : ℝ)⁻¹) ≤ jetRank (Φ.polys Unit v) (fun c => zero Φ n (ζ c)) fun c => A (ζ c) := by
  simp only [rankOn, jetRank, conditions, Lin.Sub.pow_unit, inf_top_eq]
  refine excess_mono₃ le_rfl (inf_mono_fun fun c _ => ?_)
  have := Φ.polys_inf_preimage (κ := Unit) (ε := (n : ℝ)⁻¹) (.adm (ζ c)) (by positivity) zero_le_one (Φ.stable (o (ζ c)))
  simpa [Φ.polys_eq_top (κ := Unit) (v := 1), zero, condition] using this.ge

variable {Y} in
theorem eventually_nearRank (u : UnitDegree Y) (o : 0 < γ) : ∀ᶠ j : ℕ in atTop, ∀ᶠ l in farLegs,
    ∀ {Q : Width τ} [Q.Linear] (Φ : Frame W Q), ∀ M > 0, Q.scale = M → ∀ᶠ n : ℕ in atTop,
    ∀ (g : Fin j → Equiv.Perm Site) (k : ℕ) (v d : ℝ), Avoids g Y.sites Φ.sites → d * M = j * l.1 → k / n ≤ d → γ * d ≤ v → v ≤ d → v ≤ 1 →
    ∀ᶠ p in cofinite, (k / n - 3 * γ * d) / 2 ^ j ≤ bases.prod ((slopes p).pow k) fun z => nearRank Y Φ g l v n z.1 fun c => z.2 c % p := by
  obtain ⟨K, compact, most⟩ : ∃ K : Set G, IsCompact K ∧ bases.prob Kᶜ ≤ γ := by
    obtain ⟨C, -, h⟩ := volume_altitude
    obtain ⟨t, p, l⟩ := ((eventually_gt_atTop 0).and ((tendsto_const_nhds (x := C).div_atTop (tendsto_pow_atTop two_ne_zero)).eventually_le_const o)).exists
    exact ⟨_, isCompact_size_le t, (Weight.prob_ofMeasure_le _).trans
      ((measureReal_mono (μ := volume) (s₂ := {Λ | t ≤ altitude Λ}) fun Λ (n : ¬altitude Λ ≤ t) => le_of_not_ge n).trans ((h t p).trans l))⟩
  filter_upwards [u.rank_power 1 o] with j ⟨h, h0, H⟩
  filter_upwards [H K compact, preimage_mem_comap (Ici_mem_atTop 1)] with l H le Q _ Φ M m scale
  replace le := (one_le_div l.2.pos).1 le
  filter_upwards [tendsto_inv_atTop_nhds_zero_nat.eventually_le_const (u := h * l.2 / M) (by positivity)] with n thin g k v d av e mass lo hi one
  have d0 : 0 ≤ d := le_trans (by positivity) mass
  filter_upwards [(tendsto_const_nhds (x := k * (4 * Y.C ^ 2 * (l.1 / l.2 / h ^ 2) + k)).div_atTop tendsto_prime).eventually_le_const o] with p small
  have step {α : Type} (w : Weight α) [w.IsMean] {f : α → ℝ} {s c} (b : Bdd f) (z : ∀ a, 0 ≤ f a) (k : w.prob sᶜ ≤ γ) (le : c ≤ d) (h : ∀ a ∈ s, c / 2 ^ j ≤ f a) :
      (c - γ * d) / 2 ^ j ≤ w f := by
    have := w.le_add_prob (f := fun _ => c / 2 ^ j) (g := f) (c := d / 2 ^ j) sᶜ (by simpa) fun a _ => le_add_of_nonneg_of_le (z a) (by gcongr)
    grw [k] at this; simpa [sub_div, mul_div_assoc] using this
  rw [show k / n - 3 * γ * d = k / n - γ * d - γ * d - γ * d by ring, Weight.prod_apply]
  have := mul_nonneg o.le d0
  refine step _ (Weight.bdd_apply _ (.exc ..)) (fun _ => Weight.nonneg _ (fun _ => exc_nonneg ..) (.exc ..)) most (by linarith) fun B b => ?_
  obtain ⟨T, card, reg⟩ := exists_ex_le Y (l := l) (m := 1) (s := l.1) ⟨l.2.pos, by simp, by simpa using le, by simp⟩ B h0
  refine step _ (.exc ..) (fun _ => exc_nonneg ..) ((prob_collide p T).trans (by grw [card, small])) (by linarith) fun ζ ⟨inj, out⟩ => ?_
  have := (abs_le.1 <| H B b Φ Unit g (S := univ) (ε := fun _ => (n : ℝ)⁻¹) (v := v) (d := d) (by rwa [scale]) av.pairwise
    (fun a => (av.off a).symm) (by rw [scale]; exact ⟨inj.injOn, by positivity, by simp, fun _ _ => thin⟩)
    (fun c _ => by simpa [Member.problem, direction] using reg _ (out c)) (by simpa) lo (by simpa) (by simpa)).1
  rw [div_le_iff₀' (by positivity)]
  have r := rankOn_le Φ (v := v) (n := n) (fun z => av.on (Y.on (direction B l z))) (ζ · % p)
  rw [sum_const, card_fin, nsmul_eq_mul, ← div_eq_mul_inv, min_eq_left (by linarith)] at this
  have e (ζ : ℕ) : Y.val (onLine B l ζ) = Y.val (direction B l ζ) := Y.val_eq (by simpa using! Near.upper_nat (α := 0) le ζ)
  simp only [nearRank, e]; grw [← r]; unfold powKer; linarith

variable [Sheaves L] [Places L]

theorem typical_nearSum [Q.Linear] (av : Avoids g Y.sites Φ.sites) (le : (l.2 : ℝ) ≤ l.1) (m : 0 < Q.scale) (v n k) :
    ∀ᶠ F in typicalFar W, F.Keeps bases (jetMat k) (nearSum Y Φ g l v n k) := by
  have b P : Bdl (powKer g (Y.val P)) := Class.finsetSup _ fun _ _ => by simp [Y.bdl]
  have z ζ : Bdl (zero Φ n ζ) := Frame.bdl_frame_kernel _
  have neutral := Φ.neutral_polys (κ := Unit) (v := v)
  refine typical_keeps _ _ ?_ (fun ζ => ?_) (fun B ζ => Class.prod _ neutral.1 (Class.pi _ fun _ => Class.sup _ (z _) (b _))) fun B => ?_
  · have (P : G × (Fin k → ℕ) → _) : HasLim fun a => Y.val (P a) := .of_on Y.countable fun _ => Y.on _
    have (P : G × (Fin k → ℕ) → _) : HasLim fun a => zero Φ n (P a) := .comp (zero Φ n) P
    unfold nearSum jetSum powKer; infer_instance
  · have this c : Continuous fun B => Y.val (onLine B l (ζ c)) := continuous_val Y _ (by fun_prop)
    unfold nearSum jetSum powKer; fun_prop
  obtain ⟨C, h⟩ := size_onLine le B
  refine ⟨k * ((n : ℝ)⁻¹ * Q.scale * 2 + j * (Y.C * C)), fun t o ζ s => ?_⟩
  have a c : ht (zero Φ n (ζ c)) ≤ (n : ℝ)⁻¹ * (1 * Q.scale * (t + t)) := by
    grw [zero, Φ.ht_kernel_le zero_le_one (by positivity), ← Rat.cast_natCast (α := Qbar), degree_taylorSize_le]
    gcongr <;> rw [log_le_iff_le_exp (by simp)]
    · simp [s]; linarith
    · linarith [add_one_le_exp t]
  have x c : ht (powKer g (Y.val (onLine B l (ζ c)))) ≤ j * (Y.C * (C * t)) := by
    grw [powKer, ht_finsetSup_le (by simp [Y.bdl]), ← Y.ht_le (h t o _ (s c))]; simp [Invariant.ht_perm _ (Y.bdl _)]
  rw [nearSum, jetSum, ht_prod neutral.1 (Class.pi _ fun _ => Class.sup _ (z _) (b _)), neutral.2, ht_pi fun _ => Class.sup _ (z _) (b _), zero_add]
  refine (sum_le_sum fun c _ => (ht_sup_le (z _) (b _)).trans (add_le_add (a c) (x c))).trans_eq ?_
  simp; ring

theorem typical_zero (σ : Bool) (m : 0 < M) (n) : ∀ᶠ F in typicalFar W,
    F.gap slopes (fun p ζ => zero (Λ.frame M) n (ζ % p)) (fun p => zero (Λ.frame (bif σ then p * M else M)) n) ≤ 0 := MeanLE.le_zero <| .of_forall_pos fun ε e => by
  have θ : 0 < ε / 4 * M := by positivity
  refine (MeanLE.of_rare (g := fun p v => slopes p fun ζ => (testAt (power W p 1) v).dist (ε / 4 * M) (zero (Λ.frame M) n (ζ % p)) (zero (Λ.frame (bif σ then p * M else M)) n ζ))
    (fun p => Weight.IsFinite.measurable _ (by fun_prop)) (Weight.bdd_apply' (fun x : _ × _ => slopes x.1) (bdd_dist ..))
    (fun _ _ => Weight.IsFinite.nonneg _ (by simp)) ((Rare.of_tendsto tendsto_const_nhds).mono (.of_forall fun p => ?_))).mono fun F => F.gap_le _ _ _ θ
  rw [Weight.IsFinite.integral _ (by simp), sub_nonpos]
  refine (Weight.IsFinite.mono _ (g := fun _ => 2 * (ε / 4) + 2 * (ε / 4)) fun ζ => ?_).trans (by simp; linarith)
  have o := (modulus_power (W := W) (p := p) θ).1
  rw [(placeLaw_power W p one_pos).integral_dist θ, smul_power, mul_one]
  refine (distAt_triangle o _ (zero (Λ.frame M) n ζ) _).trans (add_le_add ?_ ?_)
  · have := fact_infty (V := power W p (ε / 4 * M)) (power_nonneg θ.le) (power_le θ.le)
    have i (x : ℕ) : Powers (W.Integral (power W p (ε / 4 * M))) x := .of_isIntegral (isIntegral_natCast _)
    refine Frame.distAt_kernel_le _ o (i _) (i _) (by positivity) (by positivity) n.cast_inv_le_one (by simp) ?_
    rw [show (ζ - (ζ % p : ℕ) : Qbar) = (p : ℕ) * (ζ / p : ℕ) from sub_eq_of_eq_add (mod_cast (Nat.div_add_mod ..).symm)]
    exact Frame.kills_prime _ p.rat o (by positivity) (by rw [Λ.scale_width m]; exact power_le θ.le) (i _)
  · cases σ
    · exact (distAt_self o _).trans_le (by positivity)
    · simpa [m.ne', zero] using! Λ.distAt_kernel_le (κ := Unit) p.rat ζ m o (by positivity) θ.le n.cast_inv_le_one (by simp) (power_le θ.le)

end RankTwoForms.Points.Blocks
