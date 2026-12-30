import Gln.Reciprocity.FontaineMazur.Automorphy.Basic.Size

open NumberField Filter Topology MeasureTheory

namespace FontaineMazurTheory.Automorphy.HasOscillation

variable {K : Type} [Field K] [NumberField K] {n n' N N' k m m' : ℕ} {M M' : ℝ} {F F' : G K n → ℂ} {u h : G K n}

theorem norm_le (hF : HasOscillation N m M F) (g : G K n) : ‖F g‖ ≤ M := by
  cases m
  exacts [hF g, hF.1 g]

theorem nonneg (hF : HasOscillation N m M F) : 0 ≤ M := (norm_nonneg _).trans (hF.norm_le 1)

theorem step_nonneg (N : ℕ) (u : G K n) : 0 ≤ N * displacement u := mul_nonneg N.cast_nonneg (displacement_nonneg u)

theorem mono (hF : HasOscillation N m M F) (le : M ≤ M') : HasOscillation N m M' F := by
  induction m generalizing M M' F with
  | zero => exact fun g => (hF g).trans le
  | succ m ih =>
    exact ⟨fun g => (hF.1 g).trans le, fun u hu => ih (hF.2 u hu) (mul_le_mul_of_nonneg_left le (step_nonneg N u))⟩

theorem congr (hF : HasOscillation N m M F) (eq : ∀ g, F g = F' g) (le : M ≤ M') : HasOscillation N m M' F' := funext eq ▸ hF.mono le

theorem of_le (hF : HasOscillation N m M F) (le : m' ≤ m) : HasOscillation N m' M F := by
  induction m' generalizing m M F with
  | zero => exact hF.norm_le
  | succ m' ih =>
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_one.2 (m'.succ_pos.trans_le le)
    exact ⟨hF.1, fun u hu => ih (hF.2 u hu) (by omega)⟩

theorem norm_sub_le (hF : HasOscillation N m M F) (hm : 0 < m) (hu : u ∈ near K n N) (g : G K n) :
    ‖F (g * u) - F g‖ ≤ N * displacement u * M :=
  (hF.of_le hm).2 u hu g

theorem level (hF : HasOscillation N m M F) (hm : 0 < m) (hu : HasLevel N u) (hd : displacement u = 0) (g : G K n) :
    F (g * u) = F g := by
  simpa [hd, sub_eq_zero] using hF.norm_sub_le hm (u := u) ⟨hu, by simp [hd]⟩ g

theorem of_invariant (le : ∀ g, ‖F g‖ ≤ M) (eq : ∀ u ∈ near K n N, ∀ g, F (g * u) = F g) : HasOscillation N m M F := by
  induction m generalizing M F with
  | zero => exact le
  | succ m ih =>
    refine ⟨le, fun u hu => ih (fun g => ?_) fun _ _ _ => by simp only [eq u hu, sub_self]⟩
    simpa [eq u hu] using mul_nonneg (step_nonneg N u) ((norm_nonneg _).trans (le 1))

theorem const {c : ℂ} (le : ‖c‖ ≤ M) : HasOscillation N m M fun _ : G K n => c := of_invariant (fun _ => le) fun _ _ _ => rfl

theorem add (hF : HasOscillation N m M F) (hF' : HasOscillation N m M' F') : HasOscillation N m (M + M') fun g => F g + F' g := by
  induction m generalizing M M' F F' with
  | zero => exact fun g => norm_add_le_of_le (hF g) (hF' g)
  | succ m ih =>
    exact ⟨fun g => norm_add_le_of_le (hF.1 g) (hF'.1 g),
      fun u hu => (ih (hF.2 u hu) (hF'.2 u hu)).congr (fun g => by ring) (by linarith)⟩

theorem map (hF : HasOscillation N m M F) (φ : ℂ →+ ℂ) {c : ℝ} (hφ : ∀ z, ‖φ z‖ = c * ‖z‖) : HasOscillation N m (c * M) fun g => φ (F g) := by
  have hc : 0 ≤ c := by simpa [hφ] using norm_nonneg (φ 1)
  induction m generalizing M F with
  | zero => exact fun g => by grw [hφ, hF g]
  | succ m ih =>
    exact ⟨fun g => by grw [hφ, hF.1 g], fun u hu => (ih (hF.2 u hu)).congr (fun g => map_sub ..) (by linarith)⟩

theorem const_mul (hF : HasOscillation N m M F) (c : ℂ) : HasOscillation N m (‖c‖ * M) fun g => c * F g := hF.map (.mulLeft c) (norm_mul c)

theorem conj (hF : HasOscillation N m M F) : HasOscillation N m M fun g => starRingEnd ℂ (F g) := by
  simpa using hF.map (starRingEnd ℂ) (c := 1) (by simp)

theorem neg (hF : HasOscillation N m M F) : HasOscillation N m M fun g => -F g := by simpa using hF.const_mul (-1)

theorem sub (hF : HasOscillation N m M F) (hF' : HasOscillation N m M' F') : HasOscillation N m (M + M') fun g => F g - F' g := hF.add hF'.neg

theorem normalize (hF : HasOscillation N m M F) : HasOscillation N m 1 fun g => (M : ℂ)⁻¹ * F g :=
  (hF.const_mul _).mono (by rw [norm_inv, Complex.norm_of_nonneg hF.nonneg]; exact inv_mul_le_one)

theorem sum {ι : Type*} (s : Finset ι) {M : ι → ℝ} {F : ι → G K n → ℂ} (h : ∀ i ∈ s, HasOscillation N m (M i) (F i)) :
    HasOscillation N m (∑ i ∈ s, M i) fun g => ∑ i ∈ s, F i g := by
  induction s using Finset.cons_induction with
  | empty => exact const (c := 0) (by simp)
  | cons i s hi ih =>
    rw [Finset.forall_mem_cons] at h
    simpa only [Finset.sum_cons] using h.1.add (ih h.2)

theorem of_tendsto {ι : Type*} {l : Filter ι} [l.NeBot] {f : ι → G K n → ℂ} (h : ∀ᶠ i in l, HasOscillation N m M (f i))
    (lim : ∀ g, Tendsto (f · g) l (𝓝 (F g))) : HasOscillation N m M F := by
  induction m generalizing M F f with
  | zero => exact fun g => le_of_tendsto (lim g).norm (h.mono fun _ h => h g)
  | succ m ih =>
    exact ⟨fun g => le_of_tendsto (lim g).norm (h.mono fun _ h => h.1 g),
      fun u hu => ih (h.mono fun _ h => h.2 u hu) fun g => (lim _).sub (lim g)⟩

protected theorem tsum {ι : Type*} {M : ι → ℝ} {F : ι → G K n → ℂ} (h : ∀ i, HasOscillation N m (M i) (F i)) (hM : Summable M) :
    HasOscillation N m (∑' i, M i) fun g => ∑' i, F i g :=
  of_tendsto (l := atTop) (.of_forall fun s => (sum s fun i _ => h i).mono (hM.sum_le_tsum s fun i _ => (h i).nonneg))
    fun g => (hM.of_norm_bounded fun i => (h i).norm_le g).hasSum

protected theorem integral {X : Type*} [MeasurableSpace X] {μ : Measure X} {M : X → ℝ} {F : X → G K n → ℂ}
    (h : ∀ᵐ x ∂μ, HasOscillation N m (M x) (F x)) (hM : Integrable M μ) (meas : ∀ g, AEStronglyMeasurable (F · g) μ) :
    HasOscillation N m (∫ x, M x ∂μ) fun g => ∫ x, F x g ∂μ := by
  induction m generalizing M F with
  | zero => exact fun g => norm_integral_le_of_norm_le hM (h.mono fun _ h => h g)
  | succ m ih =>
    have int (g) := hM.mono' (meas g) (h.mono fun _ h => h.1 g)
    exact ⟨fun g => norm_integral_le_of_norm_le hM (h.mono fun _ h => h.1 g), fun u hu =>
      (ih (h.mono fun _ h => h.2 u hu) (hM.const_mul _) fun g => (meas _).sub (meas g)).congr
        (fun g => integral_sub (int _) (int g)) (integral_const_mul ..).le⟩

theorem mul (hF : HasOscillation N m M F) (hF' : HasOscillation N m M' F') : HasOscillation N m (3 ^ m * (M * M')) fun g => F g * F' g := by
  induction m generalizing M M' F F' with
  | zero => exact fun g => (norm_mul_le_of_le (hF g) (hF' g)).trans (by simp)
  | succ m ih =>
    refine ⟨fun g => (norm_mul_le_of_le (hF.1 g) (hF'.1 g)).trans
      (le_mul_of_one_le_left (mul_nonneg hF.nonneg hF'.nonneg) (one_le_pow₀ (by norm_num))), fun u hu => ?_⟩
    exact (((ih (hF.2 u hu) (hF'.of_le m.le_succ)).add (ih (hF.of_le m.le_succ) (hF'.2 u hu))).add
      (ih (hF.2 u hu) ((hF'.2 u hu).mono (mul_le_of_le_one_left hF'.nonneg hu.2)))).congr
      (fun g => by ring) (le_of_eq (by ring))

theorem comp (hF : HasOscillation N m M F) (φ : G K n' → G K n) (hφ : ∀ u ∈ near K n' N', ∃ u', HasLevel N u' ∧
    N * displacement u' ≤ N' * displacement u ∧ ∀ g, φ (g * u) = φ g * u') : HasOscillation N' m M fun g => F (φ g) := by
  induction m generalizing M F with
  | zero => exact fun g => hF _
  | succ m ih =>
    refine ⟨fun g => hF.1 _, fun u hu => ?_⟩
    obtain ⟨u', lev, le, eq⟩ := hφ u hu
    exact (ih (hF.2 u' ⟨lev, le.trans hu.2⟩)).congr (fun g => by simp only [eq]) (mul_le_mul_of_nonneg_right le hF.nonneg)

theorem of_dvd (hF : HasOscillation N m M F) (d : N ∣ N') (pos : 0 < N') : HasOscillation N' m M F :=
  hF.comp id fun u hu => ⟨u, hu.1.of_dvd d,
    mul_le_mul_of_nonneg_right (mod_cast Nat.le_of_dvd pos d) (displacement_nonneg u), fun _ => rfl⟩

theorem pow_mono {a b : ℕ} (hF : HasOscillation (N ^ a) m M F) (pos : 0 < N) (le : a ≤ b) : HasOscillation (N ^ b) m M F :=
  hF.of_dvd (pow_dvd_pow N le) (pow_pos pos b)

theorem left (hF : HasOscillation N m M F) (y : G K n) : HasOscillation N m M fun g => F (y * g) :=
  hF.comp _ fun u hu => ⟨u, hu.1, le_rfl, fun _ => (mul_assoc ..).symm⟩

theorem right (hF : HasOscillation N m M F) (hh : h ∈ ball K n k) : HasOscillation (N * k ^ 2) m M fun g => F (g * h) :=
  hF.comp _ fun u hu => ⟨h⁻¹ * u * h, hu.1.conj hh.1.1 hh.2.1,
    by grw [displacement_conj_le hh]; push_cast; linarith, fun _ => by group⟩

protected theorem dual (hF : HasOscillation N m M F) (pos : 0 < N) (hk : 2 * n + 2 ≤ k) : HasOscillation (N * k) m M fun g => F (dual g) := by
  refine hF.comp _ fun u hu => ⟨dual u, hu.1.dual.of_dvd (dvd_mul_right ..), ?_, fun _ => map_mul ..⟩
  have : (2 * n + 2 : ℝ) ≤ k := mod_cast hk
  grw [displacement_dual_le, displacement_inv_le (displacement_le_half hu (by nlinarith)), Nat.cast_mul]
  nlinarith [step_nonneg N u]

theorem absorb (hF : HasOscillation N m M' F) (le : ∀ g, ‖F g‖ ≤ M) (pos : 0 < N * k) (hk : M' ≤ k * M) : HasOscillation (N * k) m M F := by
  cases m with
  | zero => exact le
  | succ m =>
    refine ⟨le, fun u hu => ((hF.2 u (near_anti (dvd_mul_right ..) pos hu)).of_dvd (dvd_mul_right ..) pos).mono ?_⟩
    push_cast; nlinarith [step_nonneg N u]

theorem mul_of_le (hF : HasOscillation N m M F) (hF' : HasOscillation N m M' F') (pos : 0 < N) (hk : 3 ^ m ≤ k) :
    HasOscillation (N * k) m (M * M') fun g => F g * F' g :=
  (hF.mul hF').absorb (fun g => norm_mul_le_of_le (hF.norm_le g) (hF'.norm_le g))
    (mul_pos pos (lt_of_lt_of_le (by positivity) hk))
    (mul_le_mul_of_nonneg_right (mod_cast hk) (mul_nonneg hF.nonneg hF'.nonneg))

theorem of_locally (hN : 4 * m ≤ N) (loc : ∀ g, ∃ F', HasOscillation N m M F' ∧
    ∀ h, HasLevel N h → displacement h ≤ 1 / 2 → F (g * h) = F' (g * h)) : HasOscillation N m M F := by
  suffices key : ∀ r : ℝ, 0 ≤ r → r ≤ 1 → 2 * m ≤ N * r → (∀ g, ∃ F', HasOscillation N m M F' ∧
      ∀ h, HasLevel N h → displacement h ≤ r → F (g * h) = F' (g * h)) → HasOscillation N m M F from
    key _ (by norm_num) (by norm_num) (by linarith [show (4 * m : ℝ) ≤ N from mod_cast hN]) loc
  clear loc hN
  induction m generalizing M F with (
    intro r r0 r1 hN loc
    have le (g) : ‖F g‖ ≤ M := by
      obtain ⟨F', osc, eq⟩ := loc g
      rw [← mul_one g, eq 1 (.one N) (by simpa)]
      exact osc.norm_le _)
  | zero => exact le
  | succ m ih =>
    refine ⟨le, fun u hu => ?_⟩
    have d0 := displacement_nonneg u
    push_cast at hN
    have pos : (0 : ℝ) < N := pos_of_mul_pos_left (lt_of_lt_of_le (by positivity) hN) r0
    have room : 2 * m ≤ N * (r - 2 * displacement u) := by linarith [hu.2]
    refine ih _ (nonneg_of_mul_nonneg_right (le_trans (by positivity) room) pos) (by linarith) room fun g => ?_
    obtain ⟨F', osc, eq⟩ := loc g
    refine ⟨_, osc.2 u hu, fun h lev d => ?_⟩
    simp only [mul_assoc, eq h lev (by linarith), eq _ (lev.mul hu.1) (by nlinarith [displacement_mul_le h u])]

theorem tsum_of_locally {ι : Type*} {F : ι → G K n → ℂ} {C : ℝ} (hN : 4 * m ≤ N) (hM : 0 ≤ M) (osc : ∀ i, HasOscillation N m M (F i))
    (few : ∀ g, ∃ s : Finset ι, s.card ≤ C ∧ ∀ h, HasLevel N h → displacement h ≤ 1 / 2 → ∀ i ∉ s, F i (g * h) = 0) :
    HasOscillation N m (C * M) fun g => ∑' i, F i g :=
  of_locally hN fun g =>
    let ⟨s, card, zero⟩ := few g
    ⟨_, (sum s fun i _ => osc i).mono (by simpa using mul_le_mul_of_nonneg_right card hM),
      fun h lev d => tsum_eq_sum (zero h lev d)⟩

end FontaineMazurTheory.Automorphy.HasOscillation
