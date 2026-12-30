import Gln.Motives.AbelianVarieties.Shtukas.Scaling.Sections
open scoped FiniteCoverTheory.Flags

noncomputable section
namespace ShtukaTheory.Scaling
open FiniteCoverTheory.Flags hiding dist_sq_eq gap_dil displ_second clip_apply₂ step_eq_top step_eq_bot inf_apply_le_add_apply gap_eq_integral d1_eq_integral len_eq_integral pair_eq_integral pair_indic Steps clamp quadrilateral d1_sq_le dist_sq_le_d1 dist_sq_eq_calls excess_add_add_le pair_supermodular dist_sq_clamp tendsto_truncation excess_map_add_independent_of_capped
open AbelianMotives.Flags MeasureTheory Real Finset
open scoped ENNReal BigOperators
set_option linter.unusedSectionVars false

variable {W : HeightedPlaceSystem} {Ω : Type} [Finite Ω] [Nonempty Ω] {G : Type} [Group G] [Fintype G] {r : GalQ →* G} {A : Finset ℕ}
  {cost ε t h w β H Δ : ℝ} {p : Nat.Primes} {ω : W.Place}

theorem half_le_logPrime (p : Nat.Primes) : 1 / 2 ≤ logPrime p :=
  le_trans (by linarith [log_two_gt_d9]) (log_le_log two_pos (mod_cast p.2.two_le))

theorem logPrime_pos (p : Nat.Primes) : 0 < logPrime p := by linarith [half_le_logPrime p]

def bands (p : Nat.Primes) (ε : ℝ) : ℕ := ⌈logPrime p / ε ^ 2⌉₊

def mesh (p : Nat.Primes) (ε : ℝ) : ℝ := logPrime p / bands p ε

def pitch (p : Nat.Primes) (ε : ℝ) : ℝ := (1 + 2 * ε) * ε ^ 5 * logPrime p

def probe (p : Nat.Primes) (ε t h : ℝ) (e : ℕ × G) : Strip G := ⟨t + e.1 * mesh p ε, t + e.1 * mesh p ε + mesh p ε, h, e.2⟩

def bandGroupPairs (G : Type) [Fintype G] (p : Nat.Primes) (ε : ℝ) : Finset (ℕ × G) := range (bands p ε) ×ˢ univ

theorem mass_testElement (e : ℕ × G) : (probe p ε t h e).mass = h * mesh p ε / Fintype.card G := by
  simp [probe, Motives.Strip.mass]

structure Fine (A : Finset ℕ) (cost : ℝ) (p : Nat.Primes) (ε : ℝ) : Prop where
  mem : p.val ∈ A
  pos : 0 < ε
  small : ε ≤ 1 / 4
  log : ε * logPrime p ≤ 1
  bound_nonneg₂_cost : 0 ≤ cost
  cost : ε * cost ≤ 1

def Thick (ε h : ℝ) : Prop := ε ^ 5 ≤ h ∧ h ≤ (1 + ε) * ε ^ 5

namespace Fine
variable (f : Fine A cost p ε)
include f

theorem pow_le {a b : ℕ} (h : b ≤ a := by norm_num) : ε ^ a ≤ ε ^ b := pow_le_pow_of_le_one f.pos.le (by linarith [f.small]) h

theorem pow_lt {a b : ℕ} (h : b < a := by norm_num) : 4 * ε ^ a ≤ ε ^ b := by
  have := f.pow_le (a := a) (b := b + 1) h
  rw [pow_succ] at this
  nlinarith [f.small, pow_pos f.pos b]

theorem bands_pos : 0 < bands p ε := Nat.ceil_pos.2 (div_pos (logPrime_pos p) (pow_pos f.pos 2))

theorem mesh_pos : 0 < mesh p ε := div_pos (logPrime_pos p) (mod_cast f.bands_pos)

theorem bands_mul : bands p ε * mesh p ε = logPrime p := mul_div_cancel₀ _ (mod_cast f.bands_pos.ne')

theorem mesh_le : mesh p ε ≤ ε ^ 2 :=
  (div_le_comm₀ (mod_cast f.bands_pos) (pow_pos f.pos 2)).2 (Nat.le_ceil _)

theorem bands_le : bands p ε * ε ^ 2 ≤ 2 * logPrime p := by
  have e := pow_pos f.pos 2
  have := mul_le_mul_of_nonneg_right (Nat.ceil_lt_add_one (div_pos (logPrime_pos p) e).le).le e.le
  rw [add_mul, div_mul_cancel₀ _ e.ne'] at this
  exact this.trans (by linarith [half_le_logPrime p, f.pow_lt (a := 2) (b := 0)])

theorem le_mesh : ε ^ 2 / 2 ≤ mesh p ε := (le_div_iff₀ (mod_cast f.bands_pos)).2 (by linarith [f.bands_le])

theorem nonempty : (bandGroupPairs G p ε).Nonempty := ⟨(0, 1), by simpa [bandGroupPairs] using f.bands_pos⟩

theorem thin : Thick ε (ε ^ 5) := ⟨le_rfl, by nlinarith [pow_pos f.pos 6]⟩
theorem thick : Thick ε ((1 + ε) * ε ^ 5) := ⟨f.thin.2, le_rfl⟩

theorem le_pitch : ε ^ 5 / 2 ≤ pitch p ε := by
  rw [pitch]; nlinarith [half_le_logPrime p, pow_pos f.pos 5, pow_pos f.pos 6]

theorem pitch_pos : 0 < pitch p ε := by linarith [f.le_pitch, pow_pos f.pos 5]

theorem pitch_le : pitch p ε ≤ ε := by
  have := f.pos
  have := mul_le_mul_of_nonneg_left f.log (show 0 ≤ (1 + 2 * ε) * ε ^ 4 by positivity)
  rw [pitch]; linarith [f.pow_lt (a := 4) (b := 1), f.pow_lt (a := 5) (b := 1)]

variable (th : Thick ε h)
include th

theorem h_pos : 0 < h := (pow_pos f.pos 5).trans_le th.1

theorem h_le : h ≤ 2 * ε ^ 5 := by linarith [th.2, f.pow_le (a := 6) (b := 5)]

theorem h_mul {Q : ℝ} (hQ : ε * Q ≤ 1) : h * Q ≤ ε ^ 2 := by
  refine le_of_mul_le_mul_left ?_ f.pos
  linarith [mul_le_mul_of_nonneg_left hQ (f.h_pos th).le, f.h_le th, f.pow_lt (a := 5) (b := 3), pow_pos f.pos 5]

theorem h_mul' {Q : ℝ} (hQ : ε * Q ≤ 1) : h * Q ≤ ε := by linarith [f.h_mul th hQ, f.pow_le (a := 2) (b := 1)]

theorem ok (e : ℕ × G) : (probe p ε t h e).Ok :=
  ⟨by simpa [probe] using f.mesh_pos.le, by simp only [probe]; linarith [f.mesh_le, f.pow_lt (a := 2) (b := 0)], (f.h_pos th).le⟩

theorem sum_mass (C : Finset G) : ∑ e ∈ range (bands p ε) ×ˢ C, (probe p ε t h e).mass = h * logPrime p * (#C / Fintype.card G) := by
  simp only [mass_testElement, sum_const, card_product, card_range, ← f.bands_mul]; simp; ring

theorem mass_le (e : ℕ × G) : (probe p ε t h e).mass ≤ ε := by
  rw [mass_testElement]
  refine (div_le_self (mul_pos (f.h_pos th) f.mesh_pos).le (mod_cast Fintype.card_pos)).trans (f.h_mul' th ?_)
  nlinarith [f.mesh_le, f.pos, f.pow_le (a := 3) (b := 0)]

theorem family (s : Finset (ℕ × G)) : Motives.Strip.Family s (probe p ε t h) := by
  refine ⟨fun e _ => f.ok th e, fun a _ b _ ne e => ?_⟩
  have k {i j : ℕ} (l : i < j) : t + i * mesh p ε + mesh p ε ≤ t + j * mesh p ε := by
    have : (i : ℝ) + 1 ≤ j := mod_cast l
    nlinarith [f.mesh_pos]
  exact (lt_or_gt_of_ne fun h => ne (Prod.ext h e)).imp k k

theorem inPeriod (C : Finset G) (hw : ε ≤ w) : Motives.Strip.InPeriod (range (bands p ε) ×ˢ C) (probe p ε t h) p w := by
  refine ⟨t, fun e he => ?_⟩
  have : (e.1 : ℝ) + 1 ≤ bands p ε := mod_cast mem_range.1 (mem_product.1 he).1
  have := f.mesh_pos
  exact ⟨le_add_of_nonneg_right (by positivity), by simp only [probe]; nlinarith [f.bands_mul], (f.h_mul' th f.log).trans hw⟩

theorem slopes {Q : ℝ} (hQ : ε * Q ≤ 1) : 2 * (mesh p ε + h * (cost * Real.log (2 / mesh p ε) + Q)) ≤ 20 * ε ^ 2 := by
  have := f.pos; have := f.mesh_pos; have := f.h_pos th; have := f.bound_nonneg₂_cost
  have : h * (cost * Real.log (2 / mesh p ε)) ≤ 8 * ε ^ 2 := calc
    _ ≤ h * (cost * (2 / mesh p ε)) := by gcongr; exact log_le_self (by positivity)
    _ ≤ 2 * ε ^ 5 * (1 / ε * (2 / (ε ^ 2 / 2))) := by
      gcongr
      exacts [f.h_le th, (le_div_iff₀' f.pos).2 f.cost, f.le_mesh]
    _ = _ := by field_simp; norm_num
  linarith [f.mesh_le, f.h_mul th hQ]

theorem depth (hΔ : Δ ≤ ε ^ 7 * exp t) (k : ℕ) : Δ ≤ ε ^ 6 * logPrime p * exp (t + k * mesh p ε) ∧
    Δ ≤ (pitch p ε - h * logPrime p) * exp (t + k * mesh p ε) := by
  have := f.pos; have := f.mesh_pos; have := logPrime_pos p
  have a : Δ ≤ ε ^ 6 * logPrime p * exp (t + k * mesh p ε) := hΔ.trans <| by
    rw [pow_succ]; gcongr
    exacts [by linarith [f.small, half_le_logPrime p], le_add_of_nonneg_right (by positivity)]
  refine ⟨a, a.trans (mul_le_mul_of_nonneg_right ?_ (exp_pos _).le)⟩
  rw [pitch]; nlinarith [th.2]

end Fine

namespace Stage
variable (S : Stage W Ω r A cost) {N : S.V}

def val (p : Nat.Primes) (w : ℝ) (B : Strip G) (X : W.L Ω) : S.V := cond S.right (S.fil p w) (S.ker B ⊓ S.fil p w) X

def valAt (ω : W.Place) (Δ : ℝ) (p : Nat.Primes) (w : ℝ) (B : Strip G) (X : (W.R ω Δ).L Ω) : S.R ω Δ :=
  cond (S.rightAt ω Δ) (S.sp ω Δ (S.fil p w)) (S.sp ω Δ (S.ker B ⊓ S.fil p w)) X

def Obeys (N : S.V) (p : Nat.Primes) (ε : ℝ) (B : Strip G) (Z : W.Flag Ω) (β : ℝ) : Prop :=
  ∀ w, ε ≤ w → w ≤ 1 → ∀ N₁ ≤ N ⊓ S.fil p w, ∃ N' ≤ N₁, N' ≤ S.val p w B (step Z (w + β)) ∧
    S.ht N' + .ofReal (ε * exp B.lo * GaussianFoundations.exc N₁ N') ≤ S.ht N₁ + .ofReal (B.mass * exp B.lo * (20 * ε ^ 2))

theorem fil_one (hp : p.val ∈ A) : S.fil p 1 = ⊤ := len_eq_total.1 (by rw [S.len_fil hp zero_le_one le_rfl, S.total_eq])

theorem ht_inf_le (X Y : S.V) : S.ht (X ⊓ Y) ≤ S.ht X + S.ht Y := le_self_add.trans (S.det ⟨2, Nat.prime_two⟩ X Y one_pos)

section
variable (f : Fine A cost p ε) (th : Thick ε h)
include f th

theorem slot_ker_inf_filtration (hΔ : 0 < Δ) (w0 : ε ≤ w) (w1 : w ≤ 1) (e : ℕ × G) :
    Slot (S.rightAt ω Δ) (S.sp ω Δ (S.fil p w)) (S.sp ω Δ (S.ker (probe p ε t h e) ⊓ S.fil p w)) :=
  have l := S.left_fil f.mem (f.pos.le.trans w0) w1
  S.slotAt ω hΔ l (S.left_inf (S.left_ker (f.ok th e)) l) inf_le_right

theorem specialise_val_eq_valAt (hΔ : 0 < Δ) (w0 : ε ≤ w) (w1 : w ≤ 1) (e : ℕ × G) (Z : W.Flag Ω) (u : ℝ) :
    S.sp ω Δ (S.val p w (probe p ε t h e) (step Z u)) = S.valAt ω Δ p w (probe p ε t h e) (step ((W.red ω Δ).flag Z) u) := by
  have l := S.left_fil f.mem (f.pos.le.trans w0) w1
  rw [System.Hom.flag_eq_map, step_push ((W.red ω Δ).grade Ω)]
  exact S.sp_cond_right_eq_cond_rightAt ω hΔ l (S.left_inf (S.left_ker (f.ok th e)) l) inf_le_right _

theorem gap_valAt (hω : W.char ω = p) (hΔ : 0 < Δ) (w0 : ε ≤ w) (w1 : w ≤ 1) (C : Finset G) (X : ℕ × G → (W.R ω Δ).L Ω) :
    GaussianFoundations.exc (S.sp ω Δ (S.fil p w)) ((range (bands p ε) ×ˢ C).inf fun e => S.valAt ω Δ p w (probe p ε t h e) (X e)) =
      h * logPrime p * (#C / Fintype.card G) * 𝔼 e ∈ range (bands p ε) ×ˢ C, (1 - GaussianFoundations.rk (X e)) := by
  have m (e : ℕ × G) : GaussianFoundations.exc (S.sp ω Δ (S.fil p w)) (S.sp ω Δ (S.ker (probe p ε t h e) ⊓ S.fil p w)) = (probe p ε t h e).mass := by
    rw [S.exc_sp_eq_of_le hΔ inf_le_right, GaussianFoundations.excess_of_ge₂ inf_le_right, S.len_fil f.mem (f.pos.le.trans w0) w1,
      S.len_ker f.mem (f.ok th e) ((f.mass_le th e).trans w0) w1, sub_sub_cancel]
  unfold valAt
  rw [gap_eq_sum (fun _ _ => le_cond) (fun e _ => (S.slot_ker_inf_filtration f th hΔ w0 w1 e).cond_le _)]
  · simp only [(S.slot_ker_inf_filtration f th hΔ w0 w1 _).gap_top, m, ← f.sum_mass (t := t) th, mass_testElement]
    rw [← mul_sum, ← card_mul_expect, sum_const, nsmul_eq_mul]; ring
  · simp only [m]
    exact S.onto f.mem hω hΔ (f.family th _) (f.inPeriod th C w0) (f.pos.le.trans w0) w1

theorem gap_val {q : Nat.Primes} (f' : Fine A cost q ε) {Z : ℕ × G → W.Flag Ω} (C : Finset G) (H0 : 0 ≤ H) (hN : S.ht N ≤ .ofReal H)
    (ob : ∀ e ∈ bandGroupPairs G q ε, S.Obeys N p ε (probe q ε t h e) (Z e) β) (w0 : ε ≤ w) (w1 : w ≤ 1) :
    GaussianFoundations.exc (N ⊓ S.fil p w) ((range (bands q ε) ×ˢ C).inf fun e => S.val p w (probe q ε t h e) (step (Z e) (w + β))) ≤
      bands q ε * (H / (ε * exp t)) + 20 * ε * (h * logPrime q * (#C / Fintype.card G)) := by
  have := f.pos; have := f'.mesh_pos; have := f.h_pos th
  rw [inf_product_left, ← f'.sum_mass (t := t) th, sum_product, mul_sum,
    show bands q ε * (H / (ε * exp t)) = ∑ _ ∈ range (bands q ε), H / (ε * exp t) by simp, ← sum_add_distrib]
  refine (gap_le_sum ..).trans (sum_le_sum fun k hk => ?_)
  simp only [mass_testElement, sum_const, nsmul_eq_mul]
  set N₁ := N ⊓ S.fil p w
  set ν := exp (t + k * mesh q ε)
  set μ := h * mesh q ε / Fintype.card G
  obtain ⟨N', le, le', b⟩ : ∃ N' ≤ N₁, (N' ≤ C.inf fun σ => S.val p w (probe q ε t h (k, σ)) (step (Z (k, σ)) (w + β))) ∧
      S.ht N' + .ofReal (ε * ν * GaussianFoundations.exc N₁ N') ≤ .ofReal (H + #C * (μ * ν * (20 * ε ^ 2))) := by
    induction C using Finset.cons_induction with
    | empty =>
      refine ⟨N₁, le_rfl, by simp, ?_⟩
      simpa using (S.ht_inf_le _ _).trans (by simpa [S.ht_fil f.mem (f.pos.le.trans w0) w1] using hN)
    | cons σ C _ ih =>
      obtain ⟨N₂, l, l', b⟩ := ih
      obtain ⟨N₃, m, m', c⟩ := ob (k, σ) (mem_product.2 ⟨hk, mem_univ _⟩) w w0 w1 N₂ l
      refine ⟨N₃, m.trans l, by rw [inf_cons]; exact le_inf m' (m.trans l'), ?_⟩
      rw [mass_testElement] at c
      change _ + ENNReal.ofReal (ε * ν * _) ≤ _ + ENNReal.ofReal (μ * ν * _) at c
      grw [GaussianFoundations.excess_triangle₄ N₁ N₂ N₃, add_comm (GaussianFoundations.exc _ _), mul_add, ENNReal.ofReal_add_le, ← add_assoc, c, add_right_comm, b,
        ← ENNReal.ofReal_add (by positivity) (by positivity)]
      exact ENNReal.ofReal_le_ofReal (le_of_eq (by simp; ring))
  have b := (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 (le_add_self.trans b)
  refine (FiniteCoverTheory.Flags.excess_anti_right _ le').trans (((le_div_iff₀' (by positivity)).2 b).trans ?_)
  rw [add_div]
  refine add_le_add ?_ (le_of_eq (by have : 0 < ν := exp_pos _; field_simp))
  gcongr
  exact exp_le_exp.2 (le_add_of_nonneg_right (by positivity))

theorem exc_sp_val_le (hΔ : 0 < Δ) (w0 : ε ≤ w) (w1 : w ≤ 1) (s : Finset (ℕ × G)) (Z : ℕ × G → W.Flag Ω) (u : ℝ) (N : S.V) :
    GaussianFoundations.exc (S.sp ω Δ N) (s.inf fun e => S.valAt ω Δ p w (probe p ε t h e) (step ((W.red ω Δ).flag (Z e)) u)) ≤
      GaussianFoundations.exc N (s.inf fun e => S.val p w (probe p ε t h e) (step (Z e) u)) :=
  (FiniteCoverTheory.Flags.excess_anti_right _ (Finset.le_inf fun _ he => ((S.sp ω Δ).mono (inf_le he)).trans (S.specialise_val_eq_valAt f th hΔ w0 w1 ..).le)).trans
    (S.exc_sp_le_of_pos hΔ _ _)

end

def Under (ω : W.Place) (Δ : ℝ) (p : Nat.Primes) (ε t h y : ℝ) (X : S.R ω Δ) (Y : ℕ × G → (W.R ω Δ).Flag Ω) (β err : ℝ) : Prop :=
  ∀ (i : ℕ) w, w = y - i * pitch p ε → ε ≤ w → w ≤ 1 → GaussianFoundations.exc (X ⊓ S.sp ω Δ (S.fil p w))
    ((bandGroupPairs G p ε).inf fun e => S.valAt ω Δ p w (probe p ε t h e) (step (Y e) (w + β))) ≤ pitch p ε * err

def Tight (ω : W.Place) (Δ : ℝ) (p : Nat.Primes) (ε y : ℝ) (N : S.V) : Prop :=
  ∀ (i : ℕ) w, w = y - i * pitch p ε → ε ≤ w → w ≤ 1 → S.loss Δ N (S.fil p w) ω ≤ pitch p ε * ε

variable {S} {y err err' : ℝ} {X X' : S.R ω Δ} {Y Y' : ℕ × G → (W.R ω Δ).Flag Ω} (f : Fine A cost p ε)
include f

theorem tight_of_neutral (hΔ : 0 < Δ) (hN : S.ht N = 0) : S.Tight ω Δ p ε y N := fun _ w _ w0 w1 => by
  rw [loss, S.neutral ω hΔ hN (S.ht_fil f.mem (f.pos.le.trans w0) w1), sub_self]
  exact (mul_pos f.pitch_pos f.pos).le

theorem mostly_tight (hΔ : 0 < Δ) (hN : S.ht N ≤ .ofReal (Δ * ε ^ 13)) (z : H = 0 → S.ht N = 0) :
    Mostly W p ε⁻¹ H fun ω => S.Tight ω Δ p ε 1 N := by
  have := f.pos; have a0 := f.pitch_pos
  let n := ⌊1 / pitch p ε⌋₊
  have hn : n * pitch p ε ≤ 1 := (le_div_iff₀ a0).1 (Nat.floor_le (by positivity))
  have fil (i) (hi : i ∈ range n) : S.ht (S.fil p (1 - i * pitch p ε)) = 0 := by
    have : (i : ℝ) ≤ n := mod_cast (mem_range.1 hi).le
    exact S.ht_fil f.mem (by nlinarith) (sub_le_self _ (by positivity))
  refine (mostly_le (H := H) (ε := ε) (e := fun ω => ∑ i ∈ range n, S.loss Δ N (S.fil p (1 - i * pitch p ε)) ω)
    (Finset.measurable_sum _ fun i _ => S.measurable_loss hΔ _ _) hΔ (mul_pos a0 f.pos) ?_ ?_).mono (by positivity) le_rfl id ?_
  · simp only [mul_sum, ENNReal.ofReal_sum_of_nonneg fun _ _ => mul_nonneg hΔ.le (S.loss_nonneg hΔ _ _ _)]
    rw [lintegral_finsetSum _ fun i _ => ((S.measurable_loss hΔ _ _).const_mul Δ).ennreal_ofReal]
    refine (sum_le_card_nsmul _ _ (.ofReal (Δ * ε ^ 13)) fun i hi =>
      (le_add_self.trans (S.det p _ _ hΔ)).trans (by rwa [fil i hi, add_zero])).trans ?_
    rw [← ENNReal.ofReal_nsmul, card_range, nsmul_eq_mul]
    refine ENNReal.ofReal_le_ofReal (le_of_mul_le_mul_right ?_ a0)
    have : ε ^ 13 ≤ pitch p ε ^ 2 * ε ^ 2 := by
      grw [← f.le_pitch]; linarith [f.pow_lt (a := 13) (b := 12)]
    linarith [mul_le_mul_of_nonneg_left this hΔ.le, mul_le_mul_of_nonneg_left hn (show 0 ≤ Δ * ε ^ 13 by positivity)]
  · exact fun h ω => sum_eq_zero fun i hi => sub_eq_zero.2 (S.neutral ω hΔ (z h) (fil i hi))
  · rintro ω - le i _ rfl w0 -
    refine le_trans (single_le_sum (f := fun i : ℕ => S.loss Δ N (S.fil p (1 - i * pitch p ε)) ω)
      (fun _ _ => S.loss_nonneg hΔ _ _ _) (mem_range.2 (Nat.le_floor ((le_div_iff₀ a0).2 ?_)))) le
    push_cast; linarith [f.pitch_le]

variable (th : Thick ε h)
include th

theorem Tight.under' {Z Z' : ℕ × G → W.Flag Ω} {N' : S.V} (ti : S.Tight ω Δ p ε y N') (hΔ : 0 < Δ)
    (hN : S.ht N ≤ .ofReal (ε ^ 11 * exp t)) (ob : ∀ e ∈ bandGroupPairs G p ε, S.Obeys N p ε (probe p ε t h e) (Z e) β)
    (le : ∀ w, ε ≤ w → w ≤ 1 →
      GaussianFoundations.exc (N' ⊓ S.fil p w) ((bandGroupPairs G p ε).inf fun e => S.val p w (probe p ε t h e) (step (Z' e) (w + β))) ≤
      GaussianFoundations.exc (N ⊓ S.fil p w) ((bandGroupPairs G p ε).inf fun e => S.val p w (probe p ε t h e) (step (Z e) (w + β)))) :
    S.Under ω Δ p ε t h y (S.sp ω Δ N') (fun e => (W.red ω Δ).flag (Z' e)) β (22 * ε) := by
  intro i w e w0 w1
  have := f.pos
  have a := (S.exc_sp_val_le (ω := ω) f th hΔ w0 w1 ..).trans
    ((le w w0 w1).trans (S.gap_val f th f univ (by positivity) hN ob w0 w1))
  have b := (S.loss_eq hΔ ..).ge.trans (ti i w e w0 w1)
  refine ((GaussianFoundations.excess_triangle₄ ..).trans (add_le_add b a)).trans ?_
  rw [card_univ, div_self (by positivity), show ε ^ 11 * exp t / (ε * exp t) = ε ^ 10 by field_simp, pitch]
  have P := logPrime_pos p
  linarith [mul_le_mul_of_nonneg_right f.bands_le (pow_pos f.pos 8).le, mul_le_mul_of_nonneg_right th.2 (mul_pos f.pos P).le,
    mul_le_mul_of_nonneg_right (f.pow_le (a := 8) (b := 7)) P.le, show 0 ≤ ε ^ 7 * logPrime p by positivity,
    show 0 ≤ ε ^ 6 * logPrime p by positivity]

theorem Tight.under {Z : ℕ × G → W.Flag Ω} (ti : S.Tight ω Δ p ε y N) (hΔ : 0 < Δ) (hN : S.ht N ≤ .ofReal (ε ^ 11 * exp t))
    (ob : ∀ e ∈ bandGroupPairs G p ε, S.Obeys N p ε (probe p ε t h e) (Z e) β) :
    S.Under ω Δ p ε t h y (S.sp ω Δ N) (fun e => (W.red ω Δ).flag (Z e)) β (22 * ε) :=
  ti.under' f th hΔ hN ob fun _ _ _ => le_rfl

theorem Under.inf (u : S.Under ω Δ p ε t h y X Y β err) (u' : S.Under ω Δ p ε t h y X' Y' β err') (hΔ : 0 < Δ) :
    S.Under ω Δ p ε t h y (X ⊓ X') (fun e => Y e ⊓ Y' e) β (err + err') := by
  intro i w e w0 w1
  rw [mul_add, inf_inf_distrib_right]
  refine (FiniteCoverTheory.Flags.excess_anti_right _ (Finset.le_inf fun x hx => ?_)).trans
    ((GaussianFoundations.excess_inf_inf ..).trans (add_le_add (u i w e w0 w1) (u' i w e w0 w1)))
  rw [step_inf]
  exact (inf_le_inf (inf_le hx) (inf_le hx)).trans ((S.slot_ker_inf_filtration f th hΔ w0 w1 x).cond_inf _ _).ge

theorem Under.count (u : S.Under ω Δ p ε t h y X Y β err) (hω : W.char ω = p) (hΔ : 0 < Δ) (le : Δ ≤ ε ^ 7 * exp t)
    (e0 : 0 ≤ err) {x : ℝ} (x0 : 0 ≤ x) (xy : x ≤ y) (y1 : y ≤ 1) :
    𝔼 e ∈ bandGroupPairs G p ε, prim (Y e) (y + β) - 𝔼 e ∈ bandGroupPairs G p ε, prim (Y e) (x + β) ≤
      GaussianFoundations.exc (S.sp ω Δ (S.fil p y)) X - GaussianFoundations.exc (S.sp ω Δ (S.fil p x)) X + err + 5 * ε := by
  have := f.pos; have a0 := f.pitch_pos; have one := (W.R ω Δ).total_eq Ω
  refine (telescope (Ψ := fun u => 𝔼 e ∈ bandGroupPairs G p ε, prim (Y e) (u + β)) (col := fun u => GaussianFoundations.exc (S.sp ω Δ (S.fil p u)) X)
    (e := err + 2 * ε) a0 (by positivity) f.pos.le xy (by linarith)
    (fun a b l => expect_le_expect fun e _ => prim_mono one _ (by linarith)) (fun a b l => ?_)
    (fun u a b => FiniteCoverTheory.Flags.excess_mono_left ((S.sp ω Δ).mono (S.fil_mono f.mem x0 a (b.trans y1))) _) fun i hi => ?_).trans
    (by linarith [f.pitch_le])
  · rw [← expect_sub_distrib]
    exact expect_le f.nonempty fun e _ => (prim_lip _ (by linarith)).trans (by linarith)
  have w1 : y - i * pitch p ε ≤ 1 := (sub_le_self _ (by positivity)).trans y1
  have b := u i _ rfl (by linarith) w1
  generalize y - i * pitch p ε = w at *
  have w0 : ε ≤ w := by linarith
  have c := S.gap_valAt (t := t) f th hω hΔ w0 w1 univ fun e => step (Y e) (w + β)
  rw [card_univ, div_self (by positivity), ← bandGroupPairs] at c
  simp only [← tail_eq] at c
  set K := (bandGroupPairs G p ε).inf fun e => S.valAt ω Δ p w (probe p ε t h e) (step (Y e) (w + β))
  have lo : S.sp ω Δ (S.fil p (w - pitch p ε)) ≤ K := Finset.le_inf fun e _ =>
    (S.vanish f.mem hω (f.ok th e) hΔ (by linarith) w1 (by simpa [probe] using (f.depth th le e.1).2)).trans le_cond
  have hi : K ≤ S.sp ω Δ (S.fil p w) := let ⟨e, he⟩ := f.nonempty (G := G)
    (inf_le he).trans ((S.slot_ker_inf_filtration f th hΔ w0 w1 e).cond_le _)
  have d := GaussianFoundations.excess_triangle₄ (X ⊓ S.sp ω Δ (S.fil p w)) K (S.sp ω Δ (S.fil p (w - pitch p ε)))
  rw [GaussianFoundations.excess_of_ge₂ lo, GaussianFoundations.excess_eq_rank_sub_rank_inf₂ _ (S.sp ω Δ _), inf_assoc, inf_of_le_right (lo.trans hi)] at d
  rw [GaussianFoundations.excess_of_ge₂ hi] at c
  have s : 𝔼 e ∈ bandGroupPairs G p ε, prim (Y e) (w + pitch p ε + β) - 𝔼 e ∈ bandGroupPairs G p ε, prim (Y e) (w + β) ≤
      pitch p ε * 𝔼 e ∈ bandGroupPairs G p ε, tail (Y e) (w + β) := by
    rw [← expect_sub_distrib, mul_expect]
    exact expect_le_expect fun e _ => (prim_sub_le _ (by linarith)).trans_eq (by ring)
  have t1 : 𝔼 e ∈ bandGroupPairs G p ε, tail (Y e) (w + β) ≤ 1 := expect_le f.nonempty fun _ _ => tail_le_one ..
  have t0 : 0 ≤ 𝔼 e ∈ bandGroupPairs G p ε, tail (Y e) (w + β) := expect_nonneg fun _ _ => tail_nonneg one ..
  have m : pitch p ε - h * logPrime p ≤ 2 * ε * pitch p ε := by
    have := logPrime_pos p
    rw [pitch]; nlinarith [th.1, pow_pos f.pos 7]
  simp only [GaussianFoundations.excess_eq_rank_sub_rank_inf₂ _ X, inf_comm _ X]
  linarith [mul_le_mul m t1 t0 (by positivity)]

theorem Under.mean_le (u : S.Under ω Δ p ε t h 1 X Y β err) (hω : W.char ω = p) (hΔ : 0 < Δ) (le : Δ ≤ ε ^ 7 * exp t)
    (e0 : 0 ≤ err) (β0 : 0 ≤ β) (cap : ∀ e, (Y e ∈ Set.Icc (GaussianFoundations.Flag.const (-1)) (GaussianFoundations.Flag.const 0))) :
    𝔼 e ∈ bandGroupPairs G p ε, -GaussianFoundations.Flag.mean (Y e) ≤ 1 - GaussianFoundations.rk X + β + err + 5 * ε := by
  have a := u.count f th hω hΔ le e0 le_rfl zero_le_one le_rfl
  have b : 𝔼 e ∈ bandGroupPairs G p ε, prim (Y e) (0 + β) ≤ 0 + β := expect_le f.nonempty fun e _ => prim_le_self (cap e) _
  have c : GaussianFoundations.exc (S.sp ω Δ (S.fil p 1)) X = 1 - GaussianFoundations.rk X := by
    rw [S.fil_one f.mem, GaussianFoundations.excess_of_ge₂ (le_top.trans (S.sp ω Δ).top.ge), S.rk_sp_of_pos hΔ, len_top, S.total_eq]
  simp only [prim_of_one_le ((W.R ω Δ).total_eq Ω) (cap _) (le_add_of_nonneg_right β0)] at a
  linarith [GaussianFoundations.exc_nonneg (S.sp ω Δ (S.fil p 0)) X]

theorem Under.close (u : S.Under ω Δ p ε t h 1 X Y β (22 * ε)) (u' : S.Under ω Δ p ε t h 1 X' Y' β (22 * ε))
    (hω : W.char ω = p) (hΔ : 0 < Δ) (le : Δ ≤ ε ^ 7 * exp t) (β0 : 0 ≤ β) (cap : ∀ e, (Y e ∈ Set.Icc (GaussianFoundations.Flag.const (-1)) (GaussianFoundations.Flag.const 0)))
    (cap' : ∀ e, (Y' e ∈ Set.Icc (GaussianFoundations.Flag.const (-1)) (GaussianFoundations.Flag.const 0))) (m : 𝔼 e ∈ bandGroupPairs G p ε, GaussianFoundations.Flag.mean (Y e) ≤ GaussianFoundations.rk X - 1)
    (m' : 𝔼 e ∈ bandGroupPairs G p ε, GaussianFoundations.Flag.mean (Y' e) ≤ GaussianFoundations.rk X - 1) :
    𝔼 e ∈ bandGroupPairs G p ε, dist₁ (Y e) (Y' e) ≤ 2 * (GaussianFoundations.exc X X' + β) + 98 * ε := by
  have a := (u.inf f th u' hΔ).mean_le f th hω hΔ le (by linarith [f.pos]) β0 fun e => FiniteCoverTheory.Flags.InCap.inf (cap e) (cap' e)
  have b (e) : dist₁ (Y e) (Y' e) = GaussianFoundations.Flag.mean (Y e) + GaussianFoundations.Flag.mean (Y' e) + 2 * -GaussianFoundations.Flag.mean (Y e ⊓ Y' e) := by
    rw [d1_eq, gap_eq, gap_eq, inf_comm]; ring
  simp only [b, expect_add_distrib, ← mul_expect, GaussianFoundations.excess_eq_rank_sub_rank_inf₂]
  linarith

omit th in
theorem Under.cross (u : S.Under ω Δ p ε t ((1 + ε) * ε ^ 5) y X Y β err) (hω : W.char ω = p) (hΔ : 0 < Δ)
    (le : Δ ≤ ε ^ 7 * exp t) {φ : GalQ} (hφ : (W.pri ω).IsFrob φ) (j : ℕ) :
    S.Under ω Δ p ε (t + j * logPrime p) (ε ^ 5) y X (fun e => Y (e.1, r φ ^ j * e.2)) β err := by
  intro i w e w0 w1
  refine (FiniteCoverTheory.Flags.excess_anti_right _ (Finset.le_inf fun x hx => ?_)).trans (u i w e w0 w1)
  refine (inf_le (b := (x.1, r φ ^ j * x.2)) (by simpa [bandGroupPairs] using hx)).trans (cond_mono ?_ le_rfl)
  refine S.cross_fil f.mem hω hφ hΔ ⟨f.ok f.thick _, f.ok f.thin _, ⟨j, ?_, ?_, by simp [probe]⟩, hΔ.le, ?_⟩
    ((f.h_mul' f.thick f.log).trans w0) w1
  · simp only [probe, Int.cast_natCast]; ring
  · simp only [probe, Int.cast_natCast]; ring
  · have : 0 ≤ j * logPrime p := by have := logPrime_pos p; positivity
    simp only [probe]
    rw [min_eq_left (by linarith)]
    exact (f.depth f.thin le x.1).1.trans_eq (by ring)

end Stage

theorem Fine.point (f : Fine A cost p ε) {g : ℝ → ℝ} {η x e : ℝ} (η0 : 0 < η) (η1 : η ≤ logPrime p) (pos : ∀ u, 0 ≤ g u)
    (near : ∀ u, 0 ≤ u → u ≤ η → x ≤ g u) (h : 𝔼 k ∈ range (bands p ε), g (k * mesh p ε) ≤ e) : x * η ≤ e * logPrime p := by
  have m := f.mesh_pos
  have e0 : 0 ≤ e := (expect_nonneg fun _ _ => pos _).trans h
  rcases le_total x 0 with x0 | x0
  · nlinarith
  have le : ⌈η / mesh p ε⌉₊ ≤ bands p ε := Nat.ceil_le.2 (by rwa [div_le_iff₀ m, f.bands_mul])
  have a := (card_nsmul_le_sum (range ⌈η / mesh p ε⌉₊) (fun k : ℕ => g (k * mesh p ε)) x fun k hk =>
    near _ (by positivity) ((lt_div_iff₀ m).1 (Nat.lt_ceil.1 (mem_range.1 hk))).le).trans
    (sum_le_sum_of_subset_of_nonneg (range_mono le) fun _ _ _ => pos _)
  rw [← card_mul_expect, card_range, card_range, nsmul_eq_mul] at a
  grw [h, ← Nat.le_ceil (η / mesh p ε), div_mul_eq_mul_div, div_le_iff₀ m] at a
  rw [← f.bands_mul]; linarith

end ShtukaTheory.Scaling
