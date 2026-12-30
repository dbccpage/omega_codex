import Gln.Motives.AbelianVarieties.Shtukas.Positivity.Cover.Sheaves.Cells
import Gln.Motives.AbelianVarieties.Shtukas.Positivity.Cover.Sheaves.Sections
import Gln.Motives.AbelianVarieties.Shtukas.Positivity.Cover.Sheaves.MeanOverPrimes
import Gln.Motives.AbelianVarieties.Shtukas.Average.Height
open scoped FiniteCoverTheory.Flags

set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
noncomputable section
namespace ShtukaTheory.Positive.Cover.Sheaves
open FiniteCoverTheory.Flags hiding dist_sq_eq gap_dil displ_second clip_apply₂ step_eq_top step_eq_bot inf_apply_le_add_apply gap_eq_integral d1_eq_integral len_eq_integral pair_eq_integral pair_indic Steps clamp quadrilateral d1_sq_le dist_sq_le_d1 dist_sq_eq_calls excess_add_add_le pair_supermodular dist_sq_clamp tendsto_truncation excess_map_add_independent_of_capped
open AbelianMotives.Flags MeasureTheory Set Filter
open AbelianMotives (Z kappa logPrime QGroup)
open ShtukaTheory.Scaling (step step_mono step_top)

variable {𝒲 : HeightedPlaceSystem} {X : Colours 𝒲} {k : ℕ} {p : Nat.Primes} {N : OpenNormalSubgroup GalQ} {S : Stage X k p N}
  {Ω : Type} [Finite Ω] [Nonempty Ω]

section Raise
variable {L : Type} [CompleteLattice L] [GaussianFoundations.RankLattice L] [CompleteSpace L] {y : GaussianFoundations.Flag L} {a u : ℝ}

def raise (y : GaussianFoundations.Flag L) (a : ℝ) : GaussianFoundations.Flag L := clip (GaussianFoundations.Flag.shift y a) (-1) 0

theorem cap_raise : raise y a ∈ Set.Icc (GaussianFoundations.Flag.const (-1)) (GaussianFoundations.Flag.const 0) := clip_mem_Icc_const _ (by norm_num)

theorem step_le_raise (h : 0 < u) : step y (u + a) ≤ step (raise y a) u := by
  simp only [step, raise, clip_apply_eq_ite, GaussianFoundations.Flag.shift_apply, neg_add']
  split_ifs <;> first | exact le_top | exact le_rfl | linarith

theorem d1_raise (one : GaussianFoundations.rk (⊤ : L) = 1) (h : y ∈ Set.Icc (GaussianFoundations.Flag.const (-1)) (GaussianFoundations.Flag.const 0)) (ha : 0 ≤ a) : dist₁ (raise y a) y ≤ a := by
  have l : y ≤ GaussianFoundations.Flag.shift y a := GaussianFoundations.Flag.le_shift _ ha
  have : dist₁ (raise y a) (clip y (-1) 0) ≤ dist₁ (GaussianFoundations.Flag.shift y a) y := distOne_clip_le ..
  rwa [FiniteCoverTheory.Flags.InCap.clip_eq_self_of_mem_Icc h, d1_of_ge l, GaussianFoundations.Flag.mean_shift, one, one_mul, add_sub_cancel_left] at this

theorem step_dil (h : 0 < a) : step ((a : ℝ) • y) u = step y (u / a) := by rw [step, GaussianFoundations.Flag.smul_apply _ h, neg_div, step]

theorem len_mem (one : GaussianFoundations.rk (⊤ : L) = 1) (h : y ∈ Set.Icc (GaussianFoundations.Flag.const (-1)) (GaussianFoundations.Flag.const 0)) : GaussianFoundations.Flag.mean y ∈ Icc (-1) 0 :=
  ⟨by simpa [one] using len_mono h.1, by simpa using len_mono h.2⟩

end Raise

variable (S) in
def lift (g : S.L.G) : X.Γ := (S.L.φ g, (S.L.κ g).out)

theorem lifts_lift (g) : S.Lifts g (lift S g) := ⟨rfl, (Quotient.out_eq _).symm⟩

theorem lifts_conj {g g' γ γ'} (h : S.Lifts g γ) (h' : S.Lifts g' γ') (e : ℕ) : S.Lifts (g ^ e * g' * g⁻¹) (γ ^ e * γ' * γ⁻¹) := by
  simp [Stage.Lifts, h.1, h.2, h'.1, h'.2]

theorem simple_eq {α : Type*} {C : X.Γ → α} (h : X.Simple N.toSubgroup C) {θ θ' : X.Γ} (a : θ.1 = θ'.1)
    (b : (θ.2 : GalQ ⧸ N.toSubgroup) = θ'.2) : C θ = C θ' := by
  have := h.level θ.1 θ.2 _ (QuotientGroup.eq.1 b)
  rw [mul_inv_cancel_left] at this
  exact this.symm.trans (by rw [a])

structure Setup (M : StageLattice S Ω) (C : ℝ → X.Γ → 𝒲.Flag Ω) (e n : ℕ) (D : Set ℝ) (x : ℝ → ℝ) (δ ρ₀ H' : ℝ) where
  window : ∀ ξ ∈ D, X.q₀ < x ξ ∧ ∑ q ∈ win (x ξ), wt q ≤ 1 / 2 + δ
  B : Fin n → ℝ → X.G → GalQ ⧸ N.toSubgroup → Prop
  measurable (i u σ) : MeasurableSet {γ | B i u γ σ}
  unique {i j u γ σ} : B i u γ σ → B j u γ σ → i = j
  pt : Fin n → ℝ × X.Γ
  close {i u} {θ : X.Γ} : 0 < u → B i u θ.1 θ.2 → dist₁ (C (pt i).1 (pt i).2) (C u θ) ≤ δ
  μ : Fin n → ℝ
  μ' : Fin n → ℝ
  nonneg (i) : 0 ≤ μ i
  le (i) : μ' i ≤ μ i
  sum_le : ∑ i, μ i ≤ 1 / 2 + δ
  le_sum : 1 / 2 - δ ≤ ∑ i, μ' i
  K : Fin n → ℝ → M.V
  curve (i) : M.Curve (K i) (μ i) H'
  seen : Fin n → Z S.L.G → ℝ
  seen_le (i) (z : Z S.L.G) : z.t ∈ D → seen i z ≤ ∑ q ∈ win (x z.t), wt q * (S.law q).real
    {y | B i (q.val / x z.t) (S.L.φ (z.g ^ e * S.g q y * z.g⁻¹)) (S.L.κ (z.g ^ e * S.g q y * z.g⁻¹))}
  mean (i ξ) : Ico ξ (ξ + logPrime p) ⊆ D → IntegrableOn (seen i) (S.L.period p ξ) (kappa S.L.G) ∧
    logPrime p * μ' i ≤ ∫ z in S.L.period p ξ, seen i z ∂kappa S.L.G
  vanish (i) {z : Z S.L.G} {q V h w u} : z.t ∈ D → q ∈ win (x z.t) → MeasurableSet V → (∀ y ∈ V, S.L.Near (2 * ρ₀) y z) →
    h ∈ Ioc 0 (ρ₀ ^ 2) → w ∈ Icc δ 1 → 0 < u → u + δ ≤ 1 → ∀ᵐ y ∂S.law q,
    B i (q.val / x z.t) (S.L.φ (z.g ^ e * S.g q y * z.g⁻¹)) (S.L.κ (z.g ^ e * S.g q y * z.g⁻¹)) →
    M.sp y (Real.exp z.t * wt q * u) (K i (u + δ) ⊓ M.fil w) ≤ M.sp y (Real.exp z.t * wt q * u) (M.kf h V w)

theorem kappa_band_eq_volume (G : QGroup) {J : Set ℝ} (h : MeasurableSet J) : kappa G {z | z.t ∈ J} = volume J :=
  AbelianMotives.kappa_time.measure_preimage h.nullMeasurableSet

theorem kappa_period (ξ) : kappa S.L.G (S.L.period p ξ) = .ofReal (logPrime p) :=
  (kappa_band_eq_volume _ measurableSet_Ico).trans (by simp)

theorem log_pos (q : Nat.Primes) : 0 < logPrime q := Real.log_pos (mod_cast q.2.one_lt)

namespace Setup
variable {M : StageLattice S Ω} {C : ℝ → X.Γ → 𝒲.Flag Ω} {e n : ℕ} {D : Set ℝ} {x : ℝ → ℝ} {δ ρ₀ H' R ε' H ε ρ : ℝ}
  (U : Setup M C e n D x δ ρ₀ H')

def mark (i : Fin n) : 𝒲.Flag Ω := C (U.pt i).1 (U.pt i).2

open Classical in
def pick (b : Fin n → Prop) : 𝒲.Flag Ω := if h : ∃ i, b i then raise (U.mark h.choose) (5 * δ) else 0

theorem pick_eq {i u γ σ} (h : U.B i u γ σ) : U.pick (U.B · u γ σ) = raise (U.mark i) (5 * δ) := by
  have k : ∃ i, U.B i u γ σ := ⟨i, h⟩
  simp only [pick, k, ↓reduceDIte, U.unique k.choose_spec h]

def cores (γ : X.Γ) (u : ℝ) (θ : X.Γ) (i : Fin n) : Prop := U.B i u (γ ^ e * θ * γ⁻¹).1 (γ ^ e * θ * γ⁻¹).2

def fibre (z : Z S.L.G) : 𝒲.Flag Ω := X.mean (x z.t) (Real.exp z.t) fun u θ => U.pick (U.cores (lift S z.g) u θ)

theorem ae_cores {z : Z S.L.G} (hz : z.t ∈ D) {q} (h : q ∈ win (x z.t)) : ∀ᵐ y ∂S.law q, ∀ u i,
    U.cores (lift S z.g) u (X.lab (S.pl y)) i ↔
      U.B i u (S.L.φ (z.g ^ e * S.g q y * z.g⁻¹)) (S.L.κ (z.g ^ e * S.g q y * z.g⁻¹)) := by
  filter_upwards [S.frob q (large_of_mem (U.window _ hz).1.le (mem_window_iff₂.1 h))] with y k u i
  have := lifts_conj (lifts_lift z.g) (γ' := X.lab (S.pl y)) k e
  rw [this.1, this.2, cores]

variable (me : X.Means) (hC : SingleIndex.Marks X R ε' H C) (si : ∀ u, X.Simple N.toSubgroup (C u))

include si in
theorem simple_cores (γ u) : X.Simple N.toSubgroup (U.cores γ u) := by
  refine Colours.Simple.translate (C := fun θ i => U.B i u θ.1 θ.2) ⟨(si 0).normal, (si 0).isOpen, (si 0).unram,
    fun _ σ τ h => by simp only [QuotientGroup.mk_mul_of_mem σ h], toFinite _, fun σ a => ?_⟩ _ _
  exact (measurable_pi_iff.2 fun i => (U.measurable i u σ).mem) (measurableSet_singleton a)

theorem cap_pick (b) : U.pick b ∈ Set.Icc (GaussianFoundations.Flag.const (-1)) (GaussianFoundations.Flag.const 0) := by
  unfold pick
  split_ifs
  exacts [cap_raise, ⟨(anchor_mono (by norm_num : (-1 : ℝ) ≤ 0)).trans (by simp), by simp⟩]

set_option maxHeartbeats 1000000 in
include me hC si in
theorem exists_fibres (δ0 : 0 < δ) (small : 100 * δ ≤ ε) (ε1 : ε ≤ 1) :
    ∃ Φ : Fibres S (fun ξ γ => X.mean (x ξ) (Real.exp ξ) fun u θ => C u (γ ^ e * θ * γ⁻¹)) D ε,
      Φ.y = U.fibre ∧ Φ.c = ∑ i, U.μ i * -GaussianFoundations.Flag.mean (U.mark i) := by
  classical
  let a (i) := 1 - GaussianFoundations.Flag.mean (U.mark i) - 11 * δ
  have lm (i) : GaussianFoundations.Flag.mean (U.mark i) ∈ Icc (-1) 0 := len_mem (𝒲.total_eq Ω) (hC.cap ..)
  have a0 (i) : 0 ≤ a i := by linarith [(lm i).2]
  refine ⟨⟨U.fibre, ∑ i, U.μ i * -GaussianFoundations.Flag.mean (U.mark i), fun z => 1 / 2 + δ - ∑ i, a i * U.seen i z, fun z hz => ?_, fun z γ hz l => ?_, fun ξ h => ?_⟩, rfl, rfl⟩
  · exact cap_mean me (U.window _ hz).1.le (Real.exp_pos _) (fun u => (U.simple_cores si _ u).comp _) S
      (fun _ _ => U.cap_pick _) (by linarith [(U.window _ hz).2])
  · obtain ⟨x0, w⟩ := U.window _ hz
    have l' := lifts_lift (S := S) z.g
    refine (mean_le S me x0.le (Real.exp_pos _) (fun u => (U.simple_cores si (lift S z.g) u).comp U.pick)
      (fun u => (si u).translate _ _)
      (fun u => (U.simple_cores si (lift S z.g) u).comp fun b => 1 - ∑ i, a i * if b i then 1 else 0) fun q _ θ => ?_).trans ?_
    · rw [simple_eq (si _) (θ := γ ^ e * θ * γ⁻¹) (θ' := lift S z.g ^ e * θ * (lift S z.g)⁻¹)
        (by simp [← l.1, ← l'.1]) (by simp [← l.2, ← l'.2])]
      by_cases h : ∃ i, U.cores (lift S z.g) (q.val / x z.t) θ i
      · obtain ⟨i, h⟩ := h
        rw [show U.pick (U.cores _ _ θ) = _ from U.pick_eq h, Finset.sum_eq_single_of_mem i (by simp) fun j _ ne => by
          simp [show ¬U.cores (lift S z.g) (q.val / x z.t) θ j from fun k => ne (U.unique k h)]]
        have u : dist₁ (U.mark i) _ ≤ δ := U.close (div_pos (prime_pos q) ((Nat.cast_nonneg _).trans_lt x0)) h
        have v := d1_raise (y := U.mark i) (𝒲.total_eq Ω) (hC.cap ..) (by positivity : 0 ≤ 5 * δ)
        grw [d1_triangle _ (U.mark i), u, v]
        simp only [h, ↓reduceIte, a]
        linarith [(abs_le.1 ((GaussianFoundations.Flag.abs_mean_sub_le _ _).trans v)).2]
      · have c := hC.cap (q.val / x z.t) (lift S z.g ^ e * θ * (lift S z.g)⁻¹)
        simp only [pick, h, ↓reduceDIte]
        rw [d1_of_ge (c.2.trans (by simp))]
        simpa [not_exists.1 h, neg_le] using (len_mem (𝒲.total_eq Ω) c).1
    · refine le_trans ?_ (sub_le_sub w (Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (U.seen_le i z hz) (a0 i)))
      simp only [Finset.mul_sum]
      rw [Finset.sum_comm, ← Finset.sum_sub_distrib]
      refine (Finset.sum_congr rfl fun q m => ?_).le
      have int (g : _ → ℝ) := integrable_simple (S := S) ((U.simple_cores si (lift S z.g) (q.val / x z.t)).comp g) q
      rw [integral_sub (integrable_const _) (int fun b => ∑ i, a i * if b i then 1 else 0),
        integral_finsetSum _ fun i _ => int fun b => a i * if b i then 1 else 0, mul_sub, Finset.mul_sum]
      refine congrArg₂ _ (by simp) (Finset.sum_congr rfl fun i _ => ?_)
      rw [integral_const_mul, mul_left_comm]
      congr 2
      exact (integral_indicator_one ((measurePreserving_pl S q).measurable ((U.simple_cores si (lift S z.g) (q.val / x z.t)).measurableSet_simple_colour (· i)))).trans
        (measureReal_congr ((U.ae_cores hz m).mono fun y k => propext (k _ i)))
  · have c : IntegrableOn (fun _ => 1 / 2 + δ) (S.L.period p ξ) (kappa S.L.G) := integrableOn_const (by simp [kappa_period])
    have j (i) (_ : i ∈ Finset.univ) := (U.mean i ξ h).1.const_mul (a i)
    refine ⟨c.sub (integrable_finsetSum _ j), ?_⟩
    rw [integral_sub c (integrable_finsetSum _ j), integral_finsetSum _ j, setIntegral_const, Measure.real, kappa_period,
      ENNReal.toReal_ofReal (log_pos p).le, smul_eq_mul]
    have : ∑ i, logPrime p * (U.μ i * -GaussianFoundations.Flag.mean (U.mark i) + ((2 - 11 * δ) * U.μ' i - U.μ i)) ≤
        ∑ i, ∫ z in S.L.period p ξ, a i * U.seen i z ∂kappa S.L.G := Finset.sum_le_sum fun i _ => by
      have := a0 i
      grw [integral_const_mul, ← (U.mean i ξ h).2, mul_left_comm]
      exact mul_le_mul_of_nonneg_left (by simp only [a]; nlinarith [U.le i, (lm i).1]) (log_pos p).le
    simp only [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_sub_distrib] at this
    grw [← this, ← mul_sub]
    exact mul_le_mul_of_nonneg_left (by
      linarith [mul_le_mul_of_nonneg_left U.le_sum (by linarith : 0 ≤ 2 - 11 * δ), U.sum_le, sq_nonneg δ]) (log_pos p).le

variable {Y : M.V} {B : ℝ} (so : Solves M U.μ U.K U.mark B δ Y) (δ0 : 0 < δ)
include hC so δ0

theorem obeys {z : Z S.L.G} {V h w} (hz : z.t ∈ D) (mV : MeasurableSet V) (near : ∀ y ∈ V, S.L.Near (2 * ρ₀) y z)
    (hh : h ∈ Ioc 0 (ρ₀ ^ 2)) (hw : w ∈ Icc δ 1) (q) {u : ℝ} (hu : 0 < u) : ∀ᵐ y ∂S.law q, M.sp y u (Y ⊓ M.fil w) ≤
      M.sp y u (M.kf h V w ⊔ M.right (step (depths X (x z.t) (Real.exp z.t)
        (fun u θ => U.pick (U.cores (lift S z.g) u θ)) (S.pl y)) u)) := by
  have top (y : S.Pl q) {Z : 𝒲.L Ω} (e : Z = ⊤) : M.sp y u (Y ⊓ M.fil w) ≤ M.sp y u (M.kf h V w ⊔ M.right Z) :=
    (M.sp y u).mono (by simp [e])
  have zero {u : ℝ} (h : 0 < u) : step (0 : 𝒲.Flag Ω) u = ⊤ := by simp [step, GaussianFoundations.Flag.zero_apply, h.le]
  by_cases m : q ∈ win (x z.t)
  swap
  · exact .of_forall fun y => top y (by simp only [depths, char_stagePlace_eq_val, mt mem_window_iff₂.2 m, ↓reduceIte, zero hu])
  have d0 := mul_pos (Real.exp_pos z.t) (wt_pos q)
  obtain ⟨v, hv, rfl⟩ : ∃ v > 0, u = Real.exp z.t * wt q * v := ⟨_, div_pos hu d0, (mul_div_cancel₀ _ d0.ne').symm⟩
  simp only [depths, char_stagePlace_eq_val, mem_window_iff₂.1 m, ↓reduceIte, ← wt.eq_1, step_dil d0, mul_div_cancel_left₀ _ d0.ne']
  filter_upwards [U.ae_cores hz m, ae_all_iff.2 fun i => eventually_imp_distrib_left.2 (U.vanish i hz m mV near hh hw hv)] with y a b
  by_cases ex : ∃ i, U.cores (lift S z.g) (q.val / x z.t) (X.lab (S.pl y)) i
  swap
  · exact top y (by simp only [pick, ex, ↓reduceDIte, zero hv])
  obtain ⟨i, c⟩ := ex
  rw [show U.pick (U.cores _ _ _) = _ from U.pick_eq c]
  refine le_trans ?_ ((M.sp y _).mono (sup_le_sup_left (OrderHomClass.mono M.right (step_le_raise hv)) _))
  rcases le_total 1 (v + δ) with l | l
  · exact top y (step_top (hC.cap ..) (by linarith))
  have L := (U.curve i).left (v + δ)
  have := so.le i (v + δ) (by positivity)
  rw [show v + δ + 4 * δ = v + 5 * δ by ring] at this
  refine ((M.sp y _).mono ((inf_le_inf_right _ this).trans (sup_inf_le M L (M.left_fil w) _))).trans ?_
  rw [sp_sup_right_eq M _ _ (M.left_inf L (M.left_fil w)), sp_sup_right_eq M (T := M.kf h V w) _ _ (M.left_inf (M.left_ker ..) (M.left_fil w))]
  exact sup_le_sup_right (b i l ((a ..).1 c)) _

set_option maxHeartbeats 1000000 in
include si in
theorem sections {Y₀} (Φ : Fibres S Y₀ D ε) (ey : Φ.y = U.fibre) (ec : Φ.c = ∑ i, U.μ i * -GaussianFoundations.Flag.mean (U.mark i)) (small : δ ≤ ε)
    (ε1 : ε ≤ 1) (ρ0 : 0 < ρ) (ρ1 : ρ ≤ ρ₀) (ρε : 1000 * ρ₀ ≤ ε) (ρE : ρ₀ * S.L.E ≤ 1) {B' : ℝ} (B0 : 0 ≤ B')
    (hB : 4 * B ≤ ε * B') : Φ.Sections M ρ B' Y := by
  have ε0 := δ0.trans_le small
  refine ⟨so.ht.trans (ENNReal.ofReal_le_ofReal (by nlinarith)), by linarith [so.corank], fun {m} z {ξ η h w} hz hη hh hw => ?_⟩
  have E0 : 0 < S.L.E := by linarith [S.L.two_le]
  have ρ2 : ρ ≤ 1 := by linarith
  have η0 := hη.1
  have ηρ : η * ρ ≤ ρ := mul_le_of_le_one_left ρ0.le hη.2
  have h1 : h ≤ ρ₀ ^ 2 := hh.2.trans (by
    grw [pow_le_of_le_one (by positivity) (ηρ.trans ρ2) (by simp), pow_le_of_le_one ρ0.le ρ2 (by simp), ηρ]; nlinarith)
  have h2 : h ≤ (η * ρ / S.L.E) ^ k := hh.2.trans (by
    rw [← mul_pow]
    refine (pow_le_pow_of_le_one (by positivity) (by nlinarith) k.le_succ).trans ?_
    rw [div_eq_mul_one_div]
    gcongr
    exact ρ1.trans ((le_div_iff₀ E0).2 ρE))
  set t := Real.exp ξ * ε / 4 with ht
  have t0 : 0 < t := by positivity
  have key (s : Finset (Fin m)) : ∃ Y' ≤ Y ⊓ M.fil w, M.ht Y' + .ofReal (t * GaussianFoundations.exc (Y ⊓ M.fil w) Y') ≤ .ofReal B ∧
      GaussianFoundations.exc Y' (s.inf fun i => M.kf h (S.L.thick ρ {z i}) w ⊔ M.right (step (Φ.y (z i)) (w + ε))) ≤ s.card * η * S.L.unit * h := by
    induction s using Finset.cons_induction with
    | empty => exact ⟨_, le_rfl, by simpa using (ht_inf M Y (M.fil w)).trans (by simpa [M.ht_fil] using so.ht), by simp [FiniteCoverTheory.Flags.exc_eq_zero_of_le]⟩
    | cons i s hi ih =>
      obtain ⟨Y₁, l₁, a₁, b₁⟩ := ih
      obtain ⟨Y₂, l₂, a₂, b₂⟩ := M.upper (ξ := (z i).t + ρ) (U := S.L.thick ρ {z i})
        ⟨(isOpen_thick ..).measurableSet, by rintro y ⟨_, rfl, k, -⟩; rw [abs_lt] at k; constructor <;> linarith⟩
        (by rintro y ⟨_, rfl, k⟩ y' ⟨_, rfl, k'⟩; exact k.2.2.trans k'.2.2.symm) ⟨ρ0, ρ2⟩ hη ⟨hh.1, h2⟩
        ⟨by linarith [hw.1], hw.2⟩ t0 (l₁.trans inf_le_right)
        (step_depths (s := Real.exp (z i).t) (U.window _ (hz i).1).1.le fun u => (U.simple_cores si (lift S (z i).g) u).comp U.pick)
        (fun ω => by
          have g (b) : 𝒲.height (U.pick b) ≠ ⊤ := by
            unfold pick
            split_ifs
            · exact ne_top_of_le_ne_top ENNReal.ofReal_ne_top
                ((Average.height_clip_le_height ..).trans ((Average.height_shift ..).trans_le (hC.height ..)))
            · simp [Average.height_zero]
          unfold depths
          split_ifs
          · have c := U.cap_pick (U.cores (lift S (z i).g) (𝒲.char ω / x (z i).t) (X.lab ω))
            have d : 0 ≤ Real.exp (z i).t * (Real.log (𝒲.char ω) / 𝒲.char ω) := by positivity
            have u := (dil_mono _ c.2).trans_eq (dil_anchor d _)
            exact ⟨u.trans (by simp), ⟨_, _, (dil_anchor d _).ge.trans (dil_mono _ c.1), u⟩,
              by rw [Average.height_dil]; exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top (g _)⟩
          · exact ⟨le_rfl, capped_zero, by simp [Average.height_zero]⟩)
        fun q u hu => (U.obeys hC so δ0 (hz i).1 (isOpen_thick ρ (S.L.thick ρ {z i})).measurableSet
          (fun y k => by obtain ⟨_, rfl, k⟩ := thick_thick (s := 2 * ρ₀) (by linarith) k; exact k) ⟨hh.1, h1⟩
          ⟨small.trans hw.1, hw.2⟩ q hu).mono fun y => ((M.sp y _).mono l₁).trans
      refine ⟨Y₂, l₂.trans l₁, ?_, ?_⟩
      · grw [← a₁, ← a₂, GaussianFoundations.excess_triangle₄ (Y ⊓ M.fil w) Y₁ Y₂, mul_add, ENNReal.ofReal_add_le]
        exact le_of_eq (by ring)
      · rw [Finset.inf_cons, Finset.card_cons]
        nth_rw 1 [← inf_idem Y₂]
        refine (GaussianFoundations.excess_inf_inf ..).trans ((add_le_add ((FiniteCoverTheory.Flags.excess_anti_right _ (sup_le_sup_left (OrderHomClass.mono M.right ?_) _)).trans b₂)
          ((FiniteCoverTheory.Flags.excess_mono_left l₂ _).trans b₁)).trans_eq (by push_cast; ring))
        rw [ey, fibre, mean_eq, step_dil (by positivity)]
        refine step_mono _ ?_
        have : Real.exp ρ ≤ 1 + 2 * ρ := by
          have := Real.abs_exp_sub_one_le (x := ρ) (by rwa [abs_of_pos ρ0])
          linarith [(abs_le.1 this).2, abs_of_pos ρ0]
        have w0 := ε0.trans_le hw.1
        have k : (1 + 2 * ρ) * (w + 100 * ρ) ≤ w + ε / 2 := by nlinarith only [hw.2, ρ0, ρ2, ρ1, ρε]
        grw [Real.exp_add, this, ht, (hz i).2, mul_assoc, k, div_inv_eq_mul]
        exact le_of_eq (by ring)
  obtain ⟨Y', -, a, b⟩ := key .univ
  grw [GaussianFoundations.excess_triangle₄ _ Y', b, add_comm, Finset.card_fin]
  gcongr
  have := (ENNReal.ofReal_le_ofReal_iff (q := ε * B' / 4) (by positivity)).1
    ((le_add_self.trans a).trans (ENNReal.ofReal_le_ofReal (by linarith)))
  rw [ht] at this
  exact (le_div_iff₀ (Real.exp_pos _)).2 (le_of_mul_le_mul_left (by linarith) ε0)

end Setup

end ShtukaTheory.Positive.Cover.Sheaves
