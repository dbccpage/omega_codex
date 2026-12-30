import Gln.GaussianModel.Foundations.Motives.PolynomialValues.BoundedFlagSubspace
import Gln.GaussianModel.Foundations.Motives.PolynomialValues.Sections

noncomputable section
namespace GaussianFoundations.Motives
open Filter Topology MeasureTheory Places Set GaussianFoundations.Flag Values Sheaf
open Integers (placesOver)
variable {L : Lin} [World L] {A : Set Site} {K K' V X Y : L.Sub Unit} {y m : L.SubspaceFlag} {a B κ : ℝ}

namespace Values

theorem integrates_meanOn_sub (y : L.SubspaceFlag) (V : L.Sub Unit) (τ : ℝ) :
    Integrates (fun t => rk (y t ⊓ V) - if t ≤ τ then rk V else 0) (y.meanOn V - τ * rk V) :=
  ((y.integrates_meanOn V).sub ((const τ).integrates_meanOn V)).congr (fun t => by by_cases h : t ≤ τ <;> simp [const_apply, h, rk_bot]) (by simp)

theorem meanOn_self (y : L.SubspaceFlag) (τ : ℝ) : y.meanOn (y τ) - τ * rk (y τ) = surplus y τ :=
  ((integrates_meanOn_sub y (y τ) τ).on measurableSet_Ioi fun t => by
    rcases le_or_gt t τ with h | h
    · simp [h, inf_eq_right.2 (y.antitone h)]
    · simp [h, h.not_ge, inf_eq_left.2 (y.antitone h.le)]).2.symm.trans (y.integral_above τ).2

theorem meanOn_le (z : y.mean = 0) (i : ∀ t, Indep (y t) K) (l : K ≤ V) (τ : ℝ) : y.meanOn V ≤ (1 - rk K) * surplus y τ + τ * (rk V - rk K) := by
  have := ((integrates_meanOn_sub y V τ).sub ((integrates_meanOn_sub y ⊤ τ).mul (rk K))).le ((integrates_meanOn_sub y (y τ) τ).mul (1 - rk K)) fun t => by
    split_ifs with h
    · rw [inf_eq_right.2 (y.antitone h), inf_top_eq, rk_top, Nat.card_unique, Nat.cast_one]
      linarith [rk_sup_add_inf (y t) V, rk_mono (sup_le_sup_left l (y t)), (i t).rk_sup]
    · rw [inf_eq_left.2 (y.antitone (not_le.1 h).le), inf_top_eq]
      linarith [rk_mono (inf_le_left (a := y t) (b := V))]
  rw [meanOn_self, meanOn_top, z, rk_top, Nat.card_unique, Nat.cast_one] at this
  linarith

variable [Sheaves L] [Places L] {D : PrimeDivisors L Nat.Primes}

def shareTo (F : L.Sheaf Unit) (v : L.Place) (a : ℝ) : ℝ := lenTo F v a / a

theorem integrable_shareTo {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ] (F : L.Sheaf Unit) {v : Ω → L.Place} {a : Ω → ℝ}
    (h : Measurable v) (h' : Measurable a) : Integrable (fun x => shareTo F (v x) (a x)) μ := by
  refine .of_bound ((h.lenTo h').div h').aestronglyMeasurable 1 (.of_forall fun x => ?_)
  rcases le_total (a x) 0 with l | l
  · simp [shareTo, lenTo_of_nonpos l]
  rw [shareTo, Real.norm_of_nonneg (div_nonneg (by simp) l)]
  exact div_le_one_of_le₀ ((lenTo_le_rk F _ l).trans (mul_le_of_le_one_left l (rk_le_one _))) l

theorem exists_depth (D : PrimeDivisors L Nat.Primes) (P : Finset Nat.Primes) (Δ : Nat.Primes → ℝ) (h : ∀ p ∈ P, 0 ≤ Δ p) : ∃ J, IsDepth D P J ∧
    ∀ c F, c * (∫ v, J v) - lenMod J F = ∑ p ∈ P, Δ p * ∫ v, (c - shareTo F v (Δ p * D.ord p v)) ∂placesOver D p := by
  induction P using Finset.cons_induction with
  | empty => exact ⟨_, .zero, by simp [lenMod]⟩
  | cons p P n ih =>
    rw [Finset.forall_mem_cons] at h
    obtain ⟨J, j, e⟩ := ih h.2
    obtain ⟨i, -⟩ := isDepth_ord (D := D) (p := p) (fun _ => h.1) (integrable_const _)
    refine ⟨_, (i.mono (by simp)).add (j.mono (by simp)), fun c F => ?_⟩
    rw [Finset.sum_cons, ← e, integral_add i.2 j.2, i.lenMod_add j (by simpa), mul_add, add_sub_add_comm, lenMod, ← integral_const_mul,
      ← integral_sub (i.2.const_mul c) (integrable_lenTo F i.2), Integers.integral_placesOver, ← integral_const_mul (Δ p)]
    congr 2; ext v
    rw [← mul_assoc (Δ p), mul_sub, mul_comm c, shareTo, mul_div_cancel_of_imp' fun z => by rw [z, lenTo_zero]]

variable {v : L.Place} {N N' : (Loc v a).Sub Unit}

theorem rk_sup_redAt (o : On Aᶜ N) (k : On A K) : rk (N ⊔ redAt v a K) = 1 - (1 - rk N) * (1 - rk K) := by
  linarith [rk_sup_add_inf N (redAt v a K), rk_inf_redAt o ((compl_compl A).symm ▸ k), (redAt v a).rk_eq K]

theorem exc_sup_redAt_eq_mul (o : On Aᶜ N) (o' : On Aᶜ N') (k : On A K) : exc (N ⊔ redAt v a K) (N' ⊔ redAt v a K) = exc N N' * (1 - rk K) := by
  rw [exc, exc, ← sup_sup_distrib_right, rk_sup_redAt ((On _).sup o o') k, rk_sup_redAt o' k]; ring

end Values

variable [Sheaves L] [Places L] [RampLaws L] {D : PrimeDivisors L Nat.Primes} {Z : Flow} {C : Curve D Z} {v : L.Place}

theorem Values.rampPairing_top : response v a y (ind ⊤) = y.mean := by
  have : (ind ⊤ : L.SubspaceFlag) = (0 : L.SubspaceFlag).shift 1 := Flag.ext fun t => by
    rw [← const_zero, shift_const, ind_apply, const_apply]; split_ifs <;> first | rfl | linarith
  simp [this, rampPairing_shift_right]

theorem Values.IsRampSubspaceMap.response_indicator_eq {ρ} (r : IsRampSubspaceMap v a B ρ) (h : C.IsMark B y) (V) :
    Motives.response v a y (ind V) = B * (1 + rk V - 2 * rk (ρ y ⊔ redAt v _ V)) := by
  have e := r.response ⊤ h.1
  rw [rampPairing_top, h.2, Lax.map_top, inf_top_eq, rk_top, Nat.card_unique, Nat.cast_one] at e
  linear_combination r.response V h.1 + 2 * B * rk_sup_add_inf (ρ y) (redAt v _ V) - e + 2 * B * (redAt v (2 * B * a)).rk_eq V

theorem Values.IsRampSubspaceMap.excess_rampSubspace_le {ρ} (r : IsRampSubspaceMap v a B ρ) (q : 0 < B) (hm : C.IsMark B m) (h : C.IsMark B y) (k : On C.sites K) (p : 0 ≤ κ) {N}
    (l : ∀ τ ∈ Icc (-B) B, N ≤ redAt v _ (m τ) ⊔ twistAt v _ ((B - τ - κ) * a) ⊔ redAt v _ K) :
    2 * B * exc N (ρ y ⊔ redAt v _ K) ≤ (κ + rampDist₁ v a m y) * (1 - rk K) := by
  let m' := m.shift κ ⊓ const B
  have step τ : m' τ = m (τ - κ) ⊓ if τ ≤ B then ⊤ else ⊥ := by simp [m', const_apply]
  have top {τ} (l : τ ≤ -B) : m τ = ⊤ := lawSupportedIn_Ici_iff.1 (hm.1.mono fun _ k => l.trans k.1)
  have sc : m'.LawSupportedIn (Icc (-B) B) := lawSupportedIn_Icc_iff.2 ⟨by simp [step, top, p, q.le], fun t l => by simp [step, l.not_ge]⟩
  have on : m'.In (On C.sitesᶜ ·) := fun τ => by rw [step]; exact (On _).inf (hm.3 _) (by split <;> simp)
  let f (τ : Icc (-B) B) := redAt v (2 * B * a) (m' τ) ⊔ twistAt v _ ((B - τ) * a)
  have o τ : On C.sitesᶜ (f τ) := (On _).sup (on_redAt (on _)) on_twistAt
  obtain ⟨M, t⟩ := exists_limit (X := fun T : Finset _ => T.inf f) fun _ _ => Finset.inf_mono
  have h1 : M ≤ ρ m' := r.le sc fun τ h => le_of_tendsto (b := f ⟨τ, h⟩) t
    ((eventually_ge_atTop {⟨τ, h⟩}).mono fun T l => Finset.inf_le (l (Finset.mem_singleton_self _)))
  have h2 : N ≤ M ⊔ redAt v _ K := ge_of_tendsto' (t.sup_nhds tendsto_const_nhds) fun T => by
    induction T using Finset.cons_induction with
    | empty => simp
    | cons τ T _ ih =>
      rw [Finset.inf_cons, inf_sup_redAt (o τ) ((On _).finsetInf fun τ _ => o τ) (by rwa [compl_compl])]
      refine le_inf ?_ ih
      rcases le_total (τ - κ) (-B) with n | n
      · simp [f, step, τ.2.2, top n]
      · simpa [f, step, τ.2.2, sub_sub] using l (τ - κ) ⟨n, by linarith [τ.2.2]⟩
  have le : m ≤ m' := le_inf (le_shift m p) fun t => by
    rcases le_or_gt t B with n | n
    exacts [by simp [const_apply, n], ((lawSupportedIn_Icc_iff.1 hm.1).2 t n).trans_le bot_le]
  have h3 : dist m' m ≤ κ := by
    have := dist_nonneg.trans_eq (Flag.dist_of_le (inf_le_left : m' ≤ _))
    rw [dist_comm, Flag.dist_of_le le]; simp at this; linarith
  have := sub_nonneg.2 (rk_le_one K)
  grw [h2, h1, exc_sup_redAt_eq_mul (r.on on) (r.on h.3) k, ← mul_assoc, excess_le_dist₂, r.dist_le sc h.1, rampDist₁_triangle v a m' m y, rampDist₁_le_dist, h3]

namespace Curve.IsMark
variable (h : C.IsMark B y) (p : 0 < a) (q : 0 < B)
include h p q

theorem response_ind_sup_eq_mul (k : On C.sites K) (o : On C.sitesᶜ Y) : response v a y (ind (K ⊔ Y)) = (1 - rk K) * response v a y (ind Y) := by
  obtain ⟨ρ, r⟩ := exists_ramps v p q
  have i := On.indep_compl k o
  rw [r.response_indicator_eq h, r.response_indicator_eq h, i.rk_sup, redAt_sup_indep i, sup_comm (redAt v _ K), ← sup_assoc,
    rk_sup_redAt ((On _).sup (r.on h.3) (on_redAt o)) k]
  ring

theorem abs_response_sub_response_le (V Y) : |response v a y (ind V) - response v a y (ind Y)| ≤ B * dist (redAt v (2 * B * a) V) (redAt v _ Y) := by
  obtain ⟨ρ, r⟩ := exists_ramps v p q
  have k V Y : response v a y (ind V) - response v a y (ind Y) ≤ B * dist (redAt v (2 * B * a) Y) (redAt v _ V) := by
    rw [r.response_indicator_eq h, r.response_indicator_eq h, ← mul_sub, dist_eq_two_mul_excess]; gcongr _ * ?_
    linarith [rk_le_rk_add_excess (ρ y ⊔ redAt v _ Y) (ρ y ⊔ redAt v _ V), excess_sup_sup (ρ y) (redAt v _ Y) (ρ y) (redAt v _ V), excess_self₃ (ρ y),
      (redAt v (2 * B * a)).rk_eq V, (redAt v (2 * B * a)).rk_eq Y]
  exact abs_sub_le_iff.2 ⟨dist_comm (redAt v _ Y) _ ▸ k V Y, k Y V⟩

theorem le_colength {E : ℝ} (reg : RegularPlace v) (k : On C.sites K) (bX : Bdl X) (bV : Bdl V) (l : K ≤ V)
    (H : 2 * B ≤ E ∨ ∃ m κ, C.IsMark B m ∧ 0 ≤ κ ∧ κ + rampDist₁ v a m y ≤ E ∧ ∀ τ ∈ Icc (-B) B, 0 < B - τ - κ →
      ∃ Q, On C.sites Q ∧ X ≤ m τ ⊔ Q ∧ ReductionLE v ((B - τ - κ) * a) Q K) :
    B * exc X V - (response v a y (ind (X ⊔ V)) - response v a y (ind V)) - E * (1 - rk K) ≤
      2 * B * (rk (X ⊔ V) - shareTo (sheaf X ⊔ sheaf V) v (2 * B * a)) := by
  obtain ⟨ρ, r⟩ := exists_ramps v p q
  have A : 0 < 2 * B * a := by positivity
  have c := sub_nonneg.2 (rk_le_one K)
  have e : 2 * B * exc (redAt v _ X) (ρ y ⊔ redAt v _ K) ≤ E * (1 - rk K) := by
    obtain H | ⟨m, κ, hm, κ0, e, H⟩ := H
    · refine mul_le_mul H ?_ (by simp) (by linarith)
      unfold exc
      linarith [rk_le_one (redAt v _ X ⊔ (ρ y ⊔ redAt v _ K)), rk_mono (le_sup_right (a := ρ y) (b := redAt v _ K)), (redAt v (2 * B * a)).rk_eq K]
    refine (r.excess_rampSubspace_le q hm h k κ0 fun τ t => ?_).trans (by gcongr)
    rcases le_or_gt (B - τ - κ) 0 with n | n
    · simp [twistAt_eq_top A (mul_nonpos_of_nonpos_of_nonneg n p.le)]
    obtain ⟨Q, o, s, z⟩ := H τ t n
    grw [(redAt v _).mono s, redAt_sup_indep (On.indep_compl o (hm.3 τ)).symm, z.le_sup_twistAt reg A, sup_assoc, sup_comm (twistAt ..)]
  have s : rk (redAt v (2 * B * a) X ⊔ redAt v _ V) + rk (ρ y ⊔ redAt v _ (X ⊔ V)) ≤
      rk (X ⊔ V) + rk (ρ y ⊔ redAt v _ V) + exc (redAt v _ X) (ρ y ⊔ redAt v _ K) := by
    have h1 := excess_triangle₄ (redAt v _ (X ⊔ V)) (redAt v _ X ⊔ redAt v _ V) (ρ y ⊔ redAt v _ V)
    rw [excess_of_ge₂ (a := redAt v _ (X ⊔ V)) (b := redAt v _ X ⊔ redAt v _ V) (sup_le ((redAt v _).mono le_sup_left) ((redAt v _).mono le_sup_right))] at h1
    have h2 := excess_sup_le₂ (redAt v _ X) (redAt v _ V) (ρ y ⊔ redAt v _ V)
    have h3 := excess_sup_le₂ (ρ y) (redAt v _ (X ⊔ V)) (ρ y ⊔ redAt v _ V)
    rw [excess_eq_zero₂.2 le_sup_right] at h2
    rw [excess_eq_zero₂.2 le_sup_left] at h3
    linarith [excess_mono₃ (le_refl (redAt v _ X)) (sup_le_sup_left ((redAt v _).mono l) (ρ y)), (redAt v (2 * B * a)).rk_eq (X ⊔ V),
      rk_le_rk_add_excess (ρ y ⊔ redAt v _ (X ⊔ V)) (ρ y ⊔ redAt v _ V)]
  rw [shareTo, ← reg.rk_imAt A, mul_div_cancel_left₀ _ A.ne', imAt_sup, imAt_sheaf _ _ bX, imAt_sheaf _ _ bV, r.response_indicator_eq h, r.response_indicator_eq h, exc]
  linarith [mul_le_mul_of_nonneg_left s q.le]

theorem response_estimate_one_place (reg : RegularPlace v) (k : On C.sites K') (o : On C.sitesᶜ Y) (c : ReductionLE v (2 * B * a) K K') :
    |(1 - rk K') * response v a y (ind Y) - y.meanOn (X ⊔ K)| ≤ (response v a y (ind (X ⊔ K)) - y.meanOn (X ⊔ K)) +
      2 * B * (rk (X ⊔ K) - rk (redAt v (2 * B * a) X ⊔ redAt v _ K)) + B * (2 * exc X (K' ⊔ Y) + rk (K' ⊔ Y) - rk (X ⊔ K)) := by
  have h0 := pair_le_rampPairing v a y (ind (X ⊔ K))
  rw [pair_ind] at h0
  have h1 := excess_triangle₄ (redAt v (2 * B * a) (X ⊔ K)) (redAt v _ X ⊔ redAt v _ K) (redAt v _ (K' ⊔ Y))
  rw [excess_of_ge₂ (sup_le ((redAt v _).mono le_sup_left) ((redAt v _).mono le_sup_right))] at h1
  have h2 := excess_sup_le₂ (redAt v (2 * B * a) X) (redAt v _ K) (redAt v _ (K' ⊔ Y))
  rw [excess_eq_zero₂.2 ((c.le reg (by positivity)).trans ((redAt v _).mono le_sup_left))] at h2
  have h3 : dist (redAt v (2 * B * a) (X ⊔ K)) (redAt v _ (K' ⊔ Y)) ≤
      2 * (rk (X ⊔ K) - rk (redAt v (2 * B * a) X ⊔ redAt v _ K)) + (2 * exc X (K' ⊔ Y) + rk (K' ⊔ Y) - rk (X ⊔ K)) := by
    rw [dist_eq_two_mul_excess]
    linarith [(redAt v (2 * B * a)).excess_spec_le X (K' ⊔ Y), (redAt v (2 * B * a)).rk_eq (X ⊔ K), (redAt v (2 * B * a)).rk_eq (K' ⊔ Y)]
  have h4 := abs_le.1 ((h.abs_response_sub_response_le p q _ _).trans (mul_le_mul_of_nonneg_left h3 q.le))
  rw [← h.response_ind_sup_eq_mul p q k o, abs_le]
  constructor <;> linarith

end Curve.IsMark
end GaussianFoundations.Motives
