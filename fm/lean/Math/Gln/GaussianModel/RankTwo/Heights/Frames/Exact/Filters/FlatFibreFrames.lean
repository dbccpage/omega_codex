import Gln.GaussianModel.RankTwo.Foundations.Cuts.Basic
import Gln.GaussianModel.RankTwo.Heights.Frames.Exact.Filters.Basic
import Gln.GaussianModel.RankTwo.Heights.Frames.Exact.Filters.Generic.AlgebraicLattices

noncomputable section
namespace RankTwoForms.Heights.ExactFrameFilter
open GaussianFoundations GaussianFoundations.Galois Maass Filter Topology Points Component ValuedField

variable {Ω K : Lin} [Tensor Ω] [Complete Ω] [Tensor K] [ValuedField K] {S : GenericSurface Ω} {f : SitedFieldEmbedding S.const.lin K} {Q : Sample S f}
  {𝓢 : Surface K Q.P} {X Y T : Samp K Q.P} {a b : Fin 2 → ℝ} {i : Fin 2} {γ γ' η μ ε p q p' q' Λ : ℝ} {α : Type*} {l : Filter α}

variable (𝓢) in
def flats (a : Fin 2 → ℝ) : Filter (Samp K Q.P × ℝ) :=
  pads 𝓢 a ⊓ (under 𝓢 a).comap Prod.fst ⊓ ⨅ ε > 0, 𝓟 {p | IsFlat 𝓢 ε (a 0 * a 1 * p.2) p.1}

variable (𝓢) in
structure IsTame (a : Fin 2 → ℝ) (ε : ℝ) (X : Samp K Q.P) : Prop extends 𝓢.Obeys X (a 1) (a 0) ε where
  piece : ∃ s σ O t, 𝓢.Piece s σ O ∧ (O * Q.plain t).Iso X ∧ Member.degree s 0 / σ + Member.degree t 0 ≤ a 0 + ε

variable (𝓢) in
structure Ready : Prop where
  fits : 𝓢.Fits Q
  steady : Q.Steady 𝓢.w
  mono {y y' ξ t Z κ} : Absorbs 𝓢 y ξ t Z κ → (∀ i, 0 < y i) → (∀ i, y i ≤ y' i) → Absorbs 𝓢 y' ξ t Z κ
  knives_neBot (i : Fin 2) : (cuttingBlockFilter 𝓢 i).NeBot
  tame {a : Fin 2 → ℝ} {ε : ℝ} : (∀ i, 0 < a i) → 0 < ε → ∃ᶠ X in flats 𝓢 a, IsTame 𝓢 a ε X.1

theorem tendsto_flats {X : α → _} : Tendsto X l (flats 𝓢 a) ↔ Tendsto X l (pads 𝓢 a) ∧ Tendsto (fun n => (X n).1) l (under 𝓢 a) ∧
    ∀ ε > 0, ∀ᶠ n in l, IsFlat 𝓢 ε (a 0 * a 1 * (X n).2) (X n).1 := by
  simp only [flats, tendsto_inf, tendsto_iInf, tendsto_principal, tendsto_comap_iff, and_assoc]; rfl

theorem flats_le_pads : flats 𝓢 a ≤ pads 𝓢 a := (tendsto_flats.1 tendsto_id).1

theorem tendsto_fst_flats : Tendsto Prod.fst (flats 𝓢 a) (under 𝓢 a) := (tendsto_flats.1 tendsto_id).2.1

theorem mul_rev (a : Fin 2 → ℝ) (i) : a i * a i.rev = a 0 * a 1 := by fin_cases i; exacts [rfl, mul_comm ..]

theorem eventually_isFlat (i) (e : 0 < ε) : ∀ᶠ X in flats 𝓢 a, IsAlg 𝓢 X.1 ∧ 0 < X.2 ∧ IsFlat 𝓢 ε (a i * a i.rev * X.2) X.1 := by
  filter_upwards [(tendsto_flats.1 tendsto_id).2.2 ε e, flats_le_pads eventually_pos] with X h k using ⟨k.1, k.2, mul_rev a i ▸ h⟩

theorem IsFlat.balancedAt {θ} (h : IsFlat 𝓢 γ μ X) (p : 0 < θ) (l : 0 ≤ μ := by positivity) : X.BalancedAt 𝓢.w θ γ μ :=
  h.trans (X.hull_fibre_le_hullAt _ θ μ)

theorem flats_le_frameFilter (p : ∀ i, 0 < a i) : flats 𝓢 a ≤ late 𝓢 a := tendsto_id'.1 <| tendsto_limitFilter_iff.2 ⟨flats_le_pads, tendsto_fst_flats, fun _ t _ e =>
  (eventually_isFlat 0 e).mono fun _ h => h.2.2.balancedAt t (mul_pos (mul_pos (p _) (p _)) h.2.1).le⟩

theorem IsFlat.mono (h : IsFlat 𝓢 γ μ X) (l : γ ≤ γ') (p : 0 ≤ μ := by positivity) : IsFlat 𝓢 γ' μ X :=
  le_trans (by have := X.mean_rank_nonneg 𝓢.w; gcongr) h

theorem IsFlat.mul (h : IsFlat 𝓢 γ μ X) (y : IsAlg 𝓢 Y) (p : 0 ≤ μ := by positivity) : IsFlat 𝓢 γ μ (Y * X) := by
  have := y.pos
  rw [IsFlat] at h
  rw [IsFlat, Samp.map_mul, y.mean_mul]
  linear_combination ((y.hasRank 𝓢.w).map red).ge.mul_hull_le (X.map red) p + 𝓢.w Y.rank * h

variable (𝓢) in
def Below (η μ : ℝ) (X : Samp K Q.P) : Prop := ∀ Λ ≥ 0, X.hull 𝓢.w Λ ≤ ((1 + η) * μ + η * Λ) * 𝓢.w X.rank

def sides (i : Fin 2) (p q : ℝ) (k : Fin 2) : ℝ := if k = i then p else q

@[simp] theorem sides_self : sides i p q i = p := by simp [sides]
@[simp] theorem rev_ne (i : Fin 2) : i.rev ≠ i := by revert i; decide
@[simp] theorem sides_rev : sides i p q i.rev = q := by simp [sides]

theorem forall_rev (i : Fin 2) {P : Fin 2 → Prop} (h : P i) (k : P i.rev) (j) : P j := by fin_cases i <;> fin_cases j <;> assumption

variable (𝓢) in
def box (i : Fin 2) (γ p q : ℝ) : Filter (Samp K Q.P × ℝ) := ⨅ t, 𝓟 {T | Absorbs 𝓢 (sides i ((1 + γ) * p) ((1 + γ) * q)) γ t T.1 T.2}

theorem box_rev : box 𝓢 i.rev γ p q = box 𝓢 i γ q p := by
  have (p q : ℝ) : sides i.rev p q = sides i q p := funext <| forall_rev i (by simp [sides, (rev_ne i).symm]) (by simp)
  simp only [box, this]

theorem mem_box (t) : ∀ᶠ T in box 𝓢 i γ p q, Absorbs 𝓢 (sides i ((1 + γ) * p) ((1 + γ) * q)) γ t T.1 T.2 := mem_iInf_of_mem t (mem_principal_self _)

theorem pads_le_box (i) (p : ∀ i, 0 < a i) (g : 0 < γ) : pads 𝓢 a ≤ box 𝓢 i γ (a i) (a i.rev) :=
  le_iInf fun t => le_principal_iff.2 <| eventually_absorbs t g <| forall_rev i (by simp [p, g]) (by simp [p, g])

theorem eventually_below (η : ℝ) (l : 3 * γ ≤ η := by linarith) (g1 : γ ≤ 1 := by linarith) (g : 0 ≤ γ := by positivity) (p0 : 0 < p := by positivity)
    (q0 : 0 < q := by positivity) : ∀ᶠ T in box 𝓢 i γ p q, Below 𝓢 η (p * q * T.2) T.1 := by
  filter_upwards [mem_box {1}] with T h Λ z
  have := h.pos; have := h.isAlg.pos
  grw [h.hull_le (by simp) (forall_rev i (by rw [sides_self]; positivity) (by rw [sides_rev]; positivity)) z, ← mul_rev _ i, sides_self, sides_rev, ← l]
  gcongr ?_ * _
  linear_combination p * q * T.2 * γ * g1 + 2 * γ * z

namespace Ready
variable (R : Ready 𝓢)
include R

theorem tendsto_adds {y} (h : Adds 𝓢 (sides i ((1 + γ) * p) ((1 + γ) * q)) y (γ' - γ) X) (pos : ∀ k, 0 < y k) (l : y i ≤ (1 + γ') * p')
    (l' : y i.rev ≤ (1 + γ') * q') : Tendsto (fun T => (X * T.1, T.2)) (box 𝓢 i γ p q) (box 𝓢 i γ' p' q') :=
  tendsto_iInf.2 fun t => tendsto_principal.2 <| (h t).elim fun t h => (mem_box t).mono fun _ k =>
    R.mono ((h k).mono (by simp)) pos (forall_rev i (by simpa) (by simpa))

theorem tendsto_knife (i) (γ γ' p q : ℝ) (l : γ < γ' := by linarith) (g : 0 ≤ γ := by positivity) (p0 : 0 < p := by positivity) (q0 : 0 < q := by positivity) :
    ∀ᶠ V in cuttingBlockFilter 𝓢 i, IsAlg 𝓢 V.1 ∧ 0 < V.2 ∧ Tendsto (fun T => (V.1 * T.1, T.2)) (box 𝓢 i γ p q) (box 𝓢 i γ' V.2 q) := of_small <| by
  have pos := forall_rev (P := (0 < sides i ((1 + γ) * p) ((1 + γ) * q) ·)) i (by rw [sides_self]; positivity) (by rw [sides_rev]; positivity)
  filter_upwards [small id (γ' - γ), small id ((γ' - γ) * q) (mul_pos (sub_pos.2 l) q0)] with ε (h : ε < _) (h' : ε < _) e
  filter_upwards [eventually_isCuttingBlock i e, eventually_knife_adds i e pos, eventually_large i 1, eventually_large i (((1 + γ) * p + ε) / γ')] with V v k o big
  rw [div_le_iff₀ (g.trans_lt l)] at big
  exact ⟨v.isAlg, by positivity, R.tendsto_adds (k.mono h.le) (forall_rev i (by simp; positivity) (by simp; positivity)) (by simp; linarith) (by simp; linarith)⟩

theorem tendsto_under (i) (γ γ' p q p' q' : ℝ) (a0 : ∀ k, 0 ≤ a k) (h : (1 + γ) * p + a i < (1 + γ') * p') (h' : (1 + γ) * q + a i.rev < (1 + γ') * q')
    (l : γ < γ' := by linarith) (g : 0 ≤ γ := by positivity) (p0 : 0 < p := by positivity) (q0 : 0 < q := by positivity) :
    ∀ᶠ X in under 𝓢 a, Tendsto (fun T => (X * T.1, T.2)) (box 𝓢 i γ p q) (box 𝓢 i γ' p' q') := by
  have := a0 i; have := a0 i.rev
  exact (eventually_adds (y := sides i ((1 + γ) * p) ((1 + γ) * q)) (y' := sides i ((1 + γ') * p') ((1 + γ') * q')) (sub_pos.2 l)
    (forall_rev i ⟨by rw [sides_self]; positivity, by simpa⟩ ⟨by rw [sides_rev]; positivity, by simpa⟩)).mono fun X k =>
      R.tendsto_adds k (forall_rev i (by rw [sides_self]; exact h.trans' (by positivity)) (by rw [sides_rev]; exact h'.trans' (by positivity))) (by simp) (by simp)

theorem tendsto_base (i) (p : ∀ i, 0 < a i) (g : 0 < γ) :
    ∃ w > 0, ∀ᶠ X in flats 𝓢 a, Tendsto (fun T => (X.1 * T.1, T.2)) (pads 𝓢 fun _ => w) (box 𝓢 i γ (a i) (a i.rev)) := of_small <| by
  filter_upwards [eventually_all.2 fun k => small ((1 + γ / 2) * · + a k) ((1 + γ) * a k) (by simp [p, g])] with w h z
  exact ⟨w, z, tendsto_fst_flats.eventually <| (R.tendsto_under i (γ / 2) γ w w _ _ (p · |>.le) (h _) (h _)).mono fun _ t =>
    t.mono_left (pads_le_box i (fun _ => z) (half_pos g))⟩

end Ready
end RankTwoForms.Heights.ExactFrameFilter
