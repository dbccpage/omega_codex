import Gln.GaussianModel.SteinbergForms.Theta.Faithful.RankBounds
import Gln.GaussianModel.MaassForms.RichFields.UltraproductSubfields

noncomputable section
namespace SteinbergForms.Theta
open Filter Topology GaussianFoundations Maass Lin.Sub

variable {K : Lin} [Tensor K] [Complete K] {I A : Type} [AddCommGroup A] (𝒰 : Ultrafilter I) (x x' : I → Family K A) (T : AddSubgroup A) {g : ℕ} {c M η s₀ m t : ℝ}

def Suffices (S : Set A) (w η : ℝ) : Prop := ∃ (β : Type) (_ : Finite β) (s : β → A), (∀ b, s b ∈ S) ∧ ∀ i, ((x i w).comap fun b => (s b, η)).Determines

def Linked (M η : ℝ) (y z : A) : Prop := ∃ (m m' : A → A) (C : ℝ), 1 ≤ C ∧ (∀ i, (x i).Pulls (x i) m C ∧ (x i).Pulls (x' i) m' C) ∧
  (∃ a, m a = y ∧ ∀ i w ν, (x' i w).ker (m' a, ν) = (x' i w).ker (z, ν)) ∧
  Suffices x {a | m a ∈ T ∧ ∀ i w ν, (x' i w).ker (m' a, ν) = (x' i w).ker (m a, ν)} (M * C) η

namespace Pattern
variable (p : Pattern K A)

instance hasLim_step (t) : HasLim fun i => p.step (x i) t := let ⟨_, s, o⟩ := p.exists_on; .of_on s fun _ => on_step _ o.mark t

instance hasLim_value : HasLim fun i => p.value (x i) := let ⟨_, s, o⟩ := p.exists_on; .of_on s fun _ => on_value _ o

def limStep (t : ℝ) (a : A) := ulim 𝒰 fun i => (p.probed a).step (x i) t

omit [AddCommGroup A] in
theorem limStep_mono (a) : Monotone (p.limStep 𝒰 x · a) := fun _ _ l => ultralimit_mono₄ (.of_forall fun _ => step_mono _ _ l)

variable {𝒰 x x' T}

omit [AddCommGroup A] in
theorem step_le_of_value (h : (ulim 𝒰 fun i => p.value (x i)) = ulim 𝒰 fun i => p.value (x' i)) {s : ℝ} (z : 0 ≤ s) (l : s < t) (k : t ≤ p.slack) :
    (ulim 𝒰 fun i => p.step (x i) s) ≤ ulim 𝒰 fun i => p.step (x' i) t := by
  have := p.slack_pos
  have l := div_lt_div_of_pos_right l this
  refine ultralimit_le_iff.2 (squeeze_zero (fun _ => exc_nonneg ..) (fun i => (le_div_iff₀' (sub_pos.2 l)).2 ?_) (zero_div (_ : ℝ) ▸ (ultralimit_le_iff.1 h.le).div_const _))
  simpa only [mul_div_cancel₀ _ this.ne'] using
    p.uniform.mul_excess_le₄ (p.hasIntegral (x i)) (p.hasIntegral (x' i)) (p.stack_mono _) (p.stack_mono _) (by positivity) l.le ((div_le_one this).2 k)

theorem rk_sup_le_of_linked (h : ∀ i, (x i).Fills g c) (h' : ∀ i, (x' i).Fills g c) (e : 0 < η) (t0 : 0 < t) (l : 3 * η < c * t) (six : 6 ≤ M) {y z : A} {r : ℝ}
    (link : Linked x x' T (M * (p.degree + 3 * t)) η y z) (k : ∀ a ∈ T, rk (p.limStep 𝒰 x (3 * t) a ⊔ p.limStep 𝒰 x' (3 * t) a) < r) :
    (1 - 5 / M) ^ g * rk (p.limStep 𝒰 x t y ⊔ p.limStep 𝒰 x' t z) ≤ r := by
  obtain ⟨m, m', C, c1, pull, ⟨a, rfl, same⟩, β, _, s, agree, det⟩ := link
  have eq {a b} (h : ∀ i w ν, (x' i w).ker (a, ν) = (x' i w).ker (b, ν)) i : (p.probed a).step (x' i) = (p.probed b).step (x' i) := by
    have eq t ν : (p.probed a).config (x' i) t ν = (p.probed b).config (x' i) t ν := Config.ext rfl (funext fun k => by cases k; exacts [h .., rfl])
    ext1; simp only [step, eq]; rfl
  simp only [limStep, ← ultralimit_sup] at k ⊢
  refine le_of_tendsto ((tendsto_rk_ultralimit ..).const_mul _) ?_
  filter_upwards [eventually_all.2 fun b => (tendsto_rk_ultralimit ..).eventually_le_const (k _ (agree b).1)] with i k
  rw [← eq same]
  exact p.rk_sup_le (s := s) (w := (p.degree + 3 * t) * C) (h i) e l (h i) (h' i) (pull i).1 (pull i).2 (by nlinarith [p.degree_pos]) (by nlinarith) six
    (mul_assoc M _ C ▸ det i) (fun b => eq (agree b).2 i ▸ k b) a

variable (𝒰 x g) in
def HasManySolutions : Prop := ∃ s₀ > 0, ∃ m : ℝ, (∀ X, m * ∑ k, rk (X ⊓ p.mark k) ≤ (1 / 7) ^ g * (rk X / 2 + s₀ / 8)) ∧ ∀ᶠ u in 𝓝[>] 0, ∀ᶠ i in 𝒰,
  ((x i (7 * p.degree)).comap (p.conds u)).Determines ∧ (∀ k, 1 - rk ((x i (7 * p.degree)).ker (p.conds u k)) ≤ m) ∧ s₀ ≤ ((x i (p.degree + u)).comap (p.conds u)).count p.mark

theorem HasManySolutions.false (many : p.HasManySolutions 𝒰 x g) (c0 : 0 < c) (h : ∀ i, (x i).Fills g c) (dense : ∀ w > 0, ∀ η > 0, Suffices x T w η)
    (twist : ∀ M > 0, ∀ η > 0, ∃ x' : I → Family K A, (∀ i, (x' i).Fills g c) ∧
      (∀ a ∈ T, (ulim 𝒰 fun i => (p.probed a).value (x' i)) = ulim 𝒰 fun i => (p.probed a).value (x i)) ∧
      ∀ y ∈ T, Suffices x {z ∈ T | Linked x x' T M η y z} (7 * p.degree) η) : False := by
  obtain ⟨s₀, pos, m, marks, many⟩ := many
  obtain ⟨u, u0 : 0 < u, many⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 many
  have d0 := p.degree_pos
  have k0 : (0 : ℝ) < (1 / 7) ^ g := by positivity
  have k1 : (1 / 7 : ℝ) ^ g ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  obtain ⟨γ, g0, small⟩ := exists_pos_mul_lt (mul_pos k0 pos) 32
  have bdd t : BddAbove (Set.range fun a : T => rk (p.limStep 𝒰 x t a)) := ⟨1, Set.forall_mem_range.2 fun _ => rk_le_one _⟩
  let S t := ⨆ a : T, rk (p.limStep 𝒰 x t a)
  have lim := Monotone.tendsto_nhdsGT (f := S) (fun _ _ l => ciSup_mono (bdd _) fun _ => rk_mono (p.limStep_mono _ _ _ l)) 0
  have up : Tendsto (fun t : ℝ => 13 * t) (𝓝[>] 0) (𝓝[>] 0) := by simpa using TendstoNhdsWithinIoi.const_mul (c := 0) (show (0 : ℝ) < 13 by norm_num) tendsto_id
  obtain ⟨t, t0 : 0 < t, flat, -, thin⟩ := (eventually_mem_nhdsWithin.and <| (((lim.comp up).sub lim).eventually_le_const (u := γ) (by simpa)).and
    (up (Ioo_mem_nhdsGT (lt_min (lt_min u0 d0) p.slack_pos)))).exists
  obtain ⟨η, e0, e⟩ := exists_pos_mul_lt (lt_min (mul_pos c0 t0) t0) 3
  simp only [lt_min_iff, Function.comp] at thin e flat
  obtain ⟨y, best⟩ := exists_lt_of_lt_ciSup (sub_lt_self (S t) g0)
  have le {v a} (m : a ∈ T) (l : v ≤ 13 * t) : rk (p.limStep 𝒰 x v a) < S (13 * t) + γ :=
    ((rk_mono (p.limStep_mono _ _ _ l)).trans (le_ciSup (bdd _) ⟨a, m⟩)).trans_lt (lt_add_of_pos_right _ g0)
  have large : s₀ ≤ S (13 * t) + γ := by
    obtain ⟨β, _, s, mem, det⟩ := dense (p.degree + 2 * t) (by positivity) (3 * η) (by positivity)
    obtain ⟨i, a, b⟩ := (Eventually.and (@many (2 * t) ⟨by positivity, by linarith⟩) <| eventually_all.2 fun b =>
      (tendsto_rk_ultralimit ..).eventually_le_const (le (v := 3 * t) (mem b) (by linarith))).exists
    exact a.2.2.trans (p.count_le_of_steps (h i) e0 e.1 (det i) b)
  obtain ⟨M, six, near⟩ := ((eventually_ge_atTop (6 : ℝ)).and ((((tendsto_id.const_div_atTop 5).const_sub 1).pow g).eventually_const_le (u := 1 - γ) (by simpa))).exists
  obtain ⟨x', h', same, link⟩ := twist (M * (p.degree + 3 * (4 * t))) (by positivity) η e0
  obtain ⟨β, _, s, link, det⟩ := link y y.2
  have mono {v} (l : t ≤ v) := rk_mono (p.limStep_mono 𝒰 x y l)
  have const b : exc (p.limStep 𝒰 x (3 * t) (s b)) (p.limStep 𝒰 x (4 * t) y) < 4 * γ := by
    have k := p.rk_sup_le_of_linked (𝒰 := 𝒰) h h' e0 (by positivity) (by nlinarith) six (link b).2 fun a m => (rk_mono (sup_le (p.limStep_mono _ _ _ (by linarith))
      ((p.probed a).step_le_of_value (same a m) (by positivity) (by linarith) thin.2.le))).trans_lt (le m le_rfl)
    refine (excess_mono₃ (show _ ≤ p.limStep 𝒰 x' (4 * t) (s b) from
      (p.probed _).step_le_of_value (same _ (link b).1).symm (by positivity) (by linarith) (show _ ≤ p.slack by linarith)) le_rfl).trans_lt ?_
    have one := rk_le_one (p.limStep 𝒰 x (4 * t) y ⊔ p.limStep 𝒰 x' (4 * t) (s b))
    replace k := (mul_le_mul_of_nonneg_right near (rk_nonneg _)).trans k
    rw [exc, sup_comm]; nlinarith [mono (v := 4 * t) (by linarith)]
  obtain ⟨i, a, b, lo, hi⟩ := (Eventually.and (@many (2 * t + 2 * η) ⟨by positivity, by linarith⟩) <|
    (eventually_all.2 fun b => (tendsto_exc_ultralimit ..).eventually_le_const (const b)).and <| ((tendsto_rk_ultralimit ..).eventually_const_le best).and <|
    (tendsto_rk_ultralimit ..).eventually_le_const (le (v := 4 * t) y.2 (by linarith))).exists
  have := (p.rk_step_le (h i) e0 e.1 (by linarith) a.1 (det i) a.2.1 b y).trans (add_le_add le_rfl (marks _))
  nlinarith

end SteinbergForms.Theta.Pattern
