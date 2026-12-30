import Gln.GaussianModel.SteinbergRankThree.Separation.SpecialFibre.Matching.PairTests
import Gln.GaussianModel.SteinbergRankThree.Separation.SpecialFibre.Basic.RationalMultipliers

noncomputable section
namespace SteinbergRankThree.Separation.Matching
open GaussianFoundations Lin.Sub Filter Topology Coords

variable [Datum] {K : Lin} [Tensor K] {𝒞 : Coords K} {good : Val K → CMPoint → Prop} {ε : ℝ}

structure Pair (𝒞 : Coords K) (good : Val K → CMPoint → Prop) where
  P : Val K
  (y y' : CMPoint)
  left : good P y
  right : good P y'

abbrev Pair.gap (ω : Pair 𝒞 good) (R : ℝ) (a : 𝒞.A) (u u' : RealAddress) : ℝ := 𝒞.meanGap ω.P R a ω.y ω.y' (re u) (re u')

variable (F : Filter (Pair 𝒞 good))

def Collides : Prop := ∀ a, ∀ ε > 0, ∀ᶠ ω in F, 𝒞.gap ω.P a ω.y ω.y' 0 0 ≤ ε

def Matched (u u' : Pair 𝒞 good → RealAddress) : Prop := ∀ a, Plain a → ∀ ε > 0, ∀ᶠ R in atTop, ∀ᶠ ω in F, ω.gap R a (u ω) (u' ω) ≤ ε

variable {F} {u u' v v' : Pair 𝒞 good → RealAddress}

variable (good) in
theorem exists_gap_le (a) (p : 0 < ε) : ∃ r > 0, ∀ (ω : Pair 𝒞 good) R u v v', ‖v - v'‖ ≤ r → ω.gap R a u v ≤ ω.gap R a u v' + ε := by
  obtain ⟨r, q, h⟩ := exists_re_mem (𝒞.eventually_meanGap a p)
  refine ⟨r, q, fun ω R u v v' l => (𝒞.meanGap_triangle _ _ _ _ ω.y' _ _ (re v') _).trans (add_le_add le_rfl ?_)⟩
  rw [meanGap_comm]; simpa using h _ l ω.P R ω.y' (re v')

theorem Collides.gap_le (c : Collides F) (a R ρ) (p : 0 < ε) : ∀ᶠ ω in F, ∀ v, ‖v‖ ≤ ρ → ω.gap R a v v ≤ ε := by
  have q : 0 < ε / 3 := by positivity
  obtain ⟨r, r0, h⟩ := exists_re_mem (𝒞.eventually_gap a q)
  obtain ⟨t, -, cover⟩ := (isCompact_closedBall (0 : RealAddress) (ρ + |R|)).elim_nhds_subcover (Metric.closedBall · r) fun x _ => Metric.closedBall_mem_nhds x r0
  choose b e using 𝒞.affine a 1
  filter_upwards [t.eventually_all.2 fun x _ => c (b (re x)) _ q] with ω k v l
  refine mean_le fun w m => ?_
  obtain ⟨x, x₁, x₂⟩ := Set.mem_iUnion₂.1 (cover (mem_closedBall_zero_iff.2 (norm_add_le_of_le l m)))
  have k : 𝒞.gap ω.P a ω.y ω.y' (re x) (re x) ≤ ε / 3 := by simpa [gap, e] using k x x₁
  have h y : 𝒞.gap ω.P a y y (re v + re w) (re x) ≤ ε / 3 := by simpa using h _ (mem_closedBall_iff_norm.1 x₂) ω.P y (re x)
  linarith [abs_le.1 (𝒞.abs_gap_sub_le ω.P a ω.y ω.y' (re v + re w) (re v + re w) (re x) (re x)), h ω.y, h ω.y']

theorem Collides.const (c : Collides F) (x) : Matched F (fun _ => x) fun _ => x :=
  fun a _ _ p => .of_forall fun R => (c.gap_le a R _ p).mono fun _ h => h x le_rfl

theorem Laws.gap_add_le (H : Laws 𝒞 good) {a : 𝒞.A} (l : Plain a) (p : 0 < ε) : ∃ δ > 0, ∀ᶠ R in atTop, ∀ {F : Filter (Pair 𝒞 good)} {u u'},
    Collides F → Matched F u u' → ∀ᶠ ω in F, ∀ v v', ω.gap R a v v' ≤ δ → ω.gap R a (v + u ω) (v' + u' ω) ≤ ε := by
  obtain ⟨η, q, hη⟩ := exists_pos_mul_lt p 20
  obtain ⟨n, w, R₁, h₁⟩ := H.translation a η q
  obtain ⟨R₂, h₂⟩ := H.uniform_dist a n q
  obtain ⟨δ, d, hδ⟩ := exists_pos_mul_lt q n
  refine ⟨δ, d, ?_⟩
  filter_upwards [eventually_ge_atTop R₁, eventually_ge_atTop R₂, 𝒞.eventually_meanGap_shift ‖w‖ d] with R l₁ l₂ shift F u u' c m
  obtain ⟨S, m, s₁, s₂⟩ := ((m a l η q).and ((eventually_ge_atTop R₁).and (eventually_ge_atTop R₂))).exists
  filter_upwards [m, c.gap_le a S ‖w‖ d] with ω m c v v' near
  obtain ⟨X, h₁⟩ := h₁ ω.P ω.y ω.left (re (u ω))
  obtain ⟨r, h₂⟩ := h₂ ω.P ω.y' ω.right (re (u' ω)) (re <| w ·) X
  let A y x := ω.P.red (𝒞.val a y 0 x); let B y x := X.relImage (pi fun j => ω.P.red (𝒞.val a y 0 (x + re (w j))))
  have k R (l : R₁ ≤ R) v v' e (h : ∀ j, ω.gap R a (v + w j) (v' + w j) ≤ e) :
      |ω.gap R a (v + u ω) (v' + u' ω) - mean R fun t => dist (A ω.y' (re v' + t + re (u' ω))) (B ω.y' (re v' + t))| ≤ η + n * e := by
    rw [Pair.gap, meanGap, ← mean_sub]
    refine (abs_mean_le_mean ..).trans <| (mean_le_add (g := fun t => dist (A ω.y (re v + t + re (u ω))) (B ω.y (re v + t)))
      (k := fun t => ∑ j, 𝒞.gap ω.P a ω.y ω.y' (re (v + w j) + t) (re (v' + w j) + t)) fun t _ => ?_).trans (add_le_add (h₁ R l _) ?_)
    · simp only [gap, map_add, add_right_comm _ _ (re t)]
      have : dist (B ω.y (re v + re t)) (B ω.y' (re v' + re t)) ≤ _ := dist_relImage ..
      rw [dist_self, zero_add, dist_pi] at this
      grw [dist_comm (A _ _) (B ω.y' _), abs_dist_sub_le, ← this]; exact dist_triangle ..
    · rw [mean_sum .univ]; exact (Finset.sum_le_sum fun j _ => h j).trans (by simp)
  have k₁ := k S s₁ 0 0 δ fun j => c _ (by simpa using norm_le_pi_norm w j)
  have k₂ := k R l₁ v v' (2 * δ) fun j => by
    simp only [Pair.gap, map_add]; linarith [abs_le.1 (shift ω.P a ω.y ω.y' (re v) (re v') _ (norm_le_pi_norm w j))]
  rw [zero_add, zero_add] at k₁
  linarith [abs_le.1 k₁, abs_le.1 k₂, abs_le.1 (h₂ S s₂ (re 0)), abs_le.1 (h₂ R l₂ (re v'))]

namespace Matched

theorem congr (h : Matched F u u') (a : ∀ ω, u ω = v ω) (b : ∀ ω, u' ω = v' ω) : Matched F v v' := funext a ▸ funext b ▸ h

theorem of_tendsto (h : Matched F u u') (t : Tendsto (fun ω => v ω - u' ω) F (𝓝 0)) : Matched F u v := fun a l ε p => by
  obtain ⟨r, q, k⟩ := exists_gap_le good a (half_pos p)
  filter_upwards [h a l _ (half_pos p)] with R h
  filter_upwards [h, t (Metric.closedBall_mem_nhds _ q)] with ω h t
  linarith [k ω R (u ω) _ _ (mem_closedBall_zero_iff.1 t)]

theorem left (h : Matched F u u') (d : Dˣ) (k : ∀ x ∈ Addr.lattice 1, addr d * x ∈ Addr.lattice 1) :
    Matched F (fun ω => reLeft (addr d) (u ω)) fun ω => reLeft (addr d) (u' ω) := fun a l ε p => by
  obtain ⟨b, e⟩ := 𝒞.affine a d 0
  obtain ⟨C, c, B, _, le⟩ := exists_mean_le_mul (unitAddr d) 1
  obtain ⟨δ, q, s⟩ := exists_pos_mul_lt p B
  simp only [add_zero] at e
  filter_upwards [(tendsto_id.const_mul_atTop c).eventually (h b (fun x m y s u => by rw [e, e, mul_add, l (k x m)]) δ q), eventually_gt_atTop 0] with R h r
  filter_upwards [h] with ω h
  grw [← s, ← h]
  refine (le _ (by fun_prop) (fun _ => gap_nonneg ..) R r).trans ?_
  simp only [Pair.gap, meanGap, gap, e, mul_add, re_reLeft, id, Units.val_one, mul_one, val_unitAddr, le_rfl]

theorem neg (h : Matched F u u') : Matched F (-u) (-u') :=
  (h.left (-1) (by simp)).congr (by simp [reLeft_apply]) (by simp [reLeft_apply])

theorem dilate (h : Matched F u u') (k) : Matched F (fun ω => dilRe k (u ω)) fun ω => dilRe k (u' ω) := by
  have e x : addr (Units.map (algebraMap E D).toMonoidHom (beta ^ k)) * x = x * (dil ^ k).1.1 := by rw [← dil_mul_comm, val_dil_zpow]; simp
  refine (h.left _ fun x m => e x ▸ mul_dil_mem_lattice.2 m).congr (fun _ => ?_) fun _ => ?_ <;> exact re_injective (by rw [re_reLeft, e, re_dilRe])

variable (H : Laws 𝒞 good) (c : Collides F)
include H c

theorem add (h : Matched F u u') (k : Matched F v v') : Matched F (u + v) (u' + v') := fun a l ε p => by
  obtain ⟨δ, q, s⟩ := H.gap_add_le l p
  filter_upwards [s, h a l δ q] with R s h
  filter_upwards [s c k, h] with ω s using s _ _

theorem sub (h : Matched F u u') (k : Matched F v v') : Matched F (u - v) (u' - v') := by simpa only [sub_eq_add_neg] using h.add H c k.neg

theorem nsmul (h : Matched F u u') (n : ℕ) : Matched F ((n : ℝ) • u) ((n : ℝ) • u') := by
  induction n with
  | zero => exact (c.const 0).congr (by simp) (by simp)
  | succ n k => simpa [add_smul] using k.add H c h

theorem eq_zero [F.NeBot] (h : Matched F u u') {x} (a : ∀ ω, u ω = 0) (b : ∀ ω, u' ω = x) : x = 0 := by
  by_contra n
  obtain ⟨k, m⟩ := exists_mem_shell n
  obtain ⟨δ, p, clear⟩ := H.windows.clear
  have q : 0 < δ / 3 := by positivity
  obtain ⟨R, clear, h⟩ := (clear.and ((h.congr a b).dilate k _ plain_ruler _ q)).exists
  obtain ⟨ω, h, c⟩ := (h.and (c.gap_le 𝒞.ruler R 0 q)).exists
  specialize clear ω.P ω.y' ω.right 0 _ m; specialize c 0 (by simp)
  simp only [Pair.gap, map_zero, zero_add] at h c clear
  linarith [𝒞.meanGap_triangle ω.P R 𝒞.ruler ω.y' ω.y ω.y' 0 0 (re (dilRe k x)), 𝒞.meanGap_comm ω.P R 𝒞.ruler ω.y ω.y' 0 0]

end Matched
end SteinbergRankThree.Separation.Matching
