import Gln.GaussianModel.SteinbergForms.Lamination.Forests.Defs
import Gln.GaussianModel.SteinbergForms.Lamination.Forests.MonomialIdealSums
noncomputable section
namespace SteinbergForms.Lam
open GaussianFoundations Maass RankTwoForms SteinbergRankThree.Half SteinbergRankThree.Lam SteinbergRankThree.Lam.Cuts Filter Topology MeasureTheory Function
open SteinbergRankThree (AdicField ℓ)
open scoped NNReal Pointwise
open Finset

variable [Datum] {σ : Scale} {K : Lin} [Tensor K] [ValuedField K] [AdicField σ K] {V ι κ : Type} {top ε : ℝ}

def Edge.shape (e : Edge V) (p : Fin 2 → ℕ) (ψ : Cell 𝔾) (θ : Fin 2 → (V → Hs₂) → ℝ≥0) (g : V → LeafGroup) : Set Width :=
  {β | ∃ δ t, (e.dist δ = θ ∧ ∀ j, p j * β j ≤ t j) ∧ (e.addr δ g, t) ∈ ψ}

variable [Fintype V]

theorem Edge.isShape (e : Edge V) {p : Fin 2 → ℕ} {ψ : Cell 𝔾} (l : ∀ j, ψ.peak j ≤ p j * (top / 2)) : IsShape (V → Γ) top (e.shape p ψ) where
  lower := fun ⟨δ, t, a, b⟩ l => ⟨δ, t, ⟨a.1, fun j => (mul_le_mul_of_nonneg_left (l j) (by simp)).trans (a.2 j)⟩, b⟩
  lt := fun ⟨δ, t, a, b⟩ => by
    have this (j : Fin 2) := lt_of_mul_lt_mul_left (((a.2 j).trans_lt (Cell.lt_peak b j)).trans_le (l j)) (by simp)
    rw [Fin.sum_univ_two]; linarith [this 0, this 1]
  measurable θ β := IsOpen.measurableSet (isOpen_iff_eventually.2 fun g ⟨δ, t, a, b⟩ =>
    ((ψ.isOpen.preimage ((e.continuous_addr δ).prodMk continuous_const)).eventually_mem b).mono fun _ b => ⟨δ, t, a, b⟩)
  smul := by rintro _ g β γ ⟨δ, t, ⟨rfl, a⟩, b⟩; obtain ⟨ε, x, y⟩ := e.exists_smul γ δ; exact ⟨ε, t, ⟨x, a⟩, y g ▸ b⟩

variable (V) in
theorem exists_decaysPolynomially : ∃ δ, DecaysPolynomially (Polarisation.pi fun _ : V => polarisation).ω δ :=
  exists_decaysPolynomially_of_ample (Polarisation.ample _) (n := (m + 1) * peakDeg m * 2 * Fintype.card V) fun z => by
    simp only [pow_mul]
    exact prod_le_pow_card _ _ _ fun v _ => prod_le_pow_card _ _ _ fun j _ => pow_le_pow_left' ((canon_le _).trans
      (pow_le_pow_left' (((height_pi_le (z := z v)).1 (((height_pi_le (z := z)).1 le_rfl).2 v)).2 j) _)) _

variable [DecidableEq V]

theorem Edge.exists_ends (e : Edge V) (j) : ∃ c : ℝ≥0, (IsNef fun (_ : σ) (_ : V → LeafGroup) (_ : V → Hs₂) => c) ∧ ∀ z, c * e.ends j z = ∏ v, canon (z v j) ^ e.deg v := by
  simp only [ends, deg, pow_add, prod_mul_distrib]
  rcases e.start with u | x
  · exact ⟨1, .one, by simp⟩
  obtain ⟨γ, h⟩ := exists_logForm_eq (x.2 j)
  obtain ⟨𝕜, c⟩ := (Coef.eventually_mem (logForm γ (x.2 j))⁻¹).exists
  exact ⟨_, (isFn_const c).nef.isNef, by simp [h]⟩

variable [Fintype ι] {T : DisjointFramings K V} {e : ι → Edge V} {α : ι → Cell 𝔾} {c : κ → ι → Cell 𝔾} {w : V → Width} {ρ : σ → (V → LeafGroup) → (V → Hs₂) → ℝ≥0}

omit [Fintype ι] in
theorem IsForest.across (h : IsForest e) {U : ι → Set Gd} {c : ι → ℕ} (b : ∀ k, (e k).Bears (U k) (c k)) (p pos)
    (root : ∀ k i g z y, ρ i g (update z (e k).tip y) = ρ i g z) : (cross e b p pos).Across ρ := fun S θ g k => by
  choose! δ a _ using fun v o => show ∃ _, _ from k v o
  refine (h.isAxes δ (S ×ˢ univ) (f := fun z i g => ρ i g z) (by simp [root])).imp fun d k x u => ?_
  obtain ⟨Q, _, A, φ, k, l⟩ := k x u
  have this (x) (u : x ∈ S ×ˢ univ) : uncurry θ x = uncurry (fun k => (e k).dist (δ k)) x := (congrFun (a _ (mem_product.1 u).1) x.2).symm
  exact ⟨Q, ‹_›, A, φ, this x u ▸ k, fun y v => this y v ▸ l y v⟩

theorem Needs.eventually_wide (r : Needs w ρ) {c : ι → ℕ} {t : ι → Width} (l : ∀ v j, w v j + unitThicknessEdgeWidthCost * ∑ k, (e k).deg v * (c k * t k j) < (T v).w j) :
    ∀ᶠ q : ℝ in 𝓝[>] 0, ∀ p : ι → Fin 2 → ℕ, (∀ k j, p k j * q ≤ t k j + q) → ∃ Θ, IsWide (Polarisation.pi fun _ => polarisation).ω Θ ∧
      ∀ᶠ i in σ.𝒰, ∀ g z, T.metric i g z * ρ i g z = Θ i g z * (∏ k, (e k).twist (p k) z ^ c k) ^ expo (5 * (2 * q)) i := by
  filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (eventually_all.2 fun v => eventually_all.2 fun j => (Continuous.tendsto' (f := fun q : ℝ =>
    w v j + unitThicknessEdgeWidthCost * ∑ k, (e k).deg v * (c k * (t k j + q))) (by fun_prop) 0 _ (by simp)).eventually_lt_const (l v j))] with q (o : 0 < q) l p round
  let d (v j) := ∑ k, (e k).deg v * (graphTwist * p k j * c k)
  let u (v) : Width := fun j => d v j * (5 * (2 * q))
  have u₀ (v) : 0 ≤ u v := fun j => by dsimp [u]; positivity
  have spare (v) : ((T v).w - w v - u v).Pos := fun j => by
    suffices u v j ≤ unitThicknessEdgeWidthCost * ∑ k, (e k).deg v * (c k * (t k j + q)) by dsimp only [Pi.sub_apply]; linarith [l v j]
    simp only [u, d, unitThicknessEdgeWidthCost]; push_cast; rw [sum_mul, mul_sum]; refine sum_le_sum fun k _ => ?_
    grw [← round k j]; exact le_of_eq (by ring)
  choose a nef eq using fun k => (e k).exists_ends (σ := σ)
  refine ⟨_, ((IsWide.pi fun v => isWide_metric (spare v)).mul_right r.isNef).mul_right
    ((IsNef.prod (s := univ) fun k _ => .prod (s := univ) fun j _ => (nef k j).pow (graphTwist * p k j * c k)).power (.expo (5 * (2 * q)))), ?_⟩
  filter_upwards [eventually_all.2 fun v => metric_add (spare v).le (add_nonneg (r.nonneg v) (u₀ v)), eventually_all.2 fun v => metric_add (r.nonneg v) (u₀ v),
    eventually_all.2 fun v => eventually_all.2 fun j => eventually_exponent_nat_mul (d v j) (5 * (2 * q))] with i x y f g z
  have : (∏ k, ∏ j, a k j ^ (graphTwist * p k j * c k)) * ∏ k, (e k).twist (p k) z ^ c k = ∏ v, ∏ j, canon (z v j) ^ d v j := by
    simp only [Edge.twist, ← prod_pow, ← pow_mul, ← prod_mul_distrib, ← mul_pow, eq, d, ← prod_pow_eq_pow_sum]
    rw [Finset.prod_comm, Finset.prod_comm (s := (univ : Finset V))]; exact prod_congr rfl fun _ _ => Finset.prod_comm
  rw [mul_assoc, ← mul_pow]; erw [this]
  simp only [sub_sub, sub_add_cancel] at x ⊢
  rw [show (∏ v, ∏ j, canon (z v j) ^ d v j) ^ expo (5 * (2 * q)) i = ∏ v, metric (u v) i (g v) (z v) by simp only [metric, u, f, pow_mul, prod_pow]]
  simp only [DisjointFramings.metric, piWeight, x, y, prod_mul_distrib]; ring

omit [Datum] [Fintype ι] in
theorem exists_round (t : ι → Width) (h : ∀ k j, 0 ≤ t k j) {q : ℝ} (o : 0 < q) :
    ∃ p : ι → Fin 2 → ℕ, (∀ k j, 0 < p k j) ∧ (∀ k j, t k j ≤ p k j * q) ∧ ∀ k j, p k j * q ≤ t k j + q :=
  ⟨fun k j => ⌊t k j / q⌋₊ + 1, by simp, fun _ _ => ((div_lt_iff₀ o).1 (Nat.lt_succ_floor _)).le,
    fun k j => by simpa [add_mul] using (le_div_iff₀ o).1 (Nat.floor_le (div_nonneg (h k j) o.le))⟩

theorem DisjointFramings.Fits.exists_room (h : T.Fits e α w) (r : Needs w ρ) (root : ∀ k i g z y, ρ i g (update z (e k).tip y) = ρ i g z) :
    ∃ (c : ι → ℕ) (b : ∀ k, (e k).Bears (α k).supp (c k)) (p pos : _) (top : ℝ),
      (cross e b p pos).Room (.pi fun _ => polarisation) T.cocycle T.metric ρ top ∧ ∀ k j, (α k).peak j ≤ p k j * (top / 2) := by
  obtain ⟨c, b, l⟩ := h.out
  obtain ⟨q, wide, o : 0 < q⟩ := ((r.eventually_wide l).and self_mem_nhdsWithin).exists
  obtain ⟨p, pos, x, y⟩ := exists_round _ (fun k => (α k).peak_nonneg) o
  exact ⟨c, b, p, pos, 2 * q, ⟨by positivity, exists_decaysPolynomially V, h.forest.across b p pos root, T.isMetric,
    r.isNef.isSchwarz.of_mul (.pi fun _ => isMetric_metric _) r.isWeight, T.keeps.mul_right r.keeps, wide p y⟩, by simpa using x⟩

section
variable {U : ι → Set Gd} {d : ι → ℕ} {b : ∀ k, (e k).Bears (U k) (d k)} {p : ι → Fin 2 → ℕ} {pos : ∀ k j, 0 < p k j}

omit [DecidableEq V] [Fintype ι] in
theorem localSum_le_ker {L : Cuts K (V → Hs₂) (V → LeafGroup)} :
    localSum L e c ≤ (cross e b p pos).ker L fun y g => ∀ x, ∃ k ∈ y.S, y.β k ∈ (e k).shape (p k) (c x k) (y.θ k) g := fun s h =>
  Cross.mem_ker_of fun y Z meas k g₀ o => by
    by_cases! q : ∃ k ∈ y.S, ∃ j, p k j * y.β k j ≤ 0
    · obtain ⟨k, a, j, l⟩ := q; exact Cross.mem_box a j (mem_vanishTo_of_nonpos l (only_univ_cut meas s))
    choose! δ a _ using fun v u => show ∃ _, _ from (k g₀ o).1.2 v u
    refine only_mem_of_fine meas ((h y.S δ fun k j => p k j * y.β k j).mono fun Y h l => map_mem_biSup 1 (h fun x => ?_) fun k u =>
      (iSup_le fun j s h => Cross.mem_box u j (a k u ▸ h) : _ ≤ (cross e b p pos).box L y))
    obtain ⟨k, u, ε, t, ⟨f, l⟩, o⟩ := (k _ (l Y.mem)).2 x
    exact ⟨k, u, ε, f.trans (a k u).symm, Cell.mem_of_le o (q k u) l⟩

omit [DecidableEq V] in
theorem series_mem_edge {L : Label K (V → Hs₂) (V → Γ) (V → LeafGroup)} {j μ θ a φ Z k ψ η} (h : (cross e b p pos).IsPiece j L.toCuts μ top θ a φ) (o : 0 ≤ top)
    (ac : (cross e b p pos).Across ρ) (meas : MeasurableSet Z) (sh : IsShape (V → Γ) top ((e k).shape (p k) ψ)) (sub : ψ.supp ⊆ U k) (q : 0 ≤ ε)
    (le : ∀ j, p k j * ε ≤ η) (out : ∀ g ∈ Z, (a k · + ε) ∉ (e k).shape (p k) ψ (θ k) g) : L.series j (L.only Z φ) ∈ (e k).ker L.toCuts (ψ.lower η) := by
  have := h.series_mem (O := fun x g => k ∈ x.S ∧ (x.β k · + ε) ∈ (e k).shape (p k) ψ (x.θ k) g) o ac meas (fun _ _ _ => .imp_right sh.smul) fun x g z ⟨s, b⟩ =>
    ⟨k, s, (_root_.em _).imp (fun e => ⟨e, by by_contra! l; exact out g z (sh.lower (e ▸ b) fun j => by simp [(l j).le])⟩)
      (⟨·, sh.lt (sh.lower b fun _ => by simp [q])⟩)⟩
  refine Edge.mem_ker.2 fun δ t Y meas h => ?_
  obtain rfl | ⟨g, y⟩ := Y.eq_empty_or_nonempty; simp
  have f (j) : p k j * (t j / p k j) = t j := mul_div_cancel₀ _ (mod_cast (pos k j).ne')
  refine map_mem_biSup 1 (Cross.mem_ker.1 this ⟨{k}, fun _ => (e k).dist δ, fun _ j => t j / p k j⟩ Y meas fun g y =>
    ⟨⟨fun _ j => div_nonneg ((h g y).1 j).le (by simp), fun _ u => ?_⟩, by simp, δ, _, ⟨rfl, fun j => ?_⟩, (h g y).2⟩) ?_
  · obtain rfl := mem_singleton.1 u; exact ⟨δ, rfl, sub (Cell.mem_supp (h g y).2)⟩
  · simp [mul_add, f, le]
  · rintro ⟨_, j⟩ u s l
    obtain rfl := mem_singleton.1 (mem_product.1 u).1
    exact vanishTo_le_boxIdeal _ t j (f j ▸ l)

end

theorem DisjointFramings.Fits.dim_le [Finite κ] (h : T.Fits e α w) (r : Needs w ρ) (root : ∀ k i g z y, ρ i g (update z (e k).tip y) = ρ i g z) (le : ∀ x, c x ≤ α)
    (o : 0 < ε) : dim (T.sectionsIn ρ ⊓ localSum T.label.toCuts e c) ≤ dim (⨆ x, T.sectionsIn ρ ⊓ ⨅ k, (e k).ker T.label.toCuts ((c x k).lower ε)) := by
  obtain ⟨_, b, p, pos, top, room, l⟩ := h.exists_room r root
  have sh (x k) := (e k).isShape fun j => (Cell.peak_mono (le x k) j).trans (l k j)
  obtain ⟨η, q, small⟩ := (eventually_all.2 fun k => eventually_all.2 fun j =>
    ((continuous_const_mul (p k j : ℝ)).tendsto' 0 0 (by simp)).eventually_le_const o).exists_gt
  exact (dim_mono (inf_le_inf_left _ localSum_le_ker)).trans <| room.dim_le T.label T.source.dim_ne_top sh q fun x θ a _ _ φ h Z meas out =>
    Submodule.mem_iSup_of_mem x ⟨(h.feeds (T.isMetric.1.mul r.isWeight) room.keeps meas).2, (Submodule.mem_iInf _).2 fun k =>
      series_mem_edge h room.pos.le room.across meas (sh x k) (Cell.supp_subset (le x k)) q.le (small k) fun g z => out g z k⟩

end SteinbergForms.Lam
