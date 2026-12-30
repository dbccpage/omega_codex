import Gln.GaussianModel.RankTwo.Leaf.JetValueComparison.BoundedOrderComparison

noncomputable section
namespace RankTwoForms.Leaf.JetValueComparison
open GaussianFoundations GaussianFoundations.Galois Maass Planes Lin.Sub Filter Topology Finset
open Angle (spot mesh)
open GaussianFoundations.Motives (Qbar)
open scoped BigOperators

variable {τ : Scale} {F : Lin} [Tensor F] {𝒜 : Line τ F} {𝓛 : Leaf 𝒜} (H : Heights 𝓛.toFunctions) (X Z : Sys 𝓛) {σ ε η : ℝ} {m v : ℕ}

namespace Sys

def Invariant (σ : ℝ) : Prop := ∀ᶠ z in generic, ∀ w : Pt, w.2 = 0 → dist (X.fn z) (X.fn (z + w)) ≤ σ

def relations (v : ℕ) (ε : ℝ) (s : Finset Qbar) : F.Sub (Fin v) := 𝒜.relations v ε s fun y => X.fn (0, y)

theorem excess_top_relations_insert [DecidableEq Qbar] (s y) : exc ⊤ (X.relations v ε (insert y s)) =
    exc ⊤ (X.relations v ε s) + exc (X.relations v ε s) (𝒜.zeros v y ε ⊔ (X.fn (0, y)).pow _) := by
  rw [relations, Line.relations, inf_insert, inf_comm, excess_inf_eq_add, top_inf_eq]; rfl

theorem exists_relations (v : ℕ) (p : 0 < σ) (e : 0 < ε) :
    ∀ Z, ∃ s, Disjoint Z s ∧ #s * ε ≤ v / σ ∧ ∀ y ∉ Z, exc (X.relations v ε s) (𝒜.zeros v y ε ⊔ (X.fn (0, y)).pow _) ≤ σ * ε := by
  classical
  intro Z; by_contra! n
  have b (s) : exc ⊤ (X.relations v ε s) ≤ v := (excess_le_rk₂ ..).trans (by simp)
  have h (k : ℕ) : ∃ s, Disjoint Z s ∧ #s ≤ k ∧ k * (σ * ε) ≤ exc ⊤ (X.relations v ε s) := by
    induction k with
    | zero => exact ⟨∅, by simp⟩
    | succ k h =>
      obtain ⟨s, d, c, h⟩ := h
      obtain ⟨y, z, l⟩ := n s d (by grw [c, le_div_iff₀ p, ← b s]; linarith)
      exact ⟨insert y s, by simp [d, z], by grw [card_insert_le, c], by rw [excess_top_relations_insert]; push_cast; linarith⟩
  obtain ⟨k, l⟩ := exists_lt_nsmul (mul_pos p e) (v : ℝ)
  obtain ⟨s, -, -, h⟩ := h k
  exact l.not_ge (by simpa using h.trans (b s))

theorem exists_enum [DecidableEq Qbar] {Z s : Finset Qbar} (k : Disjoint Z s) : ∃ y : ℕ → Qbar, y.Injective ∧ (∀ j, y j ∉ Z) ∧ (range #s).image y = s := by
  let u := (Z ∪ s).finite_toSet.infinite_compl.natEmbedding
  have a (j) : (u j).1 ∉ Z ∪ s := (u j).2
  have b (j) := (s.equivFin.symm j).2
  have i : Function.Injective fun j => if h : j < #s then (s.equivFin.symm ⟨j, h⟩).1 else u j := fun i j => by
    dsimp only; split_ifs <;> first | (simp; done) | grind
  exact ⟨_, i, by rw [Finset.disjoint_right] at k; grind, eq_of_subset_of_card_le (by grind) (by simp [card_image_of_injective _ i])⟩

theorem excess_zeros_sup_le_of_dist_le {Γ Δ : F.Sub (Fin v)} {y z w} (e : ε ∈ Set.Ioc (0 : ℝ) v) (l : Δ ≤ 𝒜.zeros v y ε ⊔ (X.fn z).pow _) (h : dist (X.fn z) (X.fn w) ≤ σ) :
    exc Γ (𝒜.zeros v y ε ⊔ (X.fn z).pow _) ≤ exc Γ (Δ ⊔ 𝒜.zeros v y ε ⊔ (X.fn w).pow _) + ε * σ := by
  refine (excess_triangle₄ ..).trans (add_le_add le_rfl ?_)
  have := e.1
  grw [sup_assoc, excess_sup_le₂, excess_eq_zero₂.2 l, excess_zeros_sup_pow_eq_mul _ e.1.le e.2 (X.off _) (X.off _), excess_le_dist₂, dist_comm, h, zero_add]

theorem Invariant.count {X : Sys 𝓛} (h : X.Invariant σ) (p : 0 ≤ σ) (v : ℕ) (M : ℝ) (q : 0 < v) : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∃ Z, ∀ s, Disjoint Z s → #s * ε ≤ M →
    exc ⊤ (X.relations v ε s) ≤ v * corank X.fn + X.size + 1 + σ * M := by
  classical
  obtain ⟨Z₀, h⟩ := eventually_generic_iff.1 h
  obtain ⟨d, b, n⟩ := ((𝓛.bounded (𝓛.jets_size X.jets) (𝓛.const ⊥) ⟨_, ∅, by simp, by simpa using disjoint_compl_right, X.off, fun _ => Class.bot _⟩ v M 1
    one_pos).and (eventually_gt_atTop 0)).exists
  filter_upwards [b, Ioc_mem_nhdsGT (Nat.cast_pos.2 q)] with ε ⟨Z, b⟩ e
  refine ⟨Z ∪ Z₀, fun s k l => ?_⟩
  obtain ⟨y, i, z, r⟩ := exists_enum k
  simp only [notMem_union] at z
  let Γ (j) := X.relations v ε ((range j).image y)
  specialize b #s y Γ l i (fun j => (z j).1) fun _ _ l => by unfold Γ relations Line.relations; exact inf_mono (image_subset_image (range_mono l))
  simp only [sup_bot_eq] at b
  have : ∑ j ∈ range #s, (exc ⊤ (Γ (j + 1)) - exc ⊤ (Γ j) - ε * σ) ≤ v * corank X.fn + X.size + 1 := by
    refine le_trans ?_ (b.trans (by simp [corank]))
    refine sum_le_sum fun j _ => le_expect (nonempty_range_iff.2 n.ne') fun i _ => ?_
    simp only [Γ, range_add_one, image_insert, excess_top_relations_insert, add_sub_cancel_left, sub_le_iff_le_add]
    refine X.excess_zeros_sup_le_of_dist_le e ?_ (by simpa using h (y j) (z j).2 0 (spot d i, 0) rfl)
    rw [relations, Line.relations, inf_insert]; exact inf_le_left
  rw [sum_sub_distrib, sum_range_sub fun j => exc ⊤ (Γ j)] at this
  simp [Γ, r, show X.relations v ε ∅ = ⊤ from rfl] at this
  linarith only [this, mul_le_mul_of_nonneg_left l p]

theorem rk_relations_le (p : 0 ≤ ε) (l : m ≤ v) (s) : rk (X.relations m ε s) ≤ rk (X.relations v ε s ⊓ 𝒜.polys v m) := by
  obtain ⟨i, r, z⟩ := incl_spec 𝒜 l
  rw [← Lin.Map.rk_image_eq _ _ i]
  refine rk_mono (le_inf (Finset.le_inf fun y k => (Lin.Map.image_mono _ (Finset.inf_le k)).trans ?_) ((Lin.Map.image_mono _ le_top).trans r))
  grw [Lin.Map.image_sup, z y ε p, mulBy_pow 𝒜 (X.off _)]

end Sys

variable {H} in
theorem Stage.lack_le_relations (x : Stage H) {Γ} (h : IsIdeal 𝒜 Γ) (l : x.cut + x.ε ≤ m) (u : m + x.ε ≤ 2 * x.cut) (s A θ) :
    x.lack x.cut Γ A θ ≤ x.lack x.cut (X.relations x.v x.ε s) A θ +
      7 * (exc (X.relations x.v x.ε s) Γ + exc ⊤ (X.relations m x.ε s) - exc ⊤ (Γ ⊔ 𝒜.zeros x.v 0 m)) := by
  have p := x.pos; have q := x.cut_pos
  have v : x.v = 3 * x.cut := by unfold cut; ring
  have mv : (m : ℝ) ≤ x.v := by linarith
  have r := X.rk_relations_le p.le (Nat.cast_le.1 mv) s
  obtain ⟨k, k₁, k₂⟩ : ∃ k : ℕ, x.cut ≤ k * x.ε ∧ k * x.ε ≤ x.cut + x.ε :=
    ⟨⌈x.cut / x.ε⌉₊, (div_le_iff₀ p).1 (Nat.le_ceil _), by grw [Nat.ceil_lt_add_one (by positivity)]; apply le_of_eq; field_simp⟩
  have step (y) (j : ℕ) (l : j ≤ k) : (𝒜.mulBy x.v x.v y x.ε ^ j).image (X.relations x.v x.ε s ⊓ 𝒜.polys x.v m ⊔ 𝒜.zeros x.v 0 m) ≤
      X.relations x.v x.ε s ⊓ 𝒜.polys x.v (m + j * x.ε) ⊔ 𝒜.zeros x.v 0 m := by
    induction j with
    | zero => simp
    | succ j h =>
      rw [pow_succ']; refine (Lin.Map.image_comp ..).trans_le ((Lin.Map.image_mono _ (h (by omega))).trans ?_)
      rw [Lin.Map.image_sup, Nat.cast_succ, add_one_mul, ← add_assoc]
      have : (j + 1 : ℝ) ≤ k := mod_cast l
      exact sup_le_sup (mulBy_relations 𝒜 (mod_cast p.le) (by positivity) (by nlinarith) s fun _ => X.off _) (isIdeal_zeros 𝒜 mv ..)
  have main := x.mul_lack_le (A := A) (θ := θ) x.cut_le h fun y j l => (step y j l).trans (sup_le_sup_right inf_le_left _)
  clear step
  generalize X.relations x.v x.ε s = R at *
  grw [x.lack_sup q, x.lack_zeros q.le l, add_zero] at main
  have e : exc Γ (R ⊓ 𝒜.polys x.v m ⊔ 𝒜.zeros x.v 0 m) ≤ exc R Γ + exc ⊤ (X.relations m x.ε s) - exc ⊤ (Γ ⊔ 𝒜.zeros x.v 0 m) := by
    have a := rk_sup_add_inf (R ⊓ 𝒜.polys x.v m) (𝒜.zeros x.v 0 m)
    rw [inf_assoc, (𝒜.isCompl_zeros m.cast_nonneg mv).symm.inf_eq_bot, 𝒜.rk_zeros m.cast_nonneg mv] at a
    refine (excess_mono₃ (le_sup_left (b := 𝒜.zeros x.v 0 m)) le_rfl).trans ?_
    grw [excess_swap₂, excess_sup_right_le, excess_mono₃ inf_le_left le_rfl, excess_of_ge₂ le_top, excess_of_ge₂ le_top]
    simp at a ⊢; linarith
  grw [← e]
  exact le_of_mul_le_mul_left (by nlinarith [exc_nonneg Γ (R ⊓ 𝒜.polys x.v m ⊔ 𝒜.zeros x.v 0 m)]) (q.trans_le k₁)

theorem exists_invariant (p : 0 < η) : ∃ σ > 0, ∀ X : Sys 𝓛, X.Invariant σ → ∀ᶠ x in late H, ∀ ψ, x.gap X X ψ ≤ η := by
  obtain ⟨σ₁, p₁, C, share⟩ := 𝓛.jets_share (η := η / 100) (by positivity)
  obtain ⟨σ, q, l⟩ := exists_between (lt_min (half_pos p₁) (lt_min one_pos (show 0 < η / 100 by positivity)))
  simp only [lt_min_iff] at l
  refine ⟨σ * σ, by positivity, fun X h => ?_⟩
  filter_upwards [eventually_stage_of_eventually_atTop ((eventually_ge_atTop 2).mono fun v l => h.count (by positivity) (v / 2) (v / σ) (by omega)),
    eventually_stage_of_eventually_atTop (.of_forall (share X.jets)), eventually_thin H one_pos, (tendsto_cut H).eventually_ge_atTop 3,
    eventually_div H (7 * (C * X.size + 2 * X.size + 1)) (half_pos p)] with x ⟨Z, count⟩ share e big small ψ
  obtain ⟨s, d, mass, thin⟩ := X.exists_relations x.v q x.pos Z
  have v : x.v = 3 * x.cut := by unfold Stage.cut; ring
  have m₁ : 2 * ((x.v / 2 : ℕ) : ℝ) ≤ x.v := mod_cast by omega
  have m₂ : x.v ≤ 2 * ((x.v / 2 : ℕ) : ℝ) + 1 := mod_cast by omega
  generalize x.v / 2 = m at *
  have pos := x.pos
  replace thin : ∀ᶠ z in generic, exc (X.relations x.v x.ε s) (x.spread X.fn z) ≤ 2 * σ * x.ε := eventually_generic.2 <| by
    filter_upwards [eventually_generic.1 h, Z.eventually_cofinite_notMem] with y h n θ
    have := h 0 (θ, 0) rfl
    simp only [Prod.mk_add_mk, zero_add, add_zero] at this
    grw [excess_triangle₄ _ (𝒜.zeros x.v y x.ε ⊔ (X.fn (0, y)).pow _), thin y n, Stage.spread, excess_zeros_sup_pow_eq_mul _ pos.le x.le (X.off _) (X.off _), excess_le_dist₂, this]
    nlinarith [mul_pos q pos]
  specialize share (up (X.relations x.v x.ε s)) (thin.mono fun z h => by
    rw [left_eq_up, right_eq_up, ← up_sup, excess_up]; exact h.trans (by gcongr; linarith))
  simp only [excess_up] at share
  rw [← mean_eq] at share
  have := mean.mono fun θ => (x.lack_le_relations X (m := m) (X.isIdeal _ θ) (by linarith) (by linarith) s X.fn (θ + ψ)).trans
    (add_le_add (x.lack_le x.cut_pos.le thin) le_rfl)
  simp only [Weight.map_add, Weight.const_mul, Weight.map_sub, Weight.const, Weight.IsMean.mass_eq, one_mul] at this
  specialize count s d mass
  rw [show σ * σ * (x.v / σ) = σ * x.v by field_simp] at count
  rw [div_le_iff₀ x.cut_pos] at small
  refine (div_le_iff₀ x.cut_pos).2 (this.trans ?_)
  rw [v] at share count
  nlinarith only [share, count, small, l.2.2, p, big, (abs_le.1 (X.abs_mean_le (m := x.v) m.cast_nonneg (by linarith))).1]

theorem eventually_mean_gap [LabelClaim] [Complete F] [IsRich F] (p : 0 < η) : ∀ᶠ x in late H, mean (x.gap X Z) ≤ mean (X.excess Z) + η := by
  obtain ⟨η, rfl⟩ : ∃ e, η = 12 * e := ⟨η / 12, by ring⟩
  replace p : 0 < η := by linarith
  obtain ⟨σ, q, inv⟩ := exists_invariant H p
  have := two_le_overlap
  obtain ⟨d, near, riemann, n⟩ := ((Z.isFn.eventually_arc (η := σ / 8 / overlap) (by positivity)).and
    ((eventually_dist_add_le_of_norm_le_mesh (X.continuous_excess Z) p).and (eventually_gt_atTop 0))).exists
  have n' : (1 : ℝ) ≤ d := mod_cast n
  obtain ⟨δ, e, l⟩ := exists_pos_mul_lt (lt_min p (lt_min one_pos (show 0 < σ / 4 by positivity))) (d : ℝ)
  simp only [lt_min_iff] at l
  obtain ⟨S, c, s, f, j⟩ := X.exists_on
  obtain ⟨S', c', f'⟩ := Z.isFn.exists_on
  obtain ⟨T, -, h, t, -⟩ := exists_label 𝓛 n e (c.union c')
  let D : Sys 𝓛 := .all (range d) fun j => (Z.sup T).rot (spot d j)
  have eq : D.fn = direct d T.fn Z.fn := by ext1; simp [D, direct, arc_eq]
  replace riemann := mul_mean_le_sum (η := η) n (X.continuous_excess Z).neg (fun θ r m => by simp; linarith [(abs_le.1 (riemann θ r m)).1]) 0
  simp only [Pi.neg_def, Weight.map_neg, zero_add, sum_neg_distrib] at riemann
  have inside : ∀ᶠ z in generic, exc (X.fn z) (D.fn z) ≤ mean (X.excess Z) + 5 * η := by
    filter_upwards [h.abs_excess_directImage_sub_mean_le t (A := Z.fn) (by sites), ((tendsto_finsetSum (range d) fun j _ => X.tendsto_excess Z (spot d j)).div_const (d : ℝ)).eventually_le_const
      (u := mean (X.excess Z) + 2 * η) (by rw [div_lt_iff₀ (by positivity)]; nlinarith)] with z a b
    have := (abs_le.1 (a (X.fn z) (by sites))).2
    simp [arc_eq] at this; rw [eq]; linarith
  have u : (d : ℝ) * (1 / d) = 1 := by field_simp
  filter_upwards [inv D (by
    rw [Sys.Invariant, eq]; exact (h.dist_direct (by sites) near).mono fun z h w e => (h w e).trans
      (by rw [Nat.card_unique, mul_div_cancel₀ _ (by positivity)]; push_cast; nlinarith)),
    eventually_gap_le H X D inside p, eventually_div H (d * T.size) p] with x inv inside small
  have r := abs_le.1 h.corank_near
  have r' := (Sys.all (range d) fun j => T.rot (spot d j)).isFn.rank_le h.exhausts
  have main (ψ) : corank T.fn * ∑ j ∈ range d, x.gap X Z (ψ + spot d j) ≤ mean (X.excess Z) + 10 * η := by
    have := mean.mono fun θ => x.sum_lack (range d) (A := fun j => (Z.rot (spot d j)).fn) (θ := θ + ψ) x.cut_pos.le (fun j => (T.rot (spot d j)).isFn)
      (s.trans Set.subset_union_left) (On.inl (j _ θ)) fun _ _ => t _
    have a (φ) : corank (T.rot φ).fn = corank T.fn := congr(1 - $(T.isFn.rank_add _))
    have b (φ θ) : x.lack x.cut (X.jet _ θ) (fun z => (Z.rot φ).fn z ⊔ (T.rot φ).fn z) (θ + ψ) = corank T.fn * x.lack x.cut (X.jet _ θ) Z.fn (θ + (ψ + φ)) := by
      simp only [sup_comm ((Z.rot φ).fn _)]
      rw [x.lack_mul (T := (Z.rot φ).fn) (T.rot φ).isFn (s.trans Set.subset_union_left) (On.inl (j _ θ)) (fun _ => On.inr (f' _)) fun _ => t _, a, ← add_assoc, ← x.lack_rotate _ _ Z.fn]; rfl
    simp only [a, b, Weight.map_add, Weight.map_sum, Weight.const_mul, Weight.const, Weight.IsMean.mass_eq] at this
    grw [x.mean_loss _ (fun j : ℕ => T.rot (spot d j)) x.cut_pos, ← mul_sum] at this
    have k := (inside D ψ).trans (add_le_add_left (add_le_add_left (inv ψ) _) _)
    simp only [Stage.gap, ← sum_div, ← mul_div_assoc, div_le_iff₀ x.cut_pos] at k small ⊢
    refine this.trans ((add_le_add k le_rfl).trans ?_)
    have : d * corank T.fn - corank (Sys.all (range d) fun j => T.rot (spot d j)).fn ≤ 2 * η := by rw [corank.eq_1 (Sys.fn (.all ..))]; nlinarith
    have := mul_le_mul_of_nonneg_left this x.cut_pos.le
    simp [Sys.all] at this ⊢; linarith
  have := mean.le_const main
  rw [Weight.const_mul, mean_sum (x.continuous_gap X Z)] at this
  have a : 1 - η ≤ d * corank T.fn := by nlinarith only [r.1, u, l.1, n']
  nlinarith only [this, a, p, mean.le_const (x.gap_le_one X Z), mean.nonneg (x.gap_nonneg X Z)]

end RankTwoForms.Leaf.JetValueComparison
