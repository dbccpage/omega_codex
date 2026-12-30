import Gln.GaussianModel.RankTwo.Leaf.JetValueComparison.RotationDensity

noncomputable section
namespace RankTwoForms.Leaf.JetValueComparison
open GaussianFoundations GaussianFoundations.Galois Maass Planes Lin.Sub Filter Topology Finset
open Angle (spot mesh)

variable {τ : Scale} {F : Lin} [Tensor F] {𝒜 : Line τ F} {𝓛 : Leaf 𝒜} {H : Heights 𝓛.toFunctions} {T : Sys 𝓛} {δ γ w ρ η c o : ℝ} {d n v : ℕ} {S : Set Site}

theorem short_rot (x : View H) (X : Sys 𝓛) (Y o φ θ) : x.O.short (X.rot φ).fn Y o θ = x.O.short X.fn Y o (θ + φ) := short_rotate _ X.fn ..

theorem View.exists_angle (x : View H) {A : Fin n → Sys 𝓛} {Y : Fin n → Angle → F.Sub Unit} (p : 0 < d) (q : 0 < c) (y : ∀ k, Continuous (Y k))
    (slow : ∀ k, (A k).Slow d w) (slow' : ∀ k θ, ∀ r, ‖r‖ ≤ 3 * mesh d → dist (Y k (θ + r)) (Y k θ) ≤ w) (l : 2 * n * w < γ)
    (far : ∀ φ, ρ ≤ ‖φ‖ → 4 * γ ≤ ∑ k, ((∫ s, rk (Y k s ⊔ Y k (s + φ))) - rank (A k).fn)) :
    ∃ φ, ∀ ψ θ, ρ ≤ ‖ψ - φ‖ → d * γ * c < ∑ k, ∑ s ∈ range d, x.O.short (A k).fn (Y k (θ + -spot d s)) c (θ + -spot d s + ψ) := by
  let f (k ψ θ) := x.O.short (A k).fn (Y k θ) c (θ + ψ)
  have con (k ψ) : Continuous (f k ψ) := continuous_diag (f := (x.O.short (A k).fn · c)) (y k) q.le (fun _ => continuous_short _ (A k).isFn q.le _) (fun _ _ _ => short_le_short_add_excess _ q.le) ψ
  obtain ⟨φ, h⟩ : ∃ φ, ∀ ψ, ρ ≤ ‖ψ - φ‖ → 2 * γ * c ≤ ∑ k, mean (f k ψ) := by
    by_contra! h
    obtain ⟨φ, -, a⟩ := h 0
    obtain ⟨ψ, r, b⟩ := h φ
    have (k : Fin n) : c * ((∫ s, rk (Y k s ⊔ Y k (s + (ψ - φ)))) - rank (A k).fn) ≤ mean (f k ψ) + mean (f k φ) := by
      have := y k
      rw [← mean_eq, ← mean_add (con k φ) (ψ - φ)]
      simpa [f, add_assoc] using mean.mono fun s => rk_sup_le_short x.O (X := Y k s) (Y := Y k (s + (ψ - φ))) (θ := s + ψ) (A k).isFn q
    have := sum_le_sum (s := univ) fun k _ => this k
    rw [← mul_sum, sum_add_distrib] at this; nlinarith [far _ r]
  refine ⟨φ, fun ψ θ r => ?_⟩
  have (k : Fin n) : d * mean (f k ψ) ≤ ∑ s ∈ range d, f k ψ (θ + -spot d s) + d * (c * w + c * w) := by
    rw [sum_neg fun s => f k ψ (θ + s)]
    refine mul_mean_le_sum p (con k ψ) (fun θ r m => ?_) θ
    grw [← add_assoc, show f .. ≤ _ from short_le_short_add_excess (Y := Y k θ) _ q.le, excess_le_dist₂, slow' k θ r m, add_right_comm θ, ← short_rotate]
    exact add_le_add (short_le_add _ q.le ((slow k).mono fun z h => (excess_le_dist₂ ..).trans ((dist_comm ..).trans_le (h r m)))) le_rfl
  have := sum_le_sum (s := univ) fun k _ => this k
  rw [← mul_sum, sum_add_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at this
  have p : (0 : ℝ) < d := mod_cast p
  linarith [mul_le_mul_of_nonneg_left (h ψ r) p.le, mul_lt_mul_of_pos_left l (mul_pos p q)]

namespace Label
variable (h : Label S d δ T)
include h

theorem sum_excess_jet_sup_zeros_le (B : Sys 𝓛) {Y : Angle → F.Sub Unit} {a : ℚ} (p : 0 ≤ a) (l : (a : ℝ) ≤ v) (c : Continuous Y) (y : ∀ θ, On (𝒜.sites ∪ Sᶜ)ᶜ (Y θ)) :
    ∑ s ∈ range d, (mean fun θ => exc ((T.part d).jet v θ ⊓ (Y (θ + -spot d s)).pow _) ((T.piece d (B.rot (-spot d s))).jet v θ ⊔ 𝒜.zeros v 0 a)) ≤
      (mean fun θ => exc ((Y θ).pow _) (B.jet v θ ⊔ 𝒜.zeros v 0 a)) + 2 * d * ((3 * a + 2) * (d * δ)) := by
  have e : (mean fun θ => exc ⊤ ((T.part d).jet v θ ⊔ (T.jet v θ ⊔ 𝒜.zeros v 0 a))) ≤ (3 * a + 2) * (d * δ) := by
    have p : (0 : ℝ) ≤ a := mod_cast p
    have r := ((T.part d).sup T).isFn.le_rank (c := 1 - 3 * (d * δ)) (h.ranks.mono fun z h => by simpa [exc, add_comm] using h.2.2)
    have := (abs_le.1 (((T.part d).sup T).abs_mean_le p l)).2
    simp only [Sys.sup_jet, Sys.sup_size, sup_assoc, corank] at this; nlinarith [h.size_eq, h.size_part, h.le_mul]
  have inf (X : Sys 𝓛) (θ) := ((T.part d).isIdeal v θ).excess_inf_sup_zeros_le ((X.sup T).isIdeal v θ) p l
  have u := 𝒜.on_zeros v 0 a
  generalize 𝒜.zeros v 0 a = U at *
  let f (θ) := exc ⊤ ((T.part d).jet v θ ⊔ (T.jet v θ ⊔ U))
  have con : Continuous f := by fun_prop
  have split (θ) (k) (l : k ≤ d) : ∑ s ∈ range k, exc ((Y θ).pow _) (T.jet v (θ + spot d s) ⊔ (B.jet v θ ⊔ U)) ≤
      exc ((Y θ).pow _) ((range k).inf fun s => T.jet v (θ + spot d s) ⊔ (B.jet v θ ⊔ U)) + ∑ s ∈ range k, f (θ + spot d s) := by
    induction k with
    | zero => simp
    | succ k ih =>
      have step {W C C' P : F.Sub (Fin v)} (w : On (𝒜.sites ∪ Sᶜ) W) (c : On (𝒜.sites ∪ Sᶜ) C) (p : W ≤ P) (q : C ≤ C') :
          exc ((Y θ).pow _) C' ≤ exc ⊤ (W ⊔ C) + exc ((Y θ).pow _ ⊓ P) C' := by
        grw [excess_triangle₄ _ ((W ⊔ C) ⊓ (Y θ).pow _) C', ← excess_inf_right_le ⊤ _ ((Y θ).pow _), top_inf_eq, add_le_add_iff_left, sup_inf_pow (by sites) (by sites),
          excess_sup_le₂, excess_eq_zero₂.2 (inf_le_of_left_le q), p, add_zero, inf_comm]
      grw [sum_range_succ, sum_range_succ, ih (by omega), step (h.on_part v (θ + spot d k)) (Class.sup _ (h.on_jet ..) (On.inl u)) ?_ (sup_le_sup_left le_sup_right _),
        range_add_one, inf_insert, inf_comm (_ ⊔ _), excess_inf_eq_add]
      · exact le_of_eq (by rw [add_comm (exc ⊤ _), add_add_add_comm])
      refine Finset.le_inf fun i m => le_sup_of_le_left ?_
      obtain ⟨j, m, e⟩ := exists_spot_add_spot_eq (mem_range.1 m) l
      exact (Finset.inf_le m).trans (by simp [add_assoc, e])
  have one (s) : (mean fun θ => exc ((T.part d).jet v θ ⊓ (Y (θ + -s)).pow _) ((T.piece d (B.rot (-s))).jet v θ ⊔ U)) ≤
      (mean fun θ => exc ((Y θ).pow _) (T.jet v (θ + s) ⊔ (B.jet v θ ⊔ U))) + mean f := by
    rw [← mean_add (f := fun θ => exc ((Y θ).pow _) _) (by fun_prop) (-s), ← Weight.map_add]
    refine mean.mono fun θ => (excess_triangle₄ ..).trans (add_le_add ?_ ((inf (B.rot (-s)) θ).trans (excess_mono₃ le_rfl ?_)))
    · exact (excess_inf_inf ..).trans (by simp [sup_assoc, sup_left_comm (B.jet ..)])
    · rw [sup_assoc]; gcongr; exact le_sup_right
  have := mean.mono fun θ => (split θ d le_rfl).trans (add_le_add (excess_mono₃ le_rfl (Finset.le_inf fun _ _ => le_sup_right)) le_rfl)
  rw [Weight.map_add, mean_sum con, Weight.map_sum] at this
  grw [sum_le_sum fun (s : ℕ) _ => one (spot d s), sum_add_distrib, this, ← e]; simp; linarith

theorem le_miss (x : Stage H) (p : 0 < o) (l : o ≤ x.cut) (e : x.ε ≤ δ) {I} (i : I ⊆ range d) (ψ) :
    o * (∑ j ∈ I, x.gap (T.part d) T (ψ + spot d j) - ∑ j ∈ range d, x.gap (T.part d) T (ψ + spot d j) + 1 / d - 2 * (d * δ)) - 5 * (d * δ) ≤
      x.miss o (T.part d) (.all I fun j => T.rot (spot d j)) ψ := by
  let Z (I : Finset ℕ) : Sys 𝓛 := .all I fun j => T.rot (spot d j)
  have a := x.le_miss (T.part d) ((Z (range d \ I)).inf (Z I)) p (by linarith [x.cut_le]) ψ
  have r := ((Z (range d \ I)).inf (Z I)).isFn.rank_le (c := δ) (by simpa [Z, arc_eq, ← inf_union, union_eq_left.2 i] using h.exhausts)
  have b := x.miss_all (T.part d) (range d \ I) (fun j => T.rot (spot d j)) p ψ
  simp only [x.miss_rot] at b
  grw [sum_add_distrib, h.sum_size sdiff_subset, sum_le_sum fun j _ => x.miss_le _ _ p l _, ← mul_sum, sum_sdiff_eq_sub i] at b
  have s {I} (l : I ⊆ range d) : (Z I).size ≤ d * δ := h.sum_size l
  linarith [x.miss_inf (T.part d) (Z (range d \ I)) (Z I) p ψ, s i, s (sdiff_subset (t := I)), h.size_part, h.le_mul,
    mul_le_mul_of_nonneg_left (sub_le_sub h.le_rank (r.trans h.le_mul)) p.le]

theorem miss_le (x : Stage H) {β : Type} [Fintype β] (B : β → Sys 𝓛) (Y : β → Angle → F.Sub Unit) {a : ℝ} (p : 0 < o) (q : 0 ≤ γ) (l : o + x.ε ≤ a)
    (l' : a ≤ x.cut) (b : ∀ k z, On S ((B k).fn z)) (y : ∀ k θ, On (𝒜.sites ∪ Sᶜ)ᶜ (Y k θ)) (s : ∀ k, ((B k).sup T).size / x.cut ≤ δ) {I} (i : I ⊆ range d) (ψ)
    (far : ∀ θ, ∀ j ∈ I, γ * δ < ∑ k, x.O.short ((B k).rot (spot d j)).fn (Y k θ) δ (θ + ψ)) :
    γ * (x.miss o (T.part d) (.all I fun j => T.rot (spot d j)) ψ - 2 * (d * δ)) ≤ ∑ k, (o * ∑ j ∈ range d, (x.gap (T.piece d (B k)) ((B k).sup T) (ψ + spot d j) + δ) +
      mean fun θ => exc ((T.part d).jet x.v θ ⊓ (Y k θ).pow _) ((T.piece d (B k)).jet x.v θ ⊔ 𝒜.zeros x.v 0 a)) := by
  have := mean.mono fun θ => (x.lack_chain I (T := fun j => (T.rot (spot d j)).fn) p.le h.error q (fun _ => Sys.isFn _) (fun _ => Sys.off _) Set.subset_union_left
    (h.on_part _ θ) (fun _ _ => On.inr (h.on_fn _)) (y · θ) (fun k j z => by sites [show On S (((B k).rot (spot d j)).fn z) from b .., ((B k).rot (spot d j)).off z])
    (far θ)).trans <| sum_le_sum fun k _ => x.lack_ideal p l (by linarith [x.cut_le, x.pos]) (((T.part d).isIdeal _ _).inf (.pow (by sites [y k θ])))
      ((T.piece d (B k)).isIdeal _ θ)
  simp only [Weight.map_add, Weight.map_sub, Weight.map_sum, Weight.const_mul, Weight.const, Weight.IsMean.mass_eq, one_mul] at this
  refine le_trans (mul_le_mul_of_nonneg_left ?_ q) (this.trans (sum_le_sum fun k _ => add_le_add ?_ le_rfl))
  · rw [two_mul, sub_sub]
    exact sub_le_sub le_rfl (add_le_add ((x.mean_loss I _ p ψ).trans (h.sum_size i)) (by simpa [h.size_eq] using h.sum_size i))
  refine (x.miss_le (T.piece d (B k)) (.all I fun j => ((B k).sup T).rot (spot d j)) p (by linarith [x.pos]) ψ).trans (mul_le_mul_of_nonneg_left ?_ p.le)
  exact (x.gap_all ..).trans <| (sum_le_sum fun j _ => add_le_add (x.gap_rot ..).le (s k)).trans <|
    sum_le_sum_of_subset_of_nonneg i fun _ _ _ => add_nonneg (x.gap_nonneg ..) h.error.le

end Label

def Stage.far (x : Stage H) (d : ℕ) (T : Sys 𝓛) (ρ : ℝ) (φ : Angle) : ℝ :=
  mean fun ψ => ∑ j ∈ range d, if ρ ≤ ‖ψ + spot d j - φ‖ then x.gap (T.part d) T (ψ + spot d j) else 0

theorem Label.far_le (h : Label S d δ T) (x : Stage H) {β : Type} [Fintype β] (B : β → Sys 𝓛) (Y : β → Angle → F.Sub Unit) {a : ℝ} {φ} (p : 0 < o)
    (q : 0 ≤ γ) (e : x.ε ≤ δ) (l : o + x.ε ≤ a) (l' : a ≤ x.cut) (b : ∀ k z, On S ((B k).fn z)) (y : ∀ k θ, On (𝒜.sites ∪ Sᶜ)ᶜ (Y k θ))
    (s : ∀ k, ((B k).sup T).size / x.cut ≤ δ) (far : ∀ ψ θ, ρ ≤ ‖ψ - φ‖ → γ * δ < ∑ k, x.O.short (B k).fn (Y k θ) δ (θ + ψ)) :
    γ * (o * (x.far d T ρ φ - d * mean (x.gap (T.part d) T) + 1 / d - 2 * (d * δ)) - 5 * (d * δ) - 2 * (d * δ)) ≤
      ∑ k, (o * (d * mean (x.gap (T.piece d (B k)) ((B k).sup T)) + d * δ) +
        mean fun θ => exc ((T.part d).jet x.v θ ⊓ (Y k θ).pow _) ((T.piece d (B k)).jet x.v θ ⊔ 𝒜.zeros x.v 0 a)) := by
  have main (ψ) := (mul_le_mul_of_nonneg_left (sub_le_sub_right (h.le_miss x p (by linarith [x.pos]) e
    (filter_subset (fun j : ℕ => ρ ≤ ‖ψ + spot d j - φ‖) _) ψ) _) q).trans <| h.miss_le x B Y p q l l' b y s (filter_subset ..) ψ fun θ j m => by
      simpa only [short_rot, add_assoc] using far _ θ (mem_filter.1 m).2
  simp only [sum_filter] at main
  simpa only [Weight.map_add, Weight.map_sub, Weight.const_mul, Weight.const, Weight.IsMean.mass_eq, one_mul, mean.map_sum univ, sum_add_distrib (s := range d),
    mean_sum (x.continuous_gap _ _), Stage.far, sum_const, card_range, nsmul_eq_mul] using mean.mono main

variable (H) in
theorem exists_atom [LabelClaim] [Complete F] [IsRich F] (r : 0 < ρ) (p : 0 < η) : ∀ᶠ d : ℕ in atTop, ∃ R : Set Site, R.Countable ∧ ∀ᶠ δ in 𝓝 0, ∀ S T, R ⊆ S →
    Label S d δ T → ∃ φ : View H → Angle, ∀ᶠ x in late H, x.far d T ρ (φ x.toView) ≤ η / d := by
  obtain ⟨γ, g, n, h⟩ := 𝓛.apart r
  obtain ⟨γ, rfl⟩ : ∃ e, γ = 4 * e := ⟨γ / 4, by ring⟩
  replace g : 0 < γ := by linarith
  obtain ⟨w, q, l⟩ := exists_pos_mul_lt (lt_min g (mul_pos g p)) (3 * n : ℝ)
  rw [lt_min_iff] at l
  obtain ⟨a, a₀, A, Y, h, far⟩ := h w q
  have a₁ : (0 : ℝ) < a := mod_cast a₀
  choose c y b J j honest using h
  let B (k) : Sys 𝓛 := .of (j k)
  choose R r f using fun k => (B k).isFn.exists_on
  choose R' r' f' using fun k => exists_on_of_continuous (c k)
  filter_upwards [eventually_gt_atTop 0, eventually_all.2 fun k => (B k).isFn.eventually_arc q, eventually_all.2 fun k => eventually_dist_add_le_of_norm_le_mesh (c k) q] with d d₀ slow slow'
  have d₁ : (0 : ℝ) < d := mod_cast d₀
  refine ⟨⋃ k, R k ∪ R' k, by simp [r, r'], ?_⟩
  have : ∀ᶠ δ : ℝ in 𝓝 0, n * (d * (a / 2 * (w * (1 / d + 10 * (d * δ)) + 4 * (d * δ))) + (w * a + 2 * d * ((3 * a + 2) * (d * δ)))) <
      d * γ * (a / 2 * (η / d - 13 * (d * δ)) - 7 * (d * δ)) := ContinuousAt.eventually_lt (by fun_prop) (by fun_prop) (by simp; field_simp; linarith)
  refine this.mono fun δ small S T s h => ?_
  simp only [Set.iUnion_subset_iff, Set.union_subset_iff] at s
  have oB (k φ z) : On S (((B k).rot φ).fn z) := On.mono (f ..) (s k).1
  have oY (k θ) : On (𝒜.sites ∪ Sᶜ)ᶜ (Y k θ) := by simpa using On.inter (y k θ) (On.mono (f' k θ) (s k).2)
  choose φ angle using fun x : View H => x.exists_angle (A := B) d₀ h.error c slow slow' (by nlinarith) far
  use φ
  filter_upwards [h.mass H, eventually_all.2 fun k => (range d).eventually_all.2 fun s _ => h.follows H (oB k (-spot d s)) (Sys.Slow.rot (slow k) _),
    eventually_thin H h.error, eventually_thin H (half_pos a₁), (tendsto_cut H).eventually_ge_atTop a, eventually_all.2 fun k => eventually_div H ((B k).sup T).size h.error,
    eventually_stage_of_eventually_atTop ((eventually_all.2 honest).mono fun _ h => .of_forall fun _ => h)] with x mass follows e e' big size honest
  have main := h.far_le x (ρ := ρ) (fun k : Fin n × Fin d => (B k.1).rot (-spot d k.2)) (fun k θ => Y k.1 (θ + -spot d k.2)) (half_pos a₁) (mul_pos d₁ g).le e
    (by linarith only [e']) big (fun _ => oB _ _) (fun _ _ => oY ..) (fun k => size k.1) fun ψ θ l => by
      simpa only [Fintype.sum_prod_type, sum_range, short_rot, add_right_comm θ ψ] using angle x.toView ψ θ l
  by_contra! k
  refine small.not_ge (le_trans (mul_le_mul_of_nonneg_left ?_ (mul_pos d₁ g).le) (main.trans ?_))
  · nlinarith only [k, mass, a₁]
  rw [Fintype.sum_prod_type]
  refine (sum_le_card_nsmul _ _ _ fun k _ => ?_).trans_eq (by rw [card_univ, Fintype.card_fin, nsmul_eq_mul])
  rw [sum_add_distrib]
  refine add_le_add ((sum_le_card_nsmul _ _ _ fun s _ => ?_).trans_eq (by rw [card_univ, Fintype.card_fin, nsmul_eq_mul])) ?_
  · exact mul_le_mul_of_nonneg_left (by linarith only [follows k s (by simp)]) (half_pos a₁).le
  refine ((sum_range _).ge.trans (h.sum_excess_jet_sup_zeros_le (B k) a₀.le (by linarith only [x.cut_le, x.pos, big]) (c k) (oY k))).trans (add_le_add (le_trans ?_ (honest k)) le_rfl)
  have := c k
  rw [mean_eq]; simp [← excess_up (ι := Fin x.v), left_eq_up, right_eq_up, B, -excess_up]

end RankTwoForms.Leaf.JetValueComparison
