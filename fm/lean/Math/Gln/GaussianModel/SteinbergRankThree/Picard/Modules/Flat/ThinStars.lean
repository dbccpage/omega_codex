import Gln.GaussianModel.SteinbergRankThree.Surface.Variety
import Gln.GaussianModel.SteinbergRankThree.Surface.Uniqueness.Product

namespace SteinbergRankThree.Picard.Modules

open GaussianFoundations GaussianFoundations.Galois Lin.Sub Maass Hodge Filter Topology Finset Stars

variable {Ω : Lin} [Tensor Ω] [Complete Ω] {G : HaarGroup} {P : Type} [MulAction G P] {S : Surface Ω G P} {α φ γ : ℕ → Profile G}

variable (G) in
def late : Filter (ℕ → Profile G) where
  sets := {T | ∃ s : ℕ → Set (Profile G), (∀ n, s n ∈ thin G) ∧ ∀ α, (∀ n, α n ∈ s n) → α ∈ T}
  univ_sets := ⟨fun _ => .univ, by simp⟩
  sets_of_superset h s := h.imp fun _ h => ⟨h.1, fun p m => s (h.2 p m)⟩
  inter_sets := fun ⟨_, s, h⟩ ⟨_, t, k⟩ => ⟨_, fun n => inter_mem (s n) (t n), fun p m => ⟨h p (m · |>.1), k p (m · |>.2)⟩⟩

theorem eventually_forall_of_thin {Q : ℕ → Profile G → Prop} (h : ∀ n, ∀ᶠ α in thin G, Q n α) : ∀ᶠ α in late G, ∀ n, Q n (α n) := ⟨_, h, fun _ m => m⟩

instance : (late G).NeBot := ⟨fun h => by
  obtain ⟨s, m, h⟩ := empty_mem_iff_bot.2 h
  choose α a using fun n => Filter.nonempty_of_mem (m n)
  exact h α a⟩

variable (S) in
structure IsThin (α : ℕ → Profile G) : Prop where
  tendsto : Tendsto α atTop (thin G)
  ne_zero (n) : α n ≠ 0
  small (n) : tsupport (α n) ⊆ S.nhd
  wide (n) : S.bound * (α n).peak ≤ 1

variable (S) in
theorem eventually_isThin₂ : ∀ᶠ α in late G, IsThin S α := by
  obtain ⟨s, b⟩ := (⊥ : Level G).thin.exists_antitone_basis
  have z := (⊥ : Level G).thin_ne_zero
  have m := (⊥ : Level G).thin_support (show S.nhd ∈ 𝓝ˢ {1} from nhdsSet_singleton (X := G) ▸ S.nhd_mem)
  rw [Level.thin_bot] at *
  filter_upwards [eventually_forall_of_thin (Q := fun n α => α ∈ s n) b.mem, eventually_forall_of_thin fun _ => z, eventually_forall_of_thin fun _ => m,
    eventually_forall_of_thin fun _ => (tendsto_peak_thin.const_mul S.bound).eventually_le_const (u := 1) (by simp)] with α h using .mk (b.tendsto h)

theorem tendsto_star_profile_seq : Tendsto (fun (α : ℕ → Profile G) n => (α n).star) (late G) (late G) := fun _ ⟨_, s, h⟩ =>
  ⟨_, fun n => (Level.thin_bot (G := G) ▸ Level.tendsto_star ⊥) (s n), fun _ m => h _ m⟩

theorem IsThin.area_pos (t : IsThin S α) (n) : 0 < (α n).area := Divisor.area_pos.2 (t.ne_zero n)

theorem IsThin.tendsto_peak (t : IsThin S α) : Tendsto (fun n => (α n).peak) atTop (𝓝 0) := tendsto_peak_thin.comp t.tendsto

variable (S) in
structure Outer (α φ : ℕ → Profile G) : Prop extends IsThin S α where
  inside (n) : (φ n).Inside (α n)
  ratio : Tendsto (fun n => (α n).area / (φ n).area) atTop (𝓝 1)

variable (S) in
theorem eventually_exists_outer : ∀ᶠ φ in late G, ∃ α, Outer S α φ := by
  obtain ⟨s, m, h⟩ := eventually_isThin₂ S
  filter_upwards [eventually_isThin₂ S, eventually_forall_of_thin fun n => Uniqueness.thin_outside (m n)] with φ t k
  choose α a i l using fun n : ℕ => k n _ (mul_pos (Nat.one_div_pos_of_nat (n := n)) (t.area_pos n))
  refine ⟨α, h α a, i, tendsto_of_tendsto_of_tendsto_of_le_of_le (h := fun n : ℕ => 1 + 1 / (n + 1 : ℝ)) tendsto_const_nhds
    (by simpa using tendsto_one_div_add_atTop_nhds_zero_nat.const_add (1 : ℝ)) (fun n => (one_le_div (t.area_pos n)).2 ?_)
    fun n => (div_le_iff₀ (t.area_pos n)).2 (by linarith [l n])⟩
  gcongr; exact (i n).le

variable (S) in
structure Cells (φ γ : ℕ → Profile G) : Prop where
  leaf : IsThin S φ
  root : IsThin S γ
  edge : ∃ α, Outer S α φ ∧ ∀ n, InGraphs (α n) (γ n) (φ n)
  base : ∃ α, Outer S α fun n => (γ n).star

variable (S) in
theorem eventually_eventually_cells : ∀ᶠ φ in late G, ∀ᶠ γ in late G, Cells S φ γ := by
  filter_upwards [eventually_isThin₂ S, eventually_exists_outer S] with φ t ⟨α, o⟩
  filter_upwards [eventually_isThin₂ S, eventually_forall_of_thin fun n => (o.inside n).inGraphs, tendsto_star_profile_seq.eventually (eventually_exists_outer S)] with γ s i b
  exact ⟨t, s, ⟨α, o, i⟩, b⟩

variable [IsRich Ω] {v : S.Var} [v.Pointed] (𝓕 : Family v.variety) {T R : ℕ → Frame Ω G P} {w r Λ c : ℝ}

structure HasWidth (T : ℕ → Frame Ω G P) (w : ℝ) : Prop where
  mem (n) : T n ∈ v.frames
  one_le : ∀ᶠ n in 𝓕.𝒰, 1 ≤ (T n).width
  tendsto : Tendsto (fun n => (T n).width / 𝓕.unit n) 𝓕.𝒰 (𝓝 w)

variable {𝓕}

theorem IsThin.tendsto_div (t : IsThin S α) : Tendsto (fun n => S.bound * (α n).peak / 𝓕.unit n) 𝓕.𝒰 (𝓝 0) :=
  ((t.tendsto_peak.mono_left 𝓕.le_atTop).const_mul _).div_atTop 𝓕.large

namespace HasWidth

theorem of_eq (m : ∀ n, T n ∈ v.frames) (p : 0 < w) (e : ∀ᶠ n in 𝓕.𝒰, (T n).width = w * 𝓕.unit n) : HasWidth 𝓕 T w :=
  ⟨m, by filter_upwards [e, (𝓕.large.const_mul_atTop p).eventually_ge_atTop 1] with n e l using l.trans e.ge,
    tendsto_const_nhds.congr' (e.mono fun n e => eq_div_of_mul_eq (𝓕.unit_pos n).ne' e.symm)⟩

variable (h : HasWidth 𝓕 T w)
include h

theorem nonneg : 0 ≤ w := ge_of_tendsto' h.tendsto fun n => (div_pos (T n).width_pos (𝓕.unit_pos n)).le

theorem fits (t : IsThin S α) : ∀ᶠ n in 𝓕.𝒰, S.Fits (T n) (α n) := h.one_le.mono fun n l => ⟨v.subset (h.mem n), t.small n, (t.wide n).trans l⟩

theorem width (t : IsThin S α) (l : w < c) : ∀ᶠ n in 𝓕.𝒰, v.variety.Width (v.pad (T n) (α n)) (c * 𝓕.unit n) := by
  filter_upwards [h.fits t, (h.tendsto.add (t.tendsto_div.const_mul 2)).eventually_le_const (u := c) (by simpa)] with n f l
  exact (v.width_pad (h.mem n) f (t.ne_zero n) (by simp)).mono ((div_le_iff₀ (𝓕.unit_pos n)).1 (le_trans (le_of_eq (by ring)) l))

theorem «over» (t : IsThin S α) : 𝓕.Over fun n => v.pad (T n) (α n) := (h.width t (lt_add_one w)).mono fun _ => v.variety.width_over

omit h in
theorem null (h : HasWidth 𝓕 T 0) (t : IsThin S α) : 𝓕.Null fun n => v.pad (T n) (α n) := fun _ e => (h.width t e).mono fun _ h => .of_width h e.le

end HasWidth

variable {I : Type} [Fintype I] {L : I → ℕ → Frame Ω G P} {α φ : I → ℕ → Profile G} {w : I → ℝ} (h : ∀ i, HasWidth 𝓕 (L i) (w i))
include h

theorem le_hull_pads (t : ∀ i, IsThin S (α i)) (l : 0 ≤ Λ) : min Λ ((∑ i, w i) ^ 2) ≤ 𝓕.hull (fun n => ∏ i, v.pad (L i n) (α i n)) Λ := by
  refine le_ciInf fun ⟨η, (z : 0 < η)⟩ => le_of_forall_sub_le fun ε e => Family.le_hullAt_of_eventually
    (by simpa only [prod_fn] using (Family.Over.prod fun i (_ : i ∈ univ) => (h i).over (t i)).sourced) z l ?_
  have a := (tendsto_finsetSum univ fun i _ => (h i).tendsto).const_add η
  have b := tendsto_finsetSum univ fun i _ => (t i).tendsto_div (𝓕 := 𝓕)
  filter_upwards [eventually_all.2 fun i => (h i).fits (t i), a.eventually_const_le (lt_add_of_pos_left _ z), b.eventually_le_const (u := η) (by simpa),
    (a.mul b).eventually_le_const (u := ε / 28) (by simpa)] with n f a b c
  have u := 𝓕.unit_pos n
  simp only [← sum_div, ← mul_sum] at a b c
  refine v.tower.eventually_pads.2 fun T m k => ?_
  filter_upwards [Surface.Var.Leaves.le_hull v.tower.small (mul_pos z u) ⟨fun i => (h i).mem n, f, by simp, fun i => (t i).ne_zero n⟩ rfl rfl
    ((div_le_iff₀ u).1 b) (ε := ε / 2 * 𝓕.unit n ^ 2) (by positivity), Level.thin_ne_zero _] with β x p
  replace x := x T m k (𝓕.unit n ^ 2 * Λ) (by positivity)
  replace p := Divisor.area_pos.2 p
  simp only [Family.term, Surface.Var.Stage.variety_const, one_mul, mul_assoc, one_div_mul_eq_div, div_div_eq_mul_div, div_mul_eq_mul_div]
  generalize ∑ i, (L i n).width = W, S.bound * ∑ i, (α i n).peak = q at *
  obtain ⟨W, rfl⟩ := mul_right_surjective₀ u.ne' W
  obtain ⟨q, rfl⟩ := mul_right_surjective₀ u.ne' q
  simp only [mul_div_cancel_right₀ _ u.ne'] at a c x
  have : 𝓕.unit n ^ 2 * min Λ ((∑ i, w i) ^ 2) ≤ min (𝓕.unit n ^ 2 * Λ) ((η * 𝓕.unit n + W * 𝓕.unit n) ^ 2) := by
    have := sum_nonneg fun i (_ : i ∈ univ) => (h i).nonneg
    rw [← add_mul, mul_comm (η + W), mul_pow, ← mul_min_of_nonneg _ _ (sq_nonneg _)]; gcongr
  rw [le_div_iff₀ (by positivity)]
  linarith [mul_le_mul_of_nonneg_right c (sq_nonneg (𝓕.unit n))]

theorem eventually_isStar (x : HasWidth 𝓕 R r) (t : ∀ i, IsThin S (α i)) (d : ∀ n i, Disjoint (R n).sites (L i n).sites)
    (e : ∀ n, Pairwise fun i j => Disjoint (L i n).sites (L j n).sites) : ∀ᶠ n in 𝓕.𝒰, S.IsStar (R n) (L · n) (α · n) := by
  filter_upwards [eventually_all.2 fun i => (h i).fits (t i), x.one_le,
    𝓕.le_atTop (((tendsto_finsetSum univ fun i _ => (t i).tendsto_peak).const_mul S.bound).eventually_le_const (u := 1) (by simp))] with n f l k
  exact ⟨v.subset (x.mem n), le_trans k l, f, d n, e n⟩

theorem excess_starRelations_le (x : HasWidth 𝓕 R r) (o : ∀ i, Outer S (α i) (φ i)) (z : ∀ i n, 0 < (φ i n).area) (s : ∀ᶠ n in 𝓕.𝒰, S.IsStar (R n) (L · n) (α · n))
    (l : (r + ∑ i, w i) ^ 2 < c) : ∀ᶠ n in 𝓕.𝒰,
      exc ((R n).space ⊓ spaces (L · n)) (starRelations₂ (R n) (L · n) (α · n)) ≤ c * (𝓕.unit n ^ 2 * (R n).unit * jets (L · n) (φ · n)) := by
  filter_upwards [s, (((x.tendsto.add (tendsto_finsetSum univ fun i _ => (h i).tendsto.add (o i).tendsto_div)).pow 2).mul
    (tendsto_finsetProd univ fun i _ => (o i).ratio.mono_left 𝓕.le_atTop)).eventually_le_const (u := c) (by simpa)] with n s l
  have := 𝓕.unit_pos n; have := (R n).unit_pos; have := jets_nonneg (L · n) (φ · n); have := prod_pos fun i (_ : i ∈ univ) => z i n
  grw [← l]
  refine (S.star_le s).trans_eq ?_
  simp only [← add_div, ← sum_div, prod_div_distrib, jets, prod_mul_distrib]
  field_simp

end SteinbergRankThree.Picard.Modules
