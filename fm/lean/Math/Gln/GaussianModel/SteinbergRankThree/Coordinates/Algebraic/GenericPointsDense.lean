import Gln.GaussianModel.SteinbergRankThree.Lamination.Cells.Frame
import Gln.GaussianModel.SteinbergRankThree.PadicHalfSpace.ThreeCircles
import Gln.GaussianModel.SteinbergRankThree.Surface.GenericRank

namespace SteinbergRankThree.Coordinates
open GaussianFoundations Maass RankTwoForms Half Lam Function Filter Set Topology
open MvPowerSeries (coeff)
open scoped NNReal

variable [Datum] {σ : Scale} {P : Type} [Leaf P] {z : P} {R : ℕ} {ρ : ℝ≥0} {t : ℝ}

theorem exists_jets_in_disc (h : z ∈ region P R) (q : 0 < ρ) (m : ℕ) : ∃ δ > (0 : ℝ≥0), ∃ S : Finset P,
    (∀ y ∈ S, y ∈ region P R ∧ y ∈ disc z ρ ∧ ∀ 𝕜 : Coef, 𝕜.Has z → 𝕜.Has y) ∧
    ∀ (𝕜) (n : ℕ), ∀ f ∈ Integral 𝕜 (region P (R + 1)), (∀ y ∈ S, ∀ α : Var P →₀ ℕ, α.degree < n → ‖coeff α (taylor y f)‖₊ ≤ δ ^ n) →
      ∀ y ∈ region P R, ‖f y‖₊ ≤ (ℓ : ℝ≥0)⁻¹ ^ (m * n) := by
  obtain ⟨r, p, u, s⟩ : ∃ r > 0, r ≤ ρ ∧ r * height z < 1 :=
    let ⟨r, p, s⟩ := exists_radius z; ⟨r ⊓ ρ, lt_min p q, inf_le_right, lt_of_le_of_lt (by gcongr; exact inf_le_left) s⟩
  obtain ⟨δ, p, H⟩ := small_of_jets h p m
  obtain ⟨A, sub, fin, cov⟩ := (isCompact_closedBall (0 : Var P → ℚ_[ℓ]) r).finite_cover_balls (e := δ) p
  choose y d e using fun a : A => exists_mem_disc s fun i =>
    (nnnorm_algebraMap' Cl (a.1 i)).trans_le ((nnnorm_le_pi_nnnorm _ i).trans (mem_closedBall_zero_iff.1 (sub a.2)))
  have := fin.to_subtype
  refine ⟨δ, p, (finite_range y).toFinset, ?_⟩
  simp only [Finite.mem_toFinset]
  refine ⟨forall_mem_range.2 fun a => ⟨disc_subset_region h s (d a), fun i => (d a i).trans u,
    fun 𝕜 k i => eq_add_of_sub_eq (e a i) ▸ add_mem (by simp) (k i)⟩, H _ fun a l => ?_⟩
  obtain ⟨b, m, k⟩ := mem_iUnion₂.1 (cov (mem_closedBall_zero_iff.2 l))
  exact ⟨_, ⟨⟨b, m⟩, rfl⟩, fun i => by rw [e, ← map_sub, nnnorm_algebraMap']; exact (norm_le_pi_norm (b - a) i).trans (mem_ball_iff_norm'.1 k).le⟩

theorem exists_countable_in_disc (z : P) (q : 0 < ρ) (p : 0 < t) : ∃ S : Set P, S.Countable ∧
    (∀ y ∈ S, y ∈ disc z ρ ∧ ∀ 𝕜 : Coef, 𝕜.Has z → 𝕜.Has y) ∧
    ∀ f : σ → P → Cl, IsMult f → (∀ y ∈ S, ∃ g : σ → P → Cl, IsMult g ∧ IsNull g ∧
      ∀ i d, d.degree < expo t i → (Half.taylor y (f i)).coeff d = (Half.taylor y (g i)).coeff d) → IsNull f := by
  obtain ⟨R₀, m⟩ := exists_region z
  choose δ δ₀ S s h using fun R => exists_jets_in_disc (region_mono (le_max_right R R₀) m) q
  refine ⟨⋃ (R) (m), S R m, Set.countable_iUnion fun _ => Set.countable_iUnion fun _ => Finset.countable_toSet _,
    fun y m => let ⟨R, m, q⟩ := Set.mem_iUnion₂.1 m; (s R m y q).2, fun f b j R r => ?_⟩
  have deep (r) : ∃ k : ℕ, ∀ᶠ i : σ in σ.𝒰, (ℓ : ℝ≥0)⁻¹ ^ (k * expo t i) ≤ size r i := by
    obtain ⟨k, l⟩ := exists_lt_nsmul p (-r)
    exact ⟨k, by filter_upwards [eventually_exponent_nat_mul k t, inv_pow_exponent_le_size (neg_lt.1 l)] with i e l; rwa [← e, ← nsmul_eq_mul]⟩
  obtain ⟨⟨𝕜, o⟩, c, l⟩ := And.intro b.1 (b.2 (R ⊔ R₀ + 1))
  obtain ⟨⟨k, k₁⟩, n, n₁⟩ := And.intro (deep (-c)) (deep r)
  have small (y) (m : y ∈ S R (k + n)) : ∀ᶠ i : σ in σ.𝒰, ∀ d, d.degree < expo t i → ‖(Half.taylor y (f i)).coeff d‖₊ ≤ δ R (k + n) ^ expo t i := by
    obtain ⟨g, ⟨⟨_, o⟩, -⟩, v, e⟩ := j y (Set.mem_iUnion₂.2 ⟨_, _, m⟩)
    obtain ⟨r, p, l⟩ := exists_pos_mul_lt one_pos (height y)
    rw [mul_comm] at l
    obtain ⟨c, q⟩ := (IsCount.expo (σ := σ) t).size_le_pow (mul_pos (δ₀ R (k + n)) p)
    filter_upwards [o, q, v (R ⊔ R₀) c] with i o q v d x
    refine le_of_mul_le_mul_right ?_ (pow_pos p (expo t i))
    rw [← mul_pow, e i d x]
    grw [← q, pow_le_pow_right_of_le_one' ((le_mul_of_one_le_right' (one_le_height y)).trans l.le) x.le]
    exact (o.cauchy l).1 (fun w a => v w (by rw [mem_region_iff_height, height_eq_of_mem_disc l a, ← mem_region_iff_height]; exact (s _ _ y m).1)) d
  filter_upwards [o, l, k₁, n₁, (Finset.eventually_all _).2 small] with i o l k₁ n₁ small y m
  have C : IsFn 𝕜 fun _ : P => (ℓ : Cl) ^ (k * expo t i) := by is_fn
  have e : ‖(ℓ : Cl) ^ (k * expo t i)‖₊ = (ℓ : ℝ≥0)⁻¹ ^ (k * expo t i) := by simp
  have := h R (k + n) 𝕜 (expo t i) ((fun _ => (ℓ : Cl) ^ (k * expo t i)) * f i)
    ⟨C.mul o, fun z m => by grw [Pi.mul_apply, nnnorm_mul, e, k₁, l z m]; simp [size_neg]⟩ (fun y m d x => by
      rw [C.taylor_mul o, taylor_const, MvPowerSeries.coeff_C_mul, nnnorm_mul, e]
      exact mul_le_of_le_one_of_le (pow_le_one' (inv_le_one_of_one_le₀ one_lt_ell.le) _) (small y m d x)) y (region_mono le_sup_left m)
  rw [Pi.mul_apply, nnnorm_mul, e, add_mul, pow_add] at this
  exact (le_of_mul_le_mul_left this (pow_pos (inv_pos.2 ell_pos) _)).trans n₁

variable {K : Lin} [Tensor K] [ValuedField K] [AdicField σ K] {S : Surface K 𝔾 Lam.Point}

theorem only_eq_zero_of_disc {L : Cuts K Hs G} {s : L.Fun} {Z : Set G} {z : Hs} (e : L.only .univ s = s) (m : MeasurableSet Z) (q : 0 < ρ) (p : 0 < t)
    (h : ∀ y ∈ disc z ρ, L.jetsOn Z y t s = 0) : L.only Z s = 0 := by
  obtain ⟨S, c, r, k⟩ := exists_countable_in_disc (σ := σ) z q p
  obtain ⟨B, l⟩ := L.exists_le (s := L.only Z s) (by rw [L.only_only .univ m, univ_inter])
  have w := (isMetric_stair (σ := σ) (H := G) (P := Hs) B).toIsWeight
  have o (y : Hs) := isOper_taylorPoly (σ := σ) (.expo t) y
  refine (Cuts.Models.var ()).eq_zero (s := fun _ => L.only Z s) (fun _ => w) (fun _ => l) ((Coef.eventually_has z).mono fun 𝕜 q => ?_)
  filter_upwards [Cuts.shadow_obeys .., (eventually_countable_ball c).2 fun y m => ((Cuts.Models.var (L := L) ()).app (o y)).null_over
    (s := fun _ => L.only Z s) ((L.only_app Z (o y) s).symm.trans (h y (r y m).1))
    (.of_forall fun i g f o => (isLinear_taylorPoly ((r y m).2 𝕜 q) _).isFn (o _))] with x ⟨x₁, x₂, x₃⟩ N
  have b : IsMult (x.f · ()) := ⟨⟨𝕜, .of_forall (x₂ · ())⟩, fun R => (w.eventually_le R L.bounded).exists.imp fun t l => by
    filter_upwards [l, x₃ () R] with i l q z m using (q.2 z m).trans (l _ (subset_closure (x₁ i)) z m)⟩
  exact k _ b fun y m => ⟨_, (o y).isMult b, N y m, fun i _ l => ((coeff_taylorPoly ..).trans (ite_eq_left_iff.2 (absurd l))).symm⟩

theorem exists_translate_pos {H : HaarGroup} {X : Type} [MulAction H X] (T : Frame K H X) {α : Profile H} (n : α ≠ 0) (b : H) :
    ∃ (u : H) (ψ : Profile H), 0 < ψ b ∧ ∀ x, (T.translate u).K x α = T.K x ψ := by
  obtain ⟨a, p⟩ : ∃ a, 0 < α a := by contrapose! n; exact DFunLike.ext _ _ fun a => (n a).antisymm (α.nonneg a)
  exact ⟨b * a⁻¹, (b * a⁻¹) • α, by simpa, fun _ => rfl⟩

theorem frequently_place (f : Lam.frames K ⊆ S.frames) (L : Lam.Label K Hs Γ G) (g : G) (z : Hs) (q : 0 < ρ) :
    ∃ᶠ x in S.generic, x ∈ Lam.place g '' disc z ρ := by
  intro h
  obtain ⟨C, c⟩ := S.excess_special_le h
  have : (thin 𝔾).NeBot := (inferInstance : ∀ G, (thin G).NeBot) _
  obtain ⟨α, c, n⟩ := (c.and thin_ne_zero).exists
  obtain ⟨F, w, -⟩ := L.exists_framing (w := (|C| + 1) / rate) (div_pos (by positivity) rate_pos)
  obtain ⟨b, m⟩ := F.label.nonempty
  obtain ⟨u, ψ, pa, i⟩ := exists_translate_pos F.frame n (onLeaf (G.toGt g) b)
  set Z := {x | ψ (onLeaf (G.toGt g) b) / 2 < ψ (onLeaf (G.toGt g) x)}
  have o : IsOpen Z := isOpen_lt continuous_const (ψ.continuous.comp (continuous_onLeaf _))
  have e : F.source.sub (⨅ y : disc z ρ, F.label.cellKer (Lam.place g y) ψ) ≤ F.source.sub ⊥ := by
    rw [← F.source.sub_sections_inf]
    refine F.source.sub_mono fun s ⟨i, k⟩ => F.label.eq_zero_of_only i o ⟨b, half_lt_self pa, m⟩ ?_
    exact only_eq_zero_of_disc (F.label.mem_sections.1 i).1 o.measurableSet q (half_pos pa) fun y d =>
      Cuts.mem_cellKer.1 ((Submodule.mem_iInf _).1 k ⟨y, d⟩) (G.toGt g) y (smul_inv_smul ..) _ _ o.measurableSet fun _ (l : _ < _) => l.le
  rw [F.source.sub_iInf fun _ => Cuts.full_cellKer .., F.source.sub_bot] at e
  have c := c _ (f ⟨F, u, rfl⟩)
  rw [excess_eq_rank_sub_rank_inf₂, le_bot_iff.1 (le_trans (inf_le_inf_left (F.frame.translate u).space (le_iInf fun y => ?_)) e), rk_bot, sub_zero] at c
  · refine c.not_gt (mul_lt_of_lt_one_left (Frame.rk_pos _) ((div_lt_one (Frame.width_pos _)).2 ?_))
    show C < rate * F.w
    rw [w, mul_div_cancel₀ _ rate_pos.ne']; linarith [le_abs_self C]
  · exact iInf₂_le_of_le (Lam.place g y) (not_not.2 ⟨y, y.2, rfl⟩) (i _).le

end SteinbergRankThree.Coordinates
