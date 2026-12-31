import Gln.GaussianModel.FormsAsCovers.ShtukaSquare.GenericFibre.Ratio
import Gln.GaussianModel.FormsAsCovers.ShtukaSquare.StableIdeals.SubsequenceDiagonals
import Gln.GaussianModel.FormsAsCovers.ShtukaSquare.Towers.SectionRatio
import Gln.GaussianModel.FormsAsCovers.ShtukaSquare.Towers.SymmetricSubsequence
import Gln.GaussianModel.FormsAsCovers.ShtukaSquare.Smooth.ApproximateSplitting

noncomputable section
namespace FormsAsCovers.Blur.Bridge
open GaussianFoundations.Laurent QuaternionForms Set Function Filter Topology Grand Grand.Variety FormsAsCovers.Blur.True Steady
open Submodule (span subset_span span_le)
open UltraPower (diag)
open scoped Pointwise

variable {K F 𝔾 : Type} [OpField K] [OpField F] {d N : ℕ} [NeZero d] {w e t : ℚ} {ε : ℝ}

theorem tendsto_norm_fast (z : ℕ → ℕ → F) : ∀ᶠ j in fast, Tendsto (fun m => ‖UltraPower.mk late (z m)‖) late (𝓝 ‖UltraPower.mk late fun m => z m (j m)‖) :=
  (Model.eventually_pos (fun ε p => eventually_fast <| .of_forall fun m => Metric.tendsto_nhds.1 (UltraPower.tendsto_rank late (z m)) ε p)
    fun _ _ _ l h => h.mono fun _ k => k.trans_le l).mono fun _ h => (UltraPower.tendsto_rank late _).congr_dist (Metric.tendsto_nhds.2 (by simpa using h))

theorem pos_const (p : 0 < t) : Pos fun _ : Unit => t := fun _ => p

theorem exists_scalars [Consts K F] (X : Tower K F late Unit d) (pw : 0 < w) (pt : 0 < t) (p : 0 < ε) : ∃ C : Finset F, ↑C ⊆ X.scalars (fun _ => w) ∧
    Rk (X.Γ (real fun _ => w + t)) (⨆ c : C, X.im (diag late c.1) (real fun _ => t)) ≤ .ofReal ε := by
  have z := (pos_const pw).add (pos_const pt)
  have big := mul_pos X.v_pos (z.monomial d)
  have stable := isStable_odd_image (X.stable z) (X.finite _)
  obtain ⟨u, lo, hi⟩ := exists_between (max_lt big (sub_lt_self _ p))
  rw [max_lt_iff] at lo
  obtain ⟨C, sub, f, gen⟩ := X.generate (pos_const pw) (pos_const pt) lo.1 hi
  lift C to Finset F using f
  refine ⟨C, sub, le_of_eq_of_le ?_ ((X.Rk_le_iff (s := fun _ : Unit => 1) (s' := fun (c : C) _ => c.1) (t := fun _ => real fun _ => w + t) (t' := fun _ => real fun _ => t) p.le).2
    fun η q => .of_forall fun n => ?_)⟩
  · rw [X.image_unit, map_one, X.im_one]; rfl
  obtain ⟨δ, pδ, small⟩ := exists_pos_mul_lt q (2 * u + 1)
  filter_upwards [gen _ (sub_lt_self 1 pδ), stable_close stable big.le pδ, C.eventually_all.2 fun c m => X.smul (pos_const pt) (sub m)] with i gen up inc
  have κ : (0 : ℝ) < X.κ i := Nat.cast_pos.2 (X.κ_pos i)
  have f := C.finite_toSet.mul (X.finite (fun _ => t) i)
  rw [← excess_image_oddEmbedding f finite_empty, image_empty] at gen
  rw [← union_eq_right.2 (image_mono (f := od) (mul_subset_iff.2 fun c m s k => inc c m ⟨s, k, rfl⟩ : ↑C * X.pad (fun _ => t) i ⊆ _))] at up
  obtain ⟨a, y, b, c⟩ := (close_of_union ((X.finite ..).image _) (f.image _) (mul_pos κ lo.1) up gen).weaken (δ' := η) (r' := X.κ i * (ε + η))
    (by linarith [mul_pos lo.1 pδ]) (by linarith [mul_lt_mul_of_pos_left (add_lt_add lo.2 small) κ])
  simp only [approx_rat]
  refine ⟨a, y, b, (Rk.mono (Submodule.span_mono (iUnion_subset fun _ => one_tens.le)) (sup_le_sup_right (Submodule.span_mono ?_) _)).trans c⟩
  rintro _ ⟨_, ⟨c, m, s, k, rfl⟩, rfl⟩
  exact mem_iUnion.2 ⟨⟨c, m⟩, mem_tens.2 ⟨c, rfl, s, k, by rw [map_mul, (X.scalar (sub m)).odd_eq_self, (X.scalar (sub m)).ev_eq]⟩⟩

section
variable {R : Type} [Sections R]

theorem exists_sum (σ : R) : ∀ n : ℕ, ∃ c c' : Fin n → consts R, min 1 (n * ‖σ‖) ≤ ‖∑ i, c i * σ * c' i‖
  | 0 => by simp
  | n + 1 => by
    obtain ⟨c, c', h⟩ := exists_sum σ n
    have : (Const.incl R).toNHom.Serves := fun g T x c f =>
      let ⟨θ, m, u, l, e⟩ := CField.swaps_const g T x c f; ⟨.mk θ m, Const.isUnit_coe.1 u, Const.lies_coe.1 l, e⟩
    have gen (a b : R) : ∃ γ : consts R, ‖a * γ * b‖ = min ‖a‖ ‖b‖ := let ⟨γ, g⟩ := this.exists_generic (toFinite {a, b}).countable; ⟨⟨γ, γ.mem⟩, g.rank_mul⟩
    generalize eq : ∑ i, (c i : R) * σ * c' i = z at h
    obtain ⟨v, reg⟩ := OpField.regular z
    have p : ‖1 - z * v‖ = 1 - ‖z‖ := by rw [rank_one_sub (by rw [← mul_assoc, reg]), rank_mul_quasi reg]
    obtain ⟨γ, a⟩ := gen (1 - z * v) σ
    obtain ⟨δ, m, ⟨x, b⟩, y, k⟩ := Blur.exists_gcd z (γ * σ)
    refine ⟨Fin.snoc c γ, Fin.snoc c' ⟨δ, m⟩, ?_⟩
    simp only [Fin.sum_univ_castSucc, Fin.snoc_castSucc, Fin.snoc_last, eq]
    generalize z + γ * σ * δ = s at b k
    have l := rank_mul_le_left ((1 - z * v) * s) y
    rw [mul_assoc, ← k, ← mul_assoc, a, p, rank_one_sub_mul (by rw [← mul_assoc, reg]) (y := x * v) (by rw [← mul_assoc, ← b]), rank_mul_quasi reg] at l
    have := norm_nonneg σ
    push_cast; rw [add_mul, one_mul]; grind

theorem near_of_identity (Y : Space R) {c τ q : R} {a x y : ℝ} (sc : c ∈ sec R a) (sτ : τ ∈ sec R x) (sq : q ∈ sec R (a + x)) :
    Y.G (Y.im c (x + y)) (Y.im q y) ≤ .ofReal (Y.len (Y.Γ (x + y)) - ‖τ‖ * Y.len (Y.Γ y) + ‖c * τ - q‖ * Y.len (Y.Γ (a + x + y))) := by
  have sub := Y.im_le (sub_mem (mul_mem_sec sc sτ) sq) y
  refine le_trans ?_ (ENNReal.ofReal_le_ofReal (add_le_add ((Y.len_quot (Y.im_le sτ y)).trans_le (sub_le_sub_left (Y.le_len_im sτ y) _))
    (Y.len_le_rank sub (Y.times_mono le_top))))
  rw [Space.len, ← ENNReal.toReal_add (Y.ne_top le_rfl) (Y.ne_top sub), ENNReal.ofReal_toReal (ENNReal.add_ne_top.2 ⟨Y.ne_top le_rfl, Y.ne_top sub⟩)]
  refine (Y.G.triangle ..).trans (add_le_add (Y.G.map_le ..) ((Y.G.mono_left (X' := Y.im (c * τ - q) y ⊔ Y.im q y) ?_).trans (by rw [Y.G.sup_self]; exact Y.G.anti_right bot_le)))
  rintro _ ⟨_, ⟨ξ, m, rfl⟩, rfl⟩
  exact Submodule.mem_sup.2 ⟨_, ⟨ξ, m, rfl⟩, _, ⟨ξ, m, rfl⟩, by simp [sub_smul, mul_smul]⟩

end

namespace Link
variable {T : Total d} {X : Polarised K Unit d} [Group 𝔾] [A : X.Acts 𝔾] (L : Link T X 𝔾 N)

theorem exists_tower {W : Type} [Countable W] {a : W → Unit → ℚ} {B : W → ℕ → Set X.F} (h : ∀ w, L.large.Terms late (a w) (B w)) :
    ∃ Y : Tower K X.F late Unit d, (∀ w, Y.Terms late (a w) (B w)) ∧ Y.v = L.large.v ∧ Y.scalars = L.large.scalars := by
  let Q (b : W × ℕ × (Unit → ℚ) × ℚ) (i : L.J) := excess K (L.large.κ i) (tens (B b.1 b.2.1) (L.large.pad b.2.2.1 i)) (od '' L.large.pad (a b.1 + b.2.2.1) i) ≤ b.2.2.2
  obtain ⟨Y, f, pad, κ, v, scalars, -, rel⟩ := L.large.exists_sequence (by rw [L.scalars_eq]; exact L.countable) (α := Empty) (γ := fun _ => .id _) (c := 1) (h := (·.elim))
    (p := (·.elim)) (·.elim) (R := fun b _ i => (∀ᶠ i in L.U, Q b i) → Q b i) fun b => .of_forall fun _ => (eventually_imp_distrib_left (q := Q b)).2 id
  refine ⟨Y, fun w t ε z q => ?_, v, scalars⟩
  obtain ⟨η, q, l⟩ := exists_pos_rat_lt q
  refine (h w z (Rat.cast_pos.2 q)).mono fun n k => (eventually_const.1 (rel (w, n, t, η))).mono fun i h => ?_
  rw [pad, pad, κ]; exact le_trans (h k) l.le

theorem exists_filter : ∃ 𝒢 : Filter (Tower K X.F late Unit d), 𝒢.NeBot ∧ CountableInterFilter 𝒢 ∧ (∀ᶠ Y in 𝒢, Y.Above X.tower ∧ Y.v = X.tower.v) ∧
    ∀ {t s}, Tame L.large t s → ∀ᶠ Y in 𝒢, s ∈ Y.𝒜 (real fun _ => t) := by
  have general {P α : Type} (S : P → α → Prop) (h : ∀ (W : Type) [Countable W] (p : W → P), ∃ Y, ∀ w, S (p w) Y) :
      ∃ 𝒢 : Filter α, 𝒢.NeBot ∧ CountableInterFilter 𝒢 ∧ ∀ p, ∀ᶠ Y in 𝒢, S p Y := by
    refine ⟨countableGenerate (range fun p => {Y | S p Y}), forall_mem_nonempty_iff_neBot.1 fun U m => ?_, inferInstance, fun p => CountableGenerateSets.basic ⟨p, rfl⟩⟩
    obtain ⟨W, sub, c, l⟩ := mem_countableGenerate_iff.1 m
    have := c.to_subtype
    choose p e using fun w : W => sub w.2
    exact (h W p).imp fun Y k => l fun w m => (e ⟨w, m⟩).subset (k _)
  obtain ⟨𝒢, a, b, mem⟩ := general (fun (p : {p : (Unit → ℚ) × (ℕ → Set X.F) // L.large.Terms late p.1 p.2}) (Y : Tower K X.F late Unit d) =>
    Y.Terms late p.1.1 p.1.2 ∧ Y.v = L.large.v ∧ Y.scalars = L.large.scalars) fun W _ p => (L.exists_tower fun w => (p w).2).imp fun _ h w => ⟨h.1 w, h.2⟩
  refine ⟨𝒢, a, b, ?_, ?_⟩
  · filter_upwards [eventually_countable_forall.2 fun a : {a : Unit → ℚ // Pos a} => mem ⟨(a.1, X.tower.pad a.1), L.above.terms a.2⟩] with Y h
    obtain ⟨-, v, s⟩ := h ⟨_, pos_const one_pos⟩
    exact ⟨⟨fun p => (h ⟨_, p⟩).1, fun _ => by rw [s, L.scalars_eq]⟩, v.trans L.v_eq⟩
  rintro t _ ⟨s, rfl, h⟩
  filter_upwards [mem ⟨(fun _ => t, fun i => {s i}), h⟩] with Y h
  exact Y.mem_of_rat fun t p => Y.mk_im_le fun ε q => by simpa only [approx_add, approx_rat] using h.1 p q

theorem exists_terms (pw : 0 < w) (pe : 0 < e) (pε : 0 < ε) {σ : ℕ → X.F} (mem : UltraPower.mk late σ ∈ X.tower.𝒜 (real fun _ => w)) (unit : IsUnit (UltraPower.mk late σ)) :
    ∃ ρ : ℕ → X.F, .mk late ρ ∈ X.tower.𝒜 (real fun _ => e) ∧ ∀ᶠ m in late, ∃ k > (0 : ℕ), ∃ s τ, T.IsSection ((w + e + e) / k) s ∧ T.IsSection (e / (k : ℕ)) τ ∧
      ∀ᶠ n in late, IsUnit (s n) ∧ ‖ev (σ m) * ρ m * L.into k (τ n) - L.into k (s n)‖ ≤ 5 * ε := by
  let P (m ρ) := ∃ k > (0 : ℕ), ∃ s τ, T.IsSection ((w + e + e) / k) s ∧ T.IsSection (e / (k : ℕ)) τ ∧
    ∀ᶠ n in late, IsUnit (s n) ∧ ‖ev (σ m) * ρ * L.into k (τ n) - L.into k (s n)‖ ≤ 5 * ε
  obtain ⟨c, mc⟩ := X.tower.nonempty (pos_const pe)
  obtain ⟨θ, pθ, frac⟩ := exists_fraction pε
  have big := mul_pos X.tower.v_pos ((pos_const pe).monomial d)
  obtain ⟨η, pη, small⟩ := exists_pos_mul_lt pθ (1 / (X.tower.v * monomial d fun _ : Unit => e) + 1)
  have keeps := (X.tower.Rk_le_iff (s := fun _ : Unit => σ) (s' := fun _ : Unit => 1) (t := fun _ => real fun _ => e) (t' := fun _ => (real fun _ => w) + real fun _ => e) le_rfl).1
    ((Rk.eq_zero (by rw [X.tower.image_unit, X.tower.image_unit, map_one, X.tower.im_one]; exact X.tower.mem_𝒜.1 mem _)).trans_le bot_le) η pη
  let S (i ρ) := ∃ g : 𝔖, ρ ∈ span Kᵐᵒᵖ ((g • ·) '' X.tower.pad (fun _ => e) i ∪ {c})
  have good : ∀ᶠ m in late, ∀ᶠ i in late, ∃ ρ, S i ρ ∧ P m ρ := by
    filter_upwards [keeps, (UltraPower.tendsto_rank late σ).eventually_const_le ((sub_lt_self 1 pε).trans_eq (isUnit_iff_rank.1 unit).symm)] with m keeps rank
    filter_upwards [keeps, stable_lower (X.tower.stable (pos_const pe)) big le_rfl (sub_lt_self 1 pθ), L.eventually_ratio (add_pos pw pe) pe pε] with i keeps full ratio
    have κ : (0 : ℝ) < X.tower.κ i := Nat.cast_pos.2 (X.tower.κ_pos i)
    simp only [Tower.row, approx_add, approx_rat, iUnion_const, Pi.one_apply, singleton_one, one_tens] at keeps
    obtain ⟨ρ, mρ, u, g, q, mq, near⟩ := frac (X.tower.finite ..) (X.tower.finite ..) (X.tower.scalar mc) (mul_pos κ big)
      ((excess_le_of_close (mul_pos κ big) keeps).trans_lt (lt_of_eq_of_lt (by rw [mul_div_mul_left _ _ κ.ne']; ring) small)) full
    obtain ⟨k, pk, s, τ, a, b, h⟩ := ratio q mq g
    obtain ⟨π, eq⟩ := exists_move_eq GaussianFoundations.TestsBoundedBy.odd ρ
    refine ⟨od ρ, ⟨π, by simpa only [image_union, image_singleton, (X.tower.scalar mc).fixed, ← eq] using! copy_mem_span π mρ⟩, k, pk, s, τ, a, b, h.mono fun n h => ⟨h.1, ?_⟩⟩
    have x : ‖σ m‖ ≤ ‖ev (σ m) * od ρ‖ := by simpa [mul_assoc, norm_hom] using rank_mul_le_left (ev (σ m) * od ρ) (u.map od).unit⁻¹.1
    grw [norm_sub_le_norm_sub_add_norm_sub _ (g • q * L.into k (τ n)), ← sub_mul, rank_mul_le_left, h.2]
    linarith [rank_smul g q, norm_sub_norm_le (ev (σ m) * od ρ) (g • q)]
  have this (m i) : ∃ ρ, S i ρ ∧ ((∃ ρ, S i ρ ∧ P m ρ) → P m ρ) := (em _).elim (Exists.imp fun _ (h : _ ∧ _) => ⟨h.1, fun _ => h.2⟩) fun h => ⟨0, ⟨1, zero_mem _⟩, fun k => (h k).elim⟩
  choose ρ mρ h using this
  obtain ⟨j, good, mem, eq⟩ := ((eventually_fast good).and ((jump_mem X.tower fun m => Tower.sample_mem (pos_const pe) mc (.of_forall (mρ m))).and (jump_mk ρ))).exists
  exact ⟨_, eq ▸ mem, good.mono fun m => h m _⟩

include L

set_option maxHeartbeats 600000 in
theorem exists_identities (pw : 0 < w) (pe : 0 < e) (et : e ≤ t) (big : N * (w + e + e) < w + e + e + t) (pε : 0 < ε) {σ : X.Lim} (mem : σ ∈ X.tower.𝒜 (real fun _ => w))
    (unit : IsUnit σ) : ∃ Y : Tower K X.F late Unit d, Y.Above X.tower ∧ Y.v = X.tower.v ∧ ∃ g : Fin N → ℕ → 𝔾, ∀ c ∈ X.tower.scalars fun _ => w + e + e + t - e,
      ∃ τ ∈ Y.𝒜 (real fun _ => e), 1 - ε ≤ ‖τ‖ ∧ ∃ b : Fin N → X.Lim, (∀ i, b i ∈ Y.𝒜 fun _ => e + (e + t)) ∧ ‖diag late c * τ - ∑ i, g i • ev σ * b i‖ ≤ ε + N * (5 * ε) := by
  obtain ⟨σ, rfl⟩ := UltraPower.mk_surjective late σ
  obtain ⟨ρ, mρ, good⟩ := L.exists_terms pw pe pε mem unit
  obtain ⟨𝒢, _, _, above, tame⟩ := L.exists_filter
  have := (L.countable fun _ => w + e + e + t - e).to_subtype
  obtain ⟨G, mG, good⟩ := good.exists_mem
  have each (m) : ∃ g : Fin N → 𝔾, ∀ c : X.tower.scalars fun _ => w + e + e + t - e, ∃ (τ : ℕ → X.F) (b : Fin N → ℕ → X.F),
      (∀ᶠ Y in 𝒢, .mk late τ ∈ Y.𝒜 (real fun _ => e) ∧ ∀ i, .mk late (b i) ∈ Y.𝒜 (real fun _ => e + t)) ∧
        (m ∈ G → 1 - ε ≤ ‖UltraPower.mk late τ‖ ∧ ‖UltraPower.mk late fun n => c * τ n - ∑ i, A.hom (g i) (ev (σ m) * ρ m) * b i n‖ ≤ ε + N * (5 * ε)) := by
    obtain h | h := em' (m ∈ G)
    · exact ⟨1, fun _ => ⟨0, 0, by simp, fun k => (h k).elim⟩⟩
    obtain ⟨k, pk, s, τ', ms, mτ, near⟩ := good m h
    refine (L.generates pk (by positivity) pe et big pε ms (isUnit_iff_rank.2 (tendsto_nhds_unique (UltraPower.tendsto_rank late _)
      (tendsto_nhds_of_eventually_eq (near.mono fun _ h => isUnit_iff_rank.1 h.1))))).imp fun g h c => ?_
    obtain ⟨τ, b, tτ, rank, tb, l⟩ := h c c.2
    obtain ⟨τ, rfl⟩ := UltraPower.mk_surjective late τ
    obtain ⟨b, rfl⟩ := (UltraPower.mk_surjective late).comp_left b
    refine ⟨τ, fun i => (fun n => A.hom (g i) (L.into k (τ' n))) * b i, (tame tτ).and (eventually_all.2 fun i => ?_), fun _ => ⟨rank, ?_⟩⟩
    · filter_upwards [tame (L.moved (g i) pk (by positivity) mτ), tame (tb i)] with Y x y
      rw [mul_div_cancel₀ _ (by positivity), UltraPower.map_mk, UltraPower.map_mk] at x
      rw [map_mul, show (real fun _ : Unit => e + t) = (real fun _ => e) + real fun _ => t from funext fun _ => Rat.cast_add ..]; exact Y.mul_mem x y
    rw [show diag late c.1 = .mk late fun _ => c.1 from rfl] at l
    simp only [UltraPower.map_mk, comp_apply, ← map_mul, ← map_sum, ← map_sub] at l
    refine (le_of_tendsto_of_tendsto (UltraPower.tendsto_rank late _) ((UltraPower.tendsto_rank late _).add_const _) (near.mono fun n h => ?_)).trans (add_le_add l le_rfl)
    refine (norm_le_insert' ..).trans (add_le_add le_rfl ?_)
    simp only [Pi.sub_apply, Pi.mul_apply, Finset.sum_apply, sub_sub_sub_cancel_left, ← Finset.sum_sub_distrib, ← mul_assoc, ← sub_mul, ← map_mul, ← map_sub]
    exact (norm_sum_le_of_le _ fun i _ => (rank_mul_le_left ..).trans (((A.hom _).rank_map _).trans_le ((norm_sub_rev ..).trans_le h.2))).trans (by simp [mul_assoc])
  choose g τ b sec near using each
  obtain ⟨Y, ⟨above, v⟩, sec⟩ := (above.and (eventually_countable_forall.2 fun m => eventually_countable_forall.2 (sec m))).exists
  refine ⟨Y, above, v, fun i m => g m i, fun c' m => ?_⟩
  let c : X.tower.scalars _ := ⟨c', m⟩
  obtain ⟨j, ⟨x, x'⟩, y, rank, lim⟩ := (((jump_mem Y fun m => (sec m c).1).and (jump_mk (τ · c))).and <|
    (eventually_all.2 fun i => (jump_mem Y fun m => (sec m c).2 i).and (jump_mk (b · c i))).and <| (tendsto_norm_fast (τ · c)).and <|
      tendsto_norm_fast fun m n => c * τ m c n - ∑ i, A.hom (g m i) (ev (σ m) * ρ m) * b m c i n).exists
  replace near := Eventually.mono mG fun m => near m c
  refine ⟨_, x' ▸ x, ge_of_tendsto rank (near.mono fun _ => And.left), fun i => (g · i) • (UltraPower.mk late ρ : X.Lim) * .mk late fun m => b m c i (j m),
    fun i => Y.mul_mem (a := fun _ => e) (t := fun _ => e + t) (above.mem ((X.symmetric 𝔾).1.sec _ mρ)) (by rw [← (y i).2, ← Rat.cast_add]; exact (y i).1),
    le_of_eq_of_le (congrArg _ ?_) (le_of_tendsto lim (near.mono fun _ => And.right))⟩
  rw [show diag late c' = .mk late fun _ => c' from rfl, ev_mk]
  simp only [X.smul_mk, ← map_mul (UltraPower.mk late), ← map_sum, ← map_sub]
  exact congrArg _ (funext fun m => by simp [c, mul_assoc])

set_option maxHeartbeats 600000 in
theorem exists_translates (pw : 0 < w) (big : (N + 1) * w < t) (pε : 0 < ε) {σ : X.Lim} (mem : σ ∈ sec X.Lim w) (unit : IsUnit σ) :
    ∃ g : Fin N → ℕ → 𝔾, X.geometry.G (X.geometry.Γ t) (⨆ i, X.geometry.im (g i • ev σ) (t - w)) ≤ .ofReal ε := by
  obtain ⟨a, wa, at'⟩ := exists_between big
  have nw : 0 ≤ N * w := by positivity
  obtain ⟨C, sub, gen⟩ := exists_scalars X.tower (w := a) (by linarith) (sub_pos.2 at') (half_pos pε)
  let ℓ (x : ℝ) := X.tower.v * max x 0 ^ d
  have cast := Rat.continuous_coe_real
  obtain ⟨e, pe, e₁, e₂, small⟩ : ∃ e > (0 : ℚ), w + e + e < a ∧ N * (w + e + e) < a ∧ C.card * (ℓ (t - a) - (1 - e) * ℓ (t - a - e) + (e + N * (5 * e)) * ℓ t) < ε / 2 :=
    (((Continuous.tendsto (by fun_prop) 0).eventually_lt_const (by linarith)).and <| ((Continuous.tendsto (by fun_prop) 0).eventually_lt_const (by linarith)).and <|
      (Continuous.tendsto (by fun_prop) 0).eventually_lt_const (by simpa)).exists_gt
  obtain ⟨Y, above, v, g, h⟩ := L.exists_identities (t := a - w - e) pw pe (by linarith) (by linarith) (Rat.cast_pos.2 pe) mem unit
  rw [show w + e + e + (a - w - e) - e = a by ring] at h
  have ms (i) : g i • ev σ ∈ sec X.Lim w := (X.symmetric 𝔾).1.sec _ (let ⟨π, eq⟩ := exists_move_eq GaussianFoundations.TestsBoundedBy.even σ; (congrArg (· ∈ _) eq).mpr (hasCopies π mem))
  refine ⟨g, ?_⟩
  obtain ⟨f, eq⟩ : ∃ f : Fin N → UltraPower X.F late, ∀ i, g i • ev σ = f i := ⟨_, fun _ => rfl⟩
  simp only [eq] at h ms ⊢
  have one : ENNReal.ofReal (Y.v / X.tower.v) = 1 := by rw [v, div_self X.tower.v_pos.ne', ENNReal.ofReal_one]
  have le {Y : Tower K X.F late Unit d} (h : Y.Above X.tower) : Y.image f (fun _ _ => t - w) ≤ Y.Γ fun _ => t :=
    iSup_le fun i => (Y.mem_𝒜.1 (h.mem (ms i)) _).trans_eq (congrArg _ (funext fun _ => add_sub_cancel ..))
  have same := (Rk.add_of_le (le X.tower.above_self) bot_le).trans (.trans (by rw [Tower.Rk_Γ, Tower.Rk_Γ, Tower.len, Tower.len, v]) (Rk.add_of_le (le above) bot_le).symm)
  rw [above.Rk_eq (a := fun _ => t) (t := fun _ _ => t - w) fun i =>
    (congrArg X.tower.𝒜 (funext fun _ => sub_sub_cancel (t : ℝ) w)).ge (ms i), one, one_mul, ENNReal.add_left_inj (Rk_ne_top (X.tower.fg_image ..) _)] at same
  refine same.trans_le ?_
  have gen' := above.Rk_le (fun _ : Unit => 1) (fun c : C => diag late c.1) (fun _ => real fun _ => a + (t - a)) fun _ => real fun _ => t - a
  rw [one, one_mul, Tower.image_unit, Tower.image_unit, Tower.im_one, Tower.im_one] at gen'
  replace gen := gen'.trans gen
  rw [add_sub_cancel] at gen
  rw [← add_halves ε, ENNReal.ofReal_add (by positivity) (by positivity)]
  refine (Rk.triangle ..).trans (add_le_add gen ((Rk.iSup_le_sum ..).trans (le_trans ?_ (ENNReal.ofReal_le_ofReal small.le))))
  rw [← nsmul_eq_mul, ENNReal.ofReal_nsmul, ← Fintype.card_coe]
  refine Finset.sum_le_card_nsmul _ _ _ fun c _ => ?_
  obtain ⟨τ, mτ, rank, b, mb, near⟩ := h c (sub c.2)
  let X' : Polarised K Unit d := { X with tower := Y }
  have len (x) : @Space.len _ X'.sections (@Geometry.toSpace _ X'.sections X'.geometry) (@Space.Γ _ X'.sections (@Geometry.toSpace _ X'.sections X'.geometry) x) = ℓ x :=
    (congrArg _ (Y.Rk_Γ _)).trans ((ENNReal.toReal_ofReal (Y.len_nonneg _)).trans (by simp [Tower.len, v, ℓ]))
  have key := @near_of_identity _ X'.sections (@Geometry.toSpace _ X'.sections X'.geometry) (diag late c.1) τ (∑ i, f i * b i) a e (t - a - e)
    (above.mem (X.tower.scalar_mem (a := real fun _ => a) (.of_forall fun _ => (approx_rat ..).symm ▸ sub c.2))) mτ
    (sum_mem (S := Y.𝒜 fun _ => a + e) fun i _ => by convert Y.mul_mem (above.mem (ms i)) (mb i) using 2; ext; simp; ring)
  rw [len, len, len, add_sub_cancel, show (a + e + (t - a - e) : ℝ) = t by ring] at key
  have pos (x) : 0 ≤ ℓ x := mul_nonneg X.tower.v_pos.le (by positivity)
  refine le_trans (Rk.mono (le_of_eq (congrArg (Y.im _) (funext fun _ => Rat.cast_sub ..))) ?_) (key.trans (ENNReal.ofReal_le_ofReal
    (add_le_add (sub_le_sub_left (mul_le_mul_of_nonneg_right rank (pos _)) _) (mul_le_mul_of_nonneg_right near (pos _)))))
  change Y.im _ (fun _ => t - a - e) ≤ _
  rintro _ ⟨ξ, m, rfl⟩
  rw [DistribSMul.toLinearMap_apply, Finset.sum_smul]
  exact sum_mem fun i _ => Submodule.mem_iSup_of_mem i ⟨_, (congrArg Y.Γ (by ext; simp; ring)).le (mb i _ _ m), (mul_smul ..).symm⟩

set_option maxHeartbeats 400000 in
theorem uniform : X.geometry.Uniform (ℕ → 𝔾) (N + 2) := fun w t ε pw le pε => by
  obtain ⟨n, many⟩ := exists_nat_gt ε⁻¹
  refine ⟨N * n, fun σ mem rank => ?_⟩
  obtain ⟨c, c', unit⟩ := exists_sum σ n
  rw [min_eq_left (by grw [← rank, ← many, inv_mul_cancel₀ pε.ne'])] at unit
  obtain ⟨v, -, k, vol⟩ := X.ample.volume
  have pN : (0 : ℝ) < N + 1 := by positivity
  obtain ⟨x, ⟨big, near⟩, pos⟩ := exists_below (t := fun _ : Unit => w + t) (P := fun x => (N + 1) * w < x () ∧ v * (w + t) ^ k - v * x () ^ k < ε)
    (((Continuous.tendsto (by fun_prop) _).eventually_const_lt (by linarith)).and ((Continuous.tendsto (by fun_prop) _).eventually_lt_const (by simpa)))
  replace pos : 0 < w + t - x () := pos ()
  simp only [real] at big near
  obtain ⟨a, wa, ax⟩ := exists_rat_btwn ((lt_div_iff₀' pN).2 big)
  have scalar {y : ℝ} (p : 0 < y) : ∃ θ ∈ sec X.Lim y, IsScalar θ :=
    let ⟨_, h⟩ := ((approx_pos (t := fun _ : Unit => y) fun _ => p).mono fun _ => X.tower.nonempty).choice
    ⟨_, X.tower.scalar_mem h, isScalar_mk (h.mono fun _ => X.tower.scalar)⟩
  obtain ⟨θ, mθ, sθ⟩ := scalar (sub_pos.2 wa)
  obtain ⟨θ', mθ', sθ'⟩ := scalar pos
  obtain ⟨g, h⟩ := L.exists_translates (w := a) (t := x ()) (Rat.cast_pos.1 (pw.trans wa)) (mod_cast (lt_div_iff₀' pN).1 ax) (sub_pos.2 near)
    (add_sub_cancel w a ▸ mul_mem_sec (sum_mem fun i _ => mul_const_mem (const_mul_mem (c i).2 mem) (c' i).2) mθ)
    ((isUnit_iff_rank.2 ((GaussianFoundations.Laurent.rank_le_one _).antisymm unit)).mul sθ.1)
  obtain ⟨π, eq⟩ := exists_move_eq GaussianFoundations.TestsBoundedBy.even ((∑ i, c i * σ * c' i) * θ)
  obtain ⟨u, mu, inv, -, swap⟩ := CField.swaps_const π ∅ (fun _ => (∑ i, c i * σ * c' i) * θ) countable_empty (by simp)
  obtain ⟨u', inv⟩ := (Const.isUnit_coe (c := .mk u mu) |>.1 inv).exists_right_inv
  replace eq : ev ((∑ i, c i * σ * c' i) * θ) = ∑ i, u * c i * σ * (c' i * θ * u') := eq.trans <| .trans (b := u * ((∑ i, c i * σ * c' i) * θ) * u')
    (by rw [swap 0, mul_assoc, show u * u' = 1 from congrArg Const.val inv, mul_one]) (by simp only [Finset.sum_mul, Finset.mul_sum, mul_assoc])
  have sym := (X.symmetric 𝔾).1
  generalize X.geometry.toSpace = Y at h vol sym
  refine ⟨fun p => g (finProdFinEquiv.symm p).1, fun p => ⟨u, mu⟩ * c (finProdFinEquiv.symm p).2, ?_⟩
  have sub : Y.im θ' (x ()) ≤ Y.Γ (w + t) := by simpa using Y.im_le mθ' (x ())
  have len := Y.le_len_im mθ' (x ())
  rw [isUnit_iff_rank.1 sθ'.1, vol _ ((mul_pos pN pw).trans big)] at len
  refine (Y.G.triangle _ (Y.im θ' (x ())) _).trans ((add_le_add (ENNReal.ofReal_toReal (Y.ne_top le_rfl)).ge ((Y.G.anti_right ?_).trans ((Y.G.map_le ..).trans h))).trans ?_)
  · refine (Y.times_iSup ..).trans_le (iSup_le fun i => ?_)
    rw [← Y.times_mul, (sθ'.commute _).eq, eq, Finset.smul_sum, Finset.sum_mul]
    refine Y.times_le.2 fun ξ m => ?_
    rw [Finset.sum_smul]
    refine sum_mem fun j _ => Submodule.mem_iSup_of_mem (finProdFinEquiv (i, j)) (Y.mem_times.2 ⟨_,
      (congrArg Y.Γ (by ring)).le (Y.smul_mem (mul_mem_sec (sym.sec (g i) (mul_const_mem (const_mul_mem (c' j).2 mθ) u'.mem)) mθ') m), ?_⟩)
    simp only [Equiv.symm_apply_apply, ← mul_smul, smul_mul' (g i), sym.const _ mu, sym.const _ (c j).2, Subring.coe_mul, mul_assoc]
  rw [← ENNReal.ofReal_add ENNReal.toReal_nonneg (sub_pos.2 near).le, Y.len_quot sub, vol _ (by nlinarith)]
  exact ENNReal.ofReal_le_ofReal (by linarith)

end Link
end FormsAsCovers.Blur.Bridge
