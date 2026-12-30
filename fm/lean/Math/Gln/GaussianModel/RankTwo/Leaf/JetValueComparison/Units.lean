import Gln.GaussianModel.RankTwo.Leaf.JetValueComparison.Origin
import Gln.GaussianModel.RankTwo.Leaf.JetValueComparison.Units.IdealDegrees
import Gln.GaussianModel.RankTwo.Leaf.JetValueComparison.Units.OrderIdeal
import Gln.GaussianModel.RankTwo.Leaf.JetValueComparison.Units.SubsystemProportion

noncomputable section
namespace RankTwoForms.Leaf.JetValueComparison
open GaussianFoundations GaussianFoundations.Galois Maass Planes Lin.Sub Filter Topology Finset MeasureTheory

variable {τ : Scale} {F : Lin} [Tensor F] {𝒜 : Line τ F} {𝓛 : Leaf 𝒜} {H : Heights 𝓛.toFunctions} (T : Sys 𝓛) {δ w e m ε η : ℝ} {d v : ℕ} {S : Set Site}
  {ψ χ : Angle → ℝ}

namespace Sys

def polys (v : ℕ) (ε : ℝ) (z : Pt) : F.Sub (Fin v) := 𝒜.zeros v z.2 ε ⊔ (T.fn z).pow _

variable (p : 0 < ε) (l : ε ≤ v)
include p

theorem fn_polys (v) : 𝓛.Fn (T.polys v ε) := (Functions.Fn.zeros v p).sup T.isFn.pow

include l

theorem target_polys : target (T.polys v ε) = ε * corank T.fn :=
  tendsto_nhds_unique ((T.fn_polys p v).tendsto.const_sub _) <| ((T.isFn.tendsto.const_sub 1).const_mul ε).congr fun z => by
    rw [polys, rk_sup_pow (by sites [𝒜.on_zeros v z.2 ε, T.off z]), 𝒜.rk_zeros p.le l, Nat.card_fin]; ring

theorem ht_polys : H.ht (T.polys v ε) ≤ v * (ε * corank T.fn) + ε * T.size := by
  have f := Functions.Fn.zeros (𝓕 := 𝓛.toFunctions) v p
  have r : (rank fun z : Pt => 𝒜.zeros v z.2 ε) = v - ε := tendsto_nhds_unique f.tendsto (by simp [𝒜.rk_zeros p.le l])
  refine le_of_eq_of_le (congrArg H.ht (funext fun z => ?_)) ((H.comap (.pull Prod.fst) (f.left.sup T.isFn.right)).trans
    ((H.mul f T.isFn (fun _ => 𝒜.on_zeros ..) T.off).trans ?_))
  · rw [left_eq_up, right_eq_up, ← (up (F := F) (ι := Fin v)).map_sup, ← polys]; ext; simp
  have := mul_le_mul_of_nonneg_left (H.poly v p) T.isFn.corank_nonneg
  simp [target, r, corank] at this ⊢; linarith [mul_le_mul_of_nonneg_left (H.le_size (𝓛.jets_size T.jets)) p.le]

end Sys

theorem Stage.integral_short_le (x : Stage H) {Δ} (h : IsIdeal 𝒜 Δ) (c : Continuous ψ) (p : ∀ θ, 0 ≤ ψ θ) (b : ∀ θ, χ θ ∈ Set.Ioc (ψ θ + x.ε) m) (l : m ≤ x.v)
    (l' : v ≤ x.v) : ∫ θ, x.O.short (T.polys v x.ε) ((𝒜.mulBy v x.v 0 0).preimage Δ) (ψ θ) θ ≤
      x.ε * (x.miss m T T 0 + mean fun θ => exc Δ (T.jet x.v θ ⊔ 𝒜.zeros x.v 0 (χ θ))) := by
  have k := continuous_short_along x.O (T.fn_polys x.pos v) c p ((𝒜.mulBy v x.v 0 0).preimage Δ)
  rw [← mean_eq k, miss, ← Weight.map_add, ← Weight.const_mul]
  refine mean.mono (fun θ => ?_) ((isCompact_univ.exists_bound_of_continuousOn k.continuousOn).imp fun _ => by simp)
  have ⟨b₁, b₂⟩ := b θ
  have h₁ : x.O.short (T.polys v x.ε) ((𝒜.mulBy v x.v 0 0).preimage Δ) (χ θ - x.ε) θ ≤ x.ε * x.lack (χ θ - x.ε) Δ T.fn θ :=
    (JetValueComparison.grows _ _ _ _ _).le (x.grows _ _ _ _) <| .of_forall fun z _ q e => by
      dsimp only [Sys.polys, spread]
      exact len_incl_le x.V (abs_le_one x.V e q) x.pos.le l' (T.off z) (Lin.Map.image_le_iff.2 le_rfl)
  have h₂ : x.lack (χ θ - x.ε) (T.jet x.v θ) T.fn θ ≤ x.lack m (T.jet x.v θ) T.fn θ := by
    unfold lack; exact div_le_div_of_nonneg_right (short_mono_order _ (by linarith [x.pos])) x.pos.le
  refine (short_mono_order _ (le_sub_iff_add_le.2 b₁.le)).trans (h₁.trans (mul_le_mul_of_nonneg_left ?_ x.pos.le))
  grw [add_zero, ← h₂]
  exact x.lack_ideal (by linarith [p θ]) (by simp) (b₂.trans l) h (T.isIdeal _ θ)

namespace Label
variable {T} (h : Label S d δ T)
include h

theorem exists_excess_zeros_le (p : 0 < ε) (l : ε ≤ v) (Y) : ∃ y ≠ 0, exc Y (𝒜.zeros v y ε) ≤ d * share (T.polys v ε) Y + 2 * (ε * δ) := by
  obtain ⟨z, a, b, n⟩ := (h.exhausts.and (((tendsto_finsetSum (range d) fun j _ => (tendsto_share (T.fn_polys p v) Y).comp (tendsto_add (arc d j))).eventually_le_const
    (lt_add_of_pos_right _ (mul_pos p h.error))).and (tendsto_comap.eventually (eventually_cofinite_ne 0)))).exists
  have o (I : Finset ℕ) : On 𝒜.sitesᶜ (I.inf fun j => T.fn (z + arc d j)) := Class.finsetInf _ fun _ _ => T.off _
  have r {Q} (o : On 𝒜.sitesᶜ Q) := rk_sup_pow (X := 𝒜.zeros v z.2 ε) (Q := Q) (by sites [𝒜.on_zeros v z.2 ε])
  have e (I : Finset ℕ) : (I.inf fun j => T.polys v ε (z + arc d j)) = 𝒜.zeros v z.2 ε ⊔ (I.inf fun j => T.fn (z + arc d j)).pow _ := by
    induction I using Finset.cons_induction with
    | empty => simp
    | cons i I _ ih =>
      rw [inf_cons, inf_cons, ih, Sys.polys, Prod.snd_add, arc_snd, add_zero]
      refine (eq_of_le_of_rk_le (by rw [pow_inf]; exact sup_inf_le) ?_).symm
      rw [eq_sub_of_add_eq' (rk_sup_add_inf ..), ← sup_sup_distrib_left, ← pow_sup, r (o I), r (T.off _), r (Class.sup _ (T.off _) (o I)), r (Class.inf _ (T.off _) (o I)),
        eq_sub_of_add_eq' (rk_sup_add_inf ..)]; linarith
  refine ⟨z.2, n, ?_⟩
  have k := excess_zeros_sup_pow_eq_mul z.2 p.le l (o (range d)) (Class.bot _)
  rw [← e] at k
  grw [excess_triangle₄ _ ((range d).inf fun j => T.polys v ε (z + arc d j)), excess_finsetInf_le_sum₅]
  simp at k b; linarith [mul_le_mul_of_nonneg_left a p.le]

theorem rk_sub_le (x : Stage H) {Δ} (i : IsIdeal 𝒜 Δ) (e : (x.ε : ℝ) ≤ v) (l : v ≤ x.v) {c} (m : c ∈ Set.Icc (0 : ℝ) v) :
    x.ε * (rk (Δ ⊓ 𝒜.polys x.v v) - rk (Δ ⊓ 𝒜.polys x.v c)) ≤ (v - c + x.ε) * (d * share (T.polys v x.ε) ((𝒜.mulBy v x.v 0 0).preimage Δ) + 2 * (x.ε * δ)) :=
  have ⟨_, n, k⟩ := h.exists_excess_zeros_le x.pos e ((𝒜.mulBy v x.v 0 0).preimage Δ)
  (i.rk_le n x.pos e l m).trans (mul_le_mul_of_nonneg_left k (by linarith [m.2, x.pos]))

variable (x : Stage H) (c : Continuous ψ) (p : ∀ θ, 0 ≤ ψ θ) (thin : x.ε < w ∧ x.ε ≤ e ∧ 2 * (x.ε : ℝ) < v ∧ δ ≤ e) (deep : m ≤ x.v ∧ v ≤ x.v) (link : x.miss m T T 0 ≤ e)
  (small : 2 * v * (5 * d / w + 2) * e ≤ w) {Δ : F.Sub (Fin x.v)} (i : IsIdeal 𝒜 Δ)
include c p thin deep link small i

theorem rk_le_of_order (b : ∀ θ, ψ θ + 3 * w ≤ m) (high : v ≤ (∫ θ, ψ θ) + w) (o : (mean fun θ => exc Δ (T.jet x.v θ ⊔ 𝒜.zeros x.v 0 (ψ θ + 3 * w))) ≤ e) :
    rk (Δ ⊓ 𝒜.polys x.v v) ≤ w := by
  have q := x.pos
  obtain ⟨t₁, t₂, t₃, t₄⟩ := thin
  have w₀ := q.trans t₁; have e₀ := q.trans_le t₂
  have l : (x.ε : ℝ) ≤ v := by linarith
  have f := T.fn_polys q v
  have a := mul_share_le x.O (U := 𝒜.zeros v 0 (v - x.ε)) (o := v - x.ε - x.ε) x.jensen f (by linarith) (c.add_const (2 * w)) (fun θ => by linarith [p θ])
    ((𝒜.mulBy v x.v 0 0).preimage Δ) fun t p z e => (lat_zeros_le x.V e p (sub_nonneg.2 l) q.le).trans (by gcongr; exact le_sup_left)
  have u : share (T.polys v x.ε) (𝒜.zeros v 0 (v - x.ε)) = x.ε * corank T.fn := T.target_polys q l ▸
    tendsto_nhds_unique_of_eventuallyEq (tendsto_share f _) (f.tendsto.const_sub _) ((tendsto_comap.eventually (eventually_cofinite_ne 0)).mono fun z n => by
      simp [exc, Sys.polys, ← sup_assoc, zeros_sup_zeros 𝒜 n (mod_cast q.le) l])
  grw [u, T.ht_polys q l, x.integral_short_le T (χ := (ψ · + 3 * w)) i (c.add_const _) (fun θ => by linarith [p θ]) (fun θ => ⟨by linarith, b θ⟩) deep.1 deep.2, link, o,
    integral_add integrable integrable, h.size_eq, t₄] at a
  simp only [integral_const, probReal_univ, one_smul] at a
  have s := ge_of_tendsto' (tendsto_share f ((𝒜.mulBy v x.v 0 0).preimage Δ)) fun _ => exc_nonneg ..
  have r := h.rk_sub_le x i l deep.2 ⟨le_rfl, v.cast_nonneg⟩
  generalize share _ ((𝒜.mulBy v x.v 0 0).preimage Δ) = σ at a s r
  have : σ ≤ 5 * x.ε * e / w := (le_div_iff₀ w₀).2 <| by
    linarith [mul_le_mul_of_nonneg_right high s, mul_nonneg q.le s, mul_le_mul_of_nonneg_left ((mul_le_of_le_one_right q.le T.isFn.corank_le_one).trans t₂) q.le]
  simp only [Line.polys_zero, inf_bot_eq, rk_bot, sub_zero] at r
  refine le_of_mul_le_mul_left (r.trans ?_) q
  grw [this, t₄, show (v + x.ε : ℝ) ≤ 2 * v by linarith]
  exact le_of_eq_of_le (by ring) (mul_le_mul_of_nonneg_left small q.le)

theorem le_share (b : ∀ θ, ψ θ + 3 * w + v ≤ m) (low : (∫ θ, ψ θ) + w ≤ v) (cost : exc ⊤ Δ ≤ (∫ θ, ψ θ) + 6 * w)
    (o : (mean fun θ => exc Δ (T.jet x.v θ ⊔ 𝒜.zeros x.v 0 (ψ θ + 3 * w))) ≤ e) :
    x.ε * (v - (∫ θ, ψ θ) - 7 * w) ≤ (v - (∫ θ, ψ θ) + w) * (d * share (T.polys v x.ε) ((𝒜.mulBy v x.v 0 0).preimage Δ) + 2 * (x.ε * δ)) := by
  have q := x.pos; have w₀ := q.trans thin.1
  obtain ⟨s, s₁, s₂⟩ := exists_rat_btwn (sub_lt_self (v - ∫ θ, ψ θ) w₀)
  have s₀ : (0 : ℝ) ≤ s := by linarith
  have sv : (s : ℝ) ≤ v := by linarith [show 0 ≤ ∫ θ, ψ θ from integral_nonneg p]
  have l : (v : ℝ) ≤ x.v := mod_cast deep.2
  have a := (rk_le_shift (mod_cast s₀) sv l).trans <| h.rk_le_of_order x (c.const_add s) (fun θ => add_nonneg s₀ (p θ)) thin deep link small (i.image 0 s)
    (fun θ => by linarith [b θ]) (by rw [integral_add integrable integrable]; simp; linarith) <| le_trans (mean.mono fun θ =>
      le_trans (excess_mono₃ le_rfl (by grw [Lin.Map.image_sup, T.isIdeal _ θ 0 s, mulBy_zeros 𝒜 (mod_cast s₀) (by linarith [p θ]), add_assoc]))
        (Lin.Map.excess_image_le₄ ..)) o
  have r := (excess_mono₃ (le_top (a := 𝒜.polys x.v v)) le_rfl).trans cost
  rw [excess_eq_rank_sub_rank_inf₂, 𝒜.rk_polys v.cast_nonneg l, inf_comm] at r
  have := ge_of_tendsto' (tendsto_share (T.fn_polys q v) ((𝒜.mulBy v x.v 0 0).preimage Δ)) fun _ => exc_nonneg ..
  have := h.error
  exact (mul_le_mul_of_nonneg_left (by linarith) q.le).trans <| (h.rk_sub_le x i (by linarith) deep.2 (c := v - s) (by simp [s₀, sv])).trans <|
    mul_le_mul_of_nonneg_right (by linarith) (by positivity)

end Label

variable {O : ∀ {K : Lin} [Tensor K] [ValuedField K] (V : Place 𝓛.toFunctions K), Origin V} (a : Aligned H @O)
  (j : ∀ {K : Lin} [Tensor K] [ValuedField K] (V : Place 𝓛.toFunctions K), V.Jensen H)
include a j

theorem Aligned.exists_near (c : Continuous ψ) (p : ∀ θ, 0 ≤ ψ θ) (l : ∫ θ, ψ θ < v) (q : 0 < η) :
    ∀ᶠ d in atTop, ∀ᶠ δ in 𝓝 0, ∀ S (T : Sys 𝓛), Label S d δ T → ∀ᶠ ε : ℚ in 𝓝[>] 0, ∃ Y, ∀ {K : Lin} [Tensor K] [ValuedField K] (V : Place 𝓛.toFunctions K),
      ε * (1 - 3 * η) ≤ d * share (T.polys v ε) Y ∧ d * ∫ θ, (O V).short (T.polys v ε) Y (ψ θ) θ ≤ ε * η := by
  have v₀ := (show 0 ≤ ∫ θ, ψ θ from integral_nonneg p).trans_lt l
  obtain ⟨w, w₀, w₁, w₂⟩ : ∃ w > 0, (∫ θ, ψ θ) + w < v ∧ (v - (∫ θ, ψ θ) + w) * (1 - η) < v - (∫ θ, ψ θ) - 7 * w := Eventually.exists_gt <|
    (ContinuousAt.eventually_lt (by fun_prop) (by fun_prop) (by simpa)).and (ContinuousAt.eventually_lt (by fun_prop) (by fun_prop) (by nlinarith))
  obtain ⟨m, b⟩ := (isCompact_range ((c.add_const (3 * w)).add_const (v : ℝ))).bddAbove
  replace b (θ) : ψ θ + 3 * w + v ≤ m := b ⟨θ, rfl⟩
  filter_upwards [exists_ideal 𝓛 (c.add_const (3 * w)) (fun θ => by linarith [p θ]) w₀] with d ideal
  obtain ⟨e, e₀, e₁, e₂, e₃⟩ : ∃ e > 0, e < η ∧ 2 * v * (5 * d / w + 2) * e < w ∧ d * (e + e) < η := Eventually.exists_gt <| (eventually_lt_nhds q).and <|
    (ContinuousAt.eventually_lt (by fun_prop) (by fun_prop) (by simpa)).and (ContinuousAt.eventually_lt (by fun_prop) (by fun_prop) (by simpa))
  filter_upwards [ideal e e₀, eventually_le_nhds e₀] with δ ideal small S T h
  obtain ⟨n, ⟨Δ, i, cost, o⟩, link, deep⟩ := ((ideal S T h).and ((eventually_atTop_of_eventually_stage (a T m (by linarith [b 0, p 0]) e e₀)).and
    ((tendsto_natCast_atTop_atTop.eventually_ge_atTop m).and (eventually_ge_atTop v)))).exists
  have t := tendsto_cast.mono_right nhdsWithin_le_nhds
  filter_upwards [link, t.eventually_lt_const w₀, t.eventually_le_const e₀, t.eventually_lt_const (half_pos v₀)] with ε ⟨ε₀, half, link⟩ t₁ t₂ t₃
  refine ⟨(𝒜.mulBy v n 0 0).preimage Δ, fun {K} _ _ V => ?_⟩
  let x : Stage H := ⟨⟨K, V, j V, O V⟩, n, ε, ε₀, half⟩
  replace link : x.miss m T T 0 ≤ e := link _ rfl
  have h₁ := h.le_share x c p ⟨t₁, t₂, (lt_div_iff₀' two_pos).1 t₃, small⟩ deep link e₂.le i b w₁.le
    (cost.trans (by rw [integral_add integrable integrable]; simp; linarith)) o
  have h₂ := (x.integral_short_le T (χ := (ψ · + 3 * w)) i c p (fun θ => ⟨by dsimp [x]; linarith, by linarith [b θ]⟩) deep.1 deep.2).trans
    (mul_le_mul_of_nonneg_left (add_le_add link o) ε₀.le)
  dsimp only [x] at h₁ h₂
  refine ⟨?_, by grw [h₂, mul_left_comm, e₃]⟩
  have := le_of_mul_le_mul_left ((mul_left_comm ..).trans_le ((mul_le_mul_of_nonneg_left w₂.le ε₀.le).trans h₁)) (by linarith)
  linarith [mul_le_mul_of_nonneg_left (small.trans e₁.le) ε₀.le]

theorem Aligned.units [LabelClaim] [Complete F] [IsRich F] {α : Type} [Finite α] (ψ : α → C(Angle, ℝ)) (v₀ : 0 < v) (q : 0 < η) (p : ∀ i θ, 0 ≤ ψ i θ)
    (l : ∀ i, ∫ θ, ψ i θ < v) : ∃ E : Generators H α v, ∀ {K : Lin} [Tensor K] [ValuedField K] (V : Place 𝓛.toFunctions K), E.HasOrders (O V) ψ η := by
  obtain ⟨m, m₀, b⟩ := ((eventually_ge_atTop 0).and (eventually_all.2 fun i => eventually_ge_atTop ‖ψ i‖)).exists
  obtain ⟨κ, k₀, k⟩ := exists_pos_mul_lt q (1 + 11 * m)
  obtain ⟨d, near, d₃⟩ := ((eventually_all.2 fun i => a.exists_near j (ψ i).continuous (p i) (l i) k₀).and (eventually_ge_atTop 3)).exists
  have d₀ : (0 : ℝ) < d := by positivity
  obtain ⟨δ, δ₀, near, δ₁, δ₂⟩ := ((eventually_all.2 near).and ((eventually_le_nhds one_pos).and (eventually_le_nhds (div_pos k₀ d₀)))).exists_gt
  obtain ⟨T, size, h, o, o'⟩ := JetValueComparison.exists_label 𝓛 (show 0 < d by omega) δ₀ Set.countable_empty
  obtain ⟨ε, near, ε₀, ε₁⟩ := ((eventually_all.2 fun i => near i _ T ⟨h, d₃, δ₀, size, o, o'⟩).and (tendsto_cast (Ioc_mem_nhdsGT one_half_pos))).exists
  dsimp only at ε₀ ε₁
  generalize (ε : ℝ) = ε at *
  have v₁ : (1 : ℝ) ≤ v := mod_cast v₀
  have εv : ε ≤ v := by linarith
  have εδ := mul_le_of_le_one_right ε₀.le δ₁
  have f := T.fn_polys ε₀ v
  let A (z) := T.polys v ε z ⊓ 𝒜.polys v (v - ε * δ)
  have g : 𝓛.Fn A := f.inf (.const _)
  have ex (z) : exc (T.polys v ε z) (A z) = ε * δ := by
    rw [excess_eq_rank_sub_rank_inf₂, inf_left_idem, ← excess_eq_rank_sub_rank_inf₂, exc, top_unique ((𝒜.isCompl_zeros ε₀.le εv).sup_eq_top.ge.trans (sup_le_sup (show _ ≤ T.polys v ε z from le_sup_left)
      (𝒜.polys_mono (by linarith)))), 𝒜.rk_polys (by linarith) (sub_le_self _ (by positivity))]; simp
  have tA : target A = ε * corank T.fn + ε * δ := by
    have := tendsto_nhds_unique (f.tendsto.sub g.tendsto) (tendsto_const_nhds.congr fun z => (ex z).symm.trans (excess_of_ge₂ inf_le_left))
    rw [← T.target_polys ε₀ εv, ← this]; unfold target; ring
  have r : ε ≤ d * target A ∧ d * target A ≤ ε * (1 + 2 * κ) := by
    have r := abs_le.1 h.corank_near
    rw [tA]; field_simp at r δ₂ ⊢; constructor <;> linarith
  choose Y near using near
  choose C small gen using fun i => exists_generating ((Functions.Fn.const (Y i)).sup g)
  refine ⟨⟨Fin v, A, fun i => C i ⊔ Y i, g, pos_of_mul_pos_right (ε₀.trans_le r.1) d₀.le, (H.inf f (.const _)).trans ?_, by simpa only [sup_assoc]⟩, fun V i => ?_⟩
  · grw [T.ht_polys ε₀ εv, H.const, tA, size]; nlinarith only [mul_pos ε₀ δ₀, v₁]
  obtain ⟨s, near⟩ := near i V
  have c {A : Pt → F.Sub (Fin v)} (f : 𝓛.Fn A) (Y) := integrable (continuous_short_along (O V) f (ψ i).continuous (p i) Y)
  have h₁ := integral_mono (c g (C i ⊔ Y i)) ((c f (Y i)).add (integrable_const (m * (ε * δ + rk (C i))))) fun θ => by
    have := p i θ; have := rk_nonneg (C i)
    dsimp only [Pi.add_apply]
    grw [short_le_short_add_excess (Y := Y i) _ (p i θ), short_le_add _ (p i θ) (.of_forall fun z => (ex z).le), excess_sup_le₂, excess_self₃, excess_le_rk₂, add_zero, add_assoc, ← mul_add]
    gcongr; exact ((ψ i).apply_le_norm θ).trans (b i)
  have h₂ := le_of_tendsto_of_tendsto' (tendsto_share f (Y i)) (tendsto_share g _) fun _ => excess_mono₃ le_rfl inf_le_left
  have h₃ : rk (C i) ≤ 2 * (target A - share (T.polys v ε) (Y i)) := by grw [small, h₂]; unfold target share; linarith
  rw [Pi.add_def, integral_add (c f _) (integrable_const _), integral_const, probReal_univ, one_smul] at h₁
  refine le_of_mul_le_mul_left ?_ d₀
  dsimp only; grw [h₁, h₃]
  rw [le_div_iff₀' d₀] at δ₂
  have : d * (ε * δ + 2 * (target A - share (T.polys v ε) (Y i))) ≤ 11 * (ε * κ) := by linarith [mul_le_mul_of_nonneg_left δ₂ ε₀.le]
  linarith [mul_le_mul_of_nonneg_left this m₀, mul_le_mul_of_nonneg_left k.le ε₀.le, mul_le_mul_of_nonneg_left r.1 q.le]

end RankTwoForms.Leaf.JetValueComparison
