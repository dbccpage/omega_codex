import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.Base.UnitsOnBand.DiagonalTranslates
noncomputable section
namespace FormsAsCovers.Summit.Prime
open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Rules Lin.Sub Filter Topology MeasureTheory Sheaf Places Graphs Period.Pieces
variable {L L' Ω : Lin} [World L] [Sheaves L] [Places L] [World L'] [Sheaves L'] [Places L'] [Tensor Ω] [Complete Ω] {Y Z : GaussianFoundations.Flow} {e : GaussianFoundations.Curve L Y} {c : GaussianFoundations.Curve L' Z}
  [RegularDivisors L] [MovingDivisors e] [Graphs e] [PurePlaces e] [GraphHeights e] [GraphBoxes e] [RegularDivisors L'] [MovingDivisors c] [Graphs c] [PurePlaces c]
  [GraphHeights c] [GraphBoxes c]
  {θ φ ψ : Y → ℝ} {ξ χ : Z → ℝ} {s ε : ℝ} {A P : L'.Sub Unit}

theorem excess_inf_sup_add_rk {U V : Ω.Sub Unit} (l : V ≤ U) (X Y : Ω.Sub Unit) : exc (X ⊓ U) (Y ⊔ V) + rk (Y ⊓ U) + rk V = rk (X ⊓ U ⊔ Y ⊓ U ⊔ V) + rk (Y ⊓ V) := by
  have := rk_sup_add_inf (Y ⊓ U) V
  rw [inf_assoc, inf_of_le_right l] at this
  rw [excess_eq_rank_sub_rank_inf₂, inf_assoc, ← inf_sup_assoc_of_le _ l, inf_comm U, ← inf_of_le_right (sup_le (inf_le_right (a := Y)) l), ← inf_assoc, ← excess_eq_rank_sub_rank_inf₂, exc, sup_assoc]; linarith

section
variable (b : Band c) (x : Good b.toFrame A) (o : Off b.toFrame P)
include x o

theorem mul_exc_le_of_reach_le (p : IsProfile ξ) (q : IsProfile χ) (l : ξ ≤ χ) (k : χ ≤ b.ψ) (h : ∀ σ, 0 < (χ - ξ) σ → reach c A (c.tr σ⁻¹ P) ((χ - ξ) σ) ≤ ε) :
    b.k * exc (P ⊓ b.K ξ) (b.jets A ⊔ b.K χ) ≤ ε * (mass χ - mass ξ) := by
  have a := excess_jets_le b x o p q l k (c.excMod_graph_le x.1.1 o.1 (q.sub p l) (ε := ε + rk A - rk P) fun σ z => by
    have := h σ z; rw [reach, (c.tr _).rk_eq o.1] at this; linarith)
  have u := excess_inf_sup_add_rk (b.K_anti p q l) P (b.jets A); have v := excess_inf_sup_add_rk (b.K_anti p q l) (b.jets A) P
  have j := b.rk_jets_inf x.1 p (l.trans k); have j' := b.rk_jets_inf x.1 q k; have i (φ) := rk_meet_pow (b.indep_K o.2 φ)
  simp only [pow_unit] at a j j' i; rw [← mass, mass_sub q p] at a; rw [sup_comm (_ ⊓ _) (_ ⊓ _), i, i] at v
  linear_combination a + b.k * (u - v - j + j') + (rk P - rk A) * (b.rk_K p (l.trans k) - b.rk_K q k)

theorem one_sub_rk_mul_le_exc (p : IsProfile ξ) (l : ξ ≤ b.ψ) (h : ∀ σ, ξ σ < b.ψ σ → 1 - rk A ≤ reach c A (c.tr σ⁻¹ P) (ξ σ)) : (1 - rk A) * (b.k - mass ξ) ≤ b.k * exc P (b.jets A) := by
  have k (n) := c.σ.const_Γ n (sheaf A)
  obtain ⟨y, fine, d, d', drift⟩ := ((Curve.fine (c := c)).and <| (eventually_countable_forall.2 fun n => c.eventually_dom (c.alg_of_const (k n))).and <|
    (c.eventually_dom o.1).and (eventually_reach' x.1.1 x.2 o.1)).exists
  have r := fine.regular b.profile; have r' := fine.regular p; have bdl := c.C.bundle_of_constant (y.const P)
  have low := integral_mono ((r.integrable.mul_const (1 - rk P)).sub (r'.integrable.mul_const (1 - rk A))) (integrable_excessUpToDepth A (y P) r.integrable) fun v => ?_
  · rw [integral_sub' (r.integrable.mul_const _) (r'.integrable.mul_const _), integral_mul_const, integral_mul_const, fine.integral_graph p.2.1,
      fine.integral_graph b.profile.2.1, ← mass, ← mass, b.mass_eq] at low
    refine sub_nonpos.1 (ge_of_tendsto' ((tendsto_h1 (isSubbundlePair_bot x.2)).comp tendsto_natCast_atTop_atTop) fun n => ?_)
    have up := low.trans (excMod_le_exc_sections_add_h1 c.σ (Good.dom x) x.2 (y.const _) (y.on (On.mono o.2 b.sub_σ)) r (b.k + n)); have v := fine.dom_K b.profile (b.k + n)
    have m := Class.sup _ (Class.left (κ := Unit) _ v) (Class.right _ d')
    rw [fine.integral_graph b.profile.2.1, ← mass, b.mass_eq, Nat.cast_add, add_sub_cancel_left, ← fine.apply_K b.profile, ← y.emb.map_left v, ← y.emb.map_right d',
      ← y.emb.map_sup (Class.left _ v) (Class.right _ d'), ← y.map_const (k _), y.emb.exc_apply_apply (d _) m, exc] at up
    have off := Class.sup _ (Class.left (κ := Unit) _ (b.off (c.on_K (b.k + n) b.ψ))) (Class.right _ (On.mono o.2 b.sub_S))
    have off' := Class.sup _ (Good.off x (b.k + n)) (Class.left (κ := Unit) _ (b.off (c.on_K (b.k + n) b.ψ)))
    have a₁ := rk_down_of_le _ b.profile b.mass_eq off' le_sup_right; have a₂ := rk_down_of_le _ b.profile b.mass_eq (Class.inf _ off' off) (le_inf le_sup_right le_sup_left)
    rw [down_inf, down_sup _ b.profile b.mass_eq b.profile le_rfl o.2] at a₂
    have a₃ := excess_mono₃ ((remainders_mono b.toFrame).ge_of_tendsto (tendsto_remainders (ψ := b.ψ) (X := A) _) n) (le_sup_left (a := P) (b := (b.K b.ψ).pow Unit))
    rw [← b.jets_eq x, excess_swap₂ P, b.jets.rk_eq (b.closure_good x.1), excess_eq_rank_sub_rank_inf₂, rems] at a₃
    have a₄ := rk_sup_add_inf (c.σ.Γ (b.k + n) (sheaf A) ⊔ (c.K _ b.ψ).left Unit) ((c.K _ b.ψ).left Unit ⊔ P.right _)
    rw [sup_assoc, sup_left_idem] at a₄
    dsimp only [Function.comp]; linear_combination up - a₁ + a₂ + (b.k : ℝ) * a₃ + a₄
  have z := y.unit_nonneg v
  have lo := mul_nonneg z (p.1 (y.offset v)); have hi := mul_le_mul_of_nonneg_left (l (y.offset v)) z
  have swap (a) : excessAtDepth A (y P) v a = excessAtDepth (y P) A v a + rk A - rk P := by rw [excAt_eq x.2 bdl, excAt_eq bdl x.2, sup_comm, y.emb.rk_eq d']; ring
  have step {s t} (p : 0 ≤ s) (l : s ≤ t) : (t - s) * excessAtDepth A (y P) v s ≤ excessUpToDepth A (y P) v t - excessUpToDepth A (y P) v s := by
    simpa [Crossings.excTo_sub _ _ _ p l] using
      intervalIntegral.integral_mono_on (μ := volume) l intervalIntegrable_const (monotone_excAt A (y P) v).intervalIntegrable fun _ m => monotone_excAt A (y P) v m.1
  have a := step le_rfl lo; have a' := step lo hi
  rw [swap] at a a'; rw [show excessUpToDepth A (y P) v 0 = 0 by simp [excessUpToDepth]] at a
  have : (y.unit v * b.ψ (y.offset v) - y.unit v * ξ (y.offset v)) * (1 - rk A - excessAtDepth (y P) A v (y.unit v * ξ (y.offset v))) ≤ 0 := by
    obtain e | lt := hi.eq_or_lt
    · simp [e]
    exact mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.2 hi) (sub_nonpos.2 ((h _ (lt_of_mul_lt_mul_left lt z)).trans_eq (drift v (z.lt_of_ne fun e => by simp [← e] at lt) _)))
  simp only [Pi.sub_apply, Curve.Point.graph]; nlinarith [excAt_nonneg (y P) A v 0]
end

theorem Rules.Within.eventually_le (w : Within θ φ) (h : Nice φ) : ∀ᶠ u in 𝓝 1, ∀ x, θ x ≤ φ (x * u) :=
  (w.profile.3.eventually_forall_of_forall_eventually (P := fun u x => θ x < φ (x * u)) fun x m => ContinuousAt.eventually_lt (by have := w.continuous; fun_prop)
    (by have := h.2; fun_prop) (by simpa using w.3 x m)).mono fun _ k x => (em _).elim (k x · |>.le) fun n => (image_eq_zero_of_notMem_tsupport n).trans_le (h.1.1 _)

namespace CurveEmbeddingData
variable {k : FactorDiagonalFamily e} (g : CurveEmbeddingData k c) (b : BandWithDisjointSites c)
local notation "𝔸" => funs c

theorem uniform_deep (m : s ∈ g.scales) (w : Within θ φ) (h : Nice φ) : ∀ᶠ i in atTop, ∀ ε > 0, ∀ᶠ n in atTop, ∀ σ ∈ tsupport θ, g.low (Y.shift σ⁻¹ φ) (s * θ σ) i n ≤ ε := by
  refine w.profile.3.isCompact.induction_on (by simp) (fun _ _ l k => k.mono fun _ k ε p => (k ε p).mono fun _ k σ m => k σ (l m))
    (fun _ _ a b => (a.and b).mono fun _ k ε p => ((k.1 ε p).and (k.2 ε p)).mono fun _ k σ => Or.rec (k.1 σ) (k.2 σ)) fun σ mem => ?_
  have lt := w.3 σ mem; have v := (h.shift σ⁻¹).within (half_pos (sub_pos.2 lt))
  obtain ⟨a, lo, hi⟩ := exists_between (mul_lt_mul_of_pos_left (show θ σ < max (Y.shift σ⁻¹ φ 1 - (φ σ - θ σ) / 2) 0 from lt_max_of_lt_left (by simp [Flow.shift]; linarith)) m.1)
  refine ⟨_, nhdsWithin_le_nhds ((((continuous_mul_const σ⁻¹).tendsto' σ 1 (by simp)).eventually (Rules.Within.eventually_le v (h.shift _))).and
    (((w.continuous.tendsto σ).const_mul s).eventually_le_const lo)), Eventually.mono (m.2 _ ⟨v.profile, v.continuous⟩ a ((mul_nonneg m.1.le (w.profile.1 σ)).trans lo.le) hi)
    fun i t ε p => (t.eventually_le_const p).mono fun n l τ k => (g.low_le v.profile (h.shift _).1 (fun x => by simpa [Flow.shift, mul_assoc] using k.1 x) k.2).trans l⟩

theorem uniform_shallow (bdd : BddAbove g.scales) (h : Nice φ) (pos : 0 < mass φ) (z : 0 < ε) {C} (compact : IsCompact C) :
    ∀ᶠ i in atTop, ∀ᶠ n in atTop, ∀ σ ∈ C, 1 - rk (g.K n (k.α i)) ≤ reach c (g.K n (k.α i)) (g.K n (Y.shift σ⁻¹ φ)) (g.scale * φ σ + ε) := by
  refine compact.induction_on (by simp) (fun _ _ l k => k.mono fun _ k => k.mono fun _ k σ m => k σ (l m))
    (fun _ _ a b => (a.and b).mono fun _ k => (k.1.and k.2).mono fun _ k σ => Or.rec (k.1 σ) (k.2 σ)) fun σ _ => ?_
  obtain ⟨η, p, small⟩ := exists_pos_mul_lt z g.scale
  obtain ⟨ψ, y, w, near⟩ := h.exists_near p
  obtain ⟨a, lo, hi⟩ := exists_between (show g.scale * ψ σ < g.scale * φ σ + ε by nlinarith [near σ, (g.scale_mem bdd).1])
  refine ⟨_, nhdsWithin_le_nhds ((((continuous_inv.mul_const σ).tendsto' σ 1 (by simp)).eventually (Rules.Within.eventually_le w y)).and
    ((((h.2.tendsto σ).const_mul _).add_const ε).eventually_const_le hi)), (g.shallow (a := a) bdd (y.shift σ⁻¹) (by simpa using pos.trans_le (mass_mono h.1 y.1 (w.le y.isOpen)))
    (by simpa [Flow.shift])).mono fun i t => t.mono fun n l τ m => l.trans ?_⟩
  exact (reach_le (g.alg n (k.diagonal i).thin.1) (g.alg n (y.shift _).1) (g.alg n (h.shift _).1) m.2).trans_eq
    (add_eq_left.2 (excess_eq_zero₂.2 (g.anti (h.shift _).1 (y.shift _).1 fun x => by simpa [Flow.shift, mul_assoc] using m.1 (x * τ))))

def row (n : ℕ) (φ : Y → ℝ) : (𝔸).lin.Sub Unit := (𝔸).toLin (g.K n φ)

theorem incl_row (n) (p : IsProfile φ) : (𝔸).incl (g.row n φ) = g.K n φ := (𝔸).incl_toLin (g.alg n p)

theorem rk_row (n) (p : IsProfile φ) : rk (g.row n φ) = rk (g.K n φ) := by rw [← g.incl_row n p, Emb.rk_eq]

theorem good (i n) : Good b.toFrame ((𝔸).incl (TestsBoundedBy.move b.j (g.row n (k.α i)))) :=
  ⟨b.isOff _, by obtain ⟨h, e⟩ := TestsBoundedBy.exists_move_eq b.j (g.row n (k.α i)); simpa [e, g.incl_row n (k.diagonal i).thin.1] using g.auxProperty_equation (k.diagonal i).fin⟩

theorem reach_move (p : IsProfile φ) (i n σ a) : reach c ((𝔸).incl (TestsBoundedBy.move b.j (g.row n (k.α i)))) (c.tr σ⁻¹ ((𝔸).incl (TestsBoundedBy.move b.j (g.row n φ)))) a =
    reach c (g.K n (k.α i)) (g.K n (Y.shift (g.q σ)⁻¹ φ)) a := by
  obtain ⟨h, e⟩ := exists_perm_on b.j (k.F n).countable
  have move {φ} (p : IsProfile φ) : TestsBoundedBy.move b.j (g.K n φ) = perm h (g.K n φ) := TestsBoundedBy.move_eq (g.emb.on (g.mem_K n p) ((k.F n).on_K φ)) e
  have d := k.diagonal i
  rw [map_move, map_move, g.incl_row n p, g.incl_row n d.thin.1, move p, move d.thin.1, c.tr_perm, K.eq_1 g n φ, g.tr n _ p, map_inv]
  exact reach_perm (g.alg n d.thin.1) (g.auxProperty_equation d.fin) (g.alg n (p.shift _)) ..

theorem eventually_into (m : s ∈ g.scales) (h : Nice φ) (pos : 0 < ε) : ∀ᶠ i in atTop, ∀ᶠ n in atTop, ∀ ⦃ξ χ⦄, IsProfile ξ → IsProfile χ → ξ ≤ χ → χ ≤ b.ψ → χ - ξ ≤ s • φ ∘ g.q →
    exc (TestsBoundedBy.move b.j (g.row n φ) ⊓ b.ideal ξ) (b.jet (g.row n (k.α i)) ⊔ b.ideal χ) ≤ ε * (1 - rk (g.row n (k.α i))) := by
  obtain ⟨η, z, small⟩ := exists_pos_mul_lt (mul_pos b.pos (half_pos pos)) s
  obtain ⟨θ, w, heavy, -⟩ := h.isOpen.exists_within z
  filter_upwards [g.uniform_deep m w h] with i deep
  have d := k.diagonal i
  filter_upwards [deep _ (mul_pos (half_pos pos) d.mass_pos), tendsto_natCast_atTop_atTop.eventually_ge_atTop (mass (k.α i))] with n deep wide ξ χ p q l top le
  have r := g.rk_K (n := n) d.thin.1; have x := g.good b i n; have t := ((Nice.lift g.q ⟨w.profile, w.continuous⟩).smul m.1.le).1; have u := q.inf (p.add t)
  rw [min_eq_left (by linarith), ← g.rk_row n d.thin.1] at r
  have a := mul_exc_le_of_reach_le b.toBand x (b.isOff (g.row n φ)) (ε := ε / 2 * (1 - rk (g.row n (k.α i)))) p u (le_inf l (le_add_of_nonneg_right t.1)) (inf_le_left.trans top) fun σ z => by
    have le : (χ ⊓ (ξ + s • θ ∘ g.q) - ξ) σ ≤ s * θ (g.q σ) := sub_le_iff_le_add'.2 inf_le_right
    have := (g.low_le (h.shift _).1 (h.shift _).1 le_rfl le).trans (deep _ (subset_tsupport _ (right_ne_zero_of_mul (z.trans_le le).ne')))
    rw [g.reach_move b h.1]; exact le_of_mul_le_mul_left (this.trans_eq (by rw [← r]; ring)) n.cast_add_one_pos
  have v := excess_inf_sup_add_rk (b.K_anti u q inf_le_left) ⊤ (b.jets ((𝔸).incl (TestsBoundedBy.move b.j (g.row n (k.α i)))))
  have j := b.rk_jets_inf x.1 u (inf_le_left.trans top); have j' := b.rk_jets_inf x.1 q top
  rw [pow_unit, Emb.rk_eq, Emb.rk_eq] at j j'; rw [top_inf_eq, sup_of_le_left (inf_le_right (b := b.K (χ ⊓ _))), sup_of_le_left (b.K_anti u q inf_le_left), j, j'] at v
  have f := ((h.lift g.q).smul m.1.le).1
  have loss := mass_mono (q.add t) (u.add f) fun σ => by
    have := le σ; have := mul_le_mul_of_nonneg_left (w.le h.isOpen (g.q σ)) m.1.le
    simp only [Pi.add_apply, Pi.sub_apply, Pi.inf_apply, Pi.smul_apply, smul_eq_mul, Function.comp] at *; grind
  rw [mass_add q t, mass_add u f, mass_smul, mass_smul, show mass (θ ∘ g.q) = _ from integral_lift g.q w.continuous, show mass (φ ∘ g.q) = _ from integral_lift g.q h.2] at loss
  have r0 : 0 ≤ 1 - rk (g.row n (k.α i)) := sub_nonneg.2 (by simpa using rk_le_card (g.row n (k.α i))); have s0 := m.1
  rw [← (𝔸).incl.excess_hom_eq]; simp only [Hom.map_inf, Hom.map_sup, b.incl_jet, b.incl_ideal]
  grw [excess_triangle₄ _ (b.jets ((𝔸).incl (TestsBoundedBy.move b.j (g.row n (k.α i)))) ⊔ b.K (χ ⊓ (ξ + s • θ ∘ g.q))), excess_sup_le₂, excess_eq_zero₂.2 le_sup_left]
  exact le_of_mul_le_mul_left (by linear_combination a + b.k * v + (1 - rk (g.row n (k.α i))) * (b.rk_K u (inf_le_left.trans top) - b.rk_K q top + loss + s * heavy.le + small.le +
    ε / 2 * (mass_mono u b.profile (inf_le_left.trans top) + mass_nonneg p + b.mass_eq))) b.pos

theorem eventually_onto (bdd : BddAbove g.scales) (h : Nice φ) (heavy : 0 < mass φ) (pos : 0 < ε) : ∀ᶠ i in atTop, ∀ᶠ n in atTop,
    (1 - rk (g.row n (k.α i))) * (b.k - g.scale * mass φ - ε) ≤ b.k * exc (TestsBoundedBy.move b.j (g.row n φ)) (b.jet (g.row n (k.α i))) := by
  obtain ⟨f, one, -, s, l⟩ := exists_continuous_one_zero_of_isCompact b.profile.3 isClosed_empty (Set.disjoint_empty _)
  obtain ⟨η, z, small⟩ := exists_pos_mul_lt pos (mass f)
  have q := IsProfile.smul ⟨(l · |>.1), f.continuous.integrable_of_hasCompactSupport s, s⟩ z.le; have t := ((h.lift g.q).smul (g.scale_mem bdd).1.le).1
  have p := (t.add q).inf b.profile
  refine (g.uniform_shallow bdd h heavy z (b.profile.3.image (map_continuous g.q))).mono fun i k' => k'.mono fun n low => ?_
  have := one_sub_rk_mul_le_exc b.toBand (g.good b i n) (b.isOff (g.row n φ)) p inf_le_right fun σ lt => by
    have m := subset_tsupport _ ((p.1 σ).trans_lt lt).ne'
    rw [g.reach_move b h.1, Emb.rk_eq, Emb.rk_eq, g.rk_row n (k.diagonal i).thin.1, Pi.inf_apply, inf_of_le_left (inf_lt_right.1 lt |> le_of_not_ge)]
    simpa [one m] using low _ ⟨σ, m, rfl⟩
  rw [Emb.rk_eq, Emb.rk_eq, ← b.incl_jet, Emb.excess_hom_eq] at this
  refine (mul_le_mul_of_nonneg_left ?_ (sub_nonneg.2 (by simpa using rk_le_card (g.row n (k.α i))))).trans this
  grw [mass_mono p (t.add q) inf_le_left, mass_add t q, mass_smul, mass_smul, show mass (φ ∘ g.q) = _ from integral_lift g.q h.2]; linarith

end CurveEmbeddingData
end FormsAsCovers.Summit.Prime
