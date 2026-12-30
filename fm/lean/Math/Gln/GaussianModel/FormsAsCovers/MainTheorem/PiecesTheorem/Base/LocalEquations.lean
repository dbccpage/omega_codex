import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.Base.BoxLayers
import Gln.GaussianModel.FormsAsCovers.Bounds.Base.LocalRing
noncomputable section
namespace FormsAsCovers.Summit.Prime
open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Rules GaussianFoundations.Laurent Lin.Sub Filter Topology MeasureTheory Legs Period.Pieces FormsAsCovers.Tuples
open Grand.Volume (Exact)
open scoped Grand.Volume
open FormsAsCovers.Bound.Base (Has value integers has_value)
variable {L Ω : Lin} [World L] [Sheaves L] [Places L] {Z : GaussianFoundations.Flow} {c : GaussianFoundations.Curve L Z} {θ ψ φ χ : Z → ℝ} {ε : ℝ} {x : Op Ω}
  [RegularDivisors L] [MovingDivisors c] [Graphs c] [PurePlaces c] [GraphHeights c] [GraphBoxes c] [Tensor Ω] [Complete Ω] (D : Doubled Ω c)
local notation "𝔸" => funs c

theorem BandWithDisjointSites.rk_meet_le (b : BandWithDisjointSites c) {Y : (𝔸).lin.Sub Unit} (bdl : Bdl ((𝔸).incl Y)) {ι : Type} [Finite ι] {C} (m : D.plane.B C) :
    rk ((b.place D).meet (Y.pow ι) C) ≤ rk ((D.leg true Y).pow ι ⊓ C) + Nat.card ι * (ht ((𝔸).incl Y) / b.k) := le_of_forall_pos_le_add fun γ pos => by
  obtain ⟨ε, e, small⟩ := exists_pos_mul_lt pos (Nat.card ι)
  obtain ⟨g, eq⟩ := TestsBoundedBy.exists_move_eq b.j Y
  obtain ⟨δ, d, val⟩ := b.factor.values (b.isOff Y).1 (b.isOff Y).2 _ (div_pos e b.pos)
  obtain ⟨α, ⟨n, w⟩, diag, thin⟩ := ((c.square.frequently_thin b.pos).and_eventually ((eventually_diagonal b.factor).and (c.square.eventually_diagonal d))).exists
  obtain ⟨P, rfl, t, k⟩ := diag n w
  obtain ⟨N, h⟩ := (𝔸).exists_incl (c.alg_of_const (b.factor.const_Γ ((𝔸).incl (TestsBoundedBy.move b.j Y))))
  have n : scalars c N := (congrArg (c.C ·) h).mpr (b.factor.const_Γ _)
  have off (X : Ω.Sub ι) : On P.Tᶜ (TestsBoundedBy.move b.j X) := let ⟨_, _, o⟩ := exists_on X; t ▸ On.mono (on_move b.j o) ((Set.image_subset_range ..).trans b.off)
  have i (X) := (On.indep_compl ((D.leg true).on P.on) (off X)).symm
  have fair := D.plane.rk_le_rk_add_mul_excess (N := (D.leg true N).pow ι ⊓ TestsBoundedBy.move b.j C) (Class.inf _ (Class.pow _ (D.plane.mem n)) (by obtain ⟨g, e⟩ := TestsBoundedBy.exists_move_eq b.j C; simpa [e] using m))
    (off ((D.leg true Y).pow ι ⊓ C))
  grw [Emb.rk_eq, Hom.map_inf, ← inf_join_pow (i _) (i _), excess_inf_inf, excess_eq_zero₂.2 le_sup_left, Lax.map_pow, ← pow_sup, excess_pow, ← map_move, ← Hom.map_sup, Emb.excess_hom_eq, ← (𝔸).incl.excess_hom_eq,
    Hom.map_sup, h, k, sup_comm, val α thin.thin, add_zero, mul_left_comm, mul_left_comm (P.n : ℝ), w, div_mul_cancel₀ _ b.pos.ne'] at fair
  have big := le_h0_bot (X := (𝔸).incl (TestsBoundedBy.move b.j Y)) (by simpa [eq]) le_rfl b.factor.width
  rw [← b.factor.rk_Γ _ ⟨c.reg_of_alg (b.isOff Y).1, (b.isOff Y).2⟩, ← h, show b.factor.width = b.k from rfl] at big
  simp [eq, ht_perm g bdl] at big
  have sub : D.leg true N ≤ D.leg false (b.jet Y) := (D.const n).2 ▸ (D.leg false).mono ((𝔸).incl.le_iff.1 (by rw [h, b.incl_jet]; exact Γ_le_jets _ (b.isOff Y)))
  replace sub := Lin.Sub.pow_mono (κ := ι) sub
  have a := excess_inf_right_le ((D.leg false (b.jet Y)).pow ι) ((D.leg true N).pow ι) (TestsBoundedBy.move b.j C)
  simp only [excess_of_ge₂ sub, excess_of_ge₂ (inf_le_inf_right _ sub), rk_pow, Emb.rk_eq] at a
  rw [Place.meet, Lax.map_pow]; change rk ((D.leg false (b.jet Y)).pow ι ⊓ TestsBoundedBy.move b.j C) ≤ _
  linear_combination a + fair + small.le + (Nat.card ι : ℝ) * (le_div_iff₀ b.pos).2 (show (rk Y - rk N) * b.k ≤ ht ((𝔸).incl Y) by linarith)

theorem exists_distant (p : IsProfile ψ) (q : IsProfile φ) : ∃ u, ∀ σ, ψ σ = 0 ∨ Z.shift u φ σ = 0 := by
  obtain ⟨⟨a, x⟩, b, y⟩ := And.intro (p.3.isCompact.bddAbove_image Z.continuous_pos.continuousOn) (q.3.isCompact.bddBelow_image Z.continuous_pos.continuousOn)
  refine ⟨Z.real (a - b + 1), fun σ => ?_⟩
  by_contra! h
  have u := x ⟨_, subset_tsupport _ h.1, rfl⟩; have v := y ⟨_, subset_tsupport φ h.2, rfl⟩
  simp [GaussianFoundations.Flow.pos_real] at v; linarith

theorem meet_eq_bot (G : Factor c.square) {K z : (𝔸).lin.Sub Unit} {u} (p : IsProfile ψ) (q : IsProfile φ) (l : mass ψ + mass φ ≤ G.width) (k : (𝔸).incl K = G.K φ)
    (e : (𝔸).incl z = G.K ψ ⊓ G.T (mass ψ + mass φ)) (h : ∀ σ, ψ σ = 0 ∨ Z.shift u φ σ = 0) : translate c u K ⊓ z = ⊥ := (𝔸).incl.eq_iff.1 <| by
  rw [Hom.map_inf, incl_translate, k, e, show c.tr u _ = _ from G.tr_K q u, inf_left_comm, ← inf_assoc, ← K_add G p (q.shift u) h, Lax.map_bot]
  exact G.K_inf_T_eq_bot (p.add (q.shift u)) l (by rw [mass_add p (q.shift u), mass_shift])

omit [Complete Ω] in
theorem Legs.Place.Extends.has {A : Lin} [Tensor A] {E : Legs A Ω} {P : E.Place} {v} (h : P.Extends v) (e : Op A) (m : E.B x.graph) :
    Has v (e.map E.slow.toHom * x) (e.map P.slow.toHom * x.map P.fast.toHom) := .mul (by simpa [Has] using h.slow e.graph) (by simpa [Has] using h.fast m)

variable [Products Ω] [Exact D.k]

namespace BandWithDisjointSites
variable (b : BandWithDisjointSites c) (m : ∀ σ ∈ tsupport b.ψ, x ∈ integers (D.val σ))
include m

theorem integral_eq {ι : Type} [Finite ι] (f : Mat (Unit ⊕ Unit) ι) {g : Op Ω → ℝ} (h : ∀ y : Op Ω, rk (y.graph.map f) = g y) :
    ∫ σ, b.ψ σ * rk ((D.val σ x.graph).map f) = ∫ σ, b.ψ σ * g (value (D.val σ) x) :=
  congrArg _ (funext fun σ => mul_eq_mul_left_iff.2 (or_iff_not_imp_right.2 fun n => by rw [← h, ← has_value (m σ (subset_tsupport _ n))]))

theorem integral : x ∈ integers (b.val D) := by
  have := b.mul_integral_le_excess_layer D x.graph .fst le_rfl zero_le_one le_rfl
  rw [b.integral_eq D m _ (g := 1) fun y => by
    rw [top_unique (a := y.graph.map .fst) fun v _ => Lin.Sub.mem_map.2 ⟨Sum.elim v fun _ => y (v ()), mem_graph_iff.2 rfl, by simp⟩]; simp] at this
  simp [part, show ∫ σ, b.ψ σ = _ from b.mass_eq, b.pos] at this
  have zero : b.val D x.graph ⊓ Lin.Sub.comap .fst ⊥ = ⊥ := rk_eq_zero.1 (le_antisymm (by
    linarith [rk_exact .fst (b.val D x.graph), show rk (b.val D x.graph) = 1 by simp]) (rk_nonneg _))
  exact Bound.Base.mem_integers fun w m e => congrFun (Lin.Sub.mem_bot.1 (zero.le ⟨m, by simpa [funext_iff, Unique.forall_iff]⟩)) _

theorem keeps (p : IsProfile φ) (l : φ ≤ b.ψ) : Keeps (value (b.val D) x) (D.leg false (b.ideal φ)) := by
  have := b.le_layer D x.graph (1 : Mat (Unit ⊕ Unit) (Unit ⊕ Unit)) p b.profile l le_rfl
  rw [has_value (b.integral D m)] at this
  simp [part, show ∫ σ, b.ψ σ - φ σ = _ from mass_sub b.profile p] at this
  exact keeps_of_rk (le_antisymm (rk_graph_inf_le fun _ m _ => Lin.Sub.mem_pow.1 m _) (le_of_mul_le_mul_left (by linarith [b.rk_ideal D p l, b.mass_eq]) b.pos))
end BandWithDisjointSites

namespace Doubled

structure IsEqn (θ : Z → ℝ) (M : ℝ) (n : ℕ) (x : Op Ω) : Prop where
  mem (σ) : x ∈ integers (D.val σ)
  into (b : BandWithDisjointSites c) {φ χ} : IsProfile φ → IsProfile χ → φ ≤ χ → χ ≤ b.ψ → χ - φ ≤ θ → img (value (b.val D) x) (D.leg false (b.ideal φ)) ≤ D.leg false (b.ideal χ)
  onto (b : BandWithDisjointSites c) : 1 - M / b.k ≤ n * ‖value (b.val D) x‖

theorem eventually_isEqn (w : Within θ ψ) (o : IsOpenProfile ψ) (e : 0 < ε) {u} (flat : Z.exp u = 1) : ∀ᶠ β in c.square.thin, ∀ (G : Factor c.square) (n : ℕ)
    (y : Op (𝔸).lin) (a : Op Ω) z, mass ψ + mass β ≤ G.width → n * mass β = G.width → (𝔸).incl y.ker = G.K (Z.shift u β) → (𝔸).incl z = G.K ψ ⊓ G.T (mass ψ + mass β) →
      D.plane.B a.graph → a.range = D.leg false z → D.IsEqn (Z.pullback u θ) (mass ψ + ε) n (y.map (D.leg true).toHom * a) := by
  obtain ⟨δ, tri, d⟩ := ((eventually_triangle c w o).and self_mem_nhdsWithin).exists
  filter_upwards [c.square.eventually_diagonal d, c.square.eventually_diagonal e] with β thin diag G n y a z wide unit ker eq mem range
  have t := one_mul u ▸ thin.thin.shift u
  refine ⟨fun σ => ⟨_, (D.extends_val σ).has y mem⟩, fun b φ χ p q l k le => ?_, fun b => ?_⟩ <;> rw [((b.extends_val D).has y mem).value_eq]
  · obtain ⟨g, h⟩ := exists_perm_on b.j G.countable
    have sub : TestsBoundedBy.move b.j z ⊓ b.ideal φ ≤ b.jet y.ker ⊔ b.ideal χ := (𝔸).incl.le_iff.1 <| by
      simp only [Hom.map_inf, Hom.map_sup, b.incl_jet, b.incl_ideal, map_move, ker, eq, TestsBoundedBy.move_eq (G.on_K _) h]
      exact (inf_le_inf_right _ inf_le_left).trans (tri b.toBand (G.copy g) (Set.disjoint_left.2 fun _ ⟨s, m, e⟩ => b.off ⟨s, h s m ▸ e⟩) t p q l k le)
    have keeps : Keeps (y.map b.jet.toHom) (b.ideal χ) := keeps_of_rk <| by
      rw [← (𝔸).incl.rk_eq, ← (𝔸).incl.rk_eq (b.ideal χ), Hom.map_inf, Lax.map_pow, Op.graph_map, b.incl_jet, b.incl_ideal, b.rk_jets_inf (b.isOff _) q k]; simp
    have first : img (a.map (TestsBoundedBy.move b.j).toHom) (D.leg false (b.ideal φ)) ≤ D.leg false (TestsBoundedBy.move b.j z ⊓ b.ideal φ) := by
      rw [Hom.map_inf, map_move, ← range, ← Op.range_map]
      exact le_inf img_le_range (keeps_iff.2 fun _ => Op.apply_mem (Op.graph_map (TestsBoundedBy.move b.j).toHom a ▸ (b.indep D a.graph φ).symm))
    grw [img_mul, first, sub, show y.map (b.place D).slow.toHom = (y.map b.jet.toHom).map (D.leg false).toHom from Op.graph_inj.1 (by simp only [Op.graph_map]; rfl), img_map, img_sup]
    exact (D.leg false).mono (sup_le ((rk_eq_zero.1 (by rw [rk_img, Op.ker_map, excess_self₃])).trans_le bot_le) keeps)
  obtain ⟨V, v⟩ := (𝔸).exists_incl (c.alg_of_const (G.const_T (mass ψ + mass β)))
  obtain ⟨σ, far⟩ := exists_distant o.profile t.1
  have fin := diag.fin.shift u; have pos := diag.mass_pos
  have deep := b.rk_meet_le D (Y := y.ker ⊓ V) (by rw [Hom.map_inf, ker, v]; exact Class.inf _ (G.bundle_kernel_of_finite fin.1) (c.C.bundle_of_constant (G.const_T _))) (D.plane.fast_mem z)
  rw [pow_unit, pow_unit, Nat.card_unique, Nat.cast_one, one_mul] at deep
  have zero : rk (D.leg true (y.ker ⊓ V) ⊓ D.leg false z) ≤ 0 := ((D.plane.isNear_res σ).rk_le _ (D.plane.fast_mem z)).trans <| by
    change rk (D.leg false (translate c σ _) ⊓ D.leg false z) ≤ 0
    rw [← Hom.map_inf, Hom.map_inf _ _ V, inf_right_comm, meet_eq_bot G o.profile t.1 (by simpa) ker (by simpa) far]; simp
  have same : (b.place D).meet (y.ker ⊓ V) (D.leg false z) = TestsBoundedBy.move b.j (D.leg false z) ⊓ (b.place D).slow y.ker := by
    have k : scalars c V := (congrArg (c.C ·) v).mpr (G.const_T _)
    rw [Place.meet, Hom.map_inf, inf_assoc, ← (b.place D).const k, ← (D.const k).2,
      inf_of_le_right ((TestsBoundedBy.move b.j).mono ((D.leg false).mono ((𝔸).incl.le_iff.1 (eq.trans_le (inf_le_right.trans v.ge))))), inf_comm]
  have low : n * ht ((𝔸).incl (y.ker ⊓ V)) ≤ mass ψ + ε := by
    rw [Hom.map_inf, ker, v]
    obtain h | h := (mass_nonneg o.profile).eq_or_lt
    · rw [G.K_inf_T_eq_bot t.1 wide (by simp [← h])]; simp [← h, e.le]
    have := G.ht_K_T fin.1 (by simpa) wide
    simp only [mass_shift, comass_shift, fin.2, flat, diag.comass, ← unit] at this
    exact le_of_mul_le_mul_left (by linarith [diag.E_le]) pos
  have r := G.rk_K_T o.profile wide
  rw [← eq, Emb.rk_eq, add_sub_cancel_left, max_eq_left pos.le, ← unit, mul_right_comm, mul_eq_right₀ pos.ne'] at r
  grw [Hall.norm_mul_eq_excess_range_ker, Op.range_map, Op.ker_map, range, excess_eq_rank_sub_rank_inf₂, ← same, deep, zero, ← low, Emb.rk_eq, Emb.rk_eq]
  linear_combination -r

theorem fast_le {τ : SitedFieldEmbedding Ω Ω} {u} (fix : D.k ≤ .equalizer τ (.id Ω))
    (leg : ∀ (ι : Type) [Finite ι] (Y : (𝔸).lin.Sub ι), τ (D.leg false Y) = D.leg false (translate c u Y)) : D.plane.B ≤ D.plane.B.preimage τ := by
  refine sup_le (fun _ _ X x => ?_) ((SitedFieldEmbedding.range_le _).2 fun _ _ Y => ?_)
  exacts [(congrArg (D.plane.B ·) (fix x)).mpr (SubField.sup_left x), (congrArg (D.plane.B ·) (leg _ Y)).mpr (D.plane.fast_mem _)]

theorem eventually_eqn (p : IsProfile θ) (k : Continuous θ) {C : Set Z} (closed : IsClosed C) (d : Disjoint (tsupport θ) C) (e : 0 < ε) {u : Bool → Z} (flat : Z.exp (u true) = 1)
    (τ : SitedFieldEmbedding Ω Ω) (fix : D.k ≤ .equalizer τ (.id Ω)) (leg : ∀ ⦃ι : Type⦄ [Finite ι] b (Y : (𝔸).lin.Sub ι), τ (D.leg b Y) = D.leg b (translate c (u b) Y)) :
    ∀ᶠ β in c.square.thin, ∀ (G : Factor c.square) (n : ℕ), mass θ + 2 * ε ≤ G.width → n * mass β = G.width → ∃ x, (∃ p : Op Ω, D.k p.graph ∧ p * p = p ∧ n * ‖p‖ = 1 ∧ p * x = x) ∧
      (∀ σ ∈ C, 1 ≤ n * ‖value (D.val σ) x‖) ∧ ∃ M ≤ mass θ + 2 * ε, D.IsEqn θ M n x ∧ D.IsEqn (Z.pullback (u true) (Z.shift (u false) θ)) M n (x.map τ.toHom) := by
  obtain ⟨δ, pos, apart⟩ := d.exists_cthickenings p.3 closed
  obtain ⟨ψ, w, o, light, zero⟩ := exists_larger p k e Metric.isClosed_cthickening (apart.mono_left (Metric.self_subset_cthickening _))
  filter_upwards [D.eventually_isEqn w o e Z.exp_one, D.eventually_isEqn (w.shift (u false)) (o.shift _) e flat, c.square.eventually_diagonal pos, c.square.eventually_mass_le e]
    with β first second diag small G n wide unit
  have q := diag.thin.1; have ρ := diag.mass_pos; have := mass_nonneg o.profile
  replace wide : mass ψ + mass β ≤ G.width := by linarith
  have le : mass β ≤ G.width := by linarith
  obtain ⟨K, ker⟩ := (𝔸).exists_incl (G.alg_K β); obtain ⟨T, t⟩ := (𝔸).exists_incl (c.alg_of_const (G.const_T (mass β)))
  obtain ⟨z, eq⟩ := (𝔸).exists_incl (Class.inf _ (G.alg_K ψ) (c.alg_of_const (G.const_T (mass ψ + mass β))))
  have bot := G.K_inf_T_eq_bot q le le_rfl; have r := G.rk_T le; have s := G.rk_K_T o.profile wide
  have compl : IsCompl T K := .symm <| .of_eq ((𝔸).incl.eq_iff.1 (by simpa [ker, t])) <| (𝔸).incl.eq_iff.1 <| by
    have a := rk_sup_add_inf (G.K β) (G.T (mass β))
    rw [bot, rk_bot, add_zero] at a; rw [Hom.map_sup, ker, t, Lax.map_top]
    exact G.eq_of_le le_top (by simp [a, mul_add, r, G.rk_K q, le, ρ.le])
  obtain ⟨y, -, rfl, rfl⟩ := Op.exists_proj compl
  obtain ⟨a, mem, range⟩ : ∃ a : Op Ω, D.plane.B a.graph ∧ a.range = D.leg false z :=
    let ⟨a, h⟩ := Grand.Volume.exists_range D.plane.B (D.plane.fast_mem z); ⟨_, (Grand.Volume.const_iff _).2 ⟨a, rfl⟩, h⟩
  have one {a : ℝ} (h : G.width * a = max (mass β) 0) : n * a = 1 := by rwa [max_eq_left ρ.le, ← unit, mul_right_comm, mul_eq_right₀ ρ.ne'] at h
  rw [← t, Emb.rk_eq] at r; rw [← eq, Emb.rk_eq, add_sub_cancel_left] at s
  refine ⟨y.map (D.leg true).toHom * a, ?_, fun σ m => ?_, mass ψ + ε, by linarith, by simpa [show Z.pullback 1 θ = θ by ext; simp [GaussianFoundations.Flow.pullback]] using first G n y a z wide unit (by simpa) eq mem range, ?_⟩
  · obtain ⟨p, h⟩ := Grand.Volume.exists_range D.k (D.const (X := y.range) ((congrArg (c.C ·) t).mpr (G.const_T _))).1
    obtain ⟨v, reg⟩ := OpField.regular p
    have i := congrArg (Grand.Variety.emb _ (Op Ω)) (show p * v * (p * v) = p * v by rw [← mul_assoc, reg])
    rw [map_mul] at i
    refine ⟨_, (Grand.Volume.const_iff _).2 ⟨p * v, rfl⟩, i, ?_, by
      rw [← mul_assoc, (Op.range_le_iff i).1 (((Op.range_map (D.leg true).toHom).trans h.symm).trans_le ((Op.range_le_iff i).2 (by rw [← map_mul, reg])))]⟩
    rw [← one r, ← (D.leg true).rk_eq, ← h, Op.rk_range, OpHom.rank_map, OpHom.rank_map, (rank_mul_le_left p v).antisymm (by simpa only [reg] using rank_mul_le_left (p * v) p)]
  · rw [((D.extends_val σ).has y mem).value_eq, Hall.norm_mul_eq_excess_range_ker, Op.range_map, Op.ker_map, range]
    change _ ≤ _ * exc (D.leg false z) (D.leg false (translate c σ _))
    rw [Emb.excess_hom_eq, excess_eq_rank_sub_rank_inf₂, inf_comm, meet_eq_bot G o.profile q wide ker eq fun v => or_iff_not_imp_right.2 fun h => zero v (Metric.mem_cthickening_of_dist_le _ _ _ _ m ?_),
      rk_bot, sub_zero, one s]
    simpa using (dist_mul_right (v * σ⁻¹) 1 σ).trans_le (diag.thin.3 h)
  · convert second G n (y.map (translate c (u true)).toHom) (a.map τ.toHom) (translate c (u false) z) (by simpa) unit (by rw [Op.ker_map, incl_translate, ker]; exact G.tr_K q _)
      (by rw [incl_translate, eq, (c.tr _).map_inf (G.alg_K _) (c.alg_of_const (G.const_T _)), c.tr_const (G.const_T _), mass_shift, ← G.tr_K o.profile]; rfl)
      (Op.graph_map τ.toHom a ▸ D.fast_le fix (fun _ _ => leg false) mem) (by rw [Op.range_map, range, leg]) using 1
    · simp
    · exact (map_mul (Op.mapHom τ.toHom) ..).trans (congrArg (· * _) (Op.graph_inj.1 (by simp only [Op.mapHom_apply, Op.graph_map, leg])))

end Doubled
end FormsAsCovers.Summit.Prime
