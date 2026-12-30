import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.TestFunctionals.Depth

noncomputable section
namespace FormsAsCovers.Summit.Closed
open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Laurent Maass FormsAsCovers.Powers FormsAsCovers.Near.Diagonal Filter Topology
open Grand (Arith)
open Grand.Lower (Cost tiltedCostHeight)
open Grand.Volume (Exact)
open OpHom (ofFEmb)

variable {L Ω : Lin} [World L] [Arith L] [Tensor Ω] [Complete Ω] [Products Ω] {F : CoverField L} [IsCover F] {k : SubField Ω} [Exact k] {T γ : ℝ} {σ : SitedFieldEmbedding (CoverField.closure L).Sq Ω}
  (h : IsGeneric k σ) {𝓣 : F.Two} {Y : Set (Op F.lin)} (B : Base 𝓣 Y)

local notation "𝐜" => Grand.Variety.emb (Op F.sqConsts.lin) (Op F.Sq)

theorem light_leg {τ X b} {P : Polys F τ X} (O : Ops F.sqConsts (P.on (leg F b)) τ) {t : ℚ} (z : 0 < t) (one : t ≤ 1) (s s') (T0 : 0 ≤ T) : ∀ᶠ i in atTop, ∀ c,
    tiltHt T (sight F c (ofFEmb (F.flows s s') (O.e i * 𝐜 (O.V t))).ker) ≤ 2 * t * ((cond b s s').exp + T) * ‖O.e i * 𝐜 (O.V t)‖ := (eventually_light O z one (cond b s s') T0).mono fun i h c => by
  obtain ⟨A, e⟩ := exists_single O i
  specialize h c
  rw [_root_.map_mul, show ofFEmb _ (𝐜 _) = _ from ofFEmb_const (flows_const _ _) _] at h ⊢
  rw [show ofFEmb (F.flows s s') (O.e i) = ofFEmb (F.flows (cond b s s') (cond b s s')) (O.e i) from Op.graph_inj.1 (by rw [graph_ofFEmb, graph_ofFEmb, ← e]; cases b <;> simp [leg])]
  exact h

set_option maxHeartbeats 800000 in
theorem eventually_oblique {F' : CoverField L} [IsCover F'] {σ : SitedFieldEmbedding F'.Sq Ω} (h : IsGeneric k σ) (B : Base 𝓣 Y) (τ : SitedFieldEmbedding F.Sq F'.Sq)
    (keeps : ∀ {A : F.Sq.Sub (Unit ⊕ Unit)}, F.sqConsts A → F'.sqConsts (τ A)) (sees : ∀ b (A : F.Sq.Sub Unit), sight F' b (τ A) = sight F (!b) A)
    {t t' : ℚ} {s s' R : ℝ} (z : 0 < t ∧ 0 < t') (one : t ≤ 1 ∧ t' ≤ 1) (T0 : 0 < T) (g : 0 < γ) (g1 : γ < 1) 
    (each : 2 * t * (s.exp + T) ≤ R ∧ 2 * t' * (s'.exp + T) ≤ R) (le : 3 * R ≤ γ ^ 2 * T) :
    ∀ᶠ i in B.cells.thin, ∀ ⦃x⦄, IsSample k ‖B.cells.p i‖ (ofFEmb (σ.comp τ) (ofFEmb (F.flows s s') (B.cells.pad i (t, t')))) x → h.Small T (28 * γ) x.graph := by
  have z' : (0 : ℝ) < t ∧ (0 : ℝ) < t' := mod_cast z
  filter_upwards [(light_leg (b := true) B.O₁ z.1 one.1 s s' T0.le).prod_mk (light_leg (b := false) B.O₂ z.2 one.2 s s' T0.le),
    B.seed.base (t := (t, t')) ((V_ne B.disjoint).2 ⟨B.first.ne_zero.2 z'.1, B.second.ne_zero.2 z'.2⟩)] with i ⟨a, b⟩ base
  replace a (c) := (a c).trans (mul_le_mul_of_nonneg_right each.1 (norm_nonneg _))
  replace b (c) := (b c).trans (mul_le_mul_of_nonneg_right each.2 (norm_nonneg _))
  have fix (c) := ofFEmb_const (flows_const (F := F) s s') c
  have split : B.cells.pad i (t, t') = B.O₁.e i.1 * 𝐜 (B.O₁.V t) * (B.O₂.e i.2 * 𝐜 (B.O₂.V t')) := by
    rw [← swap_mid B.disjoint (lies_emb (B.O₁.lies_V _)) (B.O₂.lies_e _), ← map_mul 𝐜]; rfl
  have apart := OpHom.apart (ofFEmb (F.flows s s')) (OpHom.apart (ofFEmb (F.flows s s')) (apart B.disjoint (lies_mul (B.O₁.lies_e i.1) (lies_emb (B.O₁.lies_V t)))
    (lies_mul (B.O₂.lies_e i.2) (lies_emb (B.O₂.lies_V t')))).symm).symm
  have target : 𝐜 (B.cells.p i) * ofFEmb (F.flows s s') (B.cells.pad i (t, t')) = ofFEmb (F.flows s s') (B.cells.pad i (t, t')) := by
    rw [← fix (B.cells.p i), ← map_mul, Near.Cells.pad, ← mul_assoc, B.seed.target]
  have retract : ofFEmb (F.flows s s') (B.cells.pad i (t, t')) * 𝐜 (B.cells.p i) = 𝐜 (B.cells.p i) := by
    rw [← fix (B.cells.p i), ← map_mul, Near.Cells.pad, mul_assoc, ← map_mul 𝐜, base, B.seed.retract]
  replace split := (congrArg (ofFEmb (F.flows s s')) split).trans (map_mul ..)
  simp only [← (ofFEmb (F.flows s s')).rank_map (_ * _)] at a b
  change ∀ c, tiltHt T (sight F c (ofFEmb (F.flows s s') (B.O₁.e i.1 * 𝐜 (B.O₁.V t))).ker) ≤ _ * ‖ofFEmb (F.flows s s') (B.O₁.e i.1 * 𝐜 (B.O₁.V t))‖ at a
  change ∀ c, tiltHt T (sight F c (ofFEmb (F.flows s s') (B.O₂.e i.2 * 𝐜 (B.O₂.V t'))).ker) ≤ _ * ‖ofFEmb (F.flows s s') (B.O₂.e i.2 * 𝐜 (B.O₂.V t'))‖ at b
  have pos := B.seed.pos i
  rintro _ ⟨n, u, c, π, (few : n * ‖B.cells.p i‖ ≤ 1), const, rfl⟩
  generalize ofFEmb (F.flows s s') (B.cells.pad i (t, t')) = y, ofFEmb (F.flows s s') (B.O₁.e i.1 * 𝐜 (B.O₁.V t)) = y₁,
    ofFEmb (F.flows s s') (B.O₂.e i.2 * 𝐜 (B.O₂.V t')) = y₂, B.cells.p i = p at a b split apart target retract pos few ⊢
  have rank : ‖y‖ = ‖p‖ := ((target ▸ rank_mul_le_left (𝐜 p) y).antisymm (retract ▸ rank_mul_le_left y (𝐜 p) :)).trans (OpHom.rank_map ..)
  have ind : Indep y₁.ker y₂.ker := let ⟨S, u, v⟩ := Op.apart_iff.1 apart; ⟨S, Class.comap _ u, Class.comap _ v⟩
  have ker : y₁.ker ⊔ y₂.ker = y.ker := split ▸ eq_of_le_of_rk_le (sup_le (apart.commute.eq ▸ Grand.Volume.ker_le_mul ..) (Grand.Volume.ker_le_mul ..)) (by
    have := rk_sup_add_inf y₁.ker y₂.ker
    simp only [ind.rk_inf, Op.rk_ker, apart.rank_mul] at this ⊢; linarith)
  have corank (y : Op F.Sq) : 1 - rk y.ker = ‖y‖ := by rw [Op.rk_ker, sub_sub_cancel]
  have same : rk (τ y.ker) = rk y.ker := by simp
  let S := h.surface
  let cost b := tiltedCostHeight (S.height b) T rfl
  have light c : cost c (ofFEmb (S.σ.comp τ) y).graph ≤ 28 * γ * T * ‖p‖ := by
    refine (cost_height_graph_le_height_ker_of_retraction _ (p := ofFEmb (S.σ.comp τ) (𝐜 p)) (by rw [graph_ofFEmb]; exact S.const (keeps ((Grand.Volume.const_iff _).2 ⟨_, rfl⟩))) (by rw [← map_mul, target])
      (by rw [← map_mul, retract])).trans ?_
    rw [Grand.Lower.tiltedCostHeight_toFun, abs_of_pos T0, show (ofFEmb (S.σ.comp τ) y).ker = S.σ (τ y.ker) from Op.ker_map .., ← rank, ← corank]
    refine ((S.curve c).tiltHt_eq T0 _).trans_le ((S.tilt_le c T0 g g1 (by rw [same]; linarith [corank y]) ?_).trans_eq (by rw [same]))
    rw [same, sees]
    refine (ker ▸ tiltHt_sup (!c) T0.le ind (by linarith [corank y₁, split ▸ rank_mul_le_left y₁ y₂]) (by linarith [corank y₂, split ▸ rank_mul_le_right y₁ y₂])
      (corank y₁ ▸ a !c) (corank y₂ ▸ b !c)).trans (mul_le_mul_of_nonneg_right (by linarith) (by linarith [corank y]))
  have lift {x : Op Ω} (m : k x.graph) : ∃ y, ofFEmb (k ⊔ σ.range).incl y = x ∧ S.k y.graph :=
    ((range_graph_iff _).1 ((SubField.range_incl _).ge (SubField.sup_left m))).imp fun y e => ⟨e, by rwa [← e, graph_ofFEmb] at m⟩
  choose u' eu ku using fun l => lift (const l).1
  choose c' ec kc using fun l => lift (const l).2
  have ey : ofFEmb (k ⊔ σ.range).incl (ofFEmb (S.σ.comp τ) y) = ofFEmb (σ.comp τ) y := Op.graph_inj.1 (by simp only [graph_ofFEmb]; exact h.incl_surface _)
  refine (IsGeneric.small_iff T0).2 ⟨(∑ l, u' l * π l • ofFEmb (S.σ.comp τ) y * c' l).graph, ?_, fun b => ?_⟩
  · simp only [← graph_ofFEmb, map_sum, _root_.map_mul, map_smul, eu, ec, ey, dist_self]; positivity
  refine (Finset.le_sum_of_subadditive (fun x : Op _ => cost b x.graph) ((cost b).const ((Grand.Volume.const_iff _).2 ⟨0, map_zero _⟩)).le (cost_graph_add_le_add _) _ _).trans <|
    (Finset.sum_le_card_nsmul _ _ (28 * γ * T * ‖p‖) fun l _ => ?_).trans ?_
  · grw [cost_graph_mul_le_add, cost_graph_mul_le_add, (cost b).const (ku l), (cost b).const (kc l), Op.graph_smul, Cost.perm_eq, light, zero_add, add_zero]
  · rw [Finset.card_fin, nsmul_eq_mul]; linear_combination 28 * γ * T * few

end FormsAsCovers.Summit.Closed

namespace FormsAsCovers.Summit.Prime.Yoneda
open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Laurent QuaternionForms Grand Grand.Variety Filter Topology Powers FormsAsCovers.Near Model Closed
open Grand.Volume (Exact const_iff)
open OpHom (ofFEmb)
open Maass FormsAsCovers.Near.Diagonal

local notation "I" => ℕ × ℕ × ℕ

def HasSmallSampleLoss {K F : Type} [OpField K] [OpField F] [Consts K F] {B : Ground} (S : Twin K F) (Φ : Up F →+* UltraPower B.E tripleUltrafilter) (u : ℝ × ℝ) (ε : ℝ) : Prop := ∀ (m p q : ℕ), 0 < p → 0 < q →
  p ≤ u.1 * (m + 1) → q ≤ u.2 * (m + 1) → ∀ z, S.IsSample (p, q) z → ∃ a : B.seqs I, Φ z = UltraPower.mk tripleUltrafilter a.1 ∧ ‖z‖ ≤ B.rank tripleUltrafilter m a + ε

namespace ClosureSquareData.CompositumEmbedding
variable {L : Lin} [World L] [Arith L] {K : Type} [OpField K] {i : Op (Far.Const L) →ₒ K} {M : ClosureSquareData i} {F : CoverField L} [IsCover F] {R : Type} [OpField R] [Consts K R] [Serves K R]
  {c : Change (Op F.sqConsts.lin) (Op F.Sq) K R} {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [T2Space G] (z : Zone (Weil L) G) {rows shared : Set Site}
  (count : (rows ∪ shared).Countable) (apart : Disjoint rows shared) (E : M.CompositumEmbedding c) {𝓣 : F.Two} {Y : Set (Op F.lin)} {B : Diagonal.Base 𝓣 Y} (Λ : (thin c B).Layout)

local notation "𝔅" => M.ground z count apart

set_option maxHeartbeats 800000 in
theorem exists_oblique (J) {v x} (h : Λ.pads.IsSample v x) : ∃ a : I → Op M.Ω, limHom (B := 𝔅) (placed E.ψ J) x = UltraPower.mk tripleUltrafilter a ∧ (∀ q, a q ∈ (M.hosts.banded z).ring) ∧
    ∀ ⦃r r' : ℚ⦄ ⦃T γ : ℝ⦄, 0 < r → 0 < r' → v ≤ ((r : ℝ), (r' : ℝ)) → 0 < T → γ ∈ Set.Ioo 0 1 → 6 * r * E.s.exp / scale L < γ ^ 2 * T → 6 * r' * E.t.exp / scale L < γ ^ 2 * T →
      ∀ᶠ q in tripleUltrafilter, M.hosts.isGeneric.Small T (28 * γ) (a q).graph := by
  obtain ⟨x, rfl⟩ := h
  have const (a : K) : M.k (E.ψ (Bunch.of (emb K R a))).graph := (M.mem _).2 ⟨a, (E.const a).symm⟩
  have conj (s) (u w : K) : ∃ a b : Op M.Ω, (M.k a.graph ∧ M.k b.graph) ∧ a * ofFEmb E.σ s * b = placed (B := 𝔅) E.ψ J (emb K R u * c.hom s * emb K R w) := by
    obtain ⟨θ, e⟩ := Bunch.exists_conj (K := K) J fun _ => c.hom s
    refine ⟨_, _, ⟨const (QuaternionForms.move J u * θ), const (θ⁻¹.1 * QuaternionForms.move J w)⟩, ?_⟩
    rw [← E.same, ← map_mul, ← map_mul]
    refine congrArg E.ψ (show emb K R _ * QuaternionForms.move head (c.hom s) * emb K R _ = moveHom J _ from ?_)
    simp only [map_mul, QuaternionForms.map_move J (emb K R) (OpHom.map_smul' _), moveHom_apply, ← e 0, mul_assoc]
  have term (q : I) (l) {w} (le : shrink q.1 v ≤ w) : Λ.pads.pad q v l * emb K R (x q l) =
      emb K R ((Λ.u q).inj l) * flowed c q.1 (B.cells.pad (q.2.2, q.2.2) w) * emb K R (c.j (B.cells.V (shrink q.1 v)) * x q l) := by
    rw [map_mul (emb K R) _ (x q l), ← flowed_emb c q.1 (B.cells.V _), ← mul_assoc _ _ (emb K R (x q l)),
      mul_assoc _ (flowed c q.1 (B.cells.pad ..)), ← map_mul (flowed c q.1), Cells.pad, mul_assoc (B.cells.e _), ← map_mul,
      B.seed.nested le, map_mul (flowed c q.1) (B.cells.e _), flowed_emb]
    exact congrArg (· * _) (mul_assoc ..)
  have flow (u x) : ofFEmb E.σ (ofFEmb (F.flows u u) x) = ofFEmb (M.σ.comp ((toClosure F).comp F.swap)) (ofFEmb (F.flows (E.s + u) (E.t + u)) x) := Op.graph_inj.1 (by simp)
  refine ⟨_, limHom_mk .., fun q => ?_, fun r r' T γ r0 r0' le T0 g lt lt' => ?_⟩
  · rw [comb_eq, map_sum]
    refine sum_mem fun l _ => ?_
    obtain ⟨a, b, k, e⟩ := conj (ofFEmb (F.flows (time L q.1) (time L q.1)) (B.cells.e (q.2.2, q.2.2))) ((Λ.u q).inj l) (Λ.pads.V q v * x q l)
    rw [Pads.pad, mul_assoc, ← map_mul]; rw [flow] at e
    exact e ▸ mul_mem (mul_mem (FormsAsCovers.Bound.Base.const_mem le_top k.1) (pad_mem B (M.hosts.leg_mem z) ..)) (FormsAsCovers.Bound.Base.const_mem le_top k.2)
  have late {r : ℚ} {s : ℝ} (lt : 6 * r * s.exp / scale L < γ ^ 2 * T) : ∀ᶠ N : ℕ in hyperfilter ℕ, r / (N + 1) ≤ 1 ∧ 2 * (r / (N + 1) : ℚ) * ((s + time L N).exp + T) ≤ γ ^ 2 * T / 3 := by
    have t := ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).mono_left Nat.hyperfilter_le_atTop).const_mul (r : ℝ)
    simp only [mul_zero, mul_one_div] at t
    filter_upwards [t.eventually_le_const one_pos, (t.const_mul (6 * T)).eventually_le_const ((mul_zero _).trans_lt (sub_pos.2 lt))] with N a b
    refine ⟨mod_cast a, (le_div_iff₀ three_pos).2 (le_trans (le_of_eq ?_) (le_sub_iff_add_le.1 b))⟩
    rw [Real.exp_add, eq_div_of_mul_eq scale_pos.ne' (exp_time N)]; push_cast; field_simp; ring
  refine (thin c B).eventually (((late lt).and (late lt')).mono fun N k => .of_forall fun _ =>
    (eventually_oblique M.hosts.isGeneric B ((toClosure F).comp F.swap) (finer_const _ <| const_swapped ·) (fun b _ => (sight_finer _ b _).trans (sight_swapped ..)) (t := r / (N + 1)) (t' := r' / (N + 1))
      (s := E.s + time L N) (s' := E.t + time L N) ⟨by positivity, by positivity⟩ ⟨k.1.1, k.2.1⟩ T0 g.1 g.2 ⟨k.1.2, k.2.2⟩ (by linarith only)).mono ?_)
  rintro _ small q rfl - rfl
  choose a b k e using fun l => conj (ofFEmb (F.flows (time L q.1) (time L q.1)) (B.cells.pad (q.2.2, q.2.2) ((r / (q.1 + 1) : ℚ), (r' / (q.1 + 1) : ℚ))))
    ((Λ.u q).inj l) (c.j (B.cells.V (shrink q.1 v)) * x q l)
  refine small ⟨_, a, b, 1, ((thin c B).n_mul q).2.trans_eq' (congrArg _ (c.j.rank_map _)), k, ?_⟩
  rw [comb_eq, map_sum]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [Pi.one_apply, one_smul, ← flow, e]
  exact congrArg _ (term q l ((shrink_mono _ le).trans_eq (by simp [shrink, div_eq_inv_mul]))).symm

theorem plumbs {γ ε : ℝ} (pos : 0 < γ) (g : γ < 1 ∧ γ < ε / 170) (J) : letI t := γ ^ 3 / 7 * scale L; HasSmallSampleLoss (B := 𝔅) Λ.twin (limHom (placed E.ψ J)) (t / E.s.exp, t / E.t.exp) ε := by
  intro m p q p0 q0 low low' x s
  have := scale_pos (L := L)
  have lt {p : ℕ} {s : ℝ} (l : p ≤ γ ^ 3 / 7 * scale L / s.exp * (m + 1)) : 6 * (p : ℚ) * s.exp / scale L < γ ^ 2 * (γ * (m + 1)) := by
    grw [Rat.cast_natCast, l]; field_simp; norm_num
  obtain ⟨a, e, mem, small⟩ := E.exists_oblique z count apart Λ J s
  have T0 : 0 < γ * (m + 1) := by positivity
  refine ⟨⟨a, (Ground.mem_seqs _).2 mem⟩, e, ((norm_hom _ x).symm.trans (congrArg norm e)).trans_le <| le_of_tendsto_of_tendsto (UltraPower.tendsto_rank tripleUltrafilter a)
    ((tendsto_depth (B := M.ground z count apart) m a).add_const ε) ((small (r := p) (r' := q) (mod_cast p0) (mod_cast q0) (by simp) T0 ⟨pos, g.1⟩ (lt low) (lt low')).mono fun q k => ?_)⟩
  refine le_trans (M.hosts.norm_le z T0 (by positivity) ⟨_, mem q⟩ k m) (le_trans ?_ (add_le_add ((M.hosts.banded z).ground_depth count apart m ⟨_, mem q⟩).ge le_rfl))
  rw [add_assoc]; exact add_le_add le_rfl (by linarith [show 2 * (γ * (m + 1)) / (m + 1) = 2 * γ by field])

end FormsAsCovers.Summit.Prime.Yoneda.ClosureSquareData.CompositumEmbedding
