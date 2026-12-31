import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.Matrices.ConcreteModel.FactorFlows
import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.Base.Main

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

theorem graph_idem {N : SubField Ω} {z : Op Ω} (i : z * z = z) (a : N z.ker) (b : N z.range) : N z.graph := by
  have e : z.graph = z.ker.comap (.fst - .snd) ⊓ z.range.comap .snd := by
    ext v
    suffices z (v (.inl ())) = v (.inr ()) ↔ z (v (.inl ())) = z (v (.inr ())) ∧ ∃ w, z w = v (.inr ()) by simpa [mem_graph_iff', sub_eq_zero]
    have fix w : z (z w) = z w := congr($i w)
    grind
  exact e ▸ Class.inf _ (Class.comap _ a) (Class.comap _ b)

theorem exists_single {τ X b} {P : Polys F τ X} (O : Ops F.sqConsts (P.on (leg F b)) τ) (i) : ∃ A, leg F b A = (O.e i).graph :=
  (SitedFieldEmbedding.range_apply (leg F b)).1 (graph_idem (O.idem_e i) ((SitedFieldEmbedding.range_apply _).2 ⟨P.J.K i 0, (O.ker_e i).symm⟩) ((SitedFieldEmbedding.range_apply _).2 ⟨P.J.V ((P.on (leg F b)).μ i), (O.range_e i).symm⟩))

theorem light_flows {τ X b} {P : Polys F τ X} (O : Ops F.sqConsts (P.on (leg F b)) τ) {t : ℚ} (z : 0 < t) (one : t ≤ 1) (s s') (T0 : 0 ≤ T) : ∀ᶠ i in atTop, ∀ c,
    tiltHt T (sight F c (ofFEmb (F.flows s s') (O.e i * 𝐜 (O.V t))).ker) ≤ 2 * t * ((max s s').exp + T) * ‖O.e i * 𝐜 (O.V t)‖ := (eventually_light O z one (cond b s s') T0).mono fun i h c => by
  obtain ⟨A, e⟩ := exists_single O i
  specialize h c
  rw [_root_.map_mul, show ofFEmb _ (𝐜 _) = _ from ofFEmb_const (flows_const _ _) _] at h ⊢
  rw [show ofFEmb (F.flows s s') (O.e i) = ofFEmb (F.flows (cond b s s') (cond b s s')) (O.e i) from Op.graph_inj.1 (by rw [graph_ofFEmb, graph_ofFEmb, ← e]; cases b <;> simp [leg])]
  exact h.trans (by gcongr; cases b <;> simp)

theorem eventually_low {F' : CoverField L} [IsCover F'] {σ : SitedFieldEmbedding F'.Sq Ω} (h : IsGeneric k σ) (B : Base 𝓣 Y) (τ : SitedFieldEmbedding F.Sq F'.Sq)
    (keeps : ∀ {A : F.Sq.Sub (Unit ⊕ Unit)}, F.sqConsts A → F'.sqConsts (τ A)) (sees : ∀ b (A : F.Sq.Sub Unit), sight F' b (τ A) = sight F (!b) A)
    {t : ℚ} {s s' : ℝ} (z : 0 < t) (one : t ≤ 1) (T0 : 0 < T) (g : 0 < γ) (g1 : γ < 1) (le : 6 * t * ((max s s').exp + T) ≤ γ ^ 2 * T) :
    ∀ᶠ i in B.cells.thin, ∀ ⦃x⦄, IsSample k ‖B.cells.p i‖ (ofFEmb (σ.comp τ) (ofFEmb (F.flows s s') (B.cells.pad i (t, t)))) x → h.Small T (28 * γ) x.graph := by
  have z' : (0 : ℝ) < t := mod_cast z
  filter_upwards [(light_flows (b := true) B.O₁ z one s s' T0.le).prod_mk (light_flows (b := false) B.O₂ z one s s' T0.le),
    B.seed.base (t := (t, t)) ((V_ne B.disjoint).2 ⟨B.first.ne_zero.2 z', B.second.ne_zero.2 z'⟩)] with i ⟨a, b⟩ base
  have fix (c) := ofFEmb_const (flows_const (F := F) s s') c
  have split : B.cells.pad i (t, t) = B.O₁.e i.1 * 𝐜 (B.O₁.V t) * (B.O₂.e i.2 * 𝐜 (B.O₂.V t)) := by
    rw [← swap_mid B.disjoint (lies_emb (B.O₁.lies_V _)) (B.O₂.lies_e _), ← map_mul 𝐜]; rfl
  have apart := OpHom.apart (ofFEmb (F.flows s s')) (OpHom.apart (ofFEmb (F.flows s s')) (apart B.disjoint (lies_mul (B.O₁.lies_e i.1) (lies_emb (B.O₁.lies_V t)))
    (lies_mul (B.O₂.lies_e i.2) (lies_emb (B.O₂.lies_V t)))).symm).symm
  have target : 𝐜 (B.cells.p i) * ofFEmb (F.flows s s') (B.cells.pad i (t, t)) = ofFEmb (F.flows s s') (B.cells.pad i (t, t)) := by
    rw [← fix (B.cells.p i), ← map_mul, Near.Cells.pad, ← mul_assoc, B.seed.target]
  have retract : ofFEmb (F.flows s s') (B.cells.pad i (t, t)) * 𝐜 (B.cells.p i) = 𝐜 (B.cells.p i) := by
    rw [← fix (B.cells.p i), ← map_mul, Near.Cells.pad, mul_assoc, ← map_mul 𝐜, base, B.seed.retract]
  replace split := (congrArg (ofFEmb (F.flows s s')) split).trans (map_mul ..)
  simp only [← (ofFEmb (F.flows s s')).rank_map (_ * _)] at a b
  change ∀ c, tiltHt T (sight F c (ofFEmb (F.flows s s') (B.O₁.e i.1 * 𝐜 (B.O₁.V t))).ker) ≤ _ * ‖ofFEmb (F.flows s s') (B.O₁.e i.1 * 𝐜 (B.O₁.V t))‖ at a
  change ∀ c, tiltHt T (sight F c (ofFEmb (F.flows s s') (B.O₂.e i.2 * 𝐜 (B.O₂.V t))).ker) ≤ _ * ‖ofFEmb (F.flows s s') (B.O₂.e i.2 * 𝐜 (B.O₂.V t))‖ at b
  have pos := B.seed.pos i
  rintro _ ⟨n, u, c, π, (few : n * ‖B.cells.p i‖ ≤ 1), const, rfl⟩
  generalize ofFEmb (F.flows s s') (B.cells.pad i (t, t)) = y, ofFEmb (F.flows s s') (B.O₁.e i.1 * 𝐜 (B.O₁.V t)) = y₁,
    ofFEmb (F.flows s s') (B.O₂.e i.2 * 𝐜 (B.O₂.V t)) = y₂, B.cells.p i = p at a b split apart target retract pos few ⊢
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

theorem pad_mem {𝒪 : Subring (Op Ω)} (legs : ∀ b (x : Op (CoverField.closure L).lin), x.map (σ.comp (leg _ b)).toHom ∈ 𝒪) (s t i) :
    ofFEmb (σ.comp ((toClosure F).comp F.swap)) (ofFEmb (F.flows s t) (B.cells.e i)) ∈ 𝒪 := by
  have one {τ X} {P : Polys F τ X} (b) (O : Ops F.sqConsts (P.on (leg F b)) τ) (i) : ofFEmb (σ.comp ((toClosure F).comp F.swap)) (ofFEmb (F.flows s t) (O.e i)) ∈ 𝒪 := by
    obtain ⟨A, e⟩ := exists_single O i
    obtain ⟨x, k⟩ := (range_graph_iff (σ.comp (leg _ !b)) (y := ofFEmb (σ.comp ((toClosure F).comp F.swap)) (ofFEmb (F.flows s t) (O.e i)))).1
      ((SitedFieldEmbedding.range_apply _).2 ⟨intoClosure F (F.flow (cond b s t) A), by rw [graph_ofFEmb, graph_ofFEmb, ← e]; cases b <;> simp [leg]⟩)
    exact k ▸ legs _ x
  change ofFEmb _ (ofFEmb _ (B.O₁.e i.1 * B.O₂.e i.2)) ∈ _
  rw [_root_.map_mul, _root_.map_mul]; exact mul_mem (one true B.O₁ _) (one false B.O₂ _)

end FormsAsCovers.Summit.Closed
