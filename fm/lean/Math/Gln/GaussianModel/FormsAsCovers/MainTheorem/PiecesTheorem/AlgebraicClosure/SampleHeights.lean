import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.AlgebraicClosure.SequenceHeights
import Gln.GaussianModel.FormsAsCovers.NearClass.Diagonal.Main
import Gln.GaussianModel.FormsAsCovers.NearClass.Matrices.Module

noncomputable section

namespace FormsAsCovers.Summit.Closed

open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Laurent Maass FormsAsCovers.Powers FormsAsCovers.Near.Diagonal Filter Topology
open Grand (Arith)
open Grand.Lower (Cost tiltedCostHeight)
open Grand.Volume (Exact)
open OpHom (ofFEmb)

variable {L Ω : Lin} [World L] [Arith L] [Tensor Ω] [Complete Ω] {F : CoverField L} {k : SubField Ω} {ι : Type} [Finite ι] {T γ : ℝ}

theorem mem_graph_iff' {a : Op Ω} {v} : v ∈ a.graph ↔ a (v (.inl ())) = v (.inr ()) := by rw [Lin.Sub.mem_iff_rel]; simp

theorem cost_graph_mul_le_add (c : Cost k) (a b : Op Ω) : c (a * b).graph ≤ c a.graph + c b.graph := by rw [Op.graph_mul]; exact c.relComp_le ..

theorem cost_graph_add_le_add (c : Cost k) (a b : Op Ω) : c (a + b).graph ≤ c a.graph + c b.graph := by
  convert (c.map_le (.pair (.pull (.inl ∘ .inl)) (.pull (.inl ∘ .inr) + .snd) : Mat _ (Unit ⊕ Unit)) _).trans ((c.inf_le _ _).trans
    (add_le_add (c.comap_le (.fst : Mat ((Unit ⊕ Unit) ⊕ Unit) _) a.graph) (c.comap_le (.pull (Sum.map .inl id)) b.graph)))
  ext v
  rw [Lin.Sub.mem_map, mem_graph_iff']
  refine ⟨fun e => ⟨Sum.elim (Sum.elim (v ∘ .inl) (a ∘ v ∘ .inl)) (b ∘ v ∘ .inl), by simp [mem_graph_iff'], funext ?_⟩, ?_⟩
  · rintro (⟨⟨⟩⟩ | ⟨⟨⟩⟩) <;> simp [← e]
  · rintro ⟨w, m, rfl⟩; simp_all [mem_graph_iff']

theorem cost_height_graph_le_height_ker_of_retraction (c : Cost k) {z p : Op Ω} (const : k p.graph) (t : p * z = z) (r : z * p = p) : c z.graph ≤ c z.ker := by
  have e : z.graph = z.ker.comap (.fst - .snd) ⊓ p.range.comap .snd := by
    ext v
    suffices z (v (.inl ())) = v (.inr ()) ↔ z (v (.inl ())) = z (v (.inr ())) ∧ ∃ w, p w = v (.inr ()) by simpa [mem_graph_iff', sub_eq_zero]
    have fix w : z (p w) = p w := congr($r w)
    have target w : p (z w) = z w := congr($t w)
    grind
  grw [e, c.inf_le, c.comap_le, c.const (A := p.range.comap _) (Class.comap _ (Class.map _ const)), add_zero]

local notation "𝐜" => Grand.Variety.emb (Op F.sqConsts.lin) (Op F.Sq)

theorem eventually_light {σ : SiteDoubling} {X} {P : Polys F σ X} {b} (O : Ops F.sqConsts (P.on (leg F b)) σ) {t : ℚ} (z : 0 < t) (one : t ≤ 1) (s) (T0 : 0 ≤ T) :
    ∀ᶠ i in atTop, ∀ c, tiltHt T (sight F c (ofFEmb (F.flows s s) (O.e i * 𝐜 (O.V t))).ker) ≤ 2 * t * (s.exp + T) * ‖O.e i * 𝐜 (O.V t)‖ := by
  have v := P.valid_on (a := leg F b)
  filter_upwards [P.light t z one, v.thin.eventually_le_const (Rat.cast_pos.2 z)] with i light thin c
  have pos := v.pos i; have z : (0 : ℝ) < t := mod_cast z
  have rank : (P.on (leg F b)).μ i ≤ ‖O.e i * 𝐜 (O.V t)‖ := by
    grw [← Grand.Volume.exc_range_ker_eq_norm_mul, O.range_V, ← v.mono thin, ← O.range_e, Grand.Volume.exc_range_ker_eq_norm_mul, O.idem_e, ← Op.rk_range, O.range_e, v.rk_μ]
  rw [show (P.J.map (F.incl.toPartialFieldEmb ⊤)).μ i = (P.on (leg F b)).μ i by simp [Jets.μ]] at light
  obtain ⟨B, bdl, low, near⟩ := F.hasSize_flow (X := P.J.K i 0 ⊓ P.J.V t) (by rw [F.incl.map_inf]; exact light) s
  have e : (ofFEmb (F.flows s s) (O.e i * 𝐜 (O.V t))).ker = ((𝐜 (O.V t)).graph ⊓ (leg F b (F.flow s (P.J.K i 0 ⊓ P.J.V t))).comap .snd).map .fst := by
    have : (O.e i * 𝐜 (O.V t)).ker = ((𝐜 (O.V t)).graph ⊓ ((O.e i).ker ⊓ (𝐜 (O.V t)).range).comap .snd).map .fst := by
      ext; exact .trans (by simp) (Tuples.mem_pre (a := 𝐜 (O.V t))).symm
    rw [show (ofFEmb (F.flows s s) _).ker = F.flows s s (Op.ker _) from Op.ker_map .., this, Hom.map_map, Hom.map_inf, Hom.map_comap,
      flows_const s s ((Grand.Volume.const_iff _).2 ⟨_, rfl⟩), O.ker_e, O.range_V]
    cases b <;> simp [leg]
  let h := tiltedCostHeight (squareConstsHeight F c) T rfl
  have eq (X : F.Sq.Sub Unit) : tiltHt T (sight F c X) = h X := by rw [Grand.Lower.tiltedCostHeight_toFun, abs_of_nonneg T0]; rfl
  grw [e, eq, h.map_le, h.inf_le, h.comap_le, h.const ((Grand.Volume.const_iff _).2 ⟨_, rfl⟩), zero_add, ← eq, ← rank]
  generalize F.flow s (P.J.K i 0 ⊓ P.J.V t) = A at near
  have own : tiltHt T (Cover.stay L (F.incl A)) ≤ 2 * t * (s.exp + T) * (P.on (leg F b)).μ i := by
    grw [tiltHt_le T0 ((Cover.stay L).bdl_iff.2 bdl), (Cover.stay L).ht_eq bdl, Emb.dist_eq, low, near]; linarith
  have other : tiltHt T (F.frozen A) ≤ 2 * t * (s.exp + T) * (P.on (leg F b)).μ i := by rw [tiltHt_neutral T0 (F.neutral_frozen A)]; positivity
  generalize 2 * t * (s.exp + T) * (P.on (leg F b)).μ i = r at own other
  cases b <;> cases c <;> simpa [sight, leg]

variable [IsCover F] [Products Ω] [Exact k] {σ : SitedFieldEmbedding F.Sq Ω} (h : IsGeneric k σ) {𝓣 : F.Two} {Y : Set (Op F.lin)} (B : Base 𝓣 Y)

theorem tiltHt_sup {A A' : F.Sq.Sub Unit} {x} (c) (T0 : 0 ≤ T) (i : Indep A A') (l : rk A < 1) (l' : rk A' < 1) (a : tiltHt T (sight F c A) ≤ x * (1 - rk A))
    (a' : tiltHt T (sight F c A') ≤ x * (1 - rk A')) : tiltHt T (sight F c (A ⊔ A')) ≤ 3 * x * (1 - rk (A ⊔ A')) := by
  have e (A : F.Sq.Sub Unit) : (squareConstsHeight F c).tilt (sys ⊤ A) T = tiltHt T (sight F c A) / (1 - rk A) := by
    rw [Height.tilt_sys _ trivial trivial, ← PHom.map_inf _ trivial trivial, top_inf_eq]; simp [squareConstsHeight, exc]
  have o {A : F.Sq.Sub Unit} (l : rk A < 1) : (sys ⊤ A).Over F.sqConsts ⊤ := Sys.over_sys.2 ⟨Class.top _, trivial, by simpa⟩
  obtain ⟨S, u, v⟩ := i
  have mul := Grand.Count.Sizes.tilt_mul_le_two (H := {squareConstsHeight F c}) (o l) (o l') T0
  simp only [Grand.Count.Sizes.tilt, Finset.sum_singleton] at mul
  have pos := (o l).mul (o l')
  rw [sys_mul (Class.top _) u (Class.top _) v, inf_idem] at mul pos
  rw [e, e, e] at mul
  rw [← div_le_iff₀ (by linarith)] at a a'
  exact (div_le_iff₀ (by simpa using (Sys.over_sys.1 pos).2.2)).1 (by linarith)

def IsSample (k : SubField Ω) (p : ℝ) (z x : Op Ω) : Prop := ∃ (n : ℕ) (u c : Fin n → Op Ω) (g : Fin n → Laurent.Sym),
  n * p ≤ 1 ∧ (∀ l, k (u l).graph ∧ k (c l).graph) ∧ ∑ l, u l * g l • z * c l = x

theorem eventually_small {t : ℚ} {s : ℝ} (z : 0 < t) (one : t ≤ 1) (T0 : 0 < T) (g : 0 < γ) (g1 : γ < 1) (le : 6 * t * (s.exp + T) ≤ γ ^ 2 * T) :
    ∀ᶠ i in B.cells.thin, ∀ ⦃x⦄, IsSample k ‖B.cells.p i‖ (ofFEmb σ (ofFEmb (F.flows s s) (B.cells.pad i (t, t)))) x → h.Small T (28 * γ) x.graph := by
  have z' : (0 : ℝ) < t := mod_cast z
  filter_upwards [(eventually_light (b := true) B.O₁ z one s T0.le).prod_mk (eventually_light (b := false) B.O₂ z one s T0.le),
    B.seed.base (t := (t, t)) ((V_ne B.disjoint).2 ⟨B.first.ne_zero.2 z', B.second.ne_zero.2 z'⟩)] with i ⟨a, b⟩ base
  have fix (c) := ofFEmb_const (flows_const (F := F) s s) c
  have split : B.cells.pad i (t, t) = B.O₁.e i.1 * 𝐜 (B.O₁.V t) * (B.O₂.e i.2 * 𝐜 (B.O₂.V t)) := by
    rw [← swap_mid B.disjoint (lies_emb (B.O₁.lies_V _)) (B.O₂.lies_e _), ← map_mul 𝐜]; rfl
  have apart := OpHom.apart (ofFEmb (F.flows s s)) (OpHom.apart (ofFEmb (F.flows s s)) (apart B.disjoint (lies_mul (B.O₁.lies_e i.1) (lies_emb (B.O₁.lies_V t)))
    (lies_mul (B.O₂.lies_e i.2) (lies_emb (B.O₂.lies_V t)))).symm).symm
  have target : 𝐜 (B.cells.p i) * ofFEmb (F.flows s s) (B.cells.pad i (t, t)) = ofFEmb (F.flows s s) (B.cells.pad i (t, t)) := by
    rw [← fix (B.cells.p i), ← map_mul, Near.Cells.pad, ← mul_assoc, B.seed.target]
  have retract : ofFEmb (F.flows s s) (B.cells.pad i (t, t)) * 𝐜 (B.cells.p i) = 𝐜 (B.cells.p i) := by
    rw [← fix (B.cells.p i), ← map_mul, Near.Cells.pad, mul_assoc, ← map_mul 𝐜, base, B.seed.retract]
  replace split := (congrArg (ofFEmb (F.flows s s)) split).trans (map_mul ..)
  simp only [← (ofFEmb (F.flows s s)).rank_map (_ * _)] at a b
  change ∀ c, tiltHt T (sight F c (ofFEmb (F.flows s s) (B.O₁.e i.1 * 𝐜 (B.O₁.V t))).ker) ≤ _ * ‖ofFEmb (F.flows s s) (B.O₁.e i.1 * 𝐜 (B.O₁.V t))‖ at a
  change ∀ c, tiltHt T (sight F c (ofFEmb (F.flows s s) (B.O₂.e i.2 * 𝐜 (B.O₂.V t))).ker) ≤ _ * ‖ofFEmb (F.flows s s) (B.O₂.e i.2 * 𝐜 (B.O₂.V t))‖ at b
  have pos := B.seed.pos i
  rintro _ ⟨n, u, c, π, (few : n * ‖B.cells.p i‖ ≤ 1), const, rfl⟩
  generalize ofFEmb (F.flows s s) (B.cells.pad i (t, t)) = y, ofFEmb (F.flows s s) (B.O₁.e i.1 * 𝐜 (B.O₁.V t)) = y₁,
    ofFEmb (F.flows s s) (B.O₂.e i.2 * 𝐜 (B.O₂.V t)) = y₂, B.cells.p i = p at a b split apart target retract pos few ⊢
  have rank : ‖y‖ = ‖p‖ := ((target ▸ rank_mul_le_left (𝐜 p) y).antisymm (retract ▸ rank_mul_le_left y (𝐜 p) :)).trans (OpHom.rank_map ..)
  have ind : Indep y₁.ker y₂.ker := let ⟨S, u, v⟩ := Op.apart_iff.1 apart; ⟨S, Class.comap _ u, Class.comap _ v⟩
  have ker : y₁.ker ⊔ y₂.ker = y.ker := split ▸ eq_of_le_of_rk_le (sup_le (apart.commute.eq ▸ Grand.Volume.ker_le_mul ..) (Grand.Volume.ker_le_mul ..)) (by
    have := rk_sup_add_inf y₁.ker y₂.ker
    simp only [ind.rk_inf, Op.rk_ker, apart.rank_mul] at this ⊢; linarith)
  have corank (y : Op F.Sq) : 1 - rk y.ker = ‖y‖ := by rw [Op.rk_ker, sub_sub_cancel]
  let S := h.surface
  let cost b := tiltedCostHeight (S.height b) T rfl
  have light c : cost c (ofFEmb S.σ y).graph ≤ 28 * γ * T * ‖p‖ := by
    refine (cost_height_graph_le_height_ker_of_retraction _ (p := ofFEmb S.σ (𝐜 p)) (by rw [graph_ofFEmb]; exact S.const ((Grand.Volume.const_iff _).2 ⟨_, rfl⟩)) (by rw [← map_mul, target])
      (by rw [← map_mul, retract])).trans ?_
    rw [Grand.Lower.tiltedCostHeight_toFun, abs_of_pos T0, show (ofFEmb S.σ y).ker = S.σ y.ker from Op.ker_map .., ← rank, ← corank]
    refine ((S.curve c).tiltHt_eq T0 _).trans_le (S.tilt_le c T0 g g1 (by linarith [corank y]) ?_)
    refine (ker ▸ tiltHt_sup c T0.le ind (by linarith [corank y₁, split ▸ rank_mul_le_left y₁ y₂]) (by linarith [corank y₂, split ▸ rank_mul_le_right y₁ y₂])
      (corank y₁ ▸ a c) (corank y₂ ▸ b c)).trans (mul_le_mul_of_nonneg_right (by linarith) (by linarith [corank y]))
  have lift {x : Op Ω} (m : k x.graph) : ∃ y, ofFEmb (k ⊔ σ.range).incl y = x ∧ S.k y.graph :=
    ((range_graph_iff _).1 ((SubField.range_incl _).ge (SubField.sup_left m))).imp fun y e => ⟨e, by rwa [← e, graph_ofFEmb] at m⟩
  choose u' eu ku using fun l => lift (const l).1
  choose c' ec kc using fun l => lift (const l).2
  have ey : ofFEmb (k ⊔ σ.range).incl (ofFEmb S.σ y) = ofFEmb σ y := Op.graph_inj.1 (by simp only [graph_ofFEmb]; exact h.incl_surface _)
  refine (IsGeneric.small_iff T0).2 ⟨(∑ l, u' l * π l • ofFEmb S.σ y * c' l).graph, ?_, fun b => ?_⟩
  · simp only [← graph_ofFEmb, map_sum, _root_.map_mul, map_smul, eu, ec, ey, dist_self]; positivity
  refine (Finset.le_sum_of_subadditive (fun x : Op _ => cost b x.graph) ((cost b).const ((Grand.Volume.const_iff _).2 ⟨0, map_zero _⟩)).le (cost_graph_add_le_add _) _ _).trans <|
    (Finset.sum_le_card_nsmul _ _ (28 * γ * T * ‖p‖) fun l _ => ?_).trans ?_
  · grw [cost_graph_mul_le_add, cost_graph_mul_le_add, (cost b).const (ku l), (cost b).const (kc l), Op.graph_smul, Cost.perm_eq, light, zero_add, add_zero]
  · rw [Finset.card_fin, nsmul_eq_mul]; linear_combination 28 * γ * T * few

theorem eventually_sample {m : ℕ} (m0 : 0 < m) (g : 0 < γ) (g1 : γ < 1) : ∀ᶠ N : ℕ in atTop, ∀ᶠ i in B.cells.thin, ∀ v ≤ ((m, m) : ℝ × ℝ), ∀ ⦃x⦄,
    IsSample k ‖B.cells.p i‖ (ofFEmb σ (ofFEmb (F.flows (.log (N + 1)) (.log (N + 1))) (B.cells.pad i ((N + 1 : ℝ)⁻¹ • v)))) x →
    h.Small (12 * m / γ ^ 2) (28 * γ) x.graph := by
  filter_upwards [eventually_ge_atTop m, tendsto_natCast_atTop_atTop.eventually_ge_atTop (12 * m / γ ^ 2)] with N big late
  refine (eventually_small h B (t := m / (N + 1)) (s := .log (N + 1)) (T := 12 * m / γ ^ 2) (by positivity) (div_le_one_of_le₀ (mod_cast big.trans N.le_succ) (by positivity))
    (by positivity) g g1 ?_).mono fun i small v le x ⟨n, u, c, π, few, const, e⟩ => small ⟨n, u, fun l => π l • ofFEmb σ (𝐜 (B.cells.V ((N + 1 : ℝ)⁻¹ • v))) * c l, π, few,
      fun l => ⟨(const l).1, ?_⟩, .trans (Finset.sum_congr rfl fun l _ => ?_) e⟩
  · grw [Real.exp_log (by positivity), mul_div_cancel₀ _ (by positivity), late.trans (le_add_of_nonneg_right zero_le_one)]
    exact le_of_eq (by push_cast; field_simp; ring)
  · rw [Op.graph_mul, Op.graph_smul, graph_ofFEmb]
    obtain ⟨C, -, e⟩ := (Grand.Volume.const_iff F.sqConsts).2 ⟨B.cells.V ((N + 1 : ℝ)⁻¹ • v), rfl⟩
    exact Class.relComp _ (k.perm_mem _ (e ▸ h.const C)) (const l).2
  · rw [← mul_assoc, mul_assoc (u l), ← smul_mul', ← map_mul, ← ofFEmb_const (flows_const (.log (N + 1)) (.log (N + 1))), ← map_mul, Near.Cells.pad, mul_assoc (B.cells.e i),
      ← map_mul 𝐜, B.seed.nested ((smul_le_smul_of_nonneg_left le (by positivity)).trans (by simp [div_eq_inv_mul]))]; rfl

theorem IsGeneric.seqs_iff {J : Type} [Countable J] {𝒮 : Ultrafilter J} [Unbounded (𝒮 : Filter J)] {X : (FieldUltrapower 𝒮 Ω).Sub ι} :
    h.seqs 𝒮 X ↔ ∀ ε > 0, ∃ T, h.Low 𝒮 T ε X := by
  obtain ⟨X, -, rfl⟩ := exists_ultralimit_eq X
  simp only [bounded_ultralimit_iff_eventually_small 𝒮 _ fun _ => one_pos, mul_one]
  exact ⟨fun H ε p => (H ε p).imp fun _ h => ⟨h.1, X, rfl, h.2⟩, fun H ε p => (H _ (half_pos p)).imp fun _ h => ⟨h.1, h.eventually (by simpa)⟩⟩

end FormsAsCovers.Summit.Closed
