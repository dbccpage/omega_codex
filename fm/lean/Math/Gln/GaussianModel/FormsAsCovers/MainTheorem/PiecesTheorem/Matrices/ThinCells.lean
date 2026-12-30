import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.Matrices.SinglePacking
import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.Base.SymmetricSections

noncomputable section
namespace FormsAsCovers.Summit.Prime.Yoneda
open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Laurent QuaternionForms Grand Grand.Variety Filter Topology Powers FormsAsCovers.Near FormsAsCovers.Near.Diagonal Model Model.Over
open Grand.Volume (ofMap)
open OpHom (ofFEmb)
open scoped Pointwise Grand.Volume

variable {L : Lin} [World L] [Arith L] {F : CoverField L} {𝓣 : F.Two} {G : Set (Op F.lin)} {K R : Type} [OpField K] [OpField R] [Consts K R]

local notation "𝕜" => Op (SubField.lin (CoverField.sqConsts F))

open Maass Grand.Count Powers.Cover in
open Grand.Volume (Exact Rep) in
theorem exists_power {j} {r : ℚ} {a : ℕ → Auto F.Sq} (r0 : (0 : ℝ) < r) (e : ∀ i, matrixClass (a i) = InvertibleMatrixClass.emb (F.sqScaling.emb r) (𝓣.legs j i)) :
    ∃ m, 𝓣.isUnits_sq.Agrees (r • Pi.single j 1) m ∧ ∀ δ > 0, ∀ᶠ i in late, Variety.Cover.Tiny F.sqSizes δ {ofMap ((a i)⁻¹ * m i).1} := by
  choose m ind _ eq using fun i => (InvertibleMatrixClass.emb (F.sqScaling.emb r) (𝓣.legs j i)).exists_indep (a i)⁻¹ 1
  refine ⟨m, fun h mem => ?_, fun δ p => ?_⟩
  · choose D z ray sees using 𝓣.follows_all h mem
    have := sees_units ray sees (r • Pi.single j 1) one_pos
    rw [Fintype.prod_eq_single j (by simp +contextual [(ray _).zero])] at this
    exact Sees.agree (by simpa only [eq] using sees j r r0) (by simpa [emb_flow_one, -CoverField.sqScaling_emb] using this)
  obtain ⟨η, q, small⟩ := exists_pos_mul_lt p F.sqSizes.card
  have : ∀ h ∈ F.sqSizes, ∀ᶠ i in late, tiltHt 1 (h.emb ((a i)⁻¹ * m i).1.graph) ≤ η := fun h mem => by
    obtain ⟨D, one, w, ray, sees⟩ : ∃ D ≤ 1, Follows F.sqScaling h (𝓣.legs j) D := by
      have one (l) : (if j = l then Real.log 2 else 0) ≤ 1 := by split <;> linarith [Real.log_le_sub_one_of_pos two_pos]
      exact (F.forall_sqSizes (p := fun h => ∃ D ≤ 1, Follows _ h _ D)).2 ⟨⟨_, one _, 𝓣.follows_legs 0 j⟩, _, one _, 𝓣.follows_legs 1 j⟩ h mem
    refine ((((sees r r0).div (sees r r0)).tilt zero_le_one).eventually_le_const (u := η) ?_).mono fun i l => ?_
    · exact (show disc (w r) (w r) = 0 by simpa [ray.zero] using ray.add r 0).trans_lt q
    · rwa [← Volume.tiltedCostHeight_eq zero_le_one, ← Lower.Cost.apply_graph_matrixClass, matrixClass_mul_of_indep (ind i), matrixClass_inv, e, eq, mul_comm, ← div_eq_mul_inv]
  filter_upwards [(eventually_all_finset _).2 this] with i l
  obtain ⟨X, s⟩ := Lower.exists_spans (Exact.rich F.sqConsts) fun b => (cond b ((a i)⁻¹ * m i) 1).1
  refine ⟨X, _, .of_rep (.of_spans s) (Finset.one_subset.2 (Finset.mem_image.2 ⟨false, by simp⟩)), Set.singleton_subset_iff.2 (Finset.mem_image_of_mem _ (Finset.mem_univ true)),
    (s.cost_over_top_and_sys_eq_rels (Exact.rich _) (b := false) (Units.isUnit _)).1, (Volume.tilt_le_of_spans s (o := false) (Units.isUnit _) zero_le_one).trans ?_⟩
  rw [Fintype.sum_bool, Finset.sum_eq_zero (f := fun h : Maass.Height _ _ => tiltHt 1 (h.emb (cond false ((a i)⁻¹ * m i) 1).1.graph))
    fun h _ => tiltHt_neutral zero_le_one (h.neutral (Auto.one_mem _)), add_zero]
  exact (Finset.sum_le_card_nsmul _ _ η l).trans (by simpa using small.le)

theorem lies_copy_inv {T} {g : 𝔖} {y : Kˣ} (h : Lies T (g • y.1)) : Lies T (g • y⁻¹.1) := lies_inv (y := y.map (MulSemiringAction.toRingHom 𝔖 K g).toMonoidHom) h

variable (L) in
def time (N : ℕ) : ℝ := ((N + 1) / scale L).log

theorem exp_time (N) : (time L N).exp * scale L = N + 1 := by rw [time, Real.exp_log (div_pos (by positivity) scale_pos), div_mul_cancel₀ _ scale_pos.ne']

variable (c : Change (Op F.sqConsts.lin) (Op F.Sq) K R) (B : Diagonal.Base 𝓣 G)

abbrev flowed (N : ℕ) : Op F.Sq →ₒ R := c.hom.comp (ofFEmb (F.flows (time L N) (time L N)))

theorem flows_emb (s t) (a : 𝕜) : ofFEmb (F.flows s t) (emb _ _ a) = emb _ _ a := ofFEmb_const (flows_const s t) a

@[simp] theorem flowed_emb (N a) : flowed c N (emb 𝕜 _ a) = emb K R (c.j a) := (congrArg c.hom (flows_emb ..)).trans (c.const a)

abbrev thin : Thin K R where
  ι := B.cells.ι
  thin := B.cells.thin
  S := B.cells.S
  countable := B.cells.countable
  g := B.cells.g
  mul_self := B.cells.mul_self
  disjoint := B.cells.disjoint
  fix := B.cells.fix
  top := B.cells.top
  V v := c.j (B.cells.V v)
  p i := c.j (B.cells.p i)
  e i := c.hom (B.cells.e i)
  lies_V _ := c.j.lies_iff.2 (B.cells.lies_V _)
  lies_p _ := c.j.lies_iff.2 (B.cells.lies_p _)
  lies_e _ := c.hom.lies_iff.2 (B.cells.lies_e _)
  idem_V v := (map_mul ..).symm.trans (congrArg c.j (B.cells.idem_V v))
  idem_p i := (map_mul ..).symm.trans (congrArg c.j (B.cells.idem_p i))
  seq n := (n, n)
  tendsto := Tendsto.prodMk Nat.hyperfilter_le_atTop Nat.hyperfilter_le_atTop
  pad N i := flowed c N (B.cells.e i)
  lies_pad N _ := (flowed c N).lies_iff.2 (B.cells.lies_e _)
  target N i := by rw [← flowed_emb c N, ← map_mul, B.seed.target]
  retract N i := by rw [← flowed_emb c N, ← map_mul, B.seed.retract]
  pos i := (c.j.rank_map _).trans_gt (B.seed.pos i)
  tiny := B.tendsto.congr fun _ => (c.j.rank_map _).symm
  nested l := (map_mul ..).symm.trans (congrArg c.j (B.seed.nested l))
  rank {v} l := (c.j.rank_map _).trans <| by
    by_cases p : 0 ≤ v
    · rw [B.rank_V p l, area, max_eq_left (b := (0 : ℝ)) p.1, max_eq_left (b := (0 : ℝ)) p.2]
    rw [of_not_not (mt B.seed.nonneg p)]; rcases not_and_or.1 p with l | l <;> simp [area, show _ ≤ (0 : ℝ) from (not_le.1 l).le]
  nonneg n := B.seed.nonneg fun z => n (by rw [z, map_zero])
  base n := (B.seed.base fun z => n (by rw [z, map_zero])).mono fun _ e => (map_mul ..).symm.trans (congrArg c.j e)
  rich N t η p := (B.seed.rich t η p).mono fun i h z => by
    change (‖c.j (B.cells.V t) * z‖ - η) * ‖c.j (B.cells.p i)‖ ≤ ‖c.j (B.cells.V t)‖ * ‖flowed c N (B.cells.e i) * emb K R (c.j (B.cells.V t) * z)‖
    have idem := B.cells.idem_V t
    generalize B.cells.V t = V at *; generalize B.cells.e i = e at *; generalize B.cells.p i = P at *
    refine le_of_forall_pos_le_add fun ε q => ?_
    classical
    obtain ⟨b, large, k⟩ := c.shadow (c.j V * z) {ofFEmb (F.flows (time L N) (time L N)) (e * emb _ _ V), emb _ _ (1 - V)} _ (div_pos q three_pos)
    have x := k _ (Finset.mem_insert_self ..)
    have y := k _ (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
    rw [c.const, ← map_mul, ← map_mul, ← mul_assoc, ← map_mul, one_sub_mul V V, idem, sub_self, map_zero, zero_mul, map_zero, norm_zero, OpHom.rank_map, one_sub_mul] at y
    change _ ≤ ‖flowed c N _ * _‖ + _ at x
    rw [← flows_emb (time L N) (time L N) b, ← map_mul, OpHom.rank_map, mul_assoc, ← map_mul, map_mul (flowed c N), flowed_emb, mul_assoc, ← map_mul, ← mul_assoc, ← map_mul, idem] at x
    rw [c.j.rank_map, c.j.rank_map]
    nlinarith [h b, norm_sub_norm_le b (V * b), norm_nonneg V, norm_nonneg P, Laurent.rank_le_one V, Laurent.rank_le_one P]
  swaps N {v w η} a b l p := (B.seed.symmetric.swaps {(v, w), (w, v)} (by simpa [a, b, add_comm w, B.first.top, B.second.top] using l) p).mono fun i ⟨m, θ, e, h⟩ => by
    refine ⟨c.j m, c.j θ, by rw [← map_smul c.j, ← map_mul, e], ?_⟩
    simp only [Finset.forall_mem_insert, Finset.mem_singleton, forall_eq] at h
    refine h.imp ?_ ?_ <;> exact fun ⟨deg, ⟨z, l, k⟩, symm⟩ => ⟨by simpa only [Cells.pairs, ← map_smul c.j, ← map_one c.j, ← map_sub, ← map_mul, OpHom.rank_map] using deg,
      ⟨c.j z, by simpa only [OpHom.rank_map] using l, k.mono fun _ ⟨y, k⟩ => ⟨flowed c N y, by
        simp only [Cells.pairs, ← map_smul c.j, ← map_mul c.j, ← flowed_emb c N, ← map_smul (flowed c N), ← map_mul (flowed c N), ← map_sub, OpHom.rank_map]; exact k⟩⟩,
      by simpa only [Cells.pairs, ← map_smul c.j, ← map_sub, ← map_mul, OpHom.rank_map] using symm⟩

variable (𝓣) in
def monomial (j : Fin 2) (t : ℚ) (N i : ℕ) : Op F.Sq := ofFEmb (![F.leg₁, F.leg₂] j) (power 𝓣 (t / (N + 1)) i)⁻¹.1

def axis (j : Fin 2) (t : ℝ) : ℝ × ℝ := ![(t, 0), (0, t)] j

theorem exists_monomial (A : (thin c B).Layout) (j) {t : ℚ} (p : 0 < t) : ∃ g : 𝔖, A.pads.IsPoly (axis j t) (mk₃ fun q => g • flowed c q.1 (monomial 𝓣 j t q.1 q.2.1)) := by
  obtain ⟨g, off⟩ := exists_copy_off (fun N i : ℕ => (power 𝓣 (t / (N + 1)) i).1) A.countable
  replace off (N i : ℕ) : Lies A.Aᶜ (g • (power 𝓣 (t / (N + 1)) i).1) := (off.apply N).apply i
  have inv (N i : ℕ) : Lies A.Aᶜ (g • monomial 𝓣 j t N i) := by
    rw [monomial, ← map_smul (ofFEmb _), OpHom.lies_iff]; exact lies_copy_inv (off N i)
  refine ⟨g, A.isPoly (fun q => map_smul (flowed c q.1) g _ ▸ (flowed c _).lies_iff.2 (inv ..)) fun w z ε q => ?_⟩
  refine eventually_threefoldUltrafilter.2 (((eventually_shrink (axis j t + w)).and (eventually_shrink (t, t))).mono fun N ⟨l, k⟩ => eventually_pair_iff_eventually_eventually.2 ?_)
  obtain ⟨δ, pos, small⟩ := exists_rat_btwn (lt_min one_pos (show 0 < ε / (N + 1) ^ 2 / 60 by positivity))
  rw [lt_min_iff, div_div, lt_div_iff₀ (by positivity)] at small
  have D : 0 < t / (N + 1) := by positivity
  refine ((eventually_vanishing 𝓣 D (le_trans (by simp [shrink, div_eq_inv_mul]) (k.1.trans (by norm_num))) ⟨pos, small.1.le⟩).filter_mono Nat.hyperfilter_le_atTop).mono fun i v => ?_
  have poly {a C} (h : IsLeg (k := F.sqConsts) a (withPowers 𝓣 G) C) (o : C.S ⊆ A.A) :=
    h.isPoly_inv (u := g • ofFEmb a (power 𝓣 (t / (N + 1)) i)⁻¹.1) (h.lowers g (.inr ⟨(_, i), rfl⟩) ((off N i).mono (Set.compl_subset_compl.2 o)) v)
      (by rw [← map_smul, ← map_mul, ← smul_mul', Units.inv_mul, smul_one, map_one]) (mod_cast D.le)
  have far := (inv N i).mono (Set.compl_subset_compl.2 A.left)
  replace poly : Diagonal.IsPoly B.cells (6 * (10 * δ)) (g • monomial 𝓣 j t N i) (axis j (t / (N + 1) : ℚ)) := by
    fin_cases j
    exacts [(poly B.first (Set.subset_union_left.trans A.left)).left B.disjoint B.second.toEven far, (poly B.second (Set.subset_union_right.trans A.left)).right B.disjoint B.first.toEven far]
  have same : shrink N w + axis j (t / (N + 1) : ℚ) = shrink N (axis j t + w) := by rw [add_comm, shrink_add]; fin_cases j <;> simp [axis, shrink, div_eq_inv_mul]
  obtain ⟨γ, z, a, b⟩ := same ▸ poly _ (shrink_nonneg N z) (by simpa [same, B.first.top, B.second.top, -Rat.cast_div] using l)
  have one : (1 : ℝ) ≤ (N + 1) ^ 2 := one_le_pow₀ (le_add_of_nonneg_left N.cast_nonneg)
  refine ((thin c B).tendsto.eventually b).mono fun n b => ⟨c.j γ, c.j z, by rw [c.j.rank_map]; nlinarith [small.2], ?_⟩
  simp only [← map_one c.j, ← map_sub c.j, ← flowed_emb c N, ← map_smul (flowed c N), ← map_mul (flowed c N), ← map_sub (flowed c N), OpHom.rank_map]
  exact b.trans (mul_le_mul_of_nonneg_right (by nlinarith [small.2, norm_nonneg z]) (norm_nonneg _))

variable {P : Type} {d : ℕ} [FormsAsCovers.Graph.Meets d P] {W : Counted P}

variable (F W) in
structure Marked where
  emb : SitedFieldEmbedding F.Sq W.Ω
  consts : Op F.sqConsts.lin →ₒ W.K
  onto : Function.Surjective consts
  const (a : Op F.sqConsts.lin) : Variety.emb (Op W.Ω) W.F (ofFEmb emb (Variety.emb _ _ a)) = Variety.emb W.K W.F (consts a)
  half : Fin 2 → W.E

abbrev Marked.hom (H : Marked F W) : Op F.Sq →ₒ W.F := (Variety.emb (Op W.Ω) W.F).comp (ofFEmb H.emb)

theorem Marked.hom_const (H : Marked F W) (a) : H.hom (Variety.emb _ _ a) = Variety.emb W.K W.F (H.consts a) := H.const a

abbrev marked (H : W.Holds 𝓣) : Marked F W := ⟨H.emb, H.consts, H.onto, H.hom_const, H.half⟩

@[simps] def Marked.flow (H : Marked F W) (ρ : Fin 2 → ℚ) : Marked F W := ⟨H.emb.comp (F.flows (.log (ρ 0)) (.log (ρ 1))), H.consts, H.onto,
  fun a => .trans (congrArg _ (.trans (Op.graph_inj.1 (by simp only [graph_ofFEmb]; rfl)) (congrArg (ofFEmb H.emb) (flows_emb (.log (ρ 0)) (.log (ρ 1)) a)))) (H.const a), fun j => ρ j • H.half j⟩

structure Marked.Scales (H : Marked F W) (H₀ : W.Holds 𝓣) (ρ : Fin 2 → ℚ) : Prop where
  pos (j) : 0 < ρ j
  hom (s) : H.hom s = H₀.hom (ofFEmb (F.flows (.log (ρ 0)) (.log (ρ 1))) s)
  half (j) : H.half j = ρ j • H₀.half j

theorem scales_self (H : W.Holds 𝓣) : (marked H).Scales H 1 := ⟨fun _ => one_pos, fun _ => congrArg H.hom (Op.graph_inj.1 (by simp)), fun _ => (one_smul ..).symm⟩

theorem scales_flow (H : W.Holds 𝓣) {ρ} (p : ∀ j, 0 < ρ j) : ((marked H).flow ρ).Scales H ρ :=
  ⟨p, fun _ => congrArg (Variety.emb (Op W.Ω) W.F) (Op.graph_inj.1 (by simp)), fun _ => rfl⟩

variable (H : Marked F W) {H₀ : W.Holds 𝓣} {ρ : Fin 2 → ℚ}

variable {H} in
theorem Marked.Scales.flows (h : H.Scales H₀ ρ) (t s) : H.hom (ofFEmb (F.flows t t) s) = H₀.hom (ofFEmb (F.flows (.log (ρ 0) + t) (.log (ρ 1) + t)) s) :=
  (h.hom _).trans (congrArg _ (Op.graph_inj.1 (by simp)))

def poles (v : ℝ × ℝ) (p : P) : ℝ := v.1 * max (W.val p (H.half 0)) 0 + v.2 * max (W.val p (H.half 1)) 0

theorem eventually_monomial (scales : H.Scales H₀ ρ) : ∀ᶠ A in W.models, ∀ j (t : ℚ) N, 0 < t → ∀ (Y : A.model.Over) n (m : H.half j ∈ (A.piece n).V), ∀ V ∈ Y.nearby 0, ∀ᶠ i in late, ∀ g : 𝔖,
    Y.embed (g • Y.change.hom (H.hom (ofFEmb (F.flows (time L N) (time L N)) (monomial 𝓣 j t N i)) * W.x (-(t • H.half j)))) ∈ V := by
  refine eventually_countable_forall.2 fun j => eventually_countable_forall.2 fun t => eventually_countable_forall.2 fun N => eventually_imp_distrib_left.2 fun z => ?_
  have pos : 0 < (t / (N + 1) : ℚ) * scale L := mul_pos (by positivity) scale_pos
  have ρ0 := scales.pos j
  let a (i) := Auto.hom (F.flows (.log (ρ 0) + time L N) (.log (ρ 1) + time L N)).toHom (Auto.hom (![F.leg₁, F.leg₂] j).toHom (InvertibleMatrixClass.emb (F.flow ((t / (N + 1) : ℚ) * scale L).log) (𝓣.x i)).rep)
  obtain ⟨m, agrees, tiny⟩ := exists_power (𝓣 := 𝓣) (j := j) (r := t * ρ j) (a := a) (by positivity) fun i => by
    obtain ⟨x, h⟩ := (𝓣.x i).exists_rep
    have e : (t : ℝ).log = time L N + ((t / (N + 1) : ℚ) * scale L).log := by
      rw [← (time L N).log_exp, ← Real.log_mul (Real.exp_ne_zero _) pos.ne', mul_left_comm, exp_time]; congr 1; push_cast; field_simp
    simp only [a, ← InvertibleMatrixClass.emb_matrixClass, InvertibleMatrixClass.matrixClass_rep, CoverField.Two.legs, ← InvertibleMatrixClass.emb_comp]
    rw [← h, InvertibleMatrixClass.emb_matrixClass, InvertibleMatrixClass.emb_matrixClass, matrixClass_eq_iff]
    exact ⟨1, by rw [Auto.graph_hom, Auto.graph_hom]; generalize x.1.graph = X; have k := Real.log_mul (x := t) (y := ρ j) (by positivity) (by positivity); fin_cases j <;> simp only [Fin.zero_eta, Fin.mk_one] at k <;> simp [k, e, add_comm _ (Real.log (ρ _)), add_assoc]⟩
  filter_upwards [W.eventually_quot (H₀.mono agrees.inv), H₀.eventually_tiny (Set.countable_range fun i => {ofMap ((a i)⁻¹ * m i).1})] with A quot narrow Y n mem V v
  have w := ((A.piece n).chart.toPadding.change Y.change).tendsto_sections 0 (Free.eventually_copy (Y.eventually_nearby (n := n) .zero v))
  rw [← zero_add (0 : Val _ → ℝ)] at w
  obtain ⟨U, u, w⟩ := Diagonal.eventually_lmul (A.piece n).chart.variety w
  obtain ⟨k, h⟩ := narrow n U u
  have eq : H₀.exp (-((t * ρ j) • Pi.single j 1)) = t • H.half j := by rw [scales.half, smul_smul, map_neg, map_rat_smul, Source.Holds.half, smul_neg]
  filter_upwards [tiny _ (Nat.one_div_pos_of_nat (n := k)), (quot n (eq ▸ Submodule.smul_mem _ _ mem)).eventually w] with i t x g
  specialize x (by simpa only [Set.image_singleton] using h _ ⟨i, rfl⟩ t) g
  simp only [Set.image_singleton] at x
  refine x _ (Submodule.subset_span (congrArg (fun s => Y.embed (g • Y.change.hom s)) (.symm ?_)))
  have comm (s) : Commute (W.x (-(‹ℚ› • H.half j))) s := (A.piece n).x (-(‹ℚ› • ⟨_, mem⟩)) ▸ (A.piece n).chart.variety.commute_x _ s
  rw [eq, (comm (emb (Op W.Ω) W.F _)).eq, ← mul_assoc]
  rw [scales.flows]
  refine congrArg (· * _) (.symm (.trans (congrArg H₀.hom ?_) (map_mul H₀.hom _ (ofMap (m⁻¹ i).1))))
  rw [← map_mul, ← Units.val_mul, Pi.inv_apply, mul_inv_cancel_right]
  exact Op.graph_inj.1 (by simp [a, monomial, Diagonal.power, ← map_inv, Auto.val_hom])

variable {A : W.Atlas} {n : ℕ} (m : ∀ j, H.half j ∈ (A.piece n).V) {v : ℝ × ℝ}

theorem isPolytope_poles {a b : ℚ} (p : 0 ≤ a) (q : 0 ≤ b) :
    IsPolytope ((a : ℝ) • (fun G : Val (A.piece n).V => max (G ⟨_, m 0⟩) 0) + (b : ℝ) • fun G : Val (A.piece n).V => max (G ⟨_, m 1⟩) 0) :=
  have k (φ : (A.piece n).V) : IsPolytope fun G : Val _ => max (G φ) 0 := by classical exact ⟨{φ, 0}, by simp, by ext; simp⟩
  ((k _).smul p).add ((k _).smul q)

include m in
theorem isConvex_poles (p : 0 ≤ v) : Grand.Limit.IsConvex (poles H v) := by
  have k {a b} (p q) := A.model.isConvex (n := n) (isPolytope_poles (a := a) (b := b) H m p q)
  convert Grand.Limit.IsConvex.add (Grand.Limit.Divisors.smul_mem p.1 (k zero_le_one le_rfl)) (Grand.Limit.Divisors.smul_mem p.2 (k le_rfl zero_le_one)) using 1
  ext; simp [poles]

theorem poles_mono : Monotone (poles H) := fun _ _ l _ => by unfold poles; gcongr; exacts [l.1, l.2]

theorem cleared_mono {P : Type} [Grand.Limit.Divisors P] {X : Model P d} {Y : X.Over} {ε δ U V U' V' N} (l : ε ≤ δ) (u : U ≤ U') (v : V ≤ V') :
    Y.IsCleared ε U V N → Y.IsCleared δ U' V' N := fun ⟨_, ⟨σ, m, e⟩, y, a, b, h⟩ => ⟨_, ⟨σ, Y.sec_le u m, e⟩, y, by linarith, by linarith, fun x i =>
  sup_le_sup_right (show Y.secs V ≤ Y.secs V' from Set.image_mono (Y.sec_le v)) _ (h x i)⟩

set_option maxHeartbeats 600000 in
theorem eventually_thin_nearly_sections (scales : H.Scales H₀ ρ) : ∀ᶠ A in W.models, ∀ (Y : A.model.Over) n, (∀ j, H.half j ∈ (A.piece n).V) → 0 < A.model.vol (poles H 1) → ∀ {R : Type} [OpField R] [Consts Y.C R]
    (c : Change 𝕜 (Op F.Sq) Y.C R) (ι : R →ₒ Y.Fn), (∀ x : Y.C, ι (emb _ _ x) = emb _ _ x) → (∀ s, ι (c.hom s) = Y.embed (Y.change.hom (H.hom s))) → (thin c B).HasNearSectionPacking ι (poles H) := by
  filter_upwards [eventually_countable_forall.2 fun N : ℕ => H₀.eventually_symmetric_section_mem (W := W) B (Real.log (ρ 0) + time L N) (Real.log (ρ 1) + time L N)]
    with A h Y n m big R _ _ c ι const same N v z l ε p
  have one := isConvex_poles H m zero_le_one
  obtain ⟨⟨a, x⟩, b, y⟩ := And.intro (exists_rat_btwn (lt_add_of_pos_right v.1 (half_pos p))) (exists_rat_btwn (lt_add_of_pos_right v.2 (half_pos p)))
  have above : v ≤ ((a : ℝ), (b : ℝ)) := ⟨x.1.le, y.1.le⟩
  obtain ⟨δ, pos, k⟩ := Y.terms_cleared (isConvex_poles H m (z.trans above)) (isConvex_poles H m (v := (ε / 2, ε / 2)) ⟨(half_pos p).le, (half_pos p).le⟩) (by
    rw [show poles H (ε / 2, ε / 2) = (ε / 2) • poles H 1 by ext; simp [poles, mul_add], A.model.vol_smul one (half_pos p).le]; positivity) p
  specialize k n _ (isPolytope_poles H m ((Rat.cast_nonneg (K := ℝ)).1 (z.1.trans above.1)) ((Rat.cast_nonneg (K := ℝ)).1 (z.2.trans above.2)))
    fun p => le_add_of_nonneg_right (mul_pos pos (A.model.weak_pos p)).le
  have m₀ (j) : H₀.half j ∈ (A.piece n).V := (Submodule.smul_mem_iff _ (scales.pos j).ne').1 (scales.half j ▸ m j)
  have val (j G) : H₀.poles j (.log (ρ j) + time L N) (m₀ j) G = (N + 1) * max (G ⟨_, m j⟩) 0 := by
    have p := (Rat.cast_pos (K := ℝ)).2 (scales.pos j)
    rw [show (⟨_, m j⟩ : (A.piece n).V) = ρ j • ⟨_, m₀ j⟩ from Subtype.ext (scales.half j), Val.map_rat, ← mul_zero (ρ j : ℝ), ← mul_max_of_nonneg _ _ p.le, ← exp_time (L := L),
      Source.Holds.poles, Real.exp_add, Real.exp_log p]; ring
  refine (h N Y n m₀ (shrink_nonneg N z) (by simpa [B.first.top, B.second.top] using l) _ (k.filter_mono ((Y.variety n).sections_mono fun G => ?_))).mono fun i h => ?_
  · simp only [Pi.add_apply, Pi.smul_apply, val, shrink, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
    grw [← x.1, ← y.1]; exact le_of_eq (by field_simp)
  have few := (Thin.floor_mul ((thin c B).pos i)).2.trans_eq' (congrArg _ (c.j.rank_map _))
  obtain ⟨u, -⟩ := Mx.exists_packing (Fin ⌊‖(thin c B).p i‖⁻¹⌋₊) (B.cells.idem_p i) (by rwa [Fintype.card_fin])
  specialize h (fun l => Y.change.j (H.consts (u.inj l))) few
  replace h := cleared_mono (U' := poles H (ε, ε)) (V' := poles H (v + (ε, ε))) le_rfl (poles_mono H ⟨(half_lt_self p).le, (half_lt_self p).le⟩) (fun q => by
    simp only [Pi.add_apply, poles, Prod.fst_add, Prod.snd_add]; grw [x.2, y.2]; exact le_of_eq (by ring)) h
  rw [Set.mul_singleton, ← Set.range_comp, ← Set.range_comp] at h
  refine ⟨u.map c.j, (congrArg (Y.IsCleared _ _ _ <| .range ·) (funext fun l => ?_)).mp h⟩
  rw [← const, ← flowed_emb c N (B.cells.V _), ← map_mul (flowed c N)]
  refine .trans ?_ (congrArg₂ (· * ·) ((congrArg ι (c.const _).symm).trans (same _)) (same _)).symm
  rw [H.hom_const, Y.change.const]
  exact (map_mul ..).trans (congrArg (HMul.hMul _) (congrArg (fun s => Y.embed (Y.change.hom s)) (scales.flows (time L N) (B.cells.pad i (shrink N v))).symm))

end FormsAsCovers.Summit.Prime.Yoneda
