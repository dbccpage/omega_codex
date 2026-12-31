import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.Matrices.ThinCells
import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.Matrices.ConcreteModel.SitePlacement
import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.Matrices.ConcreteModel.CompositumFunctions
import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.Matrices.ConcreteModel.IntegralProducts
import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.AlgebraicClosure.TameField.BandTameField
import Gln.GaussianModel.QuaternionForms.GlobalCurve.GaloisCovers.OperatorField

noncomputable section
namespace FormsAsCovers.Summit.Prime.Yoneda
open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Laurent QuaternionForms Grand Grand.Variety Filter Topology Powers FormsAsCovers.Near Model Closed
open Grand.Volume (Exact const_iff)
open OpHom (ofFEmb)
open Maass FormsAsCovers.Near.Diagonal

local notation "I" => ℕ × ℕ × ℕ

instance instProductsConstOfArith {L : Lin} [World L] [Arith L] : Products (Far.Const L) := (QuaternionForms.Global.hasProducts_large le_rfl).lin

variable {L : Lin} [World L] [Arith L] {K : Type} [OpField K] {i : Op (Far.Const L) →ₒ K}

variable (i) in
structure ClosureSquareData where
  (L' Ω : Lin)
  [world : World L']
  [sheaves : Sheaves L']
  [places : Places L']
  [tensor : Tensor Ω]
  [complete : Complete Ω]
  [products : Products Ω]
  R : Integers.Realisation (absolute L) L'
  k : SubField Ω
  [exact : Exact k]
  σ : SitedFieldEmbedding (CoverField.closure L).Sq Ω
  hosts : ContainsCurveConstants R k σ
  closed : IsClosure k k
  [consts : Consts (Bunch K) (Op Ω)]
  [points : HasPoints (Bunch K) (Op Ω)]
  mem (x : Op Ω) : k x.graph ↔ x ∈ Set.range (emb (Bunch K) _)
  same (a : Op (Far.Const L)) : emb (Bunch K) _ (Bunch.incl (i a)) = ofFEmb (σ.comp (CoverField.closure L).sqConst) a

namespace ClosureSquareData
attribute [instance] world sheaves places tensor complete products exact consts points

variable (M : ClosureSquareData i)

instance wild : Wild M.k := ⟨Bunch K, fun c => (M.mem _).2 ⟨c, rfl⟩⟩

variable {F : CoverField L} [IsCover F] {R : Type} [OpField R] [Consts K R] [Serves K R] (c : Change (Op F.sqConsts.lin) (Op F.Sq) K R)

structure CompositumEmbedding where
  (s t : ℝ)
  ψ : Bunch R →ₒ Op M.Ω
  const (a : Bunch K) : ψ (emb _ _ a) = emb _ _ a
  same (x : Op F.Sq) : ψ (Bunch.incl (c.hom x)) = ofFEmb ((M.σ.comp (toClosure F)).comp (turn F s t)) x
  range (x : Op M.Ω) : square F M.k M.σ x.graph ↔ x ∈ Set.range ψ

theorem exists_guest (gen : Generates (Sum.elim (emb K R) c.hom)) (e : ∀ a, c.hom (ofFEmb F.sqConst a) = emb K R (i a)) (s t) : ∃ E : M.CompositumEmbedding c, E.s = s ∧ E.t = t := by
  obtain ⟨ψ, a, b⟩ := exists_extension (c.trans Bunch.change) (generates_bunch gen) ((M.hosts.isGeneric.restrict F).turn s t) (emb (Bunch K) (Op M.Ω)) M.wild.mem fun a => by
    obtain ⟨b, k⟩ : ∃ b, ofFEmb F.sqConst b = emb _ _ a := (range_graph_iff F.sqConst).1 ((const_iff _).2 ⟨a, rfl⟩)
    refine (congrArg (emb (Bunch K) (Op M.Ω) <| Bunch.incl ·) (show c.j a = i b from (emb K R).injective (by rw [← c.const, ← k, e]))).trans ((M.same b).trans (Op.graph_inj.1 ?_))
    simp only [← k, graph_ofFEmb]
    rw [SitedFieldEmbedding.comp_apply _ (turn ..), turn_const (F.sqConst.range_self _)]
    exact congrArg (M.σ ·) ((toClosure_leg₁ F _).trans (congrArg ((CoverField.closure L).leg₁ ·) ((CoverField.closure L).incl.isometry.injective (.trans (b := F.incl (F.const b.graph)) (SubField.incl_inclusion ..) (by simp))))).symm
  refine ⟨⟨s, t, ψ, a, b, fun x => ⟨fun m => ?_, ?_⟩⟩, rfl, rfl⟩
  · have k (y) : (ψ.comp (ofOp _)).toSitedFieldEmbedding.range (ψ y).graph := (SitedFieldEmbedding.range_apply _).2 ⟨(toOp _ y).graph, by rw [OpHom.toFEmb_graph, OpHom.comp_apply, ofOp_toOp]⟩
    have le {N : Lin} [Tensor N] [Complete N] [Products N] (τ : SitedFieldEmbedding N M.Ω) (h : ∀ x, ∃ y, ψ y = ofFEmb τ x) : τ.range ≤ (ψ.comp (ofOp _)).toSitedFieldEmbedding.range :=
      OpHom.toFEmb_ofFEmb τ ▸ range_le _ fun x => (h x).elim fun y e => e ▸ k y
    obtain ⟨y, e⟩ : ∃ y, ofFEmb _ y = x := (range_graph_iff _).1 ((sup_le (M.k.range_incl.ge.trans (le _ fun x => ((M.mem _).1 ((const_iff _).2 ⟨x, rfl⟩)).elim
      fun y e => ⟨_, (a y).trans e⟩)) (le _ fun x => ⟨_, (b (ofFEmb (turn F (-t) (-s)) x)).trans (Op.graph_inj.1 <| by
        simp only [graph_ofFEmb]; exact congrArg (M.σ.comp (toClosure F) ·) (turn_turn _))⟩) : square F M.k M.σ ≤ _) m)
    exact ⟨ofOp _ y, by rwa [OpHom.ofFEmb_toFEmb] at e⟩
  rintro ⟨y, rfl⟩
  exact generates_bunch gen ψ _ (Sum.rec (fun x => SubField.sup_left ((M.mem _).2 ⟨x, (a x).symm⟩))
    fun s => SubField.sup_right ((SitedFieldEmbedding.range_apply _).2 ⟨turn F _ t s.graph, (graph_ofFEmb (.comp _ (turn ..)) s).symm.trans (congrArg _ (b s).symm)⟩)) y

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [T2Space G] (z : Zone (Weil L) G) {rows shared : Set Site}
  (count : (rows ∪ shared).Countable) (apart : Disjoint rows shared)

abbrev ground : Ground := (M.hosts.banded z).ground count apart

abbrev tame : (M.ground z count apart).Tame tripleUltrafilter := trueTame M.hosts z count apart tripleUltrafilter

namespace CompositumEmbedding
variable {M c} (E : M.CompositumEmbedding c) {𝓣 : F.Two} {Y : Set (Op F.lin)} {B : Diagonal.Base 𝓣 Y} (Λ : (thin c B).Layout)

abbrev σ : SitedFieldEmbedding F.Sq M.Ω := (M.σ.comp (toClosure F)).comp (turn F E.s E.t)

omit [IsCover F] [Serves K R] in
theorem generic : IsGeneric M.k E.σ := (M.hosts.isGeneric.restrict F).turn ..

omit [Serves K R] in
theorem seqs_eq : E.generic.seqs tripleUltrafilter = M.hosts.isGeneric.inner F tripleUltrafilter := (M.hosts.isGeneric.restrict F).seqs_turn ..

local notation "𝔅" => M.ground z count apart

theorem exists_terms (J) {v x} (h : Λ.pads.IsSample v x) : ∃ a : I → Op M.Ω, limHom (B := 𝔅) (placed E.ψ J) x = UltraPower.mk tripleUltrafilter a ∧ (∀ q, a q ∈ (M.hosts.banded z).ring) ∧
    ∀ ⦃r : ℚ⦄ ⦃T γ : ℝ⦄, 0 < r → v ≤ ((r : ℝ), (r : ℝ)) → 0 < T → γ ∈ Set.Ioo 0 1 → 6 * r * (max E.s E.t).exp / scale L < γ ^ 2 * T → ∀ᶠ q in tripleUltrafilter, M.hosts.isGeneric.Small T (28 * γ) (a q).graph := by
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
  refine ⟨_, limHom_mk .., fun q => ?_, fun r T γ r0 le T0 g lt => ?_⟩
  · rw [comb_eq, map_sum]
    refine sum_mem fun l _ => ?_
    obtain ⟨a, b, k, e⟩ := conj (ofFEmb (F.flows (time L q.1) (time L q.1)) (B.cells.e (q.2.2, q.2.2))) ((Λ.u q).inj l) (Λ.pads.V q v * x q l)
    rw [Pads.pad, mul_assoc, ← map_mul]; rw [flow] at e
    exact e ▸ mul_mem (mul_mem (FormsAsCovers.Bound.Base.const_mem le_top k.1) (pad_mem B (M.hosts.leg_mem z) ..)) (FormsAsCovers.Bound.Base.const_mem le_top k.2)
  have t := ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).mono_left Nat.hyperfilter_le_atTop).const_mul (r : ℝ)
  simp only [mul_zero, mul_one_div] at t
  refine (thin c B).eventually (((t.eventually_le_const one_pos).and ((t.const_mul (6 * T)).eventually_le_const ((mul_zero _).trans_lt (sub_pos.2 lt)))).mono fun N k => .of_forall fun _ =>
    (eventually_low M.hosts.isGeneric B ((toClosure F).comp F.swap) (finer_const _ <| const_swapped ·) (fun b _ => (sight_finer _ b _).trans (sight_swapped ..)) (t := r / (N + 1))
      (s := E.s + time L N) (s' := E.t + time L N) (by positivity) (mod_cast k.1) T0 g.1 g.2 (le_trans (le_of_eq ?_) (le_sub_iff_add_le.1 k.2))).mono ?_)
  · rw [max_add_add_right, Real.exp_add, eq_div_of_mul_eq scale_pos.ne' (exp_time N)]; push_cast; field_simp; ring
  rintro _ small q rfl - rfl
  choose a b k e using fun l => conj (ofFEmb (F.flows (time L q.1) (time L q.1)) (B.cells.pad (q.2.2, q.2.2) ((r / (q.1 + 1) : ℚ), (r / (q.1 + 1) : ℚ))))
    ((Λ.u q).inj l) (c.j (B.cells.V (shrink q.1 v)) * x q l)
  refine small ⟨_, a, b, 1, ((thin c B).n_mul q).2.trans_eq' (congrArg _ (c.j.rank_map _)), k, ?_⟩
  rw [comb_eq, map_sum]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [Pi.one_apply, one_smul, ← flow, e]
  exact congrArg _ (term q l ((shrink_mono _ le).trans_eq (by simp [shrink, div_eq_inv_mul]))).symm

def host (U : Subgroup G) (fix : ∀ g ∈ U, ∀ x : Op M.Ω, square F M.k M.σ x.graph → (M.hosts.banded z).act g x = x) : Host (M.tame z count apart) Λ.twin where
  ψ := E.ψ
  consts := congrArg RingHom.range (RingHom.ext (E.const · |>.symm))
  splits := ((M.hosts.banded z).splits count apart).at (tendsto_stage.mono_right Nat.hyperfilter_le_atTop)
  bezout x := let ⟨a, u, _, l, e⟩ := (M.hosts.banded z).exists_columns x
    ⟨_, (M.mem _).1 ((const_iff _).2 ⟨a, rfl⟩), u, u.2, ((OpHom.rank_map ..).trans l).le, e⟩
  tame {u} m := ((range_graph_iff (M.hosts.isGeneric.whole tripleUltrafilter).incl (y := ultraproductOpHom tripleUltrafilter u)).1 ((SubField.range_incl _).ge
    ((M.hosts.isGeneric.isBounded_whole tripleUltrafilter).const_le ⟨_, inferInstance, fun q => (M.mem _).2 (m q), (graph_ultraproductOpHom ..).symm⟩))).imp
      fun _ e => (congrArg (toUltra tripleUltrafilter) e).trans (toUltra_ultraproductOpHom ..)
  group := U
  fixed x g m := fix g m _ ((E.range _).2 ⟨x, rfl⟩)
  sample J v x s := by
    obtain ⟨a, e, mem, small⟩ := E.exists_terms z count apart Λ J s
    refine ⟨⟨a, (Ground.mem_seqs _).2 mem, e.symm⟩, ((range_graph_iff (M.hosts.isGeneric.whole tripleUltrafilter).incl (y := ultraproductOpHom tripleUltrafilter a)).1 ((SubField.range_incl _).ge
      (M.hosts.isGeneric.seqs_iff.2 fun ε p => ?_))).imp fun _ k => (congrArg (toUltra tripleUltrafilter) k).trans ((toUltra_ultraproductOpHom ..).trans e.symm)⟩
    obtain ⟨⟨γ, pos, g⟩, r, l⟩ := And.intro (exists_between (lt_min one_pos (show 0 < ε / 28 by positivity))) (exists_rat_gt (max 0 (max v.1 v.2)))
    simp only [lt_min_iff, max_lt_iff] at g l
    obtain ⟨T, T0, lt⟩ := ((eventually_gt_atTop 0).and ((tendsto_id.const_mul_atTop (pow_pos pos 2)).eventually_gt_atTop (6 * r * (max E.s E.t).exp / scale L))).exists
    exact ⟨T, .mono (δ := 28 * γ) (by linarith) le_rfl ⟨T0, _, (graph_ultraproductOpHom ..).symm, small (mod_cast l.1) ⟨l.2.1.le, l.2.2.le⟩ T0 ⟨pos, g.1⟩ lt⟩⟩
  narrow J ε p := by
    obtain ⟨γ, pos, g⟩ := exists_between (lt_min one_pos (show 0 < ε / 170 by positivity))
    rw [lt_min_iff] at g
    obtain ⟨r, r0, l⟩ := exists_rat_btwn (div_pos (mul_pos (show 0 < γ ^ 2 * γ / 6 by positivity) (scale_pos (L := L))) (max E.s E.t).exp_pos)
    rw [lt_div_iff₀ (Real.exp_pos _)] at l
    filter_upwards [Ioc_mem_nhdsGT r0] with t le x s
    obtain ⟨a, e, mem, small⟩ := E.exists_terms z count apart Λ J s
    refine ⟨⟨a, (Ground.mem_seqs _).2 mem⟩, e, fun m => ((norm_hom _ x).symm.trans (congrArg norm e)).trans_le <| le_of_tendsto_of_tendsto (UltraPower.tendsto_rank tripleUltrafilter a)
      ((tendsto_depth (B := 𝔅) m a).add_const ε) ((small (mod_cast r0) ⟨le.2, le.2⟩ pos ⟨pos, g.1⟩ ((div_lt_iff₀ scale_pos).2 (by linarith))).mono fun q k => ?_)⟩
    have := M.hosts.norm_le z pos (by positivity) ⟨_, mem q⟩ k m
    refine le_trans this (le_trans ?_ (add_le_add ((M.hosts.banded z).ground_depth count apart m ⟨_, mem q⟩).ge le_rfl))
    rw [add_assoc]; exact add_le_add le_rfl (by linarith [div_le_self (show 0 ≤ 2 * γ by positivity) (le_add_of_nonneg_left m.cast_nonneg : (1 : ℝ) ≤ m + 1)])

end FormsAsCovers.Summit.Prime.Yoneda.ClosureSquareData.CompositumEmbedding
