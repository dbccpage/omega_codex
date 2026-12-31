import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.Matrices.ConcreteModel.ParameterFractions
import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.Matrices.Heights

noncomputable section
namespace FormsAsCovers.Summit.Prime.Yoneda
open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Laurent Grand Grand.Variety Filter Topology Powers FormsAsCovers.Near Model Closed
open Grand.Limit (Divisors)
open OpHom (ofFEmb)
open Maass FormsAsCovers.Near.Diagonal
open Fintype (card)

local notation "I" => ℕ × ℕ × ℕ

variable {L : Lin} [World L] [Arith L] {F : CoverField L} [IsCover F] {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [T2Space G] (z : Zone (Weil L) G)
  {rows shared : Set Site} (count : (rows ∪ shared).Countable) (apart : Disjoint rows shared) {𝓣 : F.Two} {S : Set (Op F.lin)} {B : Diagonal.Base 𝓣 S}

theorem exists_consts {Ω : Lin} [Tensor Ω] [Complete Ω] [Products Ω] {k : SubField Ω} [Grand.Volume.Exact k] {x : Op (FieldUltrapower tripleUltrafilter Ω)} (m : k.upow tripleUltrafilter x.graph) :
    ∃ c : I → Op Ω, (∀ q, k (c q).graph) ∧ ultraproductOpHom tripleUltrafilter c = x := by
  obtain ⟨X, _, m, e⟩ := m
  choose Z eq using fun q => k.exists_incl (m q)
  obtain ⟨y, rfl⟩ := (range_graph_iff (SitedFieldEmbedding.uprod tripleUltrafilter fun _ => k.incl) (y := x)).1 ((SitedFieldEmbedding.range_apply _).2 ⟨ulim tripleUltrafilter Z, by simpa only [SitedFieldEmbedding.uprod_ultralimit, eq] using e⟩)
  obtain ⟨y, rfl⟩ := ultraproductOpHom_surjective _ y
  exact ⟨(ofFEmb k.incl <| y ·), fun _ => (Grand.Volume.const_iff _).2 ⟨_, rfl⟩, Op.graph_inj.1 (by simp only [graph_ultraproductOpHom, graph_ofFEmb, SitedFieldEmbedding.uprod_ultralimit])⟩

namespace ClosureSquareData.CompositumEmbedding
variable {K R : Type} [OpField K] [OpField R] [Consts K R] [Serves K R] {i : Op (Far.Const L) →ₒ K} {M : ClosureSquareData i} {c : Change (Op F.sqConsts.lin) (Op F.Sq) K R} (E : M.CompositumEmbedding c)
  (Λ : (thin c B).Layout)

local notation "𝔅" => M.ground z count apart

theorem exists_small (J) {v x} (h : Λ.pads.IsSample v x) : ∃ a : I → Op M.Ω, limHom (B := 𝔅) (placed E.ψ J) x = UltraPower.mk tripleUltrafilter a ∧
    ∀ ⦃r : ℚ⦄ ⦃T γ : ℝ⦄, 0 < r → v ≤ ((r : ℝ), (r : ℝ)) → 0 < T → γ ∈ Set.Ioo 0 1 → 6 * r / scale L < γ ^ 2 * T → ∀ᶠ q in tripleUltrafilter, E.generic.Small T (28 * γ) (a q).graph := by
  obtain ⟨x, rfl⟩ := h
  have const (a : K) : M.k (E.ψ (Bunch.of (emb K R a))).graph := (M.mem _).2 ⟨a, (E.const a).symm⟩
  have conj (s) (u w : K) : ∃ a b : Op M.Ω, (M.k a.graph ∧ M.k b.graph) ∧ a * ofFEmb E.σ s * b = placed (B := 𝔅) E.ψ J (emb K R u * c.hom s * emb K R w) := by
    obtain ⟨θ, e⟩ := Bunch.exists_conj (K := K) J fun _ => c.hom s
    refine ⟨_, _, ⟨const (QuaternionForms.move J u * θ), const (θ⁻¹.1 * QuaternionForms.move J w)⟩, ?_⟩
    rw [← E.same, ← map_mul, ← map_mul]
    refine congrArg E.ψ (show emb K R _ * QuaternionForms.move head (c.hom s) * emb K R _ = QuaternionForms.moveHom J _ from ?_)
    simp only [map_mul, QuaternionForms.map_move J (emb K R) (OpHom.map_smul' _), QuaternionForms.moveHom_apply, ← e 0, mul_assoc]
  have term (q : I) (l) {w} (le : shrink q.1 v ≤ w) : Λ.pads.pad q v l * emb K R (x q l) =
      emb K R ((Λ.u q).inj l) * flowed c q.1 (B.cells.pad (q.2.2, q.2.2) w) * emb K R (c.j (B.cells.V (shrink q.1 v)) * x q l) := by
    rw [map_mul (emb K R) _ (x q l), ← flowed_emb c q.1 (B.cells.V _), ← mul_assoc _ _ (emb K R (x q l)),
      mul_assoc _ (flowed c q.1 (B.cells.pad ..)), ← map_mul (flowed c q.1), Cells.pad, mul_assoc (B.cells.e _), ← map_mul,
      B.seed.nested le, map_mul (flowed c q.1) (B.cells.e _), flowed_emb]
    exact congrArg (· * _) (mul_assoc ..)
  refine ⟨_, limHom_mk .., fun r T γ r0 le T0 g lt => ?_⟩
  have t := ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).mono_left Nat.hyperfilter_le_atTop).const_mul (r : ℝ)
  simp only [mul_zero, mul_one_div] at t
  refine (thin c B).eventually (((t.eventually_le_const one_pos).and ((t.const_mul (6 * T)).eventually_le_const ((mul_zero _).trans_lt (sub_pos.2 lt)))).mono fun N k => .of_forall fun _ =>
    (eventually_small E.generic B (t := r / (N + 1)) (s := time L N) (by positivity) (mod_cast k.1) T0 g.1 g.2 (le_trans (le_of_eq ?_) (le_sub_iff_add_le.1 k.2))).mono ?_)
  · rw [eq_div_of_mul_eq scale_pos.ne' (exp_time N)]; push_cast; field_simp; ring
  rintro _ small q rfl - rfl
  choose a b k e using fun l => conj (ofFEmb (F.flows (time L q.1) (time L q.1)) (B.cells.pad (q.2.2, q.2.2) ((r / (q.1 + 1) : ℚ), (r / (q.1 + 1) : ℚ))))
    ((Λ.u q).inj l) (c.j (B.cells.V (shrink q.1 v)) * x q l)
  refine small ⟨_, a, b, 1, ((thin c B).n_mul q).2.trans_eq' (congrArg _ (c.j.rank_map _)), k, ?_⟩
  rw [comb_eq, map_sum]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [Pi.one_apply, one_smul, e]
  exact congrArg _ (term q l ((shrink_mono _ le).trans_eq (by simp [shrink, div_eq_inv_mul]))).symm

end ClosureSquareData.CompositumEmbedding

variable (L) in
def height (m : ℕ) : ℕ := ⌊6 * (m + 2) ^ 2 / scale L⌋₊ + 1

namespace IsBase
variable {z count apart} {P P' : Type} {d d' : ℕ} [FormsAsCovers.Graph.Meets d P] [Divisors P'] {X : Model P' d'} {Y : X.Over} {K : (convex P').Convex} {W : Counted P} {H : Marked F W} {A : W.Atlas}
  {pull : (P → ℝ) → P' → ℝ} {f : A.model.Lower X pull} {h : IsBase H B A} {U : ConstantCompositum (toFn H f Y)} {Λ : (thin U.change B).Layout} {dom : ∀ v, pull (poles H v) ∈ Deg K}
  {i : Op (Far.Const L) →ₒ Y.C} {M : ClosureSquareData i} {E : M.CompositumEmbedding U.change} {inf : rows.Infinite} {ρ : Type} [Fintype ρ] [DecidableEq ρ] {deg : ρ → Deg K} {o : Deg K} {V : Y.Mod K}
  {flat : Model.Over.Flat fun _ => V} {k : Deg K → ℕ} {R : ∀ a : Deg K, Grand.Limit.IsConvex a.1 → (h.sites U Λ dom E z count apart inf).Row flat (a + o) (k a)}
  (Φ : (Sites.inner R).Folding deg) {ε : ℝ}

local notation "𝐍" => IsBase.sites h U Λ dom E z count apart inf
local notation "𝐀" => ClosureSquareData.tame M z count apart
local notation "𝐠" => ContainsCurveConstants.isGeneric (ClosureSquareData.hosts M)
local notation "𝐢" => ofFEmb (SubField.incl (IsGeneric.whole tripleUltrafilter 𝐠))

def Settled {u : Deg K} (cv : Grand.Limit.IsConvex u.1) (n : ℕ) (r : ℝ) : Prop := ∀ i,
  Model.dim V (deg i + o + (h.baseComparison₂ U Λ dom).deg (n, n)) < (r + QuaternionForms.Mx.rk (R _ (Φ.isConvex i)).P) * n ^ 2 ∧
  Model.dim V (deg i + u + o + (h.baseComparison₂ U Λ dom).deg (n, n)) < (r + QuaternionForms.Mx.rk (R (deg i + u) ((Φ.isConvex i).add cv)).P) * n ^ 2

theorem eventually_settled {u : Deg K} (cv : Grand.Limit.IsConvex u.1) (p : 0 < ε) : ∀ᶠ n in atTop, Settled Φ cv n ε :=
  have k (a c) := ((((R a c).generates.tendsto_dim (R a c).1.1).eventually_lt_const (lt_add_of_pos_left _ p)).and (eventually_gt_atTop 0)).mono
    fun n l => (div_lt_iff₀ (pow_pos (Nat.cast_pos.2 l.2) 2)).1 l.1
  eventually_all.2 fun _ => (k ..).and (k ..)

theorem of_consts {x} {u : I → Op M.Ω} (e : (𝐀).ι x = UltraPower.mk tripleUltrafilter u) (m : ∀ q, u q ∈ (M.ground z count apart).consts) : M.k.upow tripleUltrafilter (𝐢 x).graph := by
  rw [show 𝐢 x = ultraproductOpHom tripleUltrafilter u from (toUltra tripleUltrafilter).injective (e.trans (toUltra_ultraproductOpHom ..).symm)]; exact ⟨_, inferInstance, fun q => (M.mem _).2 (m q), (graph_ultraproductOpHom ..).symm⟩

theorem constant_mem (c) : M.k.upow tripleUltrafilter (𝐢 ((𝐍).constant c)).graph := by
  obtain ⟨c, rfl⟩ := mk₃_surjective c
  exact of_consts (((𝐍).ι_constant _).trans ((congrArg _ (emb_mk₃ c)).trans (limHom_mk ..))) fun _ => Host.mem_consts (S := Λ.exchange) (E.host z count apart Λ (M.group F z) fun _ => id) ..

def plain : AddSubgroup (Op (𝐀).L) := letI Z := (h.outer U Λ dom (M := M) z count apart inf)ᶜ
  .closure {y | ∃ a ∈ Sites.polar Φ, ∃ b c, Lies Zᶜ b ∧ Lies Zᶜ c ∧ (𝐍).constant b * a * (𝐍).constant c = y}

theorem exists_outer {c : Up Y.C} (l : Lies (h.outer U Λ dom (M := M) z count apart inf)ᶜᶜ c) : ∃ u : I → Y.C,
    (∀ q, Lies (h.outer U Λ dom (M := M) z count apart inf) (emb _ U.F (u q))) ∧ (𝐀).ι ((𝐍).constant c) = (𝐍).Φ (mk₃ fun q => emb _ U.F (u q)) := by
  obtain ⟨u, rfl⟩ := mk₃_surjective c
  obtain ⟨T, sub, few, l⟩ := (l.mono (compl_compl _).le).exists_countable
  obtain ⟨g, fix, on⟩ := Free.exists_into few (Nominal.lies u) (h.baseComparison₂ U Λ dom).free
  exact ⟨g • u, fun q => (emb _ U.F).lies_iff.2 ((on.apply q).mono (Set.union_subset (Set.inter_subset_left.trans sub) free_outer)), by rw [Sites.ι_constant, ← emb_mk₃]; exact congrArg _ (congrArg _ ((l.fixed fix).symm.trans (smul_mk₃ g u)))⟩

section
variable {u : Deg K} (cv : Grand.Limit.IsConvex u.1) (u0 : 0 ≤ u.1)
  (inj : ∀ i, ∃ W : Matrix (Fin ((Sites.inner R).n (deg i))) (Fin ((Sites.inner R).n (deg i + u))) (Op (M.tame z count apart).L), W * (Sites.inner R).act (deg i) (deg i + u) 1 = (Sites.inner R).act _ _ 1)
  (one : ∀ i, k (deg i) ≤ 1 ∧ k (deg i + u) ≤ 1)
include cv u0 inj one

theorem low_of_polar {m n : ℕ} (p : 0 < n) (s : Settled Φ cv n (m + 2)⁻¹) {x t} (mem : Φ.IsPolar u x t) :
    E.generic.Low tripleUltrafilter (height L m * n) (522 * card ρ ^ 2 / (m + 2)) (𝐢 x).graph := by
  let ψ := (RingEquiv.ofBijective (toUltra (Ω := M.Ω) tripleUltrafilter) ⟨OpHom.injective _, (UltraPower.mk_surjective _).forall.2 fun a => ⟨_, toUltra_ultraproductOpHom _ a⟩⟩).symm
  have e (x) : ψ.toRingHom ((𝐀).ι x) = 𝐢 x := RingEquiv.symm_apply_apply ..
  have pos : (0 : ℝ) < height L m * n := by unfold height; positivity
  have low := low_polar Φ (h := E.generic) ψ.toRingHom cv u0 inj (δ := 28 * (m + 2 : ℝ)⁻¹) (n := n) (r := (m + 2 : ℚ)⁻¹) pos (by positivity) (by positivity) (one · |>.1) (one · |>.2)
    (fun c => by rw [← Sites.ι_constant, e]; exact constant_mem c) (fun c => e _ ▸ let ⟨_, e, m⟩ := (𝐍).κ_mem c; of_consts e m) (fun y m' => by
      obtain ⟨u, k, small⟩ := E.exists_small z count apart Λ (h.placing U Λ dom (C := M.ground z count apart) inf).J m'
      rw [show ψ.toRingHom ((𝐍).Φ y) = ultraproductOpHom tripleUltrafilter u from (RingEquiv.symm_apply_eq _).2 (k.trans (toUltra_ultraproductOpHom ..).symm)]
      refine ⟨pos, _, (graph_ultraproductOpHom ..).symm, small (mod_cast p) le_rfl pos ⟨by positivity, inv_lt_one_of_one_lt₀ (by linarith [m.cast_nonneg (α := ℝ)])⟩ ?_⟩
      have l := Nat.lt_floor_add_one (6 * (m + 2) ^ 2 / scale L)
      have := scale_pos (L := L)
      rw [height]; push_cast; generalize ⌊6 * (m + 2 : ℝ) ^ 2 / scale L⌋₊ = t at l; field_simp at l ⊢; exact l) (fun i => by rw [Rat.cast_natCast, area_diag n.cast_nonneg]; push_cast; exact (s i).1)
    (fun i => by rw [Rat.cast_natCast, area_diag n.cast_nonneg]; push_cast; exact (s i).2) mem
  rw [e] at low; exact low.mono (le_of_eq (by push_cast; ring)) le_rfl

theorem polar_inner {x t} (mem : Φ.IsPolar u x t) : (𝐠).inner F tripleUltrafilter (𝐢 x).graph := E.seqs_eq.le <| E.generic.seqs_iff.2 fun ε p => by
  obtain ⟨m, l⟩ := exists_nat_ge (522 * card ρ ^ 2 / ε)
  obtain ⟨n, z, t⟩ := ((eventually_gt_atTop 0).and (eventually_settled Φ cv (ε := (m + 2)⁻¹) (by positivity))).exists
  exact ⟨_, (low_of_polar Φ cv u0 inj one z t mem).mono ((div_le_comm₀ (by positivity) p).2 (by linarith)) le_rfl⟩

end

theorem low_plain (inj : Sites.Injects R) (one : ∀ i, k (deg i) ≤ 1 ∧ k (deg i + (h.baseComparison₂ U Λ dom).deg 1) ≤ 1) {m n : ℕ} (p : 0 < n)
    (s : Settled Φ ((h.baseComparison₂ U Λ dom).isConvex zero_le_one) n (m + 2)⁻¹) {x} (mem : x ∈ plain Φ) : E.generic.Low tripleUltrafilter (height L m * n) (522 * card ρ ^ 2 / (m + 2)) (𝐢 x).graph := by
  have pos : (0 : ℝ) < height L m * n := by unfold height; positivity
  obtain ⟨_, ⟨_, t⟩, a, b, rfl⟩ := Sites.exists_conj (Z := (h.outer U Λ dom (M := M) z count apart inf)ᶜ) Φ inj
    (fun t m n => n ((h.placing U Λ dom (C := M.ground z count apart) inf).rest t m)) (Set.disjoint_compl_right_iff_subset.2 free_outer)
    (fun c l => let ⟨_, l, e⟩ := exists_outer (E := E) l; lies_of_outer l e) mem
  rw [map_mul, map_mul]
  exact (((IsGeneric.Low.const pos (constant_mem a)).mul (low_of_polar Φ _ ((h.baseComparison₂ U Λ dom).nonneg zero_le_one) (inj _ <| Φ.isConvex ·) one p s t)).mul
    (.const pos (constant_mem b))).mono (le_of_eq (by ring)) le_rfl

theorem exists_low (inj : Sites.Injects R) (one : ∀ i, k (deg i) ≤ 1 ∧ k (deg i + (h.baseComparison₂ U Λ dom).deg 1) ≤ 1) {w : ℕ} (z : 0 < w) (p : 0 < ε) : letI m := ⌈522 * card ρ ^ 2 / ε⌉₊
    ∃ g : ℕ, (Settled Φ ((h.baseComparison₂ U Λ dom).isConvex zero_le_one) w (m + 2)⁻¹ → g ≤ height L m) ∧ ∀ x ∈ plain Φ, E.generic.Low tripleUltrafilter (g * w) ε (𝐢 x).graph := by
  have l : 522 * card ρ ^ 2 / (⌈522 * card ρ ^ 2 / ε⌉₊ + 2) ≤ ε := (div_le_comm₀ (by positivity) p).2 (by linarith [Nat.le_ceil (522 * card ρ ^ 2 / ε)])
  generalize ⌈522 * card ρ ^ 2 / ε⌉₊ = m at l
  by_cases s : Settled Φ ((h.baseComparison₂ U Λ dom).isConvex zero_le_one) w (m + 2)⁻¹
  · exact ⟨_, fun _ => le_rfl, fun x k => (low_plain Φ inj one z s k).mono l le_rfl⟩
  obtain ⟨n, p, t⟩ := ((eventually_gt_atTop 0).and (eventually_settled Φ ((h.baseComparison₂ U Λ dom).isConvex zero_le_one) (ε := (m + 2)⁻¹) (by positivity))).exists
  exact ⟨height L m * n, (absurd · s), fun x k => (low_plain Φ inj one p t k).mono l (mod_cast Nat.le_mul_of_pos_right _ z)⟩

theorem exists_constant {x} (m : M.k.upow tripleUltrafilter (𝐢 x).graph) (l : Lies rowsᶜ x) : ∃ c, Lies (h.outer U Λ dom (M := M) z count apart inf)ᶜᶜ c ∧ (𝐍).constant c = x := by
  obtain ⟨c, m, e⟩ := exists_consts m
  replace e : (𝐀).ι x = UltraPower.mk tripleUltrafilter c := (congrArg (toUltra tripleUltrafilter) e.symm).trans (toUltra_ultraproductOpHom ..)
  obtain ⟨g, fix, off⟩ := Lies.exists_copy ((𝐀).ι.lies_iff.2 l) (count.mono Set.subset_union_left) (Nominal.lies c)
  let p := h.placing U Λ dom (C := M.ground z count apart) inf
  have (q : I) : ∃ u : Y.C, Lies (p.J ⁻¹' (bunch ⁻¹' rowsᶜ)) u ∧ placed (B := M.ground z count apart) E.ψ p.J (emb _ U.F u) = g • c q := by
    obtain ⟨b, e⟩ := (M.mem _).1 (m q)
    replace e := (map_smul _ g b).trans (congrArg _ e)
    obtain ⟨S, sub, few, fix⟩ := (emb (Bunch Y.C) (Op M.Ω)).lies_iff.1 ((congrArg (Lies rowsᶜ) e).mpr (off.apply q))
    obtain ⟨u, l, k⟩ := exists_moved ((Bunch.lies_of (X := Y.C) few fix).mono ((Set.preimage_mono sub).trans (Set.image_preimage_eq_of_subset p.onto).ge))
    exact ⟨u, l, (congrArg E.ψ (QuaternionForms.map_move _ (emb _ U.F) (OpHom.map_smul' _) _).symm).trans ((E.const _).trans ((congrArg _ k).trans e))⟩
  choose u on k using this
  refine ⟨mk₃ u, (lies_mk₃ on).mono (compl_compl _).ge, (𝐀).ι.injective ?_⟩
  rw [Sites.ι_constant, emb_mk₃, ← fix, e, UltraPower.smul_mk]; exact (limHom_mk ..).trans (congrArg _ (funext k))

variable [IsChain Y deg] {H₀ : W.Holds 𝓣} {e₀ : (toFn H f Y).j = (toFn (marked H₀) f Y).j} (Γ : h.Line U Λ dom H₀ e₀)

variable (wide : ∀ i j (s : ℕ × ℕ × ℕ → Y.Ring), (∀ q, s q ∈ Y.all.sec ↑(deg i + (h.baseComparison₂ U Λ dom).deg 1 - deg j)) → Y.seq s ∈ Y.wideSec ↑(deg i + (h.baseComparison₂ U Λ dom).deg 1 - deg j))

theorem constant_level {c} (l : Lies (h.outer U Λ dom (M := M) z count apart inf)ᶜᶜ c) : (𝐍).constant c ∈ Sites.level Γ.1 Φ 0 := by
  obtain ⟨u, l, e⟩ := exists_outer (E := E) l
  choose c k using fun q => UltraPower.mk_surjective late (u q)
  refine mem_level Φ Γ ?_ l e
  rw [show poles (marked H₀) (↑(0 : ℕ), ↑(0 : ℕ)) = 0 from funext (by simp [poles])]
  exact (Model.Over.nearby_sec (Y := f.under Y) (l := tripleUltrafilter.1) (.of_forall fun q => (f.under Y).const_mem_sec (c q))).congr fun q =>
    ((Model.Over.fn_const ..).trans (congrArg _ (k q))).trans ((U.along _ e₀).const _).symm

def HasConstants {Ω' : Type} [OpField Ω'] {ψ : U.F →ₒ Ω'} (Γ : Standard Λ.exchange ψ (h.baseComparison₂ U Λ dom).reserved) : Prop :=
  ∀ ⦃c⦄, Lies (h.outer U Λ dom (M := M) z count apart inf)ᶜᶜ c → (𝐍).constant c ∈ Sites.level Γ Φ 0

include wide

theorem plain_level {Ω' : Type} [OpField Ω'] {ψ : U.F →ₒ Ω'} (Γ : Standard Λ.exchange ψ (h.baseComparison₂ U Λ dom).reserved) (const : HasConstants Φ Γ) {x} (m : x ∈ plain Φ) : x ∈ Sites.level Γ Φ 4 := by
  refine (AddSubgroup.closure_le _).2 ?_ m
  rintro _ ⟨a, ⟨s, k⟩, b, c, p, q, rfl⟩
  refine Sites.level_mul (D := 2) (Sites.level_mul (D := 1) (Sites.level_mono _ _ (Nat.zero_le _) (const p)) (Sites.polar_level k fun i j => ?_))
    (Sites.level_mono _ _ (Nat.zero_le _) (const q))
  rw [add_sub_add_right_eq_sub, ← add_sub_right_comm]
  exact wide i j _ (add_sub_add_right_eq_sub (deg i + (h.baseComparison₂ U Λ dom).deg 1) _ o ▸ ((k i j).1.isFree (h.baseComparison₂ U Λ dom) o).mem)

theorem exists_built {C s b c : ℕ} {Ω' : Type} [OpField Ω'] {ψ : U.F →ₒ Ω'} (Γ : Standard Λ.exchange ψ (h.baseComparison₂ U Λ dom).reserved) (div : Divided Φ Γ ε C ∧ HasConstants Φ Γ)
    (p : 0 ≤ ε) (pos : 0 < s) (four : 4 ≤ C) {Z : (𝐀).L.Sub Unit} (m : FormsAsCovers.Labels.Built (words (plain Φ ∪
    {x | Lies rowsᶜ x ∧ ∃ y, 𝐢 x = ultraproductOpHom tripleUltrafilter y ∧ ∀ᶠ j in tripleUltrafilter, Spanned M.k E.σ s ![y j]}) b) c Z) :
    ∃ T : (𝐀).L.Sub Unit, FormsAsCovers.Labels.Built (Sites.level Γ Φ (2 ^ b * (C * s))) c T ∧ dist Z T ≤ 5 * (4 ^ b * ε) * (3 ^ c - 1) := by
  refine built_of_isFrac (isFrac_words (Sites.level_mono Γ Φ) Sites.level_mul p ?_ b) (by positivity) m
  rintro x (m | ⟨l, y, e, k⟩)
  · exact fun _ _ => ⟨1, .of_fixed smul_one, by simpa, ⟨1, Φ.fold.map_one ▸ Sites.fold_level .., by simpa⟩, x, Sites.level_mono _ _ (four.trans (Nat.le_mul_of_pos_right _ pos)) (plain_level Φ wide Γ div.2 m), by simpa⟩
  exact div.1 pos l ((congrArg (toUltra tripleUltrafilter) e).trans (toUltra_ultraproductOpHom ..)) k

end FormsAsCovers.Summit.Prime.Yoneda.IsBase
