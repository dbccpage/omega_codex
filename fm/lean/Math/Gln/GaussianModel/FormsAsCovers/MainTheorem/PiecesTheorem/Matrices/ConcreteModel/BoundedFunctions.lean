import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.Matrices.ConcreteModel.ShallowSubspaces
import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.Matrices.Global.BoundedSubspaces

noncomputable section
namespace FormsAsCovers.Summit.Prime.Yoneda
open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Laurent QuaternionForms Grand Grand.Variety Filter Topology Powers FormsAsCovers.Near Model Model.Over Closed
open Grand.Limit (Divisors)
open OpHom (ofFEmb)
open Submodule (span)

local notation "I" => ℕ × ℕ × ℕ

namespace IsBase

theorem exists_parts {L Ω : Lin} [World L] [Arith L] {F : CoverField L} [IsCover F] [Tensor Ω] [Complete Ω] [Products Ω] {k : SubField Ω} [Grand.Volume.Exact k] {σ : SitedFieldEmbedding F.Sq Ω} (g : IsGeneric k σ)
    (s t) {J} (e : g.seqs tripleUltrafilter = J) {y : I → Op Ω} (m : J (ultraproductOpHom tripleUltrafilter y).graph) {ε : ℝ} (p : 0 < ε) : ∃ (C : ℝ) (a b : I → Op Ω), ∀ᶠ q in tripleUltrafilter,
      Spanned k ((σ.comp (turn F 0 0)).comp (turn F s t)) (C * 1) ![a q, b q] ∧ 1 - ε ≤ ‖b q‖ ∧ ‖y q * b q - a q‖ ≤ ε := by
  rw [← e, ← g.seqs_turn tripleUltrafilter 0 0, ← (g.turn 0 0).seqs_turn tripleUltrafilter s t, graph_ultraproductOpHom] at m
  obtain ⟨C, k⟩ := (isBounded tripleUltrafilter (fun _ => (g.turn 0 0).turn s t) fun _ => one_pos).ratio (x := y) m ε p
  obtain ⟨a, k⟩ := k.choice
  exact ⟨C, a, k.choice⟩

theorem ratio_le {J K : Type} [OpField J] [OpField K] (φ : J →+* K) {x a b a' b' c t : K} {ε : ℝ} {ξ α β γ τ} (ex : φ ξ = x) (ea : φ α = a') (eb : φ β = b') (ec : φ γ = c) (et : φ τ = t)
    (u : IsUnit c) (v : IsUnit t) (comm : Commute a t) (large : 1 - ε / 3 ≤ ‖b‖) (p : ‖x * b - a‖ ≤ ε / 3)
    (q : ‖a * c - a'‖ ≤ ε / 3) (r : ‖b * t - b'‖ ≤ ε / 3) : 1 - ε ≤ ‖β * γ‖ ∧ ‖ξ * (β * γ) - τ * α‖ ≤ ε := by
  rw [← norm_hom φ, ← norm_hom φ (_ - _)]; simp only [map_sub, map_mul, ex, ea, eb, ec, et]
  refine ⟨by linarith [add_le_norm_mul b' c, add_le_norm_mul b t, isUnit_iff_rank.1 u, isUnit_iff_rank.1 v, norm_sub_norm_le (b * t) b', (norm_nonneg _).trans p], ?_⟩
  grw [show x * (b' * c) - t * a' = (x * b - a) * (t * c) + t * (a * c - a') - x * ((b * t - b') * c) by rw [sub_mul, comm.left_comm]; noncomm_ring, norm_sub_le, norm_add_le,
    Laurent.rank_mul_le_left (_ - a), Laurent.rank_mul_le_right t, Laurent.rank_mul_le_right x, Laurent.rank_mul_le_left _ c]; linarith

theorem exists_terms_of {Ω : Lin} [Tensor Ω] [Complete Ω] [Products Ω] {k₀ k₁ : SubField Ω} [Grand.Volume.Exact k₀] (h : HasProducts (k₀ ⊔ k₁)) {x}
    (m : (k₀ ⊔ k₁).upow tripleUltrafilter (Op.graph x)) : ∃ c : I → Op Ω, (∀ q, (k₀ ⊔ k₁) (c q).graph) ∧ ultraproductOpHom tripleUltrafilter c = x := by
  have := h.lin
  obtain ⟨X, _, m, e⟩ := m
  choose Z eq using fun q => (k₀ ⊔ k₁).exists_incl (m q)
  obtain ⟨y, rfl⟩ := (range_graph_iff (SitedFieldEmbedding.uprod tripleUltrafilter fun _ => (k₀ ⊔ k₁).incl) (y := x)).1 ((SitedFieldEmbedding.range_apply _).2 ⟨Maass.ulim tripleUltrafilter Z, by simpa only [SitedFieldEmbedding.uprod_ultralimit, eq] using e⟩)
  obtain ⟨y, rfl⟩ := ultraproductOpHom_surjective _ y
  exact ⟨(ofFEmb (k₀ ⊔ k₁).incl <| y ·), fun _ => graph_ofFEmb (k₀ ⊔ k₁).incl _ ▸ (k₀ ⊔ k₁).incl_mem _, Op.graph_inj.1 (by simp only [graph_ultraproductOpHom, graph_ofFEmb, SitedFieldEmbedding.uprod_ultralimit])⟩

variable {L : Lin} [World L] [Arith L] {F : CoverField L} [IsCover F] {P P' : Type} {d d' : ℕ} [FormsAsCovers.Graph.Meets d P] [Divisors P'] {X : Model P' d'} {Y : X.Over} {K : (convex P').Convex}
  {𝓣 : F.Two} {S : Set (Op F.lin)} {W : Counted P} {H : Marked F W} {H₀ : W.Holds 𝓣} {r : Fin 2 → ℚ} {B : Diagonal.Base 𝓣 S} {A : W.Atlas} {pull : (P → ℝ) → P' → ℝ}
  {f : A.model.Lower X pull} {ε : ℝ} (h : IsBase H B A) (U : ConstantCompositum (toFn H f Y)) (Λ : (thin U.change B).Layout) (dom : ∀ v, pull (poles H v) ∈ Deg K) {i : Op (Far.Const L) →ₒ Y.C}
  {M : ClosureSquareData i} (E : M.CompositumEmbedding U.change) {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [T2Space G] (z : Zone (Weil L) G) {rows shared : Set Site}
  (count : (rows ∪ shared).Countable) (apart : Disjoint rows shared) (inf : rows.Infinite)

variable {J : Site ↪ Site} (all : Function.Surjective J)

local notation "𝚽" => limHom (B := ClosureSquareData.ground M z count apart) (placed (ClosureSquareData.CompositumEmbedding.ψ E) J)
local notation "𝐠" => ContainsCurveConstants.isGeneric (ClosureSquareData.hosts M)
local notation "𝐉" => IsGeneric.inner F tripleUltrafilter 𝐠

theorem onto {C : Ground} (inf : C.rows.Infinite) : Function.Surjective (h.placing U Λ dom inf).J := Subtype.prop (p := fun p : Placing C _ => Function.Surjective p.J) _

include all in
theorem exists_down : ∃ j : Op (𝐉).lin →+* Up U.F, ∀ x, toUltra tripleUltrafilter (ofFEmb (𝐉).incl x) = 𝚽 (j x) := by
  have (x : Op (𝐉).lin) : ∃ u, 𝚽 u = toUltra tripleUltrafilter (ofFEmb (𝐉).incl x) := by
    obtain ⟨y, m, e⟩ := exists_terms_of (Grand.Volume.Exact.hasProducts M.k le_sup_left) ((graph_ofFEmb (𝐉).incl x).symm ▸ (isBounded tripleUltrafilter (fun _ => (𝐠).restrict F) fun _ => one_pos).le ((𝐉).incl_mem x.graph))
    have this (q : I) : ∃ u, placed (B := M.ground z count apart) E.ψ J u = y q := by
      obtain ⟨u, e⟩ := (E.range _).1 (m q)
      obtain ⟨u, rfl⟩ := Bunch.of.surjective u
      obtain ⟨v, -, rfl⟩ := exists_moved ((Nominal.lies u).mono (Set.image_univ_of_surjective all).ge)
      exact ⟨v, e⟩
    choose u k using this
    exact ⟨mk₃ u, (limHom_mk ..).trans (by rw [← e, toUltra_ultraproductOpHom]; exact congrArg _ (funext k))⟩
  choose j e using this
  have inj := (AddMonoidHomClass.isometry_of_norm _ (norm_hom 𝚽)).injective
  exact ⟨.mk' ⟨⟨j, inj (by simp only [e, map_one])⟩, fun _ _ => inj (by simp only [e, map_mul])⟩ fun _ _ => inj (by simp only [MonoidHom.coe_mk, OneHom.coe_mk, e, map_add]), (e · |>.symm)⟩

variable (scales : H.Scales H₀ r) (div : ∀ ε > 0, ∃ C, Divides H₀ A ε C) (Γ : Subring (Up U.F)) (wide : ∀ v x, up U.ι x ∈ (f.under Y).wideSec (poles H v) → x ∈ Γ)
include h all scales div wide

set_option maxHeartbeats 800000 in
theorem exists_ratio {s : ℝ} {y : I → Op M.Ω} (small : ∀ᶠ q in tripleUltrafilter, Spanned M.k ((E.σ.comp (turn F 0 0)).comp (turn F (-.log (r 0)) (-.log (r 1)))) s ![y q]) (p : 0 < ε) {T : Set Site}
    (few : T.Countable) : ∃ a b, (∀ c ∈ [a, b], (𝐉) c.graph ∧ ∃ u ∈ Γ, 𝚽 u = toUltra tripleUltrafilter c) ∧ IsUnit (toUltra tripleUltrafilter b) ∧ Lies Tᶜ (toUltra tripleUltrafilter b) ∧
      ‖UltraPower.mk tripleUltrafilter y * toUltra tripleUltrafilter b - toUltra tripleUltrafilter a‖ ≤ ε := by
  classical
  obtain ⟨⟨n, m⟩, ⟨C, div⟩, t, lt⟩ := And.intro h.units (And.intro (div ε p) (exists_nat_gt (max s 0)))
  replace m (j) : H₀.half j ∈ (A.piece n).V := (Submodule.smul_mem_iff _ (scales.pos j).ne').1 (scales.half j ▸ m j)
  obtain ⟨V, a, b, lim, mem, near⟩ := div (f.under Y) n m t (Nat.cast_pos.1 ((le_max_right s 0).trans_lt lt)) ((E.generic.turn 0 0).turn ..) (small.mono fun _ k => k.mono (le_sup_left.trans lt.le)) T few
  refine ⟨ultraproductOpHom tripleUltrafilter a, ultraproductOpHom tripleUltrafilter b, List.forall_mem_map (l := [a, b]).2 fun c i => ⟨?_, ?_⟩, ?_⟩
  · exact E.seqs_eq.le ((E.generic.seqs_turn tripleUltrafilter 0 0).le (((E.generic.turn 0 0).seqs_turn ..).le (mem c i).1))
  swap
  · simp only [toUltra_ultraproductOpHom, ← map_mul, ← map_sub]
    refine ⟨isUnit_iff_rank.2 (tendsto_nhds_unique_of_eventuallyEq (UltraPower.tendsto_rank ..) tendsto_const_nhds (near.mono fun _ k => isUnit_iff_rank.1 k.1)), ?_,
      le_of_tendsto (UltraPower.tendsto_rank ..) (near.mono fun _ k => k.2.2)⟩
    rw [← UltraPower.mk_congr _ (near.mono fun j k => show (if Lies Tᶜ (b j) then b j else 0) = b j from ite_eq_left k.2.1)]
    exact UltraPower.lies_mk _ fun j => by split; exacts [‹_›, .of_fixed smul_zero]
  obtain ⟨u, k⟩ := Eventually.choice <| (mem c i).2.mono fun q ⟨γ, m⟩ => E.exists_pull (T := .univ) (fun t _ => all t) (x := c q)
    (V := (V q).image (ofFEmb (F.flows (-.log (r 0)) (-.log (r 1))))) (g := γ) (Nominal.lies _) <| by
      rw [Finset.coe_image, Set.image_image]; exact Submodule.span_mono (Set.image_congr fun _ _ => Op.graph_inj.1 (by simp)).le m
  generalize C * t = D at lim
  have q : IsPolytope ((D : ℝ) • bothPoles H₀ m) := by convert isPolytope_poles (marked H₀) m D.cast_nonneg D.cast_nonneg; ext; simp [bothPoles, mul_add]
  have pos (j) := (Rat.cast_pos (K := ℝ)).2 (scales.pos j)
  refine ⟨mk₃ u, wide (D / r 0, D / r 1) _ ?_, (limHom_mk ..).trans ((UltraPower.mk_congr _ (k.mono fun _ => And.left)).trans (toUltra_ultraproductOpHom ..).symm)⟩
  rw [scales.poles_eq, div_mul_cancel₀ _ (pos 0).ne', div_mul_cancel₀ _ (pos 1).ne', show poles (marked H₀) (D, D) = ((D : ℝ) • bothPoles H₀ m) ∘ A.model.val n from
    funext fun p => (mul_add ..).symm.trans (congrArg _ (Fin.sum_univ_two fun j => max (W.val p (H₀.half j)) 0).symm)]
  refine (mem_wideSec (Y := f.under Y) (A.model.isConvex q)).2 ⟨_, (up_mk U.ι u).symm, fun N v => ?_⟩
  rw [mem_map]
  filter_upwards [k, lim.eventually (Free.eventually_copy ((f.under Y).eventually_nearby (n := n) q v))] with j ⟨_, _, γ, m⟩ all
  refine all γ⁻¹ _ (map_span U.ι U.const (Set.forall_mem_image.2 (Finset.forall_mem_image.2 fun s m => ⟨_, ⟨_, ⟨_, ⟨s, m, rfl⟩, rfl⟩, rfl⟩,
    (Y.embed.map_smul' ..).trans (congrArg _ (.trans ?_ (U.same _).symm))⟩)) m)
  exact congrArg (fun x => Y.embed (Y.change.hom (f.change.hom x))) ((scales.hom _).trans (congrArg H₀.hom (Op.graph_inj.1 (by simp)))).symm

set_option maxHeartbeats 800000 in
theorem exists_fraction {j : Op (𝐉).lin →+* Up U.F} (e : ∀ x, toUltra tripleUltrafilter (ofFEmb (𝐉).incl x) = 𝚽 (j x)) (x : Op (𝐉).lin) (p : 0 < ε) :
    ∃ a b : Op (𝐉).lin, j a ∈ Γ ∧ j b ∈ Γ ∧ 1 - ε ≤ ‖b‖ ∧ ‖x * b - a‖ ≤ ε := by
  have inj := (AddMonoidHomClass.isometry_of_norm _ (norm_hom 𝚽)).injective
  have lift {c u} (m : (𝐉) c.graph) (k : 𝚽 u = toUltra tripleUltrafilter c) : ∃ x, j x = u :=
    let ⟨x, l⟩ := (range_graph_iff (𝐉).incl (y := c)).1 ((SubField.range_incl _).ge m); ⟨x, inj ((e x).symm.trans ((congrArg (toUltra tripleUltrafilter) l).trans k.symm))⟩
  obtain ⟨y, val⟩ := ultraproductOpHom_surjective tripleUltrafilter (ofFEmb (𝐉).incl x)
  have δ := div_pos p three_pos
  have mem : (𝐉) (ultraproductOpHom tripleUltrafilter y).graph := (congrArg (𝐉 <| Op.graph ·) val).mpr ((congrArg (𝐉 ·) (graph_ofFEmb (𝐉).incl x)).mpr ((𝐉).incl_mem x.graph))
  obtain ⟨C, a, b, k⟩ := exists_parts E.generic (-.log (r 0)) (-.log (r 1)) E.seqs_eq mem δ
  obtain ⟨T, few, on⟩ := exists_lies (UltraPower.mk tripleUltrafilter a)
  have part (l : Fin 2) := k.mono fun q k => show Spanned M.k _ (C * 1) ![![a q, b q] l] from k.1.imp fun _ => .imp fun _ k => ⟨k.1, k.2.1, k.2.2.1, k.2.2.2.1, Fin.forall_fin_one.2 (k.2.2.2.2 l)⟩
  obtain ⟨a', c, m, c0, -, first⟩ := h.exists_ratio U E z count apart all scales div Γ wide (y := a) (part 0) δ few
  obtain ⟨b', t, n, t0, off, second⟩ := h.exists_ratio U E z count apart all scales div Γ wide (y := b) (part 1) δ few
  have down (c) (m : (𝐉) (Op.graph c) ∧ ∃ u ∈ Γ, 𝚽 u = toUltra tripleUltrafilter c) : ∃ x, j x ∈ Γ ∧ ((𝚽).comp j) x = toUltra tripleUltrafilter c := by
    obtain ⟨u, r, k⟩ := m.2
    obtain ⟨x, l⟩ := lift m.1 k
    exact ⟨x, by rw [RingHom.comp_apply, l]; exact ⟨r, k⟩⟩
  obtain ⟨α, mα, eα⟩ := down _ (m a' (.head _))
  obtain ⟨γ, mγ, eγ⟩ := down _ (m c (.tail _ (.head _)))
  obtain ⟨β, mβ, eβ⟩ := down _ (n b' (.head _))
  obtain ⟨τ, mτ, eτ⟩ := down _ (n t (.tail _ (.head _)))
  refine ⟨τ * α, β * γ, by rw [j.map_mul]; exact Γ.mul_mem mτ mα, by rw [j.map_mul]; exact Γ.mul_mem mβ mγ, ?_⟩
  have large : 1 - ε / 3 ≤ ‖UltraPower.mk tripleUltrafilter b‖ := ge_of_tendsto (UltraPower.tendsto_rank ..) (k.mono fun _ k => k.2.1)
  have near : ‖UltraPower.mk tripleUltrafilter (y * b - a)‖ ≤ ε / 3 := le_of_tendsto (UltraPower.tendsto_rank ..) (k.mono fun _ k => k.2.2)
  have ex : ((𝚽).comp j) x = UltraPower.mk tripleUltrafilter y := by rw [RingHom.comp_apply, ← e, ← val, toUltra_ultraproductOpHom]
  rw [RingHom.map_sub, RingHom.map_mul] at near
  have key := ratio_le (J := Op (𝐉).lin) (K := UltraPower (Op M.Ω) tripleUltrafilter) ((𝚽).comp j) ex eα eβ eγ eτ c0 t0 (Apart.commute ⟨T, on, off⟩) large near first second
  exact key

end IsBase

namespace ClosureSquareData.CompositumEmbedding
variable {L : Lin} [World L] [Arith L] {F : CoverField L} [IsCover F] {K R : Type} [OpField K] [OpField R] [Consts K R] [Serves K R] {c : Change (Op F.sqConsts.lin) (Op F.Sq) K R}
  {i : Op (Far.Const L) →ₒ K} {M : ClosureSquareData i} (E : M.CompositumEmbedding c) {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [T2Space G] (z : Zone (Weil L) G)
  {rows shared : Set Site} (count : (rows ∪ shared).Countable) (apart : Disjoint rows shared) (J : Site ↪ Site)

theorem const_inner : ∀ x : Up K, ∃ a, M.hosts.isGeneric.inner F tripleUltrafilter (Op.graph a) ∧ limHom (B := M.ground z count apart) (placed E.ψ J) (emb _ (Up R) x) = toUltra tripleUltrafilter a :=
  mk₃_surjective.forall.2 fun c => by
  refine ⟨ultraproductOpHom tripleUltrafilter fun q => placed (B := M.ground z count apart) E.ψ J (emb _ _ (c q)), ?_, (congrArg _ (emb_mk₃ c)).trans ((limHom_mk ..).trans (toUltra_ultraproductOpHom ..).symm)⟩
  rw [graph_ultraproductOpHom]
  exact (isBounded tripleUltrafilter (fun _ => M.hosts.isGeneric.restrict F) fun _ => one_pos).const_le ⟨_, inferInstance, fun q => (M.mem _).2 ⟨Bunch.of (QuaternionForms.move _ (c q)),
    (E.const _).symm.trans (congrArg E.ψ (QuaternionForms.map_move _ (emb K R) (OpHom.map_smul' _) _))⟩, rfl⟩

theorem sample_inner {𝓣 : F.Two} {S} {B : Diagonal.Base 𝓣 S} (Λ : (thin c B).Layout) {v x} (m : Λ.pads.IsSample v x) :
    ∃ a, M.hosts.isGeneric.inner F tripleUltrafilter (Op.graph a) ∧ limHom (B := M.ground z count apart) (placed E.ψ J) x = toUltra tripleUltrafilter a := by
  obtain ⟨a, k, small⟩ := E.exists_small z count apart Λ J m
  refine ⟨ultraproductOpHom tripleUltrafilter a, E.seqs_eq.le (E.generic.seqs_iff.2 fun ε p => ?_), k.trans (toUltra_ultraproductOpHom ..).symm⟩
  obtain ⟨n, pos, big⟩ := ((eventually_gt_atTop 0).and (tendsto_square.eventually_ge_atTop v)).exists
  obtain ⟨γ, g, l⟩ := exists_between (lt_min one_pos (show 0 < ε / 28 by positivity))
  obtain ⟨T, T0, lt⟩ := ((eventually_gt_atTop 0).and ((tendsto_id.const_mul_atTop (pow_pos g 2)).eventually_gt_atTop (6 * (n : ℚ) / Diagonal.scale L))).exists
  rw [lt_min_iff] at l
  exact ⟨T, T0, _, (graph_ultraproductOpHom ..).symm, (small (r := n) (by positivity) (by simpa using big) T0 ⟨g, l.1⟩ lt).mono fun _ k => k.mono T0.le (by linarith)⟩

end FormsAsCovers.Summit.Prime.Yoneda.ClosureSquareData.CompositumEmbedding
