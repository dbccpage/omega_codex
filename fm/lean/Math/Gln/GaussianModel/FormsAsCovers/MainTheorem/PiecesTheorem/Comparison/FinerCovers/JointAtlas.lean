import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.Comparison.FinerBases.LineOfAnotherBase
import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.Matrices.ConcreteModel.CommonBase

set_option synthInstance.maxSize 1024
noncomputable section
namespace FormsAsCovers.Summit.Prime.Yoneda
open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Laurent QuaternionForms Grand Grand.Variety Filter Topology Powers FormsAsCovers.Near FormsAsCovers.Near.Diagonal Model Model.Over Closed
open Grand.Limit (Divisors)
open OpHom (ofFEmb)
open scoped Grand.Volume
open Fintype (card)
open FormsAsCovers.Cover.ClassField (sqMap)

local notation "I" => ℕ × ℕ × ℕ
variable {L : Lin} [World L] [Arith L] {F F' : CoverField L} {P P' P₁ : Type} {d d' : ℕ} [FormsAsCovers.Graph.Meets d P] [FormsAsCovers.Graph.Meets 1 P₁] [Divisors P'] {X : Model P' d'} {W : Counted P}
  {W' : Counted P₁} {𝓣 : F.Two} {𝓣' : F'.Two} {S : Set (Op F.lin)} {S' : Set (Op F'.lin)} {H : W.Holds 𝓣} {H' : W'.Holds 𝓣'} {B : Diagonal.Base 𝓣 S} {B' : Diagonal.Base 𝓣' S'} {A : W.Atlas}
  {A' : W'.Atlas} {r : Fin 2 → ℚ} {Y : X.Over} {i : Op (Far.Const L) →ₒ Y.C} {M : ClosureSquareData i} {pull : (P → ℝ) → P' → ℝ} {f : A.model.Lower X pull} {K : (convex P').Convex}

theorem exists_halved (𝓣 : F.Two) (j) (t : ℚ) : ∃ x : ℕ → InvertibleMatrixClass F.Sq, 𝓣.isUnits_sq.Agrees (-(t • Pi.single j 1)) (x · |>.rep) := by
  have := 𝓣.isUnits_sq.agrees_rep (-(t • Pi.single j 1)); exact ⟨_, this⟩

variable (H A) in
def AbsorbsPowersOfHalf : Prop := ∀ j (t : ℚ), Absorbs (marked H) A (t • H.half j) (exists_halved 𝓣 j t).choose

variable (H) in
theorem eventually_absorbsPowersOfHalf : ∀ᶠ A in W.aligned, AbsorbsPowersOfHalf H A := by
  classical
  refine ⟨fun _ => Finset.univ.image H.half, (eventually_all.2 fun j => eventually_countable_forall.2 fun t : ℚ => eventually_matrices (W := W) (ψ := t • H.half j)
    (a := fun i => ofFEmb H.emb (Volume.ofMap ((exists_halved 𝓣 j t).choose i).rep.1)) ?_).mono fun A k m j t =>
      have m := Submodule.smul_mem _ t (m 0 _ (Finset.mem_image_of_mem _ (Finset.mem_univ j))); ⟨0, m, k j t 0 m⟩⟩
  convert H.mono (exists_halved 𝓣 j t).choose_spec using 1
  rw [map_neg, map_rat_smul, Source.Holds.half, smul_neg]

variable (H' B) in
theorem eventually_joins (le : F.field ≤ F'.field) (pos : ∀ j, 0 < r j) : ∀ᶠ A' in W'.aligned, AbsorbsPowersOfHalf (H'.restrict le 𝓣) A' ∧
    ∀ {S'} {B' : Diagonal.Base 𝓣' S'}, IsBase ((marked H').flow r) B' A' → IsBase ((marked (H'.restrict le 𝓣)).flow r) B A' :=
  (eventually_absorbsPowersOfHalf _).and (Counted.aligned_le ((eventually_suits _ B (scales_flow (H'.restrict le 𝓣) pos)).mono fun _ s _ _ h => ⟨s, h.units, h.big⟩))

theorem flows_sqMap (le : F.field ≤ F'.field) (s t) {ι : Type} [Finite ι] (X : F.Sq.Sub ι) : F'.flows s t (sqMap le X) = sqMap le (F.flows s t X) := by
  refine range_le_of_legs (σ := .id F.Sq) (E := .equalizer ((F'.flows s t).comp (sqMap le)) ((sqMap le).comp (F.flows s t))) (fun b _ _ A => ?_) ((SitedFieldEmbedding.id F.Sq).range_self X)
  have k (F : CoverField L) {ι : Type} [Finite ι] (A : F.lin.Sub ι) : F.flows s t (leg F b A) = leg F b (F.flow (cond b s t) A) := by cases b <;> simp [leg]
  change F'.flows s t (finer le (leg F b A)) = finer le (F.flows s t (leg F b A))
  rw [finer_leg, k, k, finer_leg]; exact congrArg _ (F'.incl.isometry.injective (by simp))

variable [IsCover F] [IsCover F'] (N : FinerBase H' B' A' r Y M) {U : ConstantCompositum (toFn ((marked H).flow r) f Y)} (E : M.CompositumEmbedding U.change)

variable (B) in
structure Joint where
  le : F.field ≤ F'.field
  base : IsBase ((marked (H'.restrict le 𝓣)).flow r) B A'
  j : U.F →ₒ N.U.F
  const (a : Y.C) : j (emb _ _ a) = emb N.side.toOver.C _ a
  same (x) : j (U.hom x) = N.U.hom (ofFEmb (sqMap le) x)
  placed (J x) : N.guest.ψ (Bunch.of (QuaternionForms.move J (j x))) = E.ψ (Bunch.of (QuaternionForms.move J x))

theorem nonempty_joint {le : F.field ≤ F'.field} (base : IsBase ((marked (H'.restrict le 𝓣)).flow r) B A') (s : E.s = .log (r 0)) (t : E.t = .log (r 1)) : Nonempty (Joint B N E) :=
  let ⟨j, a, b, c⟩ := E.exists_into N.guest le U.generates (N.times.1.trans s.symm) (N.times.2.trans t.symm); ⟨le, base, j, a, b, c⟩

namespace FinerBase
variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [T2Space G] {z : Zone (Weil L) G} {rows shared : Set Site} {count : (rows ∪ shared).Countable}
  {apart : Disjoint rows shared} (s : (M.ground z count apart).SplitsAt tripleUltrafilter) (J : Site ↪ Site)

abbrev ring := s.ring.comap (limHom (B := M.ground z count apart) (placed N.guest.ψ J))

abbrev toLocal : N.ring s J →+* s.ring := (limHom (B := M.ground z count apart) (placed N.guest.ψ J)).restrict _ _ fun _ => id

variable {s} in
theorem hasPower {Λ : Type} [OpField Λ] {loc : s.ring →+* Λ} {ρ : (M.hosts.banded z).ring →+* Op M.Ω} (h : IsPowerOf loc ρ) : (N.isGuest.boxed ρ).HasPower (loc.comp (N.toLocal s J)) :=
  (N.isBezout count apart head).hasPower (N.isGuest.boxed ρ).le h <| by
    obtain ⟨S, h, e⟩ := N.exists_exchange_line_psi_eq z count apart
    rw [← e]; exact h.exists_conj (Y := N.toOver) J

end FinerBase

namespace Joint

variable {N E} (𝒥 : Joint B N E) (Λ : (thin U.change B).Layout)

theorem ι_hom (x) : N.U.ι (𝒥.j (U.hom x)) = (toFn ((marked (H'.restrict 𝒥.le 𝓣)).flow r) (Hom.refl A'.model).lower N.side.toOver).hom x := by
  rw [𝒥.same, N.U.same]
  refine congrArg (N.toOver.embed <| N.toOver.change.hom <| emb (Op W'.Ω) W'.F ·)
    (show ofFEmb ((marked H').flow r).emb (ofFEmb (sqMap 𝒥.le) x) = ofFEmb ((marked (H'.restrict 𝒥.le 𝓣)).flow r).emb x from Op.graph_inj.1 ?_)
  rw [graph_ofFEmb, graph_ofFEmb, graph_ofFEmb]; exact congrArg (H'.emb ·) (flows_sqMap 𝒥.le _ _ x.graph)

abbrev uncovered : ConstantCompositum (toFn ((marked (H'.restrict 𝒥.le 𝓣)).flow r) (Hom.refl A'.model).lower N.side.toOver) :=
  ⟨U.F, N.U.ι.comp 𝒥.j, U.hom, fun a => (congrArg N.U.ι (𝒥.const a)).trans (N.U.const a), 𝒥.ι_hom, U.generates, U.j, DFunLike.ext _ _ fun a =>
    (emb N.toOver.C N.toOver.Fn).injective <| (Change.const _ a).symm.trans <| (𝒥.ι_hom _).symm.trans <|
      (congrArg N.U.ι ((congrArg 𝒥.j (U.change.const a)).trans (𝒥.const _))).trans (N.U.const _)⟩

abbrev finerBaseComparison₂ : NearSectionPair (Y := N.toOver) N.K Λ.exchange := Thin.Layout.comparisonOfPacking (Y := N.toOver) Λ N.degrees (ι := N.U.ι.comp 𝒥.j) 𝒥.uncovered.const (𝒥.base.hasNearSectionPacking_base 𝒥.uncovered)

theorem isLine : (𝒥.finerBaseComparison₂ Λ).IsLine N.flat ∧ (𝒥.finerBaseComparison₂ Λ).IsEven N.flat :=
  (show (𝒥.finerBaseComparison₂ Λ).HasPencils from 𝒥.base.lowPencils 𝒥.uncovered Λ N.low).isLine N.flat N.big N.base.big N.tidy N.fair N.size

variable (h : IsBase ((marked H).flow r) B A) (dom : ∀ v, pull (poles ((marked H).flow r) v) ∈ Deg K) (R : (𝒥.finerBaseComparison₂ Λ).Trivial N.flat)

abbrev plane : Plane Λ.exchange (N.U.ι.comp 𝒥.j) (h.baseComparison₂ U Λ dom).reserved :=
  NearSectionPair.Trivial.wider (Y := Y) (side := N.lowSide) (T := h.baseComparison₂ U Λ dom) R (𝒥.isLine Λ).2 rfl 𝒥.j N.U.ι fun _ => rfl

set_option maxHeartbeats 800000 in
theorem hasPencils (fixes : ∀ s, Fixes B s) (a : AbsorbsPowersOfHalf H A) (b : AbsorbsPowersOfHalf (H'.restrict 𝒥.le 𝓣) A') : Plane.HasPencils (T := h.baseComparison₂ U Λ dom) (𝒥.plane Λ h dom R) :=
  h.wider_hasPencils (side := N.lowSide) U Λ dom R _ rfl rfl N.base.big _ _ _ fun j t p => by
    have t0 := (Rat.cast_pos (K := ℝ)).2 p
    specialize a j (t * r j); specialize b j (t * r j)
    rw [mul_smul] at a b
    have ⟨n, mem, _⟩ := b
    refine ⟨_, n, ⟨_, mem⟩, a.hasMatrices (scales_flow H N.pos) fixes, fun v => .trans ?_ (congrArg _ (Val.map_rat (W'.val v) t (((marked H').flow r).half j)).symm),
      ((b.hasMatrices (scales_flow _ N.pos) fixes).tendsto n mem N.toOver).congr fun _ => (𝒥.ι_hom _).symm⟩
    change poles ((marked H').flow r) (axis j t) v = _
    generalize (marked H').flow r = H; fin_cases j <;> simp [poles, axis, mul_max_of_nonneg _ _ t0.le, max_comm]

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [T2Space G] {z : Zone (Weil L) G} {ρ : (M.hosts.banded z).ring →+* Op M.Ω}

set_option maxHeartbeats 800000 in
theorem exists_scalar_compatible_reduction {μ x χ θ} {D : P₁ → ℝ} (fixes : ∀ s, Fixes B' s) (bal : M.hosts.Balances ρ B' μ) (μ0 : 0 < μ) (kills : M.hosts.Kills ρ x) (absorbs : Absorbs (marked H') A' χ x)
    {y : Subring.center N.toOver.Ring} (unit : IsUnit y) (sec : y.1 ∈ N.toOver.all.sec (poles (marked H') θ - D)) (θ0 : 0 ≤ θ) (le : ∀ p, 0 ≤ D p ∧ -W'.val p χ ≤ D p) :
    letI Γ := 𝒥.plane Λ h dom R; letI u := (θ.1 / r 0, θ.2 / r 1); ∃ w, Γ.Scalar (T := h.baseComparison₂ U Λ dom) u (N.toOver.steady y) w ∧ (∀ V, Γ.Commutes (T := h.baseComparison₂ U Λ dom) V u w) ∧
      ∀ C : Reduction (Up N.U.F), (N.isGuest.boxed ρ).HasPower C.ρ → ∀ δ > 2 * |u.2 - μ / r 1|, Γ.MatchesCellLattice (T := h.baseComparison₂ U Λ dom) C (N.toOver.steady y) u (μ / r 1) δ :=
  have k := N.isBoxed fixes bal μ0 kills absorbs unit sec θ0 le
  (NearSectionPair.Trivial.exists_wider (Y := Y) (side := N.lowSide) (T := h.baseComparison₂ U Λ dom) R _ rfl 𝒥.j N.U.ι _ k.nonneg unit k.mem).imp fun _ l =>
    ⟨l.2.1, l.2.2, fun _ power _ => NearSectionPair.Trivial.comparison_change_exchange (Y := Y) (side := N.lowSide) (T := h.baseComparison₂ U Λ dom) R _ rfl 𝒥.j (fun _ => rfl) rfl k power⟩

set_option maxHeartbeats 800000 in
theorem reduces {rows shared : Set Site} {count : (rows ∪ shared).Countable} {apart : Disjoint rows shared} {𝓐 : (M.ground z count apart).Tame tripleUltrafilter} (host : Host 𝓐 Λ.exchange.toTwin)
    (e : host.ψ = E.ψ) (p : Placing _ (h.baseComparison₂ U Λ dom)) {Ω : Type} [OpField Ω] {loc : host.splits.ring →+* Ω} (power : IsPowerOf loc ρ) {c m} (below : (M.hosts.banded z).Below c m (‖ρ ·‖)) :
    (host.sites p).Reduces (T := h.baseComparison₂ U Λ dom) (𝒥.plane Λ h dom R) (N.hasPower p.J power).reduction := by
  have same (x) : limHom (B := M.ground z count apart) (Yoneda.placed N.guest.ψ p.J) (up 𝒥.j x) = limHom (Yoneda.placed host.ψ p.J) x := by
    obtain ⟨x, rfl⟩ := mk₃_surjective x
    rw [up_mk, limHom_mk, limHom_mk, e]; exact congrArg _ (funext fun _ => 𝒥.placed ..)
  refine ⟨fun {x} m => Set.mem_of_eq_of_mem (s := (host.splits.ring : Set _)) (same x) (host.splits.mem_ring.2 ((host.sites p).mem_ring.1 m)), fun k ε pos => ?_⟩
  obtain ⟨⟨cell, le⟩, δ, δ0, small⟩ := And.intro (exists_corank_le power below) (exists_pos_mul_lt pos |c|)
  refine ((host.sites p).narrow cell k δ0).mono fun t narrow a x sample large val => ?_
  have eq (i j) := (congrArg _ (congrFun₂ val i j)).trans (same (a i j))
  specialize le (x.map (N.toLocal host.splits p.J)) fun i j => Set.mem_of_eq_of_mem (eq i j) (host.sample p.J (sample i j)).1
  replace narrow := (narrow m a sample large).trans_eq (congrArg Mx.rk (Matrix.ext (N := (x.map (N.toLocal host.splits p.J)).map (host.splits.loc cell m))
    fun i j => congrArg (cell.loc m) (eq i j).symm))
  rw [Fintype.card_fin] at le
  exact sub_le_comm.1 (le.trans ((mul_le_mul_of_nonneg_left (sub_le_comm.1 narrow) (abs_nonneg c)).trans small.le))

end Joint
end FormsAsCovers.Summit.Prime.Yoneda
