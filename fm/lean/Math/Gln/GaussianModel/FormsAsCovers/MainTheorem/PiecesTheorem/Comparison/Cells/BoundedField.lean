import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.Comparison.Cells.RoundAgreement
import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.Comparison.FinerCovers.Germs

noncomputable section
namespace FormsAsCovers.Summit.Prime.Yoneda
open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Laurent QuaternionForms Grand Grand.Variety Filter Topology Powers FormsAsCovers.Near FormsAsCovers.Near.Diagonal Model Model.Over Closed
open Grand.Limit (Divisors)
open OpHom (ofFEmb)
open scoped Grand.Volume

local notation "I" => ℕ × ℕ × ℕ
variable {L : Lin} [World L] [Arith L] {F F' : CoverField L} {P P' P₁ : Type} {d d' : ℕ} [FormsAsCovers.Graph.Meets d P] [FormsAsCovers.Graph.Meets 1 P₁] [Divisors P'] {X : Model P' d'} {W : Counted P}
  {W' : Counted P₁} {𝓣 : F.Two} {𝓣' : F'.Two} {S : Set (Op F.lin)} {S' : Set (Op F'.lin)} {H : W.Holds 𝓣} {H' : W'.Holds 𝓣'} {B : FormsAsCovers.Near.Diagonal.Base 𝓣 S} {B' : FormsAsCovers.Near.Diagonal.Base 𝓣' S'} {A : W.Atlas}
  {A' : W'.Atlas} {r : Fin 2 → ℚ} {Y : X.Over} {i : Op (Far.Const L) →ₒ Y.C} {M : ClosureSquareData i} {pull : (P → ℝ) → P' → ℝ} {f : A.model.Lower X pull} {K : (convex P').Convex}
  [IsCover F] [IsCover F'] {N : FinerBase H' B' A' r Y M} {U : ConstantCompositum (toFn ((marked H).flow r) f Y)} {E : M.CompositumEmbedding U.change} (𝒥 : Joint B N E) (Λ : (thin U.change B).Layout)
  (h : IsBase ((marked H).flow r) B A) (dom : ∀ v, pull (poles ((marked H).flow r) v) ∈ Deg K) (R : (𝒥.finerBaseComparison₂ Λ).Trivial N.flat) {G : Type} [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] [CompactSpace G] [T2Space G] (z : Zone (Weil L) G) {rows shared : Set Site} (count : (rows ∪ shared).Countable) (apart : Disjoint rows shared) (inf : rows.Infinite)

local notation "𝐠" => ContainsCurveConstants.isGeneric (ClosureSquareData.hosts M)

variable (M F') in
set_option backward.isDefEq.respectTransparency false in
abbrev ClosureSquareData.inner : (M.ground z count apart).Tame tripleUltrafilter := (M.hosts.banded z).tame count apart ((toUltra tripleUltrafilter).comp (ofFEmb ((𝐠).inner F' tripleUltrafilter).incl))
  (fun c m => ((range_graph_iff ((𝐠).inner F' tripleUltrafilter).incl (y := ultraproductOpHom tripleUltrafilter c)).1 ((SubField.range_incl _).ge
    (((𝐠).isBounded_inner F' tripleUltrafilter).const_le ⟨_, inferInstance, m, (graph_ultraproductOpHom ..).symm⟩))).imp fun _ e => (congrArg (toUltra tripleUltrafilter) e).trans (toUltra_ultraproductOpHom ..))
  fun {_ x} m e => ((M.tame z count apart).deep (x := ofFEmb (SubField.inclusion ((𝐠).inner_le F' tripleUltrafilter)) x) m
    ((congrArg (toUltra tripleUltrafilter) (Op.graph_inj.1 (by simp))).trans e)).trans_eq (congrArg _ (OpHom.rank_map ..))

omit [IsCover F] in
set_option backward.isDefEq.respectTransparency false in
theorem ClosureSquareData.inner_mem (x) : (M.inner F' z count apart).ι x ∈ Set.range (M.tame z count apart).ι :=
  ⟨ofFEmb (SubField.inclusion ((𝐠).inner_le F' tripleUltrafilter)) x, congrArg (toUltra tripleUltrafilter) (Op.graph_inj.1 (by simp))⟩

omit [IsCover F] in
set_option backward.isDefEq.respectTransparency false in
theorem ClosureSquareData.inner_spec : letI σ : SitedFieldEmbedding (M.inner F' z count apart).L (M.tame z count apart).L := SubField.inclusion ((𝐠).inner_le F' tripleUltrafilter)
    (∀ x, (M.tame z count apart).ι (ofFEmb σ x) = (M.inner F' z count apart).ι x) ∧ (∀ Z : (M.tame z count apart).L.Sub Unit, (𝐠).inner F' tripleUltrafilter (((𝐠).whole tripleUltrafilter).incl Z) → σ.range Z) ∧
      ∀ u : I → (M.ground z count apart).E, (∀ q, u q ∈ (M.ground z count apart).consts) → UltraPower.mk tripleUltrafilter u ∈ Set.range (M.inner F' z count apart).ι :=
  ⟨fun _ => congrArg (toUltra tripleUltrafilter) (Op.graph_inj.1 (by simp)), fun _ m => (SitedFieldEmbedding.range_apply _).2 (((SitedFieldEmbedding.range_apply _).1 ((SubField.range_incl _).ge m)).imp fun _ e =>
    ((𝐠).whole tripleUltrafilter).incl.eq_iff.1 ((SubField.incl_inclusion ..).trans e)), fun c m => ((range_graph_iff ((𝐠).inner F' tripleUltrafilter).incl (y := ultraproductOpHom tripleUltrafilter c)).1 ((SubField.range_incl _).ge
      (((𝐠).isBounded_inner F' tripleUltrafilter).const_le ⟨_, inferInstance, fun q => Wild.of_mem (k := M.k) (W := inferInstance) (m q), (graph_ultraproductOpHom ..).symm⟩))).imp fun _ e =>
        (congrArg (toUltra tripleUltrafilter) e).trans (toUltra_ultraproductOpHom ..)⟩

set_option quotPrecheck false in
local notation "𝚽" => limHom (B := M.ground z count apart) (Yoneda.placed N.guest.ψ (h.placing U Λ dom (C := M.ground z count apart) inf).J)

theorem IsBase.within (le : F.field ≤ F'.field) : (h.sites U Λ dom E z count apart inf).Within (M.inner F' z count apart) :=
  have down {x} : (∃ a, (𝐠).inner F tripleUltrafilter (Op.graph a) ∧ x = toUltra tripleUltrafilter a) → x ∈ Set.range (M.inner F' z count apart).ι := fun ⟨_, m, k⟩ =>
    ((range_graph_iff ((𝐠).inner F' tripleUltrafilter).incl).1 ((SubField.range_incl _).ge ((𝐠).inner_mono le tripleUltrafilter m))).imp fun _ e => (congrArg (toUltra tripleUltrafilter) e).trans k.symm
  ⟨fun c => down (E.const_inner z count apart _ c), fun m => down (E.sample_inner z count apart _ Λ m)⟩

set_option maxHeartbeats 1600000 in
theorem Joint.exists_holds (div : ∀ ε > 0, ∃ C, Divides H' A' ε C) (clears : (h.baseComparison₂ U Λ dom).Clears) : ∃ j : Op (M.inner F' z count apart).L →+* Up N.U.F,
    (∀ x, 𝚽 (j x) = (M.inner F' z count apart).ι x) ∧ (𝒥.plane Λ h dom R).Bounds j ∧ ∀ {o : Deg K} {V : Y.Mod K} {flat : Flat fun _ => V} {k : Deg K → ℕ}
      (Q : ∀ a : Deg K, Limit.IsConvex a.1 → (h.sites U Λ dom E z count apart inf).Row flat (a + o) (k a)), Sites.Holds (𝒥.plane Λ h dom R) Q j := by
  have onto := h.onto U Λ dom (C := M.ground z count apart) inf
  have within := h.within (E := E) Λ dom z count apart inf 𝒥.le
  obtain ⟨j, e⟩ := IsBase.exists_down N.U N.guest z count apart onto
  have down {x} : (h.sites U Λ dom E z count apart inf).Φ x ∈ Set.range (M.inner F' z count apart).ι → Yoneda.up 𝒥.j x ∈ j.range := fun ⟨a, k⟩ => by
    have := ((e a).symm.trans k).trans (𝒥.limHom_eq z count apart _ x).symm
    exact ⟨a, (AddMonoidHomClass.isometry_of_norm _ (norm_hom _)).injective this⟩
  have bounds : (𝒥.plane Λ h dom R).Bounds j := ⟨fun c => down (within.const c), fun m => down (within.sample m),
    fun x _ => N.base.exists_fraction N.U N.guest z count apart onto (scales_flow H' N.pos) div (𝒥.plane Λ h dom R).ring
      (fun v _ m => (eventually_ge_atTop v).mono fun _ l => (𝒥.plane Λ h dom R).mono l m) e x⟩
  exact ⟨j, (e · |>.symm), bounds, fun Q => Fibres.Finer.FibreRefinement.holds_of (Γ := 𝒥.plane Λ h dom R) (j := j) bounds clears (𝒥.limHom_eq z count apart _) within fun x => ⟨x, (e x).symm⟩⟩

set_option maxHeartbeats 800000 in
theorem Joint.isLocalRing : Fibres.Finer.FibreRefinement.IsLocalRing (Γ := 𝒥.plane Λ h dom R) (N := h.sites U Λ dom E z count apart inf)
    (N.toLocal (h.sites U Λ dom E z count apart inf).splits (h.placing U Λ dom (C := M.ground z count apart) inf).J) 𝚽 := by
  obtain ⟨loc, power⟩ := exists_loc (h.sites U Λ dom E z count apart inf).splits ((M.hosts.banded z).below_box 0)
  exact ⟨fun _ => rfl, fun {x} m => Set.mem_of_eq_of_mem (s := ((h.sites U Λ dom E z count apart inf).splits.ring : Set _)) (𝒥.limHom_eq z count apart _ x)
    ((Ground.SplitsAt.mem_ring _).2 ((h.sites U Λ dom E z count apart inf).mem_ring.1 m)),
    fun x => ((N.hasPower (h.placing U Λ dom (C := M.ground z count apart) inf).J power).reduction.proj x).imp fun _ => .imp_right And.left⟩

set_option maxHeartbeats 800000 in
theorem Joint.isBoundedField (div : ∀ ε > 0, ∃ C, Divides H' A' ε C) (clears : (h.baseComparison₂ U Λ dom).Clears) :
    Fibres.Finer.FibreRefinement.IsBoundedField (T := h.baseComparison₂ U Λ dom) (𝒥.plane Λ h dom R) (h.sites U Λ dom E z count apart inf)
      (N.toLocal (h.sites U Λ dom E z count apart inf).splits (h.placing U Λ dom (C := M.ground z count apart) inf).J) (M.inner F' z count apart) :=
  let ⟨j, val, bounds, _⟩ := 𝒥.exists_holds Λ h dom R z count apart inf div clears
  ⟨h.within (E := E) Λ dom z count apart inf 𝒥.le, 𝚽, j, 𝒥.limHom_eq z count apart _, val, bounds, 𝒥.isLocalRing Λ h dom R z count apart inf⟩

end FormsAsCovers.Summit.Prime.Yoneda
