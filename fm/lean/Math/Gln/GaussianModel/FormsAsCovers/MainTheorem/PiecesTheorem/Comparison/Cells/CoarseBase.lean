import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.Comparison.Cells.Jets
import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.Comparison.Boxes.TotalSpaceComparison

set_option backward.isDefEq.respectTransparency false

noncomputable section
namespace FormsAsCovers.Summit.Fibres.Finer
open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Laurent QuaternionForms Grand Filter Powers FormsAsCovers.Near.Diagonal Prime.Yoneda FibreRefinement
open Grand.Limit (Divisors IsConvex units)
open Far.Wild.Base (chained)
open scoped Grand.Volume

variable {L : Lin} [World L] [Arith L] {n : ℕ} [HasField n] [NeZero n] [IsPrincipalIdealRing (NumberField.RingOfIntegers (Fld n))] [FormsAsCovers.Graph.IsGauss (Fld n)] {𝓖 : Grand.Setting L n}
  {𝓗 : Grand.Setting L (Graph.base n)} {S₀ : Total.Surface L n} {T : Total 𝓖 𝓗 S₀} (a : T.IsFull) {F : CoverField L} (le : F.field ≤ S₀.F.field)

local notation "𝐜" => chainOf (chained T a)
local notation "𝐩" => plane (fast 𝐜) (slow 𝐜)

def further (B : T.counted.Base 1) : (ℕ →₀ ℝ) →ₗ[ℝ] B.Place → ℝ := .pi fun p => Finsupp.linearCombination ℝ (T.place p.1).2

def unitsWithPowersOfTwo (𝒩 : Submodule ℝ (ℕ →₀ ℝ)) := 𝒩.map (further (chained T a)) ⊔ .span ℝ (.range fun j p => (chained T a).counted.val p (a.holds.half j))

structure IsCoarse (𝒩 : Submodule ℝ (ℕ →₀ ℝ)) : Prop where
  names : ∀ χ ∈ 𝒩, ∃ x, S₀.HasUnitMatrices le x χ
  thetas : ∃ (Y : GaussianFoundations.Flow) (τ : _ → (Y → ℝ) →ₗ[ℝ] ℝ), Summit.Cover.Lies 𝐜 τ ∧ Summit.Cover.HasThetaClasses (P := Only (unitsWithPowersOfTwo a 𝒩)) 𝐜 τ
  legs (𝔭) : InClass (P := Only (unitsWithPowersOfTwo a 𝒩)) 𝐜 (Summit.Cover.leg 𝐜 𝔭) (Graph.step 𝔭, 0)

variable {a le} in
theorem IsCoarse.mono {𝒩} (k : IsCoarse a le 𝒩) {G : CoverField L} (l : F.field ≤ G.field) (top : G.field ≤ S₀.F.field) : IsCoarse a top 𝒩 :=
  ⟨fun χ m => let ⟨x, h⟩ := k.names χ m; ⟨(InvertibleMatrixClass.emb (FormsAsCovers.Cover.ClassField.sqMap l) <| x ·), by simpa only [Total.Surface.HasUnitMatrices, ← InvertibleMatrixClass.emb_comp, Total.sqMap_comp] using h⟩, k.2, k.3⟩

theorem half_mem (𝒩 j) : ((chained T a).counted.val · (a.holds.half j)) ∈ units (Only (unitsWithPowersOfTwo a 𝒩)) := ⟨Submodule.mem_sup_right (Submodule.subset_span ⟨j, rfl⟩), _, rfl⟩

theorem exists_arePencils_coarseBase (𝒩) : ∃ u v, ArePencils (P₀ := Only (unitsWithPowersOfTwo a 𝒩)) 𝐜 u v := by
  have e (p : (chained T a).Place) := Far.Wild.Base.val_half (full := a) p.1
  simp only [Total.legs, Fintype.linearCombination_apply_single, one_smul] at e
  exact exists_pencils_of (P₀ := Only (unitsWithPowersOfTwo a 𝒩)) (T.places.dets.fixed ·.1) (Set.mem_of_eq_of_mem (funext fun p => ((e p 0).trans (Graph.val_anomalyExponent ..)).symm) (half_mem a 𝒩 0))
    (Set.mem_of_eq_of_mem (funext fun p => ((e p 1).trans (Graph.val_fmirror_anomalyExponent ..)).symm) (half_mem a 𝒩 1))

theorem _root_.FormsAsCovers.Summit.LieCover.Serves.exists_isCoarse {Z : GaussianFoundations.Flow} {W : Integers.Cover (thetaCode L) Z} {Λ : LanglandsGroupTheory.Labels W (Fld n)} {C : LieCover Λ} {Fr S Q}
    (h : C.Serves Fr S T Q) : ∃ (le : (CoverField.of C.cover).field ≤ S₀.F.field) (𝒩 : _), IsCoarse a le 𝒩 := by
  obtain ⟨le, _, _, _, _, _, R, 𝒩, -, names, h⟩ := h
  obtain ⟨B, thetas, legs, -⟩ := h (P := (chained T a).Place) (·.1) (Far.Wild.Base.isChains T a) (isLow_chained a).extra
  have mem (χ) (m : χ ∈ 𝒩) : further (chained T a) χ ∈ units (Only (unitsWithPowersOfTwo a 𝒩)) := ⟨Submodule.mem_sup_left ⟨χ, m, rfl⟩, (isLow_chained a).extra χ⟩
  refine ⟨le, 𝒩, names, ⟨_, B.order, B.lies (T.places.dets.fixed ·.1), thetas (P' := Only (unitsWithPowersOfTwo a 𝒩)) id (Set.forall_mem_image.2 mem)⟩, fun 𝔭 =>
    ⟨(inClass_leg (Far.Wild.Base.isChains T a) 𝔭).1, ?_⟩⟩
  obtain ⟨χ, m, e⟩ := legs 𝔭
  exact Set.mem_of_eq_of_mem (Eq.trans (funext fun p => by rw [plane_apply]; dsimp [fast]; ring) e.symm) (mem χ m)

variable {a le} in
set_option maxHeartbeats 800000 in
theorem IsCoarse.eventually_jets [Closed.IsCover F] {𝒩} (k : IsCoarse a le 𝒩) (𝓣 : F.Two) {𝓤 : Set ((chained T a).Place → ℝ)} (count : 𝓤.Countable)
    (polar : ∀ u ∈ 𝓤, u ∈ units (Only (unitsWithPowersOfTwo a 𝒩)) ∧ ∃ v, 0 ≤ u + 𝐩 v) : ∀ᶠ A in (T.toBase a).counted.models,
    ∀ {G} {B : FormsAsCovers.Near.Diagonal.Base 𝓣 G} {H : Marked F (T.toBase a).counted} {ρ}, H.Scales (a.holds.restrict le 𝓣) ρ → (∀ s, Fixes B s) →
    ∀ (h : IsBase H B A) {P P' : Type} [Divisors P] [Divisors P'] {d} {X : Summit.Model P d} {X' : Summit.Model P' 2} {π π'} {f : A.model.Lower X π} {f' : A.model.Lower X' π'}
      {Y} (β : Finer.Beside f f' Y) {U : ConstantCompositum (toFn H f Y)} (Λ : (thin U.change B).Layout) {K K'} (dom : ∀ v, π (poles H v) ∈ Deg K) {dom' : ∀ v, π' (poles H v) ∈ Deg K'}
      (S : Stage (β.finerBaseComparison h Λ dom')) {J : Site ↪ Site}, Disjoint (.range J) (h.baseComparison₂ U Λ dom).reserved → ∃ 𝒥 : Jets β.model.Ring Y.flat.Fn Y.all,
        𝒥.near = nearSec (FibreRefinement.left Y J) (jetRing U.ι S.σ S.R) ((Deg K).subtype ∘ₗ (h.baseComparison₂ U Λ dom).deg) ∧ 𝒥.left = FibreRefinement.left Y J ∧
        (∀ {u s z}, S.σ.HasJets S.R u s z → s ∈ 𝒥.ring ∧ 𝒥.right s = Prime.Yoneda.up U.ι z) ∧
        ∀ D, ∀ v ≥ 0, D - 𝐩 v ∈ Submodule.span ℚ 𝓤 → 𝒥.Matches β.model.all (π (lowering a D)) (π' (lowering a D)) := by
  have val (χ) : ((T.toBase a).counted.val · (T.equation a (-χ))) = further (T.toBase a) χ := funext fun p => (T.val_square a 0 _ p).trans (by simp [further, Period.Over.extra])
  have low (χ) : lowering a (further (chained T a) χ) = further (T.toBase a) χ := by
    have e (p) : T.val p (a.hom.exp (T.lowExp a 0 χ)) = Period.Over.extra (T.place p).2 χ := by simp
    have x : further (chained T a) χ = ((chained T a).counted.val · (T.lowExp a 0 χ)) := funext fun p => (e p.1).symm
    rw [x, lowering_val]; exact funext fun p => e p.1
  have own (u) (m : u ∈ 𝒩.map (further (T.toBase a))) : IsOwn (W := (T.toBase a).counted) (a.holds.restrict le 𝓣) u := by
    obtain ⟨χ, m, rfl⟩ := m
    obtain ⟨x, h⟩ := k.names _ (neg_mem m)
    have := T.mono_equation a le 𝓣 (x := x) (χ := -χ) h
    exact ⟨T.equation a (-χ), fun i => Volume.ofMap (x i).rep.1, val χ, fun _ => isUnit_ofAuto _, this⟩
  have sub : unitsWithPowersOfTwo a 𝒩 ≤ .comap (lowering a) (𝒩.map (further (T.toBase a)) ⊔ powersOfTwoSpan (W := (T.toBase a).counted) (a.holds.restrict le 𝓣)) :=
    sup_le (Submodule.map_le_iff_le_comap.2 fun χ m => Submodule.mem_sup_left ⟨χ, m, (low χ).symm⟩)
      (Submodule.span_le.2 (Set.range_subset_iff.2 fun j => Submodule.mem_sup_right (Submodule.subset_span (Set.mem_range.2 ⟨j, (lowering_val a _).symm⟩))))
  refine (eventually_jets_matches own (count.image (lowering a)) (Set.image_subset_iff.2 fun u m => sub (polar u m).1.1)).mono fun A main => ?_
  intro G B H ρ scale fixes h P P' _ _ d X X' π π' f f' Y β U Λ K K' dom dom' S J off
  have same (v) : ∃ w, (0 ≤ v → 0 ≤ w) ∧ lowering a (𝐩 v) = zerosOf H w := by
    obtain ⟨_, _, _⟩ : 0 < ρ 0 ∧ 0 < ρ 1 ∧ _ := ⟨scale.pos 0, scale.pos 1, FormsAsCovers.Cover.Link.field_degree_pos (n := Graph.base n)⟩
    rw [show zerosOf H = zerosOf ((marked (W := (T.toBase a).counted) a.holds).flow ρ) by unfold zerosOf; rw [scale.half, scale.half]; rfl]
    exact ⟨(v.1 / (ρ 0 * Real.log 2 * fdeg (Graph.base n)), v.2 / (ρ 1 * Real.log 2)), fun p => ⟨div_nonneg p.1 (by positivity), div_nonneg p.2 (by positivity)⟩,
      by rw [zerosOf_eq (scales_flow (W := (T.toBase a).counted) a.holds scale.pos), Prod.mk_mul_mk, mul_div_cancel₀ _ (by positivity), mul_div_cancel₀ _ (by positivity)]⟩
  refine (main scale fixes (Set.forall_mem_image.2 fun u m => ?_) h β Λ dom S off).imp fun 𝒥 k => ⟨k.1, k.2.1, k.2.2.1, fun D v p m => ?_⟩
  · obtain ⟨v, l⟩ := (polar u m).2
    obtain ⟨w, -, e⟩ := same v
    exact ⟨w, e ▸ ((isAbove_of (ℓ := .id) a (follows_comp id) fun ψ => ((T.toBase a).counted.mem_units _).2 ⟨ψ, rfl⟩).nonneg l).trans_eq ((lowering a).map_add ..)⟩
  obtain ⟨w, pos, e⟩ := same v
  replace k := k.2.2.2 (lowering a (D - 𝐩 v)) (Submodule.apply_mem_span_image_of_mem_span ((lowering a).restrictScalars ℚ) m) w (pos p)
  rwa [← e, ← map_add, sub_add_cancel] at k

end FormsAsCovers.Summit.Fibres.Finer
