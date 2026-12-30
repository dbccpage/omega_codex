import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.Comparison.Cells.CoarseBase
import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.Comparison.RichAlgebra.MatchingJets
import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.Comparison.FinerBases.Stage
import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.Comparison.FinerBases.OverCoarseBase

set_option backward.isDefEq.respectTransparency false
noncomputable section

namespace FormsAsCovers.Summit.Total
open GaussianFoundations Grand FormsAsCovers.Period FormsAsCovers.Cover.Model Square Total.Core NumberField

variable {L : Lin} [World L] [Arith L] {n : ℕ} [HasField n] [NeZero n] [IsPrincipalIdealRing (𝓞 (Fld n))] [FormsAsCovers.Graph.IsGauss (Fld n)] {𝓖 : Grand.Setting L n}
  {𝓗 : Grand.Setting L (FormsAsCovers.Graph.base n)} {S₀ S : Surface L n} {T₀ : Total 𝓖 𝓗 S₀} (T : Total 𝓖 𝓗 S) (full : T.IsFull)

theorem exp_half (j) : full.hom.exp (full.holds.half j) = -Pi.single none (Pi.single j 1, 0) :=
  (map_neg ..).trans (congrArg _ (expMap_single (𝓕 := Over.factors 𝓖 𝓗 S.factor) (g := lower) none (Pi.single j 1, 0)))

theorem val_halved (p j) : T.val p (full.hom.exp (full.holds.half j)) = (T.place p).1.chain.val (legs n (Pi.single j 1)) := by
  refine (congrArg _ (T.exp_half full j)).trans ((map_neg ..).trans (neg_eq_iff_eq_neg.2 ((map_neg (Over.val _) _).trans (congrArg _ ?_))))
  change (T.place p).1.chain.val (0 + legs n (Pi.single j 1)) + (T.place p).1.det.val 0 + Over.extra (T.place p).2 0 = _
  simp

variable {T} in
theorem Hom.exp_half (g : T₀.Hom T) (a : T₀.IsFull) (b : T.IsFull) (j) : g.surface.exp 𝓖 𝓗 (a.hom.exp (a.holds.half j)) = b.hom.exp (b.holds.half j) := by
  rw [T.exp_half b, T₀.exp_half a, map_neg]
  exact congrArg _ (funext <| by rintro (_ | _ | _) <;> first | rfl | exact Prod.ext rfl Finsupp.mapDomain_zero)

end FormsAsCovers.Summit.Total

namespace FormsAsCovers.Summit.Fibres.Finer
open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Laurent QuaternionForms Grand Filter Powers FormsAsCovers.Near.Diagonal Prime.Yoneda FibreRefinement
open Grand.Limit (Divisors IsConvex units)
open Far.Wild.Base (chained)
open scoped Grand.Volume

variable {L : Lin} [World L] [Arith L] {n : ℕ} [HasField n] [NeZero n] [IsPrincipalIdealRing (NumberField.RingOfIntegers (Fld n))] [FormsAsCovers.Graph.IsGauss (Fld n)] {𝓖 : Grand.Setting L n}
  {𝓗 : Grand.Setting L (Graph.base n)} {S₀ : Total.Surface L n} {T : Total 𝓖 𝓗 S₀} (a : T.IsFull) {F : CoverField L} (le : F.field ≤ S₀.F.field)

def twoOf (t : ℚ) (j : Fin 2) (p : (chained T a).Place) : ℝ := (chained T a).counted.val p (-(t • a.holds.half j))

variable (L n) in
def lengths (r : Fin 2 → ℚ) : ℝ × ℝ := (FormsAsCovers.Near.Diagonal.scale L / r 0 / fdeg (Graph.base n), FormsAsCovers.Near.Diagonal.scale L / r 1)

variable (L n) in
def legAxes (r : Fin 2 → ℚ) : Fin 2 → ℝ × ℝ := ![(lengths L n r).1⁻¹ • (1, 0), (lengths L n r).2⁻¹ • (0, 1)]

variable {a} {r : Fin 2 → ℚ} (pos : ∀ j, 0 < r j)

theorem lengths_inv (j) : legAxes L n r j = (r 0 * Real.log 2 * fdeg (Graph.base n), r 1 * Real.log 2) * ![(1, 0), (0, 1)] j := by
  rw [← inv_eq_of_mul_eq_one_right (FormsAsCovers.Near.Diagonal.scale_mul_log L)]; fin_cases j <;> simp [legAxes, lengths] <;> field_simp

include pos in
theorem twoOf_le (j) : twoOf a (r j) j ≤ plane (fast (chainOf (chained T a))) (slow (chainOf (chained T a))) (legAxes L n r j) := fun p => by
  have k : (chained T a).counted.val p (a.holds.half j) = _ := T.val_halved a p.1 j
  have l := Total.legs_poles (T.place p.1).1
  have r0 := (Rat.cast_pos (K := ℝ)).2 (pos j); have := FormsAsCovers.Cover.Link.field_degree_pos (n := Graph.base n)
  rw [twoOf, map_neg, Val.map_rat, k, lengths_inv, ← mul_neg]
  rw [show ∀ (x y : (chained T a).Place → ℝ) (v : ℝ × ℝ), plane x y v p = v.1 * x p + v.2 * y p from fun _ _ _ => rfl, Finer.fast]
  fin_cases j
  · exact (mul_le_mul_of_nonneg_left (neg_le_iff_add_nonneg'.2 (le_sup_right.trans l.1.le)) r0.le).trans_eq (by simp; field_simp)
  · exact (mul_le_mul_of_nonneg_left (neg_le_iff_add_nonneg'.2 (le_sup_right.trans l.2.le)) r0.le).trans_eq (by simp [Finer.slow, mul_assoc])

include pos in
set_option maxHeartbeats 600000 in
theorem pull_twoOf {P : Type} [Divisors P] {π} (k : IsPull (P' := P) π) {c} (above : IsAbove (chainOf (chained T a)) c (k.linear ∘ₗ lowering a)) (j) : letI u := π (lowering a (twoOf a (r j) j))
    u ⊔ 0 = plane (fast c) (slow c) (legAxes L n r j) ∧ u = plane (fast c) (slow c) (legAxes L n r j) - π (Prime.Yoneda.poles ((marked (W := (T.toBase a).counted) a.holds).flow r) (![(1, 0), (0, 1)] j)) := by
  have e (g) : plane (fast c) (slow c) g = π (lowering a (plane (fast (chainOf (chained T a))) (slow (chainOf (chained T a))) g)) := show g.1 • _ + g.2 • _ = (k.linear ∘ₗ lowering a) (g.1 • _ + g.2 • _) by
    rw [map_add, map_smul, map_smul, above.poles.1, above.poles.2]
  rw [e, lengths_inv, ← zerosOf_eq (scales_flow (W := (T.toBase a).counted) a.holds pos), show lowering a (twoOf a (r j) j) = ((T.toBase a).counted.val · (-((marked (W := (T.toBase a).counted) a.holds).flow r).half j)) from lowering_val a _]
  generalize (marked (W := (T.toBase a).counted) a.holds).flow r = H
  have split (x : ℝ) : -x = max (-x) 0 - max x 0 := by linarith [max_zero_sub_max_neg_zero_eq_self x]
  constructor <;> funext p <;> obtain ⟨q, l⟩ | l := k.apply p <;> simp only [Pi.sup_apply, Pi.sub_apply, l] <;> fin_cases j <;> simp [zerosOf, Prime.Yoneda.poles] <;> exact split _

variable [Closed.IsCover F] (𝓣 : F.Two) (A : (T.toBase a).counted.Atlas) {𝒩 : Submodule ℝ (ℕ →₀ ℝ)} (𝓤 : Set ((chained T a).Place → ℝ))

def HasMatches : Prop :=
    ∀ {G} {B : FormsAsCovers.Near.Diagonal.Base 𝓣 G} {H : Marked F (T.toBase a).counted} {ρ}, H.Scales (a.holds.restrict le 𝓣) ρ → (∀ s, Fixes B s) →
    ∀ (h : IsBase H B A) {P P' : Type} [Divisors P] [Divisors P'] {d} {X : Summit.Model P d} {X' : Summit.Model P' 2} {π π'} {f : A.model.Lower X π} {f' : A.model.Lower X' π'}
      {Y} (β : Finer.Beside f f' Y) {U : ConstantCompositum (toFn H f Y)} (Λ : (Prime.Yoneda.thin U.change B).Layout) {K K'} (dom : ∀ v, π (poles H v) ∈ Deg K) {dom' : ∀ v, π' (poles H v) ∈ Deg K'}
      (S : Stage (β.finerBaseComparison h Λ dom')) {J : Site ↪ Site}, Disjoint (.range J) (h.baseComparison₂ U Λ dom).reserved → ∃ 𝒥 : Jets β.model.Ring Y.flat.Fn Y.all,
        𝒥.near = nearSec (FibreRefinement.left Y J) (jetRing U.ι S.σ S.R) ((Deg K).subtype ∘ₗ (h.baseComparison₂ U Λ dom).deg) ∧ 𝒥.left = FibreRefinement.left Y J ∧
        (∀ {u s z}, S.σ.HasJets S.R u s z → s ∈ 𝒥.ring ∧ 𝒥.right s = Prime.Yoneda.up U.ι z) ∧
        ∀ D, ∀ v ≥ 0, D - plane (fast (chainOf (chained T a))) (slow (chainOf (chained T a))) v ∈ Submodule.span ℚ 𝓤 → 𝒥.Matches β.model.all (π (lowering a D)) (π' (lowering a D))

variable (𝒩) in
def IsMatched : Prop := ∃ 𝓥 ⊇ 𝓤, HasMatches le 𝓣 A 𝓥 ∧ (∀ j, -twoOf a 1 j ∈ 𝓥) ∧ ∃ u v, ArePencils (P₀ := Only (unitsWithPowersOfTwo a 𝒩)) (chainOf (chained T a)) u v ∧ -u.1 ∈ 𝓥 ∧ -v.1 ∈ 𝓥

variable {le 𝓤} in
theorem IsCoarse.eventually_matched (k : IsCoarse a le 𝒩) (count : 𝓤.Countable) (sub : 𝓤 ⊆ polar (P₀ := Only (unitsWithPowersOfTwo a 𝒩)) (chainOf (chained T a))) : ∀ᶠ A in (T.toBase a).counted.models, IsMatched le 𝓣 A 𝒩 𝓤 := by
  obtain ⟨u, v, h⟩ := exists_arePencils_coarseBase a 𝒩
  have each {u} : u ∈ polar (P₀ := Only (unitsWithPowersOfTwo a 𝒩)) (chainOf (chained T a)) → u ∈ units (Only (unitsWithPowersOfTwo a 𝒩)) ∧ ∃ v, (0 : (chained T a).Place → ℝ) ≤ (show (chained T a).Place → ℝ from u) + plane (fast (chainOf (chained T a))) (slow (chainOf (chained T a))) v := by
    rintro ⟨E, g, k, rfl⟩; exact ⟨k.2, g, k.1.2.trans_eq (sub_add_cancel ..).symm⟩
  refine (k.eventually_jets 𝓣 (𝓤 := (𝓤 ∪ .range (-twoOf a 1 ·)) ∪ {-u.1, -v.1}) ((count.union (Set.countable_range _)).union ((Set.countable_singleton _).insert _)) ?_).mono
    fun A l => ⟨_, fun _ m => .inl (.inl m), @l, fun j => .inl (.inr ⟨j, rfl⟩), u, v, h, .inr (.inl rfl), .inr (.inr rfl)⟩
  rintro _ ((m | ⟨j, rfl⟩) | rfl | rfl)
  exacts [each (sub m), ⟨Set.mem_of_eq_of_mem (funext fun _ => show -twoOf a 1 j _ = _ by rw [twoOf, one_smul, map_neg, neg_neg]) (half_mem a 𝒩 j), _,
    le_neg_add_iff_le.2 (twoOf_le (r := 1) (fun _ => one_pos) j)⟩, each h.mem.1, each h.mem.2]

variable {le 𝓣 A 𝓤} {S : Total.Surface L n} {T' : Total 𝓖 𝓗 S} {g : T.Hom T'} {b : T'.IsFull} {F' : CoverField L} [Closed.IsCover F'] {le' : F'.field ≤ S.F.field} {𝓣' : F'.Two} {G G'}
  {B : FormsAsCovers.Near.Diagonal.Base 𝓣 G} {B' : FormsAsCovers.Near.Diagonal.Base 𝓣' G'} {A' : (g.link a b).base.counted.Atlas} {P : Type} [Divisors P] {d : ℕ} {X : Summit.Model P d} {Y : X.Over} {π}
  {f : A.model.Lower X π} {K : (convex P).Convex} {i : Laurent.Op (Far.Const L) →ₒ Y.C} {M : ClosureSquareData i} {N : FinerBase (W' := (g.link a b).base.counted) (b.holds.restrict le' 𝓣') B' A' r Y M}
  {U : ConstantCompositum (toFn ((marked (W := (T.toBase a).counted) (a.holds.restrict le 𝓣)).flow r) f Y)} {E : M.CompositumEmbedding U.change} (𝒥 : Joint B N E) {Λ : (Prime.Yoneda.thin U.change B).Layout}
  {h : IsBase ((marked (W := (T.toBase a).counted) (a.holds.restrict le 𝓣)).flow r) B A} {dom : ∀ v, π (Prime.Yoneda.poles ((marked (W := (T.toBase a).counted) (a.holds.restrict le 𝓣)).flow r) v) ∈ Deg K}
  (R : (𝒥.finerBaseComparison₂ Λ).Trivial N.flat) {f' : A.model.Hom A'.model (g.link a b).pull} (same : f'.change = (g.link a b).hom.change)
include same

theorem isLink : 𝒥.IsLink f'.lower where
  hom s := congr(($same).hom _).trans <| ((g.link a b).hom.change_emb _).trans <| congrArg _ <| Laurent.Op.graph_inj.1 <| (Laurent.graph_ofFEmb ..).trans <|
    (congrArg ((g.link a b).hom.emb ·) (Laurent.graph_ofFEmb ..)).trans <| (g.link_emb a b (FormsAsCovers.Cover.ClassField.sqMap le s.graph)).trans <|
      .trans (congrArg (fun σ : Galois.SitedFieldEmbedding F.Sq S.F.Sq => b.holds.emb (σ s.graph)) ((Total.sqMap_comp le g.surface.le).trans (Total.sqMap_comp 𝒥.le le').symm))
        (Laurent.graph_ofFEmb ((b.holds.restrict le' 𝓣').restrict 𝒥.le 𝓣).emb s).symm
  half j := funext fun p => (congrArg (g.pull · p.1) (funext fun q => show (T.toBase a).pull ((T.toBase a).counted.val · (a.holds.half j)) q = (T.toBase a).val q (a.holds.half j) by
    obtain e | e := ((T.toBase a).nonneg q).eq_or_lt'
    exacts [(Counted.Base.pull_zero e).trans (DFunLike.congr_fun (Counted.Base.val_zero e) _).symm, Counted.Base.pull_val (B := T.toBase a) ⟨q, e⟩])).trans <|
      (g.val_exp p.1 (a.hom.exp (a.holds.half j))).symm.trans (congrArg (T'.val p.1) (g.exp_half a b j))

set_option maxHeartbeats 800000 in
open FibreRefinement in
theorem IsMatched.exists_richAlgebra_module (k : IsMatched le 𝓣 A 𝒩 𝓤) (fixes : ∀ s, Fixes B s) (rich : HasUnits X) (K0 : 0 ≤ K.1) {c} (above : IsAbove (chainOf (chained T a)) c (f.isPull.linear ∘ₗ lowering a)) {y y' : Deg K}
    (poles : y.1 = fast c ∧ y'.1 = slow c) {J : Site ↪ Site} (off : Disjoint (.range J) (h.baseComparison₂ U Λ dom).reserved) {𝓔 : Y.Sheaf K} {flat : Model.Over.Flat fun _ => 𝓔.M}
    [Variety.Serves N.toOver.C U.F] {Q : Subquotient flat J (nearSec (FibreRefinement.left Y J) (jetRing (Y := N.toOver) (Y₀ := Y) U.ι N.second R) ((Deg K).subtype ∘ₗ (h.baseComparison₂ U Λ dom).deg))} {o o' ρ}
    (t : Q.IsTrue o o' (h.baseComparison₂ U Λ dom) (jetRing (Y := N.toOver) (Y₀ := Y) U.ι N.second R) ρ) : letI l := lengths L n r; letI c' := chainOf (g.link a b).base
    ∃ (jets : Jets N.toOver.Ring Y.flat.Fn Y.all) (O : Finer.Over (Y.all.deg K)) (𝔸 : Language.Rich (O.axes (Y.all.axes K)))
      (α : Acts N.toOver.all (fast c') (slow c') O (Y.all.cox K) y y') (φ : _) (𝕂 : Type) (_ : Ring 𝕂) (_ : Algebra ℚ 𝕂) (_ : RamanujanBound.BigLength 𝕂) (V : RamanujanBound.GrMod O.deg (GenericFibreTheory.Rational.Spaces 𝕂)),
      jets.near = nearSec (FibreRefinement.left Y J) (jetRing (Y := N.toOver) (Y₀ := Y) U.ι N.second R) ((Deg K).subtype ∘ₗ (h.baseComparison₂ U Λ dom).deg) ∧ 𝔸.nef = (Y.all.cox K).nef ∧
      Nonempty (Rate.Moves O.deg .univ) ∧ Q.IsModule O φ V ∧ ActsBy (J := J) (side := N.lowSide) (l.1⁻¹ • y) (l.2⁻¹ • y') l.1 l.2 (h.baseComparison₂ U Λ dom) R α φ jets ∧
      ∀ e, Transport.IsAmple 𝔸 e → Q.Feeds (l.1⁻¹ • y) (l.2⁻¹ • y') l.1 l.2 α φ ∧
        Both (P₀ := Only (unitsWithPowersOfTwo a 𝒩)) c c' (chainOf (chained T a)) 𝓤 (f.isPull.linear ∘ₗ lowering a) ((g.link a b).pull ∘ₗ lowering a) α {ρ | φ ρ.x = 0 ∧ Transport.Dom 𝔸 e ρ.g} := by
  obtain ⟨𝓥, sub, all, twos, u, v, pencil, mu, mv⟩ := k
  have link := isLink 𝒥 same
  obtain ⟨jets, near, lefts, right, m⟩ := link.stage Λ h R (p := fun _ S => ∃ 𝒥 : Jets N.toOver.Ring Y.flat.Fn Y.all,
    𝒥.near = nearSec (FibreRefinement.left Y J) (jetRing (Y := N.toOver) (Y₀ := Y) U.ι S.σ S.R) ((Deg K).subtype ∘ₗ (h.baseComparison₂ U Λ dom).deg) ∧ 𝒥.left = FibreRefinement.left Y J ∧
    (∀ {u s z}, S.σ.HasJets S.R u s z → s ∈ 𝒥.ring ∧ 𝒥.right s = Prime.Yoneda.up U.ι z) ∧
    ∀ D, ∀ v ≥ 0, D - plane (fast (chainOf (chained T a))) (slow (chainOf (chained T a))) v ∈ Submodule.span ℚ 𝓥 → 𝒥.Matches N.toOver.all (π (lowering a D)) ((g.link a b).pull (lowering a D)))
    fun S => all (scales_flow _ N.pos) fixes h link.beside Λ dom S off
  have above' := isAbove_link g a b
  have two (j) : IsTwo (P₀ := Only (unitsWithPowersOfTwo a 𝒩)) (side := N.lowSide) (h.baseComparison₂ U Λ dom) (𝒥.finerBaseComparison₂ Λ) (chainOf (chained T a)) c (chainOf (g.link a b).base) (f.isPull.linear ∘ₗ lowering a)
      ((g.link a b).pull ∘ₗ lowering a) (.span ℚ 𝓥) (legAxes L n r j) (![(1, 0), (0, 1)] j) (twoOf a (r j) j) := by
    have e : twoOf a (r j) j = -r j • -twoOf a 1 j := funext fun p => by simp only [twoOf, Pi.smul_apply, Pi.neg_apply, map_neg, Val.map_rat, Rat.smul_def]; simp
    obtain ⟨k, mem⟩ := h.units
    refine ⟨Set.mem_of_eq_of_mem e (Submodule.smul_mem _ _ (Submodule.subset_span (twos j))), Set.mem_of_eq_of_mem (funext fun p => (map_neg ..).trans (congrArg _ (Val.map_rat ..)))
      (neg_mem (Submodule.smul_mem _ (r j : ℝ) (half_mem a 𝒩 j))), twoOf_le N.pos j, ⟨k, _, (f.val k ⟨_, neg_mem (mem j)⟩).trans (congrArg π (lowering_val a _).symm),
        (pull_twoOf N.pos f.isPull above j).1⟩, (pull_twoOf N.pos f.isPull above j).2, (pull_twoOf N.pos f'.lower.isPull above' j).2.trans (congrArg _ (link.poles_eq _))⟩
  have r0 (j) := div_pos (FormsAsCovers.Near.Diagonal.scale_pos (L := L)) ((Rat.cast_pos (K := ℝ)).2 (N.pos j))
  obtain ⟨O, 𝔸, α, φ, 𝕂, _, _, _, V, nef, moves, mod, acts, last⟩ := FibreRefinement.exists_richAlgebra_of_matching_jets (P₀ := Only (unitsWithPowersOfTwo a 𝒩)) (side := N.lowSide) (R := R) (𝓤 := .span ℚ 𝓥) jets N.second (𝒥.isLine Λ).2 rich
    (hasUnits_atlas A') K0 t near lefts (fun k => ⟨right k, _, ⟨(_, _), ⟨_, k⟩, rfl⟩, rfl⟩) (above.only _) (above'.only _) m pencil
    ⟨neg_mem_iff.1 (Submodule.subset_span mu), neg_mem_iff.1 (Submodule.subset_span mv)⟩ ⟨div_pos (r0 0) FormsAsCovers.Cover.Link.field_degree_pos, r0 1⟩ poles (two 0) (two 1)
  exact ⟨jets, O, 𝔸, α, φ, 𝕂, _, inferInstance, inferInstance, V, near, nef, moves, mod, acts, fun e ample => (last e ample).imp_right
    fun k => ⟨k.1, k.2, fun x m => k.3 x (Submodule.subset_span (sub m))⟩⟩

end FormsAsCovers.Summit.Fibres.Finer
