import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.QuotientComparison.TestFunctional.DeepComplexApproximation
import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.TestFunctionals.Modules
import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.Local.Line.DirectImage

set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
noncomputable section
namespace FormsAsCovers.Summit.Generic
open CategoryTheory Limits RamanujanBound RamanujanBound.Axes FormsAsCovers.Language Transport Filter Topology Finset GenericFibreTheory.Rational Robustness.Ranks
open Language.Thick (coh)
open Transport.Frame (rowModuleFunctor irreg)
open FormsAsCovers.Shear (tw)
open Grand.GradedComplexes
open scoped ENNReal NNReal
local notation "𝔤" => Grand.ParametrisedFamilies.gauge _
variable {G B S G' B' S' : Type} [AddCommGroup G] [DecidableEq G] [Ring B] [SetLike S B] [AddSubgroupClass S B] {𝒜 : G → S} [GradedRing 𝒜]
  [AddCommGroup G'] [DecidableEq G'] [Ring B'] [SetLike S' B'] [AddSubgroupClass S' B'] {𝒜' : G' → S'} [GradedRing 𝒜'] {r r' : ℕ} {𝔸 : Axes 𝒜 r} {𝔸' : Axes 𝒜' r'} {η δ ε : ℝ}

section
variable {R : Type} [Ring R] [BigLength R] {V : GrMod 𝒜 (ModuleCat.{0} R)} {Q : 𝔸.Mod R} {W T W' T' : Set G}

variable (V Q W T η) in
def IsNearIsoOnRows : Prop := ∃ g : Shadow V ((rowModuleFunctor R 𝒜).obj (coh 0 Q)) W, ∀ a : W, a.1 ∈ T → error (g.app a) ≤ η ∧ irreg Q a ≤ η

theorem IsNearIsoOnRows.mono (h : IsNearIsoOnRows η V Q W T) (w : W' ⊆ W) (t : T' ⊆ T) (l : η ≤ δ := by rfl) : IsNearIsoOnRows δ V Q W' T' :=
  let ⟨g, k⟩ := h; ⟨g.mono w, fun a m => (k ⟨a, w a.2⟩ (t m)).imp (·.trans l) (·.trans l)⟩

theorem IsNearIsoOnRows.of_iso {M} (e : M ≅ coh 0 Q) (g : Shadow V ((rowModuleFunctor R 𝒜).obj M) W) (k : ∀ a : W, a.1 ∈ T → error (g.app a) ≤ η ∧ irreg Q a ≤ η) : IsNearIsoOnRows η V Q W T := by
  refine ⟨g.comp (.of ((rowModuleFunctor R 𝒜).map e.hom)), fun a m => (k a m).imp_left (le_of_eq_of_le ?_)⟩
  let i := (GrMod.eval _ _ a.1).mapIso ((rowModuleFunctor R 𝒜).mapIso e)
  change error (g.app a ≫ i.hom) = _
  rw [error, imageLength_comp_mono, ← objectLength_congr i]; rfl

theorem IsNearIsoOnRows.twist (h : IsNearIsoOnRows η V Q W T) (o) : IsNearIsoOnRows η (V.twist o) ((tw 𝔸 R o).obj Q) ((· + o) ⁻¹' W) ((· + o) ⁻¹' T) := by
  obtain ⟨⟨g, k⟩, ⟨e⟩⟩ := And.intro h (show Nonempty (coh 0 ((tw 𝔸 R o).obj Q) ≅ (coh 0 Q).twist o) from Rate.Fast.rows_tw 0 o Q)
  exact .of_iso e.symm ⟨fun a => g.app ⟨_, a.2⟩, fun a b _ m => g.comm ⟨_, a.2⟩ ⟨_, b.2⟩ (by simpa using m)⟩ fun a m => (k ⟨_, a.2⟩ m).imp_right
    (le_of_eq_of_le (congrArg₂ (· - ·) (Tests.Mods.row_tw ..) (len_congr ((GrMod.eval _ _ _).mapIso e))))

open Grand FormsAsCovers.Rate.Fast in
theorem IsNearIsoOnRows.direct (h : IsNearIsoOnRows η V Q W T) (f : AxesMap 𝔸' 𝔸) : IsNearIsoOnRows η (V.restrict f.deg f.ring f.mem) (Far.Line.direct f Q) (f.deg ⁻¹' W) (f.deg ⁻¹' T) := by
  obtain ⟨⟨g, k⟩, ⟨e⟩⟩ := And.intro h (Far.Line.coh_direct f 0 Q)
  refine .of_iso e.symm ⟨fun a => g.app ⟨_, a.2⟩, fun a b s m => ?_⟩ fun a m => (k ⟨_, a.2⟩ m).imp_right
    (le_of_eq_of_le (congrArg₂ (· - ·) (Far.Line.row_direct ..) (Far.Line.len_direct ..)))
  rw [V.restrict_act _ _ f.mem m]
  exact (g.comm ⟨_, a.2⟩ ⟨_, b.2⟩ (f.deg.map_sub .. ▸ f.mem _ _ m)).trans (congrArg (_ ≫ ((isFinite R).ι ⋙ Frame.points R).map ·) ((coh 0 Q).restrict_act _ _ f.mem m).symm)

end

variable [Module ℝ G] [NeZero r] {ι : Type} {A : Rich 𝔸} (D : Scale ι A) {R R' : ι → Type} [∀ i, Ring (R i)] [∀ i, Algebra ℚ (R i)] [∀ i, BigLength (R i)]
  [∀ i, Ring (R' i)] [∀ i, Algebra ℚ (R' i)] [∀ i, BigLength (R' i)] {V : ∀ i, GrMod 𝒜 (ModuleCat.{0} (R i))} {V' : ∀ i, GrMod 𝒜 (ModuleCat.{0} (R' i))} {x x' : ι → ℝ}

namespace Scale

abbrev rows (i : ι) : Set G := window (D.κ i) (D.h i) (reach r)

variable (V x η) in
def Reads : Prop := ∃ (M : ∀ i, GrMod 𝒜 (Spaces (R i))) (Q : ∀ i, 𝔸.Mod (R i)), IsDeep (L := fun i => D.stage (R i) i) D.𝒰 Q ∧
  ∀ᶠ i in D.𝒰, Casts (V i) ((rowModuleFunctor _ 𝒜).obj (M i)) (D.κ i) (D.h i) (reach r) η ∧ IsNear (D.κ i) (D.h i) (reach r) (M i) (Q i) η ∧ D.t (Q i) = x i

theorem reads {Q : ∀ i, 𝔸.Mod (R i)} (deep : IsDeep (L := fun i => D.stage (R i) i) D.𝒰 Q) (pos : 0 ≤ η)
    (k : ∀ᶠ i in D.𝒰, (∀ a ∈ D.rows i, elen ((V i).obj a) ≠ ∞) ∧ IsNearIsoOnRows η (V i) (Q i) (D.rows i) ((fun n : ℕ => n • D.h i) '' Icc 1 (reach r))) : D.Reads η V (D.t <| Q ·) := by
  refine ⟨fun i => coh 0 (Q i), Q, deep, ?_⟩
  filter_upwards [k, deep.has] with i ⟨fin, g, k⟩ has
  have zero (a) : isoError ((𝟙 (coh 0 (Q i)) :).app a) ≤ η := (isoError_eq_zero_iff.2 (IsIso.id _)).trans_le pos
  exact ⟨⟨fin _, g, fun n m => (k _ ⟨n, m, rfl⟩).1⟩, ⟨has, ⟨_, 𝟙 _, 𝟙 _, fun _ _ => ⟨⟨has.inverts _, has.inverts _, has.inverts _⟩, zero _, zero _⟩⟩,
    fun n m => (k (rung m) ⟨n, m, rfl⟩).2⟩, rfl⟩

theorem exists_reads {N} {M : Weak N D.𝒰 fun i => D.stage (R i) i} (ρ : M.FiniteModuleReading (reach r)) {X Y} (x : M.Steady X) (y : M.Steady Y) (pos : 0 < η) (reg : M.KoszulHomologyLE Y X η) :
    ∃ x, D.Reads (N * η) (R := R) (fun i => (Y i).mod (X i)) x ∧ ∀ (s : ℤˣ), ∀ ε > 0, ∀ᶠ i in D.𝒰, |D.bracket (R := R) s (ρ.mod Y X) - (s : ℤ) * x i| ≤ 3 * reach r ^ 2 * (N * η) + ε :=
  let ⟨Q, deep, near⟩ := ρ.rounds x y pos reg
  ⟨_, ⟨_, Q, deep, near.mono fun _ k => ⟨k.1, k.2, rfl⟩⟩, fun s _ => abs_rank_sub (D.extends_bracket R s) deep (near.mono fun _ => And.right)⟩

variable (𝔸) in
structure Sample where
  {R : Type}
  [ring : Ring R]
  [algebra : Algebra ℚ R]
  [length : BigLength R]
  V : GrMod 𝒜 (ModuleCat.{0} R)
  M : GrMod 𝒜 (Spaces R)
  Q : 𝔸.Mod R

attribute [instance] Sample.ring Sample.algebra Sample.length

variable {D} in
set_option maxHeartbeats 800000 in
theorem Reads.same [HasStandard 𝔸] {e e' : ℝ} {c c' : ι → ℝ≥0} (h : D.Reads e V x) (k : D.Reads e' V' x') (η0 : 0 ≤ η) (pos : 0 < ε)
    (le : ∀ᶠ i in D.𝒰, (c i ≤ 1 ∧ c' i ≤ 1) ∧ (c i * e ≤ η ∧ c' i * e' ≤ η) ∧ IsOnto (V' i) (D.κ i) (D.h i) (reach r))
    (same : ∀ᶠ i in D.𝒰, ∀ {α β : Type} [Fintype α] [Fintype β] (a : α → D.rows i) (b : β → D.rows i) (s : α → β → B), (∀ i j, s i j ∈ 𝒜 (b j - a i)) →
      ∃ y ≠ ∞, c i * 𝔤 (matrix (V i) (a · |>.1) (b · |>.1) s).range ⊥ = y ∧ c' i * 𝔤 (matrix (V' i) (a · |>.1) (b · |>.1) s).range ⊥ = y) :
    ∀ᶠ i in D.𝒰, |c i * x i - c' i * x' i| ≤ slack r * η + ε := by
  obtain ⟨⟨M, Q, deep, near⟩, M', Q', deep', near'⟩ := And.intro h k
  filter_upwards [le, same, near, near', D.agree (deep.modulus.add deep'.modulus) pos η0] with i ⟨one, le, onto⟩ same near near' agree
  have t {R : Type} [Ring R] [BigLength R] {Q : 𝔸.Mod R} (has : (D.κ i).Has (D.h i) Q) : Tendsto (fun θ => (D.κ i).gauge (D.h i) θ Q) (𝓝[>] 0) (𝓝 0) := by
    simpa using! has.thick.add ((tendsto_id.mono_left nhdsWithin_le_nhds).mul_const (size (D.h i) Q))
  let p (k : Bool) : Sample 𝔸 := cond k ⟨V i, M i, Q i⟩ ⟨V' i, M' i, Q' i⟩
  let _ (k : Bool) : BigLength (p k).R := (p k).length
  let w (k : Bool) : ℝ≥0 := cond k (c i) (c' i)
  have casts (k : Bool) : Casts (p k).V ((rowModuleFunctor _ 𝒜).obj (p k).M) (D.κ i) (D.h i) (reach r) (cond k e e') := by cases k; exacts [near'.1, near.1]
  rw [← near.2.2, ← near'.2.2]
  refine eventually_pure.1 (agree (U := pure ()) (R := fun k _ => (p k).R) (c := fun k _ => w k) (M := fun k _ => (p k).M) (Q := fun k _ => (p k).Q) (e := fun k _ => cond k e e')
    (V := fun k _ => (p k).V) ⟨fun k a m => ⟨_, .of_forall fun _ => (ENNReal.coe_toNNReal (ENNReal.mul_ne_top ENNReal.coe_ne_top ((casts k).finite m))).ge⟩,
      fun a b s m => (same a b s m).imp fun _ h => ⟨h.1, fun k => tendsto_const_nhds.congr fun _ => by cases k; exacts [h.2.2.symm, h.2.1.symm]⟩⟩
    (fun k a => ⟨w k * len ((p k).M.obj a), .of_forall fun _ => le_rfl⟩) (fun _ => onto) (fun k _ => casts k) (fun k _ => by cases k; exacts [⟨near'.2.1, le.2⟩, ⟨near.2.1, le.1⟩])
    (fun k θ m _ => ?_) (by simpa using! (t near.2.1.has).add (t near'.2.1.has)))
  cases k
  exacts [(mul_le_of_le_one_left (Kind.gauge_nonneg m.1) one.2).trans (le_add_of_nonneg_left (Kind.gauge_nonneg m.1)),
    (mul_le_of_le_one_left (Kind.gauge_nonneg m.1) one.1).trans (le_add_of_nonneg_right (Kind.gauge_nonneg m.1))]

end Scale
end FormsAsCovers.Summit.Generic
