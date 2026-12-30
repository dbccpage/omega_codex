import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.QuotientComparison.Conversion.Roof
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.QuotientComparison.LineProduct.SubspacesOfCover
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.QuotientComparison.Modules.SubspaceSupport
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.RankFunctions.AlmostRegularity

set_option backward.isDefEq.respectTransparency false

namespace FormsAsCovers.Summit.Robustness.Compare

open CategoryTheory GaussianFoundations.Laurent RamanujanBound RamanujanBound.Axes Filter Topology Transport Values Tests.Filtration
open QuaternionForms (Rk saturated_iff_fg)
open Grand.Limit (Divisors IsConvex)
open Transport.Frame (rowsOf irreg Below IsSharp rowModuleFunctor gauge_eq)
open Summit.Near (EvenSiteBaseChange)
open Summit.Model.Over (mul)
open FormsAsCovers.Shear (tw)
open Weak (ample)
open Products.Rough (ex dm HasLengths submoduleKoszulLength hom_act convex_of convex_smul)
open scoped ENNReal

variable {P : Type} [Divisors P] {d K N : ℕ} [NeZero d] {X : Summit.Model P d} {Y : X.Over} {H : (convex P).Convex} [Fact (X.IsBig H)] {𝕋 : EvenSiteBaseChange Y} {a b e h p t : Deg H} {η m : ℝ}
  {Δ : Set (Deg H)} {M W : GrMod (Y.all.deg H) (ModuleCat.{0} 𝕋.base.Cᵐᵒᵖ)} {I : Products.GradedSubmodules M}

variable (Δ p K a) in
structure IsSpot : Prop where
  under : IsUnder Δ p a
  low : ample H (a - p)
  high : IsConvex (K • p - a).1

variable (I Δ p t K η m) in
structure Deck where
  w : Fin (d + 1) → Subring.center Y.Ring
  A : Space H 𝕋
  Z : Rel M A.R
  {r : ℝ}
  {pos : 0 < r}
  ρ : A.Roof pos
  gen : Generated A.R
  map : Z.IsMap
  rank : r * X.vol p = m
  onto {a : Deg H} : ample H a → I.1 a ≤ bwd (Z.row a) ⊤
  fits {a : Deg H} : IsSpot (Δ := Δ) (p := p) (K := K) a → ample H a ∧ ρ.Fits t η a

variable (d K) in
theorem exists_deck (B : ℝ) (pos : 0 < η) : ∃ ω > 0, ∀ᶠ θ : ℝ in 𝓝[>] 0, ∃ m > 0, ∀ {P : Type} [Divisors P] {X : Summit.Model P d} {Y : X.Over} {H} {𝕋 : EvenSiteBaseChange Y} [Fact (X.IsBig H.1)]
    (Γ : Bed H 𝕋) {e p : Deg H}, Γ.G e → IsConvex e.1 → ample H p → (∃ δ > (0 : ℝ), δ • H.1 ≤ p.1) →
    (∀ x ∈ Set.Icc (1 / 2 : ℝ) 1, Γ.R.dim (x • p + e) ≤ B ∧ Hall Γ.R (x • p + e) (θ • p) ω) → ∀ {M M' : GrMod (Y.all.deg H) (ModuleCat.{0} 𝕋.base.Cᵐᵒᵖ)} {ι Δ} (f : M' ⟶ M), Γ.R.IsRowMatrixModel M' ι →
    Set.Countable Δ → ∀ w, ∃ T : Deck (I := Products.Rough.twist (Products.GradedSubmodules.map f (Products.GradedSubmodules.gen (a := e) ⊤)) e) (Δ := Δ) (p := p) (t := (θ / 2) • p - p) K η m,
    T.w = w ∧ ∀ ⦃a S U⦄, Set.range GaussianFoundations.TestsBoundedBy.odd ⊆ S → LiesOn S ((Submodule.comap (f.app (a + e)).hom U).map (ι (a + e))) → LiesOn S (fwd (T.Z.row a) U) := by
  obtain ⟨ω, ω0, main⟩ := exists_dense d K B pos
  refine ⟨ω, ω0, ?_⟩
  filter_upwards [main, Ioc_mem_nhdsGT (one_half_pos (α := ℝ))] with θ ⟨m, m0, main⟩ ⟨θ0, θ1⟩
  refine ⟨m, m0, fun {P _ X Y H 𝕋} big Γ e p good cv am eff hall M M' ι Δ f of count w => ?_⟩
  obtain ⟨A, Z, lies, gen, spec⟩ := Γ.exists_lying good cv of f
  have row x (m : x ∈ Set.Icc (1 / 2 : ℝ) 1) := (spec (a := x • p) (Transport.IsAmple.smul (A := Y.all.rich H) am (one_half_pos.trans_le m.1))).2.2.2.imp (·.trans (hall x m).1)
    fun k => k (v := θ • p) (Divisors.smul_mem θ0.le (Weak.isConvex_of_ample am)) (hall x m).2
  have seed := (row (1 - θ) ⟨by linarith only [θ1], by linarith only [θ0]⟩).2.2 ω ω0
  rw [add_right_comm, show (1 - θ) • p + θ • p = p by module] at seed
  obtain ⟨r, r0, ρ, rank, fits⟩ := main gen am eff (fun x m => (row x m).imp_right And.left) ⟨Γ.R.dim_nonneg _, by simpa using (hall 1 (by norm_num)).1⟩ seed Δ count
  exact ⟨⟨w, A, Z, ρ, gen, fun _ g => (spec g).imp_right And.left, rank, (spec · |>.2.2.1),
    fun {a} s => ⟨add_sub_cancel p a ▸ (ample H).add am (Weak.isConvex_of_ample s.low), fits a s.1 s.2 s.3⟩⟩, rfl, lies⟩

theorem Deck.converts (T : Deck (I := I) (Δ := Δ) (p := p) (t := t) K η m) [HasLengths W] (g : M ⟶ W) (am : IsAmple (Y.all.rich H) h) (pos : 0 ≤ η) :
    ∃ S : Products.GradedSubmodules (Free.module 𝕋.base T.pos H), (∀ ⦃a⦄, ample H a → LiesOn (.range GaussianFoundations.TestsBoundedBy.odd) (fwd (T.Z.row a) (g.app a).hom.ker) →
      letI V := Link.lifts t T.Z T.ρ (g.app a).hom.ker; V ≤ S.1 (a + t) ∧ Rk (S.1 (a + t)) V ≤ .ofReal (submoduleKoszulLength (Values.axesOf am T.w).cen h (⊤ : Products.GradedSubmodules W) a)) ∧
    ∀ ⦃e : Deg H⦄ ⦃N⦄, IsConvex e.1 → (∀ n ∈ Set.Icc 1 (N + margin d), letI a := n • h + e
      IsSpot (Δ := Δ) (p := p) (K := K) a ∧ submoduleKoszulLength (Values.axesOf am T.w).cen h (⊤ : Products.GradedSubmodules W) a ≤ η ∧ ex ⊤ ((I.1 a).map (g.app a).hom) ≤ η) →
      Converts h N (2 * η) (W.twist e) (Products.Rough.twist S (e + t)) := by
  have map : (T.Z.map g).IsMap := fun a p => ⟨by rw [Rel.image_map]; exact (T.map p).1, le_zero_iff.1 (le_trans (Rk.mono (fun v m => by
    obtain ⟨_, z, w, r, ⟨⟩⟩ := mem_relationPreimage_iff.1 m; exact ⟨w.1, mem_relationPreimage_iff.2 ⟨_, z, r⟩, rfl⟩) (Submodule.map_bot _).le) ((Rk.map_le (g.app a).hom ..).trans (T.map p).2.le))⟩
  obtain ⟨S, sub⟩ := T.ρ.exists_sub (Space.keeps_cl ((T.Z.map g).keeps ⊥)).1 t
  refine ⟨S, fun a p odd => ?_, fun e N cv l => (T.ρ.converts T.gen map sub cv (Values.axesOf am T.w) (ample_of am) pos fun n m => ?_).1⟩
  · have jump := (map.plus_le p (Values.axesOf am T.w) am.nef (ample_of am) ((T.Z.map g).keeps ⊥) rfl).trans (add_le_add (mul_nonpos_of_nonneg_of_nonpos (by positivity) (by simp)) le_rfl)
    have up := Space.le_plus ((T.Z.map g).keeps ⊥) (Weak.isConvex_of_ample p)
    have eq : S.1 (a + t) = (bwd (T.ρ.row _) (raised (values 𝕋) (T.A.plus ((T.Z.map g).image ⊥) a))).comap (Submodule.subtype _) := by
      rw [raised, le_antisymm (saturated_iff_fg.2 Space.fg_plus (by simp)) (Rk.le_closure (T.A.plus _ _))]; exact Submodule.ext (sub p rfl)
    rw [eq, Link.lifts, borne, raised_mixed odd, Submodule.comap_inf, Submodule.comap_subtype_self, top_inf_eq]
    generalize T.A.plus _ _ = V at jump up
    rw [Rel.image_map] at jump up
    refine ⟨Submodule.comap_mono (relationPreimage_mono_right (raised_mono _ up)), (Rk.comap_le ..).trans ((Rk.map_le ..).trans ((Rk.inf_inf ..).trans ?_))⟩
    grw [Rk.self, Rk.comap_le, rk_raised, zero_add, ← Rk.ofReal_real]
    exact ENNReal.ofReal_le_ofReal (jump.trans_eq (zero_add _))
  obtain ⟨spot, reg, onto⟩ := l n m
  exact ⟨⟨(Products.Rough.submoduleKoszulLength_twist (Z := ⊤)).trans_le reg, (Products.Rough.ex_mono le_rfl
    (show _ ≤ bwd ((T.Z.map g).row (n • h + e)) ⊤ from Submodule.map_le_iff_le_comap.2 fun v m =>
    let ⟨w, _, r⟩ := mem_relationPreimage_iff.1 (T.onto (T.fits spot).1 m); mem_relationPreimage_iff.2 ⟨w, trivial, _, r, rfl⟩)).trans onto⟩, (T.fits spot).2⟩

theorem exists_under {Z : Deg H} {C : ℝ} (count : Δ.Countable) (cv : IsConvex Z.1) (pos : 0 < C) (le : Z.1 ∈ Set.Icc 0 (C • H.1)) :
    ∃ S : Set (Deg H), S.Countable ∧ ∀ a ∈ Δ, ∀ b : ℝ, IsConvex (a + b • Z - p).1 → IsUnder S p (a + b • Z) := by
  refine ⟨_, count.image2 (Set.countable_univ (α := ℚ)) fun a q => a + (q : ℝ) • Z, fun a m b c δ z => ?_⟩
  obtain ⟨q, x, y⟩ := exists_rat_btwn (lt_add_of_pos_right b (div_pos z pos))
  refine ⟨_, ⟨a, m, q, trivial, rfl⟩, show Covers.Cvx _ from ((Covers.Cvx.of c).add ((Covers.Cvx.of cv).smul (sub_nonneg.2 x.le))).congr, fun i => ?_, fun i => ?_⟩
  all_goals have u : 0 ≤ Z.1 i := le.1 i; have v : Z.1 i ≤ C * H.1 i := le.2 i; dsimp
  · gcongr
  grw [y, add_mul, ← add_assoc]; nth_grw 2 [v]; exact le_of_eq (by field_simp)

end FormsAsCovers.Summit.Robustness.Compare
