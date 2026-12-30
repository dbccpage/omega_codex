import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.QuotientComparison.BaseTransport.ExactSubmodules.ScalarTransport
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.QuotientComparison.BaseTransport.ExactSubmodules.ScalarsPreserveTorsion
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.QuotientComparison.Relations.DegreeGrid
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.QuotientComparison.Relations.BetweenRays

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace FormsAsCovers.Summit.Robustness.Along
open GaussianFoundations GaussianFoundations.Laurent QuaternionForms Grand.Variety Filter Topology Summit.Model Summit.Model.Over Matrix
open GaussianFoundations.TestsBoundedBy (even odd spare)
open Grand.Limit (Divisors IsConvex)
open Weak (ample)
open Summit.Prime.Pairs (Leaf toHalf)
variable {B : Summit.Prime.Ground} {P P₀ F I J ι : Type} [Divisors P] [Divisors P₀] [Countable I] [Fintype ι] [DecidableEq ι] {d d₀ m : ℕ} {X : Summit.Model P d}
  {X₀ : Summit.Model P₀ d₀} {H : (convex P).Convex} {A : B.Tame tripleUltrafilter} {𝒰 : Ultrafilter I} {c : B.Cell 𝒰} {𝕋 : Summit.Near.EvenSiteBaseChange X.self}
  {χ : Change X.self.C X.self.Fn 𝕋.base.C 𝕋.base.Fn} {T : ι → Leaf H 𝕋 χ} {O : Compare.Order X H} {U : ∀ a, Submodule 𝕋.base.Cᵐᵒᵖ ((Summit.Prime.Pairs.total T).obj a)}

set_option maxHeartbeats 400000 in
theorem exists_baseTransport_of_cell (s : B.SplitsAt 𝒰) {h : B.SplitsAt tripleUltrafilter} {π : ι → I → ℕ × ℕ × ℕ} {e : ∀ l, 𝒰.map (π l) = tripleUltrafilter} {Q : ι → Summit.Prime.Inner X.self H A}
    {φ ρ : Op (c.Λ m).L →+* 𝕋.base.C} (u : ∀ l, Stem (T l) (summand h e Q φ l)) (side) (site : ∀ l, φ.comp (Q l).hide = ρ) {S} (taken : O.taken = S) (reads : c.Reads m ρ B.sites S)
    (few : S.Countable) {k : Deg H → ℕ} {val : ∀ a, (Summit.Prime.Pairs.total T).obj a →ₗ[𝕋.base.Cᵐᵒᵖ] Fin (k a) → 𝕋.base.C}
    (chart : ∀ a S (U : Submodule _ ((Summit.Prime.Pairs.total T).obj a)), Compare.LiesOn S (U.map (Summit.Prime.Pairs.chart T a)) → Compare.LiesOn S (U.map (val a)))
    {pull S₀ 𝓒} {f : X₀.Lower X pull} (big : X.IsBig H) (base : IsBase (Y := X.self) O.Z f S₀ 𝓒) (flat : ∀ l, IsFlat (exps f 𝓒) (summand h e Q φ l)) (am : ample H O.p)
    (mem : ∀ g ∈ O.base, Summit.Transport.ground X.self g ∈ S₀)
    (smul : ∀ l {a b : Deg H} {s} (g : 𝔖), s ∈ X.self.all.sec ↑(b - a) → (summand h e Q φ l).act a b (g • s) = spare g • (summand h e Q φ l).act a b s) {j : F → _} {ψ}
    (obeys : ∀ l, Obeys (Q l) j ψ ⊤) (value : ∀ y ∈ S₀, Lies O.takenᶜ y → ∃ x, j x = y ∧ Lies B.sitesᶜ (ψ x)) {rows : Set (Deg H)}
    (each : ∀ a ∈ rows, ample H a ∧ (∀ l, ∀ x ≥ (0 : ℝ), (u l).IsLevel a (a + x • O.Z)) ∧ ((toHalf T side true).app a).hom.ker ⊓ ((toHalf T side false).app a).hom.ker ≤ U a ∧
      IsScalar (scalars m c ρ) S ((U a).map ((down u).app a)) ∧ ∀ t, IsScalar (scalars m c ρ) S (slice u t a)) :
    ∃ V, Compare.BaseSurjectionDatum val (fun j a => ((toHalf T side j).app a).hom.ker) U rows O V := by
  subst taken
  refine exists_baseSurjectionDatum_scalars u side chart big base flat few am mem smul fun a i => ?_
  obtain ⟨am, level, le, fair, parts⟩ := each a i
  have inside (t) : slice u t a ≤ Mx.img ((sum X.self.all (summand h e Q φ)).act a a 1) :=
    (Submodule.map_mono (Submodule.pi_mono fun l _ => LinearMap.map_le_range.trans ((u l).range_le am))).trans (heap_img _).le
  refine ⟨am, level, le, fair.stays, fun W seq b cv pos E i => IsScalar.isLinear s (i.elim (· ▸ fair) fun ⟨t, e⟩ => e ▸ parts t) big (u · |>.stiff) seq site reads few am cv pos
    (fun l _ _ p q ε z => (obeys l p q ε z).imp fun _ => .imp_right (·.filter_mono le_top)) (fun y k => value y k.1 k.2) ?_⟩
  obtain rfl | ⟨t, rfl⟩ := i
  exacts [(Submodule.map_mono le_top).trans ((map_down u (low := ∅) (by simp)).trans_le (inside ∅)), inside t]

variable {n : ι → Deg H → ℕ} {R : ∀ l, Weak.Rows 𝕋.base.C (ample H) (n l) X.self.all.sec}

theorem IsScalar.spread (u : ∀ l, Stem (T l) (R l)) (𝒯 : ι → Set (Deg H)) (side) {Z S V} {x y : ι → 𝕋.base.C} {r : ∀ l, (T l).Row (x l) (y l) 0} {a b : Deg H} (p : IsConvex b.1)
    (q : IsConvex (a - b).1) (h : ∀ z : Subring.center X.self.Ring, z.1 ∈ X.self.all.sec ↑(a - 0) →
      IsScalar Z S (((Summit.Prime.Pairs.relation r V).map (Compare.hit _ 0 a z)).map ((down u).app a))) (k : IsScalar Z S (slice (fun l => (u l).clean (𝒯 l)) .univ a)) :
    IsScalar Z S ((Summit.Prime.Pairs.spread 𝒯 side V r b (a - b) a).map ((down u).app a)) := by
  rw [Summit.Prime.Pairs.spread, Submodule.map_sup, Submodule.map_iSup, ← Finset.sup_univ_eq_iSup]
  refine .sup (Finset.sup_induction .bot (fun _ x _ => x.sup) fun i _ => ?_) ?_
  · obtain ⟨z, e⟩ : ∃ z : Subring.center X.self.Ring, Summit.Prime.Pairs.words X.self b (a - b) i = z :=
      ⟨Summit.Prime.Pairs.axesAt _ (a - b) i.1 * Summit.Prime.Pairs.axesAt _ b i.2, by rw [Summit.Prime.Pairs.words, Subring.coe_mul]⟩
    have mem := Summit.Prime.Pairs.words_mem (𝕐 := X.self) p q i
    rw [e, add_sub_cancel] at mem; rw [e]; exact h z mem
  rwa [← map_down (A := Summit.Prime.Pairs.dead T 𝒯 side true a ⊓ Summit.Prime.Pairs.dead T 𝒯 side false a) (fun l => (u l).clean (𝒯 l)) fun v =>
    ((mem_side (T := fun l => (T l).clean (𝒯 l)) side).and (mem_side (T := fun l => (T l).clean (𝒯 l)) side)).trans
      ⟨fun h l _ => by cases e : side l; exacts [h.2 l (by simpa), h.1 l (by simpa)], fun h => by constructor <;> exact fun l _ => h l (by simp)⟩] at k

set_option maxHeartbeats 400000 in
theorem still (u : ∀ l, Stem (T l) (R l)) (side) {w : Compare.Wish X H J} {Z} (few : O.taken.Countable) (inj : ∀ l (a : Deg H), IsConvex a.1 → Function.Injective ((T l).val a))
    (const : ∀ l a c, (R l).act a a (X.self.const c) = ev (𝕋.change.j (.mk late c)) • (R l).act a a 1) (cZ : IsConvex O.Z.1) (poles : ∀ o ∈ w.poles, ∃ t ≥ (0 : ℝ), t • O.Z = o)
    (level : ∀ a ∈ w.rows, ample H a ∧ ∀ l, ∀ x ≥ (0 : ℝ), (u l).IsLevel a (a + x • O.Z))
    (each : ∀ a ∈ w.all, ample H a ∧ IsScalar Z O.taken ((U a).map ((down u).app a)) ∧ ((toHalf T side true).app a).hom.ker ⊓ ((toHalf T side false).app a).hom.ker ≤ U a)
    (kills : ∀ l a, ample H a → ∀ z ∈ O.𝒵, 1 ∈ X.self.all.sec ↑(a + z - a) → ∀ v ∈ (T l).Y.row a, Compare.hit (T l).V a (a + z) 1 v ∈ (T l).X.row _) :
    Compare.Still w O (toHalf T side) U where
  slim a p := ⟨by
    rw [← LinearMap.ker_eq_bot.2 (show Function.Injective (Summit.Prime.Pairs.chart T a) from flatten_injective.comp (.piMap fun l => (inj l a p).comp Subtype.val_injective)), ← Rk.map_bot]
    exact finite⟩
  apart a := eq_top_iff.2 fun v _ => Submodule.mem_sup.2 ⟨fun l => cond (side l) 0 (v l), (Summit.Prime.Pairs.mem_ker T side).2 fun l e => by rw [e]; exact zero_mem _,
    fun l => cond (side l) (v l) 0, (Summit.Prime.Pairs.mem_ker T side).2 fun l e => by rw [e]; exact zero_mem _,
    funext fun l => show cond (side l) 0 (v l) + cond (side l) (v l) 0 = v l by cases side l <;> simp⟩
  const a i x off := Rk.eq_zero <| by
    obtain ⟨p, fair, le⟩ := each a i
    rintro _ ⟨v, m, rfl⟩
    refine (Submodule.comap_map_eq_self (f := (down u).app a) fun v k =>
      le ⟨(mem_side side).2 fun l _ => ker_down u p k l, (mem_side side).2 fun l _ => ker_down u p k l⟩).le (Set.mem_of_eq_of_mem (α := _ → 𝕋.base.C) (funext fun r => ?_)
        (fair.smul_mem few (lies_move even (𝕋.change.j.lies_iff.2 ((UltraPower.diag late).lies_iff.2 ((UltraPower.diag late).lies_iff.2 off)))) _ ⟨v, m, rfl⟩))
    have mem : X.self.const (fun _ => UltraPower.diag late x) ∈ X.self.all.sec ↑(a - a) := by rw [sub_self]; exact X.self.const_mem_sec _
    have key (l) : (u l).app a (Compare.hit (Summit.Prime.Pairs.total T) a a (X.self.const fun _ => UltraPower.diag late x) v l).1 =
        ev (𝕋.change.j (.mk late fun _ => UltraPower.diag late x)) • (u l).app a (v l).1 := by
      obtain ⟨t, e : _ *ᵥ t = _⟩ := (u l).range_le p ⟨(v l).1, rfl⟩
      rw [total_act mem, (u l).act p p mem, const, smul_mulVec, ← e, mulVec_mulVec, (R l).mul_one ((R l).one a)]
    exact congrFun (key _) _
  level j a i o k x z := by
    obtain ⟨⟨t, t0, rfl⟩, p, level⟩ := And.intro (poles o k) (level a i)
    rw [add_assoc, ← add_smul]
    exact congrArg ENNReal.toReal (side_level u side (level · _ (add_nonneg t0 z)) p ((ample H).add p (Divisors.smul_mem (add_nonneg t0 z) cZ)) j)
  kills j a p z i := by
    by_cases mem : 1 ∈ X.self.all.sec z; swap
    · rw [show X.self.all.of z 1 = 0 from dite_eq_right mem]; generalize Summit.Prime.Pairs.half T side j = M; simp
    rw [show X.self.all.of z 1 = X.self.all.of (a + z - a) 1 by rw [add_sub_cancel_left]]
    refine ModuleCat.hom_ext (LinearMap.ext ((Summit.Prime.Pairs.toHalf_onto T side j).forall.2 fun v => (Compare.map_sectionAction (toHalf T side j) v).symm.trans ?_))
    exact (Summit.Prime.Pairs.mem_ker T side).2 fun l _ => (total_act (Link.Wide.Cone.up mem a) v l).symm ▸ kills l a p z i (Link.Wide.Cone.up mem a) _ (v l).2

end FormsAsCovers.Summit.Robustness.Along
