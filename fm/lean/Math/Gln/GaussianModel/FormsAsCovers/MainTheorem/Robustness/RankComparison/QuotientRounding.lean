import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.RankComparison.FreeSheafConversion

noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace FormsAsCovers.Summit.Robustness.Compare

open CategoryTheory GaussianFoundations.Laurent RamanujanBound RamanujanBound.Axes Filter Topology Transport Values Tests.Filtration
open QuaternionForms (Rk)
open Grand.Limit (Divisors IsConvex)
open Transport.Frame (rowsOf irreg Below IsSharp rowModuleFunctor gauge_eq)
open Summit.Near (EvenSiteBaseChange)
open Summit.Model.Over (mul)
open FormsAsCovers.Shear (tw)
open Weak (ample)
open Products.Rough (ex dm HasLengths submoduleKoszulLength hom_act convex_of convex_smul)
open scoped ENNReal

variable {P : Type} [Divisors P] {d N : ℕ} [NeZero d] {X : Summit.Model P d} {Y : X.Over} {H : (convex P).Convex} {𝕋 : EvenSiteBaseChange Y} {a b h : Deg H} {u η m C : ℝ}

theorem below_back (nef : h ∈ (Y.all.rich H).nef) {o : ℕ} (l : d ≤ o) (E : Y.Cx H) : Below (Y.all.rich H) h ((d + 1) * cost d o) 1 E ((tw _ _ (o • h)).obj E) := by
  have := cost_twist_constant_pos d o; have := size_nonneg h ((tw _ _ (o • h)).obj E)
  refine ⟨one_pos, by positivity, ?_, fun s p _ _ => ?_⟩
  · grw [← d.cast_nonneg (α := ℝ), zero_add, one_mul, one_mul, ← size_twists nef (dom_nsmul nef o).2 (neg_add_cancel _)]
    simp only [size_eq_sum, Tests.Mods.row_tw, add_zero, le_rfl]
  grw [← mul_nonneg p this, add_zero, one_mul, loss_eq_sum]
  rw [mul_assoc]
  refine (Finset.sum_le_card_nsmul _ _ (cost d o * loss h _ s ((tw _ _ (o • h)).obj E)) fun n m => ?_).trans_eq (by rw [Finset.card_range, nsmul_eq_mul, Nat.cast_succ])
  refine le_of_eq_of_le ?_ (cost_lossAt_le_const_mul_loss (K := o) nef (Dom.of_abs nef (x := n - o) ?_) _ s ((tw _ _ (o • h)).obj E))
  · rw [lossAt_tw]; congr 1 <;> module
  exact abs_sub_le_of_nonneg_of_le n.cast_nonneg (mod_cast (Finset.mem_range_succ_iff.1 m).trans l) o.cast_nonneg le_rfl

omit [NeZero d] in
theorem koszulLength_top_quotient_twist {M : Y.Mod H} (S : Products.GradedSubmodules M) (z : Fin (d + 1) → _) :
    submoduleKoszulLength z h (⊤ : Products.GradedSubmodules (Products.GradedSubmodules.quot (Products.Rough.twist S b))) a = submoduleKoszulLength z h (⊤ : Products.GradedSubmodules (Products.GradedSubmodules.quot S)) (a + b) :=
  Products.Rough.submoduleKoszulLength_twist (M := Products.GradedSubmodules.quot S) (Z := ⊤)

variable [Fact (X.IsBig H)] {M : GrMod (Y.all.deg H) (ModuleCat.{0} 𝕋.base.Cᵐᵒᵖ)} (T : Tower N h u η m M) (cv : IsConvex (u • h).1) (am : IsAmple (Y.all.rich H) h)

namespace Tower

abbrev first := (Free.sheaf 𝕋.base T.pos H).twist _ cv

abbrev sheaf := (T.first cv).twist _ (convex_nsmul am.nef (d + 1))

structure Side (σ : Stability (𝕋.base.flat.Cx H)) (o K : ℕ) (c : ℝ) (D : Set (P → ℝ)) (W : GrMod (Y.all.deg H) (GenericFibreTheory.Rational.Spaces 𝕋.base.Cᵐᵒᵖ))
    (g : M ⟶ ((rowModuleFunctor _ _).obj W).twist (start d h)) where
  S : Products.GradedSubmodules (T.first cv).M
  Q : 𝕋.base.flat.Cx H
  π : (T.sheaf cv am).M ⟶ rowsOf Q
  linked : Values.Linked h (last d K) (2 * η) ((((rowModuleFunctor _ _).obj W).twist ((d + 1) • h)).twist (1 • h)) S
  close : IsClose h K (3 * (c * η)) ((Products.GradedSubmodules.quot S).twist ((d + 1) • h)) Q
  has : (kind _ H D).Has h Q
  quot : Exact.IsQuotient σ ((tw _ _ (o • h)).obj (T.sheaf cv am).cx) ((tw _ _ (o • h)).obj Q)
  below : Below (𝕋.base.flat.all.rich H) h c 1 Q (T.sheaf cv am).cx
  rows : ∀ x ∈ Set.Icc (1 : ℝ) K, ∀ ⦃a b⦄, x • h = a → (x + (d + 3 / 2)) • h = b → irreg Q a ≤ c * η ∧ Rk ⊤ (π.app a).hom.range ≤ .ofReal (c * η) ∧
    ∀ U ≤ (g.app b).hom.ker, Rk (g.app b).hom.ker U = 0 → letI V := (T.carry U).comap (Submodule.subtype _); Rk V (π.app a).hom.ker ≤ .ofReal (c * η) ∧ Rk (π.app a).hom.ker V ≤ .ofReal (c * η)

end Tower

set_option maxHeartbeats 1000000 in
theorem exists_side (k : Framing d C) {K n : ℕ} (rounds : Rounds k K n) (one : 0 < n) : ∃ c > (0 : ℝ), ∀ᶠ N : ℕ in atTop, ∀ {P : Type} [Divisors P] {X : Summit.Model P d} {Y : X.Over} {H h}
    {𝕋 : EvenSiteBaseChange Y} [Fact (X.IsBig H.1)] {z} {σ : Stability (𝕋.base.flat.Cx H)} {u η m M D W} (T : Tower (𝕋 := 𝕋) N h u η m M) (cv am)
    (g : M ⟶ ((rowModuleFunctor _ _).obj W).twist (start d h)),
    IsSharp (𝕋.base.flat.all.rich H) h C z σ → 0 < η → IsThick (T.sheaf cv am).cx → AreSmall Y D ((N : ℝ)⁻¹ • h) →
    (∀ a, Rk ⊤ (GrMod.Hom.app g a).hom.range = 0) → (∀ x ∈ Set.Icc (1 : ℝ) (2 * N), Ranks.koszulHomologyLength₃ am.axes W (x • h) ≤ η) →
    (∀ j ∈ Set.Icc 1 (2 * N), ∀ y : Deg H, y.1 ∈ D → W.act (j • h) (j • h + y) (Y.all.of y 1) = 0) → Nonempty (T.Side cv am σ k.o K c D W g) := by
  have : 0 < conversionConstantCost d := by unfold conversionConstantCost; positivity
  refine ⟨n * (conversionConstantCost d * 2) + n + 1, by positivity, ?_⟩
  obtain ⟨L, eq⟩ : ∃ L, last d K + n = L := ⟨_, rfl⟩
  filter_upwards [eventually_ge_atTop (L + margin d + 1)] with N large P _ X Y H h 𝕋 _ z σ u η m M D W T cv am g sharp pos thick small onto reg kills
  have top : (K + (d + 2) + n + margin d + 1 : ℝ) ≤ N := mod_cast eq ▸ large
  have := d.cast_nonneg (α := ℝ); have := K.cast_nonneg (α := ℝ); have := n.cast_nonneg (α := ℝ); have := (margin d).cast_nonneg (α := ℝ)
  obtain ⟨S, near, converts⟩ := T.converts g onto am pos.le fun x k => (Products.Rough.submoduleKoszulLength_twist (Z := ⊤)).trans_le ((Products.Rough.koszulDefect_top_rowModule (𝔸 := am.axes)).trans_le
    (add_smul x _ h ▸ reg _ ⟨by linarith [k.1], by linarith [k.2]⟩))
  have link := converts (1 / 2) L one_half_pos (by grw [← large]; push_cast; linarith)
  rw [show (1 / 2 : ℝ) • h + (u - 1 / 2) • h = u • h by module, twist_twist _ (show _ = 1 • h + (d + 1) • h by module)] at link
  let S' := Products.Rough.twist (Products.Rough.twist S (u • h)) ((d + 1) • h)
  have flaws (x : ℝ) (o : x ∈ Set.Icc (1 : ℝ) n) : submoduleKoszulLength sharp.ample.axes.cen h (⊤ : Products.GradedSubmodules (Products.GradedSubmodules.quot S')) (x • h) ≤ conversionConstantCost d * (2 * η) := by
    have := (converts (x + (d + 1 / 2)) 1 (by linarith [o.1]) (by push_cast; linarith [o.2])).flaw sharp.ample.axes rfl 1 (by simp)
    rw [koszulLength_top_quotient_twist] at this
    rwa [koszulLength_top_quotient_twist, koszulLength_top_quotient_twist, show x • h + (d + 1) • h + u • h = 1 • h + ((x + (d + 1 / 2)) • h + (u - 1 / 2) • h) by module]
  obtain ⟨Q, π, has, quot, below, rows⟩ := rounds sharp (T.sheaf cv am) S' (D := D) (η := conversionConstantCost d * (2 * η)) thick
    (small_of_le (Y := 𝕋.base.flat) small am.nef (inv_anti₀ (Nat.cast_pos.2 one) (by linarith))) (by positivity) flaws fun j ⟨p, q⟩ y i => by
      have mem : j + (d + 1) ∈ Set.Icc 1 L := by unfold last at eq; constructor <;> omega
      have old {a b v} (p : (j + (d + 1) + (d + 2)) • h = a) (q : a + y = b) (e : y = v) : ((rowModuleFunctor _ _).obj W).act a b (Y.all.of v 1) = 0 := by
        subst p q e
        exact (Functor.congr_map (ObjectProperty.ι _ ⋙ Frame.points _) (kills _ ⟨by omega, by unfold last at eq; omega⟩ _ i)).trans (Functor.map_zero ..)
      have new {a b} (p : (j + (d + 1)) • h = a) (q : a + y = b) (x) : (T.first cv).M.act a b (𝕋.base.flat.all.of y 1) x ∈ (Products.Rough.twist S (u • h)).1 b := by
        subst p q
        have := link.kills (b := (j + (d + 1)) • h + y) (by
          convert (ample H).add (v := (1 : ℝ) • h + y) (ample_nsmul am (n := j + d) (by omega)) ((small.dom i).of_le am.nef (Nat.cast_inv_le_one N)).1 using 1; module)
          _ mem (le_add_of_nonneg_right (small _ i).1) (old (by module) (by module) (add_sub_cancel_left ..).symm) x
        rwa [add_sub_cancel_left] at this
      exact new (by module) (by module)
  have le : n * (conversionConstantCost d * (2 * η)) + η ≤ (n * (conversionConstantCost d * 2) + n + 1) * η := by nlinarith
  have rk {V : Type} [AddCommGroup V] [Module 𝕋.base.flat.Cᵐᵒᵖ V] [Products.Rough.Finite' 𝕋.base.flat.C V] {A B : Submodule 𝕋.base.flat.Cᵐᵒᵖ V} {x} (l : ex A B ≤ x) : Rk A B ≤ .ofReal x :=
    (Rk.ofReal_real ..).ge.trans (ENNReal.ofReal_le_ofReal l)
  refine ⟨_, Q, π, link.linked _ (by omega), isClose_of π S' fun j o => ?_, has, quot, below.mono (by nlinarith), fun x l a b p q => ?_⟩
  · rw [Finset.mem_Icc] at o
    have near := rows j ⟨mod_cast o.1, mod_cast o.2⟩
    rw [Nat.cast_smul_eq_nsmul] at near
    have tri := Products.Rough.ex_triangle ⊤ (π.app (j • h)).hom.ker (S'.1 _)
    have map (U) : dm (.map (π.app (j • h)).hom U) = ex U (π.app (j • h)).hom.ker := Products.Rough.ex_map ..
    rw [Products.Rough.ex_of_le le_top, Products.Rough.length_top_rowModule] at near
    rw [← map, Submodule.map_top] at tri
    have : 0 ≤ n * (conversionConstantCost d * (2 * η)) := by positivity
    rw [map]; and_intros <;> linarith only [near, tri, le, pos, this]
  subst p q
  obtain ⟨h₁, h₂, h₃, h₄⟩ := rows x l
  refine ⟨by linarith only [h₁, le, pos], rk (by linarith only [h₂, le, pos]), fun U p q => ?_⟩
  obtain ⟨p, q⟩ := near _ ⟨by linarith [l.1], by linarith [l.2]⟩ (x • h + (d + 1) • h + u • h) (by module) U p q
  exact ⟨(Rk.mono_left p).trans (rk (h₃.trans (by linarith only [le, pos]))), (Rk.triangle ..).trans ((add_le_add (rk h₄) q).trans
    ((ENNReal.ofReal_add (by positivity) pos.le).ge.trans (ENNReal.ofReal_le_ofReal le)))⟩

end FormsAsCovers.Summit.Robustness.Compare
