import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.RankComparison.QuotientRounding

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

variable {P : Type} [Divisors P] {d N o K : ℕ} [NeZero d] {X : Summit.Model P d} {H : (convex P).Convex} {𝕋 : EvenSiteBaseChange X.self} {a b h : Deg H} {u η m c x θ δ : ℝ}
  [Fact (X.IsBig H)] {M : GrMod (X.self.all.deg H) (ModuleCat.{0} 𝕋.base.Cᵐᵒᵖ)} {T : Tower N h u η m M} {cv : IsConvex (u • h).1} {am : IsAmple (X.self.all.rich H) h}
  {σ : Stability (𝕋.base.flat.Cx H)} {D : Set (P → ℝ)} {W : Bool → GrMod (X.self.all.deg H) (GenericFibreTheory.Rational.Spaces 𝕋.base.Cᵐᵒᵖ)}
  {g : ∀ k, M ⟶ ((rowModuleFunctor _ _).obj (W k)).twist (start d h)} (S : ∀ k, T.Side cv am σ o K c D (W k) (g k)) (R : ∀ a, Submodule 𝕋.base.Cᵐᵒᵖ (M.obj a))

variable (h x) in
def HasSmallSectionDefect {Y : X.Over} (E : Y.Cx H) : Prop := ∀ θ ∈ Set.Ioc (0 : ℝ) (1 / 2), ∀ ⦃a b e : Deg H⦄ ⦃s⦄, a + e = b → Dom (Y.all.rich H) ((2 : ℝ) • h) a → IsConvex e.1 → IsConvex (θ • h - e).1 →
  s ∈ Y.all.sec e → 1 - θ ≤ ‖Y.fn s‖ → lossAt a b (Y.all.of (b - a) s) E ≤ x * θ

namespace Tower

abbrev cx (k : Bool) := (tw _ _ (o • h)).obj (S k).Q

def onto' (k : Bool) : (T.sheaf cv am).M.twist (o • h) ⟶ rowsOf (cx S k) := (GrMod.twistF _ _ _).map (S k).π ≫ (rowModuleFunctor _ _).map (Rate.Fast.rows_tw 0 (o • h) (S k).Q).some.inv

variable (T cv am o) in
abbrev above (U : Submodule 𝕋.base.Cᵐᵒᵖ (M.obj (a + centre d o h))) : Submodule 𝕋.base.flat.Cᵐᵒᵖ (((T.sheaf cv am).M.twist (o • h)).obj a) := (T.carry U).comap (Submodule.subtype _)

def rel (a : Deg H) := ⨆ _ : ample H (a + centre d o h), (above o T cv am (R (a + centre d o h))).map (toBoth a (onto' S))

theorem mul_val {s} (k : s ∈ 𝕋.base.flat.all.sec ↑(b - a)) (v) : (mul ((T.sheaf cv am).M.twist (o • h)) a b s v).1 = 𝕋.base.flat.fn s • v.1 := by
  have := Free.mul_module (mem_shift (mem_shift (mem_shift k (o • h)) ((d + 1) • h)) (u • h)) v
  rwa [Summit.Model.Over.mul, add_sub_add_right_eq_sub, add_sub_add_right_eq_sub, add_sub_add_right_eq_sub] at this

omit [NeZero d] in
theorem row_eq : a + centre d o h + (u - 1 / 2) • h = a + o • h + (d + 1) • h + u • h := by module

theorem rel_const (a z) : rel S R a ≤ (rel S R a).comap (mul (Covers.total (rowsOf <| cx S ·)) a a (𝕋.base.flat.const z)).hom := iSup_le fun p => by
  rw [rel, iSup_pos p]
  exact both_le _ fun v k => Set.mem_of_eq_of_mem (s := T.carry _) (mul_val (Summit.Model.Over.const_mem_sub z a) v) (carried_const p z k)

set_option maxHeartbeats 1000000 in
theorem rel_respects {f : X.F} {n : ℕ} {a' e s q} (solutionsNearlyGenerate₂ : HasSmallSectionDefect h x ((tw _ _ (o • h)).obj (T.sheaf cv am).cx) ∧ ∀ k, HasSmallSectionDefect h x (cx S k)) (pos : 0 ≤ x) (z : 0 ≤ δ) (small : θ ∈ Set.Ioc 0 (1 / 2))
    (dom : Dom (𝕋.base.flat.all.rich H) ((1 : ℝ) • h) a) (ga : ample H (a + centre d o h)) (gb : ample H (b + centre d o h)) (top : IsConvex (N • h - (b + centre d o h + (u - 1 / 2) • h)).1)
    (low : IsConvex (b + centre d o h + (u - 1 / 2) • h).1) (step : IsConvex e.1 ∧ 0 ≤ e.1) (eq : a + centre d o h + n • e + e = a') (room : IsConvex (N • h - a').1 ∧ a'.1 ≤ (N • h).1)
    (le : R (a + centre d o h) ≤ (R a').comap (M.act _ _ (X.self.all.of (a' - (a + centre d o h)) 1)).hom) (takes : Takes θ (.ofReal δ) (X.self.embed f) (R a') (R (b + centre d o h)))
    (den : s ∈ X.self.all.sec e) (num : q ∈ X.self.all.sec ↑(b + centre d o h - a' + e)) (unit : IsUnit (X.self.fn s)) (near : ‖X.self.embed f * X.self.fn s - X.self.fn q‖ < θ)
    (many : N ^ d * m < n * δ) (two : 2 ≤ o) (later : (a + centre d o h + n • e).1 ≤ (b + centre d o h).1) :
    Covers.Respects (N := Covers.total (rowsOf <| cx S ·)) h (rel S R) θ (2 * δ + (3 * x + 2 * (N ^ d * m)) * θ) a b f := fun v τ β r => by
  subst eq
  have row : Dom (𝕋.base.flat.all.rich H) ((2 : ℝ) • h) (a - v) := (dom.sub ((Dom.of_nef (A := 𝕋.base.flat.all.rich H) r.convex r.narrow).of_le (y := 1) am.nef (by linarith only [small.2]))).congr
  have loss {E : 𝕋.base.flat.Cx H} (k : HasSmallSectionDefect h x E) := ENNReal.ofReal_le_ofReal (k θ small (sub_add_cancel a v) row r.convex r.narrow r.den r.rank)
  have size : Summit.Model.dim (Free.module 𝕋.base T.pos H) (b + centre d o h + (u - 1 / 2) • h) ≤ N ^ d * m := by
    have := T.pos
    grw [Free.dim_module low, Covers.vol_le X low top, ← Nat.cast_smul_eq_nsmul ℝ, show X.vol ↑((N : ℝ) • h) = _ from X.vol_smul am.nef N.cast_nonneg, mul_left_comm, T.rank]
  have nn := ENNReal.toReal_nonneg.trans size
  replace size := (Rk.top_bot_subtype _).ge.trans ((ENNReal.le_ofReal_iff_toReal_le ((Free.sheaf 𝕋.base T.pos H).finite _) nn).2 size)
  have mτ : τ ∈ 𝕋.base.flat.all.sec ↑(a - (a - v)) := (sub_sub_cancel a v).symm ▸ r.den
  have mβ : β ∈ 𝕋.base.flat.all.sec ↑(b - (a - v)) := sub_add b a v ▸ r.num
  have g := (ample H).add (ample_ray ga step.1 n) step.1
  have main := takes.carry (t := (u - 1 / 2) • h) (ρ := T.ρ) (ε := .ofReal δ) (τ := 𝕋.base.flat.fn τ) z T.map ga gb step.1 step.2
    (carried_mono ga g (le_add_of_le_of_nonneg (le_add_of_nonneg_right (nsmul_nonneg step.2 n)) step.2) le) (T.single g room.1 room.2) den
    (by rwa [← sub_sub _ _ e, sub_add_cancel] at num) unit near (((Rk.mono_left (rows_mono later)).trans size).trans_lt
      (by rwa [← ENNReal.ofReal_natCast n, ← ENNReal.ofReal_mul' z, ENNReal.ofReal_lt_ofReal_iff_of_nonneg nn])) (mem_shift mβ _)
    (by rw [show (extend 𝕋).hom f = _ from extend_eq f]; exact r.near)
  have far : IsConvex (a - v + o • h).1 := convex_of (a := (o : ℝ) • h + (a - v)) (row.of_le (y := o) am.nef (mod_cast two)).1 (by module)
  have h₁ := loss solutionsNearlyGenerate₂.1
  rw [lossAt_tw] at h₁
  replace h₁ := (coker_le_lossAt _ far (Covers.Cvx.add far r.convex).congr _).trans h₁
  have h₂ := Finset.sum_le_sum (s := .univ) fun k _ => (off_le_lossAt ..).trans (loss (solutionsNearlyGenerate₂.2 k))
  have h₃ := rank_comap_comap_le (G := (T.sheaf cv am).M.twist (o • h)) (fun _ => Submodule.subtype _) main (mul_val mτ) (mul_val mβ) fun w => by rw [row_eq]; exact w.2
  rw [rel, rel, iSup_pos ga, iSup_pos gb]
  refine (rank_fraction_le (onto' S)).trans ((add_le_add_three h₁ h₂ h₃).trans ?_)
  have := small.1
  grw [size, Fintype.sum_bool, ← ENNReal.ofReal_mul' nn]
  simp (disch := positivity) only [← ENNReal.ofReal_add]
  exact ENNReal.ofReal_le_ofReal (by linarith only)

set_option maxHeartbeats 800000 in
theorem irreg_le_and_isoDefect_le (mem : x + o ∈ Set.Icc (1 : ℝ) K) (fit : x + (o + (d + 3 / 2)) ∈ Set.Ioc (1 : ℝ) N) (pos : 0 ≤ η) (z : 0 ≤ c) {U}
    (null : ∀ k, U k ≤ ((g k).app _).hom.ker ∧ Rk ((g k).app _).hom.ker (U k) = 0) (ties : IsNearIsoToQuotients ⊤ (R (x • h + centre d o h)) U (.ofReal η)) (k) :
    irreg (cx S k) (x • h) ≤ c * η ∧ Exact.projectionDefect (V := fun k => (rowsOf (cx S k)).obj (x • h)) Rk k (rel S R (x • h)) ≤ .ofReal ((15 + 13 * c) * η) := by
  have rows (k) := (S k).rows _ mem (a := x • h + o • h) (b := x • h + centre d o h) (by module) (by module)
  obtain ⟨p, onto, fits⟩ := And.intro (ample_of (am.smul (one_pos.trans fit.1))) (And.intro (T.onto _ ⟨fit.1.le, fit.2⟩) (T.fits _ fit))
  rw [add_smul x] at p onto fits
  let e (k) := ((GrMod.eval _ _ (x • h)).mapIso ((rowModuleFunctor _ _).mapIso (Rate.Fast.rows_tw 0 (o • h) (S k).Q).some.symm)).toLinearEquiv
  have ker (k) : ((onto' S k).app (x • h)).hom.ker = ((S k).π.app _).hom.ker := (e k).ker_comp _
  have zero {A B : Submodule 𝕋.base.flat.Cᵐᵒᵖ (((T.sheaf cv am).M.twist (o • h)).obj (x • h))} (l : A ≤ B) := ((Grand.ParametrisedFamilies.gauge _).eq_zero l).trans_le (bot_le (a := ENNReal.ofReal (c * η)))
  have carried := ties_transferred_family ties T.map p onto fits
  rw [row_eq] at carried
  have near := (carried.subtype fun _ => by rw [← row_eq]; exact inf_le_left).near (N' := fun k => ((onto' S k).app (x • h)).hom.ker) ⟨zero le_rfl, zero le_rfl⟩ ⟨zero inf_le_left, zero le_rfl⟩
    fun k => by rw [ker, gauge_eq, gauge_eq]; exact (rows k).2.2 _ (null k).1 (null k).2
  refine ⟨(Exact.irreg_tw ..).trans_le (rows k).1, ?_⟩
  rw [rel, iSup_pos p]
  refine (near.projectionDefect_of_isNearIsoToQuotients _ k).trans ?_
  have coker := (Rk.map_le (e k).1 ..).trans (rows k).2.1
  rw [Submodule.map_top, LinearEquiv.range, ← LinearMap.range_comp] at coker
  refine (add_le_add_left (add_le_add_left coker _) _).trans ?_
  rw [← ENNReal.ofReal_ofNat 4, ← ENNReal.ofReal_mul zero_le_four]
  simp (disch := positivity) only [← ENNReal.ofReal_add]
  exact ENNReal.ofReal_le_ofReal (by linarith only)

end Tower

end FormsAsCovers.Summit.Robustness.Compare
