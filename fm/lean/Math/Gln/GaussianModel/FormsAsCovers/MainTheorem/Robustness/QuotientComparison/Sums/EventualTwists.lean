import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.QuotientComparison.Sums.Coordinates
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.QuotientComparison.Conversion.CellData
import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.StrongRank.RankDescent.AlmostIsomorphicModules

set_option backward.isDefEq.respectTransparency false

namespace FormsAsCovers.Summit.Robustness.Compare

open CategoryTheory QuaternionForms Filter Set
open RamanujanBound (GrMod)
open Covers (Cvx)
open Robustness.Link (kos)

variable {P K : Type} [Grand.Limit.Divisors P] [GaussianFoundations.Laurent.OpField K] {d n : ℕ} {X : Summit.Model P d} {Y : X.Over} {H : (convex P).Convex} {a b c e h : Deg H} {C η θ : ℝ}
  {M : GrMod (Y.all.deg H) (ModuleCat.{0} Kᵐᵒᵖ)}

theorem gen_beyond (am : Transport.IsAmple (Y.all.rich H) (e - c)) (cv : Cvx (b - e)) : (Products.GradedSubmodules.gen (M := M) (a := c) ⊤).1 b ≤ (Products.GradedSubmodules.gen (M := M) (a := e) ⊤).1 b := by
  obtain ⟨n, dom, pos⟩ := ((tendsto_natCast_atTop_atTop.eventually (am.eventually (d • (b - e)))).and (eventually_gt_atTop 0)).exists
  have z : (n : ℝ) ≠ 0 := by positivity
  obtain ⟨g, step, far, eq⟩ : ∃ g : Deg H, Cvx g ∧ Cvx (e - c - d • g) ∧ e + n • g = b := ⟨(n : ℝ)⁻¹ • (b - e), cv.smul (by positivity),
    (Cvx.smul (x := (n : ℝ)⁻¹) (show Cvx ((n : ℝ) • (e - c) - d • (b - e)) from dom.2) (by positivity)).congr (by match_scalars <;> field_simp), by match_scalars <;> field_simp; ring⟩
  obtain ⟨y, chart, deg, -⟩ := Y.all.params step
  refine iSup₂_le fun x mem => ?_
  rintro _ ⟨v, -, rfl⟩
  obtain ⟨s, m, rfl⟩ := Tests.Filtration.exists_of mem
  clear dom pos z cv mem
  induction n generalizing b s with
  | zero => rw [zero_smul, add_zero] at eq; subst eq; exact Set.mem_of_eq_of_mem (by rw [M.act_one]; rfl) (mem_gen (M := M) (b := e) ((sub_self e).symm ▸ SetLike.one_mem_graded _) (hit M c e s v))
  | succ n ih =>
    obtain ⟨t, l, rfl⟩ := (Products.Spans.divides_of_isChart _ chart).2 (far.add (step.smul n.cast_nonneg)) s (Y.sec_le (le_of_eq (by rw [← eq]; push_cast; module)) m)
    replace l i : t i ∈ Y.all.sec ↑(e + n • g - c) := Y.sec_le (le_of_eq (by push_cast; module)) (l i)
    replace deg i : (y i).1 ∈ Y.all.sec ↑(b - (e + n • g)) := Y.sec_le (le_of_eq (by rw [← eq]; push_cast; module)) (deg i)
    change hit M c b _ v ∈ _
    rw [sectionAction_sum fun i => Y.all.mul_mem_sub (l i) (deg i)]
    exact sum_mem fun i _ => sectionAction_sectionAction (l i) (deg i) v ▸ (Products.GradedSubmodules.gen (M := M) (a := e) ⊤).2 _ b _ (ih rfl _ (l i))

theorem koszul_twist_eq_add {x : Fin n → Subring.center (Y.all.Alg H)} : kos Rk (M.twist e) x h a = kos Rk M x h (a + e) :=
  congrArg (fun b : Finset (Fin n) → Deg H => letI D := Summit.Model.block M b b fun U T => (RamanujanBound.Koszul.coef x U T).1; Rk D.ker D.range)
    (a₁ := fun U => a + U.card • h + e) (funext fun _ => add_right_comm ..)

theorem RespectsRatios.respectsRatios_twist {p f δ U V} (k : RespectsRatios (M := M) (a := a + e) (b := b + e) p θ δ f U V) : RespectsRatios (M := M.twist e) (a := a) (b := b) p θ δ f U V := fun c σ q r => by
  have := @k (c + e) σ q
  rw [add_sub_add_right_eq_sub, add_sub_add_right_eq_sub, add_sub_add_right_eq_sub] at this
  exact this r

variable {𝕋 : Summit.Near.EvenSiteBaseChange X.self} {O : Order X H} {W : Bool → GrMod (X.self.all.deg H) (ModuleCat.{0} 𝕋.base.Cᵐᵒᵖ)} {F : Finset (Deg H)}

abbrev Order.on (O : Order X H) (F : Finset (Deg H)) : Order X H := { O with first := F }

theorem LatticeWithQuotients.exists_twist_dim_eq_hall₂ (S : LatticeWithQuotients O 𝕋 W C η θ) (am : Transport.IsAmple (X.self.all.rich H) e) (rows : ∀ a ∈ (O.on F).rows, a + e ∈ O.rows ∧ Cvx (a - O.k))
    [∀ j, Products.Rough.HasLengths (W j)] : ∃ T : LatticeWithQuotients (O.on F) 𝕋 (fun j => (W j).twist e) C η θ,
    ∀ a, T.Γ.R.dim a = S.Γ.R.dim (a + e) ∧ ∀ ⦃v ω⦄, Values.Hall S.Γ.R (a + e) v ω → Values.Hall T.Γ.R a v ω := by
  obtain ⟨Δ, shown, less⟩ := Sums.exists_twisted S.Γ (c := e) am.nef
  obtain ⟨ι, same, of⟩ := shown S.of
  have gen {a} (m : a ∈ (O.on F).rows) : (Products.GradedSubmodules.gen (M := S.M) (a := O.k) ⊤).1 (a + e) ≤ (Products.GradedSubmodules.gen (M := S.M.twist e) (a := O.k) ⊤).1 a :=
    (gen_beyond (e := O.k + e) (by rwa [add_sub_cancel_left]) (rows a m).2.congr).trans (iSup₂_mono' fun x k => ⟨x, by rwa [add_sub_add_right_eq_sub] at k, le_rfl⟩)
  replace rows a m := (rows a m).1
  refine ⟨⟨Δ, S.M.twist e, ι, of, fun j => (GrMod.twistF _ _ e).map (S.g j), fun a => S.U (a + e), S.w, fun _ => same (S.lies _), fun j a m => ?_,
    fun a m => (S.ties _ (rows a m)).imp_right fun k j => (Rk.anti_right (sup_le_sup_right (inf_le_inf_left _ (gen m)) _)).trans (k j), fun j a m z k => ?_,
    fun j f a m b l k => ?_, fun a m b l k => (S.letters _ (rows a m) _ (rows b l) (by rwa [add_sub_add_right_eq_sub])).respectsRatios_twist, fun a m x z l δ p => ?_⟩, less⟩
  · obtain ⟨odd, flaw, onto, size⟩ := S.sides j _ (rows a m)
    exact ⟨same odd, koszul_twist_eq_add.trans_le flaw, (Products.Rough.ex_mono le_rfl (Submodule.map_mono (f := ((S.g j).app (a + e)).hom) (gen m))).trans onto, size⟩
  · have := S.kills j _ (rows a m) z k; rwa [add_right_comm] at this
  · have := S.units j (f := f) _ (rows a m) _ (rows b l); rw [add_sub_add_right_eq_sub] at this; exact this k
  have := S.base _ (rows a m) x z
  rw [add_right_comm] at this
  exact (this (rows _ l) δ p).mono fun _ k => k.mono fun _ k i j => (k i j).respectsRatios_twist

end FormsAsCovers.Summit.Robustness.Compare
