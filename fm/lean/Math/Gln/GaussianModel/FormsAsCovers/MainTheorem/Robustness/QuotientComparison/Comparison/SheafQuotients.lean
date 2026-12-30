import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.QuotientComparison.Comparison.NearlyRegularQuotients
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.ExactRegularisation.SheafQuotientRounding
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.ExactRegularisation.ChangeOfValues
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.RankComparison.SubspaceFamilyImage

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
namespace FormsAsCovers.Summit.Robustness.Link
open CategoryTheory GaussianFoundations GaussianFoundations.Laurent QuaternionForms RamanujanBound Ram Tests.Filtration Finset Filter Topology Transport
open Grand.Limit (Divisors IsConvex)
open Transport.Frame (rowsOf irreg Below)
open Language.Thick (coh)
open Covers (total Respects)
open Hodge (gaugeOf)
open FormsAsCovers.Shear (tw)
open Products.Rough (ex dm)
open Robustness.Exact (plan LosesLittle IsNearAt spill)

variable {P : Type} [Divisors P] {d : ℕ} [NeZero d] {X : Summit.Model P d} {Y : X.Over} {H : (convex P).Convex} {k a b : Deg H} {ε θ c : ℝ} {M : Y.Mod H} [Products.Rough.HasLengths M]

variable (d) in
theorem frequently_grid : ∃ᶠ N : ℕ in atTop, letI Γ := AddSubgroup.zmultiples (N : ℝ)⁻¹; (∀ n : ℕ, ↑n ∈ Γ) ∧ ∀ t ∈ (plan d).rows, t ∈ Γ := frequently_atTop.2 fun n => by
  choose! q e using (plan d).rational_rows
  obtain ⟨m, l, den⟩ := ((eventually_ge_atTop n).and ((plan d).rows.eventually_all.2 fun t _ => eventually_ge_atTop (q t).den)).exists
  have mem {q : ℚ} : q.den ∣ m.factorial → ↑q ∈ AddSubgroup.zmultiples (m.factorial : ℝ)⁻¹ := fun ⟨k, e⟩ => ⟨q.num * k, by
    have : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (right_ne_zero_of_mul (e ▸ m.factorial_ne_zero))
    simp only [e, Rat.cast_def, zsmul_eq_mul]; push_cast; field_simp⟩
  exact ⟨_, l.trans m.self_le_factorial, fun n => by simpa using @mem n (by simp), fun t i => e t i ▸ mem (Nat.dvd_factorial (q t).pos (den t i))⟩

def quotientPairConstantCost (d : ℕ) : ℝ := 2 * cost d (2 * (d + 1)) ^ 2 * (3 + cost d 1) + 1

theorem quotientPairConstantCost_pos : 0 < quotientPairConstantCost d := by have := cost_twist_constant_pos d 1; unfold quotientPairConstantCost; positivity

theorem losesLittle {E : Y.Sheaf H} {Q} (am : IsAmple (Y.all.rich H) k) (b : Below (Y.all.rich H) k c 1 Q E.cx) (m : θ ∈ Set.Ioc 0 (1 / 2)) :
    LosesLittle k Q θ (c * quotientPairConstantCost d * gaugeOf k θ E.cx) := fun e σ cv dom mem rank => by
  have := b.2; have := cost_twist_constant_pos d 1; have := cost_twist_constant_pos d (2 * (d + 1)); have z : 0 ≤ Hodge.thinOf k θ E.cx := thin_nonneg ..
  have one : θ ≤ 1 := by linarith only [m.2]
  have far : Dom (Y.all.rich H) ((2 * (d + 1) : ℝ) • k) (2 • (d + 1 : ℝ) • k) := (Dom.refl (am.smul (x := 2 * (d + 1)) (by positivity)).nef).congr
  have le := Exact.loss_le_gaugeOf .refl (Products.Rough.isFine_twist_of_two_le (D := ∅) (am.smul d.cast_add_one_pos) E nofun le_rfl) am.nef m cv dom mem rank
  grw [← one_mul (loss ..), b.loss _ m.1.le one dom, ← (isSize_loss k e _).iso (FormsAsCovers.Shear.twAdd (add_neg_cancel (2 • (d + 1 : ℝ) • k)) E.cx ≪≫ FormsAsCovers.Shear.twZero rfl _),
    loss_tw am.nef far.neg, le, Exact.gaugeOf_le (.twist am.nef far _) am.nef ⟨m.1, one⟩, quotientPairConstantCost, gaugeOf]
  linarith only [mul_nonneg b.2 z]

section
open Products.Rough
variable {S : Products.GradedSubmodules M} {Q : Y.Cx H} {π : M ⟶ rowsOf Q}

theorem off_unit (E : Y.Sheaf H) (c : IsConvex a.1) : Exact.off Rk ((Products.Rough.unit E).app a).hom = 0 :=
  add_eq_zero.2 ((lens_unit E c).imp (((ENNReal.toReal_eq_zero_iff _).1 · |>.resolve_right (Rk.ne_top _ _))) ((ENNReal.toReal_eq_zero_iff _).1 · |>.resolve_right (Rk.ne_top _ _)))

theorem len_near (h : IsNearAt S π ε a) : |len ((coh 0 Q).obj a) - ex ⊤ (S.1 a)| ≤ 2 * ε := by
  obtain ⟨-, p, q, r⟩ := h
  have e := dim_map_eq_sub_dim_inf_ker (π.app a).hom ⊤; have x := ex_eq (π.app a).hom.ker (S.1 a)
  rw [Submodule.map_top, top_inf_eq] at e; rw [ex_of_le le_top] at p; rw [inf_comm] at x
  rw [← length_top_rowModule, ex_of_le (le_top (a := S.1 a)), abs_le]
  constructor <;> linarith only [p, q, r, e, x, ex_eq (S.1 a) (π.app a).hom.ker, ex_nonneg (S.1 a) (π.app a).hom.ker, ex_nonneg (π.app a).hom.ker (S.1 a), dim_submodule_mono (le_top (a := (π.app a).hom.range))]

theorem isoError_near (h : IsNearAt S π ε a) (k : IsNearAt S π ε b) (s) :
    isoError ((coh 0 Q).act a b s) ≤ 2 * ex ⊤ ((M.act a b s).hom.range ⊔ S.1 b) + (ex ⊤ (S.1 a) - ex ⊤ (S.1 b)) + 8 * ε := by
  have r : dm ((rowsOf Q).act a b s).hom.range = RamanujanBound.rank ((coh 0 Q).act a b s) :=
    (congrArg ENNReal.toReal ((Sub.erank_eq _).symm.trans (Frame.erank_gradedPoints_act ..))).trans (ENNReal.toReal_ofReal (rank_nonneg _))
  have le : ex (π.app b).hom.range ((rowsOf Q).act a b s).hom.range ≤ ex ⊤ ((M.act a b s).hom.range ⊔ S.1 b) + ε := by
    rw [← Submodule.map_top, ex_map]
    refine (ex_triangle _ ((M.act a b s).hom.range ⊔ S.1 b) _).trans (add_le_add le_rfl (k.2.2.1.trans' (ENNReal.toReal_mono (Rk.ne_top _ _) ?_)))
    refine (Rk.sup_le_add ..).trans (add_le_of_nonpos_of_le (Rk.eq_zero ?_).le (Rk.anti_right (LinearMap.ker_le_comap _)))
    rintro _ ⟨v, rfl⟩; exact ⟨_, congr($(π.comm a b s) v).symm⟩
  linarith only [isoError_eq ((coh 0 Q).act a b s), r, le, k.2.1, ex_triangle ⊤ (π.app b).hom.range ((rowsOf Q).act a b s).hom.range, length_top_rowModule (coh 0 Q) b,
    ex_of_le (le_top (a := ((rowsOf Q).act a b s).hom.range)), (abs_le.1 (len_near h)).2, (abs_le.1 (len_near k)).1]
end

structure PolarisationComparisonData.IdentifiesQuotients {V δ} {J : Type} (A : PolarisationComparisonData X H V δ) (S : Bool → Products.GradedSubmodules M) (U : ∀ a, Submodule Y.Cᵐᵒᵖ (M.obj a)) (φ : ℝ → J → X.F) (x₀ : ℝ → Subring.center Y.Ring) (η x : ℝ) : Prop where
  kept : ∀ a ∈ [A.g, A.g + A.q], ∀ b ∈ Set.Icc (0 : ℝ) 1, letI c := x • A.k + (a + b • A.Z); Compare.IsNearIsoToQuotients ⊤ (U c) (S · |>.1 c) (.ofReal η) ∧
    ∀ t ∈ (plan d).steps, ∀ j, Rk ((U c).map (M.act c (c + t • A.k) (Y.all.of (t • A.k) (fixed Y (φ t j) * x₀ t))).hom) (U _) ≤ .ofReal η
  base : ∀ a ∈ [A.g, A.g + A.q], ∀ b ∈ Set.Icc (0 : ℝ) 1, ∀ b' ∈ Set.Icc 0 1, b ≤ b' → ∀ δ > 0, ∃ θ > 0, ∀ᶠ f in A.𝓕 (b' - b),
    Respects A.p U θ δ (x • A.k + (a + b • A.Z)) (x • A.k + (a + b' • A.Z)) (move A.sites f)
  letters : ∀ f ∈ A.S, ∀ b ∈ Set.Icc (0 : ℝ) 1, Respects A.p U A.θ' η (x • A.k + (A.g + b • A.Z)) (x • A.k + (A.g + A.q + b • A.Z)) (move A.taken f)

theorem ratio_both {N : Bool → Y.Mod H} (π : ∀ j, M ⟶ N j) (R : ∀ a, Submodule Y.Cᵐᵒᵖ (M.obj a)) (c a b σ s) : Exact.ratio (M := N) (fun a => (R a).map (Compare.toBoth a π)) c a b σ s ≤
    Rk ((R a).comap (M.act c a σ).hom) ((R b).comap (M.act c b s).hom) + 2 * (spill (fun _ : Bool => M) c a σ + spill N c a σ) := by
  obtain ⟨⟨u, -, x⟩, v, -, y⟩ := And.intro (Summit.Model.exists_part c a σ) (Summit.Model.exists_part c b s)
  have le := Compare.rank_fraction_le π (U := R a) (W := R b) (c := c) (s := u) (t := v)
  rw [Exact.mul_total, Exact.mul_total, Rk.map_left] at le
  simp only [Exact.tot, Summit.Model.Over.mul, ← x, ← y] at le
  rw [add_comm (Rk _ _)]
  exact le.trans (add_le_add (le_mul_of_one_le_of_le one_le_two (add_le_add (le_trans (by rw [Fintype.sum_bool]; exact le_add_left le_add_self)
    (Exact.off_pi fun _ : Bool => (M.act c a σ).hom).ge) (Exact.off_pi _).ge)) le_rfl)

theorem exists_pushed (S : Bool → Products.GradedSubmodules M) {Q : Bool → Y.Cx H} (π : ∀ j, M ⟶ rowsOf (Q j)) {R : ∀ a, Submodule Y.Cᵐᵒᵖ (M.obj a)} {J : Site ↪ Site}
    (keeps : ∀ a c, (∀ n, Lies (.range J) (c n)) → ∀ v ∈ R a, Summit.Model.Over.mul M a a (Y.const c) v ∈ R a) (g) :
    ∃ T : Exact.Rel (rowsOf <| (tw _ _ g).obj <| Q ·), (Exact.sitesOn Y H J).Keeps T ∧
      (∀ {a ε η}, (∀ j, IsNearAt (S j) (π j) ε (a + g)) → Compare.IsNearIsoToQuotients ⊤ (R (a + g)) (S · |>.1 (a + g)) η → ∀ j, Exact.projectionDefect Rk j (T a) ≤ 3 * η + 7 * .ofReal ε) ∧ ∀ c a b σ q,
        Exact.ratio T c a b σ q ≤ Rk ((R (a + g)).comap (M.act (c + g) _ σ).hom) ((R (b + g)).comap (M.act (c + g) _ q).hom) +
          2 * (spill (fun _ : Bool => M) (c + g) (a + g) σ + spill (rowsOf <| Q ·) (c + g) (a + g) σ) := by
  let U : Exact.Rel (rowsOf <| Q ·) := fun a => (R a).map (Compare.toBoth a π)
  obtain ⟨T, k, p, q⟩ := ((Exact.keepsOn_iff (T := U)).2 fun a c l => Compare.both_le π (keeps a c l)).exists_twist (g := g) (N := (rowsOf <| (tw _ _ g).obj <| Q ·))
    fun j => have e := (Frame.rowModuleFunctor _ _).mapIso (Rate.Fast.rows_tw 0 g (Q j)).some; ⟨e.inv, fun a => Exact.off_iso ((GrMod.eval _ _ a).map e.inv)⟩
  refine ⟨T, k, fun {a ε η} near ties j => (p j a).trans ?_, fun c a b σ s => (q ..).trans ?_⟩ <;> clear p q
  · have le {V : Type} [AddCommGroup V] [Module Y.Cᵐᵒᵖ V] [Products.Rough.Finite' Y.C V] {A B : Submodule Y.Cᵐᵒᵖ V} (l : ex A B ≤ ε) : Rk A B ≤ .ofReal ε :=
      (ENNReal.ofReal_toReal (Rk.ne_top A B)).ge.trans (ENNReal.ofReal_le_ofReal l)
    refine (Compare.IsNearIsoToQuotients.projectionDefect_of_isNearIsoToQuotients π (η := .ofReal ε + (η + .ofReal ε)) ?_ j).trans (by grw [le (near j).2.1]; exact le_of_eq (by ring))
    simp only [Compare.IsNearIsoToQuotients, Frame.gauge_eq] at ties ⊢
    exact fun k => ⟨le_add_left ((Rk.triangle ..).trans (add_le_add (ties k).1 ((Rk.sup_sup ..).trans (add_le_of_nonpos_of_le (Rk.self _).le (le (near k).2.2.1))))), fun j =>
      (Rk.triangle _ (R (a + g) ⊓ (S k).1 _) _).trans (add_le_add ((Rk.inf_inf ..).trans (add_le_of_nonpos_of_le (Rk.self _).le (le (near k).2.2.2)))
        ((Rk.triangle ..).trans (add_le_add ((ties k).2 j) (le (near j).2.2.1))))⟩
  exact ratio_both π R ..

set_option maxHeartbeats 800000 in
theorem respects_pushed {E : Y.Sheaf H} {Q : Bool → Y.Cx H} {L' : Bool → Y.Mod H} {R : ∀ a, Submodule Y.Cᵐᵒᵖ (E.M.obj a)} {T : Exact.Rel L'} {p u v : Deg H} {o : ℕ} {N x η : ℝ} {s}
    (am : IsAmple (Y.all.rich H) k) (small : Dom (Y.all.rich H) k p) (two : 2 ≤ o) (N1 : 1 ≤ N) (below : ∀ j, Below (Y.all.rich H) k N 1 (Q j) E.cx)
    (ratios : letI g := o • k; ∀ c a b σ q,
      Exact.ratio T c a b σ q ≤ Rk ((R (a + g)).comap (E.M.act (c + g) _ σ).hom) ((R (b + g)).comap (E.M.act (c + g) _ q).hom) +
          2 * (spill (fun _ : Bool => E.M) (c + g) (a + g) σ + spill (rowsOf <| Q ·) (c + g) (a + g) σ))
    (i : x ∈ Set.Icc 0 1) (c : IsConvex u.1 ∧ IsConvex (k - u).1) (m : θ ∈ Set.Ioc 0 (1 / 2)) (le : gaugeOf k θ E.cx ≤ η)
    (old : Respects (N := E.M) p R θ η ((x + o) • k + u) ((x + o) • k + v) s) :
    Respects (N := total L') p T θ ((1 + 8 * cost d (o + 3) * N * quotientPairConstantCost d) * η) (x • k + u) (x • k + v) s := by
  have nef : k ∈ (Y.all.rich H).nef := am.nef; have := cost_twist_constant_pos d (o + 3); have := quotientPairConstantCost_pos (d := d)
  have far : Dom (Y.all.rich H) ((o : ℝ) • k) (o • k) := (Dom.refl (nsmul_mem nef o)).congr
  have shift u : x • k + u + o • k = (x + o) • k + u := by module
  rw [← shift, ← shift] at old
  simp only [Respects, Summit.Model.Over.mul, sub_sub_cancel, ← sub_add, Rk.map_left, add_sub_add_right_eq_sub] at old
  refine (Exact.respects_iff (T := T)).2 fun e σ q r => (ratios ..).trans ?_
  have z := (Exact.gaugeOf_nonneg m.1.le).trans le
  have dom : Dom (Y.all.rich H) (θ • k) e := (small.smul m.1.le).trans (.of_nef r.convex r.narrow)
  have one := dom.of_le (y := 1) nef (by linarith only [m.2])
  have lost {Q : Bool → Y.Cx H} (b : ∀ j, Below (Y.all.rich H) k N 1 (Q j) E.cx) :
      spill (rowsOf <| Q ·) (x • k + u - e + o • k) (x • k + u + o • k) (Y.all.of e σ) ≤ 2 * .ofReal (cost d (o + 3) * (N * quotientPairConstantCost d * η)) :=
    (Exact.spill_le_losses Q 0).trans <| (sum_le_card_nsmul _ _ (.ofReal (cost d (o + 3) * (N * quotientPairConstantCost d * η))) fun j _ => ENNReal.ofReal_le_ofReal (by
      grw [show x • k + u + o • k = x • k + u - e + o • k + e by abel, cost_lossAt_le_const_mul_loss (K := o + 3) nef
        ((((Dom.of_abs nef ((abs_of_nonneg i.1).trans_le i.2)).add (Dom.of_nef (A := Y.all.rich H) c.1 c.2)).sub one).add far).congr, losesLittle am (b j) m r.convex dom r.den r.rank, le])).trans (by simp)
  have cv : x • k + u - e + o • k ∈ (Y.all.rich H).nef := by
    convert add_mem (add_mem ((Y.all.rich H).nef.smul_mem i.1 nef) c.1) (one.of_le (y := o) nef (by norm_cast; omega)).2 using 1; module
  grw [lost below, Exact.spill_null (fun _ : Bool => Products.Rough.unit E) fun _ a n => off_unit E (by
    obtain rfl | rfl := List.mem_pair.1 n; exacts [cv, (Covers.Cvx.add (a := x • k + u - e + o • k) cv r.convex).congr]), lost fun _ => Below.refl.mono N1]
  rw [← add_sub_right_comm]; grw [old r]
  rw [← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_mul, ← ENNReal.ofReal_add, ← ENNReal.ofReal_mul, ← ENNReal.ofReal_add]
  · exact ENNReal.ofReal_le_ofReal (by linarith only)
  all_goals positivity

set_option maxHeartbeats 1000000 in
variable (d) in
theorem exists_compare {C₀ z₀} (f : Values.Framing d C₀) (sharp : ∀ {P : Type} [Divisors P] {X : Summit.Model P d} (Y : X.Over) {H k} (am : Transport.IsAmple (Y.all.rich H) k),
    Transport.Frame.IsSharp (Y.all.rich H) k C₀ z₀ (Exact.frame Y am)) (K : ℕ) :
    ∃ o N : ℕ, o = f.o ∧ K ≤ N ∧ 1 ≤ N ∧ ∀ s > (0 : ℝ), ∀ᶠ C : ℝ in atTop, ∀ {P : Type} [Divisors P] {X : Summit.Model P d} {ι κ : Type} [Fintype κ] [Nonempty κ] {V : ι → P → ℝ} {chart : ι → ℕ} {ψ : ∀ i, κ → X.E (chart i)},
    (∀ i, Exact.HasCorners (ψ i) (V i)) →
    ∃ (J : Type) (_ : Fintype J) (φ : ι → ℝ → J → X.F), Exact.AreWords ψ φ ∧ (∀ i, ∀ t ∈ (plan d).steps, ∀ j, φ i t j ∈ monomials X (t • V i)) ∧ ∀ δ > 0, ∀ᶠ η in 𝓝[>] 0,
      ∀ i₀ {Y : X.Over} {H} (A : PolarisationComparisonData X H (V i₀) δ) (E : Y.Sheaf H) {S : Bool → Products.GradedSubmodules E.M} {R : ∀ a, Submodule Y.Cᵐᵒᵖ (E.M.obj a)} {x₀ : ℝ → Subring.center Y.Ring}, letI k := A.k
        letI Γ := AddSubgroup.zmultiples (N : ℝ)⁻¹
        letI Flat (u : Deg H) := ∀ j, ∀ x ∈ Set.Icc (1 : ℝ) N, x ∈ Γ → Products.Rough.submoduleKoszulLength (A.isAmple Y).axes.cen k (⊤ : Products.GradedSubmodules (Products.GradedSubmodules.quot (S j))) (x • k + u) ≤ η
        s ≤ A.s → IsThick E.cx → (∀ θ ∈ Set.Ioc 0 1, C * gaugeOf k θ E.cx ≤ A.ω θ) → A.θ' ∈ Set.Ioc 0 (1 / 2) → gaugeOf k A.θ' E.cx ≤ η → AreSmall Y A.𝒵 ((N : ℝ)⁻¹ • k) →
        (∀ j, ∀ n ∈ Set.Icc 1 N, C * ex ⊤ ((S j).1 (n • k)) ≤ 1 ∧ ∀ g : Deg H, g.1 ∈ A.𝒵 → ∀ v, E.M.act (n • k) (n • k + g) (Y.all.of g 1) v ∈ (S j).1 _) →
        Flat 0 → (∀ a ∈ [A.g, A.g + A.q], ∀ b ∈ Set.Icc (0 : ℝ) 1, Flat (a + b • A.Z)) →
        (∀ t ∈ (plan d).steps, letI e := t • A.e; (x₀ t).1 ∈ Y.all.sec e.1 ∧ Flat e ∧ ∀ j, ∀ n ∈ Set.Icc 1 N,
          ex ⊤ ((E.M.act (n • k) (n • k + e) (Y.all.of e (x₀ t))).hom.range ⊔ (S j).1 _) ≤ η ∧ ex ⊤ ((S j).1 (n • k)) ≤ ex ⊤ ((S j).1 (n • k + e)) + η) →
        (∀ a c, (∀ n, Lies (.range A.sites) (c n)) → ∀ v ∈ R a, Summit.Model.Over.mul E.M a a (Y.const c) v ∈ R a) →
        (∀ x ∈ Set.Icc (1 : ℝ) N, x ∈ Γ → A.IdentifiesQuotients S R (φ i₀) x₀ η x) →
        ∃ (Q : Bool → Y.Cx H) (π : ∀ j, E.M ⟶ rowsOf (Q j)), (∀ j, Exact.IsQuotient (Exact.frame Y (A.isAmple Y)) ((tw _ _ (o • k)).obj E.cx) ((tw _ _ (o • k)).obj (Q j)) ∧
            (Values.kind Y H A.𝒵).Has k (Q j) ∧ Below (Y.all.rich H) k N 1 (Q j) E.cx ∧
            ∀ u : Deg H, IsConvex u.1 → IsConvex (k - u).1 → Flat u → ∀ x ∈ Set.Icc (1 : ℝ) K, x ∈ Γ → IsNearAt (S j) (π j) (N * η) (x • k + u)) ∧
          |A.τ ((tw _ _ (o • k)).obj (Q true)).obj.chi - A.τ ((tw _ _ (o • k)).obj (Q false)).obj.chi| ≤ (∑ t ∈ (plan d).rows, |(plan d).coef t|) * A.α := by
  obtain ⟨N, ⟨ints, grid⟩, round, long⟩ := (frequently_grid d |>.and_eventually ((Exact.eventually_near f (K + f.o + d + 1)).and (eventually_ge_atTop (K + f.o + d + 1)))).exists
  have two := f.two; have N1 : (1 : ℝ) ≤ N := by norm_cast; omega
  have c₁ := cost_twist_constant_pos d f.o; have c₂ := cost_twist_constant_pos d (f.o + 3); have c₃ := quotientPairConstantCost_pos (d := d)
  refine ⟨f.o, N, rfl, by omega, by omega, fun s s0 => ?_⟩
  obtain ⟨C₁, aim, C0⟩ := ((exists_quotient_comparison d s0).and (eventually_ge_atTop 0)).exists
  filter_upwards [eventually_ge_atTop (2 * (d + 1) * C₁), eventually_ge_atTop (C₁ * (2 * (2 * N * cost d f.o)))] with C l₁ l₂ P _ X ι κ _ _ V _ ψ poly
  obtain ⟨J, _, φ, words, mono, main⟩ := aim poly
  refine ⟨J, inferInstance, φ, words, mono, fun δ δ0 => ?_⟩
  obtain ⟨ε, ε0, main⟩ := main δ δ0
  have tiny (c : ℝ) {δ : ℝ} (z : 0 < δ) : ∀ᶠ η in 𝓝[>] 0, c * η ≤ δ := ((tendsto_id.mono_left nhdsWithin_le_nhds).const_mul c).eventually_le_const (by simpa)
  filter_upwards [self_mem_nhdsWithin, tiny (12 * N + 3) ε0, tiny (6 * (d + 1) * C₁ * N) one_pos, tiny (2 * N * cost d f.o * quotientPairConstantCost d) ε0, tiny (1 + 8 * cost d (f.o + 3) * N * quotientPairConstantCost d) ε0]
    with η (η0 : 0 < η) e₁ e₂ e₃ e₄ i₀ Y H A E S R x₀ light thick thin θ0 firm small rows flat rays bij keeps holds
  have am := A.isAmple Y; have nef : A.k ∈ (Y.all.rich H).nef := am.nef; have Nη := mul_nonneg N.cast_nonneg η0.le
  choose Q π has quot below near using fun j => round (sharp Y am) E (S j) thick small η0 _ ints (by simpa only [add_zero] using flat j) (rows j · · |>.2)
  refine ⟨Q, π, fun j => ⟨quot j, has j, below j, fun u a b c x m => near j u a b (c j) x ⟨m.1, m.2.trans (by norm_cast; omega)⟩⟩, ?_⟩
  obtain ⟨T, keeps, rifts, ratios⟩ := exists_pushed S π keeps (f.o • A.k)
  have far : Dom (Y.all.rich H) ((f.o : ℝ) • A.k) (f.o • A.k) := (Dom.refl (nsmul_mem nef f.o)).congr
  have under j := one_mul (1 : ℝ) ▸ (Below.twist nef far (Q j)).trans (below j)
  have shift (x : ℝ) u : x • A.k + u + f.o • A.k = (x + f.o) • A.k + u := by module
  have inside {x : ℝ} {n m : ℕ} (i : x ∈ Set.Icc 0 (n : ℝ)) (l : n + f.o ≤ m) : x + f.o ∈ Set.Icc 1 (m : ℝ) := ⟨le_add_of_nonneg_of_le i.1 (by norm_cast; omega), by grw [i.2]; norm_cast⟩
  have whole {n} (m : n ∈ range (d + 1)) j u a b c : IsNearAt (S j) (π j) (N * η) ((n + f.o) • A.k + u) :=
    Nat.cast_smul_eq_nsmul ℝ (n + f.o) A.k ▸ near j u a b c _ (by rw [mem_range] at m; constructor <;> norm_cast <;> omega) (ints _)
  have ray {n} m j := (congrArg (IsNearAt (S j) (π j) (N * η)) (add_zero _)).mp (whole (n := n) m j 0 (zero_mem (Y.all.rich H).nef) (by rw [sub_zero]; exact nef) (flat j))
  have index {n} (m : n ∈ range (d + 1)) : n + f.o ∈ Set.Icc 1 N := by rw [mem_range] at m; constructor <;> omega
  have move {x u v θ η s} := respects_pushed (x := x) (u := u) (v := v) (θ := θ) (η := η) (s := s) am (A.dom Y) two N1 below ratios
  refine main i₀ (Y := Y) A (F := (tw _ _ (f.o • A.k)).obj E.cx) (Q := ((tw _ _ (f.o • A.k)).obj <| Q ·)) (T := T) (x₀ := x₀)
    light (small · · |>.1) (Products.Rough.isFine_twist_of_two_le am E nofun two) keeps (fun j => ⟨quot j, ⟨(has j).thick_below nef (.twist nef far _),
    fun y m => Exact.sec_twisted ((has j).kill y m) _, nofun⟩, ?_⟩) (fun j θ m => ?_) (fun t i => ⟨(bij t i).1, fun j n m => ?_⟩) (fun j => ⟨fun _ _ a b c e => ?_, fun x z => ?_⟩) fun u m t n => ?_
  · refine le_of_mul_le_mul_left ?_ (show (0 : ℝ) < 2 * (d + 1) by positivity)
    grw [size_eq_sum, mul_sum, mul_sum, sum_le_card_nsmul _ _ 2 fun n m => ?_]; simp [mul_comm]
    have le : Tests.Mods.row (Q j) ((n + f.o) • A.k) ≤ ex ⊤ ((S j).1 ((n + f.o) • A.k)) + 3 * (N * η) := by
      linarith only [(abs_le.1 (len_near (ray m j))).2, sub_le_iff_le_add.1 (ray m j).1]
    grw [Tests.Mods.row_tw, ← add_smul, le]
    linarith only [e₂, (rows j _ (index m)).1, mul_le_mul_of_nonneg_right l₁ (Products.Rough.ex_nonneg ⊤ ((S j).1 ((n + f.o) • A.k)))]
  · have := Exact.gaugeOf_nonneg (k := A.k) (F := E.cx) m.1.le
    grw [Exact.gaugeOf_le (under j) nef m, ← mul_assoc, l₂, thin θ m]
  · obtain ⟨t0, t1⟩ := (plan d).steps_mem t i
    have late := whole m j (t • A.e) (Divisors.smul_mem t0.le A.nef)
      ((Covers.Cvx.add (a := A.k - A.e) (show IsConvex _ from A.rest.symm ▸ (poly i₀).1) ((Covers.Cvx.of A.nef).smul (x := 1 - t) (by linarith only [t1, (plan d).le]))).congr) ((bij t i).2.1 j)
    rw [Exact.irreg_tw, Exact.irreg_tw]
    grw [isoError_le_lossAt, lossAt_tw, Frame.lossAt_le_irreg, add_right_comm (n • A.k), ← add_smul, isoError_near (ray m j) late]
    linarith only [e₁, (ray m j).1, late.1, ((bij t i).2.2 j _ (index m)).1, ((bij t i).2.2 j _ (index m)).2]
  · grw [losesLittle am (under j) θ0 a b c e, firm, e₃]
  · filter_upwards [Ioc_mem_nhdsGT one_half_pos, ((Exact.tendsto_gaugeOf (k := A.k) thick nef).const_mul (2 * N * cost d f.o * quotientPairConstantCost d)).eventually_le_const (u := x) (by simpa)]
      with θ m l _ _ a b c e using (losesLittle am (under j) m a b c e).trans l
  have i := (plan d).add_mem m n; replace grid := add_mem (add_mem (grid u m) (grid t n)) (ints f.o)
  generalize u + t = x at i grid ⊢
  have unit : x ∈ Set.Icc 0 ((1 : ℕ) : ℝ) := by rwa [Nat.cast_one]
  specialize holds _ (inside unit (by omega)) grid
  replace near a m b n j := near j _ (A.inside a m b n).1 (A.inside a m b n).2 (rays a m b n j) _ (inside unit (by omega)) grid
  simp only [← shift] at near
  refine ⟨⟨fun a m b n => ?_, fun a m b n b' n' le δ z => ?_, fun s m b n => (move i (A.inside _ (.head _) b n) θ0 firm (holds.letters s m b n)).mono (A.ample Y).nef le_rfl e₄⟩,
    fun a m b n j => (Exact.irreg_tw ..).trans_le ((near a m b n j).1.trans (by linarith only [e₁, Nη, η0]))⟩
  · have old := holds.kept a m b n
    rw [← shift] at old
    refine ⟨fun j => ?_, fun t i j => (Exact.ratio_one T).ge.trans ((ratios ..).trans ?_)⟩
    · grw [rifts (near a m b n) old.1, ← ENNReal.ofReal_ofNat 7, ← ENNReal.ofReal_ofNat 3, ← ENNReal.ofReal_mul' Nη, ← ENNReal.ofReal_mul' η0.le, ← ENNReal.ofReal_add (by positivity) (by positivity)]
      exact ENNReal.ofReal_le_ofReal (by linarith only [e₁, Nη, η0])
    rw [Exact.spill_one, Exact.spill_one, add_zero, mul_zero, add_zero, GrMod.act_one, add_right_comm _ (t • A.k)]
    exact ((Rk.map_left ..).ge.trans (old.2 t i j)).trans (ENNReal.ofReal_le_ofReal (by linarith only [e₁, Nη, η0]))
  obtain ⟨y, y0, lt⟩ := exists_pos_mul_lt z (1 + 8 * cost d (f.o + 3) * N * quotientPairConstantCost d)
  obtain ⟨θ₀, z, old⟩ := holds.base a m b n b' n' le y y0
  obtain ⟨θ, ⟨l, p⟩, q⟩ := ((((Exact.tendsto_gaugeOf (k := A.k) thick nef).eventually_le_const y0).and (Ioc_mem_nhdsGT one_half_pos)).and (Ioc_mem_nhdsGT z)).exists
  exact ⟨θ, p.1, old.mono fun s old => (move i (A.inside a m b n) p l (old.mono (A.ample Y).nef q.2 le_rfl)).mono (A.ample Y).nef le_rfl lt.le⟩

end FormsAsCovers.Summit.Robustness.Link
