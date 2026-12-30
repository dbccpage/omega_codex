import Gln.GaussianModel.RankTwo.Multipliers.Jets.Taylor.ExactSections
import Gln.GaussianModel.RankTwo.Multipliers.Jets.GenericPoint
import Gln.GaussianModel.RankTwo.Multipliers.Jets.BaseChange
import Gln.GaussianModel.RankTwo.TameSystems.Norm.OptimalPerturbation
import Gln.GaussianModel.SteinbergRankThree.Descent.Tower.Construction.Jets.FatPointBaseChange
import Gln.GaussianModel.SteinbergRankThree.Descent.Tower.Construction.Jets.FatPointGeneric
import Gln.GaussianModel.SteinbergRankThree.Descent.Tower.Construction.Jets.Taylor.ExactSections

namespace RankTwoForms.Taylor
open GaussianFoundations GaussianFoundations.Galois Maass Lin.Sub Filter

variable {K : Ground} {O : Origin₃ K} {s : Multiset Member} {u : ℕ → ℕ} {X : ℕ → Sys (Fun K.k)} {J : Taylor (O.prod s) u X} {F : Sys (Fun K.k)} {β δ ε : ℝ} {B : Ball}
  {T : MovingFatPoint O B u} {M D R G : ℕ → (Fun K.k).Sub Unit}

theorem serves_const₃ (x : T.Serves X) (g : ∀ᶠ n in hyperfilter ℕ, K.S.V.const (G n) ∧ G n ≠ ⊥) : T.Serves fun n => X n * sys (G n) ⊥ := by
  have h := g.and x.rational.over
  refine ⟨(x.rational.of_skew_eq (h.mono fun _ h => h.2.mul (Sys.over_const h.1.1 h.1.2)) (h.mono fun _ h _ _ _ => Norms.skew_mul_const _ K.S.V.rich h.2 h.1.1 h.1.2)).1,
    x.hull.congr' (h.mono fun n h => ?_), x.rank.congr' (h.mono fun n ⟨⟨g, z⟩, o⟩ => ?_)⟩
  · simp only [← mul_assoc]
    rw [Sys.hull_mul_const K.S.V.rich (Sys.source_mem_mul (by simpa using (T.probe n).source_mem) h.2.source) (Sys.over_const h.1.1 h.1.2) (T.probe n).price_pos.le]
  · simp only [MovingFatPoint.jets]
    generalize T.probe n = p
    obtain ⟨N, A, S, s, d, on, oa, e⟩ := (X n).exists_off p.countable
    obtain ⟨σ, og⟩ := exists_on_compl (p.countable.union s) (G n)
    have c := (Sys.over_sys.1 (e ▸ o)).1
    have g' := K.S.V.const.perm_mem σ g
    have op := p.on_part
    rw [Sys.rank_mul, ← e, p.jets_sys c (by sites) (by sites), Sys.rank_sys (G n), ← sys_perm σ (G n), sys_mul on oa (by sites) (by simp), show A ⊔ perm σ ⊥ = A by simp,
      p.jets_sys (Class.inf _ c g') (by sites) (by sites), p.value_const c g' on oa og, ← inf_assoc]
    simp only [Sys.rank_sys]
    rw [inf_comm (p.value N A), Hulls.excess_inf_right_of_le₂ inf_le_right, excess_inf_eq_mul_rk₂ (by sites) (p.on_value on oa) og, ← mul_assoc]
    simp [mul_div_mul_right _ _ (rk_eq_zero.not.2 z)]

theorem Sections₃.eventually_excess_value_fatPoint (h : J.Sections₃ F β δ M D R) (x : T.Line (F ^ u ·)) (m : s ≤ B.members) (r : B.radius ≤ δ) (e : 0 < ε) :
    ∀ᶠ n in hyperfilter ℕ, ∀ g, letI p := (T.probe n).copy g
      On p.sitesᶜ (M n) → On p.sitesᶜ (D n) → On p.sitesᶜ (R n) → On p.sitesᶜ (J.source n) → On p.sitesᶜ (J.ker β n) →
        exc (p.part ⊓ R n) (p.value (M n) (D n) ⊔ J.ker β n) ≤ ε * (T.mass n * (F.rank ^ u n * J.unit n)) := by
  obtain rfl := h.source
  by_contra bad
  simp only [← Ultrafilter.eventually_not, not_forall, exists_prop, Pi.top_apply] at bad
  obtain ⟨g, bad⟩ := bad.choice
  have : ∀ᶠ n in hyperfilter ℕ, letI p := (T.copy g).probe n; ∃ G, K.S.V.const G ∧ G ⊓ J.ker β n = ⊥ ∧ R n ≤ J.ker β n ⊔ G ⊓ (R n ⊔ J.ker β n) ∧ rk G ≤ J.unit n ∧
      ∃ S, On S (D n) ∧ On (p.sites ∪ S)ᶜ G := by
    filter_upwards [bad, h.term, J.ker_mem (over_prod₃ O s), J.isMinimiser, J.eventually_exc_source_rel_le_unit] with n ⟨_, _, _, on, ok, _⟩ ⟨_, _, le, S, _, ⟨sn, _, sr, sh⟩, _, sd⟩ k i small
    obtain ⟨G, c, -, z, sum, rank⟩ := K.S.V.rich.exists_compl_in (le_baseConstants_of_swaps K.S.V.swaps (k β).1) i.source
    obtain ⟨U, sub, cu, od⟩ := On.exists_countable sd
    have off {Z : (Fun K.k).Sub Unit} (a : On ((T.probe n).copy (g n)).sitesᶜ Z) (b : On S Z) : On (((T.probe n).copy (g n)).sites ∪ U)ᶜ Z := On.mono (On.inter a b) (by grind)
    obtain ⟨σ, fix, og⟩ := exists_perm_off_family (X := ![J.source n, J.ker β n]) ((Probe.countable _).union cu)
      (Fin.forall_fin_two.2 ⟨off on sn, off ok (Class.sup _ (sh _) sr)⟩) fun _ : Unit => G
    have f₀ : perm σ (J.source n) = J.source n := fix 0
    have f₁ : perm σ (J.ker β n) = J.ker β n := fix 1
    rw [inf_of_le_left (k β).2] at sum
    refine ⟨perm σ G, by simpa, by simpa [f₁, inf_comm] using congrArg (perm σ ·) z, ?_, by simpa [rank, ker] using (excess_mono₃ le_rfl le_sup_right).trans small, U, od, og ()⟩
    rw [← sup_inf_assoc_of_le _ le_sup_right, show J.ker β n ⊔ perm σ G = J.source n by simpa [f₀, f₁] using congrArg (perm σ ·) sum]
    order
  obtain ⟨G, good⟩ := this.choice
  have mass := T.mass_pos
  have ρ (n) := pow_nonneg F.rank_nonneg (u n)
  have y := serves_const₃ (G := G) (x.toServes.copy g) <| by
    filter_upwards [good, bad, J.unit_nonneg] with n ⟨c, _, le, _⟩ bad _
    refine ⟨c, fun z => bad.2.2.2.2.2 ?_⟩
    have := mass n; have := ρ n
    rw [excess_eq_zero₂.2 (by order)]; positivity
  refine (Filter.Eventually.exists (f := (hyperfilter ℕ : Filter ℕ)) (p := fun _ => False) ?_).choose_spec
  filter_upwards [good, bad, h.term, J.ker_mem (over_prod₃ O s), y.exc_le_fibreImageRankLeak (show 0 < ε / 4 by positivity), h.frozen T.small m r (ε / 4) (by positivity), x.rational.over]
    with n ⟨c, z, le, small, S, sd, sg⟩ ⟨_, od, or, _, ok, bad⟩ ⟨eq, kr, _⟩ k first second o
  have total : T.mass n = O.weight B * (T.copy g).frame.κ n * exc ((T.copy g).probe n).part ((T.copy g).probe n).kernel := congrFun (T.mass_copy g).symm n
  change On ((T.copy g).probe n).sitesᶜ _ at od or ok
  change ¬exc (((T.copy g).probe n).part ⊓ _) (((T.copy g).probe n).value _ _ ⊔ _) ≤ _ at bad
  generalize (T.copy g).probe n = p at *
  have op := p.on_part
  have f := Class.inf _ (K.S.V.le c) (Class.sup _ (K.S.V.le kr) (k β).1)
  replace second := second _ c z (by sites)
  have oz : On p.sitesᶜ (G n ⊓ (R n ⊔ J.ker β n)) := by sites
  have l : G n ⊓ (R n ⊔ J.ker β n) ≤ G n := inf_le_left
  generalize G n ⊓ (R n ⊔ J.ker β n) = Z at *
  replace first := first (⊤ ⊓ G n) (D n ⊔ ⊥) (p.part ⊓ Z) (eq ▸ (sys_mul (Class.top _) sd (by sites) (Class.bot _)).symm) (by sites) (by sites)
    (Class.inf _ (K.S.V.le p.part_mem) f) (by order)
  rw [sup_bot_eq, p.value_const (Class.top _) c (Class.top _) sd sg, top_inf_eq, inf_comm p.part (G n), sup_comm p.kernel, inf_comm p.part Z,
    O.fibreImageRankLeak_mul B _ ⟨f, c, (Sys.over_sys.1 (eq ▸ o)).2.1, l⟩ p.part_mem p.kernel_mem oz (by sites) od (by simpa) (by simpa using p.on_kernel)] at first
  have split := (inf_le_inf_right p.part le).trans_eq (Indep.sup_inf (by sites) (by sites))
  refine bad ((excess_mono₃ (c := Z ⊓ p.part ⊔ J.ker β n) (by order) (by order)).trans ((excess_sup_right_le _ (p.value ⊤ (D n) ⊓ G n) _).trans (first.trans ?_)))
  have a := mul_le_mul_of_nonneg_left second (mass n).le
  have b := mul_le_mul_of_nonneg_left small (mul_nonneg (mul_pos e (mass n)).le (ρ n))
  have rank := excess_inf_eq_mul_rk₂ (Class.top _) sd (show On Sᶜ (G n) by sites)
  rw [top_inf_eq, ← Sys.rank_sys ⊤, show sys ⊤ (D n) = _ from eq, Sys.rank_pow] at rank
  rw [rank, T.mass_copy]
  rw [total] at a b ⊢
  linarith

end RankTwoForms.Taylor
