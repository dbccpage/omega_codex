import Gln.GaussianModel.RankTwo.Lift.Basic.ProportionsAndDeficits
import Gln.GaussianModel.RankTwo.Foundations.LangtonValuedLattices.PointExponent
import Gln.GaussianModel.RankTwo.Foundations.LangtonValuedLattices.HallLemma.GeneralSection

noncomputable section
namespace RankTwoForms.Lift
open GaussianFoundations GaussianFoundations.Galois Maass Lin.Sub ValuedField
open Set hiding diagonal

variable {K : Lin} [Tensor K] [ValuedField K] {P : Type} {N : Amb K P} {X : K.Mod Unit} {S : Set Site} {w : Weight P} {θ ε : ℝ}

theorem Amb.Valid.exists_section (v : N.Valid) [w.IsMean] (o : w.IsMeanExchangeable fun z => span N.source ⊓ N.kernel z) (l : X ≤ N.source) (i : N.source ≲ X) 
    (x : Lies (N.sites ∪ Sᶜ) X) (c : S.Countable) (t : 0 ≤ θ) (e : 0 < ε) : ∃ u ≤ X, Lies (N.sites ∪ Sᶜ) u ∧ rk (span u) = N.rank ∧ N.share w θ X ≤ N.share w θ u + ε := by
  obtain ⟨T, _, cT, _⟩ := Lies.exists_countable x
  have p := v.rank_pos
  have : Nonempty P := w.nonempty
  have k (z) : exc (span X) (span N.source ⊓ N.kernel z) ≤ N.rank := by
    have e (X Y : K.Sub Unit) : exc X Y = rk X - rk (X ⊓ Y) := by rw [exc]; linarith [rk_sup_add_inf X Y]
    rw [e, ← inf_assoc, inf_of_le_left (span.mono l), ← e]; exact v.excess_span_kernel_le_rank l z
  obtain ⟨u, Q, s, _, h⟩ := exists_isSection_lenShare (X := X) (ε := ε * N.rank / (θ + 1)) w (fun z => span N.source ⊓ N.kernel z)
    (fun z => by sites) (v.countable.union cT) c k (v.rank_le.trans (rk_mono i.span_le)) (by positivity) (by sites) (by within [l.trans v.integral])
  refine ⟨u, s.le, by sites [s.on_sites], s.rk_eq, ?_⟩
  have c {Y} (l : Y ≤ N.source) := w.lenShare_congr fun z => inf_vanish (A := N.kernel) (m := fun _ => θ) (z := z) (l.trans (le_sub_span _)) (le_sub_span _)
  rw [Amb.share, Amb.share, ← c l, ← c (s.le.trans l), div_add' _ _ _ p.ne']
  refine div_le_div_of_nonneg_right ((h _ _ θ l t fun _ => le_rfl).trans ?_) p.le
  gcongr _ + ?_; field_simp; linarith

end RankTwoForms.Lift
