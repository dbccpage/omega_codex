import Gln.GaussianModel.RankTwo.Heights.Frames.BalancedLatticeSections

noncomputable section
namespace RankTwoForms.Heights.Space
open GaussianFoundations GaussianFoundations.Galois Maass ValuedField

variable {K : Lin} [Tensor K] [ValuedField K] {P : Type} {N M : Space K P} {Z J : K.Mod Unit} {l μ : ℝ} (v : Weight P)

abbrev own (N : Space K P) (Z : K.Mod Unit) (l : ℝ) : P → K.Mod Unit := ValuedField.vanish Z N.kernel fun _ => l

structure IsFull (N : Space K P) (Z : K.Mod Unit) : Prop extends N.Valid where
  le : Z ≤ N.lat
  within : N.lat ≲ Z
  on_sites : Lies N.sites Z

namespace IsFull
variable (z : N.IsFull Z)
include z

theorem span_eq : span Z = N.source := le_antisymm ((span.mono z.le).trans (span_lat _).le) (z.within.elim fun _ h => by simpa using span.mono h)

theorem mul (m : M.Valid) (d : Disjoint N.sites M.sites) : (N * M).IsFull (Z * M.lat) :=
  ⟨z.1.mul m d, mul_le_lat z.1 m d z.le le_rfl z.on_sites m.lies,
    by have := z.on_sites; have := z.lies; have := m.lies; rw [lat_mul z.1 m d]; exact Within.mul z.within (.refl _), Lies.mul (Lies.inl z.on_sites) (Lies.inr m.lies)⟩

theorem lenShare_self_eq_mul_rank [v.IsMean] (p : 0 ≤ l) : v.lenShare (N.own Z l) Z = l * N.rank := by rw [v.lenShare_vanish_const _ _ p (by within [z.le]), z.span_eq, z.mean_share]

theorem rank_mul_share_le_lenShare_vanish_add (k l : ℝ) (i : J ≤ Z) :
    N.rank * N.share v (fun _ => k + l) J ≤ v.lenShare (fun x => N.vanish (fun _ => k + l) x ⊔ twist l Z) J + N.rank * N.share v (fun _ => k) Z := by
  have := z.le
  have e := v.lenShare_vanish_twist N.lat N.kernel (fun _ => k + l) l Z
  rw [add_sub_cancel_right] at e
  rw [← z.lenShare_eq, ← z.lenShare_eq, ← e]
  exact (v.lenShare_le_lenShare _ (le_sup_left (b := twist l Z))).trans ((v.lenShare_sup ..).trans (add_comm ..)).le

omit z in
theorem auxiliary_le (k l : ℝ) (x) : N.own Z l x ≤ N.vanish (fun _ => k + l) x ⊔ twist l Z := sup_le le_sup_right (sub_le_vanish.trans le_sup_left)

theorem share_le_lenShare_div_rank_add (k l : ℝ) (i : J ≤ Z) : N.share v (fun _ => k + l) J ≤ v.lenShare (N.own Z l) J / N.rank + N.share v (fun _ => k) Z := by
  rw [← sub_le_iff_le_add, le_div_iff₀ z.rank_pos]; linarith [z.rank_mul_share_le_lenShare_vanish_add v k l i, v.lenShare_mono (auxiliary_le (N := N) (Z := Z) k l) (le_refl J)]

theorem lenShare_div_rank_le_share_add [v.IsMean] (k : ℝ) (p : 0 ≤ l) (i : J ≤ Z) :
    v.lenShare (N.own Z l) J / N.rank ≤ N.share v (fun _ => k + l) J + (l - N.share v (fun _ => k + l) Z) + N.share v (fun _ => k) Z := by
  have := z.le
  have u : Z ≲ᵤ N.own Z l := by within_all
  have u' := u.mono (auxiliary_le k l)
  have a := v.lenShare_mono (fun x => sup_le_sup_right (auxiliary_le (N := N) (Z := Z) k l x) J) (le_refl Z)
  have b := v.lenShare_quot_le (N.vanish fun _ => k + l) J (twist l Z)
  rw [v.lenShare_quot i _ u', v.lenShare_quot i _ u, z.lenShare_self_eq_mul_rank v p] at a; rw [z.lenShare_eq] at b
  rw [div_le_iff₀ z.rank_pos]; linarith [z.rank_mul_share_le_lenShare_vanish_add v k l le_rfl]

variable (m : M.Valid) (d : Disjoint N.sites M.sites) (i : J ≤ M.lat) (o : Lies N.sitesᶜ J)
include m d i o

theorem lenShare_mul_div_rank_eq_share (l : ℝ) : v.lenShare ((N * M).own (Z * M.lat) l) (Z * J) / (N * M).rank = M.share v (fun _ => l) J := by
  have := v.lenShare_smul_vanish (S := N.sitesᶜ) (A' := N.kernel) (fun x => On.compl (m.kernel_on x) d) (by simpa using z.kernel_on) Z M.lat J (fun _ => l)
    (by within [z.le]) (by within) (Lies.compl m.lies d) o (by simpa using z.on_sites)
  simp only [z.span_eq, z.rank_eq, Lin.Sub.pow_unit, sup_comm (M.kernel _), Weight.const_mul] at this
  exact (congrArg (· / _) this).trans (mul_div_mul_left _ _ z.rank_pos.ne')

theorem deficit_mul [v.IsMean] (p : 0 < l) (q : 0 ≤ μ) : v.lengthDeficit μ (Z * J) ((N * M).own (Z * M.lat) l) ≤ M.rank * v.lengthDeficit μ Z (N.own Z l) := by
  have := z.hasLim; have := z.le; have := z.on_sites; have := m.lies
  have h := mul_le_mul_of_nonneg_left (v.deficitAt_smul_le z.kernel_on (fun x => On.compl (m.kernel_on x) d) M.rank l μ J Z (by within) (by within)
    z.on_sites o p q m.rank_pos.le) p.le
  have e (x) : (exc (span J) (M.kernel x) - M.rank)⁺ = 0 := by
    rw [posPart_eq_zero, sub_nonpos, ← m.rank_eq x]; gcongr; exact (span.mono i).trans (span_lat _).le
  simp only [e, zero_mul, Weight.const, mul_zero, add_zero, Lin.Sub.pow_unit] at h
  rw [mul_left_comm, v.mul_deficitAt _ _ _ _ p, v.mul_deficitAt _ _ _ _ p, ← mul_eq_smul, mul_comm J] at h
  exact (v.lengthDeficit_mono le_rfl (fun x => vanish_mono (by gcongr) (fun _ => le_rfl) fun _ => le_rfl) (.vanish (.const l) (.refl _)) q).trans h

end IsFull
end RankTwoForms.Heights.Space
