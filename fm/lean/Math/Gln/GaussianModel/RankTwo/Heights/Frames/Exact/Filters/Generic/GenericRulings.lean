import Gln.GaussianModel.RankTwo.Heights.Frames.Exact.Filters.Generic.Degrees
import Gln.GaussianModel.RankTwo.Points.Ruled.FibreCuts
import Gln.GaussianModel.RankTwo.Points.Ruled.GenericCuts
import Gln.GaussianModel.RankTwo.Points.Ruled.Twist
import Gln.GaussianModel.RankTwo.TameSystems.Sheaf.SlopeBounds

namespace RankTwoForms.Heights.ExactFrameFilter
open GaussianFoundations GaussianFoundations.Galois Maass Filter Topology Points Samp

variable {Ω K : Lin} [Tensor Ω] [Complete Ω] [Tensor K] [ValuedField K] {S : GenericSurface Ω} {f : SitedFieldEmbedding S.const.lin K} {Q : Sample S f} {w : Weight Q.P}

open Varieties in
theorem eventually_hull_ruler {R d} {p ε : ℝ} (h : ScaledDeg S R d) (i : Fin 2) (p0 : 0 < p) (e : 0 < ε) : ∀ᶠ q in atTop, ∀ y : Fin 2 → ℝ, y i = p → y i.rev = q →
    ∀ Λ ≥ 0, S.hull R y Λ ≤ (p + d i + ε) * q + ε * Λ := by
  have o := Bases.over_family (V := S.variety) h.isOver
  have r := o.rational (a := d) fun i Λ => (Change.tilt_family ..).trans_le (show (S.height i).tilt R Λ ≤ _ by simpa using h.tilt 1 i Λ Λ.cast_nonneg)
  obtain ⟨B, b⟩ := S.variety.family.exists_axis i p0.le
  have x := b.even.rational.mul r.1; have d0 := (deg_nonneg ..).trans (r.2 i)
  obtain ⟨L, l, eq⟩ : ∃ L > 0, p + d i + ε = ε * L := ⟨(p + d i + ε) / ε, by positivity, by field_simp⟩
  filter_upwards [eventually_hullOver_le (Finset.mem_univ i.rev) x.over l.le e, eventually_gt_atTop 0] with q k q0 y e₁ e₂ Λ z
  obtain ⟨V, v⟩ := S.variety.family.exists_axis i.rev q0.le
  have o := x.over.mul v.even.over; have m := mul_pos q0 l
  replace k := k V v
  grw [show Finset.univ.erase i.rev = {i} by fin_cases i <;> rfl, x.hullOver_le_deg i l.le, deg_mul b.even.rational r.1, b.even.deg_eq, r.2 i,
    Pi.single_eq_same, hullOver_univ o m.le, eq] at k
  rw [show S.hull R y Λ = _ from hull_eq_family (V := S.variety) (B := B * V) h.isOver (by convert b.mul v; ext k; fin_cases i <;> fin_cases k <;> simpa)
    (fun j => by subst e₁ e₂; fin_cases i <;> fin_cases j <;> assumption) z, mul_right_comm, eq]
  obtain le | le := le_total Λ (q * L)
  · linarith [hull_mono o z le, mul_nonneg e.le z]
  have n := m.trans_le le
  have c := (concaveOn_hull o).2 (Set.mem_Ici.2 z) Set.self_mem_Ici (div_pos m n).le (sub_nonneg.2 ((div_le_one n).2 le)) (add_sub_cancel ..)
  simp only [smul_eq_mul, mul_zero, add_zero, div_mul_cancel₀ _ n.ne', (price_hull_le_parameter₂ o le_rfl).antisymm (hull_nonneg o le_rfl)] at c
  grw [k, div_mul_eq_mul_div, div_le_iff₀ n] at c
  exact le_add_of_nonneg_of_le (by positivity) (le_of_mul_le_mul_left (by linarith) m)

variable (h : Q.IsGeneric w)
include h

open Finset in
theorem exists_hasCut {j : ℕ} {J : Fin j → Ω.Sub Unit} {s C N A} {η ε : ℝ} (e : ∀ l, sys ⊤ (J l) = S.prod s) (k : IsCut S.const J η C N A) (n : S.const N)
    (p : 0 < exc N A) (small : η ≤ j * (1 / 2) ^ s.card * ε * exc N A) (share : (1 - ε) * exc N A ≤ exc C A) (e0 : 0 ≤ ε) :
    ∃ M, Q.IsLattice w (sysOver S f (sys N A)) M ∧ M.HasCut w (Q.plain s) j (exc N A) ε := by
  have := h.isMean
  obtain ⟨T, x, y⟩ := Indep.exists_common (X := ![N, A]) (Y := J) (Fin.forall_fin_two.2 ⟨k.source, k.kernel⟩)
  obtain ⟨U, i, u, o⟩ := On.exists_countable_family x
  obtain ⟨a, _, v, on⟩ := h.exists_values_on (fnOver_mem S f A) (fnEmb_apply S f A ▸ (fnEmb S f).on (o 1))
  let X (C : Ω.Sub Unit) := sampledSystem₂ (f (S.const.toLin C)) a
  have lat : Q.IsLattice w (sysOver S f (sys N A)) (X N) := by rw [sysOver_sys, fnOver_const S f n]; exact (Sample.evaluates_sys v _).isLattice
  have rank := (lat.hasRank h).le
  rw [rank_sysOver, Sys.rank_sys] at rank
  obtain ⟨D, d, le, ind, sum⟩ := k.rel
  have const (t : Finset (Fin j)) : S.const (N ⊓ t.inf D) := Class.inf _ n (Finset.inf_induction (Class.top _) (fun _ a _ => Class.inf _ a) fun l _ => d l)
  have mean {C B b} (c : S.const C) (v : Q.Values w (fnEmb S f B) b) := (h.mean_excess₂ (ι := Unit) (Q.values_of_const w c) v).trans ((fnEmb S f).excess_hom_eq C B)
  have (t : Finset (Fin j)) : ∃ e, w e ≤ ∑ l ∈ t, exc (D l) (A ⊔ J l) ∧ Samp.Cuts (Q.plain s) #t e (X N) (X (N ⊓ t.inf D)) := by
    induction t using Finset.induction with
    | empty => exact ⟨fun _ => 0, by simp, by simpa using Cuts.refl _ _⟩
    | insert l t m ih =>
      obtain ⟨e₁, b₁, c⟩ := ih
      obtain ⟨W, _, cW, -, d, x, z⟩ := ((k.source l).inf_left (Cut.indep_inf fun l' m' => (ind l' l (ne_of_mem_of_not_mem m' m)).symm).symm).exists_countable
      obtain ⟨b, _, v', o, e⟩ := h.exists_blade (e l) (u.union cW) (Set.compl_union .. ▸ On.inter (On.mono (y l) (Set.compl_subset_compl.2 i)) (On.compl z d))
      have c' := e ▸ step_sampled_excess_sup (S := U ∪ W) (On.inr (f.on (S.const.toLin.on (const t) x))) (fun z => On.inl (on z)) (Class.top _) o
        (le_inf (f.mono (S.const.toLin.mono (const (insert l t)) (const t) (inf_le_inf_left _ (inf_mono (subset_insert ..))))) le_top)
      refine ⟨_, ?_, card_insert_of_notMem m ▸ c.step c'⟩
      simp only [w.map_add, Sample.size_plain, one_mul, sum_insert m]
      grw [b₁, mean (B := A ⊔ J l) (const _) (by rw [Hom.map_sup]; exact v.sup v'), inf_le_right (a := N), Finset.inf_le (mem_insert_self l t), add_comm]
  obtain ⟨e, b, c⟩ := this univ
  replace c := (c.isSub (.refl _) (isSub_sampled_of_le (f.mono (S.const.toLin.mono k.const (const _) (le_inf k.le (Finset.le_inf fun l _ => le l)))))).cutsTo
    (w := w) (t := j) (η := ε * exc N A * w (Q.plain s).rank) (by simp)
    (by simp [show (Q.plain s).rank = _ from funext fun _ => Q.rank_plain] at small ⊢; linarith) (by simp) (mul_nonneg (by positivity) (mean_rank_nonneg ..))
  rw [Sample.size_plain, one_pow] at c
  exact ⟨_, lat, rank, _, _, c, (c.isPart.rankLE rank).generates (by simpa [Weight.share, mean k.const v] using share)⟩

theorem generic_ruled (i : Fin 2) (m : ℕ) (p : 0 < m) : ∀ᶠ n : ℕ in atTop, ∀ v : Member, ∃ R d M, ScaledDeg S R d ∧ d i ≤ n / m * v.scale i ∧
    Q.IsLattice w (sysOver S f R) M ∧ M.HasCut w (Q.member v ^ n) (2 ^ n / (m + 1)) R.rank (1 / m) := by
  filter_upwards [Ruled.exists_cut S i (t := 1 / (m + 1)) (b := 1 / m) (η := 1 / (m + 1) * (1 / m)) (by positivity) (by gcongr; simp) (by positivity)]
  rintro n ⟨u, _, _, d, j, -, deg, le, long, ⟨J, C, N, A, knife, cut, rfl, rfl⟩, share⟩ v
  have ⟨const, _, pos⟩ := Sys.over_sys.1 deg.isOver
  obtain ⟨M, x, y⟩ := exists_hasCut (h.twist (.act S (u⁻¹ * v))) (ε := 1 / m) (fun l => (knife.copy l).trans Ruled.fill_prod) cut const pos
    (by gcongr ?_ * _ * _; simpa [← div_eq_mul_inv, le_div_iff₀] using long) (by simpa using share.le) (by positivity)
  replace x := (h.isLattice_twist (.act S (u⁻¹ * v)) deg.isOver).1 x
  rw [Symmetry.act_emb] at x
  refine ⟨_, _, M, deg.act (u⁻¹ * v), ?_, x, ?_⟩
  · exact (mul_le_mul_of_nonneg_right le ((u⁻¹ * v).pos i).le).trans_eq (by have := u.pos i; simp [field])
  simpa [Sample.member] using y.mono (t' := 2 ^ n / (m + 1)) (by linear_combination long) le_rfl

end RankTwoForms.Heights.ExactFrameFilter
