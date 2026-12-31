import Gln.GaussianModel.RankTwo.SignComparison.Cuts.CutSolutionsInModel
import Gln.GaussianModel.RankTwo.SignComparison.Cuts.BogomolovInequality
import Gln.GaussianModel.RankTwo.SignComparison.Twist.GenericSolutions.OppositeLineBundles
import Gln.GaussianModel.RankTwo.GenericSurface.Bases.HullHomogeneity
import Gln.GaussianModel.RankTwo.Descent.Pairing.Volume

noncomputable section
namespace RankTwoForms.Same.Cuts
open GaussianFoundations GaussianFoundations.Galois Maass Varieties Filter Topology Descent
open scoped RealInnerProductSpace

section
variable {k : Lin} [Tensor k] [Complete k] {T : Surf k} {C L R X : ℕ → Sys (Fun k)} {α β : T.SystemClass₂} {ν : T.Prim} {ε : ℕ → ℝ} {e m s μ : ℝ}

theorem dot_eq_proj (l : T.Approaches L α) (ρ) : T.V.family.dot (T.V.family.cls L) ρ = Surf.dot α (T.proj ρ) := by
  have := discrim_le_zero (a := Surf.dot (T.proj ρ) (T.proj ρ) - T.V.family.dot ρ ρ) (b := 2 * (Surf.dot α (T.proj ρ) - T.V.family.dot (T.V.family.cls L) ρ)) (c := 0) fun t => by
    have := Surf.inter_le_dot_proj (S := T) (T.V.family.cls L + t • ρ)
    rw [← dot_apply] at this
    simp [l.proj, Twist.Solve.dot_eq l l, dot_comm ρ (T.V.family.cls L), Surf.dot_comm (T.proj ρ) α] at this
    linarith
  symm; simpa [discrim, sub_eq_zero] using this

theorem le_inner_of_rank_le_hull (l : T.Approaches L (fun _ => 1 / 10, ν)) (opp : Surf.Nef ((fun _ => 1 / 10, -ν) : T.SystemClass₂)) (r : T.V.family.Rational R) (flat : μ ≤ T.V.family.hull R μ)
    (near : 1 - e ≤ μ) (e0 : 0 ≤ e) (e1 : e ≤ 1 / 2) (le : Surf.IsNefLe (T.proj (T.V.family.cls R)) β) (deg : β.1 0 + β.1 1 ≤ 2) (p : ∀ n, 0 < ε n) (lim : Tendsto ε (hyperfilter ℕ) (𝓝 0))
    (h : ∀ᶠ n in hyperfilter ℕ, (C n * L n).IsSub T.V.const (R n) ∧ (0 < (C n).rank → (C n).Over T.V.const T.V.field) ∧
      (ε n < m → (m - ε n) * (R n).rank ≤ (1 + ε n) * ((C n * L n).rank * T.V.hull (C n) (fun _ => ε n) μ))) :
    m ≤ (1 - 1 / 10) ^ 2 - ‖ν‖ ^ 2 + 2 * ⟪ν, β.2⟫ + 2 * e * μ := by
  have μ0 : 0 < μ := by linarith
  obtain ⟨s, share⟩ : ∃ s, Tendsto (fun n => (C n * L n).rank / (R n).rank) (hyperfilter ℕ) (𝓝 s) :=
    ⟨_, T.V.family.tendsto_lim (h.mono fun n h => ⟨div_nonneg (Sys.rank_nonneg _) (Sys.rank_nonneg _), div_le_one_of_le₀ h.1.rank_le (Sys.rank_nonneg _)⟩)⟩
  have s0 : 0 ≤ s := ge_of_tendsto' share fun _ => div_nonneg (Sys.rank_nonneg _) (Sys.rank_nonneg _)
  have ov (p : 0 < s) : T.V.family.Over C := (h.and (share.eventually_const_lt p)).mono fun n ⟨h, l⟩ => h.2.1 ((Sys.rank_nonneg _).lt_of_ne fun e => by simp [← e] at l)
  have bound {c} (c0 : 0 ≤ c) (b : ∀ᶠ n in hyperfilter ℕ, (C n).Over T.V.const T.V.field → T.V.hull (C n) (fun _ => ε n) μ ≤ c) : m ≤ s * c := by
    obtain z | m0 := le_or_gt m 0
    · exact z.trans (by positivity)
    suffices m - 0 ≤ (1 + 0) * (s * c) by simpa
    refine le_of_tendsto_of_tendsto (lim.const_sub m) ((lim.const_add 1).mul (share.mul_const c)) ?_
    filter_upwards [h, b, lim.eventually_lt_const m0, r.over] with n h b l o
    have := p n; have := (C n * L n).rank_nonneg
    rw [div_mul_eq_mul_div, ← mul_div_assoc, le_div_iff₀ o.pos]
    obtain z | q := (C n).rank_nonneg.eq_or_lt
    exacts [by simpa [← z] using h.2.2 l, by grw [h.2.2 l, b (h.2.1 q)]]
  have low : m ≤ s * T.V.family.hull C μ := by
    obtain rfl | q := s0.eq_or_lt
    · simpa using bound μ0.le (.of_forall fun n o => by
        simpa [Variety.hullAt_family] using Volume.price_hullAt_le_parameter (𝓕 := T.V.family) (X := fun _ => C n) (.of_forall fun _ => o) (fun _ => p n) μ0.le)
    refine (div_le_iff₀' q).1 <| le_hull_of_rat (ov q) μ0.le (fun _ => m / s) continuous_const fun a a0 _ =>
      Degree.le_of_small (fun w => T.V.family.hullAt C (fun _ => a) μ + w + w * μ) fun w w0 => (div_le_iff₀' q).2 ?_
    replace a0 : (0 : ℝ) < a := by positivity
    obtain ⟨δ, δ0, mono⟩ := Bases.hull_mul_le_hull T.V w0
    have := (hull_nonneg (ov q) μ0.le).trans (hull_le_hullAt (ov q) (fun _ => a0) μ0.le)
    refine bound (by positivity) ?_
    filter_upwards [lim.eventually_le_const (mul_pos δ0 a0), (tendsto_family_hull (ov q) a0 μ0.le).eventually_le_const (lt_add_of_pos_right _ w0)] with n l h o
    grw [← h, ← mono o .one (fun _ => ⟨p n, l⟩) (fun i Λ l => ((T.V.height i).tilt_const (Class.top _) (Class.bot _) l).trans_le (by positivity)) μ0.le, one_mul]
  have total (ρ) : T.V.family.dot T.V.family.rulings ρ = (T.proj ρ).1 0 + (T.proj ρ).1 1 := by simp [dot_rulings]
  obtain ⟨t, ht⟩ : ∃ t, t * (2 - 2 * (1 / 10)) = 1 - (1 / 100 - ‖ν‖ ^ 2) := ⟨_, div_mul_cancel₀ _ (by norm_num)⟩
  have big : 1 / 2 ≤ t := by linarith [sq_nonneg ‖ν‖]
  have one := le.dot (T.nef_rulings (a := fun _ => 1) fun _ => zero_le_one); have two := le.dot opp
  have := share_mul_le (a := 1 / 10) (t := t) r l.converges.rational flat near e0 e1 (by rw [total]; simp only [Surf.dot_rulings_left] at one; linarith) (by rw [total, l.proj]; ring) le_rfl
    (fun ρ z => by have := opp.dot_proj_mono z; rw [dot_eq_proj l, total]; simp [Surf.dot] at this ⊢; linarith)
    (by rw [vol_eq_dot, dot_eq_proj l, l.proj, Surf.dot_self, ht]; ring) big (h.mono fun _ h => h.1) share fun p => ⟨ov p, le_rfl⟩
  simp only [map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul, total, dot_eq_proj l, l.proj] at this
  simp only [Surf.dot, inner_zero_left, inner_neg_left, real_inner_self_eq_norm_sq] at this one two
  nlinarith only [low, this, one, two, deg, ht, big]

end

variable {Ω : Lin} [Tensor Ω] [Complete Ω] {S : GenericSurface Ω} {E : Coeff S} {ν : E.surf.Prim} {w : ℝ}

theorem hasKnives_of_lines (w0 : 0 < w) (h : ∀ a ≥ 1 / 20, HasLines E.surf (fun _ => a, w • ν)) (h' : HasLines E.surf (fun _ => 1 / 10, -(w • ν))) : HasKnives ν := by
  obtain ⟨ε, -, mem, lim⟩ := exists_seq_strictAnti_tendsto' (show (0 : ℝ) < 1 / 20 by simp)
  have e1 (i) : ε i ≤ 1 := by linarith [(mem i).2]
  have B (i) := (nonempty_blade (a := 1 / 10) (h _ (by linarith [(mem i).2])) h' (by norm_num) (mem i).1 (e1 i)).some
  choose K γ k using fun i => (B i).exists_knife (fun _ => le_rfl) h'
  refine ⟨_, by simp, w, w0, K, 2 / w, ?_⟩
  filter_upwards [Ioo_mem_nhdsGT one_half_pos] with e ⟨e0, half⟩ A j Y M X β μ c mul flat near x le _ deg sol
  rw [abs_le] at near
  have μ0 : 0 < μ := by linarith [near.1]
  obtain ⟨i, top, all⟩ := exists_slow fun i => (k i).eventually_generates_solutions (mem i).1 (e1 i) mul flat μ0 x (sol i)
  obtain ⟨R, all⟩ := skolem.1 (all.mono fun _ h => h _ le_rfl)
  obtain ⟨C, all⟩ := skolem.1 all
  replace lim := lim.comp top
  have l : A.surf.Approaches (fun n => Fun.sys j.emb.toPoint (B (i n)).L) (fun _ => 1 / 10, j.prim (w • ν)) := Twist.Solve.approaches_map j.ground.change
    ⟨fun _ => (B _).fixed, tendsto_iff_dist_tendsto_zero.2 (squeeze_zero (fun _ => dist_nonneg) (fun n => (B (i n)).near) (by simpa using lim.const_mul 2)),
      fun δ p => ⟨1, zero_le_one, (lim.eventually_le_const p).mono fun n l a => (sub_le_sub_left l _).trans ((B (i n)).tail a)⟩⟩
  simp only [← sysMap_eq] at l
  have ⟨r, less⟩ := cls_le_of_covers x.rational l.converges.rational (fun n => (mem (i n)).1) lim (all.mono fun _ h => h.1)
  have incl : A.surf.V.family.Incl X R := fun δ p => (all.and (lim.eventually_le_const (half_pos p))).mono fun n ⟨h, (l : ε _ ≤ _)⟩ => h.2.1.mono (by linarith)
  have opp := j.ground.change.nef (let ⟨_, _, y⟩ := h'; .of_tendsto y.tendsto (by simp))
  have := le_inner_of_rank_le_hull l (by rw [← map_neg]; exact opp) r ((x.le_hull flat.weak μ0).trans ((incl.covers x.rational.over r.over).hull_le r.over x.rational.over μ0.le))
    (by linarith [near.1]) e0.le half.le ((Surf.proj_mono less).trans le) deg (fun n => (mem (i n)).1) lim (all.mono fun _ h => h.2.2)
  rw [LinearIsometry.norm_map, map_smul, real_inner_smul_left] at this
  exact le_of_mul_le_mul_left (by linear_combination this / 2 + e * (near.2 + half.le) + e0.le / 2 - e * mul_div_cancel₀ 2 w0.ne') w0

end RankTwoForms.Same.Cuts
