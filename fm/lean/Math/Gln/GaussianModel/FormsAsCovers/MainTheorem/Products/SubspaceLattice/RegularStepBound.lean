import Gln.GaussianModel.FormsAsCovers.MainTheorem.Products.SubspaceLattice.RankFunction

noncomputable section

namespace FormsAsCovers.Summit.Products.Lat

open CategoryTheory GaussianFoundations.Laurent QuaternionForms Grand Grand.Limit RamanujanBound Filter Topology Products.Union
open Tests.Filtration hiding gap
open Summit.Model (dim)

variable {P ι : Type} [Divisors P] {d : ℕ} {X : Summit.Model P d} {H : (convex P).Convex} {F : Frame ι X H} [NeZero d] {e g : Point} {W : Stage F}
  {I J : W.Part} {𝒟 : Family W} {γ ρ : ℝ}

open Stage

local notation "𝐞" => Dir.by Dir.one 1

def Stage.Endo.miss (u : W.Endo e) (w g : Point) (U Z : W.Sub) (I J : W.Part) : ℝ := ∑ o ∈ F.wideBox w,
  (gap (g + o) (.principal U) (.principal Z ⊓ u.comap (span o I)) + gap (g + e + o) (span o J) (u.map (.principal Z) ⊔ span o I))

namespace Deform

variable (Δ : Deform F) [fits : Δ.Fits 𝒟]

theorem φ_comap {u : W.Endo e} {A A'} (op : 𝒟.Op u) (z : e .slow = 0) (a : 𝒟.Def g A) (b : 𝒟.Def (g + e) A') (j : 𝒟.Def (g + e) J) (h : 𝒟.NoLowSlopeAbove g A γ)
    (k : 𝒟.NoLowSlopeAbove (g + e) A' γ) (l : u.map A ≤ A') :
    Δ.φ 𝒟 g (A ⊓ u.comap J) ≤ Δ.φ 𝒟 (g + e) J + γ + 𝒟.defect u g 0 𝒟.bot A 𝒟.bot A' + 4 * 𝒟.defect u g 𝐞 𝒟.bot A 𝒟.bot A' := by
  have fine := fits.fine
  have pos t : 0 ≤ 𝒟.defect u g t 𝒟.bot A 𝒟.bot A' := add_nonneg (excess_nonneg₃ ..) (excess_nonneg₃ ..)
  have c := Δ.C₀_pos.le
  have low {g I γ} (h : 𝒟.NoLowSlopeAbove g I γ) (a) := mul_le_mul_of_nonneg_left (h.lack_le fine a) c
  have rank : Δ.rank 𝒟 g A - Δ.rank 𝒟 (g + e) A' ≤ Δ.C₀ * (12 * γ + 2 * 𝒟.defect u g 0 𝒟.bot A 𝒟.bot A' + (8 * d + 10) * 𝒟.defect u g 𝐞 𝒟.bot A 𝒟.bot A') := by
    have := (abs_le.1 (Δ.isTest.abs_value_sub_le_defect z op (.bot a.has) a (.bot b.has) b (a.bot_le fine) (b.bot_le fine) (fine.map_bot op) l)).1
    simp only [show ∀ T B g, 𝒟.saturatedValue T B g 𝒟.bot = T g 𝒟.bot by simp [Family.saturatedValue, Family.grow, Family.span_bot]] at this
    simp only [rank]
    linarith [(abs_le.1 (Δ.isTest.abs_hull_sub_saturatedValue_le a h)).2, (abs_le.1 (Δ.isTest.abs_hull_sub_saturatedValue_le b k)).1, low h a, low k b, low fits.reg.slopes.noLowSlopeAbove_bot (.bot a.has), low fits.reg.slopes.noLowSlopeAbove_bot (.bot b.has)]
  have grow : 𝒟.grow .one g A - 𝒟.grow .one (g + e) A' ≤ 𝒟.defect u g 𝐞 𝒟.bot A 𝒟.bot A' := by
    have := a.index_span (t := 𝐞) fine (.bot b.has) op (by simp) (a.bot_le fine) (b.bot_le fine) (fine.map_bot op) l
    simp only [Family.defect, Family.span_bot] at this ⊢
    exact this.ge.trans ((sub_le_self _ (excess_nonneg₃ ..)).trans (le_add_of_nonneg_right (excess_nonneg₃ ..)))
  have onto : exc (g + e + 𝐞) (𝒟.span 𝐞 A') (𝒟.span 𝐞 (u.map A ⊔ J)) ≤ 𝒟.defect u g 𝐞 𝒟.bot A 𝒟.bot A' := by
    rw [fine.span_map_sup op, add_right_comm]; exact le_add_of_nonneg_of_le (excess_nonneg₃ ..) (excess_mono₂ le_rfl (sup_le_sup_left (𝒟.span_mono _ (j.bot_le fine)) _) _)
  have small := Δ.small
  rw [Setup.C₁] at small
  have tiny : Δ.C₀ * Δ.ε ≤ 1 / 18 := by linarith [mul_nonneg d.cast_nonneg (mul_nonneg c Δ.pos)]
  linarith [Δ.φ_map op z a j, Δ.φ_sub_le (a.map_sup fine z op j) b, φ.eq_1 𝒟 Δ g A, φ.eq_1 𝒟 Δ (g + e) A', mul_le_mul_of_nonneg_left rank Δ.pos,
    mul_le_mul_of_nonneg_left grow (a := 1 - Δ.C₁ * Δ.ε) (by linarith [Δ.small]), mul_nonneg (mul_nonneg Δ.C₁_pos.le Δ.pos) (pos 𝐞), pos 0, pos 𝐞,
    mul_le_mul_of_nonneg_left small (pos 𝐞), mul_le_mul_of_nonneg_left tiny (pos 𝐞), mul_le_mul_of_nonneg_left tiny (pos 0),
    mul_le_mul_of_nonneg_left (tiny.trans (by norm_num : (1 / 18 : ℝ) ≤ 1 / 12)) ((𝒟.kernel_nonneg ..).trans (h.lack_le fine a))]

theorem test_sub (u : W.Endo e) {U Z : W.Sub} (p : g.Pos) (one : 1 ≤ (g + e) .slow) (tame : ∀ o ∈ F.wideBox Δ.w, U.IsTame (g + o) ∧ Z.IsTame (g + o))
    (h : 𝒟.Def (g + e) I) (k : 𝒟.Def (g + e) J) : |Δ.test Δ.τ (g + e) J - Δ.test Δ.τ (g + e) I - (Stage.test Δ.τ Δ.w g Z - Stage.test Δ.τ Δ.w g U)| ≤
      F.cost Δ.w * Δ.A * (quotientIrregularity Δ.w g U + quotientIrregularity Δ.w g Z + Δ.flawCostConstant * 𝒟.lack (g + e) I + Δ.flawCostConstant * 𝒟.lack (g + e) J + u.miss Δ.w g U Z I J) := by
  have a := approx_spec (fits.fine.plain h)
  have b := approx_spec (fits.fine.plain k)
  have const g (Z : W.Sub) : Tends g (fun _ => Z) (.principal Z) := by simp [Tends, gap]
  have rows := Under.sum fun o (m : o ∈ F.wideBox Δ.w) => have r := add_right_comm g e o
    ((const _ U).under ((const _ Z).inf ((r ▸ a.tends o).comap (r ▸ (a.tame · o)) (r ▸ (fits.fine.plain h).tame.span h.has.pos o) (p.add o) u))).add
      ((b.tends o).under ((r ▸ (const _ Z).map (fun _ => (tame o m).2) (frequently_principal (tame o m).2) (p.add o) u).sup (a.tends o)))
  refine ((((((Under.const _).add (Δ.under_koszulLength_of_definable h one a)).add (Δ.under_koszulLength_of_definable k one b)).add rows).mul (mul_nonneg (F.cost Δ.w).cast_nonneg Δ.bounds.nonneg)).mono
    (fun j => (Δ.bounds.map u p fun o m => ⟨(tame o m).1, (tame o m).2, a.tame j o, b.tame j o⟩).trans_eq ?_) le_rfl).le
      (((Δ.tendsto_test Δ.bounds k one).sub (Δ.tendsto_test Δ.bounds h one)).sub_const _).abs
  simp only [Finset.sum_add_distrib, apart, add_assoc]

set_option maxHeartbeats 400000 in
theorem rank_step (R : 𝒟.Reg F.first 1 (Δ.C 1) (Δ.D F.r₁ 1)) (u : W.Endo e) {U Z : W.Sub} (p : g.Pos) (one : 1 ≤ (g + e) .slow)
    (tame : ∀ o ∈ F.wideBox Δ.w, U.IsTame (g + o) ∧ Z.IsTame (g + o)) (h : 𝒟.Def (g + e) I) (k : 𝒟.Def (g + e) J) (l : I ≤ J)
    (irr : ∀ o ∈ F.wideBox Δ.w, R.irr (g + e) (o .one) I J ≤ ρ)
    (slopes : ∀ K, 𝒟.Def (g + e) K → I ≤ K → K ≤ J → exc (g + e) K I ≤ 4 * (d + 1) * exc (g + e + 𝐞) (𝒟.span 𝐞 K) (𝒟.span 𝐞 I) + γ) :
    Δ.rank 𝒟 (g + e) J - Δ.rank 𝒟 (g + e) I ≤ Δ.C₁ * exc (g + e + 𝐞) (𝒟.span 𝐞 J) (𝒟.span 𝐞 I) + (Stage.test Δ.τ Δ.w g Z - Stage.test Δ.τ Δ.w g U) - Δ.C₀ * exc (g + e) J I +
      F.cost Δ.w * Δ.A * (quotientIrregularity Δ.w g U + quotientIrregularity Δ.w g Z + 2 * u.miss Δ.w g U Z I J) + Δ.C₀ * (ρ + 2 * γ) := Family.le_of_forall_mul ((8 * d + 15) * Δ.C₀ + 1) fun η pos => by
  have fine := fits.fine
  obtain ⟨A, B, a, b, l₁, l₂, k₁, k₂, onto, main⟩ := Δ.isTest.exists_pair h k pos
  have ⟨l₃, l₄⟩ := sup_le_iff.1 l₂
  have op := fine.scalar (.one W)
  have a' := (add_zero (g + e)).symm ▸ a
  have b' := (add_zero (g + e)).symm ▸ b
  let D t := 𝒟.defect (Scalar.one W).endo (g + e) t I J A B
  have D0 t : 0 ≤ D t := add_nonneg (excess_nonneg₃ ..) (excess_nonneg₃ ..)
  have ρ0 : 0 ≤ ρ := (R.nonneg ..).trans (irr 0 (Frame.mem_grid.2 fun _ => ⟨0, by simp⟩))
  have miss : u.miss Δ.w g U Z A B ≤ 2 * u.miss Δ.w g U Z I J + Δ.rowCost * (D 0 + D 𝐞 + ρ + 2 * η) := by
    rw [Endo.miss, Endo.miss, Setup.rowCost, Finset.mul_sum, Finset.sum_mul, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun o m => le_trans (b := _ + skew (g + e + o) (Stage.span o I) (Stage.span o J) (Stage.span o A) (Stage.span o B)) ?_ (add_le_add le_rfl ?_)
    · have t {I} (h : 𝒟.Def (g + e) I) := add_right_comm g e o ▸ (fine.plain h).tame.span h.has.pos o
      have x := Part.IsTame.excess_map_eq_comap_of_isTame ((Union.tendsto_inf tendsto_fst ((tendsto_image u.gc_push.monotone_u _).comp tendsto_snd)).frequently
        ((frequently_prod_and.2 ⟨frequently_principal (p := (Sub.IsTame · _)) (tame o m).2, t a⟩).mono fun _ s => s.1.inf (s.2.pull u (p.add o)) (p.add o))) (t h) (p.add o) u
      rw [add_right_comm] at x
      replace l := span_mono o l; replace l₁ := span_mono o l₁; replace l₃ := span_mono o l₃; replace l₄ := span_mono o l₄
      generalize Stage.span o I = I, Stage.span o J = J, Stage.span o A = A, Stage.span o B = B, g + e + o = r, Order.Ideal.principal Z = Z, Order.Ideal.principal U = U at l l₁ l₃ l₄ x ⊢
      have y := x.ge.trans (excess_mono₂ (le_inf (le_sup_of_le_left (b := I) (u.gc.monotone_l inf_le_left)) (u.gc.l_le inf_le_right)) (le_refl I) r)
      simp only [gap, skew]
      linarith [excess_mono₂ (le_refl U) (inf_le_inf_left Z (u.gc.monotone_u l₁)) (g + o), excess_triangle₃ (g + o) (Z ⊓ u.comap A) (Z ⊓ u.comap I) U,
        excess_inf_right_le₂ (g + o) (Z ⊓ u.comap A) Z (u.comap I), excess_eq_zero_of_le (inf_le_left (a := Z) (b := u.comap A)) (g + o), show exc _ (Z ⊓ u.comap A) _ ≤ _ from y,
        excess_triangle₃ r ((u.map Z ⊔ I) ⊓ A) (J ⊓ A) I, excess_inf_inf_le₂ r (u.map Z ⊔ I) A J A, excess_self₂ r A, excess_triangle₃ r B (J ⊔ A) (u.map Z ⊔ A),
        excess_sup_left_le r J A (u.map Z ⊔ A), excess_eq_zero_of_le (le_sup_right (a := u.map Z) (b := A)) r, excess_mono₂ (le_refl J) (sup_le_sup_left l₁ (u.map Z)) r,
        excess_sup_left_le r (u.map Z) A B, excess_eq_zero_of_le l₄ r, excess_mono₂ (le_sup_left (a := u.map Z) (b := I)) l₃ r, excess_nonneg₃ r J (u.map Z ⊔ I),
        excess_nonneg₃ (g + o) U (Z ⊓ u.comap I), excess_nonneg₃ (g + o) (Z ⊓ u.comap I) U]
    · have le : o .one ≤ 1 := (Δ.split m g).2.trans (mod_cast Δ.le)
      have s {I} (h : 𝒟.Def (g + e) I) := gap_eq_zero.1 (Δ.gap_span h m)
      refine (add_le_add (((s k).1.inf (s a).1).excess_le_excess₂ (s h).2) ((s b).1.excess_le_excess₂ ((s k).2.sup (s a).2))).trans ?_
      rw [(Δ.split m _).1, ← skew, ← Family.defect_one, h.defect_slow fine rfl op (by simp) k a' b', mul_comm _ (1 + _ : ℝ), mul_assoc, mul_assoc]
      refine mul_le_mul (Setup.ratio_le one _) ((R.compare rfl op h k a' b' l l₄ ((map_one I).trans_le l₁) ((map_one J).trans_le l₃) le).trans (mul_le_mul (le_abs_self _) ?_
        (add_nonneg (add_nonneg (add_nonneg (D0 _) (D0 _)) (R.nonneg ..)) (R.nonneg ..)) (abs_nonneg _))) (D0 _) (by positivity)
      rw [add_zero]
      linarith [irr o m, (R.irr_le a b l₄ le).trans (mul_le_mul_of_nonneg_left (add_le_add k₁ k₂) (abs_nonneg _)),
        mul_nonneg (abs_nonneg (Δ.C 1)) (add_nonneg (add_nonneg (D0 0) (D0 𝐞)) ρ0)]
  have c := mul_nonneg (F.cost Δ.w).cast_nonneg Δ.bounds.nonneg
  have key : Δ.test Δ.τ (g + e) B - Δ.test Δ.τ (g + e) A - (Stage.test Δ.τ Δ.w g Z - Stage.test Δ.τ Δ.w g U) ≤
      F.cost Δ.w * Δ.A * (quotientIrregularity Δ.w g U + quotientIrregularity Δ.w g Z + 2 * u.miss Δ.w g U Z I J) + Δ.C₀ * (D 0 + D 𝐞 + ρ + 2 * η) := by
    have z := add_nonneg (add_nonneg (D0 0) (D0 𝐞)) ρ0
    rw [Setup.C₀, abs_of_nonneg Δ.bounds.nonneg]
    linarith [(abs_le.1 (Δ.test_sub u p one tame a b)).2, mul_le_mul_of_nonneg_left miss c, mul_nonneg (mul_nonneg c Δ.flawCostConstant_nonneg) z,
      mul_le_mul_of_nonneg_left (add_le_add k₁ k₂) (mul_nonneg c Δ.flawCostConstant_nonneg)]
  have i₀ := k.index fine a' l l₄ ((map_one I).trans_le l₁) ((map_one J).trans_le l₃)
  have i₁ := k.index_span (t := 𝐞) fine a' op (by simp) l l₄ ((map_one I).trans_le l₁) ((map_one J).trans_le l₃)
  simp only [D, Family.defect, map_one, comap_one, add_zero, h.span_zero fine, k.span_zero fine, a.span_zero fine, b.span_zero fine] at key i₀ i₁
  rw [Family.span_sup] at onto
  have z := Δ.C₀_pos.le
  have low := (slopes _ (k.inf a) (le_inf l l₁) inf_le_left).trans (add_le_add (mul_le_mul_of_nonneg_left
    (excess_mono₂ ((𝒟.span_mono 𝐞).map_inf_le J A) le_rfl _) (by positivity)) le_rfl)
  rw [a.saturatedValue_sub fine l₄] at main
  rw [rank, rank, Setup.C₁]
  linarith only [main, key, congrArg (Δ.C₀ * ·) i₀, congrArg ((8 * d + 9) * Δ.C₀ * ·) i₁, mul_le_mul_of_nonneg_left low z,
    mul_le_mul_of_nonneg_left onto (a := (8 * d + 10) * Δ.C₀) (by positivity)]

end Deform

end FormsAsCovers.Summit.Products.Lat
