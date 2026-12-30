import Gln.GaussianModel.FormsAsCovers.MainTheorem.Transport.DeepSheafBounds
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Transport.StabilityConditions.CutErrorBounds

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace FormsAsCovers.Summit.Transport
open CategoryTheory Limits RamanujanBound RamanujanBound.Axes Real Filter FormsAsCovers.Rate.Fast ZeroObject
open RamanujanBound.Descent (cone ext_cone)
open Grand.Limit (Divisors)
open FormsAsCovers.Shear (tw sec twAdd twZero)
open Grand.GradedComplexes (Kills kills_id)

section
variable {G B S : Type} [AddCommGroup G] [DecidableEq G] [Ring B] [SetLike S B] [AddSubgroupClass S B] {𝒜 : G → S} [GradedRing 𝒜] {r : ℕ}
  {𝔸 : Axes 𝒜 r} {R : Type} [Ring R] [BigLength R] {σ : Stability (𝔸.Mod R)}

theorem sec_cokernel (y : Axes.Form 𝒜) {E : 𝔸.Mod R} (l : σ.Lowers σ.toSlicing (tw 𝔸 R y.g).obj (π / 12)) (b : σ.below (π / 6) E) :
    sec y.cen y.g (σ.hi (-(π / 2)) (cone (sec y.cen y.g E))) = 0 := by
  have t := RamanujanBound.Descent.tri_cone (sec y.cen y.g E)
  refine ObjectProperty.hom_ext _ (kills_id.1 (Kills.of_comp' (u := 𝟙 _) (σ.isTri ..) l (σ.below_lo ..) (σ.above_hi (-(π / 2)) _) (.right ?_ _)))
  refine Kills.of_comp' t l b (σ.above_hi (-(π / 2)) _) (.right ?_ _)
  have k : Kills y (𝟙 _ ≫ (RamanujanBound.Descent.toCone (sec y.cen y.g E)).hom) := by
    have e := RamanujanBound.Descent.map_times y.cen y.g y.g E.obj
    rw [RamanujanBound.Descent.swap, Iso.self_symm_id, Iso.refl_hom, Category.comp_id] at e
    rw [Category.id_comp, Kills, Large.comp_times]
    exact (e.symm =≫ _).trans ((t.map (isFin _).ι).map (𝔸.twist R y.g)).zero
  simpa using k

end

variable {P : Type} [Divisors P] {d : ℕ} {X : Summit.Model P d} {Y : X.Over} {H : (convex P).Convex} {ι : Type} [Fintype ι] {t : Test H} {D : Set (P → ℝ)}
  {h Z : Deg H} {b θ : ι → ℝ} {a a' c K δ : ℝ} {E : Y.Cx H}

theorem Splits.le_along (k : Splits D h K c E) (w : Weighs b θ (1 / 2)) (a0 : 0 ≤ a) (a1 : 0 ≤ a') (c0 : 0 ≤ c) (m : δ ∈ Set.Ioc 0 1) (pos : 0 ≤ Z.1)
    (dom : Dom (Y.all.rich H) (δ • h) Z) (l : Bounded X t D (K • h) fun _ E => a * size h E + a' * along h Z E + gauges h b θ E) :
    |value t E| ≤ c * a * size h E + 2 * c * gauges h b (2 * θ ·) E + a' * (c * (along h Z E + δ * size h E)) := by
  obtain ⟨n, Y', F, x, fine, chi, big, thin, cone⟩ := k
  grw [le_of_sum chi big thin w a0 c0 (e := fun j => a' * along h Z (F j)) fun j => (l (fine j)).trans_eq (add_right_comm ..), ← cone δ m Z pos dom]
  simp only [Finset.mul_sum, mul_left_comm a', le_rfl]

set_option maxHeartbeats 1600000 in
theorem hasClears (frames : HasFrames d K c) (K1 : 1 ≤ K) : HasClears d K (2 * c ^ 3) := by
  intro ε ε0
  have c1 := frames.1
  have s0 := Frame.slope_pos d; have := cost_twist_constant_pos d 1
  have three := pi_gt_three
  obtain ⟨J, J0, hJ⟩ := ((eventually_gt_atTop 0).and ((tendsto_natCast_atTop_atTop.atTop_mul_const ε0).eventually_ge_atTop (12 * cost d 1 * c ^ 3))).exists
  have J1 : (1 : ℝ) ≤ J := mod_cast J0
  obtain ⟨δ, δ0, δ1, δ2⟩ : ∃ δ > 0, J * (c * δ) ≤ 1 / 10 ∧ (4 * cost d 1 * c ^ 5 * Frame.slope d + 2 * c ^ 3) * δ ≤ ε / 2 :=
    ⟨min (10 * J * c)⁻¹ (ε / 2 / (4 * cost d 1 * c ^ 5 * Frame.slope d + 2 * c ^ 3)), by positivity, by grw [min_le_left]; field_simp; rfl, by grw [min_le_right]; field_simp; rfl⟩
  have κ0 : 0 < c * δ := by positivity
  have κ1 : c * δ ≤ 1 / 10 := (le_mul_of_one_le_left κ0.le J1).trans δ1
  have slight : δ ≤ c⁻¹ := by field_simp; linarith only [κ1]
  have one := slight.trans (inv_le_one_of_one_le₀ c1)
  refine ⟨δ, δ0, (J + 1) * (145 * c ^ 2) ^ 3 * (2 * c), fun P _ X H h Z big ample pos dom t D ι _ b θ a a' a'' w a0 a1 a2 small inner outer Y N fine => ?_⟩
  obtain ⟨σ, f⟩ := frames.2 big ample Y
  replace dom : Dom (Y.all.rich H) (δ • h) Z := dom
  have small' : AreSmall Y (insert Z.1 D) (c⁻¹ • h) := Set.forall_mem_insert.2 ⟨⟨pos, Z, rfl, dom.of_le ample.nef slight⟩,
    small.more ample.nef (by simp) (by positivity) (inv_anti₀ (by positivity) (by linarith only [le_self_pow₀ c1 three_ne_zero, c1]))⟩
  have w' := w.mul (x := 1) two_pos (by norm_num)
  have iN : Light σ ⟨fun E => 2 * c * gauges h b (2 * θ ·) E, IsThick⟩ _ (2 * c * gauges h b (2 * θ ·) N) 0 N :=
    ⟨f.isSubobjectBoundedSeminormCost_gauges ample w' (by positivity), fine.thick, (one_mul _).ge⟩
  have bN := f.narrow fine.regular
  have pN : IsPart σ N N := ⟨.base, bN.mono⟩
  obtain ⟨W, hW⟩ : ∃ W, W = (145 * c ^ 2) ^ 3 * (2 * c * gauges h b (2 * θ ·) N) := ⟨_, rfl⟩
  have W0 : 0 ≤ W := hW ▸ mul_nonneg (by positivity) iN.nonneg
  have ρ := σ.proj_additive (-(π / 4))
  have N0 := size_nonneg h N
  have mN : σ.proj (-(π / 4)) N ≤ c * size h N := (Shear.proj_le_mass ..).trans (f.mass_le N)
  have all (n : ℕ) (few : n ≤ J) {I Q} (s : IsExt I N Q) (lo : σ.below (π / 12 - n * (c * δ)) I) (hi : σ.above (-(π / 2)) Q) (left : J * σ.proj (-(π / 4)) I ≤ n * (c * size h N)) :
      |value t I| ≤ 2 * c ^ 2 * (a + a'') * σ.proj (-(π / 4)) I + ε * a' * size h N + (n + 1) * W := by
    induction n using Nat.strong_induction_on generalizing I Q with | _ n ih
    have bI : σ.Between (-(π / 12)) (π / 12) I := ⟨s.above₁ bN.above.mono hi, lo.mono (sub_le_self _ (by positivity))⟩
    have pI := pN.sub s bI.below.mono hi.mono
    have iI := iN.sub s bI.below hi
    have mI := mass_le_two_mul (θ := -(π / 4)) bI.mono
    have back := f.turns δ0.le dom.neg
    have e : (tw _ _ Z).obj ((tw _ _ (-Z)).obj I) ≅ I := twAdd (neg_add_cancel Z) I ≪≫ twZero rfl I
    have zero := sec_cokernel (.of (Y.all.cen Z 1) (Tests.Filtration.of_mem Z _)) ((f.turns δ0.le dom).mono (ε' := π / 12)).above (back.below bI.below).mono
    change sec (Y.all.cen Z 1) Z (σ.hi _ (cone (sec (Y.all.cen Z 1) Z _))) = 0 at zero
    have tC := (ext_cone (sec (Y.all.cen Z 1) Z _)).iso₂ e
    have loss : along h Z I ≤ cost d 1 * size h (cone (sec (Y.all.cen Z 1) Z ((tw _ _ (-Z)).obj I))) := by
      rw [size_cone_sec, along, ← (isSize_loss ..).iso e]; exact loss_tw (A := Y.all.rich H) ample.nef (dom.of_le ample.nef one) ..
    generalize cone (sec (Y.all.cen Z 1) Z ((tw _ _ (-Z)).obj I)) = C at zero tC loss
    have cut := σ.cuts (-(π / 2)) C
    obtain ⟨I', u, v⟩ := tC.assoc' cut.isExt
    have bB := (tC.below₃ (back.below bI.below) bI.below).between_hi (-(π / 2))
    have mB := mass_le_two_mul (θ := -(π / 4)) bB.mono
    have lo' := u.below₂ (back.below bI.below) cut.below.mono
    obtain little | large := le_or_gt (J * σ.proj (-(π / 4)) (σ.hi (-(π / 2)) C)) (c * size h N)
    · have mL := mass_le_two_mul (θ := -(5 * π / 6)) ((tC.above₃ (θ := -(7 * π / 6)) (back.above bI.above) bI.above.mono).between_lo (-(π / 2))).mono
      have sI : size h I ≤ c * (2 * (c * size h N)) := by
        grw [f.le_mass I, mI, ← mN, ρ s, ← σ.proj_nonneg (θ := -(π / 4)) (E := Q) ⟨hi.mono, s.below₃ bI.below bN.below.mono⟩, add_zero]
      have speed := abs_le.1 <| Frame.abs_tw_le (A := Y.all.rich H) ample (σ.proj_additive (-(5 * π / 6))) (by positivity)
        (fun E => (abs_proj σ _ E).trans (f.mass_le E)) δ0.le one dom.neg I
      have mC : σ.mass C ≤ 6 * σ.proj (-(π / 4)) (σ.hi (-(π / 2)) C) + 2 * (c * Frame.slope d * (δ * size h I)) := by
        linarith only [σ.mass_cuts cut, mL, mB, speed, σ.proj_additive (-(5 * π / 6)) tC, σ.proj_additive (-(5 * π / 6)) cut.1,
          abs_le.1 (abs_proj σ (-(5 * π / 6)) (σ.hi (-(π / 2)) C))]
      have tiny : 12 * (cost d 1 * c ^ 2) * σ.proj (-(π / 4)) (σ.hi (-(π / 2)) C) ≤ ε * size h N := le_of_mul_le_mul_left (a := (J : ℝ))
        (by linarith only [mul_le_mul_of_nonneg_left little (by positivity : 0 ≤ cost d 1 * c ^ 2), mul_le_mul_of_nonneg_right hJ N0]) (by positivity)
      have error : c * (along h Z I + δ * size h I) ≤ ε * size h N := by
        grw [loss, f.le_mass C, mC, sI]; linarith only [tiny, mul_le_mul_of_nonneg_right δ2 N0]
      have light := (iI.mono 3).le
      grw [(f.cone (fun Z k => small' Z (.inr k)) fine pI.zero pI pI.2.above.cuts.isExt iI.thick).le_along w a0 a1 (by positivity) ⟨δ0, one⟩ pos dom inner, error,
        f.le_mass I, mI]
      have := (σ.mass_nonneg I).trans mI
      linarith only [light, hW, show 0 ≤ n * W by positivity, mul_nonneg (by positivity : 0 ≤ c ^ 2 * a'') this]
    have rest := mul_nonneg J.cast_nonneg (σ.proj_nonneg (θ := -(π / 4)) ⟨v.above₁ bI.above.mono cut.above, lo'.mono⟩)
    rw [ρ v] at left
    obtain _ | n := n
    · rw [Nat.cast_zero] at left; linarith only [left, large, rest, show 0 ≤ c * size h N by positivity]
    rw [Nat.cast_add_one (R := ℝ)] at lo left ⊢
    obtain ⟨Q', s', x⟩ := v.assoc s
    grw [additive_value t v, abs_add_le, ρ v, ih n n.lt_succ_self (by omega) s' (u.below₂ (back.below lo).mono (cut.below.mono ?_)) (x.above₂ cut.above hi)
      (by linarith only [left, large]), (f.part small' fine (pI.quot v lo'.mono cut.above.mono) zero (iI.quot v lo' cut.above).thick).le w a2 (by positivity)
        fun Y _ k => outer (k.less (by simpa [sub_smul] using (Y.all.rich H).nef.smul_mem (sub_nonneg.2 K1) (x := h) ample.nef)), f.le_mass (σ.hi ..), mB]
    · have := (σ.mass_nonneg _).trans mB
      linarith only [(iI.quot v lo' cut.above).le, hW, mul_nonneg (by positivity : 0 ≤ c ^ 2 * a) this]
    · grw [show n ≤ J by omega, δ1]; angles
  grw [all J le_rfl bN.below.cuts.isExt bN.below.mono (.zero (isZero_zero _)) (by grw [mN]), mN, hW]
  dsimp only; linarith only

end FormsAsCovers.Summit.Transport
