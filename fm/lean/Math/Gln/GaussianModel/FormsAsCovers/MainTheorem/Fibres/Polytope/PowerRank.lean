import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.HodgeBound.LocallyDivisibleEquation
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Transport.StabilityConditions.CutErrorBounds

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace FormsAsCovers.Summit.Fibres.Polytope
open CategoryTheory Limits Real RamanujanBound RamanujanBound.Axes RamanujanBound.Axes.Large RamanujanBound.Slicing Grand.GradedComplexes FormsAsCovers.Bound.Layers Finset FormsAsCovers.Language Transport Robustness.Hodge
open FormsAsCovers.Boundary.Hodge (mulBy rank_slice rankAt_left rankAt_right rankAt_ghost)
open FormsAsCovers.Shear (tw)

variable {G B S : Type} [AddCommGroup G] [DecidableEq G] [Ring B] [SetLike S B] [AddSubgroupClass S B] {𝒜 : G → S} [GradedRing 𝒜] {r : ℕ}
  {𝔸 𝔸' : Axes 𝒜 r} {R : Type} [Ring R] [BigLength R] {σ τ : Stability (𝔸.Mod R)} {a g h : G} {j s : ℤ} {θ : ℝ} {X Y Z E : 𝔸.Mod R} {y : Form 𝒜}

theorem comp_mulBy (y : Form 𝒜) (f : X ⟶ Y) : f ≫ mulBy y Y = mulBy y X ≫ (tw 𝔸 R y.g).map f := ObjectProperty.hom_ext _ (comp_times _)

theorem rank_mul {f : X ⟶ Y} {p : Y ⟶ Z} (t : IsTri f p) (y z : Form 𝒜) (F : 𝔸.Mod R ⥤ 𝔸.Mod R) [F.CommShift ℤ] [F.IsTriangulated] :
    rankAt τ θ (F.map (mulBy (y * z) Y)) ≤ rankAt τ θ (F.map (mulBy y Z)) + rankAt τ θ ((tw 𝔸 R y.g ⋙ F).map (mulBy z X)) := by
  obtain ⟨e, eq⟩ := exists_times_mul y z Y.obj
  obtain ⟨u, this⟩ : ∃ u, mulBy (y * z) Y = (mulBy y Y ≫ (tw 𝔸 R y.g).map (mulBy z Y)) ≫ u := ⟨ObjectProperty.homMk e.hom, ObjectProperty.hom_ext _ eq⟩
  rw [this, F.map_comp, F.map_comp]
  refine (rankAt_left ..).trans ((rankAt_ghost τ θ ((t.map (tw 𝔸 R y.g)).map F) ..).trans (add_le_add ?_ ?_))
  · rw [← F.map_comp, ← comp_mulBy, F.map_comp]; exact rankAt_right ..
  · rw [← F.map_comp, ← Functor.map_comp, comp_mulBy, Functor.map_comp, F.map_comp]; exact rankAt_left ..

theorem hl_eq_zero_of_isExt (t : IsExt X Y Z) (a j) (p : Y.obj.hl a j = 0) (q : X.obj.hl a (j + 1) = 0) : Z.obj.hl a j = 0 := by
  obtain ⟨u, _, t⟩ := t
  refine ((ENNReal.toReal_eq_zero_iff _).1 (le_antisymm ?_ ENNReal.toReal_nonneg)).resolve_right (Large.cohomologyLength_ne_top₂ Z.2 a j)
  rw [← show (Descent.cone u).obj.hl a j = Z.obj.hl a j from Large.cohomologyLength_congr₂ ((isFin _).ι.mapIso t.coneIso) a j, Thick.homologyLength_cone_eq_sub_hrank]
  exact (add_le_add (sub_le_self _ ENNReal.toReal_nonneg) (sub_le_self _ ENNReal.toReal_nonneg)).trans (by simp [p, q])

theorem rank_pow {ν : 𝔸.Mod R → ℝ} {K M : ℝ} {k : ℤ} (z : 0 ≤ K) (twist : ∀ X, ν ((tw 𝔸 R y.g).obj X) ≤ K * ν X) (low : σ.above (k * (π / 4)) E)
    (each : ∀ k, ∃ (I : 𝔸.Mod R) (p : _ ⟶ I) (i : _), p ≫ i = mulBy y (quarter σ k E) ∧ ν I ≤ M) (n : ℕ) (F : 𝔸.Mod R ⥤ 𝔸.Mod R) [F.CommShift ℤ] [F.IsTriangulated] {c}
    (pos : 0 ≤ c) (mass : ∀ X, τ.mass (F.obj X) ≤ c * ν X) :
    rankAt τ θ (F.map (mulBy (y ^ n) (σ.lo ((k + n : ℤ) * (π / 4)) E))) ≤ c * ((∑ i ∈ range n, K ^ i) * M) := by
  induction n generalizing F c with
  | zero =>
    rw [← Category.id_comp (F.map _)]
    exact (rankAt_comp_le ..).trans ((τ.rk_le_mass ..).trans (by rw [τ.mass_zero (F.map_isZero (isZero_lo.2 (low.mono (by simp))))]; simp))
  | succ n ih =>
    rw [show ((k + (n + 1 : ℕ) : ℤ) : ℝ) * (π / 4) = (k + n : ℤ) * (π / 4) + π / 4 by push_cast; ring, pow_succ' y]
    obtain ⟨I, p, i, e, le⟩ := each (k + n)
    obtain ⟨_, _, t⟩ := (σ.cuts_lo (le_add_of_nonneg_right (a := (k + n : ℤ) * (π / 4)) (b := π / 4) (by positivity)) E).isExt
    have one : rankAt τ θ (F.map (mulBy y (quarter σ (k + n) E))) ≤ c * M := by grw [← e, F.map_comp, rankAt_comp_le, τ.rk_le_mass, mass, le]
    have rest := ih (tw 𝔸 R y.g ⋙ F) (mul_nonneg pos z) fun X => (mass _).trans (by grw [twist, mul_assoc])
    exact (rank_mul t y (y ^ n) F).trans ((add_le_add one rest).trans_eq (by rw [geom_sum_succ]; ring))

theorem hl_eq_zero_of_isKoszul {n} {N : ℕ → 𝔸.Mod R} (k : Tests.Mods.IsKoszul g n N) (sign : s = 1 ∨ s = -1)
    (z : ∀ i < n, (N 0).obj.hl (a - (s * (i + 1)) • g) (j + s * i) = 0) : (N 0).obj.hl a j = 0 := by
  induction n generalizing N a j with
  | zero => exact Large.isZero_iff.1 (FinPart.isZero_iff.1 (k.1 0 le_rfl)) ..
  | succ n ih =>
    have twist (a j) : ((tw 𝔸 R (-g)).obj (N 0)).obj.hl a j = (N 0).obj.hl (a + -g) j := cohomologyLength_twist₂ ..
    have zero (i) (l : i < n + 1) {b c} (e : b = a - (s * (i + 1)) • g) (f : c = j + s * i) : (N 0).obj.hl b c = 0 := e ▸ f ▸ z i l
    obtain rfl | rfl := sign
    · refine hl_eq_zero_of_isExt (k.2 0).inv a j ((twist ..).trans (zero 0 n.succ_pos (by simp [sub_eq_add_neg]) (by simp))) ((Transport.Frame.homologyLength_shift ..).trans (ih k.tail fun i l => ?_))
      exact hl_eq_zero_of_isExt (k.2 0) _ _ (zero i (by omega) rfl (by ring)) ((twist ..).trans (zero (i + 1) (by omega) (by push_cast; module) (by push_cast; ring)))
    have := hl_eq_zero_of_isExt (k.2 0).rot (a + g) (j - 1) (ih k.tail fun i l => hl_eq_zero_of_isExt (k.2 0) _ _ (zero (i + 1) (by omega) (by push_cast; module) (by push_cast; ring))
      ((twist ..).trans (zero i (by omega) (by module) (by ring)))) (zero 0 n.succ_pos (by simp) (by simp))
    simpa using (twist ..).symm.trans ((Transport.Frame.homologyLength_shift ..).symm.trans this)

def IsShort (E : 𝔸.Mod R) : Prop := ∀ a, ∀ j : ℤ, r < |j| → E.obj.hl a j = 0

theorem IsShort.between (z : IsShort E) (lo : ∀ X : 𝔸.Mod R, (∀ g, ∀ j > 0, X.obj.hl g j = 0) → σ.below 1 X)
    (hi : ∀ X : 𝔸.Mod R, (∀ g, ∀ j < 0, X.obj.hl g j = 0) → σ.above (-1) X) : σ.Between (-((r + 1) * π)) ((r + 1) * π) E :=
  have := two_le_pi
  ⟨((hi (E⟦(-r : ℤ)⟧) fun g j l => (Transport.Frame.homologyLength_shift ..).trans (z _ _ (by grind))).shift (θ := -((r + 1) * π)) (r : ℤ)).of_iso (shiftNegShift E _),
    ((lo (E⟦(r : ℤ)⟧) fun g j l => (Transport.Frame.homologyLength_shift ..).trans (z _ _ (by grind))).shift (θ := (r + 1) * π) (-r : ℤ)).of_iso (shiftShiftNeg E _)⟩

variable [Module ℝ G] {A : Rich 𝔸}

theorem homologyLength_eq_zero_of_regular (reg : Transport.Regular A h E) (am : IsAmple A h) (nef : g ∈ A.nef) (sign : s = 1 ∨ s = -1) (l : 0 < s * j) : E.obj.hl (s • g) j = 0 := by
  obtain ⟨K, p, dom⟩ := (tendsto_natCast_atTop_atTop.eventually ((Filter.eventually_gt_atTop 0).and (am.eventually ((r : ℝ) • g)))).exists
  have small := A.nef.smul_mem (inv_pos.2 p).le nef
  suffices ∀ n : ℕ, E.obj.hl ((s * n : ℝ) • (K : ℝ)⁻¹ • g) j = 0 by simpa [mul_smul, smul_inv_smul₀ p.ne', Int.cast_smul_eq_zsmul] using this K
  intro n
  obtain ⟨N, rfl, k⟩ := A.koszul small E
  induction n using Nat.strong_induction_on generalizing j with | _ n ih
  obtain few | many := le_or_gt n r
  · refine reg (.trans (h := (r : ℝ) • (K : ℝ)⁻¹ • g) ((dom.smul (inv_pos.2 p).le).congr (inv_smul_smul₀ p.ne' _)) (.of_abs small ?_)) j (by grind)
    obtain rfl | rfl := sign <;> simpa
  refine hl_eq_zero_of_isKoszul k sign fun i lt => .trans (congrArg ((N 0).obj.hl · _) ?_) (ih (n - (i + 1)) (by omega) (j := j + s * i) (by grind))
  rw [Nat.cast_sub (by omega)]; push_cast; module

theorem isShort_of (reg : Transport.Regular A h E) (am : IsAmple A h) : IsShort E := fun a j l => by
  obtain ⟨s, sign, far⟩ : ∃ s : ℤ, (s = 1 ∨ s = -1) ∧ r < s * j := by simpa using lt_abs.1 l
  obtain ⟨K, dom⟩ := (am.eventually (s • a)).exists
  obtain ⟨N, rfl, k⟩ := A.koszul dom.nef E
  refine hl_eq_zero_of_isKoszul (s := -s) k (by omega) fun i lt => .trans (congrArg ((N 0).obj.hl · _) ?_) (homologyLength_eq_zero_of_regular reg am (add_mem dom.1 (nsmul_mem dom.nef i)) sign (by grind))
  obtain rfl | rfl := sign <;> module

variable [NeZero r] [Algebra ℚ R]

theorem IsShort.plain [Same 𝔸 𝔸'] (z : IsShort E) (f : IsPlain 𝔸' A σ) : σ.Between (-((r + 1) * π)) ((r + 1) * π) E := by
  obtain ⟨τ, st⟩ := (Grand.GradedComplexes.exists_standard r 0).choose_spec (scale r) (Nat.le_succ _) 𝔸' f.ample.richOfAmple.regular R
  have := two_le_pi; have : (scale r).ε = 1 / 10 := rfl
  have zero {X : 𝔸.Mod R} (J : Set ℤ) (z : ∀ g, ∀ j ∈ J, X.obj.hl g j = 0) : (scale r).C * (((switch 𝔸').obj X).obj.hsum (scale r) J).toReal = 0 := by
    rw [show ((switch 𝔸').obj X).obj.hsum (scale r) J = 0 from sum_eq_zero fun _ _ => ENNReal.tsum_eq_zero.2 fun j => (Same.homologyLength_large_obj X.obj _ _).trans (z _ _ j.2)]; simp
  have null {X : 𝔸.Mod R} {θ} (a : ((scale r).lines R).above θ ((sight 𝔸').obj X)) (b : ((scale r).lines R).below θ ((sight 𝔸').obj X)) : σ.mass X = 0 :=
    ((f.mass_le_slice_mass X).trans_eq (Stability.mass_zero _ ((isZero_lo.2 a).of_iso b.loIso.symm))).antisymm (σ.mass_nonneg _)
  refine z.between (fun X z => σ.mass_hi_eq_zero.1 ?_) fun X z => σ.mass_lo_eq_zero.1 ?_
  · have b := st.turns_U.below (τ.mass_hi_eq_zero.1 (((st.mass_hi_le _).trans_eq (zero (.Ioi 0) z)).antisymm (τ.mass_nonneg _)))
    exact null (θ := 1 / 2) (f.sees.above (σ.above_hi ..)).mono (((σ.cuts 1 X).isExt.map (sight 𝔸')).below₃ (f.sees.below (σ.below_lo ..)) b.mono)
  · have b := st.turns_U.above (τ.mass_lo_eq_zero.1 (((st.mass_lo_le _).trans_eq (zero (.Iio 0) z)).antisymm (τ.mass_nonneg _)))
    exact null (θ := -(1 / 2)) (((σ.cuts (-1) X).isExt.map (sight 𝔸')).above₁ b.mono (f.sees.above (σ.above_hi ..))) (f.sees.below (σ.below_lo ..)).mono

variable (r) in
irreducible_def smallRankExponent : ℕ := factors r * (8 * (r + 1))

variable (r) in
irreducible_def smallRankCostConstant : ℝ := (∑ i ∈ range (8 * (r + 1)), cost r 1 ^ i) * ((scale r).C * (6 * (ghostCostConstant r * (factors r * (reach r + 1)))))

theorem smallRankCostConstant_nonneg : 0 ≤ smallRankCostConstant r := by have := cost_twist_constant_pos r 1; have := (scale r).one_le_C; rw [smallRankCostConstant_def]; positivity

variable (h y) in
def IsFaint (m : ℝ) (E : 𝔸.Mod R) : Prop :=
  0 ≤ m ∧ ∀ k ∈ range (factors r), ∀ n ∈ range (reach r + 1), ∑' j, hrank (E.obj.times y.cen y.g) (n • h + k • y.g) j ≤ .ofReal m

set_option maxHeartbeats 800000 in
theorem IsFaint.rank_le {m c : ℝ} (faint : IsFaint h y m E) (z : IsShort E) (am : IsAmple A h) (small : Dom A h (factors r • y.g)) (pos : 0 ≤ c)
    (mass : ∀ X, τ.mass X ≤ c * size h X) (θ) : rankAt τ θ (mulBy (y ^ smallRankExponent r) E) ≤ c * (smallRankCostConstant r * m) := by
  obtain ⟨σ, f⟩ := exists_plain (𝔸' := am.axes) R am
  have := two_le_pi; have := (scale r).one_le_C; have := cost_twist_constant_pos r 1
  obtain ⟨M, hM⟩ : ∃ M, M = (scale r).C * (6 * (ghostCostConstant r * (factors r * (reach r + 1)))) * m := ⟨_, rfl⟩
  have low : σ.Lowers σ.toSlicing (tw 𝔸 R (y ^ factors r).g).obj (π / 8) := ((f.turns small).mono (by linarith)).above
  have each (k : ℤ) : ∃ (I : 𝔸.Mod R) (p : _ ⟶ I) (i : _), p ≫ i = mulBy (y ^ factors r) (quarter σ k E) ∧ size h I ≤ M := by
    have b := σ.between_slice (k * (π / 4)) (k * (π / 4) + π / 4) E
    obtain ⟨I, -, p, -, i, e, -, -, -, -, le⟩ := Robustness.Hodge.exists_image f.sees (mulBy (y ^ factors r) (quarter σ k E)) b (low b.1)
    have ranks := sum_ranks_le_of (m := ⟨m, faint.1⟩) am.axes {k} E faint.2
    rw [sum_singleton] at ranks
    refine ⟨I, p, i, e, (f.le_mass I).trans ?_⟩
    grw [f.mass_le_slice_mass, le, rank_slice f.sees low (y := mulBy (y ^ factors r)) (comp_mulBy _), ranks, hM]
    simp only [sum_const, card_range, nsmul_eq_mul, mul_assoc, Nat.cast_succ]; rfl
  have key := rank_pow (τ := τ) (θ := θ) (k := -(4 * (r + 1))) (cost_twist_constant_pos r 1).le (size_tw am.nef (K := 1) (a := (y ^ factors r).g) (small.congr (by module) rfl))
    (z.plain f).1.mono each (8 * (r + 1)) (𝟭 _) pos mass
  have e := ((z.plain f).2.mono (θ := (-(4 * (r + 1)) + (8 * (r + 1) : ℕ) : ℤ) * (π / 4))).loIso
  rw [smallRankExponent_def, pow_mul, smallRankCostConstant_def, mul_assoc _ _ m, ← hM, ← e.inv_hom_id_assoc (mulBy ..), comp_mulBy]
  exact (rankAt_right ..).trans ((rankAt_left ..).trans key)

end FormsAsCovers.Summit.Fibres.Polytope
