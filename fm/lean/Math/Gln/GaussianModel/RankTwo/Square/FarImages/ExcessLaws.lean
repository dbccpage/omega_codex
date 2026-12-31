import Gln.GaussianModel.RankTwo.Square.Defs
import Gln.GaussianModel.RankTwo.Square.FarImages.ReducedExcess

noncomputable section
namespace RankTwoForms.Square
open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Integers GaussianFoundations.Places GaussianFoundations.Graphs GaussianFoundations.Crossings Far Lin.Sub Filter Topology MeasureTheory Set Real

variable {L : Lin} [World L] [Sheaves L] [Places L] {ι κ : Type} [Finite ι] [Finite κ] {Θ : Integers.Theta L} (Q : Square Θ) [Q.Crossings]
  (x : PrimePlace L) (θ : ℝ) (X Y Z X' Y' : L.Sub ι) {θ' : ℝ} {S : Set Site}

def loss : ℝ := exc X Y - Q.reductionRankModulo x θ X Y

theorem reductionRankModulo_eq : Q.reductionRankModulo x θ X Y = |θ * Q.unit x|⁻¹ * excessUpToDepth X Y x.2 (θ * Q.unit x) := by
  obtain l | p := le_total (θ * Q.unit x) 0
  · simp [reductionRankModulo, excessUpToDepth_of_nonpos _ _ _ l]
  · rw [abs_of_nonneg p, reductionRankModulo, inv_mul_eq_div]

theorem excTo_eq_reductionRankModulo : excessUpToDepth X Y x.2 (θ * Q.unit x) = θ * Q.unit x * Q.reductionRankModulo x θ X Y := by
  obtain e | n := eq_or_ne (θ * Q.unit x) 0
  exacts [by simp [e], (mul_div_cancel₀ _ n).symm]

@[simp] theorem reductionRankModulo_nonneg : 0 ≤ Q.reductionRankModulo x θ X Y := by rw [reductionRankModulo_eq]; exact mul_nonneg (by positivity) (by simp)

theorem reductionRankModulo_le_excess : Q.reductionRankModulo x θ X Y ≤ exc X Y := by
  obtain l | p := le_or_gt (θ * Q.unit x) 0
  · simp [reductionRankModulo, excessUpToDepth_of_nonpos _ _ _ l]
  · grw [reductionRankModulo, div_le_iff₀' p, excessUpToDepth_le_mul _ _ _ p.le, excessAt_le_excess]

theorem reductionRankModulo_le_card : Q.reductionRankModulo x θ X Y ≤ Nat.card ι := by grw [reductionRankModulo_le_excess, excess_le_rk₂, rk_le_card]

variable {X Y} in
theorem reductionRankModulo_of_le (l : X ≤ Y) : Q.reductionRankModulo x θ X Y = 0 := by simp [reductionRankModulo, excTo_of_le l]

@[simp] theorem reductionRankModulo_self : Q.reductionRankModulo x θ X X = 0 := Q.reductionRankModulo_of_le x θ le_rfl
@[simp] theorem loss_nonneg : 0 ≤ Q.loss x θ X Y := sub_nonneg.2 (reductionRankModulo_le_excess ..)

theorem reductionRankModulo_triangle : Q.reductionRankModulo x θ X Z ≤ Q.reductionRankModulo x θ X Y + Q.reductionRankModulo x θ Y Z := by
  simp only [reductionRankModulo_eq, ← mul_add]; exact mul_le_mul_of_nonneg_left (excTo_triangle ..) (by positivity)

theorem reductionRankModulo_four (N K : L.Sub ι) : Q.reductionRankModulo x θ X Y + Q.reductionRankModulo x θ N K ≤ Q.reductionRankModulo x θ X K + Q.reductionRankModulo x θ N X + Q.reductionRankModulo x θ N Y + Q.reductionRankModulo x θ K Y := by
  simp only [reductionRankModulo_eq, ← mul_add]; exact mul_le_mul_of_nonneg_left (excTo_four ..) (by positivity)

theorem reductionRankModulo_le_add : Q.reductionRankModulo x θ X Y ≤ Q.reductionRankModulo x θ X' Y' + (exc X X' + exc Y' Y) := by
  linarith [Q.reductionRankModulo_triangle x θ X X' Y, Q.reductionRankModulo_triangle x θ X' Y' Y, Q.reductionRankModulo_le_excess x θ X X', Q.reductionRankModulo_le_excess x θ Y' Y]

theorem abs_reductionRankModulo_sub_le : |Q.reductionRankModulo x θ X Y - Q.reductionRankModulo x θ X' Y'| ≤ dist X X' + dist Y Y' := by
  simp only [abs_le, dist_eq_excess_add_excess]
  constructor <;> linarith [Q.reductionRankModulo_le_add x θ X Y X' Y', Q.reductionRankModulo_le_add x θ X' Y' X Y, exc_nonneg X X', exc_nonneg X' X, exc_nonneg Y Y', exc_nonneg Y' Y]

variable {X Y X' Y'} in
@[gcongr] theorem reductionRankModulo_mono (l : X ≤ X') (k : Y' ≤ Y) : Q.reductionRankModulo x θ X Y ≤ Q.reductionRankModulo x θ X' Y' := by
  simpa [excess_eq_zero₂.2 l, excess_eq_zero₂.2 k] using Q.reductionRankModulo_le_add x θ X Y X' Y'

@[fun_prop] theorem continuous_reductionRankModulo {T : Type*} [TopologicalSpace T] {X Y : T → L.Sub ι} (h : Continuous X) (k : Continuous Y) :
    Continuous fun t => Q.reductionRankModulo x θ (X t) (Y t) := by unfold reductionRankModulo; fun_prop

theorem reductionRankModulo_sup_le : Q.reductionRankModulo x θ (X ⊔ Y) Z ≤ Q.reductionRankModulo x θ X Z + Q.reductionRankModulo x θ Y Z + Q.loss x θ X Y := by
  have := Q.reductionRankModulo_four x θ (X ⊔ Y) Z X Y
  grw [Q.reductionRankModulo_of_le x θ (le_sup_left (a := X) (b := Y)), Q.reductionRankModulo_le_excess x θ (X ⊔ Y) Y] at this
  simp only [loss, exc, sup_right_idem] at *; linarith

theorem reductionRankModulo_inf_le : Q.reductionRankModulo x θ X (Y ⊓ Z) ≤ Q.reductionRankModulo x θ X Y + Q.reductionRankModulo x θ X Z + Q.loss x θ Y Z := by
  have := Q.reductionRankModulo_four x θ Y Z X (Y ⊓ Z)
  grw [Q.reductionRankModulo_of_le x θ (inf_le_right (a := Y) (b := Z)), Q.reductionRankModulo_le_excess x θ Y (Y ⊓ Z)] at this
  simp only [loss, excess_eq_rank_sub_rank_inf₂, inf_left_idem] at *; linarith

theorem reductionRankModulo_map_le (f : Mat ι κ) : Q.reductionRankModulo x θ (X.map f) (Y.map f) ≤ Q.reductionRankModulo x θ X Y + Q.loss x θ X (ker f) := by
  obtain l | p := le_or_gt (θ * Q.unit x) 0
  · simp [reductionRankModulo, excessUpToDepth_of_nonpos _ _ _ l]
  have := excTo_map_add x.2 f X Y p.le
  simp only [excTo_eq_reductionRankModulo, ← mul_add, mul_le_mul_iff_right₀ p] at this
  rw [loss, excess_eq_rank_sub_rank_inf₂]; linarith [rk_exact f X]

@[simp] theorem reductionRankModulo_reindex (e : ι ≃ κ) : Q.reductionRankModulo x θ (X.reindex e) (Y.reindex e) = Q.reductionRankModulo x θ X Y := by
  refine isClosed_induction_of_bdl X (isClosed_eq (by unfold reindex; fun_prop) (by fun_prop)) fun X a => ?_
  refine isClosed_induction_of_bdl Y (isClosed_eq (by unfold reindex; fun_prop) (by fun_prop)) fun Y b => ?_
  simp only [reductionRankModulo, excTo_eq_ex, Bdl.reindex, Sheaf.sheaf_reindex, a, b, ex, ← reindex_sup, lenTo_reindex]

@[simp] theorem reductionRankModulo_perm (g) : Q.reductionRankModulo x θ (perm g X) (perm g Y) = Q.reductionRankModulo x θ X Y := by simp only [reductionRankModulo, excessUpToDepth, excAt_move]

@[simp] theorem reductionRankModulo_prod (X' Y' : L.Sub κ) : Q.reductionRankModulo x θ (X.prod X') (Y.prod Y') = Q.reductionRankModulo x θ X Y + Q.reductionRankModulo x θ X' Y' := by
  simp only [reductionRankModulo, excTo_prod, add_div]

@[simp] theorem reductionRankModulo_pow (X Y : L.Sub Unit) : Q.reductionRankModulo x θ (X.pow ι) (Y.pow ι) = Nat.card ι * Q.reductionRankModulo x θ X Y := by
  simp only [reductionRankModulo, excTo_pow, mul_div_assoc]

section
variable {X Y} {E E' : L.Sub Unit} (a : On Sᶜ X) (b : On Sᶜ Y) (o : On S E)
include a b o

theorem reductionRankModulo_layer (o' : On S E') (l : E' ≤ E) :
    Q.reductionRankModulo x θ (E'.pow ι ⊔ X ⊓ E.pow ι) (E'.pow ι ⊔ Y ⊓ E.pow ι) = (rk E - rk E') * Q.reductionRankModulo x θ X Y := by
  rw [reductionRankModulo, excTo_layer _ a b (by simpa) (by simpa) l, reductionRankModulo, mul_div_assoc]

theorem reductionRankModulo_sup_pow : Q.reductionRankModulo x θ (X ⊔ E.pow ι) (Y ⊔ E.pow ι) = (1 - rk E) * Q.reductionRankModulo x θ X Y := by
  simpa [sup_comm] using Q.reductionRankModulo_layer x θ a b (On S).top o le_top

theorem reductionRankModulo_inf_pow : Q.reductionRankModulo x θ (X ⊓ E.pow ι) (Y ⊓ E.pow ι) = rk E * Q.reductionRankModulo x θ X Y := by
  simpa [rk_bot] using Q.reductionRankModulo_layer x θ a b o (On S).bot bot_le

end

variable {x θ}

theorem reductionRankModulo_eq_integral (u : 0 < Q.unit x) (p : 0 < θ) : Q.reductionRankModulo x θ X Y = ∫ t in 0..1, excessAtDepth X Y x.2 (θ * Q.unit x * t) := by
  rw [intervalIntegral.integral_comp_mul_left _ (by positivity), mul_zero, mul_one, intervalIntegral.integral_of_le (by positivity)]
  exact div_eq_inv_mul ..

theorem reductionRankModulo_swap (u : 0 < Q.unit x) (p : 0 < θ) : Q.reductionRankModulo x θ Y X = Q.reductionRankModulo x θ X Y + rk Y - rk X := by
  simp only [reductionRankModulo, excessUpToDepth, excessAtDepth_swap X Y, add_sub_assoc]
  rw [integral_add (integrableOn_excessAtDepth ..) (integrable_const _)]; simp [(mul_pos p u).le]; field_simp

theorem reductionRankModulo_of_ge (u : 0 < Q.unit x) (p : 0 < θ) (l : Y ≤ X) : Q.reductionRankModulo x θ X Y = rk X - rk Y := by
  rw [Q.reductionRankModulo_swap _ _ u p, Q.reductionRankModulo_of_le _ _ l, zero_add]

theorem excess_val_le_reductionRankModulo (u : 0 < Q.unit x) (p : 0 < θ) : exc (val x.2 X) (val x.2 Y) ≤ Q.reductionRankModulo x θ X Y := by
  rw [reductionRankModulo, le_div_iff₀' (by positivity)]
  exact le_trans (by simp [(mul_pos p u).le]) (setIntegral_mono (integrable_const _) (integrableOn_excessAtDepth ..) (excess_val_le_excessAt X Y x.2))

theorem reductionRankModulo_mono_depth (l : θ ≤ θ') : Q.reductionRankModulo x θ X Y ≤ Q.reductionRankModulo x θ' X Y := by
  have u : 0 ≤ Q.unit x := Crossings.unit_nonneg x
  obtain n | p := le_or_gt (θ * Q.unit x) 0
  · rw [reductionRankModulo, excessUpToDepth_of_nonpos _ _ _ n]; simp
  have k := mul_le_mul_of_nonneg_right l u
  have := intervalIntegral.integral_mono_on (μ := volume) k intervalIntegrable_const (monotone_excAt X Y x.2).intervalIntegrable
    fun _ m => monotone_excAt X Y x.2 m.1
  rw [← excTo_sub _ _ _ p.le k, intervalIntegral.integral_const, smul_eq_mul] at this
  rw [reductionRankModulo, reductionRankModulo, div_le_div_iff₀ p (p.trans_le k)]; nlinarith [excessUpToDepth_le_mul X Y x.2 p.le]

theorem loss_anti (l : θ ≤ θ') : Q.loss x θ' X Y ≤ Q.loss x θ X Y := sub_le_sub_left (Q.reductionRankModulo_mono_depth X Y l) _

theorem mul_loss_mono (p : 0 ≤ θ) (l : θ ≤ θ') : θ * Q.loss x θ X Y ≤ θ' * Q.loss x θ' X Y := by
  obtain e | u := (show 0 ≤ Q.unit x from Crossings.unit_nonneg x).eq_or_lt
  · simp [loss, reductionRankModulo, ← e, mul_le_mul_of_nonneg_right l]
  have k := mul_le_mul_of_nonneg_right l u.le
  have := intervalIntegral.integral_mono_on (μ := volume) k (monotone_excAt X Y x.2).intervalIntegrable intervalIntegrable_const
    fun _ _ => excessAt_le_excess ..
  rw [← excTo_sub _ _ _ (by positivity) k, intervalIntegral.integral_const, smul_eq_mul, excTo_eq_reductionRankModulo, excTo_eq_reductionRankModulo] at this
  apply le_of_mul_le_mul_left _ u; unfold loss; linarith

theorem reductionRankModulo_le_add_depth (p : 0 ≤ θ) (q : 0 < θ') : Q.reductionRankModulo x θ' X Y ≤ Q.reductionRankModulo x θ X Y + |θ' - θ| / θ' * exc X Y := by
  obtain l | l := le_total θ' θ
  · exact le_add_of_le_of_nonneg (Q.reductionRankModulo_mono_depth X Y l) (mul_nonneg (by positivity) (by simp))
  have := Q.mul_loss_mono (x := x) X Y p l
  rw [abs_of_nonneg (sub_nonneg.2 l)]; unfold loss at this; field_simp; nlinarith [Q.reductionRankModulo_nonneg x θ X Y]

variable {X Y} {P P' : SubField L}

theorem hugeFor_le_large : Q.hugeFor P ≤ Q.large := inf_le_left

theorem hugeFor_anti (l : P ≤ P') : Q.hugeFor P' ≤ Q.hugeFor P :=
  inf_le_inf_left _ <| iInf₂_mono fun _ _ => iInf₂_mono fun _ _ => iInf_const_mono fun h => ⟨l h.1, l h.2.1, h.2.2⟩

theorem huge_le : Q.huge ≤ Q.hugeFor P := Q.hugeFor_anti le_top

theorem eventually_unit : ∀ᶠ x in Q.hugeFor P, 0 < Q.unit x := Q.hugeFor_le_large (mem_inf_of_right (mem_principal_self _))

theorem tendsto_log_large : Tendsto (fun x : PrimePlace L => log x.1) Q.large atTop :=
  tendsto_log_prime.comp (tendsto_comap.mono_left inf_le_left)

theorem tendsto_leg_atTop (ξ : Posn) : Tendsto (fun x : PrimePlace L => ξ + x.1.frob) (Q.hugeFor P) Posn.atTop :=
  Posn.tendsto_atTop.2 (tendsto_atTop_add_const_left _ ξ.1 (Q.tendsto_log_large.mono_left Q.hugeFor_le_large))

theorem tendsto_leg (ξ : Posn) : Tendsto (fun x : PrimePlace L => ξ + x.1.frob) (Q.hugeFor P) (cocompact Posn) :=
  (Q.tendsto_leg_atTop ξ).mono_right Posn.atTop_le_cocompact

theorem tendsto_reductionRankModulo (a : P X) (b : P Y) (p : 0 < θ) : Tendsto (Q.reductionRankModulo · θ X Y) (Q.hugeFor P) (𝓝 (exc X Y)) := by
  have e := Finite.equivFin ι
  have : Tendsto (Q.reductionRankModulo · θ (X.reindex e) (Y.reindex e)) (Q.hugeFor P) _ := tendsto_iff_comap.2 <| inf_le_of_right_le <|
    iInf₂_le_of_le _ (X.reindex e) <| iInf₂_le_of_le (Y.reindex e) θ <| iInf_le _ ⟨P.reindex a, P.reindex b, p⟩
  simpa [exc, ← reindex_sup] using this

theorem tendsto_loss (a : P X) (b : P Y) (p : 0 < θ) : Tendsto (Q.loss · θ X Y) (Q.hugeFor P) (𝓝 0) := by
  simpa [loss] using (Q.tendsto_reductionRankModulo a b p).const_sub (exc X Y)

end RankTwoForms.Square
