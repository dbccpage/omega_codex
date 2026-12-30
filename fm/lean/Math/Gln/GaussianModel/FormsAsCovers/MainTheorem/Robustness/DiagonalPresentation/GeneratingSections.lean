import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.DiagonalPresentation.DiagonalEquations
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.DiagonalPresentation.GenericBasis

noncomputable section
namespace FormsAsCovers.Summit.Robustness.Slow
open GaussianFoundations GaussianFoundations.Laurent Filter Topology Grand FormsAsCovers.Blur FormsAsCovers.Blur.ModuleRanks FormsAsCovers.Blur.Diagonal FormsAsCovers.Blur.Image Square
open QuaternionForms hiding red ulim
open Grand.Variety (ev od late norm_hom)
open GaussianFoundations.TestsBoundedBy (even odd)
open scoped ENNReal NNReal
open FormsAsCovers.Blur.True (HodgeModel HodgeSquare thetas ground IsScalar Tower termwise_const)
open scoped FormsAsCovers.Blur.True

variable {L : Lin} [World L] [Arith L] {n : ℕ} [HasField n] [NeZero n] {𝓖 : Setting L n} {𝔾 : Subgroup (GL (Fin n) 𝔸)} {V : Submodule ℚ (Grand.Test (Fin n) ℝ)}
  {stable : ∀ (g : 𝔾) (v : V), g.1 • v.1 ∈ V} {A₀ : Set (Op (Sht (matrices L) n))} {M : HodgeModel (ground 𝓖) 𝓖 𝔾 V stable A₀} {Q : HodgeSquare M}
  [NeZero (2 * frank n - 2)] {γ : ℕ → V} {mem : ∀ i, (γ i).1 ∈ thetas n}
local notation "𝕊" => Q.square mem
set_option quotPrecheck false in
local notation "𝕂" => Op (ground 𝓖).k.lin
local notation "𝔽" => Op (Sht (matrices L) n)
set_option maxHeartbeats 800000

variable {ι P P' : Type} [Fintype ι] [Fintype P] [Fintype P'] {U : Set (Label n)} {θ η ε : ℝ} {D w : ℚ}
local notation "Sec" => Graded.sec (sections M.X.Lim)
local notation "Θ'" => HodgeSquare.theta M γ

section
variable {R : Type} [OpField R] {S : Square L n} (y x : R →ₒ S.R) (poly : ∀ s, y s ∈ S.poly ∧ x s ∈ S.poly) {a q σ t τ p : R}
include poly

theorem nearly_left (h : S.Nearly U θ ε (y a - x a)) (c : Commute σ a) (near : ‖t * a * σ - q‖ ≤ η) : S.Nearly U θ (ε + η) (y q - y (t * σ) * x a) := by
  convert (h.mul_left (poly (t * σ)).1).sub (.of_norm ((y.rank_map _).trans_le near)) using 1
  rw [← c.right_comm]; simp only [map_mul, map_sub]; noncomm_ring

theorem nearly_right (h : S.Nearly U θ ε (y q - y σ * x a)) (c : Commute t a) (near : ‖t * a * τ - p‖ ≤ η) : S.Nearly U θ (ε + η) (y q * x (t * τ) - y σ * x p) := by
  convert (h.mul_right (poly (t * τ)).2).add ((Pair.Nearly.of_norm ((x.rank_map _).trans_le near)).mul_left (poly σ).1) using 1
  rw [c.eq]; simp only [map_mul, map_sub]; noncomm_ring

end

namespace Split
variable {e : V} {v : P → V} {σ u z l r : M.X.Lim} {b q : P → M.X.Lim} (h : Split M e D v σ u z b q)
include h

theorem mul {x y} (a : l ∈ Sec x) (c : r ∈ Sec y) : Split M e (x + D + y) v (l * σ * r) (od l * u) z b (od l * q · * od r) :=
  ⟨h.1, fun p => Graded.mul_mem _ (Graded.mul_mem _ (Image.move_mem odd a) (h.2 p)) (Image.move_mem odd c), fun p => by
    simpa only [mul_sub, sub_mul, map_mul od, mul_assoc, (Variety.commute_evenEmbedding_oddEmbedding _ l).left_comm] using (mul_dvd_mul_left (od l) (h.3 p)).mul_right (od r), h.4⟩

theorem inl (v' : P' → V) : Split M e D (Sum.elim v v') σ u z (Sum.elim b 0) (Sum.elim q 0) :=
  ⟨Sum.rec h.1 fun _ => zero_mem _, Sum.rec h.2 fun _ => zero_mem _, Sum.rec h.3 (by simp), by simpa using h.4⟩

theorem inr (v' : P' → V) : Split M e D (Sum.elim v' v) σ u z (Sum.elim 0 b) (Sum.elim 0 q) :=
  ⟨Sum.rec (fun _ => zero_mem _) h.1, Sum.rec (fun _ => zero_mem _) h.2, Sum.rec (by simp) h.3, by simpa using h.4⟩

end Split

theorem Shifts.rank_le {v : P → V} (B : Shifts M v ε) (pε : 0 ≤ ε) {j : Site ↪ Site} {q : P → M.X.Lim} (m : ∀ p, q p ∈ Sec D) (off : Lies (.range (j.trans even))ᶜ q) :
    ‖∑ p, q p‖ - ε ≤ ‖∑ p, ev (B.const j id p) * q p‖ := by
  let Y := M.X.geometry.toSpace
  let κ := (Module.toModuleEnd Y.Λ Y.Amb).comp (ev.comp ((moveHom j).comp (cst M).toRingHom))
  refine le_of_powers (d := 2 * frank n - 2) 0 D (((eventually_gt_atTop 0).and (eventually_gt_atTop (-D))).mono fun t ⟨p, l⟩ => ?_)
  replace p : (0 : ℝ) < t := by positivity
  replace l : (0 : ℝ) < D + t := by norm_cast; linarith
  have : Y.G (Y.im (∑ p, q p) t) ⊥ ≤ Y.G (Y.im (∑ p, ev (B.const j id p) * q p) t) ⊥ + .ofReal ε * Y.G (Y.Γ t) ⊥ := by
    have sum (f : P → M.X.Lim) : Y.im (∑ p, f p) t = (Y.Γ t).map (∑ p, DistribSMul.toLinearMap Y.Λ Y.Amb (f p)) := congrArg (Submodule.map · _) (map_sum (Module.toModuleEnd Y.Λ Y.Amb) f _)
    rw [sum, sum, Finset.sum_congr rfl (f := fun p => DistribSMul.toLinearMap Y.Λ Y.Amb (ev (B.const j id p) * q p))
      (g := fun p => DistribSMul.toLinearMap Y.Λ Y.Amb (q p) ∘ₗ κ (B.shift B.E p))
      fun p _ => LinearMap.ext fun ξ => (congrArg (· • ξ) (fresh_comm (off.apply p) _).symm).trans (mul_smul ..)]
    exact B.len_le B.units Y.G κ (DistribSMul.toLinearMap Y.Λ Y.Amb <| q ·) κ (fun p c ξ => (smul_smul ..).trans ((congrArg (· • ξ) (fresh_comm (off.apply p) _)).trans (mul_smul ..)))
      (Y := Y.Γ t) (fun c ξ x => zero_add (t : ℝ) ▸ Y.smul_mem (Blur.const_mem (Layer.moveConsts even (Layer.moveConsts j ⟨_, cst_const c⟩)).2) x) (Y.finite _)
  have sub := Y.im_le (B.sum_mem j id m) t; have a := Y.finite t; have b : Y.G _ ⊥ ≠ ∞ := Y.ne_top sub
  replace := ENNReal.toReal_mono (by finiteness) this
  rw [ENNReal.toReal_add b (by finiteness), ENNReal.toReal_mul, ENNReal.toReal_ofReal pε] at this
  replace := (M.X.geometry.le_len_im (_root_.sum_mem (t := .univ) fun p _ => m p) t).trans (this.trans (add_le_add_left (M.X.geometry.len_le_rank sub (M.X.geometry.im_le_of_dvd dvd_rfl)) _))
  have pv := M.X.tower.v_pos
  simp only [show (Y.G (Y.Γ t) ⊥).toReal = _ from M.X.len_eq t, M.X.len_eq, Tower.len, Fintype.prod_unique, Function.const, max_eq_left p.le, max_eq_left l.le] at this
  exact le_of_mul_le_mul_left (by rw [add_zero, add_comm (t : ℝ)]; linarith) pv

theorem exists_bare_ratio (gen : Q.IsGenerated) (le : 𝔾 ≤ Label n) (settles : NearlyContainsFixedTheta γ) (pD : 0 ≤ D) (pw : 0 < w) (pε : 0 < ε) (pη : 0 < η) : ∀ᶠ i in late, ∀ {s} {z : ι → M.X.F} {a : ι → M.X.Lim} {g : Laurent.Sym},
    s ∈ Submodule.span (𝕂)ᵐᵒᵖ (M.X.tower.pad (fun _ => w) i ∪ {M.x (w • γ 0)}) → IsUnit s → (∀ l, z l ∈ Submodule.span (𝕂)ᵐᵒᵖ ((g • ·) '' M.X.tower.pad (fun _ => D + w) i)) →
    ∃ σ ∈ Sec (w + w), IsUnit σ ∧ Lies (even '' .range even)ᶜ σ ∧ ∃ q : ι → M.X.Lim, IsBare γ η (D + (w + w)) q ∧ ∀ l, q l ∈ Sec (D + (w + w)) ∧
      ((𝕊).Nearly U θ ε ((𝕊).fst (UltraPower.diag late (z l)) - (𝕊).fst (Diagonal.mono M (D • γ 0) * od (UltraPower.diag late s) : M.X.Lim) * (𝕊).snd (a l)) →
        (𝕊).Nearly U θ (ε + ε) ((𝕊).fst (q l) - (𝕊).fst (Diagonal.mono M (D • γ 0) * σ : M.X.Lim) * (𝕊).snd (ev (a l) : M.X.Lim))) := by
  obtain ⟨e, pe, low⟩ := exists_pos_rat_lt (show 0 < min (w / 5 : ℝ) (η / 5) by positivity)
  obtain ⟨ζ, pζ, fine⟩ := exists_between (show 0 < min (ε / 4) (η / 3) by positivity)
  rw [lt_min_iff] at low fine
  have pos := add_pos_of_nonneg_of_pos pD pw
  obtain ⟨O⟩ := nonempty_origin (M := M) le settles pos pe
  filter_upwards [exists_split M (mem 0) pos pe pζ, exists_split M (mem 0) pw pe pζ] with i ⟨σ₁, m₁, u₁, one⟩ ⟨σ₂, m₂, u₂, two⟩ s z a g ms unit mz
  obtain ⟨P₁, _, v₁, x₁, n₁, f₁, one⟩ := one g _ O.level
  obtain ⟨P₂, _, v₂, x₂, n₂, f₂, two⟩ := two 1 (O.o - D • γ 0) (by rw [map_sub, O.level, level_theta (mem 0), ← sub_smul, add_sub_cancel_left])
  replace one (l) : ∃ b q, Split M O.o (D + w + (e + e)) (Sum.elim v₁ v₂) (σ₁ * σ₂) x₁ (UltraPower.diag late (z l)) b q := by
    obtain ⟨_, _, h⟩ := one _ (Submodule.span_mono (Set.image_mono Set.subset_union_left) (mz l))
    replace h := (h.mul (Graded.one_mem _) m₂).inl v₂
    rw [zero_add, add_assoc, one_mul, map_one, one_mul] at h; exact ⟨_, _, h⟩
  obtain ⟨b', q', two⟩ : ∃ b q, Split M (O.o - D • γ 0) (w + (e + e)) (Sum.elim v₁ v₂) (σ₁ * σ₂) (od σ₁ * x₂) (UltraPower.diag late s) b q := by
    obtain ⟨_, _, h⟩ := two s (by simpa only [one_smul, Set.image_id'])
    replace h := (h.mul m₁ (Graded.one_mem _)).inr v₁
    rw [add_zero, add_left_comm, mul_one] at h; exact ⟨_, _, h⟩
  choose b q one using one
  replace two := two.move odd; replace n₂ := (norm_hom (moveHom (Layer.lift odd)) _).trans_le ((Laurent.rank_mul_le_right (od σ₁) _).trans n₂)
  generalize moveHom _ (od σ₁ * x₂) = x₂ at two n₂
  obtain ⟨B⟩ := nonempty_shifts M (v := Sum.elim v₁ v₂) (Sum.rec f₁ f₂) pζ
  obtain ⟨X, Y, bare⟩ := B.wings e pe ζ pζ
  obtain ⟨j, inside, off, off'⟩ := exists_fresh ((b, (moveHom odd <| b' ·), a), x₁, x₂, (moveHom (Layer.lift odd) <| q' ·))
  simp only [lies_prod] at off off'
  have rank := B.rank_le pζ.le two.2 off'.2.2.2
  have near := (two.shift off'.2.2.1 fun p => cst M (B.shift B.E p)).trans n₂
  have mid := B.sum_mem j id two.2
  have on {j : Site ↪ Site} (h : ∀ s, j s ∈ Set.range odd) (x : M.X.Lim) : Lies (even '' .range even)ᶜ (moveHom (Layer.lift j) x) := (lies_move _ (Nominal.lies x)).mono <| by
    rintro _ ⟨s, -, rfl⟩; obtain ⟨s, rfl⟩ | ⟨s, rfl⟩ := TestsBoundedBy.even_or_odd s; swap; simp; obtain ⟨_, e⟩ := h s; simp [← e]
  have lies : Lies _ (∑ p, ev (B.const j id p) * moveHom (Layer.lift odd) (q' p)) := lies_total fun p => lies_mul (lift_ev j (cst M _) ▸ on inside _) (on (⟨·, rfl⟩) _)
  dsimp only [Shifts.const, id] at rank near mid lies
  generalize ∑ p, ev (moveHom j (cst M (B.shift B.E p))) * moveHom (Layer.lift odd) (q' p) = τ at rank near mid lies
  obtain ⟨c, mc, small, uτ⟩ := exists_complete (Θ' (-(w + (e + e) : ℚ)) * τ)
  obtain ⟨J, fix, new⟩ := exists_inside (R := M.X.Lim) lies (by simp)
  have Θ {t : ℚ} (p : 0 ≤ t) : Θ' t ∈ Sec t := Layer.theta_mem mem (Rat.cast_nonneg.2 p)
  have sc := Layer.scalar_theta (M := M) (γ := γ)
  replace uτ := (sc (w + (e + e) : ℚ)).1.mul (uτ.map (moveHom J))
  rw [map_add, map_mul, move_scalar (sc _), moveHom_apply J τ, fix, mul_add, ← mul_assoc, ← AddChar.map_add_eq_mul, add_neg_cancel, AddChar.map_zero_eq_one, one_mul] at uτ
  replace small : ‖Θ' (w + (e + e) : ℚ) * moveHom J c‖ ≤ ζ + ζ := by
    grw [Laurent.rank_mul_le_right, norm_hom, small, rank_unit_mul (sc _).1]
    linarith [rank_dvd two.total, norm_sub_norm_le (ev (moveHom odd (UltraPower.diag late s)) * od (σ₁ * σ₂)) (∑ p, moveHom (Layer.lift odd) (q' p)),
      isUnit_iff_rank.1 ((((unit.map (UltraPower.diag late)).map (moveHom odd)).map ev).mul ((u₁.mul u₂).map od))]
  have rest : 0 ≤ w - 5 * e := Rat.cast_nonneg (K := ℝ) |>.1 (by push_cast; linarith)
  have sec {x q} (m : q ∈ Sec (x + (e + e))) : X.sec j * q * (Y.sec j * O.t) * Θ' (w - 5 * e : ℚ) ∈ Sec (x + w) := by
    convert Graded.mul_mem _ (Graded.mul_mem _ (Graded.mul_mem _ (X.sec_mem j) m) (Graded.mul_mem _ (Y.sec_mem j) O.mem.1)) (Θ rest) using 2; ring
  refine ⟨_, sec (add_mem mid (mul_const_mem (Θ (by positivity)) (Layer.moveConsts J ⟨c, mc⟩).2)), (((X.unit j).mul uτ).mul ((Y.unit j).mul O.mem.2.1)).mul (sc _).1,
    lies_mul (lies_mul (lies_mul (on inside _) ((lying _ _).add_mem lies (lies_mul (.of_fixed (sc _).2) (new c)))) (lies_mul (on inside _) (.of_fixed O.mem.2.2))) (.of_fixed (sc _).2), _, ?_,
    fun l => ⟨add_assoc D w w ▸ sec (B.sum_mem j id (one l).2), fun h => ?_⟩⟩
  · obtain ⟨x, a, b, σ, m, u, h⟩ := B.isBare (δ := η) j id bare O (Graded.mul_mem _ m₁ m₂) (u₁.mul u₂) n₁ one off.1.1 off'.2.1 ⟨by positivity, by push_cast; linarith⟩ (by linarith)
    refine ⟨x, a, b, σ, m, u, fun l => (h l).imp fun a => .imp_right fun h => le_of_eq_of_le (congrArg _ ?_) ((Laurent.rank_mul_le_left _ (Θ' (w - 5 * e : ℚ))).trans h)⟩
    rw [sub_mul, ← ((sc _).commute (_ * od σ)).eq, ← mul_assoc (Θ' _), ← mul_assoc (Θ' _), ← AddChar.map_add_eq_mul]; congr 4; push_cast; ring
  have key {R : Type} [OpField R] {S : Square L n} (y x : R →ₒ S.R) (poly : ∀ s, y s ∈ S.poly) {z s t σ q τ a c l r : R} (unit : IsUnit σ) (ct : IsScalar t)
      (h : S.Nearly U θ ε (y z * x 1 + y (t * s) * x (-a))) (one : ‖ev z * od σ - q‖ ≤ ζ) (two : ‖ev s * od σ - τ‖ ≤ ζ) (small : ‖c‖ ≤ ζ + ζ) (apart : r ⫫ ev a) :
      S.Nearly U θ (ε + ε) (y (l * q * r) - y (t * (l * (τ + c) * r)) * x (ev a)) := by
    have := (nearly_row (A := U) (θ := θ) (ε := ε) (η := ζ) (x := x) poly unit (a := ![z, t * s]) (q := ![q, t * τ]) (Fin.forall_fin_two.2 ⟨one, by
      simpa [ct.ev_eq, mul_sub, mul_assoc] using (Laurent.rank_mul_le_right t _).trans two⟩) ![1, -a]).2 (by rwa [Fin.sum_univ_two])
    rw [show row y x _ _ = od (y q - y (t * τ) * x (ev a)) by simp [row, Variety.map_oddEmbedding, sub_eq_add_neg]] at this
    obtain ⟨Z, i, j⟩ := apart
    convert ((((nearly_back odd this).sub (.of_norm ((rank_mul_le_mid (y t) _ (x (ev a))).trans ((y.rank_map _).trans_le small)))).mul_left (poly l)).mul_right (poly r)).mono le_rfl
      (show _ ≤ ε + ε by simp; linarith) using 1
    rw [mul_assoc l (τ + c), (ct.commute l).left_comm]
    simp only [map_mul, map_add, mul_assoc, (Apart.commute ⟨Z, y.lies_iff.2 i, x.lies_iff.2 j⟩).eq]; noncomm_ring
  have base (x : M.X.Lim) : Diagonal.mono M O.o * x = Diagonal.mono M (D • γ 0) * (Diagonal.mono M (O.o - D • γ 0) * x) := by rw [← mul_assoc, ← AddChar.map_add_eq_mul, add_sub_cancel]
  have := B.nearly (mem := mem) (A := U) (θ := θ) j gen (o := O.o) (z := ![UltraPower.diag late (z l), Diagonal.mono M (D • γ 0) * od (UltraPower.diag late s)])
    (c := ![1, -a l]) (fun _ => id) (b := ![b l, (moveHom odd <| b' ·)])
    (Fin.forall_fin_two.2 ⟨fun p => ⟨(one l).1 p, (off.1.1.apply l).apply p⟩, fun p => ⟨two.1 p, off.1.2.1.apply p⟩⟩) (Fin.forall_fin_two.2 ⟨(one l).4, (base _).trans (congrArg _ two.4)⟩)
    (lies_pi.2 (Fin.forall_fin_two.2 ⟨.of_fixed smul_one, (lying _ _).neg_mem (off.1.2.2.apply l)⟩)) pε.le (by
      have e {R R₂ : Type} [OpField R] [OpField R₂] (x : R →ₒ R₂) (a b c) : a * x 1 + b * x (-c) = a - b * x c := by simp [sub_eq_add_neg]
      rw [Fin.sum_univ_two]; exact (congrArg _ (e (R := M.X.Lim) (𝕊).snd ..)).mpr h)
  rw [Fin.sum_univ_two] at this; nth_rw 2 [base] at this
  rw [mul_assoc _ (_ * O.t), mul_assoc _ (_ * O.t)]
  exact key (R := M.X.Lim) (S := 𝕊) (𝕊).fst (𝕊).snd (Pair.fst_mem (P := (𝕊).toPair)) (u₁.mul u₂) (isScalar_mono _) this
    (((one l).shift off'.2.1 fun p => cst M (B.shift B.E p)).trans n₁) near small (((Y.apart j (off.1.2.2.apply l)).mul (.of_fixed O.mem.2.2)).mul (.of_fixed (sc _).2))

variable (Q mem U θ) in
def HasNearlyEqualRatios (η : ℝ) (D w : ℚ) (σ τ : M.X.Lim) (q p : ι → M.X.Lim) : Prop := ∀ l, q l ∈ Sec (D + w) ∧ (𝕊).Nearly U θ η
  ((𝕊).fst (q l) * (𝕊).snd (Diagonal.mono M (D • γ 0) * ev (ev τ) : M.X.Lim) - (𝕊).fst (Diagonal.mono M (D • γ 0) * σ : M.X.Lim) * (𝕊).snd (ev (ev (p l)) : M.X.Lim))

theorem eventually_congruent {a : M.X.Lim} (m : a ∈ bare M) (p : 0 < ε) : ∀ᶠ x in (𝓝 (1 : Label n)).smallSets ×ˢ 𝓝 (0 : ℝ), (𝕊).Nearly x.1 x.2 ε ((𝕊).fst a - (𝕊).snd a) := by
  obtain ⟨a, rfl⟩ := m
  obtain ⟨θ, pθ, h⟩ := Q.pair.congruence a p
  obtain ⟨U, near, h⟩ := h 1
  rw [fam_eq, fam_eq, show Variety.emb 𝔽 M.X.F (Diagonal.translate 1 a) = _ from (M.hom_emb 1 a).symm.trans (M.acts.one _)] at h
  exact ((eventually_smallSets_subset.2 near).prod_mk (eventually_le_nhds pθ)).mono fun x l => (h.subset l.1).mono l.2 le_rfl

variable (Q mem) in
theorem exists_letters (gen : Q.IsGenerated) (le : 𝔾 ≤ Label n) (settles : NearlyContainsFixedTheta γ) {T : P → ℚ} (pT : ∀ k, 0 ≤ T k) {u : ι → V} (mu : ∀ l, (u l).1 ∈ thetas n) (pw : 0 < w) (pε : 0 < ε) :
    ∃ σ ∈ Sec (w + w), IsUnit σ ∧ ∃ τ : P → ι → M.X.Lim, (∀ k l, τ k l ∈ Sec (w + w) ∧ 1 - ε ≤ ‖τ k l‖) ∧ ∀ᶠ x in (𝓝 (1 : Label n)).smallSets ×ˢ 𝓝 (0 : ℝ), ∀ k,
      letI p (l) := Diagonal.mono M (T k • u l) * τ k l
      (∃ q, HasNearlyEqualRatios Q mem x.1 x.2 (5 * ε) (T k) (w + w) (od σ) (od σ) q p) ∧ ∀ η > 0, ∃ s ∈ Sec (w + w), IsUnit s ∧ Lies (even '' .range even)ᶜ s ∧
        ∃ q, IsBare γ η (T k + (w + w)) q ∧ HasNearlyEqualRatios Q mem x.1 x.2 (5 * ε) (T k) (w + w) s (od σ) q p := by
  obtain ⟨f, unit, tame⟩ := exists_tame M (ψ := fun x : P × ι => T x.1 • u x.2 - T x.1 • γ 0) (by simp [level_theta, mu, mem])
  obtain ⟨δ, pδ, common⟩ := Tower.exists_common (X := M.X.tower) (w := fun _ => w) (c := M.x (w • γ 0)) (M.scalars pw.le ▸ ⟨_, ⟨_, mem 0, rfl⟩, rfl⟩) (fun _ => pw) pε
  have terms (k) := Tower.terms_range fun l => Tower.terms_of_mem (X := M.X.tower) (a := fun _ => T k) (z := fun i => M.x (T k • γ 0) * ev (Variety.emb 𝔽 M.X.F (f (k, l) i))) <| by
    have := Image.move_mem even (Sections.mul_mem (Layer.mono_sec (M := M) (pT k) (mu l)) (unit (k, l)).2)
    rw [add_zero] at this
    refine Set.mem_of_eq_of_mem (.symm ((congrArg ev (map_mul (UltraPower.mk late) ..).symm).trans ((Variety.ev_mk _).trans (congrArg _ (funext fun i => ?_))))) this
    simp only [Pi.mul_apply, ← mul_assoc]; erw [← M.x.map_add_eq_mul]; rw [neg_sub, add_sub_cancel, map_mul, (M.scalar _).ev_eq]
  obtain ⟨i, ⟨σ, mσ, uσ, tame⟩, terms⟩ := ((tame _ (add_pos pw pw) ε pε).and (eventually_all.2 fun k => terms k (t := fun _ => w) (fun _ => pw) pδ)).exists
  choose τ mτ near using tame
  let a (x) : M.X.Lim := UltraPower.diag late (Variety.emb 𝔽 M.X.F (f x i))
  refine ⟨σ, mσ, uσ, (τ ⟨·, ·⟩), fun k l => ⟨mτ _, ?_⟩, ?_⟩
  · grw [← near (k, l), ← norm_sub_norm_le, isUnit_iff_rank.1 ((((isScalar_mono _).1.mul ((((unit _).1 i).map _).map _)).map ev).mul (uσ.map od)), sub_sub_cancel]
  replace near (k l) : ‖Diagonal.mono M (T k • γ 0) * ev (a (k, l)) * od σ - Diagonal.mono M (T k • u l) * τ (k, l)‖ ≤ ε := by
    simpa only [mul_sub, map_mul ev, (isScalar_mono _).ev_eq, ← mul_assoc, ← AddChar.map_add_eq_mul, neg_sub, add_sub_cancel] using
      (Laurent.rank_mul_le_right (Diagonal.mono M (T k • u l)) _).trans (near (k, l))
  have poly (s : M.X.Lim) := And.intro (Pair.fst_mem (P := (𝕊).toPair) s) (Pair.snd_mem (P := (𝕊).toPair) s)
  have two (x) : ev (ev (a x)) ∈ bare M := move_bare _ (move_bare _ ⟨_, rfl⟩)
  filter_upwards [eventually_all.2 fun x => (eventually_congruent (Q := Q) (mem := mem) (two x) pε).and (eventually_congruent (Q := Q) (mem := mem) (a := ev _) (move_bare even (two x)) pε)] with x h k
  have right (l) := ((norm_hom ev _).trans (norm_hom ev _)).trans_le (near k l)
  simp only [map_sub, map_mul ev _ (od _), map_mul ev _ (ev _), (isScalar_mono _).ev_eq] at right
  refine ⟨⟨fun l => moveHom (Layer.lift even) (moveHom (Layer.lift even) (Diagonal.mono M (T k • u l) * τ (k, l))), fun l =>
    ⟨Image.move_mem _ (Image.move_mem _ ((sections _).mul_mem (Layer.mono_sec (pT k) (mu l)) (mτ _))), (nearly_right (R := M.X.Lim) (𝕊).fst (𝕊).snd poly
      (nearly_left (R := M.X.Lim) (η := ε) (𝕊).fst (𝕊).snd poly (h (k, l)).2 (Variety.commute_evenEmbedding_oddEmbedding ..).symm ?_) ((isScalar_mono _).commute _) (right l)).mono le_rfl
        (show ε + ε + ε ≤ 5 * ε by linarith)⟩⟩, fun η pη => ?_⟩
  · simpa only [map_sub, map_mul (moveHom _) _ (od _), map_mul (moveHom _) _ (ev _), lift_ev, moveHom_lift_od, move_scalar (isScalar_mono _)] using!
      ((norm_hom (moveHom (Layer.lift even)) _).trans (norm_hom (moveHom (Layer.lift even)) _)).trans_le (near k l)
  obtain ⟨m, common, terms, bare⟩ := (common.and <| (terms k).and <| exists_bare_ratio (Q := Q) (mem := mem) (ι := ι) (U := x.1) (θ := x.2) gen le settles (pT k) pw (add_pos pε pε) pη).exists
  obtain ⟨s, ms, us, g, y, small, common⟩ := common _ _ (Set.finite_range _) (M.X.tower.finite ..) terms
  choose z mz dvd using fun l => common _ ⟨l, rfl⟩
  obtain ⟨t, mt, ut, lies, q, bare, good⟩ := bare (a := fun l => ev (ev (a (k, l)))) ms us mz
  refine ⟨t, mt, ut, lies, q, bare, fun l => ⟨(good l).1, (nearly_right (R := M.X.Lim) (𝕊).fst (𝕊).snd poly ((good l).2
    (nearly_left (R := M.X.Lim) (𝕊).fst (𝕊).snd poly (h (k, l)).1 (Variety.commute_evenEmbedding_oddEmbedding ..).symm ?_)) ((isScalar_mono _).commute _) (right l)).mono le_rfl
      (show ε + ε + (ε + ε) + ε ≤ 5 * ε by linarith)⟩⟩
  simpa only [map_sub, map_mul, (M.scalar _).ev_eq, Variety.map_ev, Variety.map_oddEmbedding] using!
    (rank_dvd (R := M.X.Lim) (map_dvd (UltraPower.diag late) (dvd l))).trans (((UltraPower.diag late).rank_map _).trans_le small)

end FormsAsCovers.Summit.Robustness.Slow
