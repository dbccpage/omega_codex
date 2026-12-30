import Gln.GaussianModel.FormsAsCovers.MainTheorem.Products.LiftEstimates.SecondRoundingRegularity
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Products.Slices.Rounding.RegularRounding

set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false

noncomputable section

namespace FormsAsCovers.Summit.Products.First

open CategoryTheory GaussianFoundations.Laurent QuaternionForms Grand Grand.Limit RamanujanBound Finset Filter Topology Products.Lat Products.Lat.Stage
open Order.Ideal (principal)

variable {P ι : Type} [Divisors P] {d : ℕ} [NeZero d] {X : Summit.Model P d} {H : (convex P).Convex} {F : Frame ι X H} {E : Stage F} {g w : Point} {A B : E.Sub}
  {ν : Bool → ι → PolyFun (Deg H) →ₗ[ℝ] ℝ} {D : ι → Deg H} {γ δ : ℝ} {K : Rounding F.first} {K' : Rounding F.second} {b b' : Bounds d}

theorem apart_same (h : ∀ e, Agree (g + e) (principal A) (principal B)) : apart w g A B = 0 := sum_eq_zero fun o _ => (h o).gap

theorem irregularity_le_of_agree (h : ∀ e, Agree (g + e) (principal A) (principal B)) : quotientIrregularity w g B ≤ quotientIrregularity w g A := by
  have size (e) : A.size (g + e) = B.size (g + e) := by simpa using (h e).size
  refine add_le_add (by simp only [jump, add_assoc, size, le_rfl]) (sum_le_sum fun o _ => sum_le_sum fun j _ => (Stage.fault_le _ A ..).trans ?_)
  simp only [add_assoc, fun e => (h e).gap, mul_zero, sum_const_zero, add_zero, le_rfl]

theorem pull_one (A : E.Sub) : (Scalar.one E).endo.pull A = A := eq_of_forall_le_iff fun B => by rw [← Endo.gc_push, Scalar.push_one]

theorem defect_sup_le₂ (w g) (A B : E.Sub) : quotientIrregularity w g (A ⊔ B) ≤ quotientIrregularity w g B + quotientIrregularity w g A + quotientIrregularity w g (A ⊓ B) := by
  have x := sum_le_sum fun o (_ : o ∈ F.wideBox w) => le_add_of_le_of_nonneg (jump_sup (g + o) A B) (jump_nonneg (g + o) (A ⊓ B))
  have y := sum_le_sum fun o (_ : o ∈ F.box w) => sum_le_sum fun j (_ : j ∈ ({j | w (F.axis j).i ≠ 0} : Finset _)) => fault_sup (u := (Scalar.one E).endo) rfl (F.axis j) (w (F.axis j).i) (g + o) A B
  simp only [add_zero, Scalar.push_one, pull_one, sum_add_distrib] at x y
  unfold quotientIrregularity; linarith only [x, y]

theorem fault_exact (s : A.IsSmooth g) (x t) : fault (E.vertex x t) g A ⊤ ≤ 0 := by
  refine le_of_unit (tendsto_step ..) (.of_forall fun n => ?_)
  have deg := scalarFamily_mem_deg (E.vertex x t) n
  rw [Rough.fault_mod deg, zero_mul, show GradedSubmodules.map (GradedSubmodules.proj (A n)) ((⊤ : E.Sub) n) = ⊤ from Second.map_proj _, ← Rough.tail_zero deg, Rough.tail,
    show Rough.chains _ (⊤ : GradedSubmodules (GradedSubmodules.quot (A n))) 0 _ = ⊤ from Rough.chains_zero.trans (Submodule.pi_top _), Submodule.map_top, top_inf_eq]
  have up {b x : Deg H} (p : IsConvex (b - F.deg g n).1) (q : IsConvex x.1) (j : ℕ) : IsConvex (b + j • x - F.deg g n).1 := Rough.convex_add p (Rough.convex_nsmul q j)
  exact (Rk.real_eq_zero (Whole.exact_of_noZero deg (Δ := {b : Deg H | IsConvex (b - F.deg g n).1}) (divides_vertex (W := E) x t n).noZero
    (fun _ p j => ⟨up p (F.convex_deg ..) j, up (x := ((E.Y n).all.axes H).h) p H.2 j⟩) (fun _ p => s n p) (Rough.convex_self _)).linearMap_ker_eq.le).le

theorem smooth_rel {x : F.Axis} {K : Rounding x} (good : K.IsGood b) (s : A.IsSmooth g) (h : ∀ p ≥ g, Agree p (principal A) (principal B)) :
    ∃ Z : (K.on E).Sub, Z.IsSmooth (g + x.i.by K.ℓ) ∧ ∀ p ≥ g + x.i.by K.ℓ, Agree p (principal Z) (principal (K.rel E ⊔ B.pow _)) := by
  obtain ⟨_, -, k⟩ := good.exact
  refine (k s).imp fun Z k => ⟨k.smooth, fun p l => .trans ⟨(tendsto_nhds_unique (tendsto_excess₂ ..) (k.null (F.near_deg p) (.of_forall (F.convex_le l)))).le,
    .of_le (Order.Ideal.principal_le_iff.2 k.le)⟩ ?_⟩
  replace h := h p (le_self_add.trans l)
  rw [principal_sup, principal_sup]; exact (Agree.refl _).sup ⟨Second.sits_pow h.1 _, Second.sits_pow h.2 _⟩

theorem irregularity_both_base_nonpos (good : K.IsGood b) (good' : K'.IsGood b') (has : (K.both K' E).Has g) : quotientIrregularity w g (K.both K' E).base ≤ 0 := by
  have bot : (⊥ : E.Sub).IsSmooth 0 := fun n a p => (E.isTame.regular n).of_iso (GradedSubmodules.proj ⊥) (fun _ _ => (ConcreteCategory.isIso_iff_bijective _).2
    ⟨LinearMap.ker_eq_bot.1 (Submodule.ker_mkQ _), Submodule.mkQ_surjective _⟩) a (by rwa [F.deg_zero, sub_zero] at p)
  obtain ⟨_, s, h⟩ := smooth_rel good' bot fun _ _ => .refl _
  rw [sup_of_le_left (le_trans (b := ⊥) (fun _ _ _ m => funext (m · trivial)) bot_le)] at h
  obtain ⟨Z, s, h⟩ := smooth_rel good s h
  rw [zero_add, add_comm] at s h
  obtain ⟨e, eq⟩ := exists_add_of_le (show Dir.one.by K.ℓ + Dir.two.by K'.ℓ ≤ g from (has · |>.le))
  have tame := (Family.Def.bot has).isTame (K.isFine_both K' E)
  rw [Family.bot, Union.large_principal, frequently_pure] at tame
  refine add_nonpos (sum_nonpos fun o _ => (tame o).jump.le) (sum_nonpos fun o _ => sum_nonpos fun j _ => (Stage.fault_le _ Z ..).trans
    (add_nonpos (fault_exact (Second.smooth_add (eq ▸ Second.smooth_add s e) o) ..) (sum_nonpos fun T _ => (mul_eq_zero_of_right _ (h _ ?_).gap).le)))
  exact le_add_right (le_add_right (has · |>.le))

theorem TestIndistinguishable.mono {Z : Bool → E.Sub} (h : TestIndistinguishable ν D w g Z γ) (l : γ ≤ δ) : TestIndistinguishable ν D w g Z δ :=
  ⟨fun σ => (h.1 σ).trans l, fun _ _ b c => (h.2 b c).trans (mul_le_mul_of_nonneg_left l b.nonneg)⟩

variable (F) in
def spill (w : Point) : ℕ := 24 * F.ruleNearThresholdCost w + 4 * F.cost w + 2

theorem TestIndistinguishable.sup {U Z : Bool → E.Sub} (h : TestIndistinguishable ν D w g Z γ) (k : TestIndistinguishable ν D w g U γ) (base : quotientIrregularity w g B ≤ 0) (same : ∀ σ e, Agree (g + e) (principal (U σ)) (principal (Z σ ⊓ B))) :
    TestIndistinguishable ν D w g (Z · ⊔ B) (spill F w * γ) := by
  have meet (σ) := (irregularity_le_of_agree (same σ)).trans (k.1 σ)
  have join (σ) : quotientIrregularity w g (Z σ ⊔ B) ≤ 2 * γ := by linarith only [defect_sup_le₂ w g (Z σ) B, meet σ, h.1 σ, base]
  refine ⟨fun σ => (join σ).trans (mul_le_mul_of_nonneg_right (mod_cast le_add_self) (quotientIrregularity_nonneg.trans (meet σ))), fun τ A b c => ?_⟩
  have := b.nonneg
  have x (σ) := b.iso (Scalar.one E).endo g (Z σ) B
  simp only [add_zero, Scalar.push_one, pull_one] at x
  replace x (σ) := (x σ).trans (mul_le_mul_of_nonneg_left (add_le_add (add_le_add_three (meet σ) (h.1 σ) base) (join σ)) (by positivity))
  have y (σ) := (b.near g (U σ) (Z σ ⊓ B)).trans (mul_le_mul_of_nonneg_left (add_le_add_three (k.1 σ) (meet σ) (apart_same (same σ)).le) (by positivity))
  have u := h.2 b c; have v := k.2 b c
  simp only [Bool.forall_bool, abs_le, spill] at x y u v ⊢; push_cast
  constructor <;> linarith only [x, y, u, v]

theorem twice_sits (h : Sits g (principal A) (principal B)) (S) : Sits g (principal (twice K' S A)) (principal (twice K' S B)) := by
  rw [twice, twice, principal_sup, principal_sup]; exact (Second.sits_pow h _).sup (.of_le le_rfl)

theorem twice_inf {π} (p : IsProj π) (keeps : (proj π).push B ≤ B) {U Z : E.Sub} (h : Sits g (principal (summand π ⊓ B)) (principal Z) ∧ Sits g (principal Z) (principal (summand π)))
    (k : Agree g (principal U) (principal (summand π ⊓ B))) : Agree g (principal (twice K' (summand π) U)) (principal (twice K' (summand π) Z ⊓ twice K' ⊤ B)) := by
  rw [principal_inf]
  refine ⟨(twice_sits k.1 _).trans (((twice_sits h.1 _).inf (.of_le (Order.Ideal.principal_le_iff.2 (Order.Ideal.mem_principal.2 (sup_le_sup (Sub.pow_mono _ inf_le_right)
    (sup_mono_fun fun _ _ => (Endo.gc_push _).monotone_l (Sub.pow_mono _ le_top))))))).mono (inf_idem _).ge le_rfl), ((twice_sits h.2 _).inf (.of_le le_rfl)).trans (.trans ?_ (twice_sits k.2 _))⟩
  rw [← principal_inf]
  refine sits_row fun n v ⟨x, y⟩ => ?_
  change v ∈ (twice K' _ _ n).1 _ at x y
  rw [twice_apply] at x y ⊢
  have fix : (Rough.onRows ((π n).pow _)).app _ v = v := funext fun i =>
    let ⟨w, e⟩ := Rough.mem_image.1 (Rough.relate_le _ le_rfl _ x i trivial); show (π n).app _ _ (v i) = v i from e ▸ p n _ (F.convex_deg g n) w
  exact fix ▸ Rough.relate_proj (π := π n) (Z := (summand π ⊓ B) n) _ (fun a v m => ⟨Rough.mem_image.2 ⟨v, rfl⟩, keeps n a (((π n).map_apply (add_zero a) (B n)).ge ⟨v, m, rfl⟩)⟩) _ y

theorem swap_base : Second.swap E K.toMult K'.toMult (twice K' ⊤ (K.rel E)) = (K.both K' E).base := by
  rw [twice_top, OrderIso.map_sup, Second.swap_pow, K.inner_rel, sup_comm]
  refine congrArg (_ ⊔ ·) ?_
  rw [Rounding.pow_rel, Rounding.rel, map_finset_sup]; exact sup_congr rfl fun l _ => (Second.swap_push ..).trans (congrArg _ (OrderIso.map_top _))

theorem TestIndistinguishable.whole (base : quotientIrregularity w g (K.both K' E).base ≤ 0) {π : Bool → ∀ n, Shifted (E.M n) 0} (p : ∀ σ, IsProj (π σ)) {U Z : Bool → (K.on E).Sub}
    (h : TestIndistinguishable ν D w g (fun σ => Second.swap E _ _ (twice K' (part K (π σ)) (Z σ))) (γ / spill F w)) (k : TestIndistinguishable ν D w g (fun σ => Second.swap E _ _ (twice K' (part K (π σ)) (U σ))) (γ / spill F w))
    (inside : ∀ σ e, Sits (g + e) (principal (part K (π σ) ⊓ K.rel E)) (principal (Z σ)) ∧ Sits (g + e) (principal (Z σ)) (principal (part K (π σ))))
    (zero : ∀ σ e, Agree (g + e) (principal (U σ)) (principal (part K (π σ) ⊓ K.rel E))) : TestIndistinguishable ν D w g (fun σ => (Z σ).inner K'.toMult ⊔ (K.both K' E).base) γ := by
  have := h.sup k base fun σ e => by
    have := twice_inf (K' := K') ((p σ).pow K) ((fine K E).keeps ⟨proj (π σ), rfl⟩) (inside σ e) (zero σ e)
    rw [← swap_base, ← OrderIso.map_inf]; exact ⟨(Second.excess_principal_swap ..).trans_le this.1, (Second.excess_principal_swap ..).trans_le this.2⟩
  rw [mul_div_cancel₀ _ (by unfold spill; positivity)] at this
  refine (congrArg (TestIndistinguishable ν D w g · γ) (funext fun σ => ?_)).mp this
  rw [← swap_base, ← Second.swap_pow, ← OrderIso.map_sup, ← OrderIso.map_sup]
  exact congrArg _ ((sup_assoc ..).trans (congrArg _ (sup_of_le_right (le_sup_of_le_right (sup_mono_fun fun _ _ => (Endo.gc_push _).monotone_l (Sub.pow_mono _ le_top))))))

end FormsAsCovers.Summit.Products.First
