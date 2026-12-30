import Gln.GaussianModel.SteinbergRankThree.GaussPoints.Place.BaseChange.FunctionField
import Gln.GaussianModel.SteinbergRankThree.Separation.Contacts.RegularValues
import Gln.GaussianModel.SteinbergRankThree.Separation.Tubes.Defs

noncomputable section
namespace SteinbergRankThree.Gauss
open GaussianFoundations GaussianFoundations.Galois Lin.Sub Maass Filter Topology RankTwoForms RankTwoForms.ValuedField

variable [Datum] {Z : Flow} {K : Lin} [Tensor K] [Complete K] {W : Weil Z} {σ : Action Z K} {𝓜 : Model W σ} {x : Place W σ}
  {ι μ : Type} [Finite ι] [Finite μ] {y y' : CMPoint} {j : ℤ}

namespace Place

theorem tendsto_p : Tendsto (fun x : Place W σ => x.p) (sound W σ) atTop := tendsto_comap.mono_left inf_le_left

theorem mem_pairs {φ : Z × Addrˣ} : φ ∈ x.pairs ↔ φ ∈ W.pairs ∧ ∃ j : ℤ, φ.1 = x.θ ^ j :=
  and_congr_right' (exists_congr fun _ => eq_comm)

variable (x) in
@[simps] def frobPair : x.pairs := ⟨(x.θ, x.s.gl (firstGL x.ϖ)), x.mem, Subgroup.mem_zpowers _⟩

theorem moves (o : y.Ordinary x.𝒟.emb x.s) (j : ℤ) : W.Moves (x.frobPair ^ j).1 y y := by
  have := x.𝒟.moves o (⟨x.θ, x.θ_mem⟩ ^ j)
  rw [map_zpow] at this; convert this using 2
  simp [Weil.Local.pair, x.val_θ]

theorem red_zpow (j : ℤ) (X : K.Sub ι) : red (x.old (σ (x.θ ^ j) X)) = red (x.old X) := by
  induction j using Int.induction_on with
  | zero => simp [σ.one_apply]
  | succ j h => rw [zpow_add_one, σ.mul_apply, x.red_θ, h]
  | pred j h => rw [← x.red_θ, ← σ.mul_apply, ← zpow_add_one, sub_add_cancel, h]

end Place

namespace Setting
variable (𝓢 : Setting 𝓜 x)

theorem ρ_eq (g : Gt) (X : 𝓢.F.Sub ι) : 𝓢.ρ.toAction g X = 𝓢.v.act g X :=
  𝓢.emb_ext _ ((𝓢.v.act g).after (.id _) fun _ _ _ => 𝓢.field_eq.ge trivial)
    (fun X => (𝓢.ρ.const g (𝓢.const_self X)).trans (𝓢.v.act_const g (𝓢.const_self X)).symm)
    (fun X => (𝓢.act_original _ X).trans ((congrArg _ (𝓜.act_translate (g := g) rfl X)).trans (𝓢.toOver.act_original g X).symm)) X

theorem toAction_baseChange_eq_baseChange_act (g : Gt) (X : 𝓜.Fn.Sub ι) : 𝓢.ρ.toAction g (𝓢.old X) = 𝓢.old (𝓜.v.act g X) := by rw [ρ_eq, Over.act_original]

theorem exists_sym (φ : x.pairs) : ∃ f : 𝓢.v.toGround.Hom 𝓢.v.toGround (scaling φ.1), f.emb = (𝓢.act φ).toPartialFieldEmb _ ∧
    ∀ T ∈ 𝓢.v.frames, ∀ ψ, 𝓢.act φ (T.K 𝓢.v.pt ψ) = (f.frame T).K 𝓢.v.pt ((scaling φ.1).app ψ) := by
  obtain ⟨j, e⟩ := (Place.mem_pairs.1 φ.2).2
  obtain ⟨f, a, b⟩ := 𝓢.ext.exists_hom_of_frames (Frame.map_injective _) 𝓢.frames_eq_image (𝓢.toHom.comp (𝓜.sym ⟨φ.1, φ.2.1⟩) le_rfl (one_mul _).symm)
    ((𝓢.act φ).toPartialFieldEmb _) (fun c => by obtain ⟨X, rfl⟩ := 𝓢.exists_const c; exact (congrArg _ (𝓢.act_const e X)).mpr (𝓢.const_self _))
    fun X c => (𝓢.act_original φ X).trans (congrArg (fun X => 𝓢.old X) (𝓜.sym_emb _ c).symm)
  refine ⟨f, a, fun _ n ψ => ?_⟩
  obtain ⟨T, m, rfl⟩ := 𝓢.frames_eq_image.le n
  rw [← Over.baseChange_K, 𝓢.act_original, 𝓜.act_K _ (𝓜.v.subset m), Over.baseChange_K]; exact congr($((b T).symm).K _ _)

def actMap (φ : x.pairs) : 𝓢.v.Map 𝓢.v (scaling φ.1) where
  emb := (𝓢.act φ).toPartialFieldEmb _
  bound_le := le_rfl
  const c := by obtain ⟨f, e, -⟩ := 𝓢.exists_sym φ; have h := f.const c; rwa [e] at h
  frame m := have ⟨f, _, k⟩ := 𝓢.exists_sym φ; ⟨_, f.mem m, f.width_eq m, k _ m⟩

def Takes (y : CMPoint) (A : 𝓢.F.Sub ι) (Y : x.L.Sub ι) : Prop :=
  ∀ (Ω : Lin) [Tensor Ω] [Complete Ω] (e : SitedFieldEmbedding x.L Ω) (ξ : Galois.Point 𝓢.F Ω), ξ.Over 𝓢.const e →
    (∀ T ψ (g : 𝔾), 𝓜.S.Fits T ψ → ξ (𝓢.old (T.K (g • 𝓜.v.pt) ψ)) = ξ (𝓢.old (T.K (g • 𝓜.cm y) ψ))) → ξ A = e Y

variable (x) in
def _root_.SteinbergRankThree.Gauss.Place.Fixes (y : CMPoint) : Prop := ∀ φ : x.pairs, ∃ y', W.Moves φ.1 y y'

theorem _root_.SteinbergRankThree.Gauss.Place.Fixes.of_ordinary (o : y.Ordinary x.𝒟.emb x.s) : x.Fixes y := fun φ => by
  obtain ⟨j, e⟩ := (Place.mem_pairs.1 φ.2).2
  obtain ⟨⟨⟨z, h⟩, m⟩, rfl⟩ := mul_left_surjective (x.frobPair ^ j) φ
  obtain rfl : z = 1 := by simpa using e
  let g : Gt := ⟨h, Weil.one_mem_pairs.1 m.1⟩
  exact ⟨g⁻¹ • y, (Place.moves o j).mul (by simpa using W.moves_one g (g⁻¹ • y))⟩

theorem _root_.SteinbergRankThree.Gauss.Place.Fixes.moves {φ : x.pairs} (f : x.Fixes y) (m : W.Moves φ.1 y y') : x.Fixes y' := fun ψ =>
  (f (φ * ψ)).imp fun _ h => by simpa using m.inv.mul h

theorem _root_.SteinbergRankThree.Gauss.Place.Fixes.smul (f : x.Fixes y) (g : Gt) : x.Fixes (g • y) := f.moves (φ := (x.shift g)⁻¹) (W.moves_one g y).inv

def Regular (A : 𝓢.F.Sub ι) : Prop := ∀ y, x.Fixes y → ∃ Y, 𝓢.Takes y A Y

variable {𝓢} {A : 𝓢.F.Sub ι} {Y : x.L.Sub ι} {φ : x.pairs}

theorem Takes.val (h : 𝓢.Takes y A Y) : 𝓢.val y A = 𝓢.incl Y := h _ _ _ ⟨fun X => 𝓢.val_const y X⟩ fun _ _ g f => 𝓢.val_K y g f

theorem takes_K {T ψ} (w : 𝓜.S.Wide T ψ) {Y} (h : 𝓜.const Y = T.K (𝓜.cm y) ψ) (r : rk Y ≤ rk (T.K 𝓜.v.pt ψ)) :
    𝓢.Takes y (𝓢.old (T.K 𝓜.v.pt ψ)) (x.old Y) := fun Ω _ _ e ξ o k => by
  have c (X : K.Sub Unit) : ξ (𝓢.old (𝓜.const X)) = e (x.old X) := by rw [𝓢.const_compatibility, o.eq]
  refine ξ.eq_of_le ?_ (by simpa using r)
  rw [← c, h]
  refine Generation.profile_induction (p := fun ψ => ξ (𝓢.old (T.K 𝓜.v.pt ψ)) ≤ ξ (𝓢.old (T.K (𝓜.cm y) ψ))) 𝓜.v.tower.small
    (fun ψ χ a b => ?_) (fun g χ _ s l => ?_) Level.bot_fixes
  · have n (ψ) := 𝓜.const.range_apply.1 (𝓜.const_eq.le (𝓜.rational y T (𝓜.frames_eq.ge w.mem) ψ))
    choose C n using n
    rw [T.K_sup, T.K_sup, 𝓢.old.map_inf]
    refine (le_inf ((ξ.mono inf_le_left).trans a) ((ξ.mono inf_le_right).trans b)).trans_eq ?_
    rw [← n, ← n, ← 𝓜.const.map_inf, c, c, c, x.old.map_inf, e.map_inf]
  · have f : 𝓜.S.Fits (T.translate g) χ := ⟨𝓜.S.translate_mem w.mem g, s,
      (mul_le_mul_of_nonneg_left (χ.peak_translate g ▸ Divisor.peak_mono l) 𝓜.S.bound_pos.le).trans w.wide⟩
    simpa using (k _ _ 1 f).le

theorem Takes.moves (h : 𝓢.Takes y A Y) (m : W.Moves φ.1 y y') (e : φ.1.1 = x.θ ^ j) : 𝓢.Takes y' (𝓢.act φ A) (x.frob j Y) := fun Ω _ _ i ξ o k => by
  refine h Ω (i.comp (x.frob j)) (ξ.comp (𝓢.act φ).toPoint) ⟨fun X => by simp [𝓢.act_const e, o.eq]⟩ fun T ψ g f => ?_
  let π : W.pairs := ⟨φ.1, φ.2.1⟩
  have t := 𝓜.frames_eq.ge f.mem
  obtain ⟨χ, w, n⟩ : ∃ χ : Profile 𝔾, χ.peak = ψ.peak ∧ ∀ z, T.K (g • z) ψ = T.K z χ := ⟨_, ψ.peak_about g, fun z => T.K_smul g z ψ⟩
  have r : rk (T.K (𝓜.cm y) χ) = rk (T.K 𝓜.v.pt χ) := by rw [← n, ← n, 𝓜.S.rk_K f, 𝓜.S.rk_K f]
  have a := 𝓜.act_K π f.mem χ
  have b := 𝓜.act_cm π f.mem m χ
  obtain ⟨C, c⟩ := 𝓜.const.range_apply.1 (𝓜.const_eq.le (𝓜.rational y' _ ((𝓜.sym π).mem t) ((scaling π.1).app χ)))
  simp only [Galois.Point.comp_apply, SitedFieldEmbedding.toPoint_apply, 𝓢.act_original, n]
  rw [a, b, ← c, 𝓢.const_compatibility, o.eq]
  refine takes_K ((𝓜.sym π).wide le_rfl t ⟨f.mem, w ▸ f.wide⟩) c ?_ Ω i ξ o k
  rw [← 𝓜.const.rk_eq, c, ← a, ← b, (𝓜.act π).rk_eq, (𝓜.act π).rk_eq, r]

theorem Regular.act (h : 𝓢.Regular A) (φ) : 𝓢.Regular (𝓢.act φ A) := fun _ f =>
  have ⟨_, m⟩ := f φ⁻¹
  have ⟨_, t⟩ := h _ (f.moves m)
  have ⟨_, e⟩ := (Place.mem_pairs.1 φ.2).2
  ⟨_, t.moves (by simpa using m.inv) e⟩

theorem takes_const (Y : x.L.Sub ι) : 𝓢.Takes y (𝓢.const Y) Y := fun _ _ _ _ _ o _ => o.1 Y

theorem regular_const (Y : x.L.Sub ι) : 𝓢.Regular (𝓢.const Y) := fun _ _ => ⟨Y, fun _ _ _ _ _ o _ => o.1 Y⟩

theorem exists_takes_baseChange {X} (r : X ∈ 𝓜.v.regular) (y) : ∃ Y, 𝓢.Takes y (𝓢.old X) (x.old Y) := by
  obtain c | ⟨T, m, g, ψ, f, rfl⟩ := r
  · obtain ⟨Y, rfl⟩ := 𝓜.const.range_apply.1 (𝓜.const_eq.le c)
    exact ⟨Y, 𝓢.const_compatibility Y ▸ takes_const _⟩
  obtain ⟨Y, c⟩ := 𝓜.const.range_apply.1 (𝓜.const_eq.le ((𝓜.rational y).smul g T m ψ))
  exact ⟨Y, fun _ _ _ _ _ o k => by rw [k T ψ g f, ← c, 𝓢.const_compatibility, o.eq]⟩

theorem regular_baseChange {X} (r : X ∈ 𝓜.v.regular) : 𝓢.Regular (𝓢.old X) := fun y _ => (exists_takes_baseChange r y).elim fun _ h => ⟨_, h⟩

theorem Regular.type_moves {A : 𝓢.F.Sub Unit} (r : 𝓢.Regular A) (f : x.Fixes y) (m : W.Moves φ.1 y y') (e : φ.1.1 = x.θ ^ j) (Y) :
    (𝓢.cm y').type (𝓢.act φ A, red (𝓢.incl (x.frob j Y))) = (𝓢.cm y).type (A, red (𝓢.incl Y)) := by
  obtain ⟨X, t⟩ := r y f
  simp only [Fibre.Rat.type, cm_apply, t.val, (t.moves m e).val, ← 𝓢.scales.res_red, ← (x.frob_scales j).res_red]
  exact (𝓢.scales.res.excess_hom_eq ..).trans (((x.frob_scales j).res.excess_hom_eq ..).trans (𝓢.scales.res.excess_hom_eq ..).symm)

theorem Regular.cm_smul (r : 𝓢.Regular A) (f : x.Fixes y) (g : Gt) : (𝓢.cm (g • y)).x A = (𝓢.cm y).x (𝓢.ρ.toAction g A) := by
  obtain ⟨X, t⟩ := r _ (f.smul g)
  have h := (t.moves (φ := x.shift g) (W.moves_one g y) (zpow_zero _).symm).val
  rw [x.frob_zero, ← t.val] at h; exact congrArg (fun X => red X) h.symm

theorem cm_moves {X} (r : X ∈ 𝓜.v.regular) (m : W.Moves φ.1 y y') : (𝓢.cm y').x (𝓢.act φ (𝓢.old X)) = (𝓢.cm y).x (𝓢.old X) := by
  obtain ⟨Y, t⟩ := exists_takes_baseChange (𝓢 := 𝓢) r y
  obtain ⟨j, e⟩ := (Place.mem_pairs.1 φ.2).2
  simp only [cm_apply, t.val, (t.moves m e).val, x.frob_compat_base, ← 𝓢.scales.res_red, Place.red_zpow]

theorem exists_finite (A : 𝓢.F.Sub Unit) {ε : ℝ} (p : 0 < ε) : ∃ B, dist A B < ε ∧ ∀ N, 𝓢.V.const N → 0 < exc N B → 𝓢.V.Finite (sys N B) :=
  (𝓢.v.tower.exists_finite (𝓢.field_eq.ge trivial) p).imp fun _ => And.right

end Setting

theorem eventually_sound (𝓜 : Model W σ) (t) : ∀ᶠ x in sound W σ, ∀ (𝓢 : Setting 𝓜 x) (Ω : Lin) [Tensor Ω] [ValuedField Ω] (e : SitedFieldEmbedding 𝓢.B.κ Ω)
    (ξ ξ' : Galois.Point 𝓢.F Ω), (∀ X Y : 𝓢.B.κ.Sub Unit, red (e (X ⊔ Y)) = red (e X) ⊔ red (e Y)) →
      (∀ X : 𝓢.F.Sub Unit, 𝓢.V.const X → ξ X = e (𝓢.B.c X)) → (∀ X : 𝓢.F.Sub Unit, 𝓢.V.const X → ξ' X = e (𝓢.B.c X)) →
        𝓜.Sound t (fun X => ξ (𝓢.old X)) fun X => ξ' (𝓢.old X) := by
  obtain ⟨ε, p, small⟩ := exists_pos_mul_lt one_pos (t.2 : ℝ)
  have h (X Y : K.Sub Unit) : ∀ᶠ x : Place W σ in sound W σ, ∀ z, exc X Y ≤ exc (red (x.old (σ z X))) (red (x.old (σ z Y))) + ε :=
    mem_inf_of_right (mem_iInf_of_mem X (mem_iInf_of_mem Y (mem_iInf_of_mem ε (mem_iInf_of_mem p (mem_principal_self _)))))
  filter_upwards [t.1.eventually_all.2 fun X _ => t.1.eventually_all.2 fun Y _ => h (𝓜.const.invOn X) (𝓜.const.invOn Y)] with x h 𝓢 Ω _ _ e ξ ξ' triv c c'
  refine ⟨(ξ.comp 𝓢.old.toPoint).isValue, (ξ'.comp 𝓢.old.toPoint).isValue, fun X => ?_, fun φ X a Y b k l => ?_⟩
  · rw [𝓢.const_compatibility, c _ (𝓢.const_self _), c' _ (𝓢.const_self _)]
  have h := h X a Y b φ.1.1
  obtain ⟨X, rfl⟩ := 𝓜.const.range_apply.1 (𝓜.const_eq.le k)
  obtain ⟨Y, rfl⟩ := 𝓜.const.range_apply.1 (𝓜.const_eq.le l)
  have r (X : x.L.Sub Unit) : ξ (𝓢.const X) = e (𝓢.scales.res (red X)) := by rw [c _ (𝓢.const_self _), 𝓢.c_const, 𝓢.scales.res_red]
  refine (mul_le_mul_of_nonneg_left ?_ t.2.cast_nonneg).trans small.le
  simp only [𝓜.act_const, 𝓢.const_compatibility, r]
  rw [← triv, red.rk_eq, e.rk_eq, ← 𝓢.scales.res.map_sup, 𝓢.scales.res.rk_eq, ← 𝓜.const.map_sup, 𝓜.const.rk_eq]
  simp only [SitedFieldEmbedding.invOn_apply, exc, red.rk_eq, x.old.rk_eq, (σ _).rk_eq] at h
  linarith

end SteinbergRankThree.Gauss
