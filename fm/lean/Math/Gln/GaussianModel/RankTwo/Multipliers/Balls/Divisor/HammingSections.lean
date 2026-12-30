import Gln.GaussianModel.RankTwo.Multipliers.Balls.Divisor.HammingLimit
import Gln.GaussianModel.RankTwo.Multipliers.Jets.LineBundles
import Gln.GaussianModel.RankTwo.TameSystems.Limit.ClassConvergence
import Gln.GaussianModel.RankTwo.TameSystems.Limit.UniformlyTameTerms
import Gln.GaussianModel.RankTwo.BaseChange.ClassCalculus.Rulings

namespace RankTwoForms.SubsystemClass.Blocks
open GaussianFoundations GaussianFoundations.Galois Maass Lin.Sub Filter Topology Surf

variable {k : Lin} [Tensor k] [Complete k] {S : Surf k} {X : SubsystemClass (Fun k)} {P W E : Sys (Fun k)} {Y : ℕ → Sys (Fun k)} {ξ : S.SystemClass₂} {β t t' ε c Λ : ℝ} {s s' : ℕ → ℕ}

theorem le_of_norm_le (h : 2 * ‖ξ‖ ≤ ε) : ξ ≼ ε • (1, 0) := by
  have a (i) : ξ.1 i ≤ ‖ξ‖ := (Real.le_norm_self _).trans ((norm_le_pi_norm _ i).trans (norm_fst_le ξ))
  refine ⟨fun i => by simp; linarith [a i, norm_nonneg ξ], fun {γ} n => ?_⟩
  have := n.fst_nonneg 0; have := n.fst_nonneg 1
  have := (neg_le_abs _).trans (abs_real_inner_le_norm γ.2 ξ.2)
  grw [n.norm_snd_le, norm_snd_le ξ] at this
  simp [dot]; nlinarith [a 0, a 1]

theorem dot_pow (p : S.Fixed P) (w : S.Fixed W) (h : Tendsto (fun n => (s n / n : ℝ)) atTop (𝓝 t)) (h' : Tendsto (fun n => (s' n / n : ℝ)) atTop (𝓝 t')) :
    letI 𝓕 := S.V.family.scale id; 𝓕.dot (𝓕.cls fun n => P ^ s n) (𝓕.cls fun n => W ^ s' n) = dot (t • S.cls P) (t' • S.cls W) := by
  have u := Nat.hyperfilter_le_atTop
  refine tendsto_nhds_unique ((p.converges_pow (u := id) u (h.mono_left u)).2.tendsto_dot (w.converges_pow (u := id) u (h'.mono_left u)).2)
    (Tendsto.mono_left (((h.smul_const _).dot (h'.smul_const _)).congr' ((eventually_ge_atTop 1).mono fun n l => ?_)) u)
  simp only [Varieties.dot_apply]
  erw [← dot_cls]
  simp [cls_pow p, cls_pow w, l]; ring

variable (w : S.Fixed W) (h : Tendsto (fun n => (s n / n : ℝ)) atTop (𝓝 t))
include w h

theorem line_pow (p : S.Fixed P) : letI 𝓕 := S.V.family.scale id; letI Z := (fun n => P ^ n) * fun n => W ^ s n
    𝓕.Line Z ∧ 𝓕.vol (𝓕.cls Z) = dot (S.cls P + t • S.cls W) (S.cls P + t • S.cls W) / 2 := by
  have u := Nat.hyperfilter_le_atTop
  have a := p.fixed_line (u := id) u (tendsto_self.mono_left u); have b := w.fixed_line (u := id) u (h.mono_left u)
  refine ⟨a.mul b, ?_⟩
  rw [Varieties.vol_eq_dot, Varieties.cls_mul a.rational b.rational]
  simp only [map_add, LinearMap.add_apply, dot_pow p p tendsto_self tendsto_self, dot_pow p w tendsto_self h, dot_pow w p h tendsto_self, dot_pow w w h h,
    one_smul, dot_add_left, dot_add_right]

variable (y : ∀ᶠ n in atTop, S.Fixed (Y n)) (v : S.V.family.Covers Y fun n => W ^ s n)
include y v

theorem le_of_covers (l : Tendsto (fun n : ℕ => (n : ℝ)⁻¹ • S.cls (Y n)) atTop (𝓝 ξ)) : t • S.cls W ≼ ξ := by
  have u := Nat.hyperfilter_le_atTop
  have sq {γ : S.SystemClass₂} (n : Nef γ) : dot (γ + t • S.cls W) (γ + t • S.cls W) ≤ dot (γ + ξ) (γ + ξ) := by
    refine n.induction (isClosed_le (by fun_prop) (by fun_prop)) fun P p => le_of_forall_gt_imp_ge_of_dense fun b i => ?_
    have f := y.mono fun n y => (p.pow n).mul y
    have l : Tendsto (fun n : ℕ => (n : ℝ)⁻¹ • S.cls (P ^ n * Y n)) atTop (𝓝 (S.cls P + ξ)) := (l.const_add _).congr' <| by
      filter_upwards [y, eventually_ne_atTop 0] with n y z; simp [cls_mul (p.pow n) y, cls_pow p, z]
    obtain ⟨r, -, m⟩ := Varieties.Over.rational_of_terms (𝓕 := S.V.family.scale id) (X := (fun n : ℕ => P ^ n) * Y) (a := (S.cls P + ξ).1)
      (u (f.mono fun _ f => f.isOver)) (by exact f.filter_mono u) fun i c e => u <| by
        filter_upwards [f, (tendsto_pi_nhds.1 l.fst_nhds i).eventually_le_const e, eventually_ge_atTop 1] with n f e z
        refine (f.cls_fst i).ge.trans ?_
        simp [z] at e ⊢; field_simp at e; linarith
    have m := m (b / 2) <| u <| by
      filter_upwards [(l.dot l).eventually_le_const i, eventually_ge_atTop 1] with n e z
      erw [Varieties.vol_eq_dot, Varieties.dot_apply, ← dot_cls]
      simp [z] at e ⊢; field_simp at e; linarith
    obtain ⟨a, e⟩ := line_pow w h p
    have := Varieties.volume_mono (.cls _) (.cls _) <| Varieties.Covers.cls_le (𝓕 := S.V.family.scale id)
      (v.mul_left (Z := fun n => P ^ n) (.of_forall fun n => (p.pow n).isOver)) r a.rational
    rw [Varieties.volume_eq_vol (.cls _), Varieties.volume_eq_vol (.cls _)] at this
    linarith
  have le {γ : S.SystemClass₂} (n : Nef γ) : dot γ (t • S.cls W) ≤ dot γ ξ := by
    by_contra! i
    obtain ⟨j, e⟩ := exists_lt_nsmul (sub_pos.2 i) ((dot ξ ξ - dot (t • S.cls W) (t • S.cls W)) / 2)
    have := sq (n.smul j.cast_nonneg)
    simp [dot_comm _ γ] at this e; linarith
  exact ⟨Fin.forall_fin_two.2 ⟨by simpa using le (S.nef_rulings (a := Pi.single 1 1) (by simp)), by simpa using le (S.nef_rulings (a := Pi.single 0 1) (by simp))⟩, le⟩

theorem dot_le_of_hull (p : S.Fixed P) (e : S.Fixed E) (z : 0 ≤ Λ) (c0 : 0 < c) (l : ∀ᶠ a in 𝓝[>] 0, ∀ᶠ n : ℕ in hyperfilter ℕ,
    S.V.hull (P ^ n * Y n) (fun _ => a * n) (Λ * n ^ 2) + n ^ 2 * c ≤ S.V.hull (P ^ n * E ^ n) (fun _ => a * n) (Λ * n ^ 2)) :
    dot (S.cls P + t • S.cls W) (S.cls P + t • S.cls W) + c ≤ dot (S.cls P + S.cls E) (S.cls P + S.cls E) := by
  have u := Nat.hyperfilter_le_atTop
  obtain ⟨a, a'⟩ := line_pow w h p
  obtain ⟨b, b'⟩ := line_pow e tendsto_self p
  have o : (S.V.family.scale id).Over ((fun n => P ^ n) * Y) := u (y.mono fun n y => ((p.pow n).mul y).isOver)
  have lo := Varieties.Covers.hull_le (𝓕 := S.V.family.scale id) (v.mul_left (Z := fun n => P ^ n) (.of_forall fun n => (p.pow n).isOver)) o a.over z
  have d : Tendsto (fun (a : ℝ) (_ : Fin 2) => a) (𝓝[>] 0) (𝓝[{a | ∀ i, 0 < a i}] 0) :=
    (Continuous.continuousWithinAt (f := fun (a : ℝ) (_ : Fin 2) => a) (by fun_prop)).tendsto_nhdsWithin fun _ p _ => p
  have hi : (S.V.family.scale id).hull ((fun n => P ^ n) * Y) Λ + c ≤ _ := ge_of_tendsto ((Varieties.tendsto_hullAt b.over z).comp d) <| by
    filter_upwards [l, self_mem_nhdsWithin] with a l q
    grw [Varieties.hull_le_hullAt o (a := fun _ => a) (fun _ => q) z]
    refine le_of_tendsto_of_tendsto ((Varieties.Volume.tendsto_term_hull o (fun _ => q) z).add_const c) (Varieties.Volume.tendsto_term_hull b.over (fun _ => q) z) ?_
    filter_upwards [l, u (eventually_ge_atTop 1)] with n l (i : 1 ≤ n)
    rw [div_add' _ _ _ (by simp [i]; omega)]
    exact div_le_div_of_nonneg_right (by simpa [i, mul_comm c] using l) (sq_nonneg _)
  rw [a.hull_eq z, a'] at lo; rw [b.hull_eq z, b', one_smul] at hi
  grind

omit w h y v
variable (x : S.FixedSub X) (z : 0 ≤ β) (l : β < X.share)
include x z l

theorem eventually_fixed : ∀ᶠ n in atTop, S.Fixed (term X β n).sub := ((tendsto_share_term x.1 z l).eventually_const_lt one_pos).mono fun _ => fixed_sub (x.hamming ..)

theorem exists_covers (e : 0 < ε) : ∃ (W : _) (r : ℕ), S.Fixed W ∧ 0 < r ∧ ‖(r : ℝ)⁻¹ • S.cls W - limit S X β‖ ≤ ε ∧
    ∀ δ > 0, ∀ᶠ n in atTop, Sys.Covers S.V.const δ (term X β n).sub (W ^ (n / r)) := by
  obtain ⟨γ, g, i⟩ := (Filter.Eventually.and (Ioo_mem_nhdsLT (one_pos (α := ℝ))) (nhdsWithin_le_nhds <|
    ContinuousAt.eventually_lt (f := fun t : ℝ => ‖t • limit S X β - limit S X β‖) (g := fun _ => ε) (by fun_prop) (by fun_prop) (by simpa))).exists
  have g0 := g.1
  obtain ⟨m, ⟨σ, h⟩, m0, j⟩ := ((eventually_covers x.1 z l S.rich g).and ((eventually_gt_atTop 0).and
    (((((tendsto_ceil (inv_pos.2 g0).le).inv₀ (by positivity)).smul (tendsto_cls x z l)).sub_const (limit S X β)).norm.eventually_le_const (u := ε) (by simpa)))).exists
  have w := fixed_sub (x.hamming ..) σ
  refine ⟨_, ⌈γ⁻¹ * m⌉₊, w, by positivity, by rw [smul_smul] at j; convert j using 4; field_simp, fun δ d => ?_⟩
  filter_upwards [h _ (sub_lt_self _ d)] with n ⟨Y, i, y, s, c⟩
  obtain ⟨d, e⟩ := Nat.exists_eq_add_of_le <| Nat.le_floor (n := n / ⌈γ⁻¹ * m⌉₊) (a := γ / m * n) <| by
    grw [Nat.cast_div_le, ← Nat.le_ceil]; field_simp; rfl
  rw [e, pow_add] at c
  exact (((covers_of_le y (x.1.hamming ..) i).trans c).trans (Sys.covers_mul S.rich (w.pow _).isOver (w.pow d).isOver)).mono (by linarith)

theorem le_div_sup (e : 0 < ε) : ∃ η > 0, ∀ᶠ n : ℕ in atTop, ∀ C N A Z, term X β n = subsystemClassMk C N A → S.FixedSub (subsystemClassMk Z N A) → (subsystemClassMk Z N A).share ≤ η →
    S.div (term X β n) ≼ S.div (subsystemClassMk (C ⊔ Z) N A) + (ε * n) • (1, 0) := by
  obtain ⟨γ, g, i⟩ := (Filter.Eventually.and (Ioo_mem_nhdsLT (one_pos (α := ℝ))) (nhdsWithin_le_nhds <|
    ContinuousAt.eventually_lt (f := fun t : ℝ => 2 * ‖t⁻¹ • limit S X β - limit S X β‖) (g := fun _ => ε) (by fun_prop (disch := simp)) (by fun_prop) (by simpa))).exists
  obtain ⟨a, b, η, p, h⟩ := exists_covers_sup x.1 z l S.rich g
  have g0 := g.1; have a0 := g0.trans b
  refine ⟨η / 2, by positivity, ?_⟩
  filter_upwards [(((tendsto_mean x z l).const_sub _).norm.const_mul 2).eventually_le_const i, eventually_gt_atTop 0,
    (tendsto_share_term x.1 z l).eventually_const_lt (sub_lt_self _ (half_pos p))] with m i m0 σ C N A Z e o s
  have c : S.FixedSub (subsystemClassMk C N A) := e ▸ x.hamming ..
  obtain ⟨G, kG, -, r, j, -⟩ := c.exists_complete Set.countable_empty (by simp) (by simp) (by simp)
  have o' := o.1.sup (j.1.1.of_le kG (le_sup_right.trans (over_subsystemClassMk.1 j.1.1).2.1))
  have f : S.FixedSub (subsystemClassMk (C ⊔ (Z ⊔ G)) N A) := ⟨c.1.sup o', by simpa using c.2⟩
  have one := f.1.share_le_one.antisymm (j.share ▸ share_mono (subsystemClassMk_le (sup_le_sup_left le_sup_right _)))
  have pos := (over_subsystemClassMk.1 c.1).2.2.2.2
  have := le_of_covers (sub_subsystemClassMk (Ω := Fun k) .. ▸ fixed_sub f (one ▸ one_pos)) (tendsto_floor (a := a / m) (by positivity)) (eventually_fixed x z l)
    (fun δ d => Nat.hyperfilter_le_atTop <| h m m0 _ _ _ _ e o' (by
      rw [e] at σ; simp only [share_subsys] at σ s ⊢
      grw [excess_sup_le₂, excess_le_rk₂ G, r]; field_simp at σ s ⊢; linarith) (by simpa [div_eq_one_iff_eq pos.ne'] using one) δ d) (tendsto_cls x z l)
  have := ((smul_le_smul (nef_cls _).nonneg (show γ / m ≤ a / m by gcongr)).trans this).smul (t := m / γ) (by positivity)
  refine ((this.add ((le_of_norm_le i).smul m.cast_nonneg)).add
    (div_anti (X := subsystemClassMk (C ⊔ Z) N A) ⟨c.1.sup o.1, by simpa using c.2⟩ f (subsystemClassMk_le (sup_le_sup_left le_sup_left _)))).congr ?_
  rw [mean, e]
  generalize S.div (subsystemClassMk (C ⊔ Z) N A) = D
  simp only [Surf.div, one, whole_subsystemClassMk, sub_subsystemClassMk]
  match_scalars <;> field_simp <;> ring

end RankTwoForms.SubsystemClass.Blocks
