import Gln.GaussianModel.RankTwo.SignComparison.Cuts.Model.BoxCounts
import Gln.GaussianModel.RankTwo.SignComparison.Cuts.Defs
import Gln.GaussianModel.RankTwo.Descent.DirectImage.AuxiliarySystems.FlatProducts

noncomputable section
namespace RankTwoForms.Same.Cuts
open GaussianFoundations GaussianFoundations.Galois Maass Lin.Sub Hulls Descent Image Presented Filter Topology Model

variable {Ω k : Lin} [Tensor Ω] [Complete Ω] [Tensor k] [Complete k] [IsRich k] {S : GenericSurface Ω} {f : SitedFieldEmbedding S.const.lin k} {Y : Presented k S}
  {M : Y.Meaning f} {R : Set Site} {A : Ω.Sub Unit} {J Γ : k.Sub Unit} {m δ ε η μ : ℝ} {Q : Sys Ω}

theorem Model.eventually_rough (q : Q.Over S.const ⊤) (p : 0 < η) : ∃ γ > 0, ∀ᶠ z in atTop, ∀ Z, IsBox S z γ Z → IsRoughBox S z η (Z * Q) := by
  have γ0 : 0 < min (η / 3) 1 := by positivity
  obtain ⟨u, -, -, e⟩ := Varieties.Over.exists_even_scale (𝓕 := S.variety.family) (X := fun _ => Q) (.of_forall fun _ => q)
  obtain ⟨t, e⟩ : ∃ t, ∀ i, (S.height i).Even Q 0 t (min (η / 3) 1) :=
    (eventually_all.2 fun i => e.even i _ γ0).exists.elim fun n h => ⟨_, fun i => by have := h i; rwa [Pi.zero_apply, zero_mul] at this⟩
  refine ⟨_, γ0, ?_⟩
  filter_upwards [(tendsto_id.const_mul_atTop (show 0 < η / 4 by positivity)).eventually_ge_atTop (max t 1)] with z (l : _ ≤ η / 4 * z) Z ⟨B, b, eq⟩
  rw [max_le_iff] at l
  replace b := b.mono ((min_le_right ..).trans l.2) le_rfl
  have o : ∀ i, (![Q, 1] i).Over S.const ⊤ := Fin.forall_fin_two.2 ⟨q, .one⟩
  have mul {i j D} (h : (S.height j).Even (B i) D (η / 4 * z) (min (η / 3) 1)) : (S.height j).Even (B i * ![Q, 1] i) D (η * z) η :=
    add_zero D ▸ (h.mul (D' := 0) (by fin_cases i; exacts [(e j).mono l.1 le_rfl, Height.even_one _ (by linarith) γ0.le]) (b.over i) (o i) (min_le_right ..)).mono
      (by linarith) (by linarith [min_le_left (η / 3) 1])
  exact ⟨_, ⟨fun i => (b.over i).mul (o i), fun i => mul (b.same i), fun n => mul (b.other n)⟩, by simp [← eq, mul_right_comm]⟩

theorem Model.exists_box {a : ℝ} (h : M.HasHull μ μ) (μ0 : 0 < μ) (q : Q.Over S.const ⊤) (c : R.Countable) (a0 : 0 < a) (e : 0 < ε) (p : 0 < η) :
    ∃ (z : ℝ) (T : Set Site) (Z U : _), T.Countable ∧ Disjoint R T ∧ On T Z ∧ On T U ∧ rk U ≤ z ^ 2 / μ * (1 - rk Z) ∧ M.SpansAt T Z U (z ^ 2) ((1 - ε) * z ^ 2) ∧
      (sys ⊤ Z).Over S.const ⊤ ∧ (1 - ε) * z ^ 2 ≤ S.hull (sys ⊤ Z) (fun _ => a) (z ^ 2) ∧
        1 ≤ z ∧ (z + a + 1) ^ 2 + ε * z ^ 2 ≤ (1 + 2 * ε) * z ^ 2 ∧ IsRoughBox S z η (sys ⊤ Z * Q) := by
  obtain ⟨γ, γ0, rough⟩ := eventually_rough q p
  obtain ⟨θ, θ0, flat⟩ := Image.exists_le_hull (V := S.variety) a0 e
  obtain ⟨z, ⟨s, ⟨B, b, eq⟩, sp⟩, ⟨rough, flat⟩, z1, large⟩ := ((h _ (lt_min e (lt_min γ0 θ0))).and_eventually ((rough.and flat).and ((eventually_ge_atTop 1).and
    ((((tendsto_id.const_div_atTop (a + 1)).const_add 1).pow 2).eventually_le_const (u := 1 + ε) (by simpa))))).exists
  obtain ⟨T, Z, U, t, d, oz, ou, sys, r, sp⟩ := sp.exists_off c
  replace b {γ'} (l : min γ θ ≤ γ') := b.mono (min_le_of_right_le l) (min_le_of_right_le l)
  refine ⟨z, T, Z, U, t, by sites, oz, ou, r, fun T' B G J δ d b g t => le_trans ?_ (sp T' B G J δ d b g t), ?_⟩
  · have := Y.pos; have := sub_nonneg.2 (rk_le_one Z)
    rw [div_self μ0.ne']; gcongr; exacts [exc_nonneg .., min_le_left ..]
  rw [sys, ← eq]
  refine ⟨eq ▸ S.over_prod s, flat B (b (min_le_right ..)), z1, ?_, rough _ ⟨B, b (min_le_left ..), rfl⟩⟩
  suffices (z + a + 1) ^ 2 ≤ (1 + ε) * z ^ 2 by linarith
  grw [← large]; apply le_of_eq; simp only [id]; field_simp; ring

theorem Model.eventually_exists_le_raw {X} {a : ℚ} (mul : M.Multiplies) (h : M.HasHull μ μ) (μ0 : 0 < μ) (x : M.IsModel 1 X) (c : R.Countable) (d : Disjoint Y.sites R)
    (og : On R Γ) (oa : On R A) (le : J ≤ Y.source ⊓ Γ) (tk : M.Takes J A δ) (codim : exc (Y.source ⊓ Γ) J ≤ Y.unit * (μ * rk Γ - m)) (q : rk A < 1)
    (a0 : 0 < a) (a1 : a ≤ 1) (p : 0 < η) : ∀ᶠ e in 𝓝[>] 0, ∀ᶠ n in hyperfilter ℕ, ∃ C, Solves (consts k) R (Fun.const k Γ) (fn S f A) (δ + η) C (X n) ∧
      ∃ᶠ t in atTop, ∃ (T : _) (O : Base S T t a e), (m - η) * (O.κ * exc O.N O.A * (X n).rank) ≤ (sys (up f O.N) (up f O.A) * C).raw (consts k) (μ * O.κ) := by
  have near {f g : ℝ → ℝ} (h : f 0 < g 0) (a : Continuous f) (b : Continuous g) : ∀ᶠ t in 𝓝[>] 0, f t < g t :=
    (a.continuousAt.eventually_lt b.continuousAt h).filter_mono nhdsWithin_le_nhds
  obtain ⟨ε, ⟨ε0, ε1⟩, l₁, l₂⟩ := (Eventually.and (Ioc_mem_nhdsGT (show (0 : ℝ) < 1 / 6 by simp))
    ((near (f := fun ε => 6 * ε + (1 + ε) * δ) (g := fun ε => (1 - 3 * ε) * (δ + η)) (by simpa) (by fun_prop) (by fun_prop)).and
    (near (f := fun _ => m - η) (g := fun ε => μ * (rk Γ - 9 * ε) - (1 + ε) * (μ * rk Γ - m)) (by simpa) (by fun_prop) (by fun_prop)))).exists
  obtain ⟨θ, θ0, shares⟩ := x.shares
  obtain ⟨Γ', -, og', i⟩ := (rich_top (Ω := k)).exists_isCompl_off auxiliaryOperator_top Y.countable (On.compl og d)
  obtain ⟨R', c', oj, og''⟩ := Sys.exists_sites J Γ'
  replace c := Y.countable.union (c.union c')
  obtain ⟨z₁, T₁, Z₁, U₁, c₁, d₁, o₁, -, -, s₁, v₁, h₁, b₁⟩ := exists_box (a := a) (Q := sys ⊤ A) h μ0
    (Sys.over_sys.2 ⟨Class.top _, trivial, by rwa [excess_top₃, sub_pos]⟩) c (by positivity) ε0 (θ0 ε ε0)
  obtain ⟨z₂, T₂, Z₂, U₂, c₂, d₂, o₂, ou, ru, s₂, v₂, h₂, b₂⟩ := exists_box (a := a) h μ0 .one c (by positivity) ε0 (θ0 ε ε0)
  classical
  filter_upwards [Ioc_mem_nhdsGT ε0] with e ⟨e0, e1⟩
  filter_upwards [x.rational.over, shares a a0 a1 e e0 {(sys ⊤ Z₁ * sys ⊤ A, (1 + 2 * ε) * z₁ ^ 2, ε), (sys ⊤ Z₂ * 1, (1 + 2 * ε) * z₂ ^ 2, ε)} (by
    simp only [Finset.forall_mem_insert, Finset.mem_singleton, forall_eq]; exact ⟨⟨ε0, _, b₁⟩, ε0, _, b₂⟩)] with n o h
  have all := c.union (c₁.union c₂)
  obtain ⟨C, h⟩ := h _ all (by sites)
  have := C.off; have := C.on_G; have := C.on_𝒜; have := Y.on_source; have x := o.pos
  have both (t) : exc (Fun.const k (J ⊓ C.G)) (C.𝒜 ⊔ up f A) ≤ (δ + η) * (X n).rank ∧ ∃ t' ≥ t, ∃ (T : _) (O : Base S T t' a e),
      (m - η) * (O.κ * exc O.N O.A * (X n).rank) ≤ (sys (up f O.N) (up f O.A) * sys (Fun.const k (J ⊓ C.G)) C.𝒜).raw (consts k) (μ * O.κ) := by
    obtain ⟨O, h⟩ := h (t ∪ {sys ⊤ Z₁, sys ⊤ Z₂})
    simp only [Finset.forall_mem_insert, Finset.mem_singleton, forall_eq] at h
    obtain ⟨K₁, k₁⟩ := h.1 ⊤ (Z₁ ⊔ A) (Class.top _) (by clear h; sites) (by clear h; rw [sys_mul (Class.top _) o₁ (Class.top _) (by sites), inf_idem])
    obtain ⟨K₂, k₂⟩ := h.2 ⊤ Z₂ (Class.top _) (by clear h; sites) (mul_one _).symm
    clear h
    have := O.pos; have := exc_nonneg O.N O.A
    refine ⟨le_of_mul_le_mul_left (a := 1 - 3 * ε) ?_ (by linarith), _, Finset.subset_union_left, _, O.toBase, ?_⟩
    · grw [← mul_assoc, ← l₁.le]
      exact Late.share_le (R := Y.sites ∪ (R ∪ R')) ⟨all, ⟨by sites, by sites, by sites, d₁, o₁⟩, x, ⟨e1, ε0.le, ε1, b₁.1⟩, v₁, by simp, h₁⟩ mul s₁ k₁ tk (by sites) (by sites) q
    · grw [l₂.le]
      exact Late.le_raw_sys_inf (R := Y.sites ∪ (R ∪ R')) ⟨all, ⟨by sites, by sites, by sites, d₂, o₂⟩, x, ⟨e1, ε0.le, ε1, b₂.1⟩, v₂, by simp, h₂⟩ s₂ ou ru μ0 k₂
        (M.le_source tk) (by sites) i (by sites) (by sites) codim
  exact ⟨_, ⟨Fun.const k (J ⊓ C.G), Fun.const k (Y.source ⊓ C.G), C.𝒜, by placed, by placed, ⟨_, trivial, rfl⟩,
    by rw [← Hom.map_inf, inf_right_comm]; exact (Fun.const k).mono (inf_le_inf_right _ le), by rw [← Sys.rank_sys _ C.𝒜, C.sys, fn_eq]; exact (both ∅).1, rfl, C.sys⟩,
    frequently_atTop.2 fun t => (both t).2⟩

variable (S f) in
theorem modelsSolve : ModelsSolve S f := by
  intro Y M X R Γ A J μ δ m y ε mul h μ0 x c d og oa le tk codim y0 p
  have δ0 := M.nonneg tk
  let V := (S.surf.map f).V
  wlog q : rk A < 1 generalizing A δ
  · obtain rfl : A = ⊤ := eq_of_le_of_rk_le le_top (by simpa using q)
    filter_upwards [this (Class.bot _) (M.of_le_source (M.le_source tk) (Class.bot _)) (by simp) (by simp)] with n ⟨C, ⟨J, N, B, a, b, c, d, _, e⟩, h⟩
    exact ⟨C, ⟨J, N, B, a, b, c, d, (excess_eq_zero₂.2 (by simp [fn_eq])).trans_le (mul_nonneg (by positivity) (exc_nonneg ..)), e⟩, h⟩
  obtain l | l := le_total m ε
  · refine .of_forall fun n => ?_
    obtain ⟨N, B, T, -, d, a, b, e⟩ := (X n).exists_off c
    exact ⟨_, ⟨⊥, N, B, On.compl a d, On.compl b d, Class.bot _, bot_le, (excess_eq_zero₂.2 bot_le).trans_le (mul_nonneg (by positivity) (exc_nonneg ..)), rfl, e⟩,
      by simpa [excess_eq_zero₂.2 bot_le] using mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.2 l) (X n).rank_nonneg⟩
  obtain ⟨a, a0, a1⟩ := exists_rat_btwn (lt_min y0 one_pos)
  obtain ⟨D, deg⟩ := Finite.exists_le ((family S f).deg X)
  obtain ⟨e, (e0 : 0 < e), h, base⟩ := (eventually_mem_nhdsWithin.and ((eventually_exists_le_raw (a := a) mul h μ0 x c d og oa le tk codim q (mod_cast a0)
    (mod_cast (lt_min_iff.1 a1).2.le) (half_pos p)).and (S.eventually_base f a0 (half_pos p) μ0.le (μ * (D + 1) / (ε / 2))))).exists
  have o := x.rational.over
  filter_upwards [h, o, eventually_all.2 fun i => o.eventually_tilt_le (i := i) (Λ := e⁻¹) (c := D + 1) (by positivity)
    ((o.tilt_le_of_nat (x.rational.tilt_le i) (by positivity)).trans_lt (by linarith [deg i]))]
    with n ⟨C, ⟨K, N, B, on, ob, kk, le, few, eC, eX⟩, h⟩ (o : (X n).Over V.const V.field) tilt
  simp only [consts, ← (S.surf.map f).const_eq] at h kk
  refine ⟨C, ⟨K, N, B, on, ob, kk, le, few.trans (mul_le_mul_of_nonneg_right (by linarith) (exc_nonneg ..)), eC, eX⟩, ?_⟩
  have sub : C.IsSub V.const (X n) := ⟨K, N, B, kk, le.trans inf_le_left, eC, eX⟩
  have r := o.pos
  have share : ε / 2 * (X n).rank ≤ μ * C.rank := by
    obtain ⟨t, T, O, h⟩ := h.exists
    have κ := O.pos; have ⟨kN, _, r⟩ := Sys.over_sys.1 O.over
    grw [Sys.raw_le_mul_rank (sub.mul_left (Sys.source_mem_sys.2 ((S.surf.map f).const_eq.ge (up_mem f kN)))).source (by positivity), Sys.rank_mul, Sys.rank_sys, Emb.excess_hom_eq, ← l] at h
    exact le_of_mul_le_mul_left (by linarith only [h]) (mul_pos κ r)
  have pos : 0 < C.rank := pos_of_mul_pos_right (lt_of_lt_of_le (by positivity) share) μ0.le
  have oc : C.Over V.const V.field := eC ▸ Sys.over_sys.2 ⟨kk, (Sys.over_sys.1 (eX ▸ o)).2.1, by rwa [← Sys.rank_sys, eC]⟩
  obtain ⟨t, ⟨T, O, h⟩, near⟩ := (h.and_eventually (base C oc fun i => by
    have t : (V.height i).tilt (X n) e⁻¹ ≤ D + 1 := by rw [← mul_one e⁻¹, ← mul_one (D + 1)]; exact tilt i
    refine (le_div_iff₀ (half_pos p)).2 (le_of_mul_le_mul_left ?_ r)
    linear_combination mul_le_mul_of_nonneg_left share ((V.height i).tilt_nonneg C (inv_pos.2 e0).le) +
      μ * ((V.height i).tilt_isSub sub o (inv_pos.2 e0).le + (X n).rank * t))).exists
  have κ := O.pos; have r := (Sys.over_sys.1 O.over).2.2
  replace near := (abs_le.1 (near T O)).2.trans' (sub_le_sub_left (Image.hull_mono V oc a0 (lt_min_iff.1 a1).1.le μ0.le) _)
  have eq : (S.toMap f).sys (sys O.N O.A) = sys (up f O.N) (up f O.A) := by rw [← fn_eq, ← fn_eq, S.toMap_sys]
  rw [sub_le_iff_le_add, div_le_iff₀ κ] at near
  grw [← eq, (((S.toMap f).over_sys O.over).mul oc).raw_eq_rank_mul_hull, near, eq, Sys.rank_mul, Sys.rank_sys, Emb.excess_hom_eq] at h
  · exact le_of_mul_le_mul_left (by linear_combination h + O.κ * exc O.N O.A * (ε / 2) * sub.rank_le) (mul_pos κ r)
  exact Sys.rank_nonneg _

end RankTwoForms.Same.Cuts
