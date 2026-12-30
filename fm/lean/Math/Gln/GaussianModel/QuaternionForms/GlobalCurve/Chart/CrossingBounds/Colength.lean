import Gln.GaussianModel.QuaternionForms.GlobalCurve.Chart.CrossingBounds.DensePolynomials
import Gln.GaussianModel.QuaternionForms.GlobalCurve.Chart.CrossingBounds.CrossingAnnihilator

noncomputable section
namespace QuaternionForms.Global.Charts.Bounds
open GaussianFoundations.Laurent Set Function Filter MeasureTheory MulOpposite Polys Gauge.Build
open GaussianFoundations (Flow)
open scoped ENNReal PowerSeries Pointwise
variable {L E : Type} [CField L] [OpField E] {Z : Flow} {α : Translations L Z} {κ : Measure Z} {T : Kernels α} {a b c : Entire L} {B C P : Profile Z}
  {γ : Type*} [MulAction 𝔖 γ] [Nominal γ] {z : γ} {w N : ℕ} {J : Submodule (Entire L)ᵐᵒᵖ (Poly (Entire L))} {d : Poly₂ (Const L)} {v : Poly (Entire L)}

variable (L w) in
abbrev columns := box (width (Const L) w) ⊤

theorem mem_columns : d ∈ columns L w ↔ ∀ n, w ≤ n → d n = 0 := mem_box.trans
  ⟨fun h n l => Finsupp.ext fun i => let ⟨_, m, e⟩ := h.1 i; (e n).symm.trans (mem_width.1 m n l), fun h =>
    ⟨fun i => ⟨.onFinset (.range w) (d · i) fun n => Not.imp_symm fun l => by simp [h n (by simpa using l)], mem_width.2 (by simp +contextual [h]), by simp⟩, by simp⟩⟩

theorem SRk_C_eq_norm_mul_corank {Y : RIdeal E⟦X⟧} (h : ∀ a, a ⫫ z → .C a ∈ Y.stab) {e : E} (p : e ⫫ z) : SRk (img (PowerSeries.C e)) Y = .ofReal ‖e‖ * SRk ⊤ Y := by
  rw [← gauge_idem SRk ((Module.toModuleEnd E⟦X⟧ᵐᵒᵖ E⟦X⟧).comp PowerSeries.C) (fun a p => ⟨le_top, RIdeal.smul_le.2 (h a p)⟩) p, ← img_one]
  exact congrArg (SRk · Y) ((smul_img _ 1).trans (by simp)).symm

theorem rk_scale (X : Expansion T b) (h : ∀ a : Const L, a ⫫ z → ∀ v ∈ J, (entire L).ofConst a • v ∈ J) (p : X.q ⫫ z) :
    Rk (columns L w) ((T.sections J).comap (DistribSMul.toLinearMap _ _ X.q)) = .ofReal ‖X.q‖ * T.colength w J := by
  refine (Rk.map_left ..).symm.trans (gauge_idem Rk (Module.toModuleEnd (Const L)ᵐᵒᵖ (Poly₂ (Const L))) (fun a p => ?_)
    (apart_prod.2 ⟨(X.lies.of_frame X.apart.symm).symm, p⟩))
  simp only [Submodule.map_le_iff_le_comap, apart_prod] at p ⊢
  exact ⟨fun d => by simp +contextual [mem_columns], fun _ => mul_mem_sections p.1 (h a p.2)⟩

theorem mul_mem_sup {J' : Submodule (Entire L)ᵐᵒᵖ _} (h : ∀ v ∈ J, a • v ∈ J) (k : ∀ v ∈ J', a • v ∈ J') : ∀ v ∈ J ⊔ J', a • v ∈ J ⊔ J' := fun _ m =>
  let ⟨x, s, y, t, e⟩ := Submodule.mem_sup.1 m; Submodule.mem_sup.2 ⟨_, h x s, _, k y t, by rw [← smul_add, e]⟩

theorem upper (X : Expansion T b) (h : B.FitsInside P C) (one : B.mass ≤ 1) (o : 0 < w) {Y : RIdeal (Const L)⟦X⟧} (pow : .X ^ N ∈ Y)
    (stab : ∀ a, X.act a ∈ Y.stab) (mem : ∀ f ∈ T.ideal P, X.act (diag f) ∈ Y) :
    .ofReal B.mass * SRk ⊤ Y ≤ .ofReal ‖X.q‖ * T.colength w (T.lat B w ⊔ T.lat C w) := by
  obtain ⟨e, ⟨i, r⟩, p⟩ := (apart_unit (z := X.act)).symm.exists_fresh (exists_idempotent (Const L) B.mass_nonneg one) (by simp +contextual [← smul_mul'])
  obtain ⟨j, ι, jet, -⟩ := exists_jet' (T := T) i r o apart_unit apart_unit
  let Φ : Poly₂ (Const L) →ₛₗ[(PowerSeries.C (R := Const L)).op] (Const L)⟦X⟧ :=
    ∑ n ∈ .range w, (DistribSMul.toLinearMap (Const L)⟦X⟧ᵐᵒᵖ _ (X.act (j n))).comp ((expand X).comp (LinearMap.proj n))
  have val d : Φ d = ∑ n ∈ .range w, X.act (j n) * expand X (d n) := LinearMap.sum_apply ..
  rw [← r, ← SRk_C_eq_norm_mul_corank (fun a p => X.const a p ▸ stab _) p, ← rk_scale X (fun a p => mul_mem_sup (fun _ => mul_mem_lat (NHom.apart _ p)) fun _ => mul_mem_lat (NHom.apart _ p))
    (X.lies.of_frame X.apart'.symm).symm]
  have null : SRk (hull (cs L) Y) Y = 0 := SRk_hull_eq_zero (.id _) pow (by simp [seriesRank_X_pow])
  grw [SRk.triangle _ (hull (cs L) Y), null, add_zero]
  refine (IsLimitOfCombinations.seriesRank_le_of_dense (f := Φ) (V := columns L w) fun x m => ?_).trans (Rk.anti_right fun d m => ?_)
  · obtain ⟨s, rfl⟩ := mem_img.1 m
    simp only [← X.const e p, ← jet.one, dot_eq jet.mem, map_sum, map_mul, Finset.sum_mul, mul_assoc]
    refine .sum fun n l => (isLimitOfCombinations_range_expand X N _).map (DistribSMul.toLinearMap _ _ (X.act (j n))) (forall_mem_range.2 fun φ => .of_mem
      ⟨Pi.single n φ, mem_columns.2 (by grind), ?_⟩) fun _ m => le_hull (stab _ _ (img_le.2 pow m))
    rw [val, Finset.sum_eq_single_of_mem n l (by simp +contextual)]; simp
  have := X.linear.sections_mem (sup_le lat_le lat_le) X.apart.symm X.apart'.symm (fun g _ f _ m => ?_) (fun n => X.act (j n)) (Y := Y)
    (fun v m _ _ => ?_) (d := X.q • d) m
  · simpa [val, ← expand_eq, expand_scale] using this
  all_goals obtain ⟨x, s, y, t, e⟩ := Submodule.mem_sup.1 m
  · exact Submodule.mem_sup.2 ⟨_, copy_mem_lat f s, _, copy_mem_lat f t, by rw [← smul_add, e]⟩
  · have : dot j v = diag (entry j y) := by rw [← e, map_add, pair_entry]; exact add_eq_right.2 (pairing_self _ jet.kills s.1 (lat_le s))
    simpa only [← this, dot_eq (sup_le lat_le lat_le m), map_sum, map_mul] using mem _ (outer_mem_ideal h jet.kills t)

def expands (X : Expansion T b) : Poly₂ (Const L) →ₛₗ[(PowerSeries.C (R := Const L)).op] (ℕ → (Const L)⟦X⟧) :=
  ⟨⟨fun d n => expand X (d n), fun _ _ => funext fun _ => map_add ..⟩, fun _ _ => funext fun _ => (expand X).map_smulₛₗ ..⟩

def acts (X : Expansion T b) : Poly (Entire L) →ₛₗ[X.act.toRingHom.op] (ℕ → (Const L)⟦X⟧) :=
  ⟨⟨fun v n => X.act (v n), fun _ _ => funext fun _ => map_add ..⟩, fun _ _ => funext fun _ => map_mul X.act ..⟩

def reached (X : Expansion T b) (w N : ℕ) (J : Submodule (Entire L)ᵐᵒᵖ (Poly (Entire L))) : Submodule (Const L)⟦X⟧ᵐᵒᵖ (ℕ → (Const L)⟦X⟧) where
  carrier := {y | ∀ s : (Const L)⟦X⟧ᵐᵒᵖ, IsLimitOfCombinations (expands X '' ↑(T.sections J ⊓ columns L w)) (.pi univ fun _ => img (.X ^ N : (Const L)⟦X⟧)) (s • y)}
  zero_mem' _ := .of_ideal (by simp)
  add_mem' h k s := smul_add s (_ : ℕ → (Const L)⟦X⟧) _ ▸ (h s).add (k s)
  smul_mem' a y h s := mul_smul s a y ▸ h (s * a)

theorem acts_mem (R : Rules α κ) (X : Expansion R.T b) (m : v ∈ J) (l : v ∈ width _ w) (t : ∀ n, (v n : L) ∈ R.tame) (p : ∀ n, v n ⫫ R.frame)
    (q : ∀ n, v n ⫫ X.extra) : acts X v ∈ reached X w N J := fun s => by
  refine (isLimitOfCombinations_image_iInf_dom R X (m := w) (a := (v ·)) (t ·) (GaussianFoundations.Laurent.pi_apart.2 (p ·)) (GaussianFoundations.Laurent.pi_apart.2 (q ·)) N s.unop).map
    (.pi fun n => DistribSMul.toLinearMap _ _ (X.act (v n))) (forall_mem_image.2 fun φ k => .of_mem ?_) fun _ m _ _ => mul_mem_pow _ _ m
  have this n : ∃ ψ, R.T.Takes (v n) φ ψ ∧ (w ≤ n → ψ = 0) := if h : w ≤ n then
    ⟨0, by simpa [Kernels.Takes, mem_width.1 l n h, show toField (L := L) 0 = 0 from Finsupp.ext fun _ => rfl] using R.T.mem_vanishing.1 (zero_mem _)⟩
    else by simpa [h] using mem_dom.1 ((Submodule.mem_iInf _).1 k ⟨n, by omega⟩)
  choose d h z using this
  exact ⟨d, ⟨Submodule.subset_span ⟨1, fun _ => v, fun _ => φ, fun _ => m, fun _ n => ⟨t n, p n⟩, by simpa [Kernels.Takes] using h⟩, mem_columns.2 z⟩, funext fun n =>
    (X.linear (a := fun _ : Fin 1 => v n) (φ := fun _ => φ) (fun _ => ⟨t n, p n, q n⟩) (by simpa [Kernels.Takes] using h n)).trans (Fin.sum_univ_one _)⟩

variable (T) in
def Mild (P : Profile Z) (w : ℕ) : Prop := ∃ u : ℕ → Poly (Entire L), (∀ l n, (u l n : L) ∈ T.tame) ∧ .span _ (range u) = T.lat P w

theorem Mild.le_reached {R : Rules α κ} (h : Mild R.T P w) (X : Expansion R.T b) (le : R.T.lat P w ≤ J) : R.T.lat P w ≤ (reached X w N J).comap (acts X) := by
  obtain ⟨u, t, e⟩ := h
  obtain ⟨g, f, p⟩ := (apart_prod.2 ⟨R.apart.symm, X.apart'.symm⟩).exists_copy u
  intro v m
  obtain ⟨c, k⟩ := Finsupp.mem_span_range_iff_exists_finsupp.1 (e.ge (copy_mem_lat (inv_smul_eq_iff.2 f.symm) m))
  rw [← eq_inv_smul_iff.1 k, Finsupp.smul_sum]
  refine sum_mem fun l _ => (congrArg (· ∈ _) (copy_mul (c l).unop (u l))).mpr (Submodule.smul_mem _ _ ?_)
  have m := copy_mem_lat f (e.le (Submodule.subset_span ⟨l, rfl⟩))
  have p n := apart_prod.1 ((coe_apart.2 (p.apply l)).apply n)
  exact acts_mem R X (le m) (lat_le m) (by simp [t]) (fun n => (p n).1) fun n => (p n).2

theorem rk_reached (X : Expansion T b) (t : (c : L) ∈ T.tame) (p : c ⫫ T.frame) (mem : ∀ n < w, .single n c ∈ J)
    (stab : ∀ v ∈ J, (entire L).ofConst X.q • v ∈ J)
    (ker : ∀ φ, .X ^ N ∣ expand X φ → Rk ((Const L)ᵐᵒᵖ ∙ (X.q • φ)) (zeros T c) = 0) :
    Rk (columns L w) ((T.sections J).comap (DistribSMul.toLinearMap _ _ X.q)) ≤ Rk (columns L w) ((reached X w N J).comap (expands X)) := by
  let K := (Submodule.pi univ fun _ => img (.X ^ N : (Const L)⟦X⟧)).comap (expands X)
  have zero : K ⊓ columns L w ≤ (Rk.closure (T.sections J)).comap (DistribSMul.toLinearMap _ _ X.q) := fun d m => by
    have : X.q • d = ∑ n ∈ .range w, Pi.single n (X.q • d n) := funext fun n => by simp +contextual [mem_columns.1 m.2]
    change X.q • d ∈ Rk.closure _
    rw [this]
    refine sum_mem fun n l => (Rk.closure_comap (LinearMap.single (Const L)ᵐᵒᵖ (fun _ => Poly (Const L)) n) _).le ?_
    refine Rk.closure_mono (Submodule.span_le.2 ?_) (Rk.le_closure_iff.2 (ker _ (mem_img.1 (m.1 n trivial))) (Submodule.mem_span_singleton_self _))
    rintro ψ ⟨k, a, φ, h, e⟩
    refine Submodule.subset_span ⟨k, fun i => .single n (c * a i), φ, fun i => by simpa [-Finsupp.single_mul] using J.smul_mem (op (a i)) (mem n (by simpa using l)),
      fun i r => ?_, fun r => ?_⟩ <;> obtain rfl | ne := eq_or_ne r n
    · rw [Finsupp.single_eq_same]; exact ⟨mul_mem t (h i).1, mul_apart p (h i).2⟩
    · simp [ne]
    · simpa using e
    · exact (congrArg T.Vanishes (by ext; simp [ne])).mp T.vanishing.zero_mem
  refine (Rk.closure_right ..).ge.trans ((Rk.anti_right ?_).trans (Rk.inf_self ..).le)
  refine le_trans ?_ ((Rk.closure_mono (X := T.sections J ⊓ columns L w ⊔ K ⊓ columns L w)
    (sup_le ?_ (zero.trans (Rk.closure_comap ..).ge))).trans (Rk.closed_closure _).closure_eq.le)
  · rw [sup_inf_assoc_of_le _ inf_le_right |>.symm, Rk.closure_inf]
    refine inf_le_inf (fun d m => ?_) (Rk.le_closure _)
    have := isLimitOfCombinations_iff.1 (one_smul (Const L)⟦X⟧ᵐᵒᵖ (expands X d) ▸ m 1)
    refine Rk.closure_mono ?_ ((Rk.closure_comap (toDn (expands X)) _).ge this)
    intro d m
    obtain ⟨x, s, y, k, e⟩ := Submodule.mem_sup.1 m
    obtain ⟨x, i, rfl⟩ := ((T.sections J ⊓ columns L w).map (toDn (expands X))).span_eq.le s
    exact Submodule.mem_sup.2 ⟨x, i, d - x, show toDn (expands X) (d - x) ∈ dn _ by rwa [map_sub, ← e, add_sub_cancel_left], by simp⟩
  · exact fun d m => Rk.le_closure _ (mul_mem_sections (X.lies.of_frame X.apart.symm).symm stab m.1)

theorem SRk_mul_act_sup_X_pow_le (X : Line L) {p : Entire L} {ε} (l : ‖(1 - p : L)‖ ≤ ε) (s : (Const L)⟦X⟧) :
    SRk (img s ⊔ img (PowerSeries.X ^ N)) (img (s * X.act p) ⊔ img (PowerSeries.X ^ N)) ≤ N * .ofReal ε := by
  obtain ⟨q, u, w, r, e⟩ := small_iff (a := 1 - p) |>.2 l
  obtain ⟨g, a⟩ := exists_apart_copy q X.act
  obtain ⟨u, w, e⟩ := Small.through (p := g • q) ⟨q, u, w, le_rfl, e⟩ (by simp)
  have : s ∈ img (s * X.act u * .C (g • q)) ⊔ img (s * X.act p) := mem_img_sup_img.2 ⟨X.act w, 1, by
    simp only [mul_assoc s, ← X.const _ a, ← map_mul, ← e]; simp [mul_sub]⟩
  grw [SRk.mono_left (sup_le_sup_right (img_le.2 this) _), sup_assoc, SRk.sup_self, ← smul_img (s * X.act u),
    SRk.anti_right (le_sup_of_le_right (RIdeal.smul_le.2 (mul_mem_pow (s * X.act u)))), SRk.smul_le, seriesRank_C_X_pow, rank_smul, r]

theorem lower (R : Rules α κ) (X : Expansion R.T b) (h : B.adj.FitsInside C P) (one : B.mass ≤ 1) (mild : ∀ w, Mild R.T B w ∧ Mild R.T C w)
    (t : (c : L) ∈ R.tame) (p : c ⫫ R.frame) (q : X.q ⫫ c) (ker : ∀ φ, .X ^ N ∣ expand X φ → Rk ((Const L)ᵐᵒᵖ ∙ (X.q • φ)) (zeros R.T c) = 0)
    {f} (m : f ∈ R.T.ideal P) (d : f ⫫ R.swap • R.frame) {ε : ℝ} (o : 0 < ε) : ∀ᶠ w in atTop,
      .ofReal ‖X.q‖ * R.T.colength w (R.T.lat B w ⊔ R.T.lat C w ⊔ .span _ ((Finsupp.single · c) '' Iio w)) ≤
        .ofReal B.mass * SRk ⊤ (img (X.act (diag f)) ⊔ img (PowerSeries.X ^ N)) + N * .ofReal ε := by
  filter_upwards [eventually_near R h one m d o, eventually_gt_atTop 0] with w near pos
  replace d := NHom.apart diag d
  generalize diag f = a at near d
  obtain ⟨e, ⟨i, r⟩, k⟩ := (apart_unit (z := (X.act, a))).symm.exists_fresh (exists_idempotent (Const L) B.mass_nonneg one) (by simp +contextual [← smul_mul'])
  rw [apart_prod] at k
  obtain ⟨j, ι, jet, -, off⟩ := exists_jet' i r pos d.symm k.2
  set J := R.T.lat B w ⊔ R.T.lat C w ⊔ .span _ ((Finsupp.single · c) '' Iio w)
  have stab (x : Const L) (p : x ⫫ (R.swap • R.frame, c)) : ∀ v ∈ J, (entire L).ofConst x • v ∈ J := by
    replace p := apart_prod.1 (NHom.apart (entire L).ofConst p)
    refine mul_mem_sup (mul_mem_sup (fun _ => mul_mem_lat p.1) fun _ => mul_mem_lat p.1) ?_
    refine fun v m => Submodule.mem_comap.1 (Submodule.span_le (p := .comap (DistribSMul.toLinearMap (Entire L)ᵐᵒᵖ _ ((entire L).ofConst x)) _) |>.2 ?_ m)
    rintro _ ⟨n, l, rfl⟩
    exact Submodule.mem_comap.2 <| (congrArg (· ∈ _) (by simp [p.2.comm.eq, -Finsupp.single_mul])).mp
      (Submodule.smul_mem _ (op ((entire L).ofConst x)) (Submodule.subset_span (mem_image_of_mem (Finsupp.single · c) l)))
  have fresh := apart_prod.2 ⟨(X.lies.of_frame X.apart'.symm).symm, q⟩
  have le : R.T.lat B w ⊔ R.T.lat C w ≤ (reached X w N J).comap (acts X) :=
    sup_le ((mild w).1.le_reached X (le_sup_left.trans le_sup_left)) ((mild w).2.le_reached X (le_sup_right.trans le_sup_left))
  grw [← rk_scale X stab fresh, rk_reached (J := J) X t p (fun n l => Submodule.mem_sup_right (Submodule.subset_span (mem_image_of_mem (Finsupp.single · c) (mem_Iio.2 l))))
    (stab _ fresh) ker]
  let ℓ : (Const L)⟦X⟧ →ₗ[(Const L)⟦X⟧ᵐᵒᵖ] (ℕ → (Const L)⟦X⟧) := .pi fun n => DistribSMul.toLinearMap _ _ (X.act (ι n))
  have val x : ℓ (X.act x) = acts X (op x • ι) := funext fun _ => (map_mul X.act ..).symm
  obtain ⟨u, l, mem⟩ := near ι jet.mem
  refine (rk_comap_le (X := (img (X.act ((entire L).ofConst e))).map ℓ ⊔ reached X w N J) _ fun d m => ?_).trans ?_
  · have : expands X d = ∑ n ∈ .range w, op (expand X (d n)) • acts X (.single n 1) := funext fun n => by
      simp +contextual [expands, acts, Finsupp.single_apply, apply_ite X.act, mem_columns.1 m]
    refine this ▸ sum_mem fun n l => Submodule.smul_mem _ _ (Submodule.mem_sup.2
      ⟨ℓ (X.act (dot j (.single n 1))), Submodule.mem_map_of_mem ?_, _, le (Submodule.mem_sup_left (mem_lat.2
        ⟨jet.sub (single_mem (Finset.mem_range.1 l) 1), sub_mem (single_mem (Finset.mem_range.1 l) 1) (Submodule.smul_mem _ _ jet.mem)⟩)), ?_⟩)
    · rw [← jet.left, map_mul]; exact mul_mem_img _ _
    · rw [val, map_sub, add_sub_cancel]
  have : img (X.act a * X.act u) ⊔ img (.X ^ N) ≤ (reached X w N J).comap ℓ := by
    refine sup_le (img_le.2 ?_) fun s m x => .of_ideal fun n _ => RIdeal.mul_mem (mul_mem_pow _ _ m) _
    rw [Submodule.mem_comap, ← map_mul, val, ← op_smul_op_smul, show op a • ι = a • ι from Finsupp.ext fun n => ((coe_apart.2 off).apply n).comm]
    exact le mem
  grw [SRk.sup_self, SRk.map_left, SRk.anti_right this, SRk.triangle _ (img (X.act a) ⊔ img (PowerSeries.X ^ N)), SRk_mul_act_sup_X_pow_le X.toLine l, X.const e k.1,
    SRk_C_eq_norm_mul_corank (z := X.act a) (fun x p => RIdeal.mem_stab_sup (Series.C_apart₁ p).comm.mem_stab (mul_mem_pow _)) (Act.apply_apart k.1.symm k.2.symm).symm, r]

end QuaternionForms.Global.Charts.Bounds
