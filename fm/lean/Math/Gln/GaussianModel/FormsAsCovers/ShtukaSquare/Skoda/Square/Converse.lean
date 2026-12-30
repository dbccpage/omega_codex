import Gln.GaussianModel.FormsAsCovers.ShtukaSquare.Skoda.Square.Main

noncomputable section
namespace FormsAsCovers.Blur.Skoda
open Grand Grand.Place GaussianFoundations.Laurent QuaternionForms Filter Topology MeasureTheory Diagonal
open GaussianFoundations GaussianFoundations.Galois
open Grand.Variety (late Consts)
open scoped ENNReal Pointwise

theorem lintegral_sub_mean_le {X : Type} [MeasurableSpace X] {μ : Measure X} {E : X → Type} [∀ x, VField (E x)] {b : ∀ x, E x} {c β σ : ℕ → ∀ x, E x} {k : ℕ → ℕ} {w : X → ℝ}
    {r : ℝ≥0∞} (grow : Tendsto k atTop atTop) (laws : ∀ i, LawMeasurable (σ i)) (zeros : ∀ i, ∫⁻ x, QuaternionForms.len (σ i x) ∂μ ≤ r * k i)
    (pow : ∀ᵐ x ∂μ, HasMean (b x) ∧ ∀ n, IsPow (b x) n (c n x)) (near : ∀ i, ∀ᵐ x ∂μ, ‖c (k i) x * σ i x - β i x‖ ≤ 1 / 4 ∧ (k i * w x : ℝ) ≤ v (β i x)) :
    ∫⁻ x, .ofReal ((w x - QuaternionForms.mean (b x)) / 2) ∂μ ≤ r := by
  refine le_trans (lintegral_mono_ae ?_) ((lintegral_liminf_le (u := atTop) fun i => (laws i).len.mul_const (k i : ℝ≥0∞)⁻¹).trans <| liminf_le_of_frequently_le' <|
    .of_forall fun i => (lintegral_mul_const _ (laws i).len).trans_le (ENNReal.div_le_of_le_mul (zeros i)))
  filter_upwards [pow, ae_all_iff.2 near] with x pow near
  refine ENNReal.le_of_forall_nnreal_lt fun s l => le_liminf_of_le (h := ?_)
  have t := tendsto_rks_isPow_one pow.2 pow.1 (s := w x - 2 * s) (by linarith [ENNReal.coe_lt_ofReal.1 l])
  filter_upwards [grow.eventually (t.eventually_const_le (u := 3 / 4) (by norm_num)), grow.eventually_ne_atTop 0] with i big z
  refine (ENNReal.le_div_iff_mul_le (.inl (by simpa)) (by simp)).2 ?_
  by_cases f : QuaternionForms.len (σ i x) = ∞
  · simp [f]
  have u := isUnit_of_len f
  have a := (abs_le.1 ((abs_rks_sub_le (k i * (w x - 2 * s)) ..).trans ((rks_le_rank ..).trans ((rank_sub_fraction u).trans_le (near i).1)))).2
  have m := rks_mul_le_of_left (near i).2 (k i * (w x - 2 * s)) (Ring.inverse (σ i x))
  rw [show k i * (w x - 2 * s) - k i * w x = -(2 * s * k i : ℝ) by ring] at m
  grw [← Valued.LengthLaw.pole_inverse u, ← trimPole_le_pole (ε := 0) (a := Ring.inverse (σ i x)) (by simp), ← le_trimPole (t := 2 * s * k i) (by positivity),
    ← show 2⁻¹ ≤ rks (-(2 * s * k i)) (Ring.inverse (σ i x)) - 0 by linarith, show (2 * s * k i * 2⁻¹ : ℝ) = s * k i by ring]
  simp [ENNReal.ofReal_mul]

variable {L : GaussianFoundations.Lin} [World L] [Arith L] {n : ℕ} [HasField n] [NeZero n] {S : Square L n} {𝓖 : Setting L n} {D : ℝ × ℝ} {t ε : ℝ}
  {K : Type} [OpField K] [Consts K S.F] (h : Facts S 𝓖 K)
include h

theorem Facts.eventually_lt {A : Set S.R} {x : ℕ → S.R} (le : A ⊆ S.sec D) (mem : ∀ i, x i ∈ S.sec D) (lim : ∀ᶠ k in Model.slow, Model.along k x ∈ A) (p : 0 < t) (e : 0 < ε) :
    ∀ᶠ i in late, S.G (S.im (x i) (t, t)) (⨆ f ∈ A, S.im f (t, t)) < .ofReal ε := by
  have all : ⨆ f ∈ A, S.im f (t, t) ≤ S.Γ (D + (t, t)) := iSup₂_le fun _ m => im_le (le m)
  have fin {X Y} (l : X ≤ S.Γ (D + (t, t))) : S.G X Y ≠ ∞ := ne_top_of_le_ne_top (S.finite _) (S.G.mono l bot_le)
  obtain ⟨Z, l, fg, near⟩ := S.G.exists_fg_near (fin (Y := ⊥) all) (ENNReal.ofReal_pos.2 (half_pos e)).ne'
  obtain ⟨T, l⟩ := ((Submodule.fg_iff_compact _).1 fg).exists_finset_of_le_iSup (fun f : A => S.im f (t, t)) (l.trans_eq iSup_subtype')
  obtain ⟨Y, hY⟩ : ∃ Y, ⨆ f : T, S.im f.1 (t, t) = Y := ⟨_, rfl⟩
  have sub : Y ≤ ⨆ f ∈ A, S.im f (t, t) := hY ▸ iSup_le fun f => le_iSup₂_of_le _ f.1.2 le_rfl
  obtain ⟨k, m, same, lim⟩ := (lim.and <| (eventually_all.2 fun f : T => Model.along_const f.1.1).and <|
    h.lim_len (ι := Option T) (x := (·.elim x fun f _ => f.1)) p (Option.forall.2 ⟨mem, fun f _ => le f.1.2⟩)).exists
  have sum {s} (m : s ∈ S.sec D) : (S.G (S.im s (t, t) ⊔ Y) ⊥).toReal = (S.G Y ⊥).toReal + (S.G (S.im s (t, t)) Y).toReal := by
    rw [sup_comm, S.G.sup_left, sup_bot_eq, ENNReal.toReal_add (fin (sub.trans all)) (fin (im_le m))]
  simp only [iSup_option, Option.elim, same, hY, sum (mem _), sum (le m)] at lim
  have small : S.G (S.im (Model.along k x) (t, t)) Y < .ofReal ε :=
    ((S.G.mono (le_iSup₂_of_le _ m le_rfl) (sup_le (l.trans_eq (iSup_subtype'.trans hY)) bot_le)).trans_lt near).trans_le (by gcongr; linarith)
  filter_upwards [lim.eventually_lt_const ((add_lt_add_iff_left _).2 (ENNReal.toReal_lt_of_lt_ofReal small))] with i l
  exact (S.G.anti_right sub).trans_lt ((ENNReal.lt_ofReal_iff_toReal_lt (fin (im_le (mem i)))).2 (lt_of_add_lt_add_left l))

theorem Places.ae_isPow (P : Places S 𝓖) {s} (m : s ∈ S.sec D) {c} {k : ℕ} (p : IsPow (S.theta (-D) * s) k c) :
    ∀ᵐ x ∂P.μ, IsPow (P.val x (S.theta (-D) * s)) k (P.val x c) := by
  have f := isFiltration_sec S
  induction p with
  | zero => exact .of_forall fun x => P.one x ▸ .zero
  | succ g p o ih =>
    filter_upwards [ih, P.mul (f.isFunction (f.has_pow (θ := 0) h (has_of_mem m) p)) (b := g • (S.theta (-D) * s)) (by simpa using isFunction_of_mem (S.copy_mem g m))] with x i e
    rw [e, P.copy]
    exact i.succ g (P.copy x g _ ▸ ((o.of fun g e => by rw [← P.copy, e]).symm.of fun g e => by rw [← P.copy, e]).symm)

theorem Facts.converse : Converse S 𝓖 := fun 𝔞 f onto D b mem u fr lim P w mw low => by
  have all := isFiltration_sec S
  obtain ⟨C, C0, mod⟩ := P.moderate
  have has : Has (fun _ D => S.sec D) 0 D (S.theta (-D) * b) := has_of_mem mem
  have pow (k : ℕ) : standardTensorPower fr k (S.theta (-D) * b) = S.theta (-((k : ℝ) • D)) * standardTensorPower fr k b := by rw [map_mul, tensorPow_theta, smul_neg]
  have sec (k : ℕ) : standardTensorPower fr k b ∈ S.sec ((k : ℝ) • D) := by simpa only [Has, pow, theta_mul, add_neg_cancel, theta_zero, one_mul] using! all.has_pow h has (isPow_tensorPower fr k _)
  have term (k : ℕ) : S.term fr b 1 k = UltraPower.map late (S.root k) (standardTensorPower fr k b) := by
    rw [Square.term, one_mul, Nat.floor_natCast]; exact (map_tensorPower fr (UltraPower.map late (S.root k)).toNHom).symm
  have mean : ∀ᵐ x ∂P.μ, HasMean (P.val x (S.theta (-D) * b)) := by
    have k := mod ‖D‖ (norm_nonneg _) _ (all.has_mono has le_rfl (D' := (‖D‖, ‖D‖)) ⟨(le_abs_self _).trans (norm_fst_le D), (le_abs_self _).trans (norm_snd_le D)⟩)
    rw [theta_mul (-_), neg_add_cancel, theta_zero, one_mul] at k
    filter_upwards [k.1, ae_lt_top (P.measurable _).len (ne_top_of_le_ne_top ENNReal.ofReal_ne_top (k.2 ((isUnit_theta _).mul ((isUnit_theta _).mul u))))] with x a b
    exact ⟨b.ne, Valued.LengthLaw.pole_ne_top a⟩
  have same {x y : ℕ → S.F} (e : ∀ᶠ i in late, x i = y i) : UltraPower.mk late x = .mk late y := by
    rw [← sub_eq_zero, ← map_sub, ← norm_eq_zero]
    exact tendsto_nhds_unique (UltraPower.tendsto_rank late (x - y)) (tendsto_nhds_of_eventually_eq (e.mono fun _ e => by simp [e]))
  have key {t} (p : 0 < t) : ∫⁻ x, .ofReal ((w x - C * t - QuaternionForms.mean (P.val x (S.theta (-D) * b))) / 2) ∂P.μ ≤ .ofReal (C * t) := by
    have vol := S.vol_pos
    have near := h.eventually_lt (x := fun k => if k = 0 then 0 else S.term fr b 1 k) (f.le 1 D)
      (fun k => iteInduction (fun _ => zero_mem _) fun z => term k ▸ inv_smul_smul₀ (Nat.cast_ne_zero (R := ℝ) |>.2 z) D ▸ S.root_mem z (sec k)) (by
        filter_upwards [lim, Model.eventually_slow (p := fun k _ => k ≠ 0) (Nat.hyperfilter_le_atTop ((eventually_ne_atTop 0).mono fun _ z => .of_forall fun _ => z))] with k m z
        convert m using 1
        exact same (z.mono fun m z => congrArg (fun a : S.R => (UltraPower.mk_surjective late a).choose m) (ite_eq_right z))) p (ε := 1 / 4 * (S.vol * (t * t) ^ S.d)) (by positivity)
    obtain ⟨k, mono, near⟩ := extraction_of_frequently_atTop ((near.frequently.filter_mono Nat.hyperfilter_le_atTop).and_eventually (eventually_ne_atTop 0))
    have (i : ℕ) : ∃ σ ∈ S.sec (k i * t, k i * t), IsUnit σ ∧ ∃ β, ∀ᵐ x ∂P.μ, ‖P.val x (standardTensorPower fr (k i) (S.theta (-D) * b)) *
        P.val x (S.theta (-(k i * t, k i * t)) * σ) - P.val x β‖ ≤ 1 / 4 ∧ (k i * (w x - C * t) : ℝ) ≤ v (P.val x β) := by
      obtain ⟨l, z⟩ := near i
      generalize k i = k at l z
      obtain ⟨σ, m, u, β, span, l⟩ := h.exists_fraction (ε := 1 / 4) p (by rwa [S.len_eq p p, ← ENNReal.ofReal_mul (by simp)])
      obtain ⟨σ, m', rfl⟩ := onto k z _ _ _ (f.zero _ m)
      replace m : σ ∈ S.sec (k * t, k * t) := f.le _ _ m'
      obtain ⟨R, hR⟩ := h.exists_functions
      let _ := h.field
      obtain ⟨β, rfl, n, a⟩ : ∃ β', UltraPower.map late (S.root k) (S.theta ((k : ℝ) • D + (k * t, k * t)) * β') = β ∧ β' ∈ R ∧
          ∀ᵐ x ∂P.μ, (k * (w x - C * t) : ℝ) ≤ v (P.val x β') := by
        clear l
        induction span using AddSubmonoid.closure_induction with
        | zero => exact ⟨0, by simp, zero_mem R, (P.rank_le ((hR _).1 (zero_mem R))).mono fun x l => by simp [show P.val x 0 = 0 by simpa using l]⟩
        | add _ _ _ _ hx hy =>
          obtain ⟨⟨x, rfl, a, l⟩, y, rfl, b, l'⟩ := And.intro hx hy
          exact ⟨x + y, by simp [mul_add], add_mem a b, by filter_upwards [l, l', P.add ((hR _).1 a) ((hR _).1 b)] with _ l l' e using e ▸ le_v_add l l'⟩
        | mem _ x =>
          obtain ⟨x, a₀, y, b₀, rfl⟩ := x
          obtain ⟨x, a, rfl⟩ := onto k z _ _ _ a₀
          obtain ⟨y, b, rfl⟩ := onto k z _ _ _ (f.zero _ b₀)
          have a' := isFunction_of_mem (f.le _ _ a)
          have b' := isFunction_of_mem (D := (k * t, k * t)) (f.le _ _ b)
          refine ⟨_, ?_, mul_mem ((hR _).2 a') ((hR _).2 b'), ?_⟩
          · rw [(commute_theta _ x).symm.mul_mul_mul_comm, ← theta_add, theta_mul, ← neg_add, add_neg_cancel, theta_zero, one_mul, map_mul]
          · filter_upwards [low k (by simp) x (by simpa using a), (mod (k * t) (by positivity) y (f.le _ _ b)).1, P.mul a' b'] with _ l l' e
            exact e ▸ le_v_mul_of_le l l' (by linarith)
      have a' := pow k ▸ isFunction_of_mem (sec k)
      have b' := isFunction_of_mem m
      have c' := (hR _).1 (sub_mem (mul_mem ((hR _).2 a') ((hR _).2 b')) n)
      refine ⟨σ, m, (SubAux.isUnit_map _).1 u, β, ?_⟩
      filter_upwards [a, P.mul a' b', P.add c' ((hR _).1 n), P.rank_le c'] with x a e e' r
      rw [← e, sub_eq_of_eq_add (sub_add_cancel _ β ▸ e')]
      refine ⟨r.trans (le_of_eq_of_le ?_ l), a⟩
      rw [ite_eq_right z, term, ← map_mul, ← map_sub, OpHom.rank_map, ← rank_unit_mul (isUnit_theta ((k : ℝ) • D + (k * t, k * t))), mul_sub, pow,
        (commute_theta _ (standardTensorPower fr k b)).symm.mul_mul_mul_comm, ← theta_add, theta_mul, ← neg_add, add_neg_cancel, theta_zero, one_mul]
    choose σ m u β near using this
    exact lintegral_sub_mean_le (c := fun n x => P.val x (standardTensorPower fr n (S.theta (-D) * b))) mono.tendsto_atTop (fun _ => P.measurable _)
      (fun i => ((mod _ (by positivity) _ (m i)).2 (u i)).trans_eq (by rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul' (by simp)]; congr 1; ring))
      (mean.and (ae_all_iff.2 fun _ => Places.ae_isPow h P mem (isPow_tensorPower ..))) near
  have zero : ∫⁻ x, .ofReal ((w x - QuaternionForms.mean (P.val x (S.theta (-D) * b))) / 2) ∂P.μ ≤ 0 := ENNReal.le_of_forall_pos_le_add fun ε e _ => by
    have k := key (t := ε / 2 / C) (by positivity)
    rw [mul_div_cancel₀ _ C0.ne'] at k
    refine (lintegral_mono fun x => (ENNReal.ofReal_le_ofReal ?_).trans ENNReal.ofReal_add_le).trans
      ((lintegral_add_right _ (measurable_const (a := .ofReal (ε / 2)))).trans_le ((add_le_add k le_rfl).trans ?_))
    · linarith [ε.coe_nonneg]
    · rw [lintegral_const, measure_univ, mul_one, ← ENNReal.ofReal_add (by positivity) (by positivity)]; simp
  filter_upwards [(lintegral_eq_zero_iff ((mw.fun_sub (P.measurable _).mean).div_const 2).ennreal_ofReal).1 (bot_unique zero)] with x l
  linarith [ENNReal.ofReal_eq_zero.1 l]

end FormsAsCovers.Blur.Skoda
