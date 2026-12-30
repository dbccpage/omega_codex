import Gln.GaussianModel.Varieties.Fibre.Generic.SheafCombinations
import Gln.GaussianModel.Varieties.Fibre.FormalJets.GraphIdealPowers

noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace GaussianVarieties.Fibre.Generic
open Filter Topology GaussianCohomology GaussianFoundations.Laurent RamanujanBound Contract Weil Module Finsupp CategoryTheory MonoidalCategory
open CartesianMonoidalCategory hiding lift

variable {A F R : Type} [CommRing A] [IsDomain A] [IsPrincipalIdealRing A] [Algebra A Qbar] [Flat A Qbar] [OpField F] [Algebra Qbar F] [OpField R] [Algebra Qbar R]
  {P : Factor} {m a i : ℕ} {X : Variety A} [e : Embedded X (P.power m)] [Jets.Base X] (σ : Equiv.Perm (Fin m))

variable (P) in
def perm : Fibre.power P m ⟶ Fibre.power P m := ((isPower_proj P _).2 (proj P <| σ ·)).choose

@[simp] theorem perm_proj (k) : perm P σ ≫ proj P k = proj P (σ k) := congrFun ((isPower_proj P _).2 (proj P <| σ ·)).choose_spec k
@[simp] theorem perm_one : perm P 1 = 𝟙 (Fibre.power P m) := (isPower_proj P _).1 (by simp)

instance : (Fibre.power P m).Moving := ⟨fun _ => rfl⟩

@[simp] theorem dim_power : (Fibre.power P m).dim = m * P.d := by simp [Obj.dim]

variable (P m) in
abbrev square : Obj := Fibre.power P m ⊗ Fibre.power P m

variable (P) in
abbrev graph : Fibre.power P m ⟶ square P m := CartesianMonoidalCategory.lift (𝟙 _) (perm P σ⁻¹)

instance : (square P m).var.Homog ((Fibre.power P m).e.graph 1 σ) :=
  inferInstanceAs (Variety.Homog ((Fibre.power P m).var.prod (Fibre.power P m).var) ((Fibre.power P m).e.graph 1 σ))
instance (n : ℕ) : (square P m).var.Homog ((Fibre.power P m).e.graph 1 σ ^ n) :=
  inferInstanceAs (Variety.Homog ((Fibre.power P m).var.prod (Fibre.power P m).var) ((Fibre.power P m).e.graph 1 σ ^ n))

theorem perm_val (i j) : (perm P σ⁻¹).map.ring (((Fibre.power P m).e.system (σ i)).val j) = ((Fibre.power P m).e.system i).val j ^ 1 := by
  rw [pow_one, ← (isBlock_proj P (σ i)).val () j j rfl, ← (isBlock_proj P i).val () j j rfl]
  exact congrArg (Weil.form · j) (show perm P σ⁻¹ ≫ proj P (σ i) = proj P i by simp)

theorem graph_le : (Fibre.power P m).e.graph 1 σ ≤ (graph P σ).map.imageIdeal := Embedded.graph_le _ (perm_val σ)

theorem ord_graph (n : ℕ) : ClassSpace.ord R ((square P m).var.O.sub ((graph P σ).map.imageIdeal ^ n)) = .ord R (Variety.O (.prod _ _) |>.sub ((Fibre.power P m).e.graph 1 σ ^ n)) := by
  have k := perm_val (P := P) σ
  have {Y : Variety Qbar} [Y.Projective] (I J : Ideal Y.A) [Y.Homog I] [Y.Homog J] (l : I ≤ J) (h : ∀ x : Y.Point, I.map (algebraMap _ x.Ring) = J.map (algebraMap _ x.Ring)) :
      ClassSpace.ord R (Y.O.sub (J ^ n)) = .ord R (Y.O.sub (I ^ n)) := .symm <| ClassSpace.ord_of_isoOn ⟨Submodule.inclusion (Ideal.pow_right_mono l n), id⟩ <|
    isoOn_of_deg _ (fun _ _ _ z => Subtype.ext congr($z.1)) fun x _ v _ =>
      have ⟨u, o, m⟩ := (IsLocalization.algebraMap_mem_map_algebraMap_iff x.ideal.primeCompl x.Ring (I ^ n) v.1).1 (by
        rw [Ideal.map_pow, h, ← Ideal.map_pow]; exact Ideal.mem_map_of_mem _ v.2)
      ⟨u, o, ⟨_, m⟩, rfl⟩
  exact this _ _ (Embedded.graph_le _ k) (map_of_near (Embedded.graph_le _ k) fun x _ => Embedded.exists_mul_mem_graph _ k x)

theorem lift_graph (n : ℕ) : lift (e' := (square P m).e) R _ ((X.prod X).O.sub (e.graph 1 σ ^ n)) = .ord R ((square P m).var.O.sub ((graph P σ).map.imageIdeal ^ n)) :=
  have ⟨u, b⟩ := exists_pull_ideal (e.graph 1 σ ^ n) ((Fibre.power P m).e.graph 1 σ ^ n) ((Ideal.map_pow ..).trans (congrArg (· ^ n) (e.map_graph ..)))
  (ClassSpace.ord_of_isoOn u (.of_bijective b)).trans (ord_graph σ n).symm

variable {s : Fin m ⊕ Fin m → ℕ} (pos : ∀ k, 0 < s k) (one : ∃ k, s k = 1) {c : ℝ} {t : Fin m → ℝ}

include pos one in
theorem iInf_units (n : ℕ) : ⨅ k, (n • s) k = n :=
  have ⟨k, o⟩ := one; IsLeast.csInf_eq ⟨⟨k, by simp [o]⟩, Set.forall_mem_range.2 fun k => Nat.le_mul_of_pos_right n (pos k)⟩

include pos in
theorem exists_degree (le : ∀ k, t k ≤ i) {b} (l : a + i ≤ b) (n : ℕ) : ∃ v, (∀ k, a * n ≤ v k) ∧ v + Sum.elim (fun k => ⌈t k * n⌉₊) 0 = b • n • s :=
  have (k : Fin m ⊕ Fin m) : a * n + Sum.elim (fun k => ⌈t k * n⌉₊) 0 k ≤ b * (n * s k) := by
    grw [← l, ← Nat.le_mul_of_pos_right n (pos k), add_mul]
    cases k <;> simp; grw [le]
  ⟨_, fun k => Nat.le_sub_of_add_le (this k), funext fun k => Nat.sub_add_cancel (le_add_self.trans (this k))⟩

instance (n) : (X.prod X).Homog (Ord.graphIdeal X σ c t n) :=
  have : (X.prod X).Homog (.span {∏ k, (e.two.system (.inl k)).val 0 ^ ⌈t k * n⌉₊}) := Variety.homog_span _ fun _ h =>
    h ▸ ⟨_, SetLike.prod_mem_graded _ _ _ fun k _ => Variety.pow_mem _ ((e.two.system _).mem 0) _⟩
  inferInstanceAs (Variety.Homog _ (_ * _))

variable [IsHard (lin R)] [AlgClosed R] (γ : Germs F R)

variable (X i) in
include γ in
theorem eventually_cut : ∀ᶠ a in atTop, ∀ s : _ → ℕ, (∀ k, 0 < s k) → (∃ k, s k = 1) → ∀ σ, ∀ c ∈ Set.Icc (0 : ℝ) 1, ∀ t : _ → ℝ, (∀ k, t k ≤ i) →
    (Ord.ideal fun u => Ord.graphIdeal X σ c t (⨅ k, u k)).Cut s a := by
  obtain ⟨w, wide⟩ := exists_wide (P := P) (m := m) (Fibre.power P m).var
  filter_upwards [eventually_forall_ge_atTop.2 (eventually_all.2 fun σ : Equiv.Perm (Fin m) => eventually_marks γ (perm P σ⁻¹) i), eventually_ge_atTop (w + i)]
    with a h big s pos one σ c k t le
  refine cut_of (Y := (square P m).var) (e' := (square P m).e) _ fun b l ε p => (h b l σ s pos c k (Sum.elim t 0) (Sum.rec le fun _ => i.cast_nonneg) ε p).imp fun T h =>
    ⟨h.1, (h.2.and (eventually_gt_atTop 0)).mono fun n ⟨⟨sub, h⟩, o⟩ => ?_⟩
  obtain ⟨v, high, add⟩ := exists_degree pos le (big.trans l) n
  replace add : v + (⌈Sum.elim t 0 · * n⌉₊) = b • n • s := add ▸ congrArg _ (funext (by simp))
  rw [iInf_units pos one, show Ideal.map _ _ = .span {monomial (square P m).var (⌈Sum.elim t 0 · * n⌉₊)} * (show Ideal (square P m).var.A from (Fibre.power P m).e.graph 1 σ) ^ ⌈c * n⌉₊ from ?_]
  swap
  · rw [Ord.graphIdeal, Ideal.map_mul, Ideal.map_pow, Ideal.map_span, Set.image_singleton, map_prod]
    refine congrArg₂ (Ideal.span {·} * · ^ _) (.trans ?_ (Fintype.prod_sum_type _).symm) (e.map_graph ..)
    simp [-Embedded.two_inl]
  refine ⟨le_trans (Ideal.mul_mono_right (Ideal.pow_right_mono (graph_le σ) _)) sub, (h v add).trans (add_le_add ?_ (mul_le_mul_of_nonneg_left ?_ p.le))⟩
  · rw [ord_graph]
    refine (chi_ideal (by simpa only [Class.unit_zero, add_zero] using! (wide σ n o _ (Nat.ceil_le.2 (by grw [k.2, one_mul])) v high).2 0)).trans_le (Nat.cast_le.2 ?_)
    exact finrank_monomial (square P m).e _ (funext fun j => by simpa [intCastVector₂] using congr(($add j : ℤ)))
  · rw [Blocks.volAt, units_moving]; unfold Blocks.vol; gcongr with k; exact Nat.cast_le.2 (Nat.le_mul_of_pos_right n (pos k))

theorem has_graph {w} (wide : Wide X w) (gen : General A ((P.power m).prod (P.power m))) (l : w + i ≤ a) (pos : ∀ k, 0 < s k) (one : ∃ k, s k = 1) (k : c ≤ 1)
    (le : ∀ k, t k ∈ Set.Icc 0 (i : ℝ)) : Has (e' := (square P m).e) (Ord.ideal fun u => Ord.graphIdeal X σ c t (⨅ k, u k)) s a γ
      (Λ.line (square P m).var γ (Sum.elim (-t) 0) * Weil.power (graph P σ).map.imageIdeal γ c) := by
  choose v high add using exists_degree pos (le · |>.2) l
  have (n) (o : 0 < n) := wide.models gen σ k t (u := n • s) (v := v n) (b := a) (by rwa [iInf_units pos one]) (by simpa only [iInf_units pos one] using high n)
    (by rw [iInf_units pos one, add])
  refine has_of_lift (Sum.rec (fun _ => rfl) fun _ => rfl) pos (⟨_, this · ·⟩)
    ((γ.limCl_twist (X := (square P m).var) (g := fun i => -intCastVector₂ (Sum.elim (fun k => ⌈t k * γ.n i⌉₊) 0)) ?_).mul (lim_power _ γ c)) fun i => ⟨_, this _ (γ.pos i), ?_⟩
  · rintro (k | k)
    exacts [by simpa [neg_div] using! ((tendsto_nat_ceil_mul_div_atTop (le k).1).comp (tendsto_natCast_atTop_atTop.comp γ.tendsto)).neg, by simp]
  rw [lift_twist, lift_graph, iInf_units pos one, ← ClassSpace.twist_eq_mul, ClassSpace.twist_twist, Embedded.change_unit, ← Class.unit_nsmul, ← add, Class.unit_add, map_neg]
  exact (congrArg (· • _) inv_one).trans ((one_smul ..).trans (congrArg (ClassSpace.twist · _) (add_neg_cancel_right ..).symm))

variable (P m) in
theorem exists_thins : ∃ r, Ord.Thins (m * P.d) r ∧ ∀ σ : Equiv.Perm (Fin m), linearCombination ℝ (1 - Weil.power (graph P σ).map.imageIdeal γ ·) r = Λ.push (graph P σ).map 1 := by
  choose p cont zero eq using fun σ : Equiv.Perm (Fin m) => power_eq γ (graph P σ) (e := m * P.d) (by simp [Obj.dim_tensor])
  let V := Submodule.span ℝ ((fun c => c ^ (m * P.d) • ((1 : ℝ), (p · c))) '' .Ioc 0 1)
  have : (1, (p · 0)) ∈ V := V.closed_of_finiteDimensional.closure_subset (map_mem_closure (f := fun c => ((1 : ℝ), (p · c))) (s := .Ioc 0 1) (by fun_prop) (by simp) fun c m =>
    (V.smul_mem_iff (pow_pos m.1 _).ne').1 (Submodule.subset_span ⟨c, m, rfl⟩))
  obtain ⟨r, k, h⟩ := (mem_span_image_iff_linearCombination ℝ).1 (V.smul_mem (m * P.d).factorial this)
  refine ⟨r, ⟨k, by simpa [linearCombination_apply, Finsupp.sum, Prod.fst_sum] using congr($h.1)⟩, fun σ => .trans ?_ (congr($h.2 σ).trans (zero σ))⟩
  simp only [linearCombination_apply, Finsupp.sum, Prod.snd_sum, Finset.sum_apply]
  exact Finset.sum_congr rfl fun c m => by simp [eq σ c (k m).1]

variable (X i) in
theorem eventually_graph (gen : General A ((P.power m).prod (P.power m))) : ∃ r, Ord.Thins (m * P.d) r ∧ ∀ᶠ a in atTop, ∀ s : _ → ℕ, (∀ k, 0 < s k) → (∃ k, s k = 1) →
    ∀ σ t, (∀ k, t k ∈ Set.Icc 0 (i : ℝ)) → Ord.graph X σ t r ∈ space (e' := (square P m).e) γ _ _ s a ∧
      cls (e' := (square P m).e) γ _ s a (Ord.graph X σ t r) = Λ.line (square P m).var γ (Sum.elim (-t) 0) * Λ.push (graph P σ).map 1 :=
  have ⟨w, wide⟩ := exists_wide X
  (exists_thins P m γ).imp fun r h => ⟨h.1, ((eventually_forall_ge_atTop.2 (eventually_cut i X γ)).and (eventually_ge_atTop (w + i))).mono fun a ⟨cut, l⟩ s pos one σ t le => by
    have H {c} (k : c ≤ 1) := has_graph σ γ wide gen l pos one k le
    have M {c} (k : c ∈ Set.Icc 0 1) : _ ∈ space (e' := (square P m).e) γ _ _ s a := single_mem_supported ℝ 1 ⟨⟨_, H k.2⟩, cut _ (by omega) s pos one σ c k t (le · |>.2), List.forall_mem_nil _⟩
    refine ⟨Submodule.sum_mem _ fun c m => Submodule.smul_mem _ _ (sub_mem (M (by simp)) (M (Set.Ioc_subset_Icc_self (h.1.mem c m)))), h.2 σ ▸ ?_⟩
    exact eq_of_supported (cls γ _ s a ∘ₗ Ord.graph X σ t) (.mulLeft ℝ _ ∘ₗ linearCombination ..) h.1.mem fun c o => by
      refine (congrArg (cls (e' := (square P m).e) γ _ s a) ((linearCombination_single ℝ ..).trans (one_smul ℝ _))).trans ((map_sub ..).trans (congr($((H zero_le_one).cls_eq) - $((H o.2).cls_eq)).trans ?_))
      simp [mul_sub, (lim_power (graph P σ).map.imageIdeal γ 0).unique .one fun _ => ord_top (by simp)]⟩

theorem push_graph_eq : Λ.push (γ := γ) (graph P σ).map 1 =
    ∏ k, (scaled γ).pull (CartesianMonoidalCategory.lift (fst .. ≫ proj P k) (snd .. ≫ proj P (σ k))) ((scaled γ).Δ _) :=
  (push_graph γ _ 1).trans <| (scaledCurve γ).real_injective <| show (scaledCurve γ).real ((scaled γ).pull (fst ..) 1 * (scaled γ).pull _ ((scaled γ).Δ _)) = _ by
    have : (super γ).Δ _ = _ := Super.Δ_power ((normal_scaled γ).super _) (isPower_proj P (m := m)) (by simp)
    simp [this]; rw [← Equiv.prod_comp σ]; simp

theorem line_add {W : Obj} [w : W.Moving] (a b) : Λ.line W.var γ (a + b) = Λ.line W.var γ a * Λ.line W.var γ b := by
  have t {a : ℝ} (o : 0 ≤ a) := (tendsto_nat_ceil_mul_div_atTop o).comp (tendsto_natCast_atTop_atTop.comp γ.tendsto)
  have (a : ℝ) : ∃ g : ℕ → ℤ, Tendsto (fun i => (g i / γ.n i : ℝ)) γ.filter (𝓝 a) :=
    ⟨fun i => ⌈a⁺ * γ.n i⌉₊ - ⌈a⁻ * γ.n i⌉₊, by simpa [sub_div] using (t (posPart_nonneg a)).sub (t (negPart_nonneg a))⟩
  choose g t using this
  have l (a : W.S.ι → ℝ) := γ.limCl_twist (X := W.var) (g := fun i k => g (a k) i) (a := a) (by simp [t])
  exact (γ.limCl_twist (X := W.var) (g := fun i k => g (a k) i + g (b k) i) (by simpa [add_div] using fun k => (t (a k)).add (t (b k)))).unique ((l a).mul (l b)) fun i => by
    rw [← ClassSpace.twist_eq_mul, ClassSpace.twist_twist, ← map_add]; rfl

theorem sum_eq_zero {c : Equiv.Perm (Fin m) → ℝ} (h : perms (scaled γ) (Λ.mult (ω γ P ^ i)) c = 0) (τ : ℝ) : ∑ σ, ∑ j : Fin m → Fin (i + 1),
    (c σ * ∏ k, (-1 : ℝ) ^ (j k).1 * i.choose (j k)) • (Λ.line (square P m).var γ (Sum.elim (-fun k => τ * j k) 0) * Λ.push (graph P σ).map 1) = 0 := by
  let w (k : Fin m) := Λ.ω (square P m).var γ (.inl k)
  have ω (k) : Λ.pull (fst _ (Fibre.power P m) ≫ proj P k).map (ω γ P) = w k := by
    have := γ.limCl_logLine (X := (square P m).var) (g := fun i => γ.n i • Pi.single (Sum.inl k : (square P m).S.ι) 1) (a := Pi.single (Sum.inl k) 1) fun j => by
      by_cases o : j = .inl k <;> simp [(γ.pos _).ne', Pi.single_apply, o]
    refine (((lim_ω γ P).pull _).unique this fun _ => ?_).trans (by simp [Pi.single_apply]; rfl)
    rw [map_smul, ClassSpace.pull_logLine, map_nsmul, ClassSpace.logLine_nsmul]; exact congrArg (_ • ClassSpace.logLine ·) (((isBlock_fst ..).comp (isBlock_proj P k)).deg ())
  have z : (∏ k, w k ^ i) * ∑ σ, c σ • Λ.push (graph P σ).map 1 = 0 := by
    have (x : (scaled γ).A (obj P)) : perms (scaled γ) ((scaled γ).pull (fst ..) x * (scaled γ).pull (CartesianMonoidalCategory.lift (fst .. ≫ 𝟙 _) (snd ..)) ((scaled γ).Δ _)) c =
        (∏ k, (scaled γ).pull (fst .. ≫ proj P k) x) * perms (scaled γ) ((scaled γ).Δ _) c := by simp [perms, Finset.mul_sum, Finset.prod_mul_distrib]
    simp only [← ω, ← map_pow]
    refine (congrArg (_ * ·) (Finset.sum_congr rfl fun σ _ => congrArg (c σ • ·) (push_graph_eq σ γ))).trans ?_
    exact (this _).symm.trans ((congrArg (perms _ · c) (push_graph γ (𝟙 (obj P)) _)).symm.trans h)
  let L : AddChar (Fin m → ℝ) (Λ (square P m).var γ) := ⟨fun t => Λ.line _ γ (Sum.elim t 0), by simp [Λ.line, Finset.sum_range_succ'], fun a b => by
    rw [← line_add]; exact congrArg _ (funext (Sum.rec (fun _ => rfl) fun _ => (add_zero _).symm))⟩
  have dvd (k : Fin m) : w k ∣ -L (Pi.single k (-τ)) + 1 := by
    have : ∑ j, Sum.elim (Pi.single k (-τ)) 0 j • Λ.ω (square P m).var γ j = -τ • w k := (Fintype.sum_sum_type _).trans (by simp [Pi.single_apply, w])
    change _ ∣ -Λ.line (square P m).var γ _ + 1
    erw [Λ.line, this, Finset.sum_range_succ']
    simpa [-neg_smul] using Finset.dvd_sum fun n _ => dvd_smul_of_dvd _ (dvd_pow (dvd_smul_of_dvd (-τ) dvd_rfl) n.succ_ne_zero)
  obtain ⟨y, k⟩ := Finset.prod_dvd_prod_of_dvd (s := .univ) _ _ fun k _ => pow_dvd_pow_of_dvd (dvd k) i
  have (j : Fin m → Fin (i + 1)) : Λ.line (square P m).var γ (Sum.elim (-fun k => τ * j k) 0) = ∏ k, L (Pi.single k (-τ)) ^ (j k).1 := by
    simp only [← L.map_nsmul_eq_pow]
    exact (congrArg L (show _ = ∑ k, (j k).1 • Pi.single k (-τ) from funext (by simp [Pi.single_apply, mul_comm]))).trans (map_prod L.toMonoidHom ..)
  rw [← zero_mul y, ← z, mul_right_comm, ← k, Finset.mul_sum]
  simp only [add_pow, Finset.sum_range, Fintype.prod_sum, Finset.sum_mul, this, neg_pow (L _)]
  exact Finset.sum_congr rfl fun σ _ => Finset.sum_congr rfl fun j _ => by simp [Algebra.smul_def, Finset.prod_mul_distrib]; ring

variable (X) in
theorem eventually_finrank (o : 0 < c) (l : c ≤ 1) : ∀ᶠ d : ℕ in atTop, ∀ s : ℕ, Tendsto (fun i => finrank A (((X.prod X).O.sub (e.graph 1 1 ^ ⌈c * γ.n i⌉₊)).deg
    (e.unit fun _ => d * γ.n i - s, e.unit fun _ => d * γ.n i)) / (γ.n i : ℝ) ^ (2 * (m * P.d))) γ.filter (𝓝 (γ.dim (α := Unit) ((·, 1) '' marks (𝟙 (Fibre.power P m)) c) d)) := by
  obtain ⟨⟨w, wide⟩, cyc, cl⟩ := And.intro (exists_wide X) (cl_marks γ (perm P (m := m) 1⁻¹) c o)
  rw [← perm_one, ← inv_one]
  filter_upwards [eventually_gt_atTop w, (Class.tendsto_const_atTop.comp tendsto_natCast_atTop_atTop).eventually (cyc.eventually_dim (square P m).var)] with d lt k s
  rw [show γ.dim _ d = _ from k, cl]
  have big := (γ.tendsto.eventually_ge_atTop s).mono fun i l => show w * γ.n i + s ≤ d * γ.n i by nlinarith
  refine ((γ.limCl_twist (X := (square P m).var) (g := fun i => intCastVector₂ (Sum.elim (fun _ => d * γ.n i - s) fun _ => d * γ.n i)) ?_).mul (lim_power _ γ c)).chi.congr'
    (big.mono fun i k => congrArg₂ (· / ·) ?_ (by rw [Blocks.volAt, Obj.vol]; simp [Obj.dim_tensor, two_mul]))
  · rintro (j | j)
    swap; · simp [(γ.pos _).ne', Blocks.round]
    exact (((tendsto_const_div_atTop_nhds_zero_nat (s : ℝ)).comp γ.tendsto).const_sub (d : ℝ)).congr'
      (big.mono fun i k => by simp [intCastVector₂, le_add_self.trans k, sub_div, (γ.pos i).ne']) |>.mono_right (by simp [Blocks.round])
  have n := (wide.nice 1 (γ.pos i) (t := ⌈c * γ.n i⌉₊) (Nat.ceil_le.2 (by grw [l, one_mul])) (v := Sum.elim (fun _ => d * γ.n i - s) fun _ => d * γ.n i) (Sum.rec (fun _ => Nat.le_sub_of_add_le k) fun _ => le_self_add.trans k)).left
  have := (n.free (zero_mem _)).2
  convert chi_lift (R := R) (e' := (square P m).e) (n.at (zero_mem _)) using 2
  · rw [map_zero, ClassSpace.twist_zero, lift_twist, lift_graph, Embedded.change_unit, ← ClassSpace.twist_eq_mul]; rfl
  · exact congrArg (fun g => finrank A (((X.prod X).O.sub _).deg g)) (zero_add _).symm

variable [IsHard (lin F)] [AlgClosed F] {γ} [γ.HasModels] {τ : Qbar ≃+* Qbar} {q : ℕ} {φ : F →ₒ[Qbar] F} (P) (h : γ.IsSymmetry τ q φ) (const : ∀ x, φ (γ.const x) = γ.const x)
  (c : Equiv.Perm (Fin m) → ℝ)

open Super in
def pairing : Dual ℝ (Λ (square P m).var γ) := Complex.reLm ∘ₗ (H.chi ∘ₗ .mulLeft ℂ (H.of (immanant (H.kernel ((symmetry h const).onH (X := obj P)).toLinearMap).even (c ·⁻¹)
  (snd .. ≫ proj P ·) (fst .. ≫ proj P ·)))).restrictScalars ℝ ∘ₗ (toH γ).toLinearMap

open Super in
theorem form_graph (y) : form h const (∑ σ, c σ • Λ.push (graph P σ).map 1) y = ((q : ℝ) ^ (m * P.d))⁻¹ * pairing P h const c y := by
  have swap : (scaled γ).pull (CartesianMonoidalCategory.lift (snd ..) (fst ..)) ((scaled γ).Δ (obj P)) = (scaled γ).Δ _ :=
    ((Germs.LimCl.Δ (X := (obj P).var) (γ := γ)).pull (.pair (Variety.snd ..) (Variety.fst ..))).unique .Δ fun _ => (map_smul ..).trans (congrArg _ ((CorrespondenceSpace.transpose_def _).symm.trans CorrespondenceSpace.transpose_Δ))
  have (σ : Equiv.Perm (Fin m)) : toH γ (Λ.push (graph P σ).map 1) = H.pull (CartesianMonoidalCategory.lift (snd .. ≫ perm P σ) (fst ..)) (.of ((super γ).Δ (Fibre.power P m))) := by
    rw [← H.of_pull, push_graph_eq, Super.Δ_power ((normal_scaled γ).super _) (isPower_proj P) (by simp), ← swap]
    exact congrArg H.of (show (scaledCurve γ).real _ = _ by simp)
  rw [form_apply, dim_power]
  refine congrArg (_ * Complex.re ·) ?_
  simp only [map_sum, map_smul, Finset.sum_mul, smul_mul_assoc, LinearMap.map_smul_of_tower, this,
    (symmetry h const).chi_half ((normal_scaled γ).super _) (isPower_proj P (m := m)) (by simp) fun i => (isBlock_proj P i).rational.onH h const]
  simp [immanant, Finset.sum_mul, -Complex.coe_smul]
  exact Fintype.sum_equiv (.inv _) _ _ fun σ => by conv_rhs => rw [← Equiv.prod_comp σ]; simp

open Super in
theorem pairing_Δ : pairing P h const c (Λ.push (CartesianMonoidalCategory.lift (𝟙 (Fibre.power P m)) (𝟙 _)).map 1) =
    ∑ σ, c σ * (Young.cyc (fun n => H.str (((symmetry h const).onH (X := obj P)).toLinearMap ^ n)) σ).re := by
  refine (congrArg (fun x => (H.chi x).re) (commute_toH γ ..).eq.symm).trans ?_
  rw [chi_push_mul, map_one (toH γ), one_mul, ← H.of_pull, ← Equiv.sum_comp (.inv _)]
  simp [H.chi, immanant, -Complex.coe_smul, chi_prod _ ((normal_scaled γ).super (scaledCurve γ)) (isPower_proj P (m := m)),
    H.of_kernel (f := ((symmetry h const).onH (X := obj P)).toLinearMap) fun _ => (Symmetry.onH_par ..).symm]

end GaussianVarieties.Fibre.Generic
