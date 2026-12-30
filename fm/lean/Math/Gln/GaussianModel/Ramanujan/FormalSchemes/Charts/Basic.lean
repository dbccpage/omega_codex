import Gln.GaussianModel.Ramanujan.FormalSchemes.Defs
import Gln.GaussianModel.Ramanujan.FormalSchemes.Charts.CommutativeAlgebra

namespace RamanujanBound.Formal.Space

open TopologicalSpace Filter

variable {k : Type} [Field k] {p : ℕ} (𝔛 : Space k p) {U V W : Opens 𝔛.Z} {x y : 𝔛.Z} {n e : ℤ}

instance : IsScalarTower k (𝔛.deg U 0) (𝔛.O U) := ⟨fun a b c => smul_mul_assoc a b.1 c⟩

def res₀ (l : V ≤ U) : 𝔛.deg U 0 →ₐ[k] 𝔛.deg V 0 where
  toFun f := ⟨𝔛.res l f, 𝔛.res_mem l f.2⟩
  map_one' := Subtype.ext (map_one (𝔛.res l))
  map_mul' _ _ := Subtype.ext (map_mul (𝔛.res l) ..)
  map_zero' := Subtype.ext (map_zero (𝔛.res l))
  map_add' _ _ := Subtype.ext (map_add (𝔛.res l) ..)
  commutes' a := Subtype.ext ((𝔛.res l).commutes a)

@[simp] theorem coe_res₀ (l : V ≤ U) (f : 𝔛.deg U 0) : (𝔛.res₀ l f : 𝔛.O V) = 𝔛.res l f := rfl

def ev₀ (h : x ∈ U) : 𝔛.deg U 0 →ₐ[k] k := (𝔛.ev h).comp (IsScalarTower.toAlgHom k _ _)

@[simp] theorem ev₀_apply (h : x ∈ U) (f : 𝔛.deg U 0) : 𝔛.ev₀ h f = 𝔛.ev h f := rfl

abbrev ideal₀ (U : Opens 𝔛.Z) : Ideal (𝔛.deg U 0) := (𝔛.ideal U).comap (algebraMap (𝔛.deg U 0) (𝔛.O U))

theorem exists_chart (h : x ∈ U) : ∃ V ≤ U, 𝔛.IsChart V ∧ x ∈ V := let ⟨_, _, _, _, V, l, c, m, _⟩ := 𝔛.ample h; ⟨V, l, c, m⟩

noncomputable def chart (x : 𝔛.Z) : Opens 𝔛.Z := (𝔛.exists_chart (Opens.mem_top x)).choose

theorem isChart_chart (x : 𝔛.Z) : 𝔛.IsChart (𝔛.chart x) := (𝔛.exists_chart (Opens.mem_top x)).choose_spec.2.1

theorem mem_chart (x : 𝔛.Z) : x ∈ 𝔛.chart x := (𝔛.exists_chart (Opens.mem_top x)).choose_spec.2.2

theorem exists_units (c : 𝔛.IsChart U) (n : ℤ) : ∃ u ∈ 𝔛.deg U n, ∃ v ∈ 𝔛.deg U (-n), u * v = 1 := by
  obtain ⟨_, m, u, rfl⟩ := 𝔛.exists_unit c
  exact ⟨_, Chart.zpow_mem m n, _, Chart.zpow_mem m (-n), by simp⟩

theorem exists_eq_mul_unit (c : 𝔛.IsChart U) {f : 𝔛.O U} (m : f ∈ 𝔛.deg U n) :
    ∃ g : 𝔛.deg U 0, ∃ u ∈ 𝔛.deg U n, IsUnit u ∧ f = g * u :=
  let ⟨u, hu, v, hv, e⟩ := 𝔛.exists_units c n
  ⟨⟨f * v, Chart.mul_mem m hv⟩, u, hu, .of_mul_eq_one _ e, by linear_combination -f * e⟩

theorem isHomogeneous_span (c : 𝔛.IsChart U) (s : Set (Fin 𝔛.c)) : (Ideal.span (𝔛.t U '' s)).IsHomogeneous (𝔛.deg U) :=
  Ideal.homogeneous_span _ _ (Set.forall_mem_image.2 fun j _ => ⟨_, 𝔛.t_mem j c⟩)

theorem isHomogeneous_ideal (c : 𝔛.IsChart U) : (𝔛.ideal U).IsHomogeneous (𝔛.deg U) := by
  simpa [ideal] using 𝔛.isHomogeneous_span c .univ

theorem isHomogeneous_pow {J : Ideal (𝔛.O U)} (h : J.IsHomogeneous (𝔛.deg U)) (N : ℕ) : (J ^ N).IsHomogeneous (𝔛.deg U) := by
  induction N with
  | zero => simpa using Ideal.IsHomogeneous.top _
  | succ N i => exact pow_succ J N ▸ i.mul h

theorem mem_sup_pow (c : 𝔛.IsChart U) {J K : Ideal (𝔛.O U)} (hJ : J.IsHomogeneous (𝔛.deg U)) (hK : K.IsHomogeneous (𝔛.deg U))
    {f : 𝔛.deg U 0} {N : ℕ} : f.1 ∈ J ⊔ K ^ N ↔ f ∈ J.comap (algebraMap (𝔛.deg U 0) _) ⊔ K.comap (algebraMap (𝔛.deg U 0) _) ^ N := by
  rw [← Chart.coe_mem_map, Ideal.map_sup, Ideal.map_pow, Chart.map_comap (𝔛.exists_units c) hJ, Chart.map_comap (𝔛.exists_units c) hK]

theorem map_span (l : V ≤ U) (c : 𝔛.IsChart U) (c' : 𝔛.IsChart V) {s : Set (Fin 𝔛.c)} (h : IsLowerSet s) :
    (Ideal.span (𝔛.t U '' s)).map (𝔛.res l) = .span (𝔛.t V '' s) := by
  refine le_antisymm (Ideal.map_le_iff_le_comap.2 ?_) ?_ <;> refine Ideal.span_le.2 (Set.forall_mem_image.2 fun j m => ?_)
  · exact (Submodule.sub_mem_iff_left (Ideal.span (𝔛.t V '' s)) (Ideal.subset_span (Set.mem_image_of_mem _ m))).1
      (Ideal.span_mono (Set.image_mono (h.Iio_subset m)) (𝔛.t_res l j c c'))
  · induction j using WellFoundedLT.induction with | _ j ih
    refine (Submodule.sub_mem_iff_right _ (Ideal.mem_map_of_mem _ (Ideal.subset_span (Set.mem_image_of_mem _ m)))).1 (Ideal.span_le.2 ?_ (𝔛.t_res l j c c'))
    exact Set.forall_mem_image.2 fun i lt => ih i lt (h.Iio_subset m lt)

theorem map_ideal (l : V ≤ U) (c : 𝔛.IsChart U) (c' : 𝔛.IsChart V) : (𝔛.ideal U).map (𝔛.res l) = 𝔛.ideal V := by
  simpa [ideal] using 𝔛.map_span l c c' isLowerSet_univ

theorem ideal₀_le (c : 𝔛.IsChart U) {P : Ideal (𝔛.deg U 0)} (m : P.IsMaximal) : 𝔛.ideal₀ U ≤ P :=
  (𝔛.complete c).le_jacobson_bot.trans (sInf_le ⟨bot_le, m⟩)

theorem ev_eq_zero (c : 𝔛.IsChart U) (h : x ∈ U) {f : 𝔛.O U} (m : f ∈ 𝔛.ideal U) : 𝔛.ev h f = 0 := by
  rw [← Chart.map_comap (𝔛.exists_units c) (𝔛.isHomogeneous_ideal c)] at m
  exact (Ideal.map_le_iff_le_comap (K := RingHom.ker (𝔛.ev h))).2
    (𝔛.ideal₀_le c (RingHom.ker_isMaximal_of_surjective (𝔛.ev₀ h) fun a => ⟨_, AlgHom.commutes _ a⟩)) m

def basic (f : 𝔛.O U) : Opens 𝔛.Z := .interior {x | ∃ h : x ∈ U, 𝔛.ev h f ≠ 0}

theorem basic_le (f : 𝔛.O U) : 𝔛.basic f ≤ U := fun _ h => (interior_subset h).1

theorem isBasic_mul {f u : 𝔛.O U} (h : IsUnit u) : 𝔛.IsBasic (f * u) V ↔ 𝔛.IsBasic f V := by
  simp [Rings.IsBasic, fun x (m : x ∈ U) => (h.map (𝔛.ev m)).ne_zero]

theorem exists_isBasic (c : 𝔛.IsChart U) {f : 𝔛.O U} (m : f ∈ 𝔛.deg U n) : ∃ V, 𝔛.IsChart V ∧ 𝔛.IsBasic f V := by
  obtain ⟨g, u, -, h, rfl⟩ := 𝔛.exists_eq_mul_unit c m
  simpa only [𝔛.isBasic_mul h] using 𝔛.exists_basic c g.2

theorem mem_basic {f : 𝔛.O U} (m : f ∈ 𝔛.deg U n) : x ∈ 𝔛.basic f ↔ ∃ h : x ∈ U, 𝔛.ev h f ≠ 0 := by
  refine ⟨fun h => interior_subset (X := 𝔛.Z) (a := x) h, fun ⟨h, ne⟩ => ?_⟩
  obtain ⟨V, l, c, v⟩ := 𝔛.exists_chart h
  obtain ⟨W, -, b⟩ := 𝔛.exists_isBasic c (𝔛.res_mem l m)
  exact mem_interior.2 ⟨W, fun y w => let ⟨v, ne⟩ := (b y).1 w; ⟨l v, by simpa using ne⟩, W.2, (b x).2 ⟨v, by simpa⟩⟩

theorem isBasic_basic {f : 𝔛.O U} (m : f ∈ 𝔛.deg U n) : 𝔛.IsBasic f (𝔛.basic f) := fun _ => 𝔛.mem_basic m

theorem isChart_of_isBasic (c : 𝔛.IsChart U) {f : 𝔛.O U} (m : f ∈ 𝔛.deg U n) (b : 𝔛.IsBasic f V) : 𝔛.IsChart V := by
  obtain ⟨W, c, b'⟩ := 𝔛.exists_isBasic c m
  rwa [show V = W from SetLike.ext fun x => (b x).trans (b' x).symm]

theorem isChart_basic (c : 𝔛.IsChart U) {f : 𝔛.O U} (m : f ∈ 𝔛.deg U n) : 𝔛.IsChart (𝔛.basic f) :=
  𝔛.isChart_of_isBasic c m (𝔛.isBasic_basic m)

theorem exists_basic_le (c : 𝔛.IsChart U) (h : x ∈ U) (v : x ∈ V) : ∃ f ∈ 𝔛.deg U 0, x ∈ 𝔛.basic f ∧ 𝔛.basic f ≤ V :=
  let ⟨f, m, ne, l⟩ := 𝔛.exists_function h c v
  ⟨f, m, (𝔛.mem_basic m).2 ⟨h, ne⟩, fun y b => let ⟨h, ne⟩ := (𝔛.mem_basic m).1 b; l y h ne⟩

theorem eventually_fraction (c : 𝔛.IsChart U) (l : V ≤ U) {f : 𝔛.O U} (hf : f ∈ 𝔛.deg U e) (b : 𝔛.IsBasic f V) {g : 𝔛.O V}
    (hg : g ∈ 𝔛.deg V n) (N : ℕ) :
    ∀ᶠ m : ℕ in atTop, ∃ a ∈ 𝔛.deg U (m * e + n), 𝔛.res l f ^ m * g - 𝔛.res l a ∈ 𝔛.ideal V ^ N := by
  obtain ⟨f, u, hu, h, rfl⟩ := 𝔛.exists_eq_mul_unit c hf
  obtain ⟨w, hw, v, hv, E⟩ := 𝔛.exists_units c n
  obtain ⟨m, a, ha, i⟩ := 𝔛.fraction l N c f.2 ((𝔛.isBasic_mul h).1 b) (Chart.mul_mem hg (𝔛.res_mem l hv))
  filter_upwards [eventually_ge_atTop m] with j le
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le le
  refine ⟨_, Chart.mul_mem (Chart.mul_mem (Chart.pow_mem f.2 j) (Chart.pow_mem hu (m + j)) rfl) (Chart.mul_mem hw ha rfl), ?_⟩
  convert Ideal.mul_mem_left _ (𝔛.res l (f ^ j * u ^ (m + j) * w)) i using 1
  all_goals try rfl
  have := congrArg (𝔛.res l) E
  simp only [map_mul, map_pow, map_one] at this ⊢
  linear_combination -(𝔛.res l f * 𝔛.res l u) ^ (m + j) * g * this

theorem eventually_kernel (c : 𝔛.IsChart U) (l : V ≤ U) {f a : 𝔛.O U} (hf : f ∈ 𝔛.deg U e) (b : 𝔛.IsBasic f V)
    (ha : a ∈ 𝔛.deg U n) {N : ℕ} (h : 𝔛.res l a ∈ 𝔛.ideal V ^ N) : ∀ᶠ m : ℕ in atTop, f ^ m * a ∈ 𝔛.ideal U ^ N := by
  obtain ⟨f, u, -, hu, rfl⟩ := 𝔛.exists_eq_mul_unit c hf
  obtain ⟨a, v, -, hv, rfl⟩ := 𝔛.exists_eq_mul_unit c ha
  rw [map_mul, Ideal.mul_unit_mem_iff_mem _ (hv.map _)] at h
  obtain ⟨m, i⟩ := 𝔛.kernel l N c f.2 ((𝔛.isBasic_mul hu).1 b) a.2 h
  filter_upwards [eventually_ge_atTop m] with j le
  exact Ideal.mem_of_dvd _ (mul_dvd_mul (pow_dvd_pow_of_dvd_of_le (dvd_mul_right ..) le) (dvd_mul_right ..)) i

theorem eq_of_ev (c : 𝔛.IsChart U) (hx : x ∈ U) (hy : y ∈ U) (h : ∀ f ∈ 𝔛.deg U 0, 𝔛.ev hx f = 𝔛.ev hy f) : x = y := by
  refine (inseparable_iff_forall_isOpen.2 fun V o => ⟨fun v => ?_, fun v => ?_⟩).eq
  · obtain ⟨f, m, ne, l⟩ := 𝔛.exists_function (V := ⟨V, o⟩) hx c v
    exact l y hy (h f m ▸ ne)
  · obtain ⟨f, m, ne, l⟩ := 𝔛.exists_function (V := ⟨V, o⟩) hy c v
    exact l x hx (h f m ▸ ne)

instance : T1Space 𝔛.Z := t1Space_iff_specializes_imp_eq.2 fun x y s => by
  have hx : x ∈ 𝔛.chart y := s.mem_open (𝔛.chart y).2 (𝔛.mem_chart y)
  refine 𝔛.eq_of_ev (𝔛.isChart_chart y) hx (𝔛.mem_chart y) fun f m => by_contra fun ne => ?_
  have m := sub_mem (SetLike.algebraMap_mem_graded (𝔛.deg _) (𝔛.ev hx f)) m
  obtain ⟨_, ne⟩ := (𝔛.mem_basic m).1 (s.mem_open (𝔛.basic _).2 ((𝔛.mem_basic m).2 ⟨𝔛.mem_chart y, by simpa [sub_eq_zero]⟩))
  simp at ne

theorem isCompact_inter (c : 𝔛.IsChart U) (S : Set 𝔛.Z) : IsCompact (S ∩ U) := isCompact_of_finite_subcover fun {ι} W o cov => by
  classical
  let J (s : Finset ι) := ⨅ (y) (h : y ∈ U) (_ : y ∉ ⋃ i ∈ s, W i), RingHom.ker (𝔛.ev₀ h)
  obtain ⟨_, ⟨s, rfl⟩, mx⟩ := set_has_maximal_iff_noetherian.2 (𝔛.noetherian c) (.range J) ⟨_, ∅, rfl⟩
  refine ⟨s, fun x h => by_contra fun out => ?_⟩
  obtain ⟨i, w⟩ := Set.mem_iUnion.1 (cov h)
  obtain ⟨f, m, ne, l⟩ := 𝔛.exists_function (V := ⟨_, o i⟩) h.2 c w
  refine mx _ ⟨insert i s, rfl⟩ (SetLike.lt_iff_le_and_exists.2 ⟨fun g => ?_, ⟨f, m⟩, ?_⟩) <;>
    simp only [J, Ideal.mem_iInf, Finset.set_biUnion_insert, Set.mem_union, not_or]
  · exact fun e y h n => e y h n.2
  · exact ⟨fun y h n => by_contra fun ne => n.1 (l y h ne), fun e => ne (e x h.2 out)⟩

theorem exists_finset (U : 𝔛.Z → Opens 𝔛.Z) (h : ∀ x, x ∈ U x) : ∃ s : Finset 𝔛.Z, ∀ x, ∃ i : s, x ∈ U i :=
  (isCompact_univ.elim_finite_subcover (fun x => (U x : Set 𝔛.Z)) (fun x => (U x).2) fun x _ => Set.mem_iUnion.2 ⟨x, h x⟩).imp
    fun s l x => by simpa using l (Set.mem_univ x)

instance : NoetherianSpace 𝔛.Z := noetherianSpace_iff_isCompact.2 fun S => by
  obtain ⟨s, h⟩ := 𝔛.exists_finset _ 𝔛.mem_chart
  simpa only [← Set.inter_iUnion, Set.iUnion_eq_univ_iff.2 h, Set.inter_univ] using
    isCompact_iUnion fun i : s => 𝔛.isCompact_inter (𝔛.isChart_chart i) S

theorem mem_of_forall_pow (c : 𝔛.IsChart U) {J : Ideal (𝔛.O U)} (hJ : J.IsHomogeneous (𝔛.deg U)) {f : 𝔛.O U}
    (h : ∀ N, f ∈ J ⊔ 𝔛.ideal U ^ N) : f ∈ J := hJ.mem_iff.2 fun n => by
  have := 𝔛.noetherian c
  have h (N) := hJ.sup (𝔛.isHomogeneous_pow (𝔛.isHomogeneous_ideal c) N) n (h N)
  obtain ⟨g, u, -, hu, e⟩ := 𝔛.exists_eq_mul_unit c (DirectSum.decompose (𝔛.deg U) f n).2
  simp only [e, Ideal.mul_unit_mem_iff_mem _ hu, 𝔛.mem_sup_pow c hJ (𝔛.isHomogeneous_ideal c)] at h ⊢
  exact (Chart.mem_of_forall_pow (𝔛.complete c).le_jacobson_bot h :)

theorem exists_limit (c : 𝔛.IsChart U) {J K : Ideal (𝔛.O U)} (hJ : J.IsHomogeneous (𝔛.deg U)) (hK : K.IsHomogeneous (𝔛.deg U))
    (l : K ≤ 𝔛.ideal U) {f : ℕ → 𝔛.O U} (m : ∀ N, f N ∈ 𝔛.deg U n) (h : ∀ N, f (N + 1) - f N ∈ J ⊔ K ^ N) :
    ∃ g ∈ 𝔛.deg U n, ∀ N, g - f N ∈ J ⊔ K ^ N := by
  obtain ⟨u, hu, v, hv, E⟩ := 𝔛.exists_units c n
  choose a ha b hb e using fun N => Submodule.mem_sup.1 <|
    (𝔛.mem_sup_pow c hJ hK (f := ⟨_, Chart.mul_mem (sub_mem (m (N + 1)) (m N)) hv⟩)).1 (Ideal.mul_mem_right _ _ (h N))
  obtain ⟨L, lim⟩ := (𝔛.complete c).toIsPrecomplete.prec (f := fun N => ∑ i ∈ .range N, b i) fun {N M} le => by
    rw [SModEq.comm, SModEq.sub_mem, smul_eq_mul, Ideal.mul_top, ← Finset.sum_Ico_eq_sub _ le]
    exact sum_mem fun i m => Ideal.pow_le_pow_right (Finset.mem_Ico.1 m).1 (Ideal.pow_right_mono (Ideal.comap_mono l) _ (hb i))
  have sum (M) : f M - f 0 - (∑ i ∈ .range M, b i).1 * u ∈ J := by
    rw [← Finset.sum_range_sub, Submodule.coe_sum, Finset.sum_mul, ← Finset.sum_sub_distrib]
    refine sum_mem fun i _ => J.mem_of_dvd (a := (a i).1) ⟨u, ?_⟩ (ha i)
    have : (a i).1 + b i = (f (i + 1) - f i) * v := congrArg Subtype.val (e i)
    linear_combination -u * this - (f (i + 1) - f i) * E
  refine ⟨f 0 + L * u, add_mem (m 0) (Chart.mul_mem L.2 hu), fun N => 𝔛.mem_of_forall_pow c (hJ.sup (𝔛.isHomogeneous_pow hK N)) fun M => ?_⟩
  have A : f (N + M) - f N ∈ J ⊔ K ^ N := by
    rw [← Finset.sum_Ico_sub f (N.le_add_right M)]
    exact sum_mem fun i m => sup_le_sup_left (Ideal.pow_le_pow_right (Finset.mem_Ico.1 m).1) J (h i)
  have B := SModEq.sub_mem.1 (lim (N + M)).symm
  rw [smul_eq_mul, Ideal.mul_top] at B
  refine Submodule.mem_sup.2 ⟨_, sub_mem A (Ideal.mem_sup_left (sum (N + M))), _,
    Ideal.mul_mem_right u _ (Ideal.pow_le_pow_right (M.le_add_left N) (Ideal.le_comap_pow _ _ B)), ?_⟩
  show _ + (L.1 - (∑ i ∈ .range (N + M), b i).1) * u = _
  ring

variable [IsAlgClosed k]

theorem mem_radical (c : 𝔛.IsChart U) {J : Ideal (𝔛.deg U 0)} (l : 𝔛.ideal₀ U ≤ J) {f : 𝔛.deg U 0}
    (h : ∀ x (h : x ∈ U), J ≤ RingHom.ker (𝔛.ev₀ h) → 𝔛.ev h f = 0) : f ∈ J.radical :=
  Chart.mem_radical k (t := 𝔛.finiteType c) l fun φ le => by
    obtain ⟨x, u, e⟩ := 𝔛.exists_point φ c fun f m => le (l m)
    obtain rfl : 𝔛.ev₀ u = φ := AlgHom.ext e
    exact h x u le

theorem exists_of_isMaximal (c : 𝔛.IsChart U) (P : Ideal (𝔛.deg U 0)) [m : P.IsMaximal] :
    ∃ x, ∃ h : x ∈ U, ∀ f, f ∈ P ↔ 𝔛.ev h f = 0 := by
  by_contra no
  obtain ⟨N, e⟩ := 𝔛.mem_radical c (𝔛.ideal₀_le c m) (f := 1) fun x h l =>
    (no ⟨x, h, SetLike.ext_iff.1 (m.eq_of_le (RingHom.ker_ne_top _) l)⟩).elim
  exact m.ne_top (P.eq_top_iff_one.2 (by simpa using e))

theorem one_mem_of_forall (c : 𝔛.IsChart U) (J : Ideal (𝔛.deg U 0)) (h : ∀ x (h : x ∈ U), ∃ s ∈ J, 𝔛.ev h s ≠ 0) : 1 ∈ J := by
  by_contra ne
  obtain ⟨P, _, l⟩ := J.exists_le_maximal (J.ne_top_iff_one.2 ne)
  obtain ⟨x, u, e⟩ := 𝔛.exists_of_isMaximal c P
  obtain ⟨s, m, ne⟩ := h x u
  exact ne ((e s).1 (l m))

theorem exists_partition (c : 𝔛.IsChart U) {ι : Type*} [Fintype ι] {f : ι → 𝔛.O U} {n : ι → ℤ} (m : ∀ i, f i ∈ 𝔛.deg U (n i))
    (h : ∀ x (h : x ∈ U), ∃ i, 𝔛.ev h (f i) ≠ 0) : ∃ g : ι → 𝔛.O U, (∀ i, g i ∈ 𝔛.deg U (-n i)) ∧ ∑ i, f i * g i = 1 := by
  have := 𝔛.one_mem_of_forall c ((Ideal.span (.range f)).comap (algebraMap _ _)) fun x u => by
    obtain ⟨i, ne⟩ := h x u
    obtain ⟨g, v, -, hv, e⟩ := 𝔛.exists_eq_mul_unit c (m i)
    exact ⟨g, (Ideal.mul_unit_mem_iff_mem (x := g.1) (.span (.range f)) hv).1 (Ideal.subset_span ⟨i, e⟩), fun z => ne (by simp [e, z])⟩
  simpa [mul_comm] using Chart.exists_coeffs m (SetLike.one_mem_graded _) this

theorem exists_inverse (c : 𝔛.IsChart U) {f : 𝔛.O U} (m : f ∈ 𝔛.deg U n) (h : ∀ x (h : x ∈ U), 𝔛.ev h f ≠ 0) :
    ∃ g ∈ 𝔛.deg U (-n), f * g = 1 :=
  let ⟨g, m, e⟩ := 𝔛.exists_partition c (fun _ : Unit => m) fun x u => ⟨(), h x u⟩
  ⟨g (), m (), by simpa using e⟩

theorem isUnit_res_basic (c : 𝔛.IsChart U) {f : 𝔛.O U} (m : f ∈ 𝔛.deg U n) : IsUnit (𝔛.res (𝔛.basic_le f) f) :=
  let ⟨_, _, e⟩ := 𝔛.exists_inverse (𝔛.isChart_basic c m) (𝔛.res_mem (𝔛.basic_le f) m) fun x h => by simpa using ((𝔛.mem_basic m).1 h).2
  .of_mul_eq_one _ e

theorem exists_pow_mem (c : 𝔛.IsChart U) {f : 𝔛.O U} (m : f ∈ 𝔛.deg U n) (h : ∀ x (h : x ∈ U), 𝔛.ev h f = 0) :
    ∃ N, f ^ N ∈ 𝔛.ideal U := by
  obtain ⟨g, v, -, hv, rfl⟩ := 𝔛.exists_eq_mul_unit c m
  obtain ⟨N, e⟩ := 𝔛.mem_radical c le_rfl (f := g) fun x u _ => by simpa [(hv.map (𝔛.ev u)).ne_zero] using h x u
  exact ⟨N, mul_pow g.1 v N ▸ Ideal.mul_mem_right _ _ e⟩

end RamanujanBound.Formal.Space
