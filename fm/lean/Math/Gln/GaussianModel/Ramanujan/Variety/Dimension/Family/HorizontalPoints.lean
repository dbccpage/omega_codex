import Gln.GaussianModel.Ramanujan.Variety.Dimension.Family
import Gln.GaussianModel.Ramanujan.Variety.Dimension.Family.GenericFreeness
import Gln.GaussianModel.Ramanujan.Variety.Dimension.ClosedMaps

noncomputable section
namespace RamanujanBound.Variety.Family
open MvPolynomial
variable {k : Type} [Field k] {P : Variety k} {ι K E D : Type} (F : P.Family ι) {x y : P.Point} {c : ι → k} [CommRing E] [CommRing D] [CommRing K]
  [Algebra k K] {a : ι → K} {p : MvPolynomial ι k} {φ : P.A →+* E} {ψ : MvPolynomial ι k →+* E}

def coord (x : P.Point) (i : ι) : x.ideal.ResidueField := algebraMap P.A _ (F.num i) / algebraMap P.A _ (F.den i)

def Horizontal (x : P.Point) : Prop := AlgebraicIndependent k (F.coord x)

variable (k ι) in
def _root_.RamanujanBound.Variety.general : Filter (ι → k) := ⨅ (p : MvPolynomial ι k) (_ : p ≠ 0), .principal {c | p.eval c ≠ 0}

theorem _root_.RamanujanBound.Variety.eventually_general {H : (ι → k) → Prop} :
    (∀ᶠ c in general k ι, H c) ↔ ∃ p : MvPolynomial ι k, p ≠ 0 ∧ ∀ c, p.eval c ≠ 0 → H c :=
  (Filter.hasBasis_biInf_principal' (p := fun p : MvPolynomial ι k => p ≠ 0) (s := fun p => {c | p.eval c ≠ 0})
    (fun p hp q hq => ⟨p * q, mul_ne_zero hp hq, by simp +contextual⟩) ⟨1, one_ne_zero⟩).eventually_iff

instance [Infinite k] : (general k ι).NeBot := ⟨fun h =>
  let ⟨p, n, h⟩ := eventually_general.1 (Filter.eventually_false_iff_eq_bot.2 h)
  n (MvPolynomial.funext fun c => by simpa using h c)⟩

structure Over (φ : P.A →+* E) (ψ : MvPolynomial ι k →+* E) : Prop where
  const (c : k) : ψ (C c) = φ (algebraMap k _ c)
  num (i : ι) : φ (F.num i) = ψ (X i) * φ (F.den i)

theorem Over.comp {F : P.Family ι} (h : F.Over φ ψ) (g : E →+* D) : F.Over (g.comp φ) (g.comp ψ) := ⟨by simp [h.const], by simp [h.num]⟩

theorem over_fibre (a : ι → K) : F.Over (F.fibreMap a).ring ((algebraMap K _).comp (aeval a).toRingHom) :=
  ⟨fun c => by rw [Map.Linear.commutes]; exact congrArg (algebraMap K _) (aeval_C ..),
    fun i => by rw [fibre_num]; exact congrArg (algebraMap K _ · * _) (aeval_X a i).symm⟩

theorem over_coord (h : ∀ i, F.den i ∉ x.ideal) : F.Over (algebraMap P.A _) (aeval (F.coord x)).toRingHom :=
  ⟨fun c => (aeval_C ..).trans (IsScalarTower.algebraMap_apply ..), fun i => by simp [coord, h i]⟩

theorem Horizontal.den_notMem {F : P.Family ι} (h : F.Horizontal x) (i : ι) : F.den i ∉ x.ideal := fun m =>
  AlgebraicIndependent.ne_zero h i (by simp [coord, m])

theorem den_notMem_pt (y : (F.fibre a).Point) (i : ι) : F.den i ∉ ((F.fibreMap a).pt y).ideal := fun m => by
  obtain ⟨j, e, n⟩ := F.free i _ m
  rw [Map.mem_pt _ (F.num_mem j), fibre_num, e] at n
  exact n (Ideal.mul_mem_left _ _ ((Map.mem_pt _ (F.den_mem i)).1 m))

theorem Over.exists_point {F : P.Family ι} [IsDomain E] {ψ : K →+* E} (h : F.Over φ (ψ.comp (aeval a).toRingHom)) (ker : ∀ s, φ s = 0 ↔ s ∈ x.ideal) :
    ∃ (y : (F.fibre a).Point) (g : (F.fibre a).A →+* E), (F.fibreMap a).pt y = x ∧ (∀ z, g (algebraMap K _ z) = ψ z) ∧
      (∀ s, g ((F.fibreMap a).ring s) = φ s) ∧ ∀ d, ∀ s ∈ (F.fibre a).deg d, s ∈ y.ideal ↔ g s = 0 := by
  obtain ⟨g, l, r⟩ := F.exists_fibre_lift (a := a) ψ φ (by simpa using h.const) (by simpa using h.num)
  have := RingHom.ker_isPrime g
  refine ⟨.of (RingHom.ker g) fun m => x.relevant fun s hs => ?_, g, Point.ext_forms fun s => ?_, l, r, fun _ _ => mem_core⟩
  · rw [← ker, ← r]
    exact m (Ideal.mem_map_of_mem (cutMap _ _).ring (Ideal.mem_map_of_mem (P.extendMap K).ring hs))
  · rw [Map.mem_pt _ s.mem, ← ker, ← r]
    exact mem_core ((F.fibreMap a).map_mem s.mem)

variable [Fintype ι]

def denom : P.Form := ∏ i, ⟨F.deg i, F.den i, F.den_mem i⟩

theorem denom_val : F.denom.val = ∏ i, F.den i := Form.val_prod ..
theorem den_dvd (i : ι) : F.den i ∣ F.denom.val := F.denom_val ▸ Finset.dvd_prod_of_mem _ (Finset.mem_univ i)
theorem denom_notMem : F.denom.val ∉ x.ideal ↔ ∀ i, F.den i ∉ x.ideal := by simp [denom_val, Ideal.IsPrime.prod_mem_iff]

theorem exists_over (h : IsUnit (φ F.denom.val)) : ∃ ψ, F.Over φ ψ := by
  choose b e using fun i => (map_dvd φ (F.den_dvd i)).trans (h.dvd (a := φ (F.num i)))
  exact ⟨eval₂Hom (φ.comp (algebraMap k _)) b, by simp, fun i => by simp [e, mul_comm]⟩

theorem exists_homog (p : MvPolynomial ι k) : ∃ n : ℕ, ∃ s ∈ P.deg (n • F.denom.deg),
    ∀ (E : Type) [CommRing E] (φ : P.A →+* E) (ψ), F.Over φ ψ → φ s = ψ p * φ F.denom.val ^ n := by
  induction p using MvPolynomial.induction_on with
  | C c => exact ⟨0, algebraMap k _ c, by rw [zero_smul]; exact SetLike.algebraMap_mem_graded .., fun _ _ _ _ h => by simp [h.const]⟩
  | add p q hp hq =>
    obtain ⟨m, s, hs, e⟩ := hp
    obtain ⟨n, t, ht, e'⟩ := hq
    refine ⟨m + n, s * F.denom.val ^ n + t * F.denom.val ^ m, add_mem (P.mul_mem hs (P.pow_mem F.denom.mem n) (by module))
      (P.mul_mem ht (P.pow_mem F.denom.mem m) (by module)), fun E _ φ ψ h => ?_⟩
    simp only [map_add, map_mul, map_pow, e E φ ψ h, e' E φ ψ h]
    ring
  | mul_X p i hp =>
    classical
    obtain ⟨n, s, hs, e⟩ := hp
    obtain ⟨t, ht⟩ : ⟨F.deg i, F.den i, F.den_mem i⟩ ∣ F.denom := Finset.dvd_prod_of_mem _ (Finset.mem_univ i)
    refine ⟨n + 1, s * (F.num i * t.val), P.mul_mem hs (P.mul_mem (F.num_mem i) t.mem (congrArg Form.deg ht).symm) (by module), fun E _ φ ψ h => ?_⟩
    simp only [map_mul, e E φ ψ h, h.num, ht, Form.val_mul]
    ring

def homog (p : MvPolynomial ι k) : P.Form := ⟨_, _, (F.exists_homog p).choose_spec.choose_spec.1⟩

theorem Over.homog {F : P.Family ι} (h : F.Over φ ψ) (p : MvPolynomial ι k) : ∃ n : ℕ, φ (F.homog p).val = ψ p * φ F.denom.val ^ n :=
  ⟨_, (F.exists_homog p).choose_spec.choose_spec.2 E φ ψ h⟩

theorem Over.homog_mem {F : P.Family ι} {ψ : MvPolynomial ι k →+* x.ideal.ResidueField} (h : F.Over (algebraMap _ _) ψ) (d : ∀ i, F.den i ∉ x.ideal) :
    (F.homog p).val ∈ x.ideal ↔ ψ p = 0 := by
  obtain ⟨n, e⟩ := h.homog p
  rw [← Ideal.algebraMap_residueField_eq_zero, e]
  simp [F.denom_notMem.2 d]

theorem homog_mem (h : x ∈ P.zeros (F.ideal c)) : (F.homog p).val ∈ x.ideal ↔ p.eval c = 0 := by
  refine (Over.homog_mem (ψ := (algebraMap k _).comp (eval c)) ⟨by simp [← IsScalarTower.algebraMap_apply], fun i => ?_⟩ (F.den_notMem h)).trans (by simp)
  have := Ideal.algebraMap_residueField_eq_zero.2 (F.mem_zeros.1 h i)
  rw [map_sub, sub_eq_zero] at this
  simp [this, Algebra.smul_def, ← IsScalarTower.algebraMap_apply]

theorem homog_mem_pt (y : (F.fibre a).Point) : (F.homog p).val ∈ ((F.fibreMap a).pt y).ideal ↔ algebraMap K _ (p.aeval a) ∈ y.ideal := by
  obtain ⟨n, e⟩ := (F.over_fibre a).homog p
  rw [Map.mem_pt _ (F.homog p).mem, e, y.isPrime.mul_mem_iff_mem_or_mem]
  exact or_iff_left fun h => F.denom_notMem.2 (F.den_notMem_pt y) ((Map.mem_pt _ F.denom.mem).2 (y.isPrime.mem_of_pow_mem n h))

theorem horizontal_iff_homog : F.Horizontal x ↔ (∀ i, F.den i ∉ x.ideal) ∧ ∀ p, (F.homog p).val ∈ x.ideal → p = 0 :=
  (and_iff_right_of_imp Horizontal.den_notMem).symm.trans <| and_congr_right fun d => by
    simp only [(F.over_coord d).homog_mem d]
    exact algebraicIndependent_iff

theorem Horizontal.of_le {F : P.Family ι} (h : F.Horizontal y) (l : x ≤ y) : F.Horizontal x := by
  rw [horizontal_iff_homog] at h ⊢
  exact ⟨fun i m => h.1 i (l m), fun p m => h.2 p (l m)⟩

theorem eventually_disjoint [IsNoetherianRing P.A] {Z : Set P.Point} (hZ : IsClosed Z) (h : ∀ x ∈ Z, ¬ F.Horizontal x) :
    ∀ᶠ c in general k ι, Disjoint Z (P.zeros (F.ideal c)) := by
  obtain ⟨t, ht⟩ := exists_finset_generic hZ
  have (x) (hx : x ∈ t) : ∀ᶠ c in general k ι, ∀ y, x ≤ y → y ∉ P.zeros (F.ideal c) := by
    have := h x ((ht x).2 ⟨x, hx, le_rfl⟩)
    simp only [horizontal_iff_homog, not_and_or, not_forall, not_not] at this
    obtain ⟨i, m⟩ | ⟨p, m, n⟩ := this
    · exact .of_forall fun c y l hy => F.den_notMem hy i (l m)
    · exact eventually_general.2 ⟨p, n, fun c n y l hy => n ((F.homog_mem hy).1 (l m))⟩
  filter_upwards [t.eventually_all.2 this] with c hc
  exact Set.disjoint_left.2 fun y hy => let ⟨x, hx, l⟩ := (ht y).1 hy; hc x hx y l

theorem Horizontal.exists_ge [P.Projective] {F : P.Family ι} (h : F.Horizontal x) (c : ι → k) : ∃ y ∈ P.zeros (F.ideal c), x ≤ y := by
  obtain ⟨y, g, e, l, -, m⟩ := Over.exists_point (F := F) (a := (X : ι → MvPolynomial ι k)) (ψ := (aeval (F.coord x)).toRingHom)
    (by rw [aeval_X_left]; exact F.over_coord h.den_notMem) fun _ => Ideal.algebraMap_residueField_eq_zero
  have := RingHom.ker_isPrime (eval c)
  obtain ⟨z, hz, base⟩ := Point.exists_ge_over (x := y) (RingHom.ker (eval c)) fun p hp => by
    rw [algebraicIndependent_iff.1 h p ((l p).symm.trans ((m 0 _ (SetLike.algebraMap_mem_graded ..)).1 hp))]
    exact zero_mem _
  refine ⟨(F.fibreMap X).pt z, F.mem_zeros.2 fun i => (Map.mem_pt _ (F.form c i).mem).2 ?_, e.ge.trans (Map.pt_mono _ hz)⟩
  rw [form_val, map_sub, fibre_num, Algebra.smul_def, map_mul, Map.Linear.commutes, ← sub_mul, ← map_sub]
  exact Ideal.mul_mem_right _ _ (base.ge (by simp))

theorem horizontal_iff [P.Projective] [Infinite k] : F.Horizontal x ↔ ∀ c, ∃ y ∈ P.zeros (F.ideal c), x ≤ y := by
  refine ⟨Horizontal.exists_ge, fun h => by_contra fun n => ?_⟩
  obtain ⟨c, d⟩ := (F.eventually_disjoint (isClosed_Ici (a := x)) fun y l h => n (h.of_le l)).exists
  obtain ⟨y, hy, l⟩ := h c
  exact Set.disjoint_left.1 d l hy

omit [Fintype ι] in
private theorem regular_coord (c : ι → k) {l : List ι} {j : ι} (n : j ∉ l) (p : MvPolynomial ι k)
    (h : (X j - C (c j)) * p ∈ Ideal.ofList (l.map fun i => X i - C (c i))) : p ∈ Ideal.ofList (l.map fun i => X i - C (c i)) := by
  classical
  set I := Ideal.ofList (l.map fun i => X i - C (c i))
  let u : MvPolynomial ι k →ₐ[k] MvPolynomial ι k := aeval fun i => if i ∈ l then C (c i) else X i
  have e : (Ideal.Quotient.mkₐ k I).comp u = Ideal.Quotient.mkₐ k I := algHom_ext fun i => by
    by_cases m : i ∈ l
    · simpa [u, m] using ((Ideal.Quotient.eq (I := I)).2 (Ideal.subset_span (List.mem_map_of_mem (f := fun i => X i - C (c i)) m))).symm
    · simp [u, m]
  have : I ≤ RingHom.ker u := Ideal.span_le.2 (List.forall_mem_map.2 fun i m => by simp [u, m])
  have ne : X j - C (c j) ≠ 0 := fun e => by simpa using congrArg (eval fun i => c i + 1) e
  have : u p = 0 := by simpa [u, n, ne] using this h
  simpa [this, Ideal.Quotient.eq_zero_iff_mem] using congr($e p).symm

private theorem mem_map_smul {N : Type} [AddCommGroup N] [Module E N] [Module D N] [Algebra E D] [IsScalarTower E D N] (I : Ideal E) (m : N) :
    m ∈ (I • ⊤ : Submodule E N) ↔ m ∈ (I.map (algebraMap E D) • ⊤ : Submodule D N) := by
  rw [← Submodule.restrictScalars_mem E (I.map _ • ⊤), Submodule.restrictScalars_map_smul_eq]
  rfl

private theorem exists_regAt [IsDomain E] {ψ : E →+* D} (h : ψ.FiniteType) (N : Type) [AddCommGroup N] [Module D N] [Module.Finite D N] :
    ∃ r ≠ 0, ∀ (I : Ideal E) (a : E), (∀ b, a * b ∈ I → b ∈ I) → ∀ m : N, ψ a • m ∈ (I.map ψ • ⊤ : Submodule D N) →
      ∃ n : ℕ, ψ (r ^ n) • m ∈ (I.map ψ • ⊤ : Submodule D N) := by
  algebraize [ψ]
  let := Module.compHom N ψ
  have : IsScalarTower E D N := .of_algebraMap_smul fun _ _ => rfl
  obtain ⟨r, n, h⟩ := (genericFree E N D).regAt
  refine ⟨r, n, fun I a ha m hm => ?_⟩
  obtain ⟨_, ⟨n, rfl⟩, h⟩ := h I a ha m ((mem_map_smul (D := D) ..).2 hm)
  exact ⟨n, (mem_map_smul (D := D) ..).1 h⟩

theorem eventually_flatAt [Algebra.FiniteType k P.A] (M : Type) [AddCommGroup M] [Module P.A M] [Module.Finite P.A M] :
    ∀ᶠ c in general k ι, F.FlatAt M c := by
  let D := Localization.Away F.denom.val
  have unit := IsLocalization.Away.algebraMap_isUnit (S := D) F.denom.val
  obtain ⟨ψ, o⟩ := F.exists_over unit
  have fin : ψ.FiniteType := .of_comp_finiteType (f := C) <| by
    rw [show ψ.comp C = algebraMap k D from RingHom.ext o.const, RingHom.finiteType_algebraMap]
    infer_instance
  obtain ⟨r, n, h⟩ := exists_regAt fin (LocalizedModule (.powers F.denom.val) M)
  refine eventually_general.2 ⟨r, n, fun c hc l nd all => regularSeq_iff_seqAt.2 fun x hx => seqAt_iff.2 fun j hj => ?_⟩
  rw [F.ofList_form all] at hx
  rw [List.length_map] at hj
  have le : Submonoid.powers F.denom.val ≤ x.ideal.primeCompl := Submonoid.powers_le.2 (F.denom_notMem.2 (F.den_notMem hx))
  have form (i) : algebraMap P.A D (F.form c i).val = ψ (X i - C (c i)) * algebraMap P.A D (F.den i) := by
    rw [form_val, map_sub, map_sub, o.num, o.const, Algebra.smul_def, map_mul, sub_mul]
  have ideal (u : List ι) : (Ideal.ofList (u.map fun i => (F.form c i).val)).map (algebraMap P.A D) =
      (Ideal.ofList (u.map fun i => X i - C (c i))).map ψ := by
    induction u with
    | nil => simp
    | cons i u ih =>
      simp only [List.map_cons, Ideal.ofList_cons, Ideal.map_sup, ih]
      simp only [Ideal.map_span, Set.image_singleton, form, Ideal.span_singleton_mul_right_unit (isUnit_of_dvd_unit (map_dvd _ (F.den_dvd i)) unit)]
  rw [bot_sup_eq, List.getElem_map, ← List.map_take, regAt_congr (LocalizedModule.mkLinearMap (.powers F.denom.val) M)
    (fun m h => let ⟨b, e⟩ := (IsLocalizedModule.eq_zero_iff (.powers F.denom.val) _).1 h; ⟨b, le b.2, e⟩)
    fun n => let ⟨⟨m, b⟩, e⟩ := IsLocalizedModule.surj (.powers F.denom.val) (LocalizedModule.mkLinearMap _ M) n; ⟨b, le b.2, m, e.symm⟩]
  intro m hm
  simp only [mem_map_smul (E := P.A) (D := D), ideal] at hm ⊢
  rw [← algebraMap_smul D (F.form c _).val, form, mul_smul] at hm
  obtain ⟨n, hn⟩ := h _ _ (regular_coord c (by simp [List.mem_take_iff_getElem, nd.getElem_inj_iff])) _ hm
  obtain ⟨d, e⟩ := o.homog r
  refine ⟨(F.homog r).val ^ n * F.den l[j], Submonoid.mul_mem _ (Submonoid.pow_mem _ ((F.homog_mem hx).not.2 hc) n) (F.den_notMem hx _), ?_⟩
  convert Submodule.smul_mem _ ((algebraMap P.A D F.denom.val ^ d) ^ n) hn using 1
  rw [← algebraMap_smul D, map_mul, map_pow, e, map_pow, smul_smul, smul_smul, mul_pow, mul_comm (ψ r ^ n)]

end RamanujanBound.Variety.Family
