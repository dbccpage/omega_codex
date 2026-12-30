import Gln.GaussianModel.Ramanujan.FormalSchemes.Charts.Basic
import Gln.GaussianModel.Ramanujan.FormalSchemes.Charts.TaylorCompletion

namespace RamanujanBound.Formal.Space

open TopologicalSpace Filter Topology IsLocalRing

variable {k : Type} [Field k] {p : ℕ} (𝔛 : Space k p) {U V : Opens 𝔛.Z} {x : 𝔛.Z} {n : ℤ}

abbrev Series : Type := MvPowerSeries (Fin 𝔛.d) k

theorem exists_approx (c : 𝔛.IsChart U) (h : x ∈ U) {f : 𝔛.O U} (hf : f ∈ 𝔛.deg U 0) (b : x ∈ 𝔛.basic f) {g : 𝔛.O (𝔛.basic f)}
    (hg : g ∈ 𝔛.deg _ n) (N : ℕ) : ∃ a ∈ 𝔛.deg U n, 𝔛.res (𝔛.basic_le f) a - g ∈ (RingHom.ker (𝔛.ev h)).map (𝔛.res (𝔛.basic_le f)) ^ N := by
  have l := 𝔛.basic_le f
  obtain ⟨m, a, ha, e⟩ := (𝔛.eventually_fraction c l hf (𝔛.isBasic_basic hf) hg N).exists
  have := RingHom.ker_isMaximal_of_surjective (𝔛.ev₀ h) fun a => ⟨_, AlgHom.commutes _ a⟩
  obtain ⟨w, i, hi, E⟩ := Ideal.IsMaximal.exists_inv_pow (RingHom.ker (𝔛.ev₀ h)) (x := ⟨f, hf⟩ ^ m) (by simp [((𝔛.mem_basic hf).1 b).2]) N
  rw [← 𝔛.map_ideal l c (𝔛.isChart_basic c hf)] at e
  have A := Ideal.pow_right_mono (Ideal.map_mono (J := RingHom.ker (𝔛.ev h)) fun _ => 𝔛.ev_eq_zero c h) N e
  have B := Ideal.mem_map_of_mem (𝔛.res l) (x := i.1) ((RingHom.ker (𝔛.ev h)).le_comap_pow (algebraMap (𝔛.deg U 0) _) N hi : i.1 ∈ RingHom.ker (𝔛.ev h) ^ N)
  rw [Ideal.map_pow] at B
  refine ⟨w * a, Chart.mul_mem w.2 ha, Set.mem_of_eq_of_mem ?_ (sub_mem (Ideal.mul_mem_left _ (-𝔛.res l w) A) (Ideal.mul_mem_left _ g B))⟩
  have : 𝔛.res l (w * f ^ m + i) = 𝔛.res l 1 := congrArg (𝔛.res l ·.1) E
  simp only [map_add, map_mul, map_pow, map_one] at this ⊢
  linear_combination g * this

theorem existsUnique_extension (c : 𝔛.IsChart U) (h : x ∈ U) {τ : 𝔛.O U →ₐ[k] 𝔛.Series} (e : ∀ a, (τ a).constantCoeff = 𝔛.ev h a)
    {f : 𝔛.O U} (hf : f ∈ 𝔛.deg U 0) (b : x ∈ 𝔛.basic f) : ∃ σ : 𝔛.O (𝔛.basic f) →ₐ[k] 𝔛.Series,
    (∀ g, (σ g).constantCoeff = 𝔛.ev b g) ∧ ∀ σ', σ' = σ ↔ ∀ a, σ' (𝔛.res (𝔛.basic_le f) a) = τ a := by
  have l := 𝔛.basic_le f
  let M := RingHom.ker (𝔛.ev h)
  have dense (N g) : ∃ a, 𝔛.res l a - g ∈ M.map (𝔛.res l) ^ N := by
    refine DirectSum.Decomposition.inductionOn (𝔛.deg _) ⟨0, by simp⟩ (fun g => ?_) (fun _ _ ⟨a, u⟩ ⟨b, v⟩ => ⟨a + b, ?_⟩) g
    exacts [(𝔛.exists_approx c h hf b g.2 N).imp fun _ => And.right, by rw [map_add, add_sub_add_comm]; exact add_mem u v]
  have cont (N a) (m : 𝔛.res l a ∈ M.map (𝔛.res l) ^ N) : a ∈ M ^ N := by
    let P (g) := ∀ᶠ m : ℕ in atTop, ∃ a ∈ M ^ N, 𝔛.res l f ^ m * g - 𝔛.res l a ∈ 𝔛.ideal _ ^ N
    have zero : P 0 := .of_forall fun _ => ⟨0, by simp⟩
    have add (g g') (u : P g) (v : P g') : P (g + g') := (u.and v).mono fun _ ⟨⟨_, a, u⟩, _, b, v⟩ =>
      ⟨_, add_mem a b, by rw [map_add, mul_add, add_sub_add_comm]; exact add_mem u v⟩
    rw [← Ideal.map_pow] at m
    have : P (𝔛.res l a) := by
      refine Submodule.closure_induction (p := fun g _ => P g) zero (fun _ _ _ _ => add _ _) ?_ m
      rintro g _ ⟨a, m, rfl⟩
      refine DirectSum.Decomposition.inductionOn (𝔛.deg _) (by simpa) (fun g => ?_) (fun _ _ u v => by rw [add_smul]; exact add _ _ u v) g
      exact (𝔛.eventually_fraction c l hf (𝔛.isBasic_basic hf) g.2 N).mono fun _ ⟨b, _, i⟩ =>
        ⟨b * a, Ideal.mul_mem_left _ _ m, by simpa [sub_mul, mul_assoc] using Ideal.mul_mem_right (𝔛.res l a) _ i⟩
    obtain ⟨j, a', m, i⟩ := this.exists
    have ker (a) (i : 𝔛.res l a ∈ 𝔛.ideal _ ^ N) : a ∈ M ^ N := by
      classical
      rw [← DirectSum.sum_support_decompose (𝔛.deg U) a]
      refine sum_mem fun n _ => ?_
      have i := 𝔛.isHomogeneous_pow (𝔛.isHomogeneous_ideal (𝔛.isChart_basic c hf)) N n i
      have E : 𝔛.res l _ = (DirectSum.decompose (𝔛.deg _) (𝔛.res l a) n).1 :=
        map_directSumDecompose (𝔛.deg U) (𝔛.deg _) (⟨(𝔛.res l).toRingHom, 𝔛.res_mem l⟩ : 𝔛.deg U →+*ᵍ 𝔛.deg (𝔛.basic f))
      obtain ⟨j, i⟩ := (𝔛.eventually_kernel c l hf (𝔛.isBasic_basic hf) (Subtype.prop _) (E.symm ▸ i)).exists
      have := RingHom.ker_isMaximal_of_surjective (𝔛.ev h) fun a => ⟨_, AlgHom.commutes _ a⟩
      exact (Ideal.IsMaximal.mul_mem_pow M (Ideal.pow_right_mono (fun _ => 𝔛.ev_eq_zero c h) N i)).resolve_left
        (by simp [M, ((𝔛.mem_basic hf).1 b).2])
    have := RingHom.ker_isMaximal_of_surjective (𝔛.ev h) fun a => ⟨_, AlgHom.commutes _ a⟩
    exact (Ideal.IsMaximal.mul_mem_pow M ((Submodule.sub_mem_iff_left _ m).1 (ker (f ^ j * a - a') (by simpa using i)))).resolve_left
      (by simp [M, ((𝔛.mem_basic hf).1 b).2])
  obtain ⟨σ, E, u⟩ := Chart.existsUnique_extension (𝔛.res l) τ (fun a m => Chart.mem_maximalIdeal.2 ((e a).trans m)) dense cont
  refine ⟨σ, fun g => ?_, fun σ' => ⟨(· ▸ E), u σ'⟩⟩
  obtain ⟨a, m⟩ := dense 1 g
  have (φ : _ →+* k) (e : ∀ a, φ (𝔛.res l a) = 𝔛.ev h a) : 𝔛.ev h a = φ g := e a ▸ (RingHom.sub_mem_ker_iff φ).1
    ((Ideal.map_le_iff_le_comap (I := M) (f := 𝔛.res l) (K := RingHom.ker φ)).2 (fun a m => (e a).trans m) (Chart.mem_pow_one.1 m))
  exact (this (MvPowerSeries.constantCoeff.comp σ.toRingHom) (by simp [E, e])).symm.trans (this (𝔛.ev b) (by simp))

variable [Fact p.Prime] [CharP k p] [IsAlgClosed k]

theorem exists_system (x : 𝔛.Z) : ∃ σ : ∀ {U}, x ∈ U → 𝔛.O U →ₐ[k] 𝔛.Series,
    (∀ {U V} (l : V ≤ U) (h : x ∈ V) f, σ h (𝔛.res l f) = σ (l h) f) ∧ (∀ {U} (h : x ∈ U) f, (σ h f).constantCoeff = 𝔛.ev h f) ∧
      ∀ φ N n, ∃ f ∈ 𝔛.deg _ n, σ (𝔛.mem_chart x) f - φ ∈ maximalIdeal _ ^ N := by
  have c := 𝔛.isChart_chart x
  have h := 𝔛.mem_chart x
  obtain ⟨u, hu, one⟩ : ∃ u : (𝔛.O (𝔛.chart x))ˣ, u.1 ∈ 𝔛.deg _ 1 ∧ 𝔛.ev h u.1 = 1 := by
    obtain ⟨u, m, i⟩ := 𝔛.exists_unit c
    have ne := (i.map (𝔛.ev h)).ne_zero
    exact ⟨(i.smul (Units.mk0 _ ne)⁻¹).unit, Submodule.smul_mem _ _ m, by simp [Units.smul_def, ne]⟩
  obtain ⟨π, hπ⟩ := Chart.exists_retraction hu
  obtain ⟨τ, t, e, -⟩ := (𝔛.exists_basis c).choose_spec.exists_taylor (𝔛.ev₀ h)
  choose σ ev uniq using @𝔛.existsUnique_extension _ _ _ _ _ c h (τ.comp π) fun a => by
    refine DirectSum.Decomposition.inductionOn (𝔛.deg _) (by simp) (fun {n} a => ?_) (by simp +contextual) a
    have : 𝔛.ev h (u ^ (-n)).1 = 1 := congrArg Units.val ((Units.map (𝔛.ev h).toMonoidHom).ker.zpow_mem (x := u) (Units.ext one) (-n))
    rw [AlgHom.comp_apply, e, ev₀_apply, hπ n _ a.2, map_mul, this, mul_one]
  have ext (f hf b a) := (uniq (f := f) hf b _).1 rfl a
  choose f hf b le using fun V => 𝔛.exists_basic_le (V := V) c h
  have key {U W} (u : x ∈ U) (w : x ∈ W) (l : W ≤ 𝔛.basic (f U u)) : (σ (hf W w) (b W w)).comp (𝔛.res ((le W w).trans l)) = σ (hf U u) (b U u) :=
    (uniq ..).2 (by simp [ext])
  refine ⟨fun u => (σ (hf _ u) (b _ u)).comp (𝔛.res (le _ u)), fun {U V} l v a => ?_, by simp [ev], fun φ N n => ?_⟩
  · have w : x ∈ 𝔛.basic (f U (l v)) ⊓ 𝔛.basic (f V v) := ⟨b .., b ..⟩
    simp [← key (l v) w inf_le_left, ← key v w inf_le_right]
  · obtain ⟨a, m⟩ := t.dense φ N
    have i : a * (u ^ n).1 ∈ 𝔛.deg _ n := Chart.mul_mem a.2 (Chart.zpow_mem hu n)
    exact ⟨_, i, by rwa [AlgHom.comp_apply, ext, AlgHom.comp_apply, show π _ = a from Subtype.ext ((hπ n _ i).trans (by simp))]⟩

@[irreducible] noncomputable def series (h : x ∈ U) : 𝔛.O U →ₐ[k] 𝔛.Series := (𝔛.exists_system x).choose h

@[simp] theorem series_res (l : V ≤ U) (h : x ∈ V) (f : 𝔛.O U) : 𝔛.series h (𝔛.res l f) = 𝔛.series (l h) f := by
  unfold series; exact (𝔛.exists_system x).choose_spec.1 l h f

@[simp] theorem constantCoeff_series (h : x ∈ U) (f : 𝔛.O U) : (𝔛.series h f).constantCoeff = 𝔛.ev h f := by
  unfold series; exact (𝔛.exists_system x).choose_spec.2.1 h f

theorem exists_series (c : 𝔛.IsChart U) (h : x ∈ U) (n : ℤ) (φ : 𝔛.Series) (N : ℕ) :
    ∃ f ∈ 𝔛.deg U n, ∀ α : Fin 𝔛.d →₀ ℕ, α.degree < N → (𝔛.series h f).coeff α = φ.coeff α := by
  obtain ⟨g, hg, m⟩ : ∃ g ∈ 𝔛.deg _ n, 𝔛.series (𝔛.mem_chart x) g - φ ∈ maximalIdeal _ ^ N := by
    unfold series; exact (𝔛.exists_system x).choose_spec.2.2 φ N n
  obtain ⟨f, hf, b, l⟩ := 𝔛.exists_basic_le c h (𝔛.mem_chart x)
  obtain ⟨a, ha, i⟩ := 𝔛.exists_approx c h hf b (𝔛.res_mem l hg) N
  have := (maximalIdeal _).le_comap_pow (𝔛.series b) N
    (Ideal.pow_right_mono (Ideal.map_le_iff_le_comap.2 fun a m => Chart.mem_maximalIdeal.2 (by simpa using m)) N i)
  exact ⟨a, ha, by simpa [sub_eq_zero] using mem_maximalIdeal_pow.1 (add_mem this m)⟩

noncomputable def series₀ (h : x ∈ U) : 𝔛.deg U 0 →ₐ[k] 𝔛.Series := (𝔛.series h).comp (IsScalarTower.toAlgHom k _ _)

@[simp] theorem series₀_apply (h : x ∈ U) (f : 𝔛.deg U 0) : 𝔛.series₀ h f = 𝔛.series h f := rfl

theorem isTaylor (c : 𝔛.IsChart U) (h : x ∈ U) : IsTaylor (𝔛.series₀ h) := (𝔛.exists_basis c).choose_spec.isTaylor fun φ N =>
  let ⟨f, m, e⟩ := 𝔛.exists_series c h 0 φ N
  ⟨⟨f, m⟩, mem_maximalIdeal_pow.2 fun α l => sub_eq_zero.2 (e α l)⟩

theorem exists_mul_mem (c : 𝔛.IsChart U) (h : x ∈ U) {J : Ideal (𝔛.O U)} (hJ : J.IsHomogeneous (𝔛.deg U)) {f : 𝔛.O U}
    (m : f ∈ 𝔛.deg U n) (e : ∀ N, 𝔛.series h f ∈ J.map (𝔛.series h) ⊔ maximalIdeal _ ^ N) :
    ∃ s ∈ 𝔛.deg U 0, 𝔛.ev h s ≠ 0 ∧ s * f ∈ J := by
  obtain ⟨g, u, -, hu, rfl⟩ := 𝔛.exists_eq_mul_unit c m
  have := 𝔛.noetherian c
  rw [← Chart.map_comap (𝔛.exists_units c) hJ, ← Ideal.map_coe (𝔛.series h), Ideal.map_map, map_mul] at e
  obtain ⟨s, ne, m⟩ := (𝔛.isTaylor c h).exists_mul_mem (f := g) fun N => (Ideal.mul_unit_mem_iff_mem _ (hu.map _)).1 (e N)
  exact ⟨s, s.2, by simpa using ne, mul_assoc s.1 .. ▸ J.mul_mem_right u m⟩

theorem mem_of_jets (c : 𝔛.IsChart U) {J : Ideal (𝔛.O U)} (hJ : J.IsHomogeneous (𝔛.deg U)) {f : 𝔛.O U} (m : f ∈ 𝔛.deg U n)
    (e : ∀ x (h : x ∈ U) N, 𝔛.series h f ∈ J.map (𝔛.series h) ⊔ maximalIdeal _ ^ N) : f ∈ J := by
  simpa using 𝔛.one_mem_of_forall c ((J.colon {f}).comap (algebraMap _ _)) fun x h =>
    let ⟨s, hs, ne, i⟩ := 𝔛.exists_mul_mem c h hJ m (e x h); ⟨⟨s, hs⟩, Submodule.mem_colon_singleton.2 i, ne⟩

theorem mem_of_series (c : 𝔛.IsChart U) {J : Ideal (𝔛.O U)} (hJ : J.IsHomogeneous (𝔛.deg U)) {f : 𝔛.O U} (m : f ∈ 𝔛.deg U n)
    (e : ∀ x (h : x ∈ U), 𝔛.series h f ∈ J.map (𝔛.series h)) : f ∈ J := 𝔛.mem_of_jets c hJ m fun x h _ => Ideal.mem_sup_left (e x h)

theorem mem_of_series₀ (c : 𝔛.IsChart U) {J : Ideal (𝔛.deg U 0)} {f : 𝔛.deg U 0}
    (e : ∀ x (h : x ∈ U), 𝔛.series h f ∈ J.map (𝔛.series₀ h)) : f ∈ J := by
  have := 𝔛.noetherian c
  simpa using 𝔛.one_mem_of_forall c (J.colon {f}) fun x h =>
    let ⟨s, ne, i⟩ := (𝔛.isTaylor c h).exists_mul_mem fun _ => Ideal.mem_sup_left (e x h); ⟨s, Submodule.mem_colon_singleton.2 i, by simpa using ne⟩

theorem exists_res_eq_zero (h : x ∈ U) {f : 𝔛.O U} (m : f ∈ 𝔛.deg U n) (e : 𝔛.series h f = 0) :
    ∃ V, ∃ l : V ≤ U, x ∈ V ∧ 𝔛.res l f = 0 := by
  obtain ⟨V, l, c, v⟩ := 𝔛.exists_chart h
  obtain ⟨s, hs, ne, z⟩ := 𝔛.exists_mul_mem c v (.bot _) (𝔛.res_mem l m) (by simp [e])
  exact ⟨_, (𝔛.basic_le s).trans l, (𝔛.mem_basic hs).2 ⟨v, ne⟩,
    (𝔛.isUnit_res_basic c hs).mul_right_eq_zero.1 (by simpa using congrArg (𝔛.res (𝔛.basic_le s)) (Ideal.mem_bot.1 z))⟩

omit [Fact p.Prime] [CharP k p] [IsAlgClosed k] in
theorem exists_subcover {V : U → Opens 𝔛.Z} (h : ∀ x, x.1 ∈ V x) : ∃ s : Finset U, ∀ x ∈ U, ∃ i : s, x ∈ V i :=
  ((NoetherianSpace.isCompact U.1).elim_finite_subcover (fun x => (V x : Set 𝔛.Z)) (fun x => (V x).2) fun x u => Set.mem_iUnion.2 ⟨_, h ⟨x, u⟩⟩).imp
    fun _ l _ u => let ⟨i, m, v⟩ := Set.mem_iUnion₂.1 (l u); ⟨⟨i, m⟩, v⟩

theorem eq_zero_of_series {f : 𝔛.O U} (m : f ∈ 𝔛.deg U n) (e : ∀ x (h : x ∈ U), 𝔛.series h f = 0) : f = 0 := by
  choose V l v z using fun x : U => 𝔛.exists_res_eq_zero x.2 m (e ..)
  obtain ⟨s, cov⟩ := 𝔛.exists_subcover v
  exact 𝔛.locality (fun i : s => l i) cov m fun i => z i

noncomputable abbrev taylor (x : 𝔛.Z) : 𝔛.O ⊤ →ₐ[k] 𝔛.Series := 𝔛.series (Opens.mem_top x)

theorem eventually_series_ne (h : x ∈ U) {f : 𝔛.O U} (m : f ∈ 𝔛.deg U n) (ne : 𝔛.series h f ≠ 0) : ∀ᶠ y in 𝓝 x, ∀ h : y ∈ U, 𝔛.series h f ≠ 0 := by
  obtain ⟨V, l, c, v⟩ := 𝔛.exists_chart h
  obtain ⟨g, u, -, hu, e⟩ := 𝔛.exists_eq_mul_unit c (𝔛.res_mem l m)
  have E (y) (v : y ∈ V) : 𝔛.series (l v) f = 0 ↔ 𝔛.series v g = 0 := by rw [← 𝔛.series_res l v, e, map_mul, (hu.map _).mul_left_eq_zero]
  have := 𝔛.noetherian c
  obtain ⟨s, hs⟩ := (LinearMap.ker (LinearMap.toSpanSingleton (𝔛.deg V 0) _ g) |> IsNoetherian.noetherian)
  have : ∀ a ∈ s, ∀ᶠ y in 𝓝 x, ∀ v : y ∈ V, 𝔛.ev v a = 0 := fun a i => by
    have z : a * g = 0 := hs.le (Ideal.subset_span i)
    obtain ⟨W, l', w, z⟩ := 𝔛.exists_res_eq_zero v a.2 (by simpa [← E, ne] using congrArg (𝔛.series₀ v) z)
    exact (W.2.eventually_mem w).mono fun y w _ => by simpa using congrArg (𝔛.ev w) z
  filter_upwards [(eventually_all_finset s).2 this, V.2.eventually_mem v] with y z v _ zero
  obtain ⟨a, ne, i⟩ := (𝔛.isTaylor c v).exists_mul_mem (J := ⊥) (f := g) (by simp [(E y v).1 zero])
  exact ne (by simpa using (Ideal.span_le (I := RingHom.ker (𝔛.ev₀ v))).2 (fun a i => z a i v) (hs.ge i))

theorem eq_zero_of_taylor (x : 𝔛.Z) {f : 𝔛.O ⊤} (m : f ∈ 𝔛.deg ⊤ n) (e : 𝔛.taylor x f = 0) : f = 0 := by
  refine 𝔛.eq_zero_of_series m fun y _ => Set.eq_univ_iff_forall.1 (IsClopen.eq_univ (s := {x | 𝔛.taylor x f = 0}) ⟨⟨?_⟩, ?_⟩ ⟨x, e⟩) y <;>
    refine isOpen_iff_eventually.2 fun x e => ?_
  · exact (𝔛.eventually_series_ne _ m e).mono fun _ h => h _
  · obtain ⟨V, l, v, z⟩ := 𝔛.exists_res_eq_zero _ m e
    exact (V.2.eventually_mem v).mono fun y v => by simpa using congrArg (𝔛.series v) z

theorem exists_det (c : 𝔛.IsChart U) (y : Fin 𝔛.d → 𝔛.deg U 0) :
    ∃ j : 𝔛.deg U 0, (IsPBasis p y ↔ IsUnit j) ∧ ∀ x (h : x ∈ U), linearDet (fun i => 𝔛.series h (y i)) ≠ 0 ↔ 𝔛.ev h j ≠ 0 := by
  obtain ⟨z, b⟩ := 𝔛.exists_basis c
  refine ⟨_, b.iff_det k, fun x h => ?_⟩
  simp only [← series₀_apply, b.linearDet_eq _ y, mul_ne_zero_iff_right ((𝔛.isTaylor c h).linearDet_ne_zero b), ← constantCoeff_series]

theorem isPBasis_iff (c : 𝔛.IsChart U) {y : Fin 𝔛.d → 𝔛.deg U 0} :
    IsPBasis p y ↔ ∀ x (h : x ∈ U), linearDet (fun i => 𝔛.series h (y i)) ≠ 0 := by
  obtain ⟨j, a, b⟩ := 𝔛.exists_det c y
  simp only [a, b]
  exact ⟨fun u x h => (u.map (𝔛.ev₀ h)).ne_zero, fun ne => let ⟨g, m, e⟩ := 𝔛.exists_inverse c j.2 ne; .of_mul_eq_one ⟨g, m⟩ (Subtype.ext e)⟩

theorem isPBasis_res (l : V ≤ U) (c : 𝔛.IsChart U) (c' : 𝔛.IsChart V) {y : Fin 𝔛.d → 𝔛.deg U 0} (h : IsPBasis p y) :
    IsPBasis p fun i => 𝔛.res₀ l (y i) := (𝔛.isPBasis_iff c').2 fun x v => by simpa using (𝔛.isPBasis_iff c).1 h x (l v)

theorem exists_isPBasis (h : x ∈ U) {y : Fin 𝔛.d → 𝔛.deg U 0} (e : linearDet (fun i => 𝔛.series h (y i)) ≠ 0) :
    ∃ V, ∃ l : V ≤ U, 𝔛.IsChart V ∧ x ∈ V ∧ IsPBasis p fun i => 𝔛.res₀ l (y i) := by
  obtain ⟨V, l, c, v⟩ := 𝔛.exists_chart h
  obtain ⟨j, -, b⟩ := 𝔛.exists_det c fun i => 𝔛.res₀ l (y i)
  have c' := 𝔛.isChart_basic c j.2
  refine ⟨_, (𝔛.basic_le _).trans l, c', (𝔛.mem_basic j.2).2 ⟨v, (b x v).1 (by simpa using e)⟩, (𝔛.isPBasis_iff c').2 fun z w => ?_⟩
  simpa using (b z _).2 ((𝔛.mem_basic j.2).1 w).2

def IsGerm (n : ℤ) (x : 𝔛.Z) (F : 𝔛.Z → 𝔛.Series) : Prop := ∃ U : Opens 𝔛.Z, x ∈ U ∧ ∃ f ∈ 𝔛.deg U n, ∀ y (h : y ∈ U), 𝔛.series h f = F y

theorem exists_series_eq {F : 𝔛.Z → 𝔛.Series} (h : ∀ x ∈ U, 𝔛.IsGerm n x F) : ∃ f ∈ 𝔛.deg U n, ∀ x (h : x ∈ U), 𝔛.series h f = F x := by
  choose V v f m e using fun x : U => h x x.2
  obtain ⟨s, cov⟩ := 𝔛.exists_subcover (V := fun x => U ⊓ V x) fun x => ⟨x.2, v x⟩
  have m (i : s) := 𝔛.res_mem (inf_le_right : U ⊓ _ ≤ _) (m i)
  obtain ⟨g, hg, E⟩ := 𝔛.glue (fun _ => inf_le_left) cov m fun i j =>
    sub_eq_zero.1 (𝔛.eq_zero_of_series (sub_mem (𝔛.res_mem _ (m i)) (𝔛.res_mem _ (m j))) (by simp [e]))
  exact ⟨g, hg, fun x u => let ⟨i, w⟩ := cov x u; by simpa [e] using congrArg (𝔛.series w) (E i)⟩

theorem exists_taylor_eq {F : 𝔛.Z → 𝔛.Series} (h : ∀ x, 𝔛.IsGerm n x F) : ∃ f ∈ 𝔛.deg ⊤ n, ∀ x, 𝔛.taylor x f = F x :=
  let ⟨f, m, e⟩ := 𝔛.exists_series_eq (U := ⊤) fun x _ => h x; ⟨f, m, fun x => e x _⟩

end RamanujanBound.Formal.Space
