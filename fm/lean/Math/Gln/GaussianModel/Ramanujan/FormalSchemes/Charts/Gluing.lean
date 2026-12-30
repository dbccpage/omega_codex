import Gln.GaussianModel.Ramanujan.FormalSchemes.Charts.TaylorSeries

namespace RamanujanBound.Formal.Space

open TopologicalSpace Filter Topology

variable {k : Type} [Field k] {p : ℕ} (𝔛 : Space k p) {U V : Opens 𝔛.Z} {x : 𝔛.Z} {n : ℤ} {F : 𝔛.Z → 𝔛.Series}

theorem exists_chart_forall {P : 𝔛.Z → Prop} (h : ∀ᶠ y in 𝓝 x, P y) : ∃ V, 𝔛.IsChart V ∧ x ∈ V ∧ ∀ y ∈ V, P y :=
  let ⟨U, h, o, u⟩ := eventually_nhds_iff.1 h
  let ⟨V, l, c, v⟩ := 𝔛.exists_chart (U := ⟨U, o⟩) u
  ⟨V, c, v, fun y v => h y (l v)⟩

theorem eventually_forall_mem {P : ℕ → 𝔛.Z → Prop} (h : ∀ x ∈ U, ∃ V : Opens 𝔛.Z, x ∈ V ∧ ∀ᶠ m in atTop, ∀ y ∈ V, P m y) :
    ∀ᶠ m in atTop, ∀ x ∈ U, P m x := by
  choose V v e using fun x : U => h x x.2
  obtain ⟨s, cov⟩ := 𝔛.exists_subcover v
  exact (eventually_all.2 fun i : s => e i).mono fun m e x u => let ⟨i, v⟩ := cov x u; e i x v

variable [hp : Fact p.Prime] [CharP k p] [IsAlgClosed k]

noncomputable def tAt (x : 𝔛.Z) (j : Fin 𝔛.c) : 𝔛.Series := 𝔛.series (𝔛.mem_chart x) (𝔛.t _ j)

noncomputable def idealAt (x : 𝔛.Z) : Ideal 𝔛.Series := .span (.range (𝔛.tAt x))

theorem map_span_series (c : 𝔛.IsChart U) (h : x ∈ U) {s : Set (Fin 𝔛.c)} (l : IsLowerSet s) :
    (Ideal.span (𝔛.t U '' s)).map (𝔛.series h) = .span (𝔛.tAt x '' s) := by
  obtain ⟨V, le, c', v⟩ := 𝔛.exists_chart (U := U ⊓ 𝔛.chart x) ⟨h, 𝔛.mem_chart x⟩
  unfold tAt
  simpa [Ideal.map_span, Set.image_image] using congrArg (Ideal.map (𝔛.series v))
    ((𝔛.map_span (le.trans inf_le_left) c c' l).trans (𝔛.map_span (le.trans inf_le_right) (𝔛.isChart_chart x) c' l).symm)

theorem map_ideal_series (c : 𝔛.IsChart U) (h : x ∈ U) : (𝔛.ideal U).map (𝔛.series h) = 𝔛.idealAt x := by
  simpa [ideal, idealAt] using 𝔛.map_span_series c h isLowerSet_univ

theorem map_ideal₀ (c : 𝔛.IsChart U) (h : x ∈ U) : (𝔛.ideal₀ U).map (𝔛.series₀ h) = 𝔛.idealAt x := by
  conv_rhs => rw [← 𝔛.map_ideal_series c h, ← Chart.map_comap (𝔛.exists_units c) (𝔛.isHomogeneous_ideal c), ← Ideal.map_coe, Ideal.map_map]
  rfl

theorem idealAt_le (x : 𝔛.Z) : 𝔛.idealAt x ≤ IsLocalRing.maximalIdeal _ :=
  𝔛.map_ideal_series (𝔛.isChart_chart x) (𝔛.mem_chart x) ▸ Ideal.map_le_iff_le_comap.2 fun _ m =>
    Chart.mem_maximalIdeal.2 (by simpa using 𝔛.ev_eq_zero (𝔛.isChart_chart x) _ m)

theorem series_mem_pow (c : 𝔛.IsChart U) (h : x ∈ U) {f : 𝔛.O U} {N : ℕ} (m : f ∈ 𝔛.ideal U ^ N) : 𝔛.series h f ∈ 𝔛.idealAt x ^ N := by
  rw [← 𝔛.map_ideal_series c h, ← Ideal.map_pow]; exact Ideal.mem_map_of_mem _ m

theorem mem_ideal_pow (c : 𝔛.IsChart U) {f : 𝔛.O U} (m : f ∈ 𝔛.deg U n) {N : ℕ} :
    f ∈ 𝔛.ideal U ^ N ↔ ∀ x (h : x ∈ U), 𝔛.series h f ∈ 𝔛.idealAt x ^ N :=
  ⟨fun m _ h => 𝔛.series_mem_pow c h m, fun e => 𝔛.mem_of_series c (𝔛.isHomogeneous_pow (𝔛.isHomogeneous_ideal c) N) m
    (by simpa only [Ideal.map_pow, 𝔛.map_ideal_series c])⟩

theorem exists_res_mem (h : x ∈ U) {f : 𝔛.O U} (m : f ∈ 𝔛.deg U n) {N : ℕ} (e : 𝔛.series h f ∈ 𝔛.idealAt x ^ N) :
    ∃ V, ∃ l : V ≤ U, x ∈ V ∧ ∀ W (l' : W ≤ V), 𝔛.IsChart W → 𝔛.res (l'.trans l) f ∈ 𝔛.ideal W ^ N := by
  obtain ⟨V, l, c, v⟩ := 𝔛.exists_chart h
  obtain ⟨s, hs, ne, i⟩ := 𝔛.exists_mul_mem c v (𝔛.isHomogeneous_pow (𝔛.isHomogeneous_ideal c) N) (𝔛.res_mem l m) fun _ =>
    Ideal.mem_sup_left (by simpa only [Ideal.map_pow, 𝔛.map_ideal_series c, series_res])
  refine ⟨_, (𝔛.basic_le s).trans l, (𝔛.mem_basic hs).2 ⟨v, ne⟩, fun W l' c' => ?_⟩
  rw [← Ideal.unit_mul_mem_iff_mem _ ((𝔛.isUnit_res_basic c hs).map (𝔛.res l'))]
  simpa [Ideal.map_pow, 𝔛.map_ideal _ c c'] using Ideal.mem_map_of_mem (𝔛.res (l'.trans (𝔛.basic_le s))) i

theorem exists_isGerm {f : 𝔛.O U} (m : f ∈ 𝔛.deg U n) : ∃ F, (∀ x ∈ U, 𝔛.IsGerm n x F) ∧ ∀ x (h : x ∈ U), F x = 𝔛.series h f := by
  classical
  exact ⟨fun x => if h : x ∈ U then 𝔛.series h f else 0, fun x u => ⟨U, u, f, m, fun _ h => by simp [h]⟩, fun _ h => by simp [h]⟩

theorem exists_germs {ι : Type*} [Fintype ι] {G : ι → 𝔛.Z → 𝔛.Series} {e : ι → ℤ} (hF : 𝔛.IsGerm n x F) (hG : ∀ i, 𝔛.IsGerm (e i) x (G i))
    (h : F x ∈ Ideal.span (.range fun i => G i x)) :
    ∃ H : ι → 𝔛.Z → 𝔛.Series, (∀ i, 𝔛.IsGerm (n - e i) x (H i)) ∧ ∀ᶠ y in 𝓝 x, F y = ∑ i, H i y * G i y := by
  obtain ⟨U, u, f, hf, eF⟩ := hF
  choose W w g hg eG using hG
  obtain ⟨V, c, v, le⟩ := 𝔛.exists_chart_forall ((U.2.eventually_mem u).and (eventually_all.2 fun i => (W i).2.eventually_mem (w i)))
  have l : V ≤ U := fun y v => (le y v).1
  have l' (i) : V ≤ W i := fun y v => (le y v).2 i
  obtain ⟨s, hs, ne, m⟩ := 𝔛.exists_mul_mem c v (Ideal.homogeneous_span _ (.range fun i => 𝔛.res (l' i) (g i))
    (Set.forall_mem_range.2 fun i => ⟨_, 𝔛.res_mem _ (hg i)⟩)) (𝔛.res_mem l hf) fun _ =>
      Ideal.mem_sup_left (by simpa only [Ideal.map_span, ← Set.range_comp', series_res, eF, eG])
  have m := Ideal.mem_map_of_mem (𝔛.res (𝔛.basic_le s)) m
  rw [map_mul, Ideal.unit_mul_mem_iff_mem _ (𝔛.isUnit_res_basic c hs), Ideal.map_span, ← Set.range_comp'] at m
  obtain ⟨a, ha, E⟩ := Chart.exists_coeffs (fun i => 𝔛.res_mem _ (𝔛.res_mem _ (hg i))) (𝔛.res_mem _ (𝔛.res_mem _ hf)) m
  choose H germ eH using fun i => 𝔛.exists_isGerm (ha i)
  have b := (𝔛.mem_basic hs).2 ⟨v, ne⟩
  exact ⟨H, fun i => germ i x b, ((𝔛.basic s).2.eventually_mem b).mono fun y (b : y ∈ 𝔛.basic s) => by
    simpa [eF, eG, eH _ y b] using congrArg (𝔛.series b) E.symm⟩

def IsGermMod (N : ℕ) (n : ℤ) (x : 𝔛.Z) (F : 𝔛.Z → 𝔛.Series) : Prop :=
  ∃ G, 𝔛.IsGerm n x G ∧ ∀ᶠ y in 𝓝 x, G y - F y ∈ 𝔛.idealAt y ^ N

theorem eventually_pow_mul {N : ℕ} {e : ℤ} {f : 𝔛.O U} (hf : f ∈ 𝔛.deg U e) (hF : ∀ x ∈ U, 𝔛.IsGermMod N n x F)
    (h : ∀ x ∈ 𝔛.basic f, F x ∈ 𝔛.idealAt x ^ N) : ∀ᶠ m : ℕ in atTop, ∀ x (u : x ∈ U), 𝔛.series u f ^ m * F x ∈ 𝔛.idealAt x ^ N := by
  refine (𝔛.eventually_forall_mem (U := U) (P := fun m x => ∀ u : x ∈ U, 𝔛.series u f ^ m * F x ∈ 𝔛.idealAt x ^ N) fun x u => ?_).mono
    fun _ h x u => h x u u
  obtain ⟨G, ⟨W, w, g, hg, eG⟩, ev⟩ := hF x u
  obtain ⟨V, c, v, le⟩ := 𝔛.exists_chart_forall ((U.2.eventually_mem u).and ((W.2.eventually_mem w).and ev))
  have l : V ≤ U := fun y v => (le y v).1
  have l' : V ≤ W := fun y v => (le y v).2.1
  have hf' := 𝔛.res_mem l hf
  refine ⟨V, v, (𝔛.eventually_kernel (N := N) c (𝔛.basic_le _) hf' (𝔛.isBasic_basic hf') (𝔛.res_mem l' hg) ?_).mono fun m i y v u => ?_⟩
  · refine (𝔛.mem_ideal_pow (𝔛.isChart_basic c hf') (𝔛.res_mem _ (𝔛.res_mem l' hg))).2 fun y b => ?_
    obtain ⟨v, ne⟩ := (𝔛.mem_basic hf').1 b
    simpa [eG] using add_mem (le y v).2.2 (h y ((𝔛.mem_basic hf).2 ⟨l v, by simpa using ne⟩))
  · simpa [eG, mul_sub] using sub_mem (𝔛.series_mem_pow c v i) (Ideal.mul_mem_left _ (𝔛.series u f ^ m) (le y v).2.2)

theorem exists_of_isGermMod (c : 𝔛.IsChart U) {N : ℕ} (h : ∀ x ∈ U, 𝔛.IsGermMod N n x F) :
    ∃ f ∈ 𝔛.deg U n, ∀ x (h : x ∈ U), 𝔛.series h f - F x ∈ 𝔛.idealAt x ^ N := by
  let J : Ideal (𝔛.deg U 0) :=
    { carrier := {s | ∃ f ∈ 𝔛.deg U n, ∀ x (h : x ∈ U), 𝔛.series h f - 𝔛.series h s * F x ∈ 𝔛.idealAt x ^ N}
      zero_mem' := ⟨0, by simp⟩
      add_mem' := fun ⟨_, a, u⟩ ⟨_, b, v⟩ => ⟨_, add_mem a b, fun x h => by simpa [add_mul, add_sub_add_comm] using add_mem (u x h) (v x h)⟩
      smul_mem' := fun s _ ⟨_, a, u⟩ => ⟨_, Chart.mul_mem s.2 a, fun x h => by
        simpa [mul_sub, mul_assoc] using Ideal.mul_mem_left _ (𝔛.series h s) (u x h)⟩ }
  suffices 1 ∈ J by simpa [J] using this
  refine 𝔛.one_mem_of_forall c J fun x u => ?_
  obtain ⟨G, ⟨W, w, g, hg, eG⟩, ev⟩ := h x u
  obtain ⟨V, -, v, le⟩ := 𝔛.exists_chart_forall ev
  obtain ⟨f, hf, b, l⟩ := 𝔛.exists_basic_le (V := V ⊓ W) c u ⟨v, w⟩
  obtain ⟨m, a, ha, i⟩ := (𝔛.eventually_fraction c (𝔛.basic_le f) hf (𝔛.isBasic_basic hf) (𝔛.res_mem (l.trans inf_le_right) hg) N).exists
  rw [mul_zero, zero_add] at ha
  obtain ⟨A, -, eA⟩ := 𝔛.exists_isGerm ha
  obtain ⟨B, -, eB⟩ := 𝔛.exists_isGerm hf
  refine (𝔛.eventually_pow_mul (N := N) (n := n) (F := fun y => A y - B y ^ m * F y) hf (fun y u => ?_) fun y b => ?_).exists.elim fun j e => ?_
  · obtain ⟨G, ⟨W, w, g, hg, eG⟩, ev⟩ := h y u
    refine ⟨fun y => A y - B y ^ m * G y, ⟨U ⊓ W, ⟨u, w⟩, _, sub_mem (𝔛.res_mem inf_le_left ha)
      (Chart.mul_mem (Chart.pow_mem (𝔛.res_mem inf_le_left hf) m) (𝔛.res_mem inf_le_right hg)), fun z h => by simp [eA z h.1, eB z h.1, eG]⟩, ?_⟩
    exact ev.mono fun z => Ideal.mem_of_dvd _ ⟨-B z ^ m, by ring⟩
  · refine Set.mem_of_eq_of_mem ?_ (sub_mem (Ideal.mul_mem_left _ (B y ^ m) (le y (l b).1)) (𝔛.series_mem_pow (𝔛.isChart_basic c hf) b i))
    simp [eA y (𝔛.basic_le f b), eB y (𝔛.basic_le f b), eG, mul_sub]
  · refine ⟨⟨f, hf⟩ ^ (j + m), ⟨_, Chart.mul_mem (Chart.pow_mem hf j) ha, fun y u => ?_⟩, by simp [((𝔛.mem_basic hf).1 b).2]⟩
    simpa [eA y u, eB y u, mul_sub, pow_add, mul_assoc] using e y u

theorem isGerm_of_forall (h : ∀ N, ∀ x ∈ U, 𝔛.IsGermMod N n x F) (hx : x ∈ U) : 𝔛.IsGerm n x F := by
  obtain ⟨V, l, c, v⟩ := 𝔛.exists_chart hx
  choose f m e using fun N => 𝔛.exists_of_isGermMod c fun x v => h N x (l v)
  obtain ⟨g, hg, E⟩ := 𝔛.exists_limit c (.bot _) (𝔛.isHomogeneous_ideal c) le_rfl m fun N => Ideal.mem_sup_right <|
    (𝔛.mem_ideal_pow c (sub_mem (m _) (m _))).2 fun x v => by simpa using sub_mem (Ideal.pow_le_pow_right N.le_succ (e _ x v)) (e N x v)
  exact ⟨V, v, g, hg, fun y v => Chart.eq_of_forall_pow fun N => Ideal.pow_right_mono (𝔛.idealAt_le y) N <| by
    simpa using add_mem (𝔛.series_mem_pow (f := g - f N) c v (by simpa using E N)) (e N y v)⟩

theorem exists_order (N : ℕ) : ∃ m : ℕ, ∀ n x F, 𝔛.IsGerm n x F → (∀ᶠ y in 𝓝 x, m ≤ (F y).order) → F x ∈ 𝔛.idealAt x ^ N := by
  refine (𝔛.eventually_forall_mem (U := ⊤) (P := fun m x => ∀ n F, 𝔛.IsGerm n x F → (∀ᶠ y in 𝓝 x, m ≤ (F y).order) → F x ∈ 𝔛.idealAt x ^ N)
    fun x u => ?_).exists.imp fun m h n x => h x trivial n
  obtain ⟨U, -, c, u⟩ := 𝔛.exists_chart u
  obtain ⟨y, hy⟩ := 𝔛.exists_basis c
  have := 𝔛.noetherian c
  obtain ⟨j, hj⟩ := (𝔛.ideal₀ U).exists_radical_pow_le_of_fg (IsNoetherian.noetherian _)
  refine ⟨U, u, (eventually_ge_atTop (𝔛.d * p ^ (j * N) + 1)).mono fun m big x u n F ⟨W, w, g, hg, eF⟩ ev => ?_⟩
  obtain ⟨V, -, v, le⟩ := 𝔛.exists_chart_forall ev
  obtain ⟨f, hf, b, l⟩ := 𝔛.exists_basic_le (V := V ⊓ W) c u ⟨v, w⟩
  have c' := 𝔛.isChart_basic c hf
  obtain ⟨g₀, t, -, ht, e⟩ := 𝔛.exists_eq_mul_unit c' (𝔛.res_mem (l.trans inf_le_right) hg)
  have E {z} (b : z ∈ 𝔛.basic f) (J : Ideal _) : F z ∈ J ↔ 𝔛.series₀ b g₀ ∈ J := by
    rw [← eF z (l b).2, ← 𝔛.series_res (l.trans inf_le_right) b, e, map_mul, J.mul_unit_mem_iff_mem (ht.map _)]; rfl
  have hy := 𝔛.isPBasis_res (𝔛.basic_le f) c c' hy
  obtain ⟨s, rfl⟩ := (hy.pow k (j * N)).2 g₀
  rw [E b, map_sum]
  refine sum_mem fun α _ => ?_
  have zero {z} (b : z ∈ 𝔛.basic f) : 𝔛.ev b (s α) = 0 := hy.coeff_eq_zero (𝔛.ev₀ b) (Ideal.pow_right_mono
    (fun _ m => (𝔛.constantCoeff_series ..).symm.trans (Chart.mem_maximalIdeal.1 m)) _ ((𝔛.isTaylor c' b).mem_pow ((E b _).1
      (mem_maximalIdeal_pow.2 fun _ lt => MvPowerSeries.coeff_of_lt_order ((Nat.cast_lt.2 (lt.trans_le big)).trans_le (le z (l b).1)))))) α
  rw [map_mul, map_pow, ← 𝔛.map_ideal₀ c u]
  refine Ideal.mul_mem_right _ _ (Ideal.pow_right_mono (Ideal.map_mono hj) N ?_)
  rw [Ideal.map_pow, ← pow_mul]
  refine Ideal.pow_le_pow_right (Nat.lt_pow_self hp.out.one_lt).le (Ideal.pow_mem_pow ?_ _)
  obtain ⟨r, a, ha, i⟩ := 𝔛.fraction (𝔛.basic_le f) 1 c hf (𝔛.isBasic_basic hf) (s α).2
  have A := Ideal.mem_map_of_mem (𝔛.series₀ u) <| 𝔛.mem_radical c le_rfl (f := ⟨f, hf⟩ * ⟨a, ha⟩) fun z u _ => by
    refine (map_mul ..).trans (mul_eq_zero.2 (or_iff_not_imp_left.2 fun ne => ?_))
    simpa [zero] using 𝔛.ev_eq_zero c' ((𝔛.mem_basic hf).2 ⟨u, ne⟩) (Chart.mem_pow_one.1 i)
  have B := Ideal.map_mono (𝔛.ideal₀ U).le_radical ((𝔛.map_ideal₀ c u).ge (Chart.mem_pow_one.1 (𝔛.series_mem_pow c' b i)))
  rw [← Ideal.unit_mul_mem_iff_mem _ (((𝔛.isUnit_res_basic c hf).map (𝔛.series b)).pow (r + 1))]
  simpa [mul_sub, pow_succ', mul_assoc] using add_mem A (Ideal.mul_mem_left _ (𝔛.series u f) B)

end RamanujanBound.Formal.Space
