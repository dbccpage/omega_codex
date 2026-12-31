import Gln.Reciprocity.FontaineMazur.Ground.Lattice.ChartExists

noncomputable section

open Set Filter Topology MeasureTheory
open scoped CompactlySupported

namespace FontaineMazurTheory.Depth

variable {Λ : DepthSpace} {e δ η : Λ} {P : Set Λ}

namespace Spectrum

structure IsCone (P : Set Λ) : Prop where
  of_nonneg : ∀ {δ}, 0 ≤ δ → δ ∈ P
  add : ∀ {δ η}, δ ∈ P → η ∈ P → δ + η ∈ P
  inf : ∀ {δ η}, δ ∈ P → η ∈ P → δ ⊓ η ∈ P
  smul : ∀ {a : ℝ} {δ}, 0 ≤ a → δ ∈ P → a • δ ∈ P

theorem IsCone.mono (h : IsCone P) (m : δ ∈ P) (le : δ ≤ η) : η ∈ P := by
  simpa using h.add m (h.of_nonneg (sub_nonneg.2 le))

theorem IsCone.adjoin (h : IsCone P) (he : 0 ≤ e) : IsCone {δ | ∃ t : ℝ, 0 ≤ t ∧ δ + t • e ∈ P} where
  of_nonneg le := ⟨0, le_rfl, by simpa using h.of_nonneg le⟩
  add := fun ⟨s, hs, m⟩ ⟨t, ht, m'⟩ => ⟨s + t, by positivity, h.mono (h.add m m') (le_of_eq (by module))⟩
  inf := fun ⟨s, hs, m⟩ ⟨t, ht, m'⟩ => ⟨s + t, by positivity, h.mono (h.inf m m') (by rw [inf_add]; gcongr <;> linarith)⟩
  smul {a _} ha := fun ⟨s, hs, m⟩ => ⟨a * s, by positivity, h.mono (h.smul ha m) (le_of_eq (by module))⟩

theorem exists_total_cone {b : Λ} (hb : ¬0 ≤ b) : ∃ P, IsCone P ∧ b ∉ P ∧ ∀ δ, δ ∈ P ∨ -δ ∈ P := by
  obtain ⟨P, -, ⟨cone, not⟩, max⟩ := zorn_subset_nonempty {P | IsCone P ∧ b ∉ P} (fun s sub chain ⟨Q, hQ⟩ => by
    have two {δ η : Λ} : δ ∈ ⋃₀ s → η ∈ ⋃₀ s → ∃ P ∈ s, δ ∈ P ∧ η ∈ P := fun ⟨P, hP, m⟩ ⟨Q, hQ, m'⟩ =>
      (chain.directedOn P hP Q hQ).imp fun _ h => ⟨h.1, h.2.1 m, h.2.2 m'⟩
    exact ⟨⋃₀ s, ⟨⟨fun le => ⟨Q, hQ, (sub hQ).1.of_nonneg le⟩,
      fun m m' => (two m m').imp fun _ h => ⟨h.1, (sub h.1).1.add h.2.1 h.2.2⟩,
      fun m m' => (two m m').imp fun _ h => ⟨h.1, (sub h.1).1.inf h.2.1 h.2.2⟩,
      fun ha ⟨P, hP, m⟩ => ⟨P, hP, (sub hP).1.smul ha m⟩⟩, fun ⟨P, hP, m⟩ => (sub hP).2 m⟩, fun _ => subset_sUnion_of_mem⟩)
    {δ | 0 ≤ δ} ⟨⟨id, add_nonneg, le_inf, smul_nonneg⟩, hb⟩
  have key {δ : Λ} (h : -δ ∉ P) : ∃ t : ℝ, 0 ≤ t ∧ b + t • δ⁺ ∈ P := by
    contrapose h
    exact max ⟨cone.adjoin (posPart_nonneg δ), h⟩ (fun η m => ⟨0, le_rfl, by simpa⟩)
      ⟨1, zero_le_one, cone.of_nonneg (by simpa using le_posPart δ)⟩
  refine ⟨P, cone, not, fun δ => ?_⟩
  by_contra! h
  obtain ⟨s, hs, m⟩ := key h.2
  obtain ⟨t, ht, m'⟩ := key (δ := -δ) (by simpa using h.1)
  have := cone.inf m m'
  rw [← add_inf, posPart_neg, smul_inf_smul_eq_zero (posPart_inf_negPart_eq_zero δ) hs ht, add_zero] at this
  exact not this

def bounded (e : Λ) : Submodule ℝ Λ where
  carrier := {δ | ∃ t : ℝ, 0 ≤ t ∧ |δ| ≤ t • e}
  zero_mem' := ⟨0, by simp⟩
  add_mem' := fun ⟨s, hs, m⟩ ⟨t, ht, m'⟩ => ⟨s + t, by positivity, (abs_add_le ..).trans (by rw [add_smul]; gcongr)⟩
  smul_mem' a _ := fun ⟨s, hs, m⟩ => ⟨|a| * s, by positivity, by rw [Depth.abs_smul, mul_smul]; gcongr⟩

theorem mem_of_le {α β : Λ} (hα : α ∈ bounded e) (hβ : β ∈ bounded e) (ge : α ⊓ β ≤ δ) (le : δ ≤ β) : δ ∈ bounded e := by
  obtain ⟨s, hs, m⟩ := hα
  obtain ⟨t, ht, m'⟩ := hβ
  have a : |α| ≤ (s + t) • e := by rw [add_smul]; exact le_add_of_le_of_nonneg m ((abs_nonneg _).trans m')
  have b : |β| ≤ (s + t) • e := by rw [add_smul]; exact le_add_of_nonneg_of_le ((abs_nonneg _).trans m) m'
  rw [abs_le'] at a b
  exact ⟨s + t, by positivity, abs_le'.2 ⟨le.trans b.1, (neg_le_neg ge).trans (neg_inf α β ▸ sup_le a.2 b.2)⟩⟩

def meet (δ η : bounded e) : bounded e := ⟨δ.1 ⊓ η.1, mem_of_le δ.2 η.2 le_rfl inf_le_right⟩

variable (he : 0 ≤ e)

def one : bounded e := ⟨e, 1, zero_le_one, by simp [abs_of_nonneg he]⟩

def points : Set (bounded e → ℝ) := {x | x (one he) = 1 ∧ (∀ δ η, x (δ + η) = x δ + x η) ∧
  (∀ (a : ℝ) δ, x (a • δ) = a * x δ) ∧ ∀ δ η, x (meet δ η) = min (x δ) (x η)}

theorem exists_point (b : bounded e) (hb : ¬0 ≤ b.1) : ∃ x ∈ points he, x b ≤ 0 := by
  obtain ⟨P, cone, not, total⟩ := exists_total_cone hb
  have sign {t : ℝ} (m : t • e ∈ P) : 0 ≤ t := by
    contrapose! not with neg
    obtain ⟨s, hs, le⟩ := b.2
    refine cone.mono (cone.smul (div_nonneg_of_nonpos (neg_nonpos.2 hs) neg.le) m) ?_
    rw [smul_smul, div_mul_cancel₀ _ neg.ne, neg_smul]; exact neg_le.1 (abs_le'.1 le).2
  have ex (δ : bounded e) : ∃ r : ℝ, (∀ t, δ.1 - t • e ∈ P → t ≤ r) ∧ ∀ t < r, δ.1 - t • e ∈ P := by
    obtain ⟨s, -, le⟩ := δ.2
    rw [abs_le'] at le
    obtain ⟨r, lub⟩ := Real.exists_isLUB (s := {t | δ.1 - t • e ∈ P})
      ⟨-s, cone.of_nonneg (by rw [sub_nonneg, neg_smul]; exact neg_le.1 le.2)⟩
      ⟨s, fun t m => sub_nonneg.1 (sign (cone.mono m (by rw [sub_smul]; exact sub_le_sub_right le.1 _)))⟩
    refine ⟨r, fun _ m => lub.1 m, fun t lt => ?_⟩
    obtain ⟨t', m, lt, -⟩ := lub.exists_between lt
    exact cone.mono m (by gcongr)
  choose x le mem using ex
  have le' {δ : bounded e} {r : ℝ} (h : ∀ t < r, δ.1 - t • e ∈ P) : r ≤ x δ := le_of_forall_lt_imp_le_of_dense fun t lt => le δ t (h t lt)
  have const (r : ℝ) : x (r • one he) = r := le_antisymm
    (le_of_forall_lt_imp_le_of_dense fun t lt => sub_nonneg.1 (sign (by rw [sub_smul]; exact mem _ t lt)))
    (le _ _ (cone.of_nonneg (sub_self _).ge))
  have zero : x 0 = 0 := by simpa using const 0
  have add (δ η : bounded e) : x δ + x η ≤ x (δ + η) := le' fun t lt =>
    cone.mono (cone.add (mem δ ((t + x δ - x η) / 2) (by linarith)) (mem η ((t - x δ + x η) / 2) (by linarith)))
      (le_of_eq (by push_cast; module))
  have neg (δ : bounded e) : x (-δ) = -x δ := by
    refine le_antisymm (by linarith [add_neg_cancel δ ▸ add δ (-δ)]) (le' fun t lt => (total _).resolve_right fun m => ?_)
    linarith [le δ (-t) (cone.mono m (le_of_eq (by push_cast; module)))]
  have smul {a : ℝ} (pos : 0 < a) (δ : bounded e) : a * x δ ≤ x (a • δ) := le' fun t lt => by
    simpa [smul_sub, smul_smul, mul_div_cancel₀ _ pos.ne'] using cone.smul pos.le (mem δ (t / a) ((div_lt_iff₀' pos).2 lt))
  have smul' (a : ℝ) (δ : bounded e) : a * x δ ≤ x (a • δ) := by
    rcases lt_trichotomy a 0 with h | rfl | h
    · simpa [neg] using smul (neg_pos.2 h) (-δ)
    · simp [zero]
    · exact smul h δ
  have mono {δ η : bounded e} (h : δ.1 ≤ η.1) : x δ ≤ x η := le' fun t lt => cone.mono (mem δ t lt) (sub_le_sub_right h _)
  refine ⟨x, ⟨by simpa using const 1, fun δ η => le_antisymm ?_ (add δ η),
    fun a δ => le_antisymm (by simpa [neg] using smul' a (-δ)) (smul' a δ),
    fun δ η => le_antisymm (le_min (mono inf_le_left) (mono inf_le_right)) (le' fun t lt => ?_)⟩,
    not_lt.1 fun pos => not (by simpa using mem b 0 pos)⟩
  · simpa [neg] using add (δ + η) (-η)
  · exact cone.mono (cone.inf (mem δ t (lt_min_iff.1 lt).1) (mem η t (lt_min_iff.1 lt).2)) (inf_sub ..).ge

def eval : bounded e →ₗ[ℝ] C(points he, ℝ) where
  toFun δ := ⟨fun x => x.1 δ, (continuous_apply δ).comp continuous_subtype_val⟩
  map_add' δ η := by ext x; exact x.2.2.1 δ η
  map_smul' a δ := by ext x; exact x.2.2.2.1 a δ

@[simp] theorem eval_one : eval he (one he) = 1 := by ext x; exact x.2.1

@[simp] theorem eval_meet (δ η : bounded e) : eval he (meet δ η) = eval he δ ⊓ eval he η := by ext x; exact x.2.2.2.2 δ η

theorem le_iff (δ η : bounded e) : δ.1 ≤ η.1 ↔ ∀ x, eval he δ x ≤ eval he η x := by
  refine ⟨fun h x => ?_, fun h => ?_⟩
  · rw [← show meet δ η = δ from Subtype.ext (inf_eq_left.2 h)]; simp
  have lim : Tendsto (fun t : ℝ => η.1 - δ.1 + t • e) (𝓝[>] 0) (𝓝 (η.1 - δ.1)) :=
    tendsto_nhdsWithin_of_tendsto_nhds (Continuous.tendsto' (by fun_prop) _ _ (by simp))
  refine sub_nonneg.1 (ge_of_tendsto lim (eventually_nhdsWithin_of_forall fun t (pos : 0 < t) => by_contra fun not => ?_))
  obtain ⟨x, hx, le⟩ := exists_point he (η - δ + t • one he) not
  replace le : eval he (η - δ + t • one he) ⟨x, hx⟩ ≤ 0 := le
  simp at le
  linarith [h ⟨x, hx⟩]

theorem abs_le_iff (δ : bounded e) (t : ℝ) : |δ.1| ≤ t • e ↔ ∀ x, |eval he δ x| ≤ t := by
  simp only [abs_le', forall_and]
  exact and_congr ((le_iff he δ (t • one he)).trans (by simp)) ((le_iff he (-δ) (t • one he)).trans (by simp))

instance : CompactSpace (points he) := by
  choose t _ le using fun δ : bounded e => δ.2
  refine isCompact_iff_compactSpace.1 ((isCompact_univ_pi fun δ => isCompact_Icc (a := -t δ) (b := t δ)).of_isClosed_subset ?_
    fun x hx δ _ => abs_le.1 ((abs_le_iff he δ _).1 (le δ) ⟨x, hx⟩))
  simp only [points, setOf_and, setOf_forall]
  refine .inter ?_ (.inter ?_ (.inter ?_ ?_))
  · exact isClosed_eq (by fun_prop) (by fun_prop)
  all_goals exact isClosed_iInter fun _ => isClosed_iInter fun _ => isClosed_eq (by fun_prop) (by fun_prop)

theorem denseRange_eval : DenseRange (eval he) := by
  refine dense_iff_closure_eq.2 (ContinuousMap.sublattice_closure_eq_top _ (range_nonempty _) ?_ ?_ fun v x y => ?_)
  · rintro _ ⟨δ, rfl⟩ _ ⟨η, rfl⟩; exact ⟨_, eval_meet ..⟩
  · rintro _ ⟨δ, rfl⟩ _ ⟨η, rfl⟩; exact ⟨-meet (-δ) (-η), by simp [neg_inf]⟩
  rcases eq_or_ne x y with rfl | ne
  · exact ⟨_, ⟨v x • one he, rfl⟩, by simp⟩
  obtain ⟨δ, hδ⟩ := Function.ne_iff.1 (Subtype.coe_injective.ne ne.symm)
  replace hδ : eval he δ y - eval he δ x ≠ 0 := sub_ne_zero.2 hδ
  exact ⟨_, ⟨v x • one he + ((v y - v x) / (eval he δ y - eval he δ x)) • (δ - eval he δ x • one he), rfl⟩, by simp [hδ]⟩

theorem exists_inverse : ∃ Φ : C(points he, ℝ) →ₗ[ℝ] Λ, (∀ f g, Φ (f ⊓ g) = Φ f ⊓ Φ g) ∧ ∀ δ, Φ (eval he δ) = δ := by
  have dense := denseRange_eval he
  obtain ⟨Φ, lip, eq⟩ := dense.exists_lipschitzWith_extension (b := Subtype.val) (C := ‖e‖₊) fun δ η => by
    rw [dist_eq_norm, dist_eq_norm, ← map_sub, coe_nnnorm, norm_eq_size he, mul_comm, ← size_smul, norm_eq_size_abs]
    exact size_mono ((abs_le_iff he (δ - η) _).2 (eval he (δ - η)).norm_coe_le_norm)
  have cont := lip.continuous
  have : ContinuousInf C(points he, ℝ) := ⟨ContinuousMap.continuous_of_continuous_uncurry _
    (show Continuous fun p : (C(points he, ℝ) × C(points he, ℝ)) × points he => min (p.1.1 p.2) (p.1.2 p.2) by fun_prop)⟩
  have add : ∀ f g, Φ (f + g) = Φ f + Φ g := dense.induction_on₂ (isClosed_eq (by fun_prop) (by fun_prop)) fun δ η => by
    rw [← map_add, eq, eq, eq]; rfl
  have inf : ∀ f g, Φ (f ⊓ g) = Φ f ⊓ Φ g := dense.induction_on₂ (isClosed_eq (by fun_prop) (by fun_prop)) fun δ η => by
    rw [← eval_meet, eq, eq, eq]; rfl
  exact ⟨((AddMonoidHom.mk' Φ add).toRealLinearMap cont).toLinearMap, inf, eq⟩

end Spectrum

open Spectrum in
theorem exists_chart (he : 0 ≤ e) : ∃ (X : Type) (_ : MeasurableSpace X) (μ : Measure X) (c : Chart Λ μ),
    IsFiniteMeasure μ ∧ c 1 = e ∧
      ∀ (a b : ℝ) (δ : Λ), a • e ≤ δ → δ ≤ b • e → ∃ f, Measurable f ∧ (∀ x, f x ∈ Icc a b) ∧ c f = δ := by
  classical
  obtain ⟨Φ, inf, eq⟩ := exists_inverse he
  let m : MeasurableSpace (points he) := borel _
  have : BorelSpace (points he) := ⟨rfl⟩
  let I : C_c(points he, ℝ) →ₚ[ℝ] ℝ :=
    { toFun f := size (Φ f.1)
      map_add' f g := by rw [← size_add, ← map_add]; rfl
      map_smul' a f := by rw [smul_eq_mul, ← size_smul, ← map_smul]; rfl
      monotone' f g le := size_mono (Monotone.of_map_inf inf (show f.1 ≤ g.1 from le)) }
  let φ (f : points he → ℝ) : Λ := if h : Continuous f then Φ ⟨f, h⟩ else 0
  have hφ {f : points he → ℝ} (h : Continuous f) : φ f = Φ ⟨f, h⟩ := dif_pos h
  have lattice : Chart.IsLatticeMap φ :=
    ⟨fun {f g} hf _ hg _ => by rw [hφ hf, hφ hg, hφ (f := f + g) (hf.add hg), ← map_add]; rfl,
      fun a f hf _ => by rw [hφ hf, hφ (f := a • f) (hf.const_smul a), ← map_smul]; rfl,
      fun {f g} hf _ hg _ => by rw [hφ hf, hφ hg, hφ (f := f ⊓ g) (hf.inf hg), ← inf]; rfl⟩
  obtain ⟨c, hc⟩ := lattice.exists_chart (μ := RealRMK.rieszMeasure I) fun f cont supp => by
    rw [hφ cont]; exact (RealRMK.integral_rieszMeasure I ⟨⟨f, cont⟩, supp⟩).symm
  have key (δ : bounded e) : c (eval he δ) = δ :=
    (hc _ (map_continuous _) (.of_compactSpace _)).trans ((hφ (map_continuous _)).trans (eq δ))
  refine ⟨points he, m, _, c, inferInstance, Eq.trans (by simp) (key (one he)), fun a b δ ge le => ?_⟩
  let d : bounded e := ⟨δ, mem_of_le (a • one he).2 (b • one he).2 (inf_le_of_left_le ge) le⟩
  exact ⟨eval he d, (map_continuous _).measurable, fun x => ⟨by simpa using (le_iff he (a • one he) d).1 ge x,
    by simpa using (le_iff he d (b • one he)).1 le x⟩, key d⟩

end FontaineMazurTheory.Depth
