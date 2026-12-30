import Gln.GaussianModel.Ramanujan.FormalSchemes.ProjectiveModel.Defs
import Gln.GaussianModel.Ramanujan.FormalSchemes.Charts.Gluing
import Gln.GaussianModel.Ramanujan.Variety.Points.Ample

namespace RamanujanBound.Formal.Space
open TopologicalSpace Filter Topology Variety
variable {k : Type} [Field k] {p : ℕ} {𝔛 : Space k p} {U : Opens 𝔛.Z} {x : 𝔛.Z}

namespace Premodel
variable (M : 𝔛.Premodel) {s : M.X.Form} {g : M.X.G} {a : M.X.A}

abbrev value (x : 𝔛.Z) : M.X.A →ₐ[k] k := (𝔛.ev (Opens.mem_top x)).comp M.ring

abbrev on (U : Opens 𝔛.Z) : M.X.A →ₐ[k] 𝔛.O U := (𝔛.res le_top).comp M.ring

theorem on_mem (U : Opens 𝔛.Z) (h : a ∈ M.X.deg g) : M.on U a ∈ 𝔛.deg U (M.weight g) := 𝔛.res_mem _ (M.ring_mem h)

theorem ev_on (h : x ∈ U) (a : M.X.A) : 𝔛.ev h (M.on U a) = M.value x a := 𝔛.ev_res ..

theorem mem_pt_iff (h : a ∈ M.X.deg g) : a ∈ (M.pt x).ideal ↔ M.value x a = 0 := M.mem_pt ⟨g, a, h⟩ x

theorem regular (h : a ∈ M.X.deg g) {n : ℕ} (e : M.weight g = n) : 𝔛.Regular n (M.value · a) :=
  fun _ => ⟨⊤, trivial, _, e ▸ M.ring_mem h, fun _ _ => rfl⟩

abbrev opens (s : M.X.Form) : Opens 𝔛.Z := 𝔛.basic (M.ring s.val)

theorem isBasic (s : M.X.Form) : 𝔛.IsBasic (M.ring s.val) (M.opens s) := 𝔛.isBasic_basic (M.ring_mem s.mem)

theorem mem_opens : x ∈ M.opens s ↔ s.val ∉ (M.pt x).ideal := by simp [M.isBasic s x, M.mem_pt]

theorem eq_opens (h : 𝔛.IsBasic (M.ring s.val) U) : U = M.opens s := SetLike.ext fun x => (h x).trans (M.isBasic s x).symm

theorem continuous_pt : Continuous M.pt := continuous_def.2 fun _ o => isOpen_iff_forall_mem_open.2 fun _ h =>
  let ⟨s, _, m, l⟩ := Variety.exists_chart o h
  ⟨M.opens s, fun _ m => l (M.mem_opens.1 m), (M.opens s).2, M.mem_opens.2 m⟩

theorem isChart_opens (c : 𝔛.IsChart U) (l : M.opens s ≤ U) : 𝔛.IsChart (M.opens s) :=
  𝔛.isChart_of_isBasic c (M.on_mem U s.mem) fun x => by simpa [← M.mem_pt, ← M.mem_opens] using @l x

theorem exists_form (emb : IsEmbedding M.pt) {S : Set 𝔛.Z} (h : S ∈ 𝓝 x) :
    ∃ s : M.X.Form, 0 < M.weight s.deg ∧ 𝔛.IsChart (M.opens s) ∧ x ∈ M.opens s ∧ (M.opens s : Set 𝔛.Z) ⊆ S := by
  obtain ⟨U, l, c, u⟩ := 𝔛.exists_chart (U := .interior S) (mem_interior_iff_mem_nhds.2 h)
  obtain ⟨V, o, e⟩ := emb.isOpen_iff.1 U.2
  obtain ⟨g, pos⟩ := M.exists_pos
  obtain ⟨n, hn, s, d, -, m, v⟩ := ((eventually_gt_atTop 0).and <|
    (M.polarises pos).ample.exists_chart (Set.finite_singleton (M.pt x)) o (Set.singleton_subset_iff.2 (e.ge u))).exists
  have : M.opens s ≤ U := fun y m => e.le (v (M.mem_opens.1 m))
  exact ⟨s, by rw [d, map_nsmul]; positivity, M.isChart_opens c this, M.mem_opens.2 (m rfl), fun y m => interior_subset (l (this m))⟩

theorem isMax_pt (x : 𝔛.Z) : IsMax (M.pt x) := fun y l => le_of_forms fun s m => by
  obtain ⟨h, pos⟩ := M.exists_pos
  have A := (M.polarises pos).ample
  obtain ⟨n, u, v⟩ := ((A.eventually_generated (-s.deg)).and A.generated).exists
  obtain ⟨a, ha, u⟩ := u (M.pt x)
  obtain ⟨b, hb, v⟩ := v y
  have hs : s.val * a ∈ M.X.deg (n • h) := M.X.mul_mem s.mem ha
  refine ((M.pt x).isPrime.mem_or_mem ((M.mem_pt_iff hs).2 (not_not.1 fun z => v ?_))).resolve_right u
  refine (Submodule.sub_mem_iff_left _ (y.ideal.smul_of_tower_mem (M.value x b / M.value x (s.val * a)) (y.ideal.mul_mem_right a m))).1 (l ?_)
  rw [M.mem_pt_iff (sub_mem hb (Submodule.smul_mem _ _ hs)), map_sub, map_smul, smul_eq_mul, div_mul_cancel₀ _ z, sub_self]

variable [Fact p.Prime] [CharP k p] [IsAlgClosed k]

noncomputable abbrev taylor (x : 𝔛.Z) : M.X.A →ₐ[k] 𝔛.Series := (𝔛.taylor x).comp M.ring

theorem series_on (h : x ∈ U) (a : M.X.A) : 𝔛.series h (M.on U a) = M.taylor x a := 𝔛.series_res ..

theorem isUnit_taylor (h : s.val ∉ (M.pt x).ideal) : IsUnit (M.taylor x s.val) := by
  simpa [MvPowerSeries.isUnit_iff_constantCoeff, M.mem_pt] using h

end Premodel

variable (𝔛)

theorem eventually_of_charts {P : ℕ → 𝔛.Z → Prop} (h : ∀ U, 𝔛.IsChart U → ∀ᶠ m in atTop, ∀ x ∈ U, P m x) : ∀ᶠ m in atTop, ∀ x, P m x := by
  obtain ⟨t, ht⟩ := CompactSpace.elim_nhds_subcover (fun x => (𝔛.chart x).1) fun x => (𝔛.chart x).2.mem_nhds (𝔛.mem_chart x)
  filter_upwards [(eventually_all_finset t).2 fun x _ => h _ (𝔛.isChart_chart x)] with m H x
  obtain ⟨y, a, b⟩ := Set.mem_iUnion₂.1 (ht.ge (Set.mem_univ x))
  exact H y a x b

variable [Fact p.Prime] [CharP k p] [IsAlgClosed k] {e n : ℤ} {s f : 𝔛.O ⊤}

theorem eventually_taylor_mul_mem (hs : s ∈ 𝔛.deg ⊤ e) (hf : f ∈ 𝔛.deg ⊤ n) {N : ℕ} (h : ∀ x ∈ 𝔛.basic s, 𝔛.taylor x f ∈ 𝔛.idealAt x ^ N) :
    ∀ᶠ m : ℕ in atTop, ∀ x, 𝔛.taylor x (s ^ m * f) ∈ 𝔛.idealAt x ^ N := 𝔛.eventually_of_charts fun U c => by
  have hs' := 𝔛.res_mem (le_top (a := U)) hs
  have hf' := 𝔛.res_mem (le_top (a := U)) hf
  refine (𝔛.eventually_kernel c (𝔛.basic_le _) hs' (𝔛.isBasic_basic hs') hf' (N := N) ?_).mono fun m H x u => ?_
  · refine (𝔛.mem_ideal_pow (𝔛.isChart_basic c hs') (𝔛.res_mem _ hf')).2 fun x u => ?_
    simpa using h x ((𝔛.mem_basic hs).2 ⟨trivial, by simpa using ((𝔛.mem_basic hs').1 u).2⟩)
  · simpa [Ideal.map_pow, 𝔛.map_ideal_series c] using Ideal.mem_map_of_mem (𝔛.series u) H

theorem eventually_taylor_pow_mem (hf : f ∈ 𝔛.deg ⊤ n) (h : ∀ x, 𝔛.ev (Opens.mem_top x) f = 0) :
    ∀ᶠ m : ℕ in atTop, ∀ x, 𝔛.taylor x f ^ m ∈ 𝔛.idealAt x := 𝔛.eventually_of_charts fun U c => by
  obtain ⟨N, H⟩ := 𝔛.exists_pow_mem c (𝔛.res_mem le_top hf) (by simp [h])
  refine (eventually_ge_atTop N).mono fun m l x u => Ideal.pow_mem_of_pow_mem _ ?_ l
  simpa [𝔛.map_ideal_series c] using Ideal.mem_map_of_mem (𝔛.series u) H

end RamanujanBound.Formal.Space
