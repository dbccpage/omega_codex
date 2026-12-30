import Gln.GaussianModel.Foundations.Motives.Limits.Defs
import Gln.GaussianModel.Foundations.LargeExtensions.TransferFromExtension
import Gln.GaussianModel.Foundations.Limit.Main

noncomputable section
namespace GaussianFoundations.Motives
open Filter Topology Lin.Sub
variable {𝒰 : Ultrafilter ℕ} {L L' L'' : Lin} [World L] [World L'] [World L''] {ι : Type} [Finite ι]

namespace SubspaceLimitRule

def ofLimit (Λ : ModelUltralimit 𝒰 (fun _ => L) (fun _ => 1) L') (φ : Ext L L') (e : ∀ n V, Λ.term n (φ.div V) = V) : SubspaceLimitRule 𝒰 L L' where
  le_atTop := Λ.le_atTop
  To := Λ.To
  to_top := Λ.to_top
  to_inf := Λ.to_inf
  to_map := Λ.to_map
  to_comap := Λ.to_comap
  to_perm := Λ.to_perm
  tendsto_rk := Λ.tendsto_rk
  complete h := Λ.exists_lim (.of_near fun ε p => let ⟨X, _, t, d⟩ := h ε p; ⟨X, Limit.To.tame t, d⟩)
  ht_le t h := (Λ.ht_le_iff t).2 (by simpa using h)
  divs := φ.div.graph
  tendsto_vol {_ _ D D' X Y} t d := by
    obtain rfl : D' = fun i => φ.div (D i) := funext d
    simpa [e] using Λ.tendsto_vol (fun i => φ.div (D i)) t

theorem continuous_vol_sum {J : Type} [Fintype J] (V : ι → J → L.Div) (X : L.Sub ι) :
    Continuous fun c : ι × J → ℝ => vol (fun i => ∑ j, c (i, j) • V i j) X := by
  have := Fintype.ofFinite ι
  refine (LipschitzWith.of_dist_le' (K := ∑ i, ∑ j, ddeg |V i j|) fun a b => (abs_vol_sub_vol_le_sum ..).trans ?_).continuous
  rw [Finset.sum_mul]; gcongr with i
  rw [mul_comm, ← map_sum, ← smul_eq_mul, ← map_smul]
  refine divisor_degree_mono fun p => ?_
  have e (U : L.Div) : (|U| : L.Div).1 p = |U.1 p| := rfl
  simp only [e, Submodule.coe_sub, Submodule.coe_sum, Submodule.coe_smul, Pi.sub_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
    ← Finset.sum_sub_distrib, ← sub_mul, Finset.mul_sum]
  exact (Finset.abs_sum_le_sum_abs ..).trans (Finset.sum_le_sum fun j _ => by rw [abs_mul]; gcongr; exact dist_le_pi_dist a b _)

theorem eventually_vol_span (φ : Ext L L') {S : Set L.Div} (s : S.Countable) : ∀ᶠ c : Copy L' L in φ.copies, ∀ (ι : Type) [Finite ι]
    (D : ι → L.Div), (∀ i, D i ∈ Submodule.span ℝ S) → ∀ Z, c.dom Z → vol D (c Z) = vol (fun i => φ.div (D i)) Z := by
  have := s.to_subtype
  filter_upwards [eventually_countable_forall.2 fun x : Σ (m : ℕ) (t : Finset S), Fin m × t → ℚ =>
    φ.eventually_vol fun i => ∑ j : x.2.1, (x.2.2 (i, j) : ℝ) • j.1.1] with c h ι _ D d Z z
  wlog fin : ∃ m, ι = Fin m generalizing ι
  · obtain ⟨m, ⟨e⟩⟩ := Finite.exists_equiv_fin ι
    simpa [c.emb.map_reindex e z, vol_reindex] using this (Fin m) (fun i => D (e.symm i)) (fun _ => d _) (Z.reindex e) (c.dom.reindex z) ⟨m, rfl⟩
  obtain ⟨m, rfl⟩ := fin
  classical
  choose a ha using fun i => (Finsupp.mem_span_iff_linearCombination ..).1 (d i)
  obtain ⟨t, ht⟩ := Finite.exists_le fun i => (a i).support
  have e i : D i = ∑ j : t, a i j • j.1.1 := by
    rw [← ha, Finsupp.linearCombination_apply, Finsupp.sum_of_support_subset _ (ht i) _ (by simp), ← Finset.sum_coe_sort]
  have k := (DenseRange.piMap fun _ : Fin m × t => Rat.denseRange_cast (𝕜 := ℝ)).equalizer (continuous_vol_sum (fun _ (j : t) => j.1.1) (c Z))
    (continuous_vol_sum (fun _ (j : t) => φ.div j.1.1) Z) (funext fun q => by simpa only [map_sum, map_smul] using! h ⟨m, t, q⟩ Z z)
  rw [funext e]; simpa only [map_sum, map_smul] using congrFun k fun x => a x.1 x.2

def copy (Λ : SubspaceLimitRule 𝒰 L L') (c : Copy L' L'') (R : Submodule ℝ (L.Div × L''.Div))
    (h : ∀ {ι : Type} [Finite ι] {D : ι → L.Div} {D'' : ι → L''.Div}, (∀ i, (D i, D'' i) ∈ R) →
      ∃ D' : ι → L'.Div, (∀ i, (D i, D' i) ∈ Λ.divs) ∧ ∀ Z, c.dom Z → vol D'' (c Z) = vol D' Z) : SubspaceLimitRule 𝒰 L L'' where
  le_atTop := Λ.le_atTop
  To X Y := ∃ Z, Λ.To X Z ∧ c.dom Z ∧ c Z = Y
  to_top := ⟨_, Λ.to_top, by simp⟩
  to_inf := fun ⟨_, t, d, e⟩ ⟨_, t', d', e'⟩ => ⟨_, t.inf t', c.dom.inf d d', e ▸ e' ▸ c.emb.map_inf d d'⟩
  to_map := fun f _ _ ⟨_, t, d, e⟩ => ⟨_, t.map f, c.dom.map d, e ▸ c.emb.map_map f d⟩
  to_comap := fun f _ _ ⟨_, t, d, e⟩ => ⟨_, t.comap f, c.dom.comap d, e ▸ c.emb.map_comap f d⟩
  to_perm := fun g _ _ ⟨_, t, d, e⟩ => ⟨_, t.perm g, c.dom_perm g d, e ▸ c.map_perm g d⟩
  tendsto_rk := fun ⟨_, t, d, e⟩ => e ▸ c.emb.rk_eq d ▸ t.tendsto_rk
  complete k := by
    obtain ⟨Z, z⟩ := Λ.complete fun ε e => let ⟨_, _, ⟨_, t, _⟩, a⟩ := k ε e; ⟨_, _, t, a⟩
    refine ⟨_, Z, z, c.closed.of_dist fun ε e => ?_, rfl⟩
    obtain ⟨_, _, ⟨_, t, d, _⟩, a⟩ := k _ (half_pos e)
    exact ⟨_, d, by rw [dist_comm]; linarith [t.dist_le z a]⟩
  ht_le := fun ⟨_, t, d, e⟩ k => let ⟨b, l⟩ := Λ.ht_le t k; e ▸ ⟨(c.ht_le d b).1, (c.ht_le d b).2.trans l⟩
  divs := R
  tendsto_vol := fun ⟨Z, t, d, e⟩ k => let ⟨_, m, v⟩ := h k; e ▸ v Z d ▸ t.tendsto_vol m

private structure LimitCondition (L : Lin) [World L] where
  ι : Type
  [finite : Finite ι]
  X : ℕ → L.Sub ι
  Y : L.Sub ι
  V : L.Div

attribute [local instance] LimitCondition.finite

variable (𝒰) in
private def meets (r : LimitCondition L) : Set (SubspaceLimitRule 𝒰 L L) := {Λ | (IsTame 𝒰 r.X → ∃ Y, Λ.To r.X Y) ∧ Λ.To (fun _ => r.Y) r.Y ∧ (r.V, r.V) ∈ Λ.divs}

variable (𝒰 L) in
def _root_.GaussianFoundations.Motives.limiterFilter : Filter (SubspaceLimitRule 𝒰 L L) := countableGenerate (Set.range (meets 𝒰))

instance : CountableInterFilter (limiterFilter 𝒰 L) := inferInstanceAs (CountableInterFilter (countableGenerate _))

private theorem meets_mem (r : LimitCondition L) : ∀ᶠ Λ in limiterFilter 𝒰 L, Λ ∈ meets 𝒰 r := CountableGenerateSets.basic ⟨r, rfl⟩

theorem _root_.GaussianFoundations.Motives.neBot_limiterFilter [HasCopies L] (l : (𝒰 : Filter ℕ) ≤ atTop) : (limiterFilter 𝒰 L).NeBot := by
  refine forall_mem_nonempty_iff_neBot.1 fun t ht => ?_
  obtain ⟨S, sub, s, le⟩ := mem_countableGenerate_iff.1 ht
  have := s.to_subtype
  choose r hr using fun u : S => sub u.2
  obtain ⟨K, _, ⟨Λ⟩⟩ := HasLimits.out 𝒰 (fun _ => L) (fun _ => 1) l fun _ => one_pos
  obtain ⟨φ, k, e, const⟩ := Λ.toEquivariantLimit.exists_ext
  have := φ.neBot_copies k (Λ.toEquivariantLimit.hasSwaps_neutral fun _ => HasCopies.swaps)
  obtain ⟨c, v, h⟩ := ((eventually_vol_span φ (Set.countable_range fun u => (r u).V)).and (eventually_countable_forall.2 fun u =>
    (φ.eventually_dom (Λ.lim (r u).X)).and ((φ.eventually_dom (φ (r u).Y)).and (φ.eventually_fix (r u).Y)))).exists
  refine ⟨(ofLimit Λ φ e).copy c ((Submodule.span ℝ (Set.range fun u => (r u).V)).map (LinearMap.id.prod .id)) fun {ι _ D D'} m => ?_,
    le fun u hu => ?_⟩
  · choose U a b using m
    obtain rfl : U = D := funext fun i => congr($(b i).1)
    obtain rfl : U = D' := funext fun i => congr($(b i).2)
    exact ⟨fun i => φ.div (U i), fun _ => rfl, v ι U a⟩
  · exact (hr ⟨u, hu⟩).le ⟨fun t => ⟨_, _, Λ.to_lim (by simpa [Tame, IsTame] using t), (h _).1, rfl⟩, ⟨_, const _, (h _).2⟩,
      _, Submodule.subset_span ⟨_, rfl⟩, rfl⟩

instance [HasCopies L] : (limiterFilter (hyperfilter ℕ) L).NeBot := neBot_limiterFilter Nat.hyperfilter_le_atTop

theorem eventually_to {X : ℕ → L.Sub ι} (h : IsTame 𝒰 X) : ∀ᶠ Λ in limiterFilter 𝒰 L, Λ.To X (Λ.lim X) :=
  (meets_mem ⟨ι, X, ⊥, 0⟩).mono fun _ k => to_lim (k.1 h)

variable (𝒰) in
theorem eventually_const (X : L.Sub ι) : ∀ᶠ Λ in limiterFilter 𝒰 L, Λ.To (fun _ => X) X := (meets_mem ⟨ι, ⊥, X, 0⟩).mono fun _ k => k.2.1

variable (𝒰) in
theorem eventually_div (V : L.Div) : ∀ᶠ Λ in limiterFilter 𝒰 L, (V, V) ∈ Λ.divs := (meets_mem ⟨Unit, ⊥, ⊥, V⟩).mono fun _ k => k.2.2

variable {T : Type*} [TopologicalSpace T] [TopologicalSpace.SeparableSpace T]

theorem eventually_forall_to {X : T → ℕ → L.Sub ι} (h : ∀ t, IsTame 𝒰 (X t))
    (c : ∀ t, ∀ ε > 0, ∀ᶠ s in 𝓝 t, ∀ᶠ n in 𝒰, dist (X s n) (X t n) ≤ ε) : ∀ᶠ Λ in limiterFilter 𝒰 L, ∀ t, Λ.To (X t) (Λ.lim (X t)) := by
  obtain ⟨S, s, d⟩ := TopologicalSpace.exists_countable_dense T
  filter_upwards [(eventually_countable_ball s).2 fun t _ => eventually_to (h t)] with Λ k t
  exact to_lim (Λ.complete fun ε e => let ⟨u, m, a⟩ := d.inter_nhds_nonempty (c t ε e); ⟨_, _, k u m, a⟩)

variable (𝒰) in
theorem eventually_forall_const {X : T → L.Sub ι} (c : Continuous X) : ∀ᶠ Λ in limiterFilter 𝒰 L, ∀ t, Λ.To (fun _ => X t) (X t) := by
  obtain ⟨S, s, d⟩ := TopologicalSpace.exists_countable_dense T
  filter_upwards [(eventually_countable_ball s).2 fun t _ => eventually_const 𝒰 (X t)] with Λ k
  exact d.induction k ((Λ.closed_fixed ι).preimage c)

end SubspaceLimitRule
end GaussianFoundations.Motives
