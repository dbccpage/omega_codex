import Gln.Reciprocity.FontaineMazur.Model.Limit.Volume

noncomputable section

open Filter Topology Discrete ValuedModule RankModule MetricLattice NumberField IsDedekindDomain
open scoped Nat

namespace FontaineMazurTheory.Model

local notation "𝒰" => (Filter.hyperfilter ℕ : Filter ℕ)

variable {ι κ : Type} [Fintype ι] [Fintype κ]

theorem tendsto_div_scale (C : ℝ) : Tendsto (fun k : ℕ => C / 2 ^ k) 𝒰 (𝓝 0) :=
  ((tendsto_pow_atTop_atTop_of_one_lt one_lt_two).const_div_atTop C).mono_left Nat.hyperfilter_le_atTop

theorem exists_slope_const (t : Matrix κ ι ℚ) : ∃ C : ℝ, ∀ {K : Type} [Field K] [NumberField K]
    (X : AdelicModel K) (s : Finset _) (a : _ → ι → ℝ) (b : _ → κ → ℝ),
    (∀ 𝔭 j i, t j i ≠ 0 → a 𝔭 i ≤ b 𝔭 j) → ∀ S ∈ X.definableSubspaces ι, ∀ U ∈ X.definableSubspaces κ,
    letI d {ι} [Fintype ι] (a : _ → ι → ℝ) (S : X.M.Sub ι) := X.degree.boxDeg 1 S +
      ∑ 𝔭 ∈ s, 𝔭.normalizedLogNorm * volume (X.lattices 𝔭).toIntegralStructure (a 𝔭) S
    d a S + d b U ≤
      d a (S.infComap (t.map (Rat.castHom K)) U) + d b (S.mapSup (t.map (Rat.castHom K)) U) + C := by
  set R : ℝ := ∑ j, ∑ i, |(t.num j i : ℝ)| + 1
  have one_le : 1 ≤ R := le_add_of_nonneg_left (by positivity)
  refine ⟨Real.log R * Fintype.card κ, fun {K} _ _ X s a b le S hS U hU => ?_⟩
  have unit : IsUnit (t.den : K) := .mk0 _ (mod_cast t.den_ne_zero)
  have eq : (t.num.map (Int.cast : ℤ → 𝓞 K)).mapAlgebraMap K = (t.den : K) • t.map (Rat.castHom K) := by
    ext j i
    simp [← t.num_div_den j i, mul_div_cancel₀ _ unit.ne_zero]
  have := X.degree.slope_inequality (s := s) hS hU (ϱ := 1) (υ := 1) (τ := R • 1) (by simp) (by simp)
    (t := t.num.map Int.cast) (fun j => by
      simpa [R] using Finset.single_le_sum (f := fun j => ∑ i, |(t.num j i : ℝ)|)
        (fun _ _ => by positivity) (Finset.mem_univ j))
    (c := 1) (x := fun 𝔭 => Volume.weights (a 𝔭) X.M) (z := fun 𝔭 => Volume.weights (b 𝔭) X.M)
    ⟨t.num.map Int.cast, by simp, fun 𝔭 _ => Volume.mapsReesLattice_weights _ _ fun j i ne =>
      le 𝔭 j i (by simpa [← t.num_div_den j i, t.den_ne_zero] using ne)⟩
  rw [eq, Sub.mapSup_smul_of_isUnit unit, Sub.infComap_smul_of_isUnit unit,
    SubspaceHeight.boxDeg_smul (X.degree.isClosedUnderMatrices.mapSup hS _ hU) (by simp) (by linarith)] at this
  have bound := mul_le_mul_of_nonneg_left
    ((dim_mono (le_top (a := S.mapSup (t.map (Rat.castHom K)) U))).trans_eq dim_top) (Real.log_nonneg one_le)
  have one : meanLogAbs ((1 : 𝓞 K) : K) = 0 := by simp [meanLogAbs]
  simp only [GlobalLattices.degreeChange, ← Volume.volume_def, one] at this
  linarith

namespace Tower

variable (T : Tower)

def degrees (A : T.Family ι) (k : ℕ) : ℝ := (T.model k).degree.boxDeg 1 (A k) / 2 ^ k

def DegGE (S : T.W.Sub ι) (a : ℝ) : Prop := ∃ A, T.lim A = S ∧
  ∀ ε > 0, ∀ᶠ k in 𝒰, A k ∈ (T.model k).definableSubspaces ι ∧ a - ε ≤ T.degrees A k

def finite : T.W.SubspaceFamily := fun _ _ => {S | ∃ a, T.DegGE S a}

def deg (S : T.W.Sub ι) : ℝ := sSup {a | T.DegGE S a}

variable {T} {S : T.W.Sub ι} {A : T.Family ι} {a b : ℝ}

theorem degGE_lim {u : ℕ → ℝ} (hu : Tendsto u 𝒰 (𝓝 a))
    (h : ∀ᶠ k in 𝒰, A k ∈ (T.model k).definableSubspaces ι ∧ u k ≤ T.degrees A k) : T.DegGE (T.lim A) a :=
  ⟨A, rfl, fun ε pos => (h.and (hu.eventually_const_le (sub_lt_self a pos))).mono
    fun _ h => ⟨h.1.1, h.2.trans h.1.2⟩⟩

theorem eventually_degrees_le (A : T.Family ι) {ε : ℝ} (pos : 0 < ε) :
    ∀ᶠ k in 𝒰, A k ∈ (T.model k).definableSubspaces ι → T.degrees A k ≤ ε := by
  filter_upwards [(tendsto_div_scale (∑ _ : ι, (2 * Real.log 2 + Real.log (2 + 1)))).eventually_le_const pos]
    with k le mem
  exact (div_le_div_of_nonneg_right (SubspaceHeight.boxDeg_le_sum (ϱ := 1) mem (by simp)) (by positivity)).trans le

theorem exists_tendsto_degrees (h : ∀ᶠ k in 𝒰, A k ∈ (T.model k).definableSubspaces ι ∧ a ≤ T.degrees A k) :
    ∃ b, Tendsto (T.degrees A) 𝒰 (𝓝 b) ∧ T.DegGE (T.lim A) b := by
  have := Ultrafilter.tendsto_limUnder_of_norm_le (hyperfilter ℕ) (M := |a| ⊔ |1|) <|
    (h.and (eventually_degrees_le A one_pos)).mono fun k h =>
      show ‖T.degrees A k‖ ≤ _ from abs_le_max_abs_abs h.1.2 (h.2 h.1.1)
  exact ⟨_, this, degGE_lim this (h.mono fun _ h => ⟨h.1, le_rfl⟩)⟩

theorem DegGE.nonpos (h : T.DegGE S a) : a ≤ 0 := by
  obtain ⟨A, -, h⟩ := h
  by_contra! pos
  obtain ⟨k, ⟨mem, ge⟩, le⟩ := ((h (a / 3) (by positivity)).and
    (eventually_degrees_le A (ε := a / 3) (by positivity))).exists
  linarith [le mem]

theorem DegGE.mono (h : T.DegGE S a) (le : b ≤ a) : T.DegGE S b :=
  h.imp fun _ h => ⟨h.1, fun ε pos => (h.2 ε pos).mono fun _ h => ⟨h.1, by linarith [h.2]⟩⟩

theorem degGE_of_approx (h : ∀ ε > 0, ∃ S', dist S' S < ε ∧ T.DegGE S' (a - ε)) : T.DegGE S a := by
  obtain ⟨B, rfl⟩ := T.lim_surjective S
  obtain ⟨A, hA⟩ := Release.exists_diagonal (P := fun ε k (X : (T.model k).M.Sub ι) => dist X (B k) ≤ ε ∧
      X ∈ (T.model k).definableSubspaces ι ∧ a - ε ≤ (T.model k).degree.boxDeg 1 X / 2 ^ k)
    (fun le h => ⟨h.1.trans le, h.2.1, by linarith [h.2.2]⟩) fun ε pos => by
      obtain ⟨_, lt, A, rfl, hA⟩ := h _ (half_pos pos)
      filter_upwards [hA _ (half_pos pos), (T.tendsto_dist A B).eventually_le_const lt] with k h le
      exact ⟨A k, by linarith, h.1, le_trans (by linarith) h.2⟩
  exact ⟨A, T.lim_eq_of_dist_le fun ε pos => (hA ε pos).mono fun _ => And.left,
    fun ε pos => (hA ε pos).mono fun _ => And.right⟩

theorem DegGE.le_deg (h : T.DegGE S a) : a ≤ T.deg S := le_csSup ⟨0, fun _ => DegGE.nonpos⟩ h

theorem degGE_deg (h : S ∈ T.finite ι) : T.DegGE S (T.deg S) := degGE_of_approx fun ε pos =>
  let ⟨_, mem, lt⟩ := exists_lt_of_lt_csSup h (sub_lt_self (T.deg S) pos)
  ⟨S, by simpa, DegGE.mono mem lt.le⟩

theorem degGE_iff : T.DegGE S a ↔ S ∈ T.finite ι ∧ a ≤ T.deg S :=
  ⟨fun h => ⟨⟨a, h⟩, h.le_deg⟩, fun h => (degGE_deg h.1).mono h.2⟩

theorem deg_nonpos (S : T.W.Sub ι) : T.deg S ≤ 0 := Real.sSup_nonpos fun _ => DegGE.nonpos

theorem isClosed_degGE (a : ℝ) : IsClosed {S : T.W.Sub ι | T.DegGE S a} :=
  isClosed_of_closure_subset fun S h => degGE_of_approx fun ε pos =>
    let ⟨S', mem, lt⟩ := Metric.mem_closure_iff.1 h ε pos
    ⟨S', dist_comm S S' ▸ lt, DegGE.mono mem (by linarith)⟩

theorem degGE_bot : T.DegGE (⊥ : T.W.Sub ι) 0 := T.lim_bot (ι := ι) ▸ degGE_lim tendsto_const_nhds
  (.of_forall fun k => ⟨(T.model k).degree.isClosedUnderMatrices.bot ι, by simp [degrees]⟩)

theorem degGE_top : T.DegGE (⊤ : T.W.Sub ι) 0 := by
  rw [← T.lim_top]
  refine degGE_lim (tendsto_div_scale (-(Fintype.card ι * Real.log 2))) (.of_forall fun k => ?_)
  have mem := (T.model k).degree.isClosedUnderMatrices.top (T.model k).degree.top_mem ι
  exact ⟨mem, div_le_div_of_nonneg_right
    ((neg_le_neg ((T.model k).degree.top_le ι)).trans (SubspaceHeight.neg_le_boxDeg mem)) (by positivity)⟩

@[simp] theorem deg_bot : T.deg (⊥ : T.W.Sub ι) = 0 := (deg_nonpos _).antisymm degGE_bot.le_deg

@[simp] theorem deg_top : T.deg (⊤ : T.W.Sub ι) = 0 := (deg_nonpos _).antisymm degGE_top.le_deg

theorem DegGE.move (h : T.DegGE S a) (g) : T.DegGE ((T.move g).app S) a := by
  obtain ⟨A, rfl, h⟩ := h
  exact ⟨_, (T.move_lim A g).symm, fun ε pos => (h ε pos).mono fun k h =>
    ⟨smul_mem h.1 _, by rw [degrees, (T.isGood k).boxDeg_eq]; exact h.2⟩⟩

@[simp] theorem degGE_move (g) : T.DegGE ((T.move g).app S) a ↔ T.DegGE S a :=
  ⟨fun h => by simpa only [← Hom.mul_app, ← map_mul, inv_mul_cancel, map_one, Hom.one_app] using h.move g⁻¹,
    (·.move g)⟩

@[simp] theorem degGE_perm (g) : T.DegGE ((T.perm g).app S) a ↔ T.DegGE S a := degGE_move _

@[simp] theorem degGE_rename (f) : T.DegGE ((T.rename f).app S) a ↔ T.DegGE S a := by
  obtain ⟨g, h⟩ := T.exists_rename_eq_move f S
  rw [h, degGE_move]

@[simp] theorem deg_perm (g) : T.deg ((T.perm g).app S) = T.deg S := by simp [deg]

@[simp] theorem deg_rename (f) : T.deg ((T.rename f).app S) = T.deg S := by simp [deg]

@[simp] theorem perm_mem_finite (g) : (T.perm g).app S ∈ T.finite ι ↔ S ∈ T.finite ι := by simp [finite]

@[simp] theorem rename_mem_finite (f) : (T.rename f).app S ∈ T.finite ι ↔ S ∈ T.finite ι := by simp [finite]

theorem exists_best (h : S ∈ T.finite ι) : ∃ A, T.lim A = S ∧
    (∀ᶠ k in 𝒰, A k ∈ (T.model k).definableSubspaces ι) ∧ Tendsto (T.degrees A) 𝒰 (𝓝 (T.deg S)) := by
  obtain ⟨A, rfl, hA⟩ := degGE_deg h
  obtain ⟨b, lim, hb⟩ := exists_tendsto_degrees (hA 1 one_pos)
  refine ⟨A, rfl, (hA 1 one_pos).mono fun _ => And.left, ?_⟩
  rwa [← hb.le_deg.antisymm (le_of_forall_sub_le fun ε pos => ge_of_tendsto lim ((hA ε pos).mono fun _ => And.right))]

theorem slope {U : T.W.Sub κ} (hS : S ∈ T.finite ι) (hU : U ∈ T.finite κ) (t : Matrix κ ι ℚ) {δ : ι → T.Λ}
    {η : κ → T.Λ} (le : ∀ j i, t j i ≠ 0 → δ i ≤ η j) :
    S.infComap t U ∈ T.finite ι ∧ S.mapSup t U ∈ T.finite κ ∧
      T.deg S + T.vol δ S + (T.deg U + T.vol η U) ≤
        T.deg (S.infComap t U) + T.vol δ (S.infComap t U) + (T.deg (S.mapSup t U) + T.vol η (S.mapSup t U)) := by
  obtain ⟨A, rfl, memA, hA⟩ := exists_best hS
  obtain ⟨B, rfl, memB, hB⟩ := exists_best hU
  choose a ha using fun i => T.exists_rep (δ i)
  choose b hb ge using fun j => exists_rep_ge ha (η j)
  obtain ⟨C, hC⟩ := exists_slope_const t
  rw [← lim_infComap, ← lim_mapSup]
  set Z : T.Family ι := fun k => (A k).infComap (t.map (Rat.castHom _)) (B k)
  set V : T.Family κ := fun k => (A k).mapSup (t.map (Rat.castHom _)) (B k)
  obtain ⟨u, lim, key⟩ : ∃ u : ℕ → ℝ, Tendsto u 𝒰 (𝓝 _) ∧ ∀ᶠ k in 𝒰,
      Z k ∈ (T.model k).definableSubspaces ι ∧ V k ∈ (T.model k).definableSubspaces κ ∧
        u k ≤ T.degrees Z k + T.degrees V k := by
    refine ⟨_, ((((hA.add (sums_vol ha A)).add (hB.add (sums_vol hb B))).sub (sums_vol ha Z)).sub
      (sums_vol hb V)).sub (tendsto_div_scale C), ?_⟩
    filter_upwards [memA, memB] with k hA hB
    have closed := (T.model k).degree.isClosedUnderMatrices
    refine ⟨closed.infComap hA _ hB, closed.mapSup hA _ hB, ?_⟩
    have := hC (T.model k) (primeSupport (k ! : 𝓞 (T.F k))) (fun 𝔭 i => a i k 𝔭) (fun 𝔭 j => b j k 𝔭)
      (fun 𝔭 j i ne => ge j i (le j i ne) k 𝔭) _ hA _ hB
    simp only [degrees, FieldTower.total, ← add_div, ← sub_div, volumes, Z, V]
    refine div_le_div_of_nonneg_right ?_ (by positivity)
    linarith
  obtain ⟨m, hm⟩ : ∃ m, ∀ᶠ k in 𝒰, m ≤ u k := lim.isBoundedUnder_ge
  obtain ⟨z, hz, hZ⟩ := exists_tendsto_degrees (A := Z) (a := m - 1) <| by
    filter_upwards [key, hm, eventually_degrees_le V one_pos] with k ⟨hZ, hV, _⟩ _ h
    exact ⟨hZ, by linarith [h hV]⟩
  obtain ⟨v, hv, hV⟩ := exists_tendsto_degrees (A := V) (a := m - 1) <| by
    filter_upwards [key, hm, eventually_degrees_le Z one_pos] with k ⟨hZ, hV, _⟩ _ h
    exact ⟨hV, by linarith [h hZ]⟩
  have := le_of_tendsto_of_tendsto lim (hz.add hv) (key.mono fun _ h => h.2.2)
  exact ⟨⟨z, hZ⟩, ⟨v, hV⟩, by linarith [hZ.le_deg, hV.le_deg]⟩

variable (T) in
theorem closed : T.finite.IsClosedUnderMatrices :=
  ⟨fun _ _ => ⟨0, degGE_bot⟩, fun hS t _ hU => (slope hS hU t (δ := 0) (η := 0) (by simp)).2.1,
    fun hS t _ hU => (slope hS hU t (δ := 0) (η := 0) (by simp)).1⟩

end Tower

end FontaineMazurTheory.Model
