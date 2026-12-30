import Gln.Reciprocity.FontaineMazur.Windows.Paths
import Gln.Reciprocity.FontaineMazur.Windows.FirstGround
import Gln.Reciprocity.FontaineMazur.Registers.PointLimit
import Gln.Reciprocity.FontaineMazur.Ground.Limit.Pairing
import Gln.Reciprocity.FontaineMazur.Extension.BaseChange.Registers

open Filter Topology NumberField IsDedekindDomain Discrete CatZeroCone EuclideanCone ModP FiltrationCone
open Real (exp log)
open scoped NNReal RealInnerProductSpace
noncomputable section
namespace FontaineMazurTheory.Window

variable {F : Type} [Field F] [NumberField F] {X : FiltrationCone F} {ι κ α β : Type} [Fintype ι] [Fintype κ]
  [DecidableEq ι] [DecidableEq κ]

variable {Λ : DepthSpace} {G : Ground Λ} [Registers G] {P : PrimeDepths Λ} {V : FieldDepths P F}

theorem exists_near_of_forall {E : Bundle Λ} [E.IsNeutral] {x : RealFiltration E.Sub} {r D : ℝ} (pos : 0 < r)
    (h : ∀ L : ℝ≥0, ∃ y k, HtLE y k ∧ k + L * dist x y < D + L * r) : ∃ y, dist x y ≤ r ∧ HtLE y D := by
  by_contra! none
  have high {y k} (hy : HtLE y k) (le : dist x y ≤ r) : D < k := not_le.1 fun h => none y le (hy.mono h)
  let S := {L : ℝ | ∃ y k, HtLE y k ∧ dist x y < r ∧ (k - D) / (r - dist x y) = L}
  have nonneg : ∀ L ∈ S, 0 ≤ L := by
    rintro _ ⟨y, k, hy, lt, rfl⟩
    exact div_nonneg (sub_pos.2 (high hy lt.le)).le (sub_pos.2 lt).le
  obtain ⟨y, k, hy, lt⟩ := h (sInf S).toNNReal
  rw [Real.coe_toNNReal _ (Real.sInf_nonneg nonneg)] at lt
  obtain near | eq | far := lt_trichotomy (dist x y) r
  · linarith [(le_div_iff₀ (sub_pos.2 near)).1 (csInf_le ⟨0, nonneg⟩ ⟨y, k, hy, near, rfl⟩)]
  · rw [eq] at lt
    linarith [high hy eq.le]
  suffices (D - k) / (dist x y - r) ≤ sInf S by linarith [(div_le_iff₀ (sub_pos.2 far)).1 this]
  refine le_csInf ?_ ?_
  · obtain ⟨z, l, near, -, -, -, -, hz⟩ := exists_htLE_near x (half_pos pos)
    exact ⟨_, z, l, hz, by rw [dist_comm]; linarith, rfl⟩
  rintro _ ⟨z, l, hz, near, rfl⟩
  obtain ⟨s, t, hs, ht, sum, eq⟩ := (Convex.mem_Icc (near.trans far).le).1 ⟨near.le, far.le⟩
  lift s to ℝ≥0 using hs
  lift t to ℝ≥0 using ht
  have le := dist_coneAdd_coneAdd_le (s • x) (t • x) (s • z) (t • y)
  rw [smul_coneAdd_smul, show s + t = 1 from NNReal.eq sum, one_smul, dist_smul_smul, dist_smul_smul, eq] at le
  have := mul_le_mul_of_nonneg_left (high ((hz.smul s).coneAdd (hy.smul t)) le).le (sub_pos.2 (near.trans far)).le
  rw [div_le_div_iff₀ (sub_pos.2 far) (sub_pos.2 near), ← eq]
  rw [eq_sub_of_add_eq sum] at this ⊢
  linarith

@[simps] def ReceivesPaths.first (R : Receives G.toBundle V X) (keeps : R.KeepsRegisters) : ReceivesPaths X G V where
  filter := pure 0
  point x := R.point (x 0)
  mean_eq hx := by have := hx.centered; exact R.mean_eq _
  tendsto_inner hx hy := by
    have := hx.centered; have := hy.centered
    rw [R.inner_eq]
    exact tendsto_pure_nhds _ _
  tendsto_pairing hx hy 𝔭 s hs := by
    have := hx.centered; have := hy.centered
    lift s to ℝ≥0 using hs
    refine (tendsto_pure_nhds _ _).mono_right (le_of_eq ?_)
    rw [R.pairing_smul]
    simp [conePairing]
  dist_truncate hx _ _ h := by have := hx.centered; exact (R.dist_truncate _ _).trans (h 0)
  exists_near {x} hx r r' D D' h hr hD := by
    have := hx.centered
    replace h : NearHeightLE r (x 0) D := by simpa using h 0
    have nonneg : 0 ≤ r := not_lt.1 fun neg => by
      obtain ⟨n, lt⟩ := exists_lt_nsmul (neg_pos.2 neg) D
      have := lipschitzHeight_nonneg.trans (h n)
      simp at lt this
      linarith
    refine exists_near_of_forall (nonneg.trans_lt hr) fun L => ?_
    simpa only [dist_comm (R.point _)] using R.exists_near _ ((h L).trans_lt
      (add_lt_add_of_lt_of_le hD (mul_le_mul_of_nonneg_left hr.le L.coe_nonneg)))
  point_perm hx g := by have := hx.centered; exact keeps.perm g _
  point_const := keeps.const
  onSites hx _ h := by have := hx.centered; exact keeps.onSites _ (h 0)

variable {Λ' : DepthSpace} {G' : Ground Λ'} {φ : DepthHom Λ Λ'} {M : Models}

@[simps] def ReceivesPaths.extension (W : ReceivesPaths X G V) (e : G.Extension G' φ) [Registers G']
    [keeps : e.KeepsRegisters] : ReceivesPaths X G' (V.map φ) where
  filter := W.filter
  point x := e.filt (W.point x)
  mean_eq hx := by rw [BundleMap.mean_filt, W.mean_eq hx]
  tendsto_inner hx hy := by simpa only [BundleMap.inner_filt] using W.tendsto_inner hx hy
  tendsto_pairing hx hy 𝔭 s hs := by
    rw [FieldDepths.map_toFun, ← map_smul, BundleMap.pairing_filt]
    all_goals first | exact W.tendsto_pairing hx hy 𝔭 hs | exact smul_nonneg hs (V.nonneg 𝔭)
  dist_truncate hx _ _ h := by simpa only [← BundleMap.filt_truncate, BundleMap.dist_filt] using W.dist_truncate hx h
  exists_near hx _ _ _ _ h hr hD := let ⟨y, near, low⟩ := W.exists_near hx h hr hD
    ⟨e.filt y, by rwa [BundleMap.dist_filt], e.htLE_filt.2 low⟩
  point_perm hx g := by rw [W.point_perm hx, e.filt_perm]
  point_const z := by rw [W.point_const, keeps.filt_point]
  onSites hx _ h := e.onSites_filt (W.onSites hx h)

section Limit
variable {ι : Type} {c : Scales ι} {Λs : ι → DepthSpace} {D : c.DepthLimit Λs Λ'} {H : ∀ i, Ground (Λs i)}
  (L : c.GroundLimit D H G') [∀ i, Registers (H i)] [Registers G'] [keeps : L.KeepsRegisters]

theorem ReceivesPaths.exists_limit {Ps : ∀ i, PrimeDepths (Λs i)} {Vs : ∀ i, FieldDepths (Ps i) F} {P' : PrimeDepths Λ'}
    {V' : FieldDepths P' F} (W : ∀ i, ReceivesPaths X (H i) (Vs i)) (lim : ∀ 𝔭, D.Lim (fun i => c.factor i • Vs i 𝔭) (V' 𝔭)) :
    ∃ W' : ReceivesPaths X G' V', ∀ {x}, IsTame x →
      L.FiltLim (fun i => (W i).point fun u => x (u + log (c.factor i))) (W'.point x) := by
  have eq (i u) : exp (u + log (c.factor i)) = c.factor i * exp u := by rw [Real.exp_add, Real.exp_log (c.factor_pos i), mul_comm]
  have near {x : ℝ → X} (hx : IsTame x) {r r' k k'} (h : ∀ u, NearHeightLE r (x u) (k * exp u)) (hr : r < r') (hk : k < k') (i) :=
    (W i).exists_near (hx.shift (log (c.factor i))) (fun u => (h _).mono le_rfl (by rw [eq, mul_assoc]))
      hr (mul_lt_mul_of_pos_right hk (c.factor_pos i))
  have has (x : ℝ → X) (hx : IsTame x) : ∃ x', L.FiltLim (fun i => (W i).point fun u => x (u + log (c.factor i))) x' :=
    Scales.BundleLimit.HasFiltLim.of_approx_htLE
      (fun ε pos => (hx.tails ε pos).imp fun R h => .of_forall fun i => (W i).dist_truncate (hx.shift _) fun _ => h _)
      fun ε pos => let ⟨k, h⟩ := hx.height _ (half_pos pos)
        ⟨k + 1, .of_forall (near hx h (half_lt_self pos) (lt_add_one k))⟩
  choose! π hπ using has
  let 𝒰 := c.filter.bind fun i => (W i).filter.map (· + log (c.factor i))
  have twice {f : ℝ → ℝ} {a : ι → ℝ} {b} (ha : Tendsto a c.filter (𝓝 b))
      (hf : ∀ i, Tendsto (fun u => f (u + log (c.factor i))) (W i).filter (𝓝 (a i))) : Tendsto f 𝒰 (𝓝 b) :=
    fun s hs => (ha.eventually (eventually_mem_nhds_iff.2 hs)).mono fun i h => hf i h
  have perm {x : ℝ → X} (hx : IsTame x) (g : LocalPerm) : π (fun u => g • x u) = g • π x :=
    (hπ _ (hx.perm g)).eq (L.filtLim_perm (hπ _ hx) g) (.of_forall fun i => (W i).point_perm (hx.shift _) g)
  refine ⟨⟨𝒰, π, fun hx => (hπ _ hx).mean_eq (.of_forall fun i => (W i).mean_eq (hx.shift _)),
    fun hx hy => twice ((hπ _ hx).tendsto_inner (hπ _ hy)) fun i => (W i).tendsto_inner (hx.shift _) (hy.shift _),
    fun hx hy 𝔭 s hs => ?_,
    fun hx R _ h => (hπ _ hx).dist_le ((hπ _ hx).truncate R) (.of_forall fun i => (W i).dist_truncate (hx.shift _) fun _ => h _),
    fun hx r r' _ _ h hr hk => ?_, perm,
    fun z => (hπ _ (isTame_point z)).eq (keeps.point z) (.of_forall fun i => (W i).point_const z),
    fun {x} hx I h => Ground.onSites_of_eventually fun f => ?_⟩, hπ _⟩
  · refine twice ((hπ _ hx).tendsto_pairing (hπ _ hy) ((lim 𝔭).smul s)
      (.of_forall fun i => smul_nonneg hs (smul_nonneg (c.factor_pos i).le ((Vs i).nonneg 𝔭)))) fun i => ?_
    rw [smul_smul]
    exact (((W i).tendsto_pairing (hx.shift _) (hy.shift _) 𝔭 (mul_nonneg hs (c.factor_pos i).le)).div_const _).congr
      fun u => by rw [eq, mul_assoc, div_div, mul_comm (exp u)]
  · obtain ⟨_, h1, h2⟩ := exists_between hr
    exact (hπ _ hx).exists_htLE_near h2 (.of_forall (near hx h h1 hk))
  · filter_upwards [eventually_relabelsOn f I] with g hg
    refine (L.filtLim_perm (hπ _ hx) g).eq ((L.rename f).filt (hπ _ hx)) (.of_forall fun i => ?_)
    exact (((W i).onSites (hx.shift _) fun _ => h _).rename_eq ((eventually_relabelsOn f I).mono fun k hk =>
      ((W i).dependsOnVar (hx.shift _) fun _ => h _).smul_eq_smul
        ((hk.smul_eq (dependsOn_pattern I)).trans (hg.smul_eq (dependsOn_pattern I)).symm))).symm

include keeps in
theorem HasWindows.limit {V : Places Λ} {φs : ∀ i, DepthHom Λ (Λs i)} (h : ∀ i, HasWindows (H i) (V.map (φs i)) M)
    (lim : ∀ δ, D.Lim (fun i => c.factor i • φs i δ) (φ δ)) : HasWindows G' (V.map φ) M := fun F _ _ σ =>
  (ReceivesPaths.exists_limit L (V' := (V.map φ).field σ) (fun i => (h i F σ).some) fun _ => lim _).nonempty

end Limit

theorem HasWindows.extension {V : Places Λ} (h : HasWindows G V M) (e : G.Extension G' φ) [Registers G'] [e.KeepsRegisters] :
    HasWindows G' (V.map φ) M := fun F _ _ σ => (h F σ).map (·.extension e)

theorem HasWindows.hasWindows_of_iteratedLimit {V : Places Λ} (h : HasWindows G V M) (later : G.IsIteratedLimit G' φ) :
    ∃ _ : Registers G', HasWindows G' (V.map φ) M := by
  induction later with
  | refl => exact ⟨_, h⟩
  | limit L _ lim _ ih =>
    choose _ ih using ih
    obtain ⟨_, _⟩ := L.exists_keepsRegisters
    exact ⟨_, .limit L ih lim⟩

theorem exists_hasWindows : ∃ (Λ : DepthSpace) (G : Ground Λ) (V : Places Λ) (_ : Registers G) (M : Models),
    G.ReceivesAll V ∧ HasWindows G V M := by
  obtain ⟨Λ, G, V, _, h⟩ := exists_firstGround_keepsRegisters
  choose M R keeps using h
  exact ⟨Λ, G, V, _, M, fun F _ _ σ => ⟨_, ⟨R F σ⟩⟩, fun F _ _ σ => ⟨.first _ (keeps F σ)⟩⟩

end FontaineMazurTheory.Window
