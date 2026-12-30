import Gln.Reciprocity.FontaineMazur.Boxes.Reading.Defs
import Gln.Reciprocity.FontaineMazur.Registers.Model
import Gln.Reciprocity.FontaineMazur.Ground.Product.MeanHeight

noncomputable section

open Filter Topology Discrete CatZeroCone EuclideanCone FontaineMazurTheory.Registers FontaineMazurTheory.Registers.Point
open FontaineMazurTheory.Placement (std apart_std mover)
open scoped NNReal RealInnerProductSpace

namespace FontaineMazurTheory.Boxes

theorem exists_tailCentre {X : Type*} [CatZeroCone X] {ξ : ℕ → X} {C : ℝ} (bound : ∀ n, ‖ξ n‖ = C) :
    ∃ y : X, (∀ K, IsClosed K → IsConvex K → (∀ᶠ n in atTop, ξ n ∈ K) → y ∈ K) ∧
      ∀ c, (∀ n, ⟪y, ξ n⟫ ≤ c) → ‖y‖ ^ 2 ≤ c := by
  let T (n : ℕ) := ⋂₀ {K | IsClosed K ∧ IsConvex K ∧ ∀ m ≥ n, ξ m ∈ K}
  have convex (n) : IsConvex (T n) := fun u hu v hv a b sum K hK => hK.2.1 u (hu K hK) v (hv K hK) a b sum
  have mem (n) : ξ n ∈ T n := fun K hK => hK.2.2 n le_rfl
  have anti : Antitone T := fun n m le u hu K hK => hu K ⟨hK.1, hK.2.1, fun k hk => hK.2.2 k (le.trans hk)⟩
  choose y hy least using fun n => (convex n).exists_nearest (isClosed_sInter fun _ h => h.1) ⟨_, mem n⟩ 0
  simp only [dist_comm (0 : X), ← norm_def] at least
  have mono : Monotone fun n => ‖y n‖ ^ 2 := fun n m le =>
    (le_add_of_nonneg_right (sq_nonneg _)).trans (least n _ (anti le (hy m)))
  obtain ⟨a, lim⟩ : ∃ a, Tendsto (fun n => ‖y n‖ ^ 2) atTop (𝓝 a) := .intro _ <| tendsto_atTop_ciSup mono ⟨C ^ 2, Set.forall_mem_range.2 fun n =>
    bound n ▸ (le_add_of_nonneg_right (sq_nonneg _)).trans (least n _ (mem n))⟩
  obtain ⟨z, hz⟩ := cauchySeq_tendsto_of_complete (u := y) <|
    cauchySeq_of_le_tendsto_0' (fun n => √(a - ‖y n‖ ^ 2))
      (fun n m le => Real.le_sqrt_of_sq_le (by linarith [least n _ (anti le (hy m)), mono.ge_of_tendsto lim m]))
      (by simpa using (lim.const_sub a).sqrt)
  refine ⟨z, fun K a b c => a.mem_of_tendsto hz
    ((eventually_forall_ge_atTop.2 c).mono fun n hn => hy n K ⟨a, b, hn⟩), fun c hc => ?_⟩
  have := le_of_tendsto_of_tendsto' (hz.coneInner hz)
    ((((tendsto_const_nhds (x := z)).dist hz).mul_const C).const_add c) fun n => by
      have := inner_le_inner_add_of_dist_le (le_refl (dist z (y n))) (ξ n)
      rw [bound] at this
      linarith [least n _ (mem n), EuclideanCone.dist_sq_eq (y n) (ξ n), hc n, EuclideanCone.inner_self (y n)]
  simpa [EuclideanCone.inner_self] using this

theorem placement_ext {A D : Type} {R S : Placement (A × D)} (fst : R.fst = S.fst) (snd : R.snd = S.snd) :
    R = S := by
  refine Placement.ext (funext fun ω => Prod.ext congr($(fst).get ω) congr($(snd).get ω)) (funext₂ fun a ω => ?_)
  simpa using congr($(fst).put a.1 ($(snd).put a.2 ω))

variable {A D C : Type} [Finite A] [Nonempty A] [Finite D] [Nonempty D] [Finite C] [Nonempty C]

theorem eventually_smul_site (g : LocalPerm) : ∀ᶠ n in cofinite, g • Placement.site n = .site n := by
  obtain ⟨I, hI⟩ := LocalPerm.exists_mem_localPermsOn g⁻¹
  have h : ∀ ω ω', g.1.symm (I.piecewise ω ω') = I.piecewise (g.1.symm ω) ω' := isLocalPermOn_iff_piecewise.1 hI
  have same (ω) : I.piecewise (g.1.symm ω) ω = g.1.symm ω := by rw [← h, Finset.piecewise_same]
  refine I.eventually_cofinite_notMem.mono fun n hn => Placement.ext (funext fun ω => ?_) (funext₂ fun a ω => ?_)
  · simpa [hn] using (congrFun (same ω) n).symm
  · have := h ω (Function.update ω n a)
    rw [← Finset.update_piecewise_of_notMem _ _ _ hn, ← Finset.update_piecewise_of_notMem _ _ _ hn, same,
      Finset.piecewise_same] at this
    exact (g.1.symm_apply_eq.1 this).symm

variable (D) in
theorem eventually_smul_std_eq (g : LocalPerm) : ∀ᶠ n in atTop, g • std D (n + 1) = std D (n + 1) := by
  have inj : Function.Injective fun n : ℕ => ((Placement.alphabet D, n + 1) : Site) := fun _ _ h => by simpa using h
  rw [← Nat.cofinite_eq_atTop]
  exact (inj.tendsto_cofinite.eventually (eventually_smul_site g)).mono fun n h =>
    (Placement.smul_map ..).trans (congrArg (Placement.map · _) h)

variable (A D) in
def farPlacement (n : ℕ) : Placement (A × D) := (apart_std A D (Nat.succ_ne_zero n).symm).prod

@[simp] theorem farPlacement_fst (n : ℕ) : (farPlacement A D n).fst = std A 0 := Placement.Apart.prod_fst _

@[simp] theorem farPlacement_snd (n : ℕ) : (farPlacement A D n).snd = std D (n + 1) := Placement.Apart.prod_snd _

variable {Λ : DepthSpace} {G : Ground Λ} [Registers G]

theorem sum_zero_read (z : Point G A) (R : Placement (A × D)) :
    (Point.sum z (0 : Point G D)).read R = z.read R.fst := by simp [sum_read]

theorem filt_proj_mem (x : Point G (A × D)) {K : Set (RealFiltration G.Sub)} (closed : IsClosed K)
    (convex : IsConvex K) (h : ∀ᶠ n in atTop, x.read (farPlacement A D n) ∈ K) :
    Point.filt (G.points.proj x) ∈ K := by
  obtain ⟨y, hull, least⟩ := exists_tailCentre fun n => (isConeEmbedding_read (farPlacement A D n)).norm_map x
  let Fixed (w : RealFiltration G.Sub) := ∀ g : LocalPerm, g • std A 0 = std A 0 → g • w = w
  set R := farPlacement A D 0 with hR
  have fixed : Fixed y := fun g hg => by
    refine hull {u | g • u = u} (isClosed_eq (continuous_const_smul g) continuous_id)
      (fun u (hu : _ = _) v (hv : _ = _) a b _ => ?_) ((eventually_smul_std_eq D g).mono fun n hn => ?_)
    · exact (group_smul_coneAdd ..).trans (by rw [smul_comm g a, smul_comm g b, hu, hv])
    · exact (x.smul_read _ g).trans (congrArg _ (placement_ext (by simpa [← Placement.smul_fst])
        (by simpa [← Placement.smul_snd])))
  have same {w} (hw : Fixed w) (n) : ⟪w, x.read (farPlacement A D n)⟫ = ⟪w, x.read R⟫ := by
    obtain ⟨g, hg⟩ := Placement.exists_smul_eq R (farPlacement A D n)
    rw [← inner_group_smul g w (x.read R), smul_read, hg,
      hw g (by simpa [← Placement.smul_fst, hR] using congrArg Placement.fst hg)]
  have le {w} (hw : Fixed w) : ⟪w, x.read R⟫ ≤ ⟪w, y⟫ :=
    hull _ (Ground.isClosed_le_inner _ w) (isConvex_le_inner _ w) (.of_forall fun n => (same hw n).ge)
  have ge := least _ fun n => (same fixed n).le
  have onSites : G.OnSites y := hull _ Ground.isClosed_onSites Ground.isSubcone_onSites.isConvex
    (.of_forall fun n => (x.isPoint_read _).onSites)
  have splits : Splits (block G A 1).filt (block G A (-1)).filt y := by
    have left {w} (on : G.OnSites w) (hw : Fixed w) : G.tensor.sum w 0 = w := by
      rw [Tensor.sum_zero, Ground.inl_eq_rename_even]
      exact on.rename_eq ((Placement.eventually_smul_std A IndexRelabelling.even 0).mono hw)
    have blocks (c) : (block G (A × D) c).read R = G.tensor.sum (block G A c).filt (block G D c).filt := by
      rw [Tensor.sum, Ground.inl_eq_rename_even, Ground.inr_eq_rename_odd, rename_filt, rename_filt]
      simp [block_read, point_block_prod, hR]
    set w := y ∔ (block G A 1).filt ∔ (block G A (-1)).filt with hw
    have fixed' : Fixed w := fun g hg => by
      simp only [hw, group_smul_coneAdd, fixed g hg, (isPoint _).fixed g hg]
    have on : G.OnSites w := Ground.isSubcone_onSites.coneAdd_mem _
      (Ground.isSubcone_onSites.coneAdd_mem _ onSites _ (isPoint _).onSites) _ (isPoint _).onSites
    have e₁ : x.read R ∔ (block G _ 1).read R ∔ (block G _ (-1)).read R = x.read R := by
      simpa only [block_read] using (x.isPoint_read R).splits.coneAdd_coneAdd_eq_self (isOpposite_placement R)
    have e₂ : G.tensor.sum y 0 ∔ (block G _ 1).read R ∔ (block G _ (-1)).read R = w := by
      rw [blocks, blocks, Tensor.sum_coneAdd_sum, Tensor.sum_coneAdd_sum, zero_coneAdd,
        show (block G D 1).filt ∔ (block G D (-1)).filt = 0 from isOpposite_placement _, left on fixed']
    rw [left onSites fixed] at e₂
    have near : dist w (x.read R) ≤ dist y (x.read R) := by
      conv_lhs => rw [← e₁, ← e₂]
      exact (dist_coneAdd_right_le ..).trans (dist_coneAdd_right_le ..)
    have eq : w = y := eq_of_norm_sq_add_norm_sq_le_two_mul_inner (by
      linarith [pow_le_pow_left₀ dist_nonneg near 2, EuclideanCone.dist_sq_eq w (x.read R),
        EuclideanCone.dist_sq_eq y (x.read R), le fixed'])
    exact (isOpposite_placement _).splits_of_dist_le ((congrArg (dist · _) eq).ge.trans (dist_coneAdd_self ..).le)
  have point : IsPoint (std A 0) y := ⟨onSites, fixed, hull _ isClosed_mean_eq_zero
    isSubcone_mean_eq_zero.isConvex (.of_forall fun n => (x.isPoint_read _).mean_eq), splits⟩
  have read (z : Point G A) : ⟪x, Point.sum z (0 : Point G D)⟫ = ⟪z.filt, x.read R⟫ := by
    rw [← inner_read _ _ R, sum_zero_read, hR, farPlacement_fst, read_std, EuclideanCone.inner_comm]
  have eq : G.points.proj x = Point.mk y point :=
    IsGradientOn.unique ⟨Set.mem_univ _, fun z _ => (read z).le.trans ((le z.isPoint.fixed).trans
      (EuclideanCone.inner_comm _ _).le), ge.trans (read (.mk y point)).ge⟩
      ((G.points.isConeEmbedding_inl A D).isGradientOn_nearest x)
  exact eq ▸ hull K closed convex h

theorem filt_proj_mem' (x : Point G (A × D)) {K : Set (RealFiltration G.Sub)} (closed : IsClosed K)
    (convex : IsConvex K) (h : ∀ g : LocalPerm, g • x.filt ∈ K) : Point.filt (G.points.proj x) ∈ K :=
  filt_proj_mem x closed convex (.of_forall fun _ => h _)

theorem heightLE_filtration_proj {x : Point G (A × D)} {c : ℝ} (h : HtLE x.filt c) :
    HtLE (Point.filt (G.points.proj x)) c :=
  filt_proj_mem' x (isClosed_setOf_htLE _ c) (isConvex_setOf_htLE _ c) fun g => h.filt (G.perm g)

theorem inner_sum_proj (x : Point G (A × D)) :
    ⟪x, Point.sum (G.points.proj x) (0 : Point G D)⟫ = ‖G.points.proj x‖ ^ 2 :=
  (G.points.isConeEmbedding_inl A D).inner_apply_nearest x

def outer {A C D : Type} (R : Placement ((A × C) × D)) : Placement (A × D) :=
  (R.map (B := (A × D) × C) ⟨fun x => ((x.1.1, x.2), x.1.2), fun x => ((x.1.1, x.2), x.1.2), fun _ => rfl, fun _ => rfl⟩).fst

theorem inner_read_le_proj (x : Point G (A × D)) (z : Point G (A × C)) (R : Placement ((A × C) × D)) :
    ⟪z.read R.fst, x.read (outer R)⟫ ≤ ⟪z, Point.sum (G.points.proj x) (0 : Point G C)⟫ := by
  rw [← inner_read _ _ (farPlacement A C 0), sum_zero_read, farPlacement_fst, read_std]
  refine filt_proj_mem x (Ground.isClosed_le_inner _ _) (isConvex_le_inner _ _) ?_
  have far := Placement.eventually_apart_std D (farPlacement A C 0)
  rw [Nat.cofinite_eq_atTop] at far
  refine ((tendsto_add_atTop_nat 1).eventually far).mono fun n apart => le_of_eq (α := ℝ) ?_
  obtain ⟨g, hg⟩ := Placement.exists_smul_eq R apart.prod
  have eq : outer apart.prod = farPlacement A D n :=
    placement_ext (show apart.prod.fst.fst = _ by simp) (show apart.prod.snd = _ by simp)
  rw [← inner_group_smul g, smul_read, smul_read, Placement.smul_fst, show g • outer R = outer (g • R) from rfl,
    hg, eq, apart.prod_fst]

theorem inner_read_coneAdd_le_proj (x : Point G (A × D)) (w : Point G C) (z : Point G (A × C))
    (R : Placement ((A × C) × D)) :
    ⟪z.read R.fst, x.read (outer R) ∔ w.read R.fst.snd⟫ ≤ ⟪z, Point.sum (G.points.proj x) w⟫ := by
  have j := isConeEmbedding_read (G := G) R.fst
  have eq : j.nearest (x.read (outer R)) = Point.sum (G.points.proj x) 0 := by
    refine IsGradientOn.unique ⟨Set.mem_univ _, fun z _ => ?_, le_of_eq ?_⟩ (j.isGradientOn_nearest _)
    · rw [EuclideanCone.inner_comm, EuclideanCone.inner_comm _ z]
      exact inner_read_le_proj x z R
    · refine (congrArg (· ^ 2) (G.points.norm_sum_zero _)).trans ((inner_sum_proj x).symm.trans ?_)
      rw [← inner_read _ _ (outer R), sum_zero_read, sum_zero_read]
      rfl
  have read : (Point.sum (0 : Point G A) w).read R.fst = w.read R.fst.snd := by simp [sum_read]
  have zero : ⟪x.read (outer R), w.read R.fst.snd⟫ = 0 := inner_read_fst_snd x w _
  have add := j.nearest_coneAdd (x := x.read (outer R)) (y := Point.sum 0 w) (by
    rw [eq, read, EuclideanCone.inner_comm (w.read _), zero]
    exact (G.points.inner_sum _ _ _ _).le.trans (by simp))
  rw [eq, read, show Point.sum (G.points.proj x) (0 : Point G C) ∔ Point.sum 0 w = Point.sum (G.points.proj x) w from
    (G.points.sum_coneAdd_sum _ _ _ _).trans (by simp)] at add
  rw [← add, EuclideanCone.inner_comm, EuclideanCone.inner_comm z]
  exact j.inner_le_inner_nearest _ z

instance descends : G.points.Descends where
  proj_sum {A D A' D'} _ _ _ _ _ _ _ _ (x : Point G _) (y : Point G _) := by
    refine IsGradientOn.unique ⟨Set.mem_univ _, fun (z : Point G _) _ => ?_, le_of_eq ?_⟩
      ((G.points.isConeEmbedding_inl _ _).isGradientOn_nearest _)
    · obtain ⟨R⟩ : Nonempty (Placement ((A × A') × D × D')) := ⟨std _ 0⟩
      obtain ⟨S⟩ : Nonempty (Placement (A × A' × D')) := ⟨std _ 0⟩
      have first := inner_read_coneAdd_le_proj x y (Point.relabel (.prodAssoc A A' D') (Point.sum z 0))
        (R.map ⟨fun a => ((a.1.1, a.1.2, a.2.2), a.2.1), fun a => ((a.1.1, a.1.2.1), a.2, a.1.2.2),
          fun _ => rfl, fun _ => rfl⟩)
      have second := inner_read_coneAdd_le_proj y (G.points.proj x) (Point.relabel (.prodComm A A') z)
        (S.map ⟨fun a => ((a.2.1, a.1), a.2.2), fun a => (a.1.2, a.1.1, a.2), fun _ => rfl, fun _ => rfl⟩)
      refine (le_of_eq ?_).trans (first.trans ((le_of_eq ?_).trans (second.trans (le_of_eq ?_))))
      · refine (EuclideanCone.inner_comm _ _).trans ((inner_read (G := G) _ _ R).symm.trans ?_)
        simp only [relabel_read, sum_read, zero_read, coneAdd_zero]
        rfl
      · rw [← inner_read _ _ S, coneAdd_comm]
        simp only [relabel_read, sum_read, zero_read, coneAdd_zero]
        rfl
      · rw [← G.points.inner_relabel (.prodComm A A') _ z, G.points.relabel_prodComm]
        exact EuclideanCone.inner_comm _ _
    · have general (P : Traces.Points) (x : P.Point (A × D)) (y : P.Point (A' × D')) :
          ‖P.sum (P.proj x) (P.proj y)‖ ^ 2 = ⟪P.relabel (Equiv.prodProdProdComm A D A' D') (P.sum x y),
            P.sum (P.sum (P.proj x) (P.proj y)) 0⟫ := by
        rw [← P.sum_zero, ← P.relabel_prodProdProdComm, P.inner_relabel, P.inner_sum, P.norm_sum_sq]
        exact .symm congr($((P.isConeEmbedding_inl A D).inner_apply_nearest x) +
          $((P.isConeEmbedding_inl A' D').inner_apply_nearest y))
      exact general G.points x y

theorem isClosed_heightLE_filtration (c : ℝ) : IsClosed {x : Point G A | HtLE x.filt c} :=
  (isClosed_setOf_htLE _ c).preimage isConeEmbedding_filt.isometry.continuous

instance hasReadings (V : EqualPlaces Λ) : (G.model V).HasReadings where
  toDescends := descends
  height_proj := heightLE_filtration_proj
  isClosed_constants _ _ _ := isClosed_heightLE_filtration 0

end FontaineMazurTheory.Boxes
