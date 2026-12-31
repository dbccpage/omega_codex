import Gln.Reciprocity.FontaineMazur.Registers.Defs
import Gln.Reciprocity.FontaineMazur.Ground.Product.Filtration
import Gln.GaussianModel.AbcAndZeta.ModuloPrime.Family.Entropy
import Gln.GaussianModel.AbcAndZeta.ModuloPrime.Family.OppositeInformationPoint

noncomputable section

open Function Filter Topology Discrete CatZeroCone EuclideanCone ModP
open scoped NNReal RealInnerProductSpace

namespace FontaineMazurTheory

section Subcones

variable {X : Type*} [CatZeroCone X] {K K' : Set X}

theorem Registers.isSubcone_closure (h : IsSubcone K) : IsSubcone (closure K) :=
  ⟨subset_closure h.1, fun a _ hx => map_mem_closure (continuous_const_smul a) hx (h.2 a),
    fun _ hx _ hy => map_mem_closure₂ (f := (· ∔ ·)) (continuous_fst.coneAdd continuous_snd) hx hy h.3⟩

theorem Registers.isSubcone_inter (h : IsSubcone K) (h' : IsSubcone K') : IsSubcone (K ∩ K') :=
  ⟨⟨h.1, h'.1⟩, fun a x hx => ⟨h.2 a x hx.1, h'.2 a x hx.2⟩,
    fun x hx y hy => ⟨h.3 x hx.1 y hy.1, h'.3 x hx.2 y hy.2⟩⟩

theorem Registers.splits_of_nonneg {n n' x : X} (h : IsOpposite n n') (le : 0 ≤ ⟪x, n⟫ + ⟪x, n'⟫) :
    Splits n n' x := (h.inner_add_inner_nonpos x).antisymm le

end Subcones

variable {Λ : DepthSpace} {G : Ground Λ} {x y : RealFiltration G.Sub}

namespace Ground

variable [G.Perms]

variable (G) in
abbrev perm (g : LocalPerm) : Embedding G.toBundle G.toBundle := Perms.perm g

instance : MulAction LocalPerm G.Sub where
  smul g S := (G.perm g).sub S
  one_smul S := congr($(Perms.perm_one (G := G)).sub S)
  mul_smul g k S := congr($(Perms.perm_mul (G := G) g k).sub S)

instance : IsValuedAction LocalPerm G.Sub :=
  ⟨fun g => map_inf (G.perm g).sub, fun g => map_top (G.perm g).sub, fun g => (G.perm g).val_sub⟩

theorem perm_filt (g : LocalPerm) (x : RealFiltration G.Sub) : (G.perm g).filt x = g • x := rfl

@[simp] theorem mean_perm (g : LocalPerm) (x : RealFiltration G.Sub) : (g • x).mean = x.mean :=
  (G.perm g).mean_filt x

theorem rename_filt_smul (f : ℕ ↪ ℕ) (g : LocalPerm) (x : RealFiltration G.Sub) :
    (G.rename f).filt (g • x) = pushPerm f g • (G.rename f).filt x :=
  congr($(Perms.perm_trans_rename (G := G) f g).filt x)

variable (G) in
def OnSites (x : RealFiltration G.Sub) : Prop :=
  ∀ f, Tendsto (fun k : LocalPerm => k • x) (relabelFilter f) (𝓝 ((G.rename f).filt x))

theorem onSites_of_eventually (h : ∀ f, ∀ᶠ k : LocalPerm in relabelFilter f, k • x = (G.rename f).filt x) :
    G.OnSites x := fun f => tendsto_nhds_of_eventually_eq (h f)

theorem OnSites.rename_eq (h : G.OnSites x) {f : ℕ ↪ ℕ} (eq : ∀ᶠ k : LocalPerm in relabelFilter f, k • x = y) :
    (G.rename f).filt x = y := tendsto_nhds_unique (h f) (tendsto_nhds_of_eventually_eq eq)

theorem OnSites.perm (h : G.OnSites x) (g : LocalPerm) : G.OnSites (g • x) := fun f => by
  rw [rename_filt_smul]
  refine (((isometry_smul _ (pushPerm f g)).continuous.tendsto _).comp (h f)).congr' ?_
  filter_upwards [eventually_pushPerm_eq_conj f g] with k hk
  simp [hk, mul_smul]

theorem isClosed_onSites : IsClosed {x | G.OnSites x} := by
  simp only [OnSites, Set.setOf_forall]
  exact isClosed_iInter fun f => (LipschitzWith.uniformEquicontinuous _ 1 fun k : LocalPerm =>
    (isometry_smul (RealFiltration G.Sub) k).lipschitz).equicontinuous.isClosed_setOf_tendsto (by fun_prop)

theorem isSubcone_onSites : IsSubcone {x | G.OnSites x} where
  zero_mem f := by simp [group_smul_zero]
  smul_mem a x h f := by simpa only [Embedding.filt_smul, smul_comm _ a] using (h f).const_smul a
  coneAdd_mem x hx y hy f := by
    simp only [Embedding.filt_coneAdd, group_smul_coneAdd]
    exact ((continuous_fst.coneAdd continuous_snd).tendsto _).comp ((hx f).prodMk_nhds (hy f))

omit [G.Perms] in
theorem inl_eq_rename_even (x : RealFiltration G.Sub) : G.tensor.inl x = (G.rename IndexRelabelling.even).filt x :=
  RealFiltration.ext fun a => by simp [G.left_eq]

omit [G.Perms] in
theorem inr_eq_rename_odd (x : RealFiltration G.Sub) : G.tensor.inr x = (G.rename IndexRelabelling.odd).filt x :=
  RealFiltration.ext fun a => by simp [G.right_eq]

theorem exists_smul_eq_inl_inr {α β : Type} {Z : SampleSpace → α} {Z' : SampleSpace → β}
    (h : Independent Z Z') : ∃ g : LocalPerm,
    (∀ x, G.OnSites x → DependsOnVar x Z → g • x = G.tensor.inl x) ∧
      ∀ y, G.OnSites y → DependsOnVar y Z' → g • y = G.tensor.inr y := by
  obtain ⟨g, left, right⟩ := h.exists_smul_eq_comp_restrictCopy
  refine ⟨g, fun x hx dep => ?_, fun x hx dep => ?_⟩
  · rw [inl_eq_rename_even]
    exact (hx.rename_eq (f := indexCopy 0) ((h.left.eventually_smul_eq 0).mono fun k hk =>
      dep.smul_eq_smul (hk.trans left.symm))).symm
  · rw [inr_eq_rename_odd]
    exact (hx.rename_eq (f := indexCopy 1) ((h.right.eventually_smul_eq 1).mono fun k hk =>
      dep.smul_eq_smul (hk.trans right.symm))).symm

end Ground

namespace Registers

open PartitionProfile

theorem isSubcone_mean_eq_zero : IsSubcone {x : RealFiltration G.Sub | x.mean = 0} where
  zero_mem := by simpa using (RealFiltration.inner_const_right (0 : RealFiltration G.Sub) 1).symm
  smul_mem a x (h : x.mean = 0) := by simp [RealFiltration.mean_smul, h]
  coneAdd_mem x (hx : x.mean = 0) y (hy : y.mean = 0) := by simp [RealFiltration.mean_coneAdd, hx, hy]

theorem isClosed_mean_eq_zero : IsClosed {x : RealFiltration G.Sub | x.mean = 0} := by
  simpa [RealFiltration.inner_const_right] using isClosed_eq (g := fun _ => 0)
    (f := fun x : RealFiltration G.Sub => ⟪x, .const 1⟫) (by fun_prop) (by fun_prop)

variable [Registers G]

local notation "F" => point (G := G)

theorem smul_point (g : LocalPerm) (z : PartitionProfile) : g • F z = F (g • z) :=
  RealFiltration.ext (perm_step g z)

theorem point_zero : F 0 = 0 := by
  simpa [EuclideanCone.zero_smul] using point_smul (G := G) 0 0

theorem isOpposite_ofCoeffs (ξ) : IsOpposite (F (ofCoeffs ξ)) (F (ofCoeffs (-ξ))) := by
  rw [IsOpposite, ← point_add, add_neg_cancel, ofCoeffs_zero, point_zero]

theorem isOpposite_block (I) : IsOpposite (F (block 1 I)) (F (block (-1) I)) :=
  block_neg I ▸ isOpposite_ofCoeffs _

theorem splits_ofCoeffs (ξ η) : Splits (F (ofCoeffs η)) (F (ofCoeffs (-η))) (F (ofCoeffs ξ)) := by
  refine (isOpposite_ofCoeffs η).splits_of_dist_le (le_of_eq ?_)
  rw [← dist_coneAdd_self _ (F (ofCoeffs (-η))), ← point_add, ← point_add, add_neg_cancel_right]

theorem point_block_insert {n : Site} {I : Finset Site} (h : n ∉ I) (c : ℝ) :
    F (block c (insert n I)) = F (block c {n}) ∔ F (block c I) := by
  rw [← point_add]
  refine congrArg (fun ξ => F (ofCoeffs ξ)) (Finsupp.ext fun m => ?_)
  simp only [Finsupp.add_apply, Finsupp.indicator_apply]
  grind

theorem onSites_point (z : PartitionProfile) : G.OnSites (F z) := by
  obtain ⟨g, ξ, rfl⟩ := z.exists_eq
  rw [← smul_point]
  refine Ground.OnSites.perm (Ground.onSites_of_eventually fun f => ?_) g
  refine (eventually_smul_eq_of_relabel f (x := ofCoeffs ξ) (y := ofCoeffs (ξ.embDomain (relabelSite f)))
    fun t ω ω' => ?_).mono fun k hk => ?_
  · simp only [ofCoeffs_iff]
    refine ⟨fun h => ⟨fun n hn => h (relabelSite f n) (by simpa using hn), fun ht n hn =>
      h n (by rwa [Finsupp.embDomain_notin_range _ _ _ hn])⟩, fun h n hn => ?_⟩
    by_cases mem : n ∈ Set.range (relabelSite f)
    · obtain ⟨m, rfl⟩ := mem
      exact h.1 m (by simpa using hn)
    · exact h.2 (by rwa [Finsupp.embDomain_notin_range _ _ _ mem] at hn) n mem
  · rw [smul_point, hk]
    exact (RealFiltration.ext (rename_step f ξ)).symm

variable (G) in
def split : Set (RealFiltration G.Sub) := {x | ∀ᶠ I in atTop, Splits (F (block 1 I)) (F (block (-1) I)) x}

theorem smul_mem_split (g : LocalPerm) (h : x ∈ split G) : g • x ∈ split G := by
  refine (Eventually.and h (LocalPerm.eventually_mem_localPermsOn g)).mono fun I ⟨h, hg⟩ => ?_
  rwa [Splits, ← smul_block hg 1, ← smul_block hg (-1), ← smul_point, ← smul_point, inner_group_smul,
    inner_group_smul]

theorem isSubcone_split : IsSubcone (split G) where
  zero_mem := Eventually.of_forall fun I => by simp [Splits]
  smul_mem a _ h := Eventually.mono h fun _ h => h.smul a
  coneAdd_mem _ hx _ hy := (Eventually.and hx hy).mono fun I h => h.1.coneAdd (isOpposite_block I) h.2

theorem point_mem_split (z : PartitionProfile) : F z ∈ split G := by
  obtain ⟨g, ξ, rfl⟩ := z.exists_eq
  exact smul_point (G := G) .. ▸ smul_mem_split g (Eventually.of_forall fun I => block_neg I ▸ splits_ofCoeffs ..)

instance entropyCone : EntropyCone (RealFiltration G.Sub) where
  point := F
  smul_point := smul_point
  point_add := point_add
  norm_point_sq := norm_point_sq
  centered := {x | G.OnSites x} ∩ ({x | x.mean = 0} ∩ closure (split G))
  isClosed_centered := Ground.isClosed_onSites.inter (isClosed_mean_eq_zero.inter isClosed_closure)
  isSubcone_centered := isSubcone_inter Ground.isSubcone_onSites
    (isSubcone_inter isSubcone_mean_eq_zero (isSubcone_closure isSubcone_split))
  smul_mem_centered g x h := ⟨Ground.OnSites.perm h.1 g, (Ground.mean_perm g x).trans h.2.1,
    map_mem_closure (isometry_smul _ g).continuous h.2.2 fun _ => smul_mem_split g⟩
  point_mem_centered z := ⟨onSites_point z, mean_point z, subset_closure (point_mem_split z)⟩
  centered_subset_closure _ h := h.2.2
  inner_eq_zero h x hx y hy dx dy := by
    obtain ⟨g, left, right⟩ := G.exists_smul_eq_inl_inr h
    rw [← inner_group_smul g, left x hx.1 dx, right y hy.1 dy, Tensor.inner_inl_inr, hx.2.1, zero_mul]

@[simp] theorem entropyCone_point (z) : EntropyCone.point (RealFiltration G.Sub) z = F z := rfl

instance (z) : IsCentered (F z) := ⟨EntropyCone.point_mem_centered z⟩

theorem onSites (x : RealFiltration G.Sub) [h : IsCentered x] : G.OnSites x := h.mem.1

theorem mean_eq_zero (x : RealFiltration G.Sub) [h : IsCentered x] : x.mean = 0 := h.mem.2.1

end Registers

end FontaineMazurTheory
