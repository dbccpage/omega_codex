import Gln.Reciprocity.FontaineMazur.Registers.EntropyCone
import Gln.Reciprocity.FontaineMazur.Registers.Placement

noncomputable section

open Function Filter Topology Discrete CatZeroCone EuclideanCone ModP
open scoped NNReal RealInnerProductSpace

namespace FontaineMazurTheory.Registers

open Placement (std mover)

variable {Λ : DepthSpace} {G : Ground Λ} [Registers G] {Ω A B : Type} [Finite Ω] [Nonempty Ω] [Finite A]
  [Nonempty A] [Finite B] [Nonempty B]

local notation "F" => point (G := G)

theorem isOpposite_placement (P : Placement Ω) : IsOpposite (F (P.block 1)) (F (P.block (-1))) := by
  simp only [Placement.block, ← smul_point]
  exact (G.perm _).isConeEmbedding_filt.isOpposite (isOpposite_block _)

theorem point_block_prod (P : Placement (A × B)) (c : ℝ) :
    F (P.block c) = F (P.fst.block c) ∔ F (P.snd.block c) := by
  obtain ⟨g, rfl⟩ := (Placement.apart_std A B zero_ne_one).prod.exists_smul_eq P
  simp only [← Placement.smul_fst, ← Placement.smul_snd, Placement.block_smul, ← smul_point,
    ← group_smul_coneAdd, Placement.Apart.prod_fst, Placement.Apart.prod_snd]
  rw [Placement.block_prod_std zero_ne_one, Placement.block_std, Placement.block_std,
    point_block_insert (by simp)]

theorem ker_std_get (l : ℕ) : Setoid.ker (std Ω l).get = Setoid.ker (pattern {(Placement.alphabet Ω, l)}) :=
  Setoid.ext fun ω ω' => (Placement.bijective_code_pattern (Ω := Ω) l).1.eq_iff (a := pattern _ ω) (b := pattern _ ω')

theorem ker_get (P : Placement Ω) :
    Setoid.ker P.get = Setoid.ker (mover (std Ω 0) P • pattern {(Placement.alphabet Ω, 0)}) := by
  conv_lhs => rw [← Placement.mover_smul (std Ω 0) P]
  exact congrArg (mover (std Ω 0) P • ·) (ker_std_get (Ω := Ω) 0)

theorem info_get (P : Placement Ω) : info (RealFiltration G.Sub) P.get = F (P.block 1) := by
  rw [info_eq_smul (ker_get P), info_pattern]
  exact smul_point ..

theorem isOppositeInfo_block (P : Placement Ω) : IsOppositeInfo P.get (F (P.block (-1))) :=
  ⟨_, _, ker_get P, (smul_point ..).symm⟩

structure IsPoint (P : Placement Ω) (x : RealFiltration G.Sub) : Prop where
  onSites : G.OnSites x
  fixed : ∀ g : LocalPerm, g • P = P → g • x = x
  mean_eq : x.mean = 0
  splits : Splits (F (P.block 1)) (F (P.block (-1))) x

section

variable {P : Placement Ω} {x : RealFiltration G.Sub}

theorem IsPoint.smul_eq (h : IsPoint P x) {g k : LocalPerm} (eq : g • P = k • P) : g • x = k • x := by
  rw [← inv_smul_eq_iff, ← mul_smul] at eq ⊢
  exact h.fixed _ eq

theorem IsPoint.perm (h : IsPoint P x) (g : LocalPerm) : IsPoint (g • P) (g • x) where
  onSites := h.onSites.perm g
  fixed k hk := by rw [← mul_smul] at hk ⊢; exact h.smul_eq hk
  mean_eq := by simp [h.mean_eq]
  splits := by simpa only [Splits, Placement.block_smul, ← smul_point, inner_group_smul] using h.splits

theorem IsPoint.of_map {e : Ω ≃ A} (h : IsPoint (P.map e) x) : IsPoint P x :=
  ⟨h.onSites, fun g hg => h.fixed g (by rw [Placement.smul_map, hg]), h.mean_eq, by simpa using h.splits⟩

theorem IsPoint.of_dependsOnVar [IsCentered x] (h : DependsOnVar x P.get) : IsPoint P x :=
  ⟨Registers.onSites x, fun g hg => h g (congrArg Placement.get hg), mean_eq_zero x,
    info_get (G := G) P ▸ (isOppositeInfo_block P).splits h⟩

theorem isPoint_block (P : Placement Ω) (c : ℝ) : IsPoint P (F (P.block c)) := by
  refine ⟨onSites_point _, fun g hg => by rw [smul_point, ← Placement.block_smul, hg], mean_point _, ?_⟩
  simp only [Splits, Placement.block, ← smul_point, inner_group_smul]
  rw [PartitionProfile.block_neg]
  exact splits_ofCoeffs ..

theorem isSubcone_isPoint (P : Placement Ω) : IsSubcone {x : RealFiltration G.Sub | IsPoint P x} where
  zero_mem := ⟨Ground.isSubcone_onSites.1, fun g _ => group_smul_zero g, isSubcone_mean_eq_zero.1, by simp [Splits]⟩
  smul_mem a x h := ⟨Ground.isSubcone_onSites.2 a x h.1, fun g hg => by rw [smul_comm, h.2 g hg],
    isSubcone_mean_eq_zero.2 a x h.3, h.4.smul a⟩
  coneAdd_mem x h y k := ⟨Ground.isSubcone_onSites.3 x h.1 y k.1,
    fun g hg => by rw [group_smul_coneAdd, h.2 g hg, k.2 g hg], isSubcone_mean_eq_zero.3 x h.3 y k.3,
    h.4.coneAdd (isOpposite_placement P) k.4⟩

theorem isClosed_isPoint (P : Placement Ω) : IsClosed {x : RealFiltration G.Sub | IsPoint P x} :=
  isClosed_of_closure_subset fun _ h =>
    ⟨closure_minimal (fun _ h => h.1) Ground.isClosed_onSites h,
      fun g hg => closure_minimal (fun _ h => h.2 g hg) (isClosed_eq (isometry_smul _ g).continuous continuous_id) h,
      closure_minimal (fun _ h => h.3) isClosed_mean_eq_zero h,
      closure_minimal (t := {x | ⟪x, F (P.block 1)⟫ + ⟪x, F (P.block (-1))⟫ = 0}) (fun _ h => h.4)
        (isClosed_eq (by fun_prop) (by fun_prop)) h⟩

end

variable (G Ω) in
def Point : Type := {x : RealFiltration G.Sub // IsPoint (std Ω 0) x}

instance : CatZeroCone (Point G Ω) := (isSubcone_isPoint _).catZeroCone (isClosed_isPoint _)

variable (G) in
def tensorAt (P : Placement (A × B)) : Tensor G.toBundle G.toBundle G.toBundle :=
  G.tensor.map (G.perm (mover (Placement.apart_std A B zero_ne_one).prod P))

namespace Point

def filt (x : Point G Ω) : RealFiltration G.Sub := Subtype.val x

def mk (x : RealFiltration G.Sub) (h : IsPoint (std Ω 0) x) : Point G Ω := ⟨x, h⟩

variable (x y : Point G Ω) (P : Placement Ω)

theorem isPoint : IsPoint (std Ω 0) x.filt := Subtype.property x

@[simp] theorem filt_mk (x : RealFiltration G.Sub) (h : IsPoint (std Ω 0) x) : (mk x h).filt = x := rfl

@[ext] theorem ext {x y : Point G Ω} (h : x.filt = y.filt) : x = y := Subtype.ext h

@[simp] theorem inner_filt : ⟪x.filt, y.filt⟫ = ⟪x, y⟫ := rfl

@[simp] theorem dist_filt : dist x.filt y.filt = dist x y := rfl

@[simp] theorem norm_filt : ‖x.filt‖ = ‖x‖ := rfl

@[simp] theorem filt_zero : (0 : Point G Ω).filt = 0 := rfl

@[simp] theorem filt_smul (a : ℝ≥0) : (a • x).filt = a • x.filt := rfl

@[simp] theorem filt_coneAdd : (x ∔ y).filt = x.filt ∔ y.filt := rfl

@[simp] theorem mean_filt : x.filt.mean = 0 := x.isPoint.mean_eq

theorem isConeEmbedding_filt : IsConeEmbedding (filt (G := G) (Ω := Ω)) := ⟨inner_filt⟩

def read : RealFiltration G.Sub := mover (std Ω 0) P • x.filt

theorem isPoint_read : IsPoint P (x.read P) := by
  have := x.isPoint.perm (mover (std Ω 0) P)
  rwa [Placement.mover_smul] at this

theorem smul_read (g : LocalPerm) : g • x.read P = x.read (g • P) := by
  rw [read, ← mul_smul]
  exact x.isPoint.smul_eq (by simp [mul_smul])

theorem read_std : x.read (std Ω 0) = x.filt := x.isPoint.fixed _ (by simp)

@[simp] theorem inner_read : ⟪x.read P, y.read P⟫ = ⟪x, y⟫ := inner_group_smul _ x.filt y.filt

theorem isConeEmbedding_read : IsConeEmbedding fun x : Point G Ω => x.read P := ⟨(inner_read · · P)⟩

@[simp] theorem zero_read : (0 : Point G Ω).read P = 0 := (isConeEmbedding_read P).map_zero

theorem ext_read {x y : Point G Ω} (h : ∀ P, x.read P = y.read P) : x = y :=
  ext (by rw [← read_std, h, read_std])

theorem read_eq (u : Placement Ω → RealFiltration G.Sub) (h : x.filt = u (std Ω 0))
    (equivariant : ∀ (g : LocalPerm) P, g • u P = u (g • P)) : x.read P = u P := by
  rw [read, h, equivariant, Placement.mover_smul]

theorem _root_.FontaineMazurTheory.Registers.IsPoint.exists_read_eq {P : Placement Ω} {u : RealFiltration G.Sub}
    (h : IsPoint P u) : ∃ x : Point G Ω, x.read P = u := by
  refine ⟨mk (mover P (std Ω 0) • u) (by simpa using h.perm (mover P (std Ω 0))), ?_⟩
  rw [read, filt_mk, ← mul_smul]
  exact h.fixed _ (by simp [mul_smul])

theorem rename_read (f : ℕ ↪ ℕ) (l : ℕ) : (G.rename f).filt (x.read (std Ω l)) = x.read (std Ω (f l)) :=
  (x.isPoint_read _).onSites.rename_eq <| (Placement.eventually_smul_std Ω f l).mono fun k hk => by
    rw [smul_read, hk]

theorem rename_filt (f : ℕ ↪ ℕ) : (G.rename f).filt x.filt = x.read (std Ω (f 0)) := by
  rw [← read_std, rename_read]

theorem read_fst (x : Point G A) (P : Placement (A × B)) : x.read P.fst = (tensorAt G P).inl x.filt := by
  rw [tensorAt, Tensor.map_inl, Ground.inl_eq_rename_even, rename_filt, Ground.perm_filt, smul_read]
  conv_lhs => rw [← Placement.mover_smul (Placement.apart_std A B zero_ne_one).prod P,
    ← Placement.smul_fst, Placement.Apart.prod_fst]
  rfl

theorem read_snd (x : Point G B) (P : Placement (A × B)) : x.read P.snd = (tensorAt G P).inr x.filt := by
  rw [tensorAt, Tensor.map_inr, Ground.inr_eq_rename_odd, rename_filt, Ground.perm_filt, smul_read]
  conv_lhs => rw [← Placement.mover_smul (Placement.apart_std A B zero_ne_one).prod P,
    ← Placement.smul_snd, Placement.Apart.prod_snd]
  rfl

theorem inner_read_fst_snd (x : Point G A) (y : Point G B) (P : Placement (A × B)) :
    ⟪x.read P.fst, y.read P.snd⟫ = 0 := by simp [read_fst, read_snd]

variable (G Ω) in
def block (c : ℝ) : Point G Ω := mk _ (isPoint_block _ c)

theorem block_read (c : ℝ) : (block G Ω c).read P = F (P.block c) :=
  read_eq _ P (fun P => F (P.block c)) rfl fun g P => by rw [smul_point, Placement.block_smul]

theorem splits : Splits (block G Ω 1) (block G Ω (-1)) x := x.isPoint.splits

def relabel (e : A ≃ B) (x : Point G A) : Point G B := mk _ (x.isPoint_read ((std B 0).map e.symm)).of_map

theorem relabel_read (e : A ≃ B) (x : Point G A) (P : Placement B) :
    (relabel e x).read P = x.read (P.map e.symm) :=
  read_eq _ P (fun P => x.read (P.map e.symm)) rfl fun g _ => smul_read _ _ g

theorem filt_relabel (e : A ≃ B) (x : Point G A) :
    (relabel e x).filt = (G.perm (mover (std A 0) ((std B 0).map e.symm))).filt x.filt := rfl

theorem filt_relabel_perm (σ : Equiv.Perm Ω) : (relabel σ x).filt = (std Ω 0).perm σ • x.filt := by
  rw [← x.read_std, smul_read, Placement.perm_smul]; rfl

theorem isPoint_sum (x : Point G A) (y : Point G B) (P : Placement (A × B)) :
    IsPoint P (x.read P.fst ∔ y.read P.snd) where
  onSites := Ground.isSubcone_onSites.3 _ (x.isPoint_read _).1 _ (y.isPoint_read _).1
  fixed g hg := by rw [group_smul_coneAdd, smul_read, smul_read, Placement.smul_fst, Placement.smul_snd, hg]
  mean_eq := isSubcone_mean_eq_zero.3 _ (x.isPoint_read _).3 _ (y.isPoint_read _).3
  splits := by
    have key (c) : ⟪x.read P.fst ∔ y.read P.snd, F (P.block c)⟫ = ⟪x, block G A c⟫ + ⟪y, block G B c⟫ := by
      rw [point_block_prod]
      simp only [← block_read, read_fst, read_snd]
      exact ((tensorAt G P).inner_sum_sum ..).trans (by simp)
    have hx := x.splits
    have hy := y.splits
    simp only [Splits, key] at hx hy ⊢
    linarith

def sum (x : Point G A) (y : Point G B) : Point G (A × B) := mk _ (isPoint_sum x y _)

theorem sum_read (x : Point G A) (y : Point G B) (P : Placement (A × B)) :
    (sum x y).read P = x.read P.fst ∔ y.read P.snd :=
  read_eq _ P (fun P => x.read P.fst ∔ y.read P.snd) rfl fun g P => by
    rw [group_smul_coneAdd, smul_read, smul_read]; rfl

theorem filt_sum (x : Point G A) (y : Point G B) :
    (sum x y).filt = (tensorAt G (std (A × B) 0)).sum x.filt y.filt := by
  rw [sum, filt_mk, read_fst, read_snd]; rfl

instance isCentered_filt : IsCentered x.filt := by
  refine ⟨x.isPoint.1, x.mean_filt, subset_closure ?_⟩
  let n : Site := (Placement.alphabet Ω, 0)
  have key (c) (I : Finset Site) (h : n ∉ I) : ⟪x, block G Ω c⟫ ≤ ⟪x.filt, F (.block c (insert n I))⟫ := by
    induction I using Finset.induction with
    | empty => rw [← inner_filt, block, filt_mk, Placement.block_std]; rfl
    | insert m I hm ih =>
      have ne : n ≠ m := by grind
      have apart : (std Ω 0).Apart (.site m) := fun _ => Placement.apart_site ne _
      have zero := inner_read_fst_snd x (block G _ c) apart.prod
      rw [apart.prod_fst, apart.prod_snd, read_std, block_read, Placement.block_site] at zero
      rw [Finset.insert_comm, point_block_insert (by grind)]
      grw [← inner_add_inner_le, zero, ← ih (by grind), zero_add]
  refine (eventually_ge_atTop {n}).mono fun I hI => splits_of_nonneg (isOpposite_block I) ?_
  rw [← Finset.insert_erase (hI (Finset.mem_singleton_self n))]
  grw [← key _ _ (by simp), ← key _ _ (by simp)]
  exact x.splits.ge

instance : IsCentered (x.read P) := inferInstanceAs (IsCentered (_ • x.filt))

variable {α : Type}

variable (G) in
protected def info (Z : Ω → α) : Point G Ω :=
  mk (info _ (Z ∘ (std Ω 0).get)) <| .of_dependsOnVar <|
    (dependsOnVar_info ((std Ω 0).uniform.isLocal.comp Z)).mono fun _ _ h => congrArg Z h

theorem info_read (Z : Ω → α) : (Point.info G Z).read P = info _ (Z ∘ P.get) :=
  read_eq _ P (fun P => info _ (Z ∘ P.get)) rfl fun g P => smul_info g (P.uniform.isLocal.comp Z)

theorem info_id : Point.info G (id : Ω → Ω) = block G Ω 1 := ext (info_get _)

theorem relabel_info (e : A ≃ B) (Z : A → α) : relabel e (Point.info G Z) = Point.info G (Z ∘ e.symm) :=
  ext_read fun P => by rw [relabel_read, info_read, info_read]; rfl

theorem sum_info_zero (Z : A → α) : sum (Point.info G Z) (0 : Point G B) = Point.info G (Z ∘ Prod.fst) :=
  ext_read fun P => by rw [sum_read, zero_read, coneAdd_zero, info_read, info_read]; rfl

theorem sum_info {β : Type} (Z : A → α) (Z' : B → β) :
    sum (Point.info G Z) (Point.info G Z') = Point.info G (Prod.map Z Z') := ext_read fun P => by
  simp only [sum_read, info_read]
  exact (info_pair ((Uniform.independent (E := P.fst.get) (E' := P.snd.get) P.uniform).comp Z Z')).symm

theorem norm_info_sq [Fintype Ω] (Z : Ω → α) : ‖Point.info G Z‖ ^ 2 = Finset.univ.entropy Z :=
  (ModP.norm_info_sq (X := RealFiltration G.Sub) ((std Ω 0).uniform.isLocal.comp Z)).trans
    ((std Ω 0).uniform.entropy_comp Z)

theorem norm_sq_le_inner_info {β : Type} {Z : Ω → α} {Z' : Ω → β} (h : Z'.FactorsThrough Z) :
    ‖Point.info G Z'‖ ^ 2 ≤ ⟪Point.info G Z, Point.info G Z'⟫ :=
  ModP.norm_sq_le_inner_info (X := RealFiltration G.Sub) (Z' := Z' ∘ (std Ω 0).get)
    ((std Ω 0).uniform.isLocal.comp Z) fun _ _ e => h e

theorem dist_info_le [Fintype Ω] {β γ : Type} {Z : Ω → α} {Z' : Ω → β} (c : Ω → γ)
    (h : ∀ a b, c a = c b → (Z a = Z b ↔ Z' a = Z' b)) :
    dist (Point.info G Z) (Point.info G Z') ≤ 2 * √(Finset.univ.entropy c) := by
  have u := (std Ω 0).uniform
  refine (dist_info_le_of_factorsThrough (X := RealFiltration G.Sub) (u.isLocal.comp Z) (u.isLocal.comp Z')
    (u.isLocal.comp c) (fun _ _ e => (h _ _ (Prod.mk.inj e).1).2 (Prod.mk.inj e).2)
    fun _ _ e => (h _ _ (Prod.mk.inj e).1).1 (Prod.mk.inj e).2).trans_eq ?_
  rw [u.entropy_comp]; rfl

end Point

end FontaineMazurTheory.Registers
