import Gln.GaussianModel.SteinbergForms.Lifting.Basic.RankRealisation
import Gln.GaussianModel.SteinbergForms.Lifting.Koszul.HomologyLength
import Mathlib.CategoryTheory.Abelian.DiagramLemmas.KernelCokernelComp

noncomputable section

namespace SteinbergForms.Lifting.Degrees
open CategoryTheory Limits RamanujanBound Finset
open scoped RamanujanBound.Freyd

variable {B J : Type} [Ring B] [Algebra ℚ B] {A : Degrees B J} {C D : Type*} [Category* C] [Abelian C] [Category* D] [Abelian D] {c : ℝ}

structure Block (A : Degrees B J) where
  {α β : Type}
  [left : Fintype α]
  [right : Fintype β]
  src : α → J
  tgt : β → J
  entry : α → β → B
  mem (i j) : entry i j ∈ A.hom (src i) (tgt j)

attribute [instance] Block.left Block.right

def Block.single {a b s} (m : s ∈ A.hom a b) : A.Block := ⟨fun _ : Unit => a, fun _ : Unit => b, fun _ _ => s, fun _ _ => m⟩

def IsChain.block {n a} {x : Fin n → B} (k : A.IsChain a x) : A.Block :=
  ⟨fun I => a #I, fun K => a #K, fun (I K : Finset (Fin n)) => ∑ i : K, if K.erase i = I then (-1 : ℤ) ^ #(K.filter (· < i.1)) • x i else 0,
    fun _ _ => sum_mem fun i _ => by split_ifs with e; exacts [zsmul_mem (e ▸ k.erase i.2) _, zero_mem _]⟩

structure Numbered (A : Degrees B J) where
  {k l : ℕ}
  src : Fin k → J
  tgt : Fin l → J
  entry : Fin k → Fin l → B
  mem (i j) : entry i j ∈ A.hom (src i) (tgt j)

def Numbered.block (m : A.Numbered) : A.Block := ⟨_, _, _, m.mem⟩

def Block.numbered (m : A.Block) : A.Numbered := ⟨_, _, _, fun i j => m.mem ((Fintype.equivFin _).symm i) ((Fintype.equivFin _).symm j)⟩

namespace Mod

def Ext (M N P : A.Mod C) : Prop := ∃ (u : M ⟶ N) (v : N ⟶ P), IsShort u v

theorem IsShort.ext {M N P : A.Mod C} {u : M ⟶ N} {v : N ⟶ P} (h : IsShort u v) : Ext M N P := ⟨u, v, h⟩

theorem Ext.map {M N P : A.Mod C} (h : Ext M N P) (F : C ⥤ D) [F.Additive] [PreservesFiniteLimits F] [PreservesFiniteColimits F] :
    Ext (M.map F) (N.map F) (P.map F) := let ⟨_, _, h⟩ := h; (h.map F).ext

theorem Ext.congr {M N P M' P' : A.Mod C} (h : Ext M N P) (e : M ≅ M') (f : P ≅ P') : Ext M' N P' := by
  obtain ⟨u, v, h⟩ := h
  exact (isShort_of (S := .mk (e.inv ≫ u) (v ≫ f.hom) (by simp [reassoc_of% h.zero]))
    (ShortComplex.shortExact_of_iso (S₁ := .mk u v h.zero) (ShortComplex.isoMk e (.refl N) f) h.shortExact)).ext

theorem ext_cokernel {M N P : A.Mod C} (u : M ⟶ N) (v : N ⟶ P) [Mono v] : Ext (cokernel u) (cokernel (u ≫ v)) (cokernel v) :=
  have h := kernelCokernelCompSequence_exact u v
  (isShort_of (.mk' (h.exact 3) ((h.exact 2).mono_g ((isZero_kernel_of_mono v).eq_of_src ..))
    (show Epi (cokernel.map (u ≫ v) v u (𝟙 _) (by simp)) from inferInstance))).ext

theorem exists_quotients {k} {N P : ℕ → A.Mod C} (e : ∀ j < k, (N j).Ext (N (j + 1)) (P j)) :
    ∃ Q : ℕ → A.Mod C, (N 0).Ext (N k) (Q 0) ∧ IsZero (Q k) ∧ ∀ j < k, (P j).Ext (Q j) (Q (j + 1)) := by
  induction k generalizing N P with
  | zero => exact ⟨fun _ => _, (isShort_cokernel (𝟙 _)).ext, isZero_cokernel_of_epi _, by simp⟩
  | succ k ih =>
    obtain ⟨Q, ⟨v, _, a⟩, z, b⟩ := ih (N := (N <| · + 1)) (P := (P <| · + 1)) fun j l => e _ (by omega)
    obtain ⟨u, _, c⟩ := e 0 k.succ_pos
    have := a.mono; have := c.mono
    refine ⟨fun | 0 => cokernel (u ≫ v) | j + 1 => Q j, (isShort_cokernel (u ≫ v)).ext, z, ?_⟩
    rintro (_ | j) l
    exacts [(ext_cokernel u v).congr (colimit.isoColimitCocone ⟨_, c.shortExact.gIsCokernel⟩) (colimit.isoColimitCocone ⟨_, a.shortExact.gIsCokernel⟩),
      b j (by omega)]

variable [SemiLength C] [SemiLength D]

def ranks (N : A.Mod C) (m : A.Block) : ℝ := rank (biproduct.matrix fun i j => N.act (m.src i) (m.tgt j) (m.entry i j))

@[simp] theorem ranks_single (N : A.Mod C) {a b s} (m : s ∈ A.hom a b) : N.ranks (.single m) = rank (N.act a b s) :=
  rank_congr (f := biproduct.matrix fun _ _ : Unit => N.act a b s) (sumUnit _) (sumUnit _) (by ext ⟨⟩; simp)

theorem ranks_numbered (N : A.Mod C) (m : A.Block) : N.ranks m.numbered.block = N.ranks m := by
  have {α β α' β' : Type} [Fintype α] [Fintype β] [Fintype α'] [Fintype β'] {X : α → C} {Y : β → C} (f : ∀ i j, X i ⟶ Y j) (p : α' ≃ α) (q : β' ≃ β) :
      rank (biproduct.matrix fun i j => f (p i) (q j)) = rank (biproduct.matrix f) := by
    have : IsIso (biproduct.desc fun i => biproduct.ι X (p i)) := (biproduct.reindex p X).isIso_hom
    have : IsIso (biproduct.lift fun j => biproduct.π Y (q j)) := (biproduct.reindex q Y).isIso_inv
    rw [← rank_comp_mono (biproduct.matrix f) (biproduct.lift fun j => biproduct.π Y (q j)), ← rank_epi_comp (biproduct.desc fun i => biproduct.ι X (p i))]
    congr 1; ext; simp
  exact this (fun i j => N.act (m.src i) (m.tgt j) (m.entry i j)) _ _

theorem ranks_koszul (N : A.Mod C) {n a} {x : Fin n → B} (k : A.IsChain a x) : N.ranks k.block = rank (N.koszul a x) := by
  refine congrArg (fun m : ∀ I K : Finset (Fin n), N.obj (a #I) ⟶ N.obj (a #K) => rank (biproduct.matrix m)) (funext₂ fun I K : Finset (Fin n) => ?_)
  refine (N.act_sum _ fun i : K => ?_).trans (.trans (sum_congr rfl fun i _ => ?_) (sum_coe_sort K _)) <;> split_ifs with e
  exacts [zsmul_mem (e ▸ k.erase i.2) _, zero_mem _, N.act_zsmul _ (e ▸ k.erase i.2), N.act_zero ..]

theorem ranks_of_rank (N : A.Mod C) (F : C ⥤ D) [F.Additive] (h : ∀ {X Y} (f : X ⟶ Y), rank (F.map f) = c * rank f) : (N.map F).ranks = c • N.ranks :=
  funext fun _ => (rank_matrix_map F _).trans (h _)

theorem ranks_map (N : A.Mod C) (F : C ⥤ D) [F.Additive] [F.PreservesMonomorphisms] [F.PreservesEpimorphisms] [Scales F c] :
    (N.map F).ranks = c • N.ranks := N.ranks_of_rank F (rank_map F)

theorem ranks_congr {M N : A.Mod C} (e : M ≅ N) : M.ranks = N.ranks := funext fun m =>
  rank_congr (biproduct.mapIso fun _ => (eval A C _).mapIso e) (biproduct.mapIso fun _ => (eval A C _).mapIso e) (by ext; simp [e.hom.comm (m.mem _ _)])

theorem ranks_sum (N : A.Mod C) (α : Type) [Fintype α] : (⨁ fun _ : α => N).ranks = (Fintype.card α : ℝ) • N.ranks :=
  .trans (ranks_congr (isoMk (fun a => (eval A C a).mapBiproduct fun _ : α => N) fun {a b s} m =>
    show _ ≫ biproduct.lift (fun i : α => (biproduct.π (fun _ => N) i).app b) = biproduct.lift (fun i : α => (biproduct.π (fun _ => N) i).app a) ≫
      biproduct.map (fun _ => N.act a b s) by ext i; simp [Hom.comm _ m])) (N.ranks_map (copies C α))

section
variable {M : A.Mod D} {N : A.Mod C} (h : M.ranks = c • N.ranks)
include h

theorem rank_of_ranks {a b s} (m : s ∈ A.hom a b) : rank (M.act a b s) = c * rank (N.act a b s) := by
  simpa using congrFun h (.single m)

theorem len_of_ranks (a) : len (M.obj a) = c * len (N.obj a) := by simpa using rank_of_ranks h (A.one_mem a)

theorem homology_of_ranks {n a} {x : Fin n → B} (k : A.IsChain a x) : M.homology a x = c * N.homology a x := by
  simp only [homology, ← ranks_koszul _ k, h, len_of_ranks h, ← mul_sum, Pi.smul_apply, smul_eq_mul]; ring

end

theorem act_of_ranks {D : Type*} [Category* D] [Abelian D] [Length D] {M : A.Mod D} {N : A.Mod C} (h : M.ranks = c • N.ranks) {a b s} (m : s ∈ A.hom a b)
    (z : N.act a b s = 0) : M.act a b s = 0 := by simpa [z] using rank_of_ranks h m

theorem exists_copies [LocallySmall.{0} C] {Λ : Type} (N : Λ → A.Mod C) : ∃ (D : LenCat ℚ) (M : Λ → A.Mod D), (∀ i, (M i).ranks = (N i).ranks) ∧
    ∀ i j k, Ext (N i) (N j) (N k) → Ext (M i) (M j) (M k) := by
  let P := InducedCategory C fun p : Λ × J => (N p.1).obj p.2
  have m (a) (q : ℚ) : algebraMap ℚ B q ∈ A.hom a a := by rw [Algebra.algebraMap_eq_smul_one]; exact Submodule.smul_mem _ q (A.one_mem a)
  let φ (Y : P) : ℚ →+* End Y := .mk' ⟨⟨fun q => InducedCategory.homMk ((N Y.1).act Y.2 Y.2 (algebraMap ℚ B q)), InducedCategory.hom_ext (by simp; rfl)⟩,
    fun p q => InducedCategory.hom_ext ((congrArg _ (map_mul ..)).trans ((N Y.1).act_mul (m _ p) (m _ q)))⟩
    fun p q => InducedCategory.hom_ext ((congrArg ((N Y.1).act _ _) ((algebraMap ℚ B).map_add p q)).trans ((N Y.1).act_add (m _ p) (m _ q)))
  let (X Y : P) : Module ℚ (X ⟶ Y) := .compHom _ (φ Y)
  let : Linear ℚ P := ⟨inferInstance, fun X _ _ c f g => map_rat_smul (Preadditive.rightComp X g) c f,
    fun _ _ Z f c g => map_rat_smul (Preadditive.leftComp Z f) c g⟩
  let I : P ⥤ C := inducedFunctor _
  have : LocallySmall.{0} P := locallySmall_of_faithful I
  have := Freyd.essentiallySmall_mat (P := P)
  obtain ⟨D, G, _, h⟩ := exists_copy (Freyd.matLift I)
  let F := Mat_.embedding P ⋙ G
  have k {α β : Type} [Fintype α] [Fintype β] {X : α → P} {Y : β → P} (m : ∀ i j, X i ⟶ Y j) :
      rank (biproduct.matrix fun i j => F.map (m i j)) = rank (biproduct.matrix fun i j => (m i j).hom) := by
    refine (rank_matrix_map G _).trans ((h _).trans ((rank_matrix_map (Freyd.matLift I) _).symm.trans ?_))
    change rank (biproduct.matrix fun i j => biproduct.matrix fun _ _ : PUnit => (m i j).hom) = _
    exact rank_congr (biproduct.mapIso fun _ => sumUnit _) (biproduct.mapIso fun _ => sumUnit _) (by ext _ _ ⟨⟩; simp)
  have r {X Y : P} (f : X ⟶ Y) : rank (F.map f) = rank f.hom := by
    refine (h _).trans (?_ : rank (biproduct.matrix fun _ _ : PUnit => f.hom) = _)
    exact rank_congr (sumUnit _) (sumUnit _) (by ext ⟨⟩; simp)
  let T {i j a b} (f : (N i).obj a ⟶ (N j).obj b) := F.map (X := (i, a)) (Y := (j, b)) (InducedCategory.homMk f)
  have o {i j k a b c} (f : (N i).obj a ⟶ (N j).obj b) (g : _ ⟶ (N k).obj c) : T (f ≫ g) = T f ≫ T g :=
    F.map_comp (X := (i, a)) (Y := (j, b)) (Z := (k, c)) ⟨f⟩ ⟨g⟩
  have r {i j a b} (f : (N i).obj a ⟶ (N j).obj b) : rank (T f) = rank f := r _
  let M (i) : A.Mod D := ⟨fun a => F.obj (i, a), fun a b s => T ((N i).act a b s), fun a => (congrArg T ((N i).act_one a)).trans (F.map_id _),
    fun p q => (congrArg T ((N i).act_add p q)).trans (F.map_add (X := (i, _)) (Y := (i, _)) (f := ⟨_⟩) (g := ⟨_⟩)), fun p q => (congrArg T ((N i).act_mul p q)).trans (o ..)⟩
  have e (i) : (M i).ranks = (N i).ranks := funext fun _ => k _
  have l (i a) : len ((M i).obj a) = _ := (len_of_ranks ((e i).trans (one_smul ℝ _).symm) a).trans (one_mul _)
  let U {i j} (u : N i ⟶ N j) : M i ⟶ M j := ⟨fun a => T (u.app a), fun m => (o ..).symm.trans ((congrArg T (u.comm m)).trans (o ..))⟩
  refine ⟨D, M, e, fun i j k ⟨u, v, s⟩ => ⟨U u, U v, fun a => ⟨(o ..).symm.trans (rank_eq_zero_iff.1 (by rw [r, (s a).1, rank_zero])), ?_⟩⟩⟩
  have := s.mono; have := s.epi
  have p : rank ((U u).app a) = _ := (r _).trans (rank_of_mono _)
  have q : rank ((U v).app a) = _ := (r _).trans (rank_of_epi _)
  exact .mk' ((exact_iff_len _).2 (by simp only [p, q, l, s.len_eq])) ((mono_iff_rank _).2 (p.trans (l ..).symm)) ((epi_iff_rank _).2 (q.trans (l ..).symm))

theorem exists_copy [LocallySmall.{0} C] (N : A.Mod C) : ∃ (D : LenCat ℚ) (M : A.Mod D), M.ranks = N.ranks :=
  let ⟨D, M, h, _⟩ := exists_copies fun _ : Unit => N; ⟨D, M (), h ()⟩

end SteinbergForms.Lifting.Degrees.Mod
