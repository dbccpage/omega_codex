import Gln.GaussianModel.SteinbergForms.Lifting.Basic.MatrixRanks
import Gln.GaussianModel.SteinbergForms.Lifting.Koszul.CentralCoordinates
import Gln.GaussianModel.Ramanujan.LengthCategory.Ultraproduct

universe u v

noncomputable section

namespace SteinbergForms.Lifting
open CategoryTheory Limits RamanujanBound Finset Degrees Filter Topology

section
variable {C : Type*} [Category* C] [Abelian C] {α : Type} [Fintype α]

def copiesAdj : copies C α ⊣ copies C α := .mkOfHomEquiv {
  homEquiv _ _ := ⟨fun f => biproduct.lift (biproduct.ι (fun _ => _) · ≫ f), fun f => biproduct.desc (f ≫ biproduct.π _ ·), fun _ => by ext; simp, fun _ => by ext; simp⟩
  homEquiv_naturality_left_symm _ _ := biproduct.hom_ext' _ _ (by simp)
  homEquiv_naturality_right _ _ := biproduct.hom_ext _ _ (by simp) }

instance : PreservesFiniteLimits (copies C α) := have := (copiesAdj (C := C) (α := α)).isRightAdjoint; inferInstance

instance : PreservesFiniteColimits (copies C α) := have := (copiesAdj (C := C) (α := α)).isLeftAdjoint; inferInstance

namespace Nets
variable {κ : Type} [Fintype κ] [DecidableEq κ] {n : ℕ} {A : Nets κ n} (W : ℕ) {M N P : A.Mod C} {a : κ → ℕ}

abbrev Inside (a : κ → ℕ) := {_u : Unit // a ∈ window κ W}

@[simp] theorem card_inside : Fintype.card (Inside W a) = if a ∈ window κ W then 1 else 0 := by rw [Fintype.card_subtype]; split_ifs with h <;> simp [h]

@[reducible] def trunc : A.Mod C ⥤ A.Mod C where
  obj N := {
    obj a := ⨁ fun _ : Inside W a => N.obj a
    act a b s := kron (.of fun _ _ => 1) (N.act a b s)
    act_one _ := by ext i j; simp [kron, Subsingleton.elim i j]
    act_add p q := by rw [N.act_add p q, kron_add]
    act_mul {a b c s t} p q := by
      rw [kron_comp, N.act_mul p q]
      obtain z | ⟨d, e, -⟩ := Forms.hom_cases p; · simp [z]
      congr 1; ext _ k
      simp [Matrix.mul_apply, show b ∈ window κ W from mem_window.2 fun l => (Nat.le.intro (congrFun e l)).trans (mem_window.1 k.2 l)] }
  map u := ⟨fun a => biproduct.map fun _ => u.app a, fun h => by simp only [kron_copies, copies_kron, u.comm h]⟩

abbrev toTrunc (N : A.Mod C) : N ⟶ (trunc W).obj N := ⟨fun _ => biproduct.lift fun _ => 𝟙 _, fun {a b s} p => biproduct.hom_ext _ _ fun k => by
  obtain z | ⟨d, e, -⟩ := Forms.hom_cases p; · simp [z]
  simp [kron, biproduct.lift_desc, show a ∈ window κ W from mem_window.2 fun l => (Nat.le.intro (congrFun e l)).trans (mem_window.1 k.2 l)]⟩

theorem len_trunc [SemiLength C] (N : A.Mod C) (a) : len (((trunc W).obj N).obj a) = if a ∈ window κ W then len (N.obj a) else 0 := by
  split_ifs with h <;> simp [h]

theorem isShort_trunc {u : M ⟶ N} {v : N ⟶ P} (h : ∀ a ∈ window κ W, ∃ z, (ShortComplex.mk (u.app a) (v.app a) z).ShortExact) :
    Mod.IsShort ((trunc W).map u) ((trunc W).map v) := fun a => by
  by_cases m : a ∈ window κ W; · exact ⟨_, (h a m).2.map_of_exact (copies C (Inside W a))⟩
  have z (X : C) : IsZero (⨁ fun _ : Inside W a => X) := (IsZero.iff_id_eq_zero _).2 (biproduct.hom_ext _ _ fun k => (m k.2).elim)
  exact ⟨(z _).eq_of_src .., .mk' (ShortComplex.exact_of_isZero_X₂ _ (z _)) ((z _).mono _) ((z _).epi _)⟩

variable {W} in
theorem isIso_toTrunc (N : A.Mod C) (h : a ∈ window κ W) : IsIso ((toTrunc W N).app a) :=
  ⟨biproduct.π (fun _ : Inside W a => N.obj a) ⟨(), h⟩, by simp, biproduct.hom_ext _ _ fun ⟨(), _⟩ => by simp⟩

def truncIso {D : Type*} [Category* D] [Abelian D] (F : C ⥤ D) [F.Additive] (N : A.Mod C) : ((trunc W).obj N).map F ≅ (trunc W).obj (N.map F) :=
  Mod.isoMk (fun a => F.mapBiproduct fun _ : Inside W a => N.obj a) fun {a b s} _ =>
    show _ ≫ biproduct.lift (fun i : Inside W b => F.map (biproduct.π (fun _ => N.obj b) i)) =
      biproduct.lift (fun i : Inside W a => F.map (biproduct.π (fun _ => N.obj a) i)) ≫ kron _ _ by
      ext; simp only [Category.assoc, biproduct.lift_π, ← F.map_comp, kron, biproduct.matrix_π, biproduct.lift_desc]; simp [biproduct.desc_eq]

theorem defect_trunc [SemiLength C] (N : A.Mod C) : A.defect W ((trunc (W + n)).obj N) = A.defect W N :=
  sum_congr rfl fun a m => sum_congr rfl fun k _ => .symm <| eq_of_abs_sub_nonpos <| (Mod.abs_homology_sub_le (A.isChain a k) (toTrunc _ N)).trans_eq <|
    sum_eq_zero fun I _ => @isoError_of_isIso _ _ _ _ _ _ _ <| isIso_toTrunc N <| mem_window.2 fun l =>
      add_le_add (mem_window.1 m l) (by by_cases h : l = k <;> simp [h, card_finset_fin_le])

end Nets
end

variable {Λ : Type} {𝒰 : Ultrafilter Λ} {C : Λ → Type u} [∀ i, Category.{v} (C i)] [∀ i, Abelian (C i)] [∀ i, SemiLength (C i)]

namespace Degrees.Mod
variable {B J : Type} [Ring B] [Algebra ℚ B] {A : Degrees B J}

abbrev family (N : ∀ i, A.Mod (C i)) (h : ∀ a, isBdd 𝒰 C fun i => (N i).obj a) : A.Mod (BddFamily 𝒰 C) where
  obj a := ⟨_, h a⟩
  act a b s := BddFamily.homMk fun i => (N i).act a b s
  act_one _ := BddFamily.hom_ext fun i => (N i).act_one _
  act_add p q := BddFamily.hom_ext fun i => (N i).act_add p q
  act_mul p q := BddFamily.hom_ext fun i => (N i).act_mul p q

variable {M P : A.Mod (BddFamily 𝒰 C)} (N : A.Mod (BddFamily 𝒰 C))

abbrev term (i : Λ) : A.Mod (C i) := N.map (BddFamily.eval 𝒰 C i)

theorem tendsto_ranks (m) : Tendsto (fun i => (N.term i).ranks m) 𝒰 (𝓝 (N.ranks m)) :=
  (BddFamily.tendsto_rank _).congr fun i => (rank_matrix_map (BddFamily.eval 𝒰 C i) _).symm

theorem tendsto_homology {n} (a) (x : Fin n → B) : Tendsto (fun i => (N.term i).homology a x) 𝒰 (𝓝 (N.homology a x)) :=
  (tendsto_finsetSum _ fun _ _ => BddFamily.tendsto_len (N.obj _)).sub
    (((BddFamily.tendsto_rank _).congr fun i => (N.rank_koszul_map (BddFamily.eval 𝒰 C i) a x).symm).const_mul 2)

variable {N}

abbrev familyHom (u : ∀ i, M.term i ⟶ N.term i) : M ⟶ N := ⟨fun a => BddFamily.homMk fun i => (u i).app a, fun h => BddFamily.hom_ext fun i => (u i).comm h⟩

theorem ext_of_term (h : ∀ i, (M.term i).Ext (N.term i) (P.term i)) : M.Ext N P := by
  choose u v h using h
  refine ⟨familyHom u, familyHom v, fun a => ⟨BddFamily.hom_ext fun i => (h i a).1, .mk' ((BddFamily.exact_iff _).2 fun i => (h i a).2.exact) ?_ ?_⟩⟩
  · exact ⟨fun _ _ e => BddFamily.hom_ext fun i => (h i a).2.mono_f.1 _ _ congr(($e).hom i)⟩
  · exact ⟨fun _ _ e => BddFamily.hom_ext fun i => (h i a).2.epi_g.1 _ _ congr(($e).hom i)⟩

end Degrees.Mod

namespace Nets
variable {κ : Type} [Fintype κ] [DecidableEq κ] {n : ℕ} (A : Nets κ n) (W : ℕ) (N : A.Mod (BddFamily 𝒰 C))

theorem tendsto_size : Tendsto (fun i => A.size W (N.term i)) 𝒰 (𝓝 (A.size W N)) := tendsto_finsetSum _ fun a _ => BddFamily.tendsto_len (N.obj a)

theorem tendsto_defect : Tendsto (fun i => A.defect W (N.term i)) 𝒰 (𝓝 (A.defect W N)) :=
  tendsto_finsetSum _ fun _ _ => tendsto_finsetSum _ fun _ _ => N.tendsto_homology _ _

end SteinbergForms.Lifting.Nets
