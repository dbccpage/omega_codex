import Gln.GaussianModel.Ramanujan.Module.Symmetric.GraphFiltration
import Gln.GaussianModel.Ramanujan.Module.Large.Defs
import Gln.GaussianModel.Ramanujan.Sheaf.Elements

noncomputable section
namespace RamanujanBound.Symmetric
open CategoryTheory Axes

abbrev LinesMod (r : ℕ) (R : Type) [Ring R] := GrMod (linesDeg r) (ModuleCat.{0} R)

variable {r : ℕ} {R : Type} [Ring R] (B : LinesMod r R) {B' B'' : LinesMod r R} {a b c : Fin r → ℤ} {t : Poly r}

def tot : (linesVar r).Mod := GrMod.mod (X := linesVar r) B (𝟭 _)

unseal GrMod.mod GrMod.of GrMod.part

instance : Module R (tot B) := inferInstanceAs (Module R (DirectSum _ fun a => B.obj a))

def incl (a) : B.obj a →ₗ[R] tot B := DirectSum.lof R _ (fun a => B.obj a) a

def partOf (a) : tot B →ₗ[R] B.obj a := DirectSum.component R _ (fun a => B.obj a) a

theorem incl_partOf (m) : incl B a (partOf B a m) = (tot B).proj a m := GrMod.of_part (X := linesVar r) B (𝟭 _) m

theorem partOf_incl (m) : partOf B a (incl B a m) = m := GrMod.part_of (X := linesVar r) B (𝟭 _) m

theorem incl_injective (a) : Function.Injective (incl B a) := Function.LeftInverse.injective (partOf_incl B)

theorem incl_mem (m) : incl B a m ∈ (tot B).deg a := ⟨m, rfl⟩

theorem incl_act (h : t ∈ linesDeg r c) (e : c + a = b) (m) : incl B b (B.act a b t m) = t • incl B a m :=
  (GrMod.smul_of (X := linesVar r) B (𝟭 _) h e m).symm

variable {B}

def totMap (f : B ⟶ B') : tot B ⟶ tot B' := GrMod.modMap (X := linesVar r) (𝟭 _) f

theorem totMap_incl (f : B ⟶ B') (m) : (totMap f).hom (incl B a m) = incl B' a (f.app a m) := GrMod.modMap_of (X := linesVar r) (𝟭 _) f m

theorem partOf_totMap (f : B ⟶ B') (m) : partOf B' a ((totMap f).hom m) = f.app a (partOf B a m) := GrMod.part_modMap (X := linesVar r) (𝟭 _) f m

@[elab_as_elim] theorem tot_induction {P : tot B → Prop} (of : ∀ a m, P (incl B a m)) (add : ∀ m n, P m → P n → P (m + n)) (m) : P m :=
  GrMod.mod_induction (X := linesVar r) (E := B) (U := 𝟭 _) (P := P) of add m

attribute [irreducible] tot incl partOf totMap

instance : SMulCommClass (Poly r) R (tot B) := ⟨fun t c m => by
  induction m using tot_induction with
  | add m n p q => simp only [smul_add, p, q]
  | of a m =>
    induction t using DirectSum.Decomposition.inductionOn (linesDeg r) with
    | zero => simp only [zero_smul, smul_zero]
    | add _ _ p q => simp only [add_smul, smul_add, p, q]
    | homogeneous t => simp only [← map_smul, ← incl_act B t.2 rfl]⟩

theorem totMap_smul (f : B ⟶ B') (c : R) (m) : (totMap f).hom (c • m) = c • (totMap f).hom m := by
  induction m using tot_induction with
  | of a m => simp only [← map_smul, totMap_incl]
  | add m n p q => simp only [smul_add, map_add, p, q]

theorem totMap_id (m) : (totMap (𝟙 B)).hom m = m := by induction m using tot_induction <;> simp [totMap_incl, *]

theorem totMap_comp (f : B ⟶ B') (g : B' ⟶ B'') (m) : (totMap (f ≫ g)).hom m = (totMap g).hom ((totMap f).hom m) := by
  induction m using tot_induction <;> simp [totMap_incl, *]

theorem totMap_add (f g : B ⟶ B') (m) : (totMap (f + g)).hom m = (totMap f).hom m + (totMap g).hom m := by
  induction m using tot_induction <;> simp [totMap_incl, add_add_add_comm, *]

theorem bijective_of_inverts (h : t ∈ linesDeg r c) (i : Inverts c t B) : Function.Bijective (algebraMap _ (Module.End (Poly r) (tot B)) t) := by
  have b (a b) (e : c + a = b) := (ConcreteCategory.isIso_iff_bijective _).1 (i a b e)
  refine ⟨(injective_iff_map_eq_zero _).2 fun m (z : t • m = 0) => ((tot B).sum_proj m).symm.trans (Finset.sum_eq_zero fun a _ => ?_), fun m => ?_⟩
  · have e := (tot B).proj_add_smul h a m
    rw [← incl_partOf, (map_eq_zero_iff _ (b a _ rfl).1).1 (show B.act a _ t (partOf B a m) = 0 from incl_injective B _ ?_), map_zero]
    rw [incl_act B h rfl, incl_partOf, map_zero]
    exact e.symm.trans ((congrArg _ z).trans (map_zero _))
  · induction m using tot_induction with
    | add _ _ p q => exact (LinearMap.range _).add_mem p q
    | of a m =>
      obtain ⟨n, rfl⟩ := (b _ a (add_sub_cancel c a)).2 m
      exact ⟨_, (incl_act B h (add_sub_cancel c a) n).symm⟩

theorem charted_cech (K : GradedComplex (linesDeg r) R) (n : ℤ) : Charted r (tot ((((lines r).cech R).obj K).X n)) := by
  obtain ⟨ι, _, N, p, s, e, h⟩ := (lines r).exists_charts K n
  generalize (((lines r).cech R).obj K).X n = B at *
  suffices ∃ f : ∀ k : Fin (r + 1), LocalizedModule.Away (elementary r k) (tot B) →ₗ[Poly r] tot B,
    ∀ m, ∑ k, f k (LocalizedModule.mkLinearMap _ _ m) = (totMap (∑ k, p k ≫ s k)).hom m by simpa only [e, totMap_id, Charted] using this
  induction (Finset.univ : Finset ι) using Finset.cons_induction with
  | empty => exact ⟨0, fun m => by simpa [eq_comm] using totMap_add (0 : B ⟶ B) 0 m⟩
  | cons k S _ ih =>
    obtain ⟨f, hf⟩ := ih
    obtain ⟨i, h⟩ := h k
    have u (x : Submonoid.powers (elementary r i)) : IsUnit (algebraMap (Poly r) (Module.End (Poly r) (tot (N k))) x) := by
      obtain ⟨_, n, rfl⟩ := x
      exact map_pow (algebraMap (Poly r) (Module.End (Poly r) (tot (N k)))) _ n ▸
        ((Module.End.isUnit_iff _).2 (bijective_of_inverts (elementary_mem r i) h)).pow n
    refine ⟨Pi.single i ((totMap (s k)).hom ∘ₗ LocalizedModule.lift _ (totMap (p k)).hom u) + f, fun m => ?_⟩
    simp only [Pi.add_apply, LinearMap.add_apply, Finset.sum_add_distrib, hf, Finset.sum_cons, totMap_add, totMap_comp]
    rw [Fintype.sum_eq_single i fun j n => by rw [Pi.single_eq_of_ne n]; rfl, Pi.single_eq_same]
    exact congrArg (fun x => (totMap (s k)).hom x + _) (LinearMap.congr_fun (LocalizedModule.lift_comp _ (totMap (p k)).hom u) m)

end RamanujanBound.Symmetric
