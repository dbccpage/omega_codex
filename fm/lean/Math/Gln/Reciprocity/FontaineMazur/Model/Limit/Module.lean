import Gln.Reciprocity.FontaineMazur.Model.Injections
import Gln.Reciprocity.FontaineMazur.Model.Ultraproduct
import Gln.Reciprocity.FontaineMazur.Model.Tower.Defs
import Gln.Reciprocity.FontaineMazur.Ground.Defs

noncomputable section

open Filter Topology Discrete Discrete.PartitionProfile ValuedModule RankModule MetricLattice FontaineMazurTheory.Release
open Products (cross cols rows meet)

namespace FontaineMazurTheory.Model.Tower

variable (T : Tower) {ι κ : Type} [Fintype ι] [Fintype κ]

abbrev Family (ι : Type) [Fintype ι] := ∀ k, (T.model k).M.Sub ι

def W : RankModule ℚ := ultraproduct fun k => (T.model k).M

def lim (A : T.Family ι) : T.W.Sub ι := ulim (fun k => (T.model k).M) A

def move : T.W.Action (ℕ → LocalPerm) := ultralimitAction fun k => (T.model k).action.comp Symmetry.ofLocalPerm

def perm : T.W.Action LocalPerm := T.move.comp (Pi.constMonoidHom ℕ _)

def rename (f : ℕ ↪ ℕ) : T.W.Hom T.W := ultralimitHom₃ fun k => Model.rename (T.model k).toGaussianModel f

variable (A A' : T.Family ι) (t : Matrix κ ι ℚ) (B : T.Family κ) (f f' : ℕ ↪ ℕ)

theorem lim_surjective : Function.Surjective (T.lim (ι := ι)) := ultralimit_surjective₂

theorem exists_definable (S : T.W.Sub ι) :
    ∃ A : T.Family ι, (∀ k, A k ∈ (T.model k).definableSubspaces ι) ∧ T.lim A = S :=
  exists_ultralimit_eq_of_dense (fun k => (T.model k).isGenerated.dense ι) S

@[simp] theorem lim_bot : T.lim (ι := ι) (fun _ => ⊥) = ⊥ := ultralimit_bot

@[simp] theorem lim_top : T.lim (ι := ι) (fun _ => ⊤) = ⊤ := ultralimit_top

theorem lim_sup : T.lim (fun k => A k ⊔ A' k) = T.lim A ⊔ T.lim A' := ultralimit_sup A A'

theorem lim_inf : T.lim (fun k => A k ⊓ A' k) = T.lim A ⊓ T.lim A' := ultralimit_inf A A'

theorem lim_mapSup :
    T.lim (fun k => (A k).mapSup (t.map (Rat.castHom _)) (B k)) = (T.lim A).mapSup t (T.lim B) :=
  ultralimit_mapSup A t B

theorem lim_infComap :
    T.lim (fun k => (A k).infComap (t.map (Rat.castHom _)) (B k)) = (T.lim A).infComap t (T.lim B) :=
  ultralimit_infComap A t B

theorem lim_pi {μ : κ → Type} [∀ j, Fintype (μ j)] (e : (Σ j, μ j) ≃ ι) (A : ∀ j, T.Family (μ j)) :
    T.lim (fun k => Sub.pi e (A · k)) = Sub.pi e fun j => T.lim (A j) := ultralimit_pi e A

theorem tendsto_dim : Tendsto (fun k => dim (A k)) (hyperfilter ℕ) (𝓝 (dim (T.lim A))) := tendsto_dim_ultralimit A

theorem tendsto_dist :
    Tendsto (fun k => dist (A k) (A' k)) (hyperfilter ℕ) (𝓝 (dist (T.lim A) (T.lim A'))) :=
  tendsto_dist_ultralimit A A'

variable {A A'} in
theorem lim_eq_of_dist_le (h : ∀ ε > 0, ∀ᶠ k in hyperfilter ℕ, dist (A k) (A' k) ≤ ε) :
    T.lim A = T.lim A' := ultralimit_eq_of_dist_le h

variable {A A'} in
theorem lim_congr (h : ∀ᶠ k in hyperfilter ℕ, A k = A' k) : T.lim A = T.lim A' := ultralimit_congr₃ h

theorem move_lim (g : ℕ → LocalPerm) : (T.move g).app (T.lim A) = T.lim fun k => g k • A k :=
  ultralimitAction_app _ g A

theorem perm_lim (g : LocalPerm) : (T.perm g).app (T.lim A) = T.lim fun k => g • A k := T.move_lim A _

theorem rename_lim :
    (T.rename f).app (T.lim A) = T.lim fun k => (Model.rename (T.model k).toGaussianModel f).app (A k) :=
  ultralimitHom₃_app _ A

attribute [irreducible] W lim move rename

instance : Small.{0} (T.W.Sub ι) := small_of_surjective T.lim_surjective

theorem lim_shifted (U : ι → T.Family Unit) (S : T.Family Unit) :
    T.lim (fun k => shifted (U · k) (S k)) = shifted (fun i => T.lim (U i)) (T.lim S) := by
  rw [shifted, Sub.box, ← lim_pi, ← lim_mapSup]
  congr; funext k; unfold shifted; congr; ext; simp

theorem lim_cross : T.lim (fun k => cross (A k) (B k)) = cross (T.lim A) (T.lim B) :=
  (T.lim_inf _ _).trans <| congrArg₂ _ (T.lim_pi _ fun _ => A) (T.lim_pi _ fun _ => B)

@[simp] theorem rename_refl : T.rename (.refl ℕ) = 1 :=
  Hom.ext fun _ _ => T.lim_surjective.forall.2 fun A => by simp [rename_lim]

theorem rename_trans : T.rename (f.trans f') = T.rename f' * T.rename f :=
  Hom.ext fun _ _ => T.lim_surjective.forall.2 fun A => by simp [rename_lim, Model.rename_trans]

theorem rename_mul_perm (g : LocalPerm) : T.rename f * T.perm g = T.perm (pushPerm f g) * T.rename f :=
  Hom.ext fun _ _ => T.lim_surjective.forall.2 fun A => by simp [rename_lim, perm_lim, rename_smul]

variable {f f'} in
theorem perm_mul_rename (h : ∀ m n, f m ≠ f' n) (g : LocalPerm) :
    T.perm (pushPerm f g) * T.rename f' = T.rename f' :=
  Hom.ext fun _ _ => T.lim_surjective.forall.2 fun A => by
    simp [rename_lim, perm_lim, pushPerm_smul_rename _ h]

theorem exists_rename_eq_move (S : T.W.Sub ι) : ∃ g, (T.rename f).app S = (T.move g).app S := by
  obtain ⟨A, mem, rfl⟩ := T.exists_definable S
  choose g hg using fun k => (eventually_rename_eq f (mem k)).exists
  exact ⟨g, by simp [rename_lim, move_lim, hg]⟩

def mul (S : T.W.Sub ι) (U : T.W.Sub κ) : T.W.Sub (ι × κ) :=
  cross ((T.rename IndexRelabelling.even).app S) ((T.rename IndexRelabelling.odd).app U)

theorem mul_lim : T.mul (T.lim A) (T.lim B) = T.lim fun k => meet (T.model k).action (A k) (B k) := by
  have even : IndexRelabelling.even = indexCopy 0 := rfl
  have odd : IndexRelabelling.odd = indexCopy 1 := rfl
  simp only [mul, meet, lim_cross, rename_lim, even, odd, rename_indexCopy]

theorem dim_mul (S : T.W.Sub ι) (U : T.W.Sub κ) : dim (T.mul S U) = dim S * dim U := by
  obtain ⟨A, rfl⟩ := T.lim_surjective S
  obtain ⟨B, rfl⟩ := T.lim_surjective U
  rw [mul_lim]
  exact tendsto_nhds_unique ((T.tendsto_dim _).congr fun k => (T.isGood k).dims _ _)
    ((T.tendsto_dim A).mul (T.tendsto_dim B))

end FontaineMazurTheory.Model.Tower
