import Gln.GaussianModel.SteinbergForms.Cycles.Defs
import Gln.GaussianModel.SteinbergForms.Variety.Extension.RescaledLimits

noncomputable section
namespace SteinbergForms
open GaussianFoundations GaussianFoundations.Galois Lin.Sub Maass Filter Topology
variable {Ω Ω' : Lin} [Tensor Ω] [Complete Ω] [Tensor Ω'] [Complete Ω'] {G : DimGroup} {P P' I ι : Type} [MulAction G P] [MulAction G P'] [Fintype ι]
  {S : Variety Ω G P} {S' : Variety Ω' G P'} {F : S.Ground} {F' : S'.Ground} {τ : Scaling G}

@[simps] def Sheaf.map (Y : Sheaf Ω G P ι) (f : F.Hom F' τ) (m : ∀ i, Y.frame i ∈ F.frames) : Sheaf Ω' G P' ι where
  frame i := f.frame (Y.frame i)
  disjoint i j n := by simpa only [f.sites_eq (m _)] using Y.disjoint n
  cell i := τ.app (Y.cell i)
  rel := f.emb Y.rel

variable {E : I → Lin} [∀ i, Tensor (E i)] [∀ i, Complete (E i)] {Z : I → Type} [∀ i, MulAction G (Z i)] {𝒰 : Ultrafilter I}
  {V : ∀ i, Variety (E i) G (Z i)} {V' : Variety (FieldUltraproduct 𝒰 E) G (∀ i, Z i)}

structure Sheaf.IsLim (Y : ∀ i, Sheaf (E i) G (Z i) ι) (Y' : Sheaf (FieldUltraproduct 𝒰 E) G (∀ i, Z i) ι) : Prop where
  frame (a) : Frame.IsLim 1 (fun i => (Y i).frame a) (Y'.frame a)
  cell (i) : (Y i).cell = Y'.cell
  hasLim : HasLim fun i => (Y i).rel
  rel : Y'.rel = ulim 𝒰 fun i => (Y i).rel

structure Variety.Ground.IsLim (F : ∀ i, (V i).Ground) (F' : V'.Ground) : Prop where
  bound_eq (i) : (V i).bound = V'.bound
  nhd_eq (i) : (V i).nhd = V'.nhd
  const : F'.const = SubField.uprod 𝒰 fun i => (F i).const
  frames {U} : U ∈ F'.frames → ∃ T : ∀ i, _, (∀ i, T i ∈ (F i).frames) ∧ Frame.IsLim 1 T U
  D_eq {T T' : ∀ i, Frame (E i) G (Z i)} {U U' ψ} : (∀ i, T i ∈ (F i).frames) → (∀ i, T' i ∈ (F i).frames) → Frame.IsLim 1 T U → Frame.IsLim 1 T' U' →
    Disjoint U.sites U'.sites → V'.Fits U ψ → V'.Fits U' ψ → U.D U' ψ = ulim 𝒰 fun i => (T i).D (T' i) ψ

def Variety.Ground.AlwaysObeys {κ : Type} [Fintype κ] (F : S.Ground) (e : G → ℝ) (c : (κ ⊕ κ ≃ ι) → ℝ) : Prop :=
  ∀ (𝒱 : Ultrafilter ℕ) (S' : Variety (FieldUltrapower 𝒱 Ω) G (ℕ → P)) (F' : S'.Ground), S'.Like S → Ground.IsLim (fun _ => F) F' → F'.Obeys e c

end SteinbergForms
