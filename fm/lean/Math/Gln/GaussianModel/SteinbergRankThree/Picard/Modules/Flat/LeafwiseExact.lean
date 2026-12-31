import Gln.GaussianModel.SteinbergRankThree.Picard.Modules.Flat.LeafSequenceProducts
import Gln.GaussianModel.SteinbergRankThree.Picard.Modules.Flat.KoszulComplex

namespace SteinbergRankThree.Picard.Modules

open GaussianFoundations GaussianFoundations.Galois Lin.Sub Maass Hodge Filter Topology Finset

variable {Ω : Lin} [Tensor Ω] [Complete Ω] [IsRich Ω] {G : HaarGroup} {P : Type} [MulAction G P] {S : Surface Ω G P} {v : S.Var} [v.Pointed]
  {𝓕 : Family v.variety} {𝓛 : LeafFamily v} {h : ℕ} (φ : ℕ → Profile G)

@[simps] noncomputable def LeafSequence.graded (B : LeafSequence 𝓕 𝓛) (X : Sheaf v.variety) (d : ∀ n, Disjoint (B.sites n) (X.sites n)) (k : ℕ) : Graded v.variety 𝓛.h where
  term a := X.mul (B.copy φ (k + a))
  op n a := (B.leaf n).op (k + a)
  sites n := X.sites n ∪ B.sites n
  sites_eq _ := rfl
  const n _ c := ((B.leaf n).isLocal _ c).const
  on_op n _ c := On.mono ((B.leaf n).on_op _ c) Set.subset_union_right
  maps {a} c _ :=
    have l (n) := (B.leaf n).isLocal (k + a) c
    have o {n Y} (y : On (X.sites n) Y) := image_le_of_off ((B.leaf n).on_op (k + a) c) y (d n)
    ⟨fun n => (l n).const, fun n => On.mono ((B.leaf n).on_op _ c) Set.subset_union_right, fun n => image_inf_le (o (X.on_source n)) (l n).space,
      fun n => (Lin.Map.image_sup ..).trans_le (sup_le_sup (o (X.on_kernel n)) ((l n).K _)), fun n => image_inf_le (o (X.on_top n)) (l n).space,
      fun n => o (X.on_bot n)⟩
  acts n := ⟨fun c m => ⟨image_le_of_off ((B.leaf n).on_op _ c) (X.on_top n) (d n) (Lin.Map.mem_image.2 ⟨_, m.1, rfl⟩), (B.leaf n).acts.mem c m.2⟩,
    fun c d m => (B.leaf n).acts.comm c d m.2⟩

variable (𝓕 𝓛)

def Stays (κ : ℕ → ℝ) (X : Graded v.variety h) (Y : ℕ → Sys Ω) : Prop :=
  ∀ ⦃J⦄ ⦃B : Fin J → LeafSequence 𝓕 𝓛⦄, Fresh B X.sites → ∀ k, X.spot.Acyclic 𝓕 κ ((leafSequenceProduct φ B k).sys * Y)

def HasExactLeafNets (κ : ℕ → ℝ) (X : Sheaf v.variety) (Y : ℕ → Sys Ω) : Prop :=
  ∀ (B : LeafSequence 𝓕 𝓛) d k, Stays 𝓕 𝓛 φ (κ * (B.copy φ 0).rank) (B.graded φ X d k) Y

structure Undoes (L L' : ℕ → Sys Ω) : Prop where
  left : 𝓕.Mild L
  right : 𝓕.Mild L'
  equivalent {T : ℕ → Frame Ω G P} : (∀ n, T n ∈ v.frames) → (∀ᶠ n in 𝓕.𝒰, (T n).width = 𝓕.unit n) →
    𝓕.Equivalent (L * L') fun n => v.pad (T n) (φ n)

variable {𝓕 φ} {L L' : ℕ → Sys Ω}

theorem Undoes.symm (u : Undoes 𝓕 φ L L') : Undoes 𝓕 φ L' L := ⟨u.right, u.left, mul_comm L L' ▸ u.equivalent⟩

end SteinbergRankThree.Picard.Modules
