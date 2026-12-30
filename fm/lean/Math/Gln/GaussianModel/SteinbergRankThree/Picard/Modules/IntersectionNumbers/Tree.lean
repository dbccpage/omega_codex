import Gln.GaussianModel.SteinbergRankThree.Lamination.Forests.Lattice

namespace SteinbergRankThree.Frames

open GaussianFoundations Maass Finset

variable {Ω : Lin} [Tensor Ω] [Complete Ω] {G : HaarGroup} {P ι : Type} [MulAction G P] (S : Frames Ω G P)

open Classical in
structure IsTree [Fintype ι] (T : Option ι → Frame Ω G P) (up : ι → Option ι) (ψ : ι → Profile G) : Prop where
  mem (v) : T v ∈ S.frames
  disjoint : Pairwise fun u v => Disjoint (T u).sites (T v).sites
  depth : ∃ d : ι → ℕ, ∀ i j, up j = some i → d i < d j
  small (i) : ∃ g h : G, ∀ u ∈ tsupport (ψ i), g * u * h ∈ S.nhd
  wide (v : Option ι) : S.bound * ((v.elim 0 fun i => (ψ i).peak) + ∑ i with up i = v, (ψ i).peak) ≤ (T v).width

def Trees : Prop := ∀ ⦃ι : Type⦄ [Fintype ι] ⦃T up⦄ ⦃ψ : ι → Profile G⦄, S.IsTree T up ψ →
  exc (univ.inf fun v => (T v).space) (univ.sup fun i => (T (up i)).D (T (some i)) (ψ i)) ≤
    (∏ v, (T v).unit) * ((∑ v, (T v).width + S.bound * ∑ i, (ψ i).peak) ^ 2 * ∏ i, (ψ i).area)

def Remainders : Prop := ∀ ⦃T T' ψ⦄, S.Fits T ψ → S.Fits T' ψ → Disjoint T.sites T'.sites → ∀ a ≤ ψ, ∀ b ≤ ψ, T.D T' (a ⊓ b) = T.D T' a ⊔ T.D T' b

theorem Monomials.remainders [n : Nonempty P] {S : Frames Ω G P} (h : S.Monomials) : S.Remainders := fun T T' ψ f f' d a l b k => by
  have := h.edge_inf (T := ![T, T']) (up := ![.inr n.some, .inl 0]) (ψ := ![0, ψ]) (v := 1)
    ⟨by simp [f.mem, f'.mem], by simp [Pairwise, d, d.symm], ⟨Fin.val, by simp⟩, Fin.forall_fin_two.2 ⟨(Divisor.tsupport_subset bot_le).trans f.small, f.small⟩,
      by simp [sum_filter, f.wide, f'.wide]⟩ l k
  have e (φ) : Frame.edge ![T, T'] ![.inr n.some, .inl 0] 1 φ = T.D T' φ := inf_of_le_right (by simp)
  rwa [e, e, e] at this

end SteinbergRankThree.Frames
