import Gln.GaussianModel.Ramanujan.Variety.Smooth.Bundles.Subbundles

noncomputable section
namespace RamanujanBound.Variety
open TensorProduct
variable {k k' : Type} [CommRing k] [CommRing k'] {X : Variety k} {Y : Variety k'} {S T : Set X.Point} {x y : X.Point} {M N P Q : Type}
  [AddCommGroup M] [Module X.A M] [AddCommGroup N] [Module X.A N] [AddCommGroup P] [Module X.A P] [AddCommGroup Q] [Module X.A Q]
  {f : M →ₗ[X.A] N} {g : N →ₗ[X.A] P} {r r' : ℕ}

theorem Point.freeRank_congr (x : X.Point) (e : M ≃ₗ[X.A] N) : x.freeRank M = x.freeRank N :=
  (IsoOn.of_bijective (S := {x}) (f := e.1) e.bijective).freeRank_eq rfl

theorem FlatOn.freeRank_pull {M : X.Mod} [Module.Finite X.A M] (h : X.FlatOn S M) (f : Map Y X) {y : Y.Point} (hy : f.pt y ∈ S) :
    y.freeRank (f.pull M) = (f.pt y).freeRank M := by
  obtain ⟨d, v, hv, i⟩ := h.exists_basis hy
  let _ := f.ring.toAlgebra
  exact ((IsoOn.pull (u := M.ofVectors hv) f i).freeRank_eq (x := y) rfl).symm.trans
    ((y.freeRank_basis (Finsupp.basisSingleOne.baseChange Y.A)).trans (Fintype.card_fin _))

namespace FlatOn
variable [Module.Finite X.A M] (h : X.FlatOn S M)
include h

theorem freeRank_eq_zero (hx : x ∈ S) : x.freeRank M = 0 ↔ x ∉ X.supp M :=
  have := h.free hx; (Module.finrank_eq_zero_iff_of_free ..).trans notMem_supp_iff_stalk.symm

theorem freeRank_of_le (hy : y ∈ S) (l : x ≤ y) : x.freeRank M = y.freeRank M := by
  obtain ⟨u, i⟩ := h.exists_isoOn hy
  rw [← (i.generise (T := {x}) (by simpa)).freeRank_eq rfl, x.freeRank_basis Finsupp.basisSingleOne, Fintype.card_fin]

theorem eventually_freeRank [IsNoetherianRing X.A] (hx : x ∈ S) : ∀ᶠ y in nhds x, y.freeRank M = x.freeRank M := by
  obtain ⟨u, i⟩ := h.exists_isoOn hx
  have e (y) : X.IsoOn {y} u ↔ y ∉ X.supp u.ker ∪ X.supp (M ⧸ u.range) := by simp [isoOn_iff, injOn_iff_disjoint, surjOn_iff_disjoint]
  filter_upwards [((isClosed_supp _).union (isClosed_supp _)).isOpen_compl.mem_nhds ((e x).1 i)] with y m
  rw [← ((e y).2 m).freeRank_eq rfl, y.freeRank_basis Finsupp.basisSingleOne, Fintype.card_fin]

theorem freeRank_add [Module.Finite X.A P] (h' : X.FlatOn S P) (i : X.InjOn S f) (e : X.ExactOn S f g) (s : X.SurjOn S g) (hx : x ∈ S) :
    x.freeRank N = x.freeRank M + x.freeRank P := by
  have := h.free hx; have := h'.free hx
  obtain ⟨l, p⟩ := Module.projective_lifting_property _ .id (s x hx)
  exact ((e x hx).splitSurjectiveEquiv (i x hx) ⟨l, p⟩).1.finrank_eq.trans Module.finrank_prod

theorem freeRank_prod [Module.Finite X.A N] (h' : X.FlatOn S N) (hx : x ∈ S) : x.freeRank (M × N) = x.freeRank M + x.freeRank N :=
  have := h.free hx; have := h'.free hx; (x.stalkProd M N).finrank_eq.trans Module.finrank_prod

theorem freeRank_tensor [Module.Finite X.A N] (h' : X.FlatOn S N) (hx : x ∈ S) : x.freeRank (M ⊗[X.A] N) = x.freeRank M * x.freeRank N :=
  have := h.free hx; have := h'.free hx; (x.stalkTensor M N).finrank_eq.trans Module.finrank_tensorProduct

theorem freeRank_dual [IsNoetherianRing X.A] (hx : x ∈ S) : x.freeRank (M →ₗ[X.A] X.A) = x.freeRank M := by
  obtain ⟨u, i⟩ := h.exists_isoOn hx
  rw [(i.lcomp X.A).freeRank_eq rfl, x.freeRank_basis Finsupp.basisSingleOne.dualBasis, Fintype.card_fin]

end FlatOn

theorem bundleOfRank_ring : X.BundleOfRank X.A 1 := ⟨bundle_of_flat, fun x => x.freeRank_basis (.singleton Unit X.A)⟩

theorem bundleOfRank_free (ι : Type) [Fintype ι] : X.BundleOfRank (ι →₀ X.A) (Fintype.card ι) :=
  ⟨bundle_of_flat, fun x => x.freeRank_basis Finsupp.basisSingleOne⟩

theorem Bundle.isLocallyConstant [IsNoetherianRing X.A] (h : X.Bundle M) : IsLocallyConstant fun x : X.Point => x.freeRank M :=
  have := h.finite; (IsLocallyConstant.iff_eventually_eq _).2 fun _ => h.flat.eventually_freeRank trivial

theorem Bundle.exists_rank [X.Integral] (h : X.Bundle M) : ∃ r, X.BundleOfRank M r := by
  have := h.finite
  obtain ⟨η, l⟩ := Integral.out (X := X)
  refine ⟨η.freeRank M, h, fun x => (h.flat.freeRank_of_le trivial fun a m => ?_).symm⟩
  obtain ⟨b, n, e⟩ := x.torsion_le_killed (l m)
  exact (x.isPrime.mem_or_mem_of_mul_eq_zero e).resolve_left n

namespace BundleOfRank

theorem of_equiv (h : X.BundleOfRank M r) (e : M ≃ₗ[X.A] N) : X.BundleOfRank N r :=
  ⟨h.toBundle.of_equiv e, fun x => x.freeRank_congr e ▸ h.rank x⟩

theorem of_isoOn [Module.Finite X.A N] (h : X.BundleOfRank M r) (i : X.IsoOn .univ f) : X.BundleOfRank N r :=
  ⟨⟨‹_›, i.flatOn_iff.1 h.flat⟩, fun x => i.freeRank_eq (x := x) trivial ▸ h.rank x⟩

theorem prod (h : X.BundleOfRank M r) (h' : X.BundleOfRank N r') : X.BundleOfRank (M × N) (r + r') :=
  have := h.finite; have := h'.finite; ⟨h.1.prod h'.1, fun x => by rw [h.flat.freeRank_prod h'.flat trivial, h.rank, h'.rank]⟩

theorem tensor (h : X.BundleOfRank M r) (h' : X.BundleOfRank N r') : X.BundleOfRank (M ⊗[X.A] N) (r * r') :=
  have := h.finite; have := h'.finite; ⟨h.1.tensor h'.1, fun x => by rw [h.flat.freeRank_tensor h'.flat trivial, h.rank, h'.rank]⟩

theorem pi {ι : Type} [Fintype ι] {M : ι → Type} [∀ i, AddCommGroup (M i)] [∀ i, Module X.A (M i)] {r : ι → ℕ}
    (h : ∀ i, X.BundleOfRank (M i) (r i)) : X.BundleOfRank (∀ i, M i) (∑ i, r i) := by
  refine ⟨.pi fun i => (h i).1, fun x => ?_⟩
  have := fun i => (h i).finite
  have := fun i => (h i).flat.free (x := x) trivial
  simp only [Point.freeRank, (x.stalkPi M).finrank_eq, Module.finrank_pi_fintype]
  exact Finset.sum_congr rfl fun i _ => (h i).rank x

theorem pull {M : X.Mod} (h : X.BundleOfRank M r) (f : Map Y X) : Y.BundleOfRank (f.pull M) r :=
  have := h.finite; ⟨h.1.pull f, fun _ => (h.flat.freeRank_pull f trivial).trans (h.rank _)⟩

theorem dual [IsNoetherianRing X.A] (h : X.BundleOfRank M r) : X.BundleOfRank (M →ₗ[X.A] X.A) r :=
  have := h.finite; ⟨h.1.dual, fun x => (h.flat.freeRank_dual trivial).trans (h.rank x)⟩

theorem hom [IsNoetherianRing X.A] (h : X.BundleOfRank M r) (h' : X.BundleOfRank N r') : X.BundleOfRank (M →ₗ[X.A] N) (r * r') :=
  have := h.finite; have := h'.finite; (h.dual.tensor h').of_isoOn h.flat.isoOn_dualTensorHom

variable (i : X.InjOn .univ f) (e : X.ExactOn .univ f g) (s : X.SurjOn .univ g)
include i e s

theorem extension [Module.Finite X.A N] (hM : X.BundleOfRank M r) (hP : X.BundleOfRank P r') : X.BundleOfRank N (r + r') :=
  have := hM.finite; have := hP.finite
  ⟨⟨‹_›, hM.flat.extension hP.flat i e s⟩, fun x => by rw [hM.flat.freeRank_add hP.flat i e s trivial, hM.rank, hP.rank]⟩

theorem kernel [Module.Finite X.A M] (hN : X.BundleOfRank N r) (hP : X.BundleOfRank P r') : X.BundleOfRank M (r - r') :=
  have := hP.finite; have h := hN.flat.kernel hP.flat i e s
  ⟨⟨‹_›, h⟩, fun x => by rw [← hN.rank x, h.freeRank_add hP.flat i e s trivial, hP.rank, Nat.add_sub_cancel]⟩

theorem cokernel (hM : X.BundleOfRank M r') (hN : X.BundleOfRank N r) (hP : X.Bundle P) : X.BundleOfRank P (r - r') :=
  have := hM.finite; have := hP.finite
  ⟨hP, fun x => by rw [← hN.rank x, hM.flat.freeRank_add hP.flat i e s trivial, hM.rank, Nat.add_sub_cancel_left]⟩

end BundleOfRank
end RamanujanBound.Variety
