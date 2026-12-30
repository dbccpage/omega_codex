import Gln.GaussianModel.MaassForms.RemoteFields.Point.BlockInequality
import Gln.GaussianModel.Foundations.Galois.NormalBasis.FactorExchange

namespace Maass.Remote
open GaussianFoundations GaussianFoundations.Galois Lin.Sub Equiv Set
variable {L Ω M : Lin} [Tensor L] [Tensor Ω] [Tensor M] {ι κ : Type} [Finite ι] [Finite κ] (j : SitedFieldEmbedding L Ω) (i : SitedFieldEmbedding L M) (R : Set Site)

structure Joint (X : Ω.Sub ι) (X' : M.Sub ι) : Prop where
  out (g : Perm Site) : (∀ s ∈ R, g s = s) → Both j i R X X' (perm g X) (perm g X')

namespace Joint
variable {j i R} {X : Ω.Sub ι} {X' : M.Sub ι} {g : Perm Site} {S : Set Site}

theorem both (h : Joint j i R X X') : Both j i R X X' X X' := by simpa using h.out 1 fun _ _ => rfl

protected theorem comap (h : Joint j i R X X') (f : Mat κ ι) : Joint j i R (X.comap f) (X'.comap f) :=
  ⟨fun g r => by simpa using (((h.out g r).comap f).symm.comap f).symm⟩

protected theorem left [IsRich L] (c : R.Countable) (h : Joint j i R X X') (κ : Type) [Finite κ] [Nonempty κ] : Joint j i R (X.left κ) (X'.left κ) :=
  ⟨fun g r => by simpa using (((h.out g r).left c κ).symm.left c κ).symm⟩

protected theorem relImage (h : Joint j i R X X') {Ψ : L.Sub (ι ⊕ κ)} (o : On Rᶜ Ψ) (n : Ψ.comap .inl = ⊥) :
    Joint j i R ((j Ψ).relImage X) ((i Ψ).relImage X') :=
  ⟨fun g r => by simpa using (((h.out g r).relImage o n).symm.relImage (off_perm o r) (by rw [← Hom.map_comap, n]; simp)).symm⟩

variable [Complete L] [IsRich L]

theorem _root_.Maass.Remote.Both.dist_turn_le (c : R.Countable) (h : Both j i R X X' (perm g X) (perm g X')) (r : rk X' = rk X) {Θ} (o : On Rᶜ Θ)
    (p : IsPacking Θ) : dist X' (turn (i Θ) (perm g X')) ≤ dist X (turn (j Θ) (perm g X)) :=
  (h.symm.turn c o p).symm.dist_le r (by simp [rk_turn (p.hom _), r])

theorem _root_.Maass.Remote.exists_turn_back (c : R.Countable) (x : old j.range X) (f : ∀ s ∈ R, g s = s) {ε : ℝ} (p : 0 < ε) :
    ∃ Θ, On Rᶜ Θ ∧ IsPacking Θ ∧ dist X (turn (j Θ) (perm g X)) < ε := by
  obtain ⟨_, ⟨Θ, -, rfl⟩, o, q, l⟩ := swaps_baseConstants j.rich_range.swaps g⁻¹ R c (inv_fix f) ((old _).perm_mem g x) ε p
  exact ⟨Θ, j.on_iff.1 o, SubField.isPacking_of_emb j q, by rwa [perm_inv_perm, dist_comm] at l⟩

theorem of_square {x : Ω.Sub Unit} {x' : M.Sub Unit} {Φ : L.Sub (κ ⊕ Unit)} (h : Below j i R (x ⊓ perm g x) (x' ⊓ perm g x')) (c : R.Countable)
    (cS : S.Countable) (d : Disjoint R S) (f : ∀ s ∈ R, g s = s) (dg : Disjoint S (g '' S)) (o : On S x) (o' : On (R ∪ S) x') (r : rk x' = rk x)
    (w : old j.range x) (p : IsPacking Φ) (q : On S Φ) (l : j (packBase Φ) ≤ x) : Joint j i R x x' := by
  have off {g : Perm Site} (f : ∀ s ∈ R, g s = s) : Disjoint R (g '' S) := Site.image_of_fix f ▸ (disjoint_image_iff g.injective).2 d
  have d' := (off f).union_left dg
  have b := ((h.both c).cancel c (p.perm g) (off_perm (On.compl q d) f) (by simpa using (perm g).mono l)
    (On.indep (j.on (On.image q g)) o dg.symm) (On.indep (i.on (On.image q g)) o' d'.symm)).symm
  rw [inf_comm, inf_comm x'] at b
  replace b := (b.cancel c p (On.compl q d) l (On.indep (j.on q) (On.image o g) dg) (On.indep (i.on q) (On.copy o' f) (d.symm.union_right dg))).symm
  have two {a z : Perm Site} (fa : ∀ s ∈ R, a s = s) (fz : ∀ s ∈ R, z s = s) (e : Disjoint (a '' S) (z '' S)) :
      Both j i R (perm a x) (perm a x') (perm z x) (perm z x') := by
    obtain ⟨k, ka, kz⟩ := Site.exists_glue₂ (c.union cS) (cS.image g) a (z * g⁻¹) d' <| by
      simpa [image_union, Site.image_of_fix fa, image_image] using (off fz).union_left e
    replace kz : ∀ s ∈ R ∪ S, (k * g) s = z s := by
      rintro s (m | m)
      · simp [f s m, ka s (.inl m), fa s m, fz s m]
      · simpa using kz _ ⟨s, m, rfl⟩
    simpa only [← perm_mul, On.congr o' ka, On.congr o' kz, On.congr (On.inr o) ka, On.congr (On.inr o) kz] using
      b.perm fun s m => (ka s (.inl m)).trans (fa s m)
  refine ⟨fun a fa => ⟨.of_near fun ε e => ?_⟩⟩
  obtain ⟨z, fz, dz⟩ := exists_copy c cS (cS.union (cS.image a)) d
  rw [disjoint_union_left] at dz
  obtain ⟨Θ, oΘ, pΘ, n⟩ := exists_turn_back c w fz e
  have one := two (a := 1) (fun _ _ => rfl) fz (by simpa using dz.1)
  rw [perm_one, perm_one] at one
  exact ⟨_, _, ((two fa fz dz.2).symm.turn c oΘ pΘ).out, by simpa [dist_prod] using n,
    by simpa [dist_prod] using (one.dist_turn_le c r oΘ pΘ).trans_lt n⟩

end Joint
end Maass.Remote
