import Gln.GaussianModel.Ramanujan.Variety.Smooth.Defs
import Gln.GaussianModel.Ramanujan.Variety.Smooth.Bundles.GradedFlatness
import Gln.GaussianModel.Ramanujan.Variety.Points.Pullback
import Gln.GaussianModel.Ramanujan.Variety.Points.TensorExactness
import Gln.GaussianModel.Ramanujan.Variety.GradedModule.Basic

noncomputable section
namespace RamanujanBound.Variety
open TensorProduct Bundles
variable {k k' : Type} [CommRing k] [CommRing k'] {X : Variety k} {Y : Variety k'} {S T : Set X.Point} {x : X.Point} {M N P Q : Type}
  [AddCommGroup M] [Module X.A M] [AddCommGroup N] [Module X.A N] [AddCommGroup P] [Module X.A P] [AddCommGroup Q] [Module X.A Q]
  {f : M →ₗ[X.A] N} {g : N →ₗ[X.A] P}

def IsoOn.stalkEquiv (h : X.IsoOn S f) (hx : x ∈ S) : x.Stalk M ≃ₗ[x.Ring] x.Stalk N := .ofBijective _ (h x hx)

theorem InjOn.isoOn_range (i : X.InjOn S f) : X.IsoOn S f.rangeRestrict :=
  .mk (InjOn.of_comp (g := f.range.subtype) i) (.of_surjective f.surjective_rangeRestrict)

def ExactOn.cokerEquiv (e : X.ExactOn S f g) (s : X.SurjOn S g) (hx : x ∈ S) : x.Stalk (N ⧸ f.range) ≃ₗ[x.Ring] x.Stalk P :=
  ((ExactOn.of_exact f.exact_map_mkQ_range x hx).linearEquivOfSurjective (SurjOn.of_surjective f.range.mkQ_surjective x hx)).symm ≪≫ₗ
    (e x hx).linearEquivOfSurjective (s x hx)

section
open LocalizedModule
variable (x M N)

def Point.stalkProd : x.Stalk (M × N) ≃ₗ[x.Ring] x.Stalk M × x.Stalk N :=
  equivTensorProduct _ _ ≪≫ₗ prodRight .. ≪≫ₗ ((equivTensorProduct _ M).prodCongr (equivTensorProduct _ N)).symm

def Point.stalkTensor : x.Stalk (M ⊗[X.A] N) ≃ₗ[x.Ring] x.Stalk M ⊗[x.Ring] x.Stalk N :=
  equivTensorProduct _ _ ≪≫ₗ AlgebraTensorModule.distribBaseChange .. ≪≫ₗ (TensorProduct.congr (equivTensorProduct _ M) (equivTensorProduct _ N)).symm

open Classical in
def Point.stalkPi {ι : Type} [Fintype ι] (M : ι → Type) [∀ i, AddCommGroup (M i)] [∀ i, Module X.A (M i)] :
    x.Stalk (∀ i, M i) ≃ₗ[x.Ring] ∀ i, x.Stalk (M i) :=
  equivTensorProduct _ _ ≪≫ₗ piRight .. ≪≫ₗ .piCongrRight fun i => (equivTensorProduct _ (M i)).symm

end

theorem flatOn_of_flat [Module.Flat X.A M] : X.FlatOn S M := fun _ _ => inferInstance
theorem flatOn_of_disjoint (h : Disjoint S (X.supp M)) : X.FlatOn S M := fun _ hx =>
  have := notMem_supp_iff_stalk.1 (h.notMem_of_mem_left hx); inferInstance

theorem IsoOn.flatOn_iff (h : X.IsoOn S f) : X.FlatOn S M ↔ X.FlatOn S N := forall₂_congr fun _ hx => Module.Flat.equiv_iff (h.stalkEquiv hx)

theorem ExactOn.flatOn_coker_iff (e : X.ExactOn S f g) (s : X.SurjOn S g) : X.FlatOn S (N ⧸ f.range) ↔ X.FlatOn S P :=
  forall₂_congr fun _ hx => Module.Flat.equiv_iff (e.cokerEquiv s hx)

namespace FlatOn

theorem mono (h : X.FlatOn S M) (l : T ⊆ S) : X.FlatOn T M := fun x hx => h x (l hx)
theorem of_equiv (h : X.FlatOn S M) (e : M ≃ₗ[X.A] N) : X.FlatOn S N := (IsoOn.of_bijective (f := e.1) e.bijective).flatOn_iff.1 h

theorem flatAt (h : X.FlatOn S M) (hx : x ∈ S) : FlatAt M x.ideal.primeCompl := flatAt_iff.2 (h x hx)
theorem free [Module.Finite X.A M] (h : X.FlatOn S M) (hx : x ∈ S) : Module.Free x.Ring (x.Stalk M) := have := h x hx; Module.free_of_flat_of_isLocalRing

theorem generise (h : X.FlatOn S M) (l : ∀ x ∈ T, ∃ y ∈ S, x ≤ y) : X.FlatOn T M := fun x hx =>
  (l x hx).elim fun _ e => flatAt_iff.1 ((h.flatAt e.1).of_le fun _ n m => n (e.2 m))

theorem prod (h : X.FlatOn S M) (h' : X.FlatOn S N) : X.FlatOn S (M × N) := fun x hx =>
  have := h x hx; have := h' x hx
  (Module.Flat.equiv_iff (x.stalkProd M N)).2 (flat_extension LinearMap.inl_injective .inl_snd LinearMap.snd_surjective)

theorem tensor (h : X.FlatOn S M) (h' : X.FlatOn S N) : X.FlatOn S (M ⊗[X.A] N) := fun x hx =>
  have := h x hx; have := h' x hx; .of_linearEquiv (x.stalkTensor M N)

theorem pi {ι : Type} [Finite ι] {M : ι → Type} [∀ i, AddCommGroup (M i)] [∀ i, Module X.A (M i)] (h : ∀ i, X.FlatOn S (M i)) :
    X.FlatOn S (∀ i, M i) := fun x hx => by
  have := Fintype.ofFinite ι
  have := fun i => h i x hx
  exact .of_linearEquiv (x.stalkPi M ≪≫ₗ (DirectSum.linearEquivFunOnFintype ..).symm)

theorem sum {ι : Type} {M : ι → Type} [∀ i, AddCommGroup (M i)] [∀ i, Module X.A (M i)] (h : ∀ i, X.FlatOn S (M i)) :
    X.FlatOn S (DirectSum ι M) := fun x hx => by
  classical
  have := fun i => flatAt_iff_tensor.1 ((h i).flatAt hx)
  exact .of_linearEquiv (LocalizedModule.equivTensorProduct _ _ ≪≫ₗ directSumRight X.A x.Ring x.Ring M)

theorem of_retract (h : X.FlatOn S N) (f : M →ₗ[X.A] N) (r : N →ₗ[X.A] M) {a : X.A} (ha : ∀ x ∈ S, a ∉ x.ideal) (e : ∀ m, r (f m) = a • m) :
    X.FlatOn S M := fun x hx => flatAt_iff.1 ((h.flatAt hx).of_retract f r (ha x hx) e)

theorem extension (hM : X.FlatOn S M) (hP : X.FlatOn S P) (i : X.InjOn S f) (e : X.ExactOn S f g) (s : X.SurjOn S g) : X.FlatOn S N :=
  fun x hx => have := hM x hx; have := hP x hx; flat_extension (i x hx) (e x hx) (s x hx)

theorem kernel (hN : X.FlatOn S N) (hP : X.FlatOn S P) (i : X.InjOn S f) (e : X.ExactOn S f g) (s : X.SurjOn S g) : X.FlatOn S M :=
  fun x hx => have := hN x hx; have := hP x hx; flat_kernel (i x hx) (e x hx) (s x hx)

theorem ker (hN : X.FlatOn S N) (hP : X.FlatOn S P) (s : X.SurjOn S g) : X.FlatOn S g.ker :=
  hN.kernel hP (.of_injective g.ker.injective_subtype) (.of_exact g.exact_subtype_ker_map) s

theorem injOn_lTensor (h : X.FlatOn S Q) (i : X.InjOn S f) : X.InjOn S (f.lTensor Q) := i.lTensor h
theorem injOn_rTensor (h : X.FlatOn S Q) (i : X.InjOn S f) : X.InjOn S (f.rTensor Q) := i.rTensor h
theorem exactOn_lTensor (h : X.FlatOn S Q) (e : X.ExactOn S f g) : X.ExactOn S (f.lTensor Q) (g.lTensor Q) := e.lTensor_flat h
theorem exactOn_rTensor (h : X.FlatOn S Q) (e : X.ExactOn S f g) : X.ExactOn S (f.rTensor Q) (g.rTensor Q) := e.rTensor_flat h

theorem injOn_lTensor_of_coker (h : X.FlatOn S P) (i : X.InjOn S f) (e : X.ExactOn S f g) (s : X.SurjOn S g) : X.InjOn S (f.lTensor Q) := by
  have : X.InjOn S (f.range.subtype.lTensor Q) := injOn_iff.2 fun _ hx _ z => (((e.flatOn_coker_iff s).2 h).flatAt hx).pure z
  simpa only [← LinearMap.lTensor_comp, LinearMap.subtype_comp_codRestrict] using this.comp (i.isoOn_range.lTensor Q).inj

theorem injOn_rTensor_of_coker (h : X.FlatOn S P) (i : X.InjOn S f) (e : X.ExactOn S f g) (s : X.SurjOn S g) : X.InjOn S (f.rTensor Q) :=
  (injOn_lTensor_iff Q).1 (h.injOn_lTensor_of_coker i e s)

theorem regularSeq {l : List X.A} (h : X.FlatOn (X.zeros (.ofList l)) M) (r : X.RegularSeq X.A l) : X.RegularSeq M l := fun x hx => by
  have := h x hx
  have r := (RingTheory.Sequence.isWeaklyRegular_map_algebraMap_iff x.Ring x.Ring l).2 (r x hx)
  exact (RingTheory.Sequence.isWeaklyRegular_map_algebraMap_iff x.Ring ..).1
    (((TensorProduct.rid x.Ring (x.Stalk M)).isWeaklyRegular_congr _).1 r.isWeaklyRegular_lTensor)

theorem flat_prime {M : X.Mod} (h : X.FlatOn S M) (q : Ideal X.A) [q.IsPrime] (n : ¬ X.irr ≤ q) (m : Point.of q n ∈ S) :
    Module.Flat (Localization.AtPrime q) (LocalizedModule q.primeCompl M) :=
  flatAt_iff.1 <| flatAt_of_rel fun _ _ _ e =>
    (M.exists_form_trivialRel (h.flatAt m) e).elim fun s p => ⟨s.val, (mem_core s.mem).not.1 p.1, p.2⟩

theorem pull {M : X.Mod} (h : X.FlatOn S M) (f : Map Y X) : Y.FlatOn (f.pt ⁻¹' S) (f.pull M) := fun y hy =>
  letI := f.ring.toAlgebra
  flatAt_iff.1 ((flatAt_iff.2 (h.flat_prime _ (f.irr_not_le y) hy)).baseChange (U := y.ideal.primeCompl) le_rfl)

theorem injOn_pull {M N P : X.Mod} {u : M ⟶ N} {v : N ⟶ P} (h : X.FlatOn S P) (i : X.InjOn S u.hom) (e : X.ExactOn S u.hom v.hom)
    (s : X.SurjOn S v.hom) (f : Map Y X) : Y.InjOn (f.pt ⁻¹' S) (f.pullLin u.hom) := by
  let _ := f.ring.toAlgebra
  have : Y.InjOn (f.pt ⁻¹' S) (f.pullLin u.hom.range.subtype) := injOn_iff.2 fun y hy m z =>
    ((flatAt_iff.2 (flat_prime (M := Mod.coker u) ((e.flatOn_coker_iff s).2 h) _ (f.irr_not_le y) hy)).pure (Q := Y.A) z).elim
      fun t p => ⟨f.ring t, p.1, (algebraMap_smul (M := Y.A ⊗[X.A] u.hom.range) Y.A t m).trans p.2⟩
  convert this.comp (IsoOn.pull (u := Mod.toImage u) f i.isoOn_range).inj
  exact LinearMap.baseChange_comp (A := Y.A) u.hom.rangeRestrict u.hom.range.subtype

end FlatOn

theorem flat_away_iff (M : X.Mod) {s : X.Form} (hs : s.val ∈ X.irr.radical) :
    Module.Flat X.A (M.away s) ↔ X.FlatOn {x | s.val ∉ x.ideal} M := by
  refine ⟨fun h x hx => flatAt_iff.1 (FlatAt.of_le h (Submonoid.powers_le.2 hx)), fun h => flatAt_of_rel fun _ a m e => ?_⟩
  let I : Ideal X.A := (trivialRel M fun _ : Unit => a).comap (.toSpanSingleton X.A _ m)
  have := (zeros_subset_iff (I := X.core I) (J := .span {s.val})).1 fun x hx => by
    by_contra n
    obtain ⟨t, n, p⟩ := M.exists_form_trivialRel (h.flatAt (x := x) (by simpa using n)) e
    exact n (hx ((mem_core t.mem).2 p))
  obtain ⟨n, hn⟩ := Ideal.radical_le_radical_iff.2 this ((Ideal.radical_mul ..).ge ⟨Ideal.le_radical (Ideal.mem_span_singleton_self _), hs⟩)
  exact ⟨_, ⟨n, rfl⟩, core_le hn⟩

end RamanujanBound.Variety
