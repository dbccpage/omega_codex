import Gln.GaussianModel.Ramanujan.Variety.Smooth.FlatOn
import Gln.GaussianModel.Ramanujan.Variety.GradedModule.Free
import Gln.GaussianModel.Ramanujan.Variety.GradedModule.InverseImage

noncomputable section
namespace RamanujanBound.Variety
open Bundles Module Finsupp
variable {k k' : Type} [CommRing k] [CommRing k'] {X : Variety k} {Y : Variety k'} {S T : Set X.Point} {x y : X.Point} {M N P Q : Type}
  [AddCommGroup M] [Module X.A M] [AddCommGroup N] [Module X.A N] [AddCommGroup P] [Module X.A P] [AddCommGroup Q] [Module X.A Q]
  {f : M →ₗ[X.A] N} {g : N →ₗ[X.A] P} {ι : Type}

theorem injOn_point : X.InjOn {x} f ↔ ∀ m, f m = 0 → ∃ a ∉ x.ideal, a • m = 0 := by simp [injOn_iff]
theorem surjOn_point : X.SurjOn {x} f ↔ ∀ n, ∃ a ∉ x.ideal, ∃ m, f m = a • n := by simp [surjOn_iff]
theorem flatOn_of_points (h : ∀ x ∈ S, X.FlatOn {x} M) : X.FlatOn S M := fun x hx => h x hx x rfl

theorem IsoOn.freeRank_eq (h : X.IsoOn S f) (hx : x ∈ S) : x.freeRank M = x.freeRank N := (h.stalkEquiv hx).finrank_eq

theorem Point.freeRank_basis (x : X.Point) [Fintype ι] (b : Basis ι X.A M) : x.freeRank M = Fintype.card ι :=
  finrank_eq_card_basis (b.ofIsLocalizedModule x.Ring x.ideal.primeCompl (LocalizedModule.mkLinearMap x.ideal.primeCompl M))

theorem FlatOn.of_retraction (h : X.FlatOn S N) (r : ∀ x ∈ S, ∃ a ∉ x.ideal, ∃ r : N →ₗ[X.A] M, ∀ m, r (f m) = a • m) :
    X.InjOn S f ∧ X.FlatOn S (N ⧸ f.range) := by
  refine forall₂_and.1 fun x hx => ?_
  obtain ⟨a, ha, r, e⟩ := r x hx
  refine ⟨x.injective_iff.2 fun m z => ⟨a, ha, by rw [← e, z, map_zero]⟩,
    flatAt_iff.1 ((h.flatAt hx).of_retract (f.range.liftQ (a • .id - f ∘ₗ r) ?_) f.range.mkQ ha ?_)⟩
  · rintro _ ⟨m, rfl⟩; simp [e]
  · exact Submodule.Quotient.mk_surjective _ |>.forall.2 fun m => by simp

namespace FlatOn

theorem exists_isoOn_of_span [Module.Finite X.A M] (h : X.FlatOn S M) (hx : x ∈ S) {v : ι → M} 
    (hv : ∀ m : M, ∃ a ∉ x.ideal, a • m ∈ Submodule.span X.A (.range v)) :
    ∃ a : Fin (x.freeRank M) → ι, X.IsoOn {x} (linearCombination X.A (v ∘ a)) := by
  have := h.free hx
  have := finitePresentation_of_projective x.Ring (x.Stalk M)
  let l := LocalizedModule.mkLinearMap x.ideal.primeCompl M
  obtain ⟨κ, a, b, e⟩ := exists_basis_of_span_of_flat (R := x.Ring) (l ∘ v) <| top_unique fun z _ => by
    obtain ⟨⟨m, s⟩, rfl⟩ := IsLocalizedModule.mk'_surjective x.ideal.primeCompl l z
    obtain ⟨a, n, p⟩ := hv m
    rw [Set.range_comp, ← Submodule.localized'_span x.Ring x.ideal.primeCompl]
    exact ⟨_, p, _, IsLocalizedModule.mk'_cancel_left l m ⟨a, n⟩ s⟩
  have := Module.Finite.finite_basis b
  let c := Finite.equivFinOfCardEq (finrank_eq_nat_card_basis b).symm
  refine ⟨a ∘ c.symm, ?_⟩
  rintro y (rfl : y = x)
  let b' := (Finsupp.basisSingleOne (ι := Fin (y.freeRank M))).ofIsLocalizedModule y.Ring y.ideal.primeCompl (LocalizedModule.mkLinearMap y.ideal.primeCompl _)
  rw [show y.stalkMap (linearCombination X.A (v ∘ a ∘ c.symm)) = (b'.equiv b c.symm).1 from b'.ext fun i => by
    rw [LinearEquiv.coe_coe, Basis.equiv_apply]; simp [b', e, l]]
  exact LinearEquiv.bijective _

theorem exists_isoOn [Module.Finite X.A M] (h : X.FlatOn S M) (hx : x ∈ S) : ∃ u : (Fin (x.freeRank M) →₀ X.A) →ₗ[X.A] M, X.IsoOn {x} u :=
  (h.exists_isoOn_of_span hx (v := id) fun _ => ⟨1, x.ideal.one_notMem, by simp⟩).elim fun _ e => ⟨_, e⟩

theorem exists_basis {M : X.Mod} [Module.Finite X.A M] (h : X.FlatOn S M) (hx : x ∈ S) :
    ∃ (d : Fin (x.freeRank M) → X.G) (v : _ → M), (∀ i, v i ∈ M.deg (d i)) ∧ X.IsoOn {x} (linearCombination X.A v) := by
  obtain ⟨n, d, v, hv, e⟩ := M.exists_generators (S := ⊤) Module.Finite.fg_top
  obtain ⟨a, i⟩ := h.exists_isoOn_of_span hx (v := v) fun _ => ⟨1, x.ideal.one_notMem, e.ge trivial⟩
  exact ⟨d ∘ a, v ∘ a, fun _ => hv _, i⟩

theorem hom [FinitePresentation X.A M] (h : X.FlatOn S M) (h' : X.FlatOn S N) : X.FlatOn S (M →ₗ[X.A] N) := fun x hx => by
  obtain ⟨t, ht, n, v, c, e⟩ := (h.flatAt hx).exists_dual
  exact flatAt_iff.1 <| ((pi fun _ : Fin n => h').flatAt hx).of_retract (.pi fun i => .applyₗ (v i)) (∑ i, .smulRightₗ (c i) ∘ₗ .proj i) ht
    fun u => LinearMap.ext fun m => by simpa using congr(u $(e m))

end FlatOn

def Mod.ofVectors (M : X.Mod) {d : ι → X.G} {v : ι → M} (hv : ∀ i, v i ∈ M.deg (d i)) : X.free (-d) ⟶ M := M.freeDesc _ v (by simpa)

theorem IsoOn.exists_inverse [IsNoetherianRing X.A] {M N : X.Mod} [Module.Finite X.A M] [Module.Finite X.A N] {u : N ⟶ M} (h : X.IsoOn S u.hom)
    (hx : x ∈ S) : ∃ s : X.Form, s.val ∉ x.ideal ∧ ∃ v : M ⟶ N.twist s.deg, (∀ n, v (u n) = s.val • n) ∧ ∀ m, u (v m) = s.val • m := by
  obtain ⟨I, _, d, i⟩ := (Mod.injOn_iff_ideal u).1 h.inj
  obtain ⟨s, hs, ns⟩ := exists_form (d.notMem_of_mem_left hx)
  obtain ⟨J, _, d, j⟩ := (Mod.surjOn_iff_ideal u).1 h.surj
  obtain ⟨t, ht, nt⟩ := exists_form (d.notMem_of_mem_left hx)
  choose w hw using j _ ht
  have key {m n} (e : u n = t.val • m) : s.val • w m = s.val • n := by rw [← sub_eq_zero, ← smul_sub, i _ hs]; simp [hw, e]
  refine ⟨s * t, x.isPrime.mul_notMem ns nt, ⟨⟨⟨fun m => s.val • w m, fun m n => ?_⟩, fun a m => ?_⟩, fun {g m} hm => ?_⟩, fun n => ?_, fun m => ?_⟩
  · exact (key (by simp [hw])).trans (smul_add ..)
  · exact (key (n := a • w m) (by simp [hw, smul_comm a])).trans (smul_comm ..)
  · obtain ⟨n, hn, e⟩ := Mod.exists_preimage u (M.smul_mem t.mem hm) ⟨_, hw m⟩
    exact (key e ▸ N.smul_mem' s.mem hn (by abel) : s.val • w m ∈ N.deg (g + (s.deg + t.deg)))
  · exact (key (map_smul ..)).trans (mul_smul ..).symm
  · simp [hw, mul_smul]

theorem IsoOn.exists_frame [IsNoetherianRing X.A] [Fintype ι] {M : X.Mod} [Module.Finite X.A M] {d : ι → X.G} {v : ι → M}
    (h : X.IsoOn {x} (linearCombination X.A v)) (hv : ∀ i, v i ∈ M.deg (d i)) :
    ∃ s : X.Form, s.val ∉ x.ideal ∧ ∃ F : M.Frame s ι, F.deg = d ∧ F.vec = v := by
  obtain ⟨s, n, w, l, r⟩ := IsoOn.exists_inverse (u := M.ofVectors hv) h rfl
  have e (i) : w (v i) = single i s.val := by simpa [Mod.ofVectors] using l (single i 1)
  exact ⟨s, n, ⟨d, v, fun i => lapply i ∘ₗ w.hom, hv,
    fun i g m hm => X.O.mem_of_eq ((Submodule.mem_iInf _).1 (w.map_mem hm) i) (by simp only [Pi.neg_apply]; abel),
    fun m => by simpa [Mod.ofVectors, linearCombination_apply, sum_fintype] using r m, by simp [e], fun n => by simp [e, n]⟩, rfl, rfl⟩

end RamanujanBound.Variety
