import Gln.GaussianModel.Ramanujan.Variety.CechCohomology.Sections
import Gln.GaussianModel.Ramanujan.Variety.Points.LocalExactnessForms

noncomputable section
namespace RamanujanBound.Variety
open CategoryTheory Function
variable {k : Type} [CommRing k] {X : Variety k} {M N P : X.Mod} {f : M ⟶ N} {g : N ⟶ P}

theorem Mod.apply_mem_torsion (f : M ⟶ N) (h : ∀ (x : X.Point) m, ∃ a ∉ x.ideal, a • f m = 0) (m : M) : f m ∈ X.torsion N := by
  refine null_submodule.1 ((image f).null_iff.2 (Set.eq_empty_of_forall_notMem fun x => Variety.notMem_supp.2 ?_)) ⟨m, rfl⟩
  rintro ⟨_, m, rfl⟩
  obtain ⟨a, ha, e⟩ := h x m
  exact ⟨a, ha, Subtype.ext e⟩

theorem ShortExact.of_on (hf : X.InjOn .univ f.hom) (h : X.ExactOn .univ f.hom g.hom) (hg : X.SurjOn .univ g.hom) : X.ShortExact f.hom g.hom := by
  refine ⟨null_submodule.1 ((Mod.injOn_univ f).1 hf), Mod.apply_mem_torsion (f ≫ g) fun x => (Point.exact_iff.1 (h x trivial)).1, fun n z a ha => ?_,
    null_quotient.1 ((Mod.surjOn_univ g).1 hg)⟩
  refine (Mod.apply_mem_torsion (N.incl g.hom.ker ≫ N.toQuot f.hom.range) (fun x m => ?_) ⟨n, z⟩ a ha).imp fun _ => (Submodule.Quotient.mk_eq_zero _).1
  obtain ⟨b, hb, e⟩ := (Point.exact_iff.1 (h x trivial)).2 m.1 m.2
  exact ⟨b, hb, (Submodule.Quotient.mk_eq_zero _).2 e⟩

namespace ShortExact
variable (E : X.ShortExact f.hom g.hom) (S : Set X.Point)
include E

theorem injOn : X.InjOn S f.hom := .of_null E.inj
theorem surjOn : X.SurjOn S g.hom := .of_null (null_quotient.2 E.surj)

theorem exactOn : X.ExactOn S f.hom g.hom := fun x _ => by
  obtain ⟨s, hs, n⟩ := x.exists_form
  have (r : ℕ) : s.val ^ r ∉ x.ideal := fun h => n (x.isPrime.mem_of_pow_mem r h)
  exact Point.exact_iff.2 ⟨fun m => let ⟨r, e⟩ := E.comp m _ hs; ⟨_, this r, e⟩, fun m z => let ⟨r, e⟩ := E.exact m z _ hs; ⟨_, this r, e⟩⟩

theorem coherent₁ [IsNoetherianRing X.A] (h : X.Coherent N) : X.Coherent M := Mod.coherent_of_injOn f (E.injOn _) h
theorem coherent₂ [IsNoetherianRing X.A] (h : X.Coherent M) (h' : X.Coherent P) : X.Coherent N := Mod.coherent_of_exactOn f g (E.exactOn _) h h'
theorem coherent₃ (h : X.Coherent N) : X.Coherent P := Mod.coherent_of_surjOn g (E.surjOn _) h

end ShortExact

theorem Mod.mapH_injective (h : X.InjOn .univ f.hom) : Injective (X.mapH 0 f.hom) := Variety.mapH_injective ((injOn_univ f).1 h)
theorem Mod.mapH_bijective (h : X.IsoOn .univ f.hom) (i : ℕ) : Bijective (X.mapH i f.hom) :=
  Variety.mapH_bijective ((injOn_univ f).1 h.inj) ((surjOn_univ f).1 h.surj) i

variable (X) (M : Type) [AddCommGroup M] [Module X.A M]

theorem isoOn_toH (S : Set X.Point) : X.IsoOn S (X.toH M) := .mk (.of_null ker_toH.le) (.of_null (X.null_coker_toH M))
theorem supp_H : X.supp (X.H 0 M) = X.supp M := (X.isoOn_toH M _).supp_eq.symm

variable {X M} in
theorem Coherent.H (h : X.Coherent M) (i : ℕ) : X.Coherent (X.H i M) := by
  obtain _ | i := i
  · obtain ⟨S, fg, h⟩ := h
    refine ⟨S.map (X.toH M), fg.map _, null_quotient.2 fun c a ha => ?_⟩
    obtain ⟨n, m, e⟩ := exists_toH_eq_pow_smul (Ideal.le_radical ha) c
    obtain ⟨r, hr⟩ := null_quotient.1 h m a ha
    exact ⟨r + n, _, hr, by rw [map_smul, e, pow_add, mul_smul]⟩
  · exact (X.null_H M i).coherent

end RamanujanBound.Variety
