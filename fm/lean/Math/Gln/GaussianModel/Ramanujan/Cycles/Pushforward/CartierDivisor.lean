import Gln.GaussianModel.Ramanujan.Cycles.Pushforward.ClosedImmersion
import Gln.GaussianModel.Ramanujan.Cycles.Defs
import Gln.GaussianModel.Ramanujan.Variety.Points.LocalExactness
import Mathlib.RingTheory.Flat.EquationalCriterion
import Mathlib.RingTheory.RingHom.Flat

noncomputable section
namespace RamanujanBound.Variety
open Function
variable {k : Type} [CommRing k] {X Y X' Y' : Variety k} {Γ Γ' : Type} [Group Γ] [Group Γ'] {C : X.Covering Γ} {D : Y.Covering Γ}
  {C' : X'.Covering Γ'} {D' : Y'.Covering Γ'} {s : X.Form}

namespace Gysin
variable {x : X.Point} {I J : Ideal X.A}

theorem map_le_map : I.map (algebraMap X.A x.Ring) ≤ J.map (algebraMap X.A x.Ring) ↔ ∀ a ∈ I, ∃ b ∉ x.ideal, b * a ∈ J := by
  simp only [Ideal.map_le_iff_le_comap]
  exact forall₂_congr fun a _ => IsLocalization.algebraMap_mem_map_algebraMap_iff x.ideal.primeCompl ..

theorem isRegular_iff {a : X.A} : IsRegular (algebraMap X.A x.Ring a) ↔ ∀ c, a * c = 0 → ∃ b ∉ x.ideal, b * c = 0 := by
  have z (c) : algebraMap X.A x.Ring c = 0 ↔ ∃ b ∉ x.ideal, b * c = 0 := by simp [IsLocalization.map_eq_zero_iff x.ideal.primeCompl]
  rw [isRegular_iff_mem_nonZeroDivisors, mem_nonZeroDivisors_iff_left]
  refine ⟨fun h c e => (z c).1 (h _ (by rw [← map_mul, e, map_zero])), fun h c e => ?_⟩
  obtain ⟨⟨c', d⟩, e'⟩ := IsLocalization.surj x.ideal.primeCompl c
  obtain ⟨b, n, e⟩ := (z (a * c')).1 (by rw [map_mul, ← e', ← mul_assoc, e, zero_mul])
  obtain ⟨b', n', e⟩ := h (b * c') (by rwa [mul_left_comm])
  exact (IsLocalization.map_units x.Ring d).mul_left_eq_zero.1 (e'.trans ((z _).2 ⟨_, x.isPrime.mul_notMem n' n, by rwa [mul_assoc]⟩))

theorem exists_form [IsNoetherianRing X.A] [X.Homog I] [X.Homog J] (h : ∀ a ∈ I, ∃ b ∉ x.ideal, b * a ∈ J) :
    ∃ t : X.Form, t.val ∉ x.ideal ∧ ∀ a ∈ I, t.val * a ∈ J := by
  have e (b : X.A) (a : I) : b • (Submodule.Quotient.mk a : I ⧸ Submodule.comap (X.O.incl I).hom J) = 0 ↔ b * a ∈ J :=
    Submodule.Quotient.mk_eq_zero _ (x := b • a)
  have := (by intros; infer_instance : ∀ {M N : X.Mod} (u : M ⟶ N) (S) [N.Homog S], M.Homog (S.comap u.hom)) (X.O.incl I) J
  obtain ⟨t, n, z⟩ := ((X.O.sub I).quot (.comap (X.O.incl I).hom J)).notMem_supp_of_finite (x := x).1 <| notMem_supp.2 <|
    (Submodule.mkQ_surjective _).forall.2 fun a => (h a a.2).imp fun b => .imp_right (e b a).2
  exact ⟨t, n, fun a m => (e _ ⟨a, m⟩).1 (z _)⟩

end Gysin

namespace Covering.Hom

structure IsDivisor (f : D.Hom C) (s : X.Form) : Prop extends f.Onto where
  ker : ∀ x ∈ C.Z, (RingHom.ker f.ring).map (algebraMap X.A x.Ring) = .span {algebraMap X.A x.Ring s.val}
  regular : ∀ x ∈ C.Z, IsRegular (algebraMap X.A x.Ring s.val)

structure DivisorAt (f : D.Hom C) (s t : X.A) : Prop where
  dvd {a} : f.ring a = 0 → s ∣ t * a
  zero : f.ring (t * s) = 0
  regular {a} : s * a = 0 → t * a = 0

namespace IsDivisor
variable {f : D.Hom C}

theorem of_elements [f.Onto] (h : ∀ x ∈ C.Z, ∃ t ∉ x.ideal, f.DivisorAt s.val t) : f.IsDivisor s := by
  refine ⟨‹_›, fun x z => ?_, fun x z => ?_⟩ <;> obtain ⟨t, n, h⟩ := h x z
  · rw [← Set.image_singleton, ← Ideal.map_span]
    refine le_antisymm (Gysin.map_le_map.2 fun a m => ⟨t, n, Ideal.mem_span_singleton.2 (h.dvd m)⟩) (Gysin.map_le_map.2 fun a m => ⟨t, n, ?_⟩)
    exact Ideal.mem_of_dvd _ (mul_dvd_mul_left t (Ideal.mem_span_singleton.1 m)) h.zero
  · exact Gysin.isRegular_iff.2 fun c e => ⟨t, n, h.regular e⟩

theorem exists_form [IsNoetherianRing X.A] (h : f.IsDivisor s) {x : X.Point} (z : x ∈ C.Z) :
    ∃ t : X.Form, t.val ∉ x.ideal ∧ f.DivisorAt s.val t.val := by
  have := h.toOnto
  have : X.Homog (X.O.mul s).hom.ker := .of_mod ((inferInstance : ∀ {M N : X.Mod} (u : M ⟶ N), M.Homog u.hom.ker) _)
  have e := h.ker x z
  rw [← Set.image_singleton, ← Ideal.map_span] at e
  obtain ⟨t, nt, ht⟩ := Gysin.exists_form (Gysin.map_le_map.1 e.le)
  obtain ⟨u, nu, hu⟩ := Gysin.exists_form (Gysin.map_le_map.1 e.ge)
  obtain ⟨v, nv, hv⟩ := Gysin.exists_form (I := (X.O.mul s).hom.ker) (J := ⊥) (Gysin.isRegular_iff.1 (h.regular x z))
  refine ⟨t * u * v, x.isPrime.mul_notMem (x.isPrime.mul_notMem nt nu) nv, fun {a} m => ?_, ?_, fun {a} m => ?_⟩
  · exact (Ideal.mem_span_singleton.1 (ht a m)).trans ⟨u.val * v.val, by simp; ring⟩
  · exact Ideal.mem_of_dvd _ ⟨t.val * v.val, by simp; ring⟩ (hu _ (Ideal.mem_span_singleton_self _))
  · rw [Form.val_mul, mul_assoc, hv a m, mul_zero]

theorem of_ker [f.Onto] (e : RingHom.ker f.ring = .span {s.val}) (r : X.InjOn C.Z (LinearMap.lsmul X.A X.A s.val)) : f.IsDivisor s :=
  ⟨‹_›, fun _ _ => by rw [e, Ideal.map_span, Set.image_singleton], fun x z => Gysin.isRegular_iff.2 (injOn_iff.1 r x z)⟩

theorem injOn (h : f.IsDivisor s) : X.InjOn C.Z (LinearMap.lsmul X.A X.A s.val) :=
  injOn_iff.2 fun x z => Gysin.isRegular_iff.1 (h.regular x z)

theorem of_flat [IsNoetherianRing X.A] (h : f.IsDivisor s) {f' : D'.Hom C'} [f'.Onto] (p : Map X' X) (fl : p.ring.Flat)
    (z : Set.MapsTo p.pt C'.Z C.Z) (e : RingHom.ker f'.ring = (RingHom.ker f.ring).map p.ring) : f'.IsDivisor (p.form s) := by
  refine of_elements fun x m => ?_
  obtain ⟨t, n, h⟩ := h.exists_form (z m)
  refine ⟨p.ring t.val, mt (p.mem_pt t.mem).2 n, fun {a} m => ?_, ?_, fun {a} m => ?_⟩
  · have : RingHom.ker f'.ring ≤ (Ideal.span {p.ring s.val}).colon {p.ring t.val} := e ▸ Ideal.map_le_iff_le_comap.2 fun a m => by
      simpa [Ideal.mem_span_singleton, mul_comm] using map_dvd p.ring (h.dvd m)
    simpa [Ideal.mem_span_singleton, mul_comm] using this m
  · exact e.ge (by simpa using Ideal.mem_map_of_mem p.ring (I := RingHom.ker f.ring) h.zero)
  · algebraize [p.ring]
    obtain ⟨n, b, w, e, r⟩ := Module.Flat.isTrivialRelation_of_sum_smul_eq_zero (f := fun _ : Unit => s.val) (x := fun _ => a)
      (by simpa [Algebra.smul_def] using! m)
    rw [show a = _ from e (), Finset.mul_sum]
    refine Finset.sum_eq_zero fun j _ => ?_
    exact (smul_smul t.val _ (w j)).trans (by rw [h.regular (by simpa using r j), zero_smul])

end IsDivisor
end Covering.Hom

namespace Covering
variable (C)

theorem isDivisor_cut (r : X.InjOn C.Z (LinearMap.lsmul X.A X.A s.val)) : (C.hom (X.cutMap (.span {s.val}))).IsDivisor s :=
  .of_ker Ideal.mk_ker r

theorem isDivisor_cut_of_regular (r : IsRegular s.val) : (C.hom (X.cutMap (.span {s.val}))).IsDivisor s := C.isDivisor_cut (.of_injective r.1)

theorem isDivisor_cut_of_integral [h : X.Integral] {x : X.Point} (n : s.val ∉ x.ideal) : (C.hom (X.cutMap (.span {s.val}))).IsDivisor s := by
  obtain ⟨η, l⟩ := h
  refine C.isDivisor_cut (.of_null fun a (e : s.val * a = 0) => l ((η.isPrime.mem_or_mem_of_mul_eq_zero e).resolve_left fun m => ?_))
  obtain ⟨t, n', e⟩ := mem_torsion_iff_forms.1 (l m) x
  exact (x.isPrime.mem_or_mem_of_mul_eq_zero e).elim n' n

end Covering
end RamanujanBound.Variety
