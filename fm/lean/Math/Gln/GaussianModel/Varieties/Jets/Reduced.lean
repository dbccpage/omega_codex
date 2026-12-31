import Gln.GaussianModel.Varieties.Jets.ThickGraph
import Gln.GaussianModel.Varieties.Jets.GroundRing
import Gln.GaussianModel.Varieties.MarkedSpace.Divisor
import Gln.GaussianModel.Varieties.MarkedSpace.Defs
import Gln.GaussianModel.Ramanujan.Variety.Smooth.PerfectSheaves

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace GaussianVarieties.Jets
open RamanujanBound RamanujanBound.Variety MvPolynomial

variable {X : Variety Qbar} {S : Blocks} [e : Embedded X S]

theorem ideal_le_ker {F : Factor} {q : F.Var → Qbar} : (∀ f ∈ F.ideal, eval q f = 0) ↔ ∀ f ∈ F.eqs, aeval q f = 0 :=
  (Ideal.span_le (I := RingHom.ker (eval q))).trans (Set.forall_mem_image.trans (forall₂_congr fun f _ => (eval_map _ q f).congr_left))

variable (X) in
def ofCoords (q : ∀ i, (S.factor i).Coords) : X.Coords Qbar :=
  ⟨e.desc (aeval fun v : S.Var => (q v.1).1 v.2) (Blocks.ideal_le_ker fun i => by simpa using (q i).2.2), fun h =>
    have ⟨i, h⟩ := (@Embedded.irr_le_iff _ _ _ _ e _ (RingHom.ker_isPrime _)).1 h
    (q i).2.1 (funext fun j => by simpa [Embedded.system] using h j)⟩

theorem ofCoords_reduce (q f) : (ofCoords X q).eval (e.reduce f) = eval (fun v => (q v.1).1 v.2) f := by
  simp [ofCoords]

theorem ofCoords_system (q i) : (ofCoords X q).eval ∘ (e.system i).val = (q i).1 := funext fun j => by
  simp [Embedded.system, ofCoords_reduce]

theorem mon_regular (j v) : mon e j v ∈ nonZeroDivisors X.A := prod_mem fun i _ => pow_mem (mem_nonZeroDivisors_iff_right.2 <|
  e.surjective.forall.2 fun f z => e.reduce_eq_zero.2 <| Ideal.Quotient.eq_zero_iff_mem.1 <| Blocks.eq_zero_of_monomial (u := 1) (E := Pi.single ⟨i, j i⟩ 1) <| by
    simpa [Blocks.monomial, Pi.single_apply] using! Ideal.Quotient.eq_zero_iff_mem.2 (e.reduce_eq_zero.1 ((map_mul e.reduce f (.X ⟨i, j i⟩)).trans z))) _

variable (X) in
include e in
theorem reduced : IsReduced X.A := by
  refine ⟨fun f nil => ?_⟩
  obtain ⟨n, h⟩ := Mod.apply_mem_torsion (X.O.incl (⊥ : Ideal X.A).radical) (fun x f => by
    have := e.isSmooth.out x (by simp)
    have : IsRegularLocalRing x.Ring := RegularLocal.of_formallySmooth Qbar
    obtain ⟨s, z⟩ := (IsLocalization.map_eq_zero_iff x.ideal.primeCompl x.Ring f.1).1 (IsNilpotent.map f.2 _).eq_zero
    exact ⟨s, s.2, z⟩) ⟨f, nil⟩ (mon e 0 1) (e.irr_eq ▸ Ideal.prod_mem_prod fun _ _ => Ideal.subset_span ⟨0, (pow_one _).symm⟩)
  exact (pow_mem (mon_regular 0 1) n).1 f h

theorem eq_zero_of_eval {a : X.A} (h : ∀ q, (ofCoords X q).eval a = 0) : a = 0 := by
  have := reduced X
  obtain ⟨f, rfl⟩ := e.surjective a
  obtain ⟨n, m⟩ : (∏ i, .X ⟨i, 0⟩) * f ∈ (S.ideal Qbar).radical := (vanishingIdeal_zeroLocus_eq_radical (K := Qbar) _).le fun x z => by
    rw [map_mul, mul_eq_zero, or_iff_not_imp_left]
    intro n
    let q (i) : (S.factor i).Coords := ⟨fun j => x ⟨i, j⟩, fun q => n (by rw [map_prod]; exact Finset.prod_eq_zero (Finset.mem_univ i) (by simpa using congrFun q 0)),
      ideal_le_ker.1 fun g m => by simpa [eval_rename] using! z _ (Blocks.ideal_eq_iSup.ge (Ideal.mem_iSup_of_mem i (Ideal.mem_map_of_mem _ m)))⟩
    simpa [ofCoords_reduce, q] using h q
  exact (mon_regular 0 1).1 _ (IsNilpotent.eq_zero ⟨n, by simpa only [map_pow, map_mul, map_prod, mon, Pi.one_apply, pow_one] using! e.reduce_eq_zero.2 m⟩)

theorem reduce_rename (i f) : e.reduce (rename (Sigma.mk i) f) = aeval (e.system i).val f :=
  AlgHom.congr_fun (algHom_ext (by simp [Embedded.system]) : e.reduce.comp (rename (Sigma.mk i)) = aeval (e.system i).val) f

theorem aeval_mem_deg {i n} {f : MvPolynomial (S.factor i).Var Qbar} (h : f.IsHomogeneous n) : aeval (e.system i).val f ∈ X.deg (n • (e.system i).deg) :=
  X.O.mem_of_eq (Set.mem_of_eq_of_mem (comp_aeval_apply _ e.reduce f).symm (e.reduce_mem (S.aeval_mem_forms h))) (map_nsmul e.degree ..)

theorem aeval_ideal {i f} (h : f ∈ (S.factor i).ideal) : aeval (e.system i).val f = 0 :=
  (reduce_rename ..).symm.trans (e.reduce_eq_zero.2 (Blocks.ideal_eq_iSup.ge (Ideal.mem_iSup_of_mem i (Ideal.mem_map_of_mem _ h))))

end GaussianVarieties.Jets
