import Gln.Results.AllFields.WeilDeligne.Steps
import Gln.Results.Clauses.PadicHodgeTheory.PeriodRingComparison.Main
import Gln.Results.Clauses.GaloisRepresentations.WeightMonodromy.ConjugatePrimes
import Gln.Results.Clauses.EtaleCohomology.Automorphy.CommonIsobaricSum
import Gln.Reciprocity.AllWeights.PadicHodgeTheory.JannsenWeightMonodromy.PurityAlongEmbedding

set_option autoImplicit false

open NumberField Matrix ReciprocityAllWeights.EtaleCohomologyOfVarieties MainClauses.ArithmeticGeometry.WeightMonodromyEveryPrime.ConjugatePrimes

noncomputable section
namespace MainClauses.ArithmeticGeometry.Place
open LocalCorrespondence.LF (deg)

namespace Fontaine

section
variable {ℓ r : ℕ} [Fact ℓ.Prime] {K : PadicHodge.PadicCoeffField ℓ} {ρ ρ' : PadicHodge.Γ ℓ → GL (Fin r) (PadicAlgCl ℓ)}

theorem D_congr {B : Type} [CommRing B] [Algebra ℤ_[ℓ] B] (σ : PadicHodge.Γ ℓ → B →ₐ[ℤ_[ℓ]] B) (h : ∀ g ∈ K.fixingSubgroup, ρ' g = ρ g) :
    Ring.D σ K ρ' = Ring.D σ K ρ :=
  iInf_congr fun g => iInf_congr fun m => by rw [Ring.diagonalAction, Ring.diagonalAction, h g m]

theorem isRep {T} (h : ∀ g ∈ K.fixingSubgroup, ρ' g = T * ρ g * T⁻¹) (rep : Ring.IsRep K ρ) : Ring.IsRep K ρ' :=
  ⟨rep.finite, fun a ha b hb => by rw [h a ha, h b hb, h _ (mul_mem ha hb), rep.mul a ha b hb, conj_mul],
    (((continuousOn_const (c := T.val)).mul rep.continuous).mul (continuousOn_const (c := T⁻¹.val))).congr fun g m => congrArg Units.val (h g m)⟩

theorem by_one (h : ∀ g ∈ K.fixingSubgroup, ρ' g = ρ g) : ∀ g ∈ K.fixingSubgroup, ρ' g = 1 * ρ g * 1⁻¹ := fun g m => by
  rw [h g m, one_mul, inv_one, mul_one]
end

def conj {x : LocalCorrespondence.LF} {E : Type} [Field E] {n : ℕ} (T : GL (Fin n) E) (V : WeilDeligne x E n) : WeilDeligne x E n where
  ρ := (cj T).toMonoidHom.comp V.ρ
  N := cj T V.N
  smooth := (Set.ext fun w => map_eq_one_iff (cj T) (Function.LeftInverse.injective (cj_inv_cj₃ T)) : {w | cj T (V.ρ w) = 1} = {w | V.ρ w = 1}).symm.subst V.smooth
  nil := V.nil.map _
  rel w := by
    change cj T (V.ρ w) * _ = _ • (_ * cj T (V.ρ w))
    rw [← map_mul, ← map_mul, V.rel, matrixConjRingHom_smul]

end Fontaine
open Fontaine

theorem st_congr : St_congr := fun ℓ r _ K ρ ρ' =>
  ⟨fun h => ⟨isRep (by_one h), D_congr _ h, D_congr _ h, D_congr _ h⟩, fun T rep h D _ N same wd =>
    have := rep.finite
    ((Ring.functors ℓ r K ρ' (isRep h rep)).2.2.1.agrees _ _).2 (wd_congr ((Move.conj T h K.fixingSubgroup_isOpen).2 D N
      (((Ring.functors ℓ r K ρ rep).2.2.1.agrees _ _).1 wd)) fun g m i j d => (same g m i j d).symm)⟩

theorem st_conj : St_conj := by
  rintro C x ℓ r _ R R₁ T V h rep (⟨away, Φ, t, frob, add, cont, ne, eq⟩ | ⟨above, b, K, R', read, D, val, wd⟩)
  · refine ⟨conj T V, .inl ⟨away, Φ, t, frob, add, cont, ne, fun a s k => ?_⟩, T, T.inv_mul_cancel_right _, fun w => T.inv_mul_cancel_right _⟩
    refine (congrArg Units.val (h _)).trans ((congrArg (cj T) (eq a s k)).trans ?_)
    rw [map_mul, (V.nil.smul _).map_exp, matrixConjRingHom_smul]
    rfl
  · exact ⟨V, .inr ⟨above, b, K, fun g => T * R' g * T⁻¹, ⟨read.continuous, read.range, fun g s k => by rw [read.eq g s k, h]⟩, D, val,
      (C ℓ r K R' _).2 T (rep b K R' read) (fun _ _ => rfl) D D _ (fun _ _ _ _ _ => rfl) wd⟩, 1, (mul_one _).trans (one_mul _).symm,
      fun _ => (mul_one _).trans (one_mul _).symm⟩

theorem st_fontaine : St_fontaine := by
  intro Fl Rd C x M k _ u pt ℓ r _ R S along cont b K R' read
  obtain ⟨onto, into, degree, ext, flat⟩ := Fl x M _ pt
  obtain ⟨down, up, place⟩ := (Rd x ℓ r R).2 b K R' read
  obtain ⟨ind, hK⟩ := place M _ pt
  have he (z) : b.toRingHom.comp M.ι z = b (M.ι z) := rfl
  generalize b.toRingHom.comp M.ι = e at *
  obtain rfl : K = Ring.completion k e := hK
  obtain ⟨fix, rep₀, -, -, -, -, tie⟩ := (Ring.wordsAgree k ℓ r S cont).2 e
  obtain ⟨f, pos, -, weil, lift⟩ := exists_weil (x := WeilDeligneTheory.ptV k u) ind
  have same (g) (m : g ∈ (Ring.completion k e).fixingSubgroup) : R' g = ReciprocityAllWeights.LocalGlobalCompatibility.localRep S e g := by
    obtain ⟨s, hs⟩ := down g m
    obtain ⟨t, ht⟩ := Place.exists_lift (k := k) (g := PadicHodge.res e g) (fix.le m)
    refine (read.eq g s hs).trans ((along s t fun z => b.injective ?_).trans (Place.localRep_eq ht).symm)
    rw [hs, ← he, ← he, ← PadicHodge.res_spec, ← ht]
    rfl
  have res (g : PadicHodge.Γ ℓ) (w : x.W) (h : ∀ z, b (w.1.1 z) = g (b z)) : PadicHodge.res e g = (M.θ w).val :=
    AlgEquiv.ext fun z => e.injective (by rw [PadicHodge.res_spec, he, he, M.eq, h])
  have mem (g : PadicHodge.Γ ℓ) (w : x.W) (h : ∀ z, b (w.1.1 z) = g (b z)) : PadicHodge.res e g ∈ (WeilDeligneTheory.ptV k u).W := by
    obtain ⟨w', hw⟩ := into w
    rw [res g w h, ← hw]
    exact w'.2
  have below (g) (m : g ∈ (Ring.completion k e).fixingSubgroup) (i j) (d : Ring.HasDegree g i j) :
      ∃ w : x.W, (∀ z, b (w.1.1 z) = g (b z)) ∧ f * deg w = i - j := by
    obtain ⟨s, hs⟩ := down g m
    obtain ⟨w, hw⟩ := onto ⟨_, (weil g i j (fix.le m) d).1⟩
    have hw : PadicHodge.res e g = (M.θ w).val := hw
    obtain rfl := ext s w.1.1 fun z => b.injective (by rw [hs, ← M.eq, ← he, ← he, ← hw, PadicHodge.res_spec])
    exact ⟨w, hs, by rw [← (degree w).1, ← hw, (weil g i j (fix.le m) d).2]⟩
  have rep := ((C ℓ r _ _ R').1 same).1 rep₀
  have W := (Ring.functors ℓ r _ R' rep).2.2.1
  refine ⟨rep, same, fun V U fl => ?_, W.exists_iff.trans ⟨fun ⟨D, N, wd⟩ => ?_, fun ⟨V, D, _, wd⟩ => ⟨D, _, wd⟩⟩,
    fun V ⟨D, val, wd⟩ => ⟨fun V' ⟨D', val', wd'⟩ => ?_, (W.semistable _ _ wd).1.trans ⟨fun h w zero => ?_, fun h g m d => ?_⟩, (W.semistable _ _ wd).2⟩⟩
  · have val (g w h) : WeilDeligneTheory.subgroupExtendByZero₃ (fun w => U.ρ w) (PadicHodge.res e g) = V.ρ w := (WeilDeligneTheory.subgroupExtendByZero_of_mem₂ _ (mem g w h)).trans (fl.2 w _ (res g w h))
    refine .trans ⟨fun ⟨D, val', wd⟩ => (C ℓ r _ R' _).2 1 rep (by_one fun g m => (same g m).symm) D _ _ (fun g m i j d => ?_) (fl.1.symm.subst wd),
      fun wd => ⟨_, val, fl.1.subst ((C ℓ r _ _ R').2 1 rep₀ (by_one same) _ _ _ (fun _ _ _ _ _ => rfl) wd)⟩⟩ (tie u ind U).symm
    obtain ⟨w, h, -⟩ := below g m i j d
    exact (val g w h).trans (val' g w h).symm
  · obtain ⟨U, rfl, val, -⟩ := exists_wd (x := WeilDeligneTheory.ptV k u) ind ((congrArg (PadicHodge.IsWeilDeligneRepOf · R' D N) fix).mp ((W.agrees _ _).1 wd))
    obtain ⟨V, fl⟩ := (flat _ (Etale.nonempty_ringEquiv ℓ).some.toRingHom r).2 U
    exact ⟨V, D, fun g w h => (val g (mem g w h)).symm.trans (fl.2 w _ (res g w h)), fl.1.subst wd⟩
  · obtain ⟨X, hN, hD⟩ := W.unique _ _ _ _ wd wd'
    refine ⟨X, hN.symm, fun w => ?_⟩
    obtain ⟨g, m, h⟩ := up w.1.1
    obtain ⟨g', i, j, eq, d⟩ := lift _ (mem g w h)
    obtain rfl := ((PadicHodge.trans ℓ).inj e).1 eq
    rw [← val g' w h, ← val' g' w h]
    exact (hD g' m i j d).symm
  · obtain ⟨g, m, k⟩ := up w.1.1
    refine (val g w k).symm.trans (h g m (((PadicHodge.trans ℓ).ine _ e g ind).1 ?_))
    rw [res g w k]
    exact ((degree w).2.1 zero).1
  · obtain ⟨w, k, zero⟩ := below g m 0 0 d
    exact (val g w k).trans (h w ((mul_eq_zero.1 (zero.trans (sub_self _))).resolve_left (Int.natCast_ne_zero.2 pos.ne')))

end MainClauses.ArithmeticGeometry.Place
