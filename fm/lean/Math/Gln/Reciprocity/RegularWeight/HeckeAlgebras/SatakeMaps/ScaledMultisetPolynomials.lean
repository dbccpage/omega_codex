import Gln.Reciprocity.RegularWeight.Statements.LocalGlobalCompatibility.HeckeRingsGaloisPoints
import Gln.Reciprocity.RegularWeight.Algebra.CommutativeRings.UniversalResultant
import Gln.Reciprocity.RegularWeight.RepresentationTheory.Semisimple.BlockSums
import Gln.Functoriality.SmallRank.AutomorphicForms.MaassRamanujan.SatakeParameters
import Gln.Functoriality.SmallRank.LFunctions.RankinSelbergLocal.UnramifiedFactors
import Gln.Functoriality.SmallRank.AutomorphicForms.RankOne.Lemmas
import Gln.Reciprocity.RegularWeight.NumberFields.CMFields.ConjugatePlaces
import Gln.Reciprocity.RegularWeight.HeckeAlgebras.SatakeMaps.DoubleSumReindexing
import Gln.Functoriality.SmallRank.GaloisRepresentations.ConjugateSelfDual.HeckePolynomialLimits
import Gln.Reciprocity.RegularWeight.HeckeAlgebras.SatakeMaps.LocalHeckeOperators
import Gln.Reciprocity.RegularWeight.AutomorphicForms.GeneralLinearCohomology.Statements
import Gln.Reciprocity.RegularWeight.HeckeAlgebras.Satake.IwasawaCosets
import Gln.Reciprocity.RegularWeight.AutomorphicForms.GeneralLinearCohomology.StrongApproximation
section
open NumberField Polynomial
open AdelicSymplecticBasics (Pl Fv)
open CharactersWithLocalConditions WeilDeligneTheory
open AutomorphyLiftingStatement hiding Pl
noncomputable section
namespace WeightedShifting
namespace ElementarySymmetricSum
theorem esymm_cons {R : Type} [CommRing R] (a : R) (t : Multiset R) (k : ℕ) :
    (a ::ₘ t).esymm (k + 1) = t.esymm (k + 1) + a * t.esymm k := by
  simp [Multiset.esymm, Multiset.powersetCard_cons, Multiset.map_map, Multiset.prod_cons,
    Multiset.sum_map_mul_left]
theorem esymm_zero' {R : Type} [CommRing R] (k : ℕ) :
    (0 : Multiset R).esymm k = if k = 0 then 1 else 0 := by
  cases k with
  | zero => simp [Multiset.esymm, Multiset.powersetCard_zero_left]
  | succ k => simp [Multiset.esymm, Multiset.powersetCard_eq_empty _ (show Multiset.card (0 : Multiset R) < k + 1 by simp)]
theorem esymm_add {R : Type} [CommRing R] (s t : Multiset R) (k : ℕ) :
    (s + t).esymm k = ∑ x ∈ Finset.HasAntidiagonal.antidiagonal k, s.esymm x.1 * t.esymm x.2 := by
  induction s using Multiset.induction_on generalizing k with
  | empty =>
    rw [zero_add, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, Finset.sum_eq_single 0]
    · simp [esymm_zero']
    · intro i _ hi; simp [esymm_zero', hi]
    · intro h; simp at h
  | cons a s ih =>
    rw [Multiset.cons_add]
    cases k with
    | zero => simp [Multiset.esymm, Multiset.powersetCard_zero_left]
    | succ k =>
      have e0 : ∀ u : Multiset R, u.esymm 0 = 1 := fun u => by simp [Multiset.esymm, Multiset.powersetCard_zero_left]
      rw [esymm_cons, ih, ih, Finset.Nat.sum_antidiagonal_succ, Finset.Nat.sum_antidiagonal_succ]
      simp only [esymm_cons, e0, add_mul, Finset.sum_add_distrib, Finset.mul_sum, mul_assoc]
      ring
variable {F : Fld} [NumberField F] [IsCMField F]
theorem residueCard_cast_ne_zero₃ (w : Pl F) : (SymplecticTransfer.qv w : ℂ) ≠ 0 := by
  have h : Ideal.absNorm w.asIdeal ≠ 0 := by
    rw [Ne, Ideal.absNorm_eq_zero_iff]; exact w.ne_bot
  simpa [SymplecticTransfer.qv] using h
theorem hp_scale (w : Pl F) (N m c : ℕ) (h : N = m + 2 * c) (s : Multiset ℂ) :
    UnitaryTraceFormula.NormalizedHeckePolynomial N w s = UnitaryTraceFormula.NormalizedHeckePolynomial m w (s.map (· * (SymplecticTransfer.qv w : ℂ) ^ (c : ℤ))) := by
  subst h
  unfold UnitaryTraceFormula.NormalizedHeckePolynomial
  rw [Multiset.map_map]
  congr 1
  refine Multiset.map_congr rfl fun α _ => ?_
  have e : (((m + 2 * c : ℕ) : ℂ) - 1) / 2 = ((m : ℂ) - 1) / 2 + ((c : ℕ) : ℂ) := by push_cast; ring
  simp only [Function.comp]
  rw [e, Complex.cpow_add _ _ (residueCard_cast_ne_zero₃ w), Complex.cpow_natCast, zpow_natCast]
  ring
theorem hp_sum (w : Pl F) (a b : ℕ) (s₁ s₂ : Multiset ℂ) :
    UnitaryTraceFormula.NormalizedHeckePolynomial (2 * (a + b)) w (s₁ + s₂) = UnitaryTraceFormula.NormalizedHeckePolynomial (2 * a) w (s₁.map (· * (SymplecticTransfer.qv w : ℂ) ^ (b : ℤ))) *
      UnitaryTraceFormula.NormalizedHeckePolynomial (2 * b) w (s₂.map (· * (SymplecticTransfer.qv w : ℂ) ^ (a : ℤ))) := by
  have h1 := hp_scale w (2 * (a + b)) (2 * a) b (by ring) s₁
  have h2 := hp_scale w (2 * (a + b)) (2 * b) a (by ring) s₂
  rw [← h1, ← h2]
  unfold UnitaryTraceFormula.NormalizedHeckePolynomial
  rw [Multiset.map_add, Multiset.prod_add]
end ElementarySymmetricSum
end WeightedShifting
end
end
section
open NumberField MvPolynomial
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open CharactersWithLocalConditions WeilDeligneTheory
open AutomorphyLiftingStatement hiding Pl
noncomputable section
namespace WeightedShifting
namespace HeckePolynomialSumEvaluation
theorem sum_box (f : ℕ → ℕ → ℂ) (m n k : ℕ) (hf : ∀ i j, (m < i ∨ n < j) → f i j = 0) :
    ∑ i ∈ Finset.range (m + 1), ∑ j ∈ Finset.range (n + 1), (if i + j = k then f i j else 0) =
      ∑ x ∈ Finset.HasAntidiagonal.antidiagonal k, f x.1 x.2 := by
  rw [← Finset.sum_product' (f := fun i j => if i + j = k then f i j else 0), ← Finset.sum_filter]
  refine Finset.sum_subset (fun x hx => ?_) (fun x hx hn => ?_)
  · simp only [Finset.mem_filter] at hx
    exact Finset.HasAntidiagonal.mem_antidiagonal.2 hx.2
  · have h1 := Finset.HasAntidiagonal.mem_antidiagonal.1 hx
    refine hf _ _ ?_
    by_contra hc
    push_neg at hc
    exact hn (Finset.mem_filter.2 ⟨Finset.mem_product.2 ⟨Finset.mem_range.2 (by omega),
      Finset.mem_range.2 (by omega)⟩, h1⟩)
theorem esymm_big {s : Multiset ℂ} {k : ℕ} (h : Multiset.card s < k) : s.esymm k = 0 := by
  simp [Multiset.esymm, Multiset.powersetCard_eq_empty _ h]
theorem exp_id (a b i j : ℕ) (hi : i ≤ 2 * a) (hj : j ≤ 2 * b) :
    ((((b * i + a * j : ℕ) : ℤ) - ((i * j : ℕ) : ℤ) : ℤ) : ℂ) + ((i * (2 * a - i) : ℕ) : ℂ) / 2 +
      ((j * (2 * b - j) : ℕ) : ℂ) / 2 = (((i + j) * (2 * (a + b) - (i + j)) : ℕ) : ℂ) / 2 := by
  have h3 : i + j ≤ 2 * (a + b) := by omega
  push_cast [Nat.cast_sub hi, Nat.cast_sub hj, Nat.cast_sub h3]
  ring
variable {F : Fld} [NumberField F] [IsCMField F] {p : ℕ} [Fact p.Prime] (ι : Ql p ≃+* ℂ)
def toC : Ol p →+* ℂ := ι.toRingHom.comp (Ol p).subtype
theorem toComplex_apply₂ (x : Ol p) : toC ι x = ι (x : Ql p) := rfl
theorem toC_qu_eq_qv (w : Pl F) (hw : w ∉ UnitaryTraceFormula.ovP F p) : toC ι ((qu p w : (Ol p)ˣ) : Ol p) = (SymplecticTransfer.qv w : ℂ) := by
  rw [ResidueCardCoefficient.val_normUnit_eq_absNorm w hw, map_natCast]; simp [SymplecticTransfer.qv]
theorem toC_qu_zpow (w : Pl F) (hw : w ∉ UnitaryTraceFormula.ovP F p) (z : ℤ) :
    toC ι (((qu p w : (Ol p)ˣ) ^ z : (Ol p)ˣ) : Ol p) = (SymplecticTransfer.qv w : ℂ) ^ z := by
  have e : toC ι (((qu p w : (Ol p)ˣ) ^ z : (Ol p)ˣ) : Ol p) =
      ((Units.map (toC ι).toMonoidHom ((qu p w : (Ol p)ˣ) ^ z) : ℂˣ) : ℂ) := rfl
  rw [e, map_zpow, Units.val_zpow_eq_zpow_val, Units.coe_map]
  exact congrArg (· ^ z) (toC_qu_eq_qv ι w hw)
theorem toC_eval_tu_eq_ev {N : ℕ} {S : Finset (Pl F)} {lam : Pl F → Multiset ℂ} {bb : UnitaryTraceFormula.Ix N S → Ol p}
    (h : UnitaryTraceFormula.IsEv ι lam bb) (w : Pl F) (hw : w ∉ S ∧ cP w ≠ w) (k : ℕ) (hk : k ≤ N) :
    toC ι (MvPolynomial.eval bb (tu p N S w k)) = UnitaryTraceFormula.ev w N k (lam w) := by
  unfold tu
  by_cases k0 : k = 0
  · subst k0; simp [UnitaryTraceFormula.ev, Multiset.esymm, Multiset.powersetCard_zero_left]
  · rw [if_neg k0, dif_pos ⟨hw.1, hw.2, hk⟩, eval_X]
    exact (h (⟨w, hw.1, hw.2⟩, ⟨k, by omega⟩)).2
theorem card_eq {N : ℕ} {S : Finset (Pl F)} {lam : Pl F → Multiset ℂ} {bb : UnitaryTraceFormula.Ix N S → Ol p}
    (h : UnitaryTraceFormula.IsEv ι lam bb) (w : Pl F) (hw : w ∉ S ∧ cP w ≠ w) : Multiset.card (lam w) = N :=
  (h (⟨w, hw.1, hw.2⟩, 0)).1
theorem q_split (w : Pl F) (a b i j : ℕ) (hi : i ≤ 2 * a) (hj : j ≤ 2 * b) :
    (SymplecticTransfer.qv w : ℂ) ^ ((((i + j) * (2 * (a + b) - (i + j)) : ℕ) : ℂ) / 2) =
      (SymplecticTransfer.qv w : ℂ) ^ ((((b * i + a * j : ℕ) : ℤ) - ((i * j : ℕ) : ℤ) : ℤ)) *
        (SymplecticTransfer.qv w : ℂ) ^ (((i * (2 * a - i) : ℕ) : ℂ) / 2) * (SymplecticTransfer.qv w : ℂ) ^ (((j * (2 * b - j) : ℕ) : ℂ) / 2) := by
  rw [← exp_id a b i j hi hj, Complex.cpow_add _ _ (ElementarySymmetricSum.residueCard_cast_ne_zero₃ w), Complex.cpow_add _ _ (ElementarySymmetricSum.residueCard_cast_ne_zero₃ w),
    Complex.cpow_intCast]
theorem toC_eval_dlt_eq_ev_add (a b : ℕ) (S : Finset (Pl F)) (hS : UnitaryTraceFormula.ovP F p ⊆ S) (b₁ : UnitaryTraceFormula.Ix (2 * a) S → Ol p)
    (b₂ : UnitaryTraceFormula.Ix (2 * b) S → Ol p) (l₁ l₂ : Pl F → Multiset ℂ) (h1 : UnitaryTraceFormula.IsEv ι l₁ b₁) (h2 : UnitaryTraceFormula.IsEv ι l₂ b₂)
    (x : UnitaryTraceFormula.Ix (2 * (a + b)) S) :
    toC ι (MvPolynomial.eval (Sum.elim b₁ b₂) (ProductHeckeRing.dlt p a b S (X x))) =
      UnitaryTraceFormula.ev x.1.1 (2 * (a + b)) x.2 (l₁ x.1.1 + l₂ x.1.1) := by
  obtain ⟨⟨w, hw⟩, k⟩ := x
  have hwp : w ∉ UnitaryTraceFormula.ovP F p := fun h => hw.1 (hS h)
  have hk : (k : ℕ) ≤ 2 * (a + b) := Nat.lt_succ_iff.1 k.2
  set Q : ℂ := (SymplecticTransfer.qv w : ℂ) ^ ((((k : ℕ) * (2 * (a + b) - (k : ℕ)) : ℕ) : ℂ) / 2) with hQ
  have key : ∀ i ∈ Finset.range (2 * a + 1), ∀ j ∈ Finset.range (2 * b + 1),
      toC ι (MvPolynomial.eval (Sum.elim b₁ b₂) (if i + j = (k : ℕ) then
        C ((((qu p w : (Ol p)ˣ) ^ (((b * i + a * j : ℕ) : ℤ) - ((i * j : ℕ) : ℤ)) : (Ol p)ˣ) : Ol p)) *
          rename Sum.inl (tu p (2 * a) S w i) * rename Sum.inr (tu p (2 * b) S w j) else 0)) =
      if i + j = (k : ℕ) then Q * ((l₁ w).esymm i * (l₂ w).esymm j) else 0 := by
    intro i hi j hj
    have hi' : i ≤ 2 * a := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
    have hj' : j ≤ 2 * b := Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)
    split_ifs with hij
    · simp only [map_mul, eval_C, eval_rename, Sum.elim_comp_inl, Sum.elim_comp_inr]
      rw [toC_qu_zpow ι w hwp, toC_eval_tu_eq_ev ι h1 w ⟨hw.1, hw.2⟩ i hi', toC_eval_tu_eq_ev ι h2 w ⟨hw.1, hw.2⟩ j hj', hQ, ← hij,
        q_split w a b i j hi' hj']
      unfold UnitaryTraceFormula.ev
      ring
    · simp
  simp only [ProductHeckeRing.dlt, aeval_X, map_sum]
  rw [Finset.sum_congr rfl fun i hi => Finset.sum_congr rfl fun j hj => key i hi j hj]
  unfold UnitaryTraceFormula.ev
  rw [ElementarySymmetricSum.esymm_add, Finset.mul_sum, sum_box (fun i j => Q * ((l₁ w).esymm i * (l₂ w).esymm j))]
  intro i j hij
  rcases hij with hij | hij
  · rw [esymm_big (by rw [card_eq ι h1 w ⟨hw.1, hw.2⟩]; exact hij)]; ring
  · rw [esymm_big (s := l₂ w) (by rw [card_eq ι h2 w ⟨hw.1, hw.2⟩]; exact hij)]; ring
end HeckePolynomialSumEvaluation
end WeightedShifting
end
end
section
open NumberField MvPolynomial
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open CharactersWithLocalConditions WeilDeligneTheory
open AutomorphyLiftingStatement hiding Pl
noncomputable section
namespace WeightedShifting
namespace PointSumExistence
theorem exists_sum {F : Fld} [NumberField F] [IsCMField F] {p : ℕ} [Fact p.Prime] {ι : Ql p ≃+* ℂ} {E₀ : Fld}
    {S : Set (Pl F)} {l₁ l₂ L : Pl F → Multiset ℂ} (N m n : ℕ) (h : m + n = N) {r₁ : Rep m (Ol p)}
    {r₂ : Rep n (Ol p)} (h1 : UnitaryTraceFormula.AtS ι E₀ S l₁ r₁) (h2 : UnitaryTraceFormula.AtS ι E₀ S l₂ r₂)
    (hL : ∀ w, UnitaryTraceFormula.NormalizedHeckePolynomial N w (L w) = UnitaryTraceFormula.NormalizedHeckePolynomial m w (l₁ w) * UnitaryTraceFormula.NormalizedHeckePolynomial n w (l₂ w)) : ∃ r : Rep N (Ol p), UnitaryTraceFormula.AtS ι E₀ S L r := by
  subst h
  exact ⟨_, BlockSumRepresentations.atS_blockSum h1 h2 hL⟩
theorem ptSum_of (hc : CyclotomicTwistStatements.Cyc) : PtSum := by
  intro F _ _ p _ ι E₀ a b S ha hb hS hp x₁ x₂
  obtain ⟨c₁, hc₁, fc₁⟩ := hc F p ι (b : ℤ)
  obtain ⟨c₂, hc₂, fc₂⟩ := hc F p ι (a : ℤ)
  obtain ⟨r₁, h₁⟩ := GaloisTwist₂.twist F p ι E₀ (2 * a) (S : Set (Pl F)) x₁.lam (fun w => (SymplecticTransfer.qv w : ℂ) ^ (b : ℤ))
    x₁.r c₁ x₁.at' hc₁ (fun w v hw _ => fc₁ w v (fun h => hw (hp h)))
  obtain ⟨r₂, h₂⟩ := GaloisTwist₂.twist F p ι E₀ (2 * b) (S : Set (Pl F)) x₂.lam (fun w => (SymplecticTransfer.qv w : ℂ) ^ (a : ℤ))
    x₂.r c₂ x₂.at' hc₂ (fun w v hw _ => fc₂ w v (fun h => hw (hp h)))
  obtain ⟨r, hr⟩ := PointSumExistence.exists_sum (L := fun w => x₁.lam w + x₂.lam w) (2 * (a + b)) (2 * a) (2 * b)
    (by ring) h₁ h₂ (fun w => ElementarySymmetricSum.hp_sum w a b _ _)
  refine ⟨⟨fun i => MvPolynomial.eval (Sum.elim x₁.b x₂.b) (ProductHeckeRing.dlt p a b S (X i)),
    fun w => x₁.lam w + x₂.lam w, r, fun x => ⟨?_, HeckePolynomialSumEvaluation.toC_eval_dlt_eq_ev_add ι a b S hp x₁.b x₂.b x₁.lam x₂.lam x₁.ev x₂.ev x⟩,
    hr⟩, fun i => rfl⟩
  rw [Multiset.card_add, HeckePolynomialSumEvaluation.card_eq ι x₁.ev x.1.1 x.1.2, HeckePolynomialSumEvaluation.card_eq ι x₂.ev x.1.1 x.1.2]
  ring
end PointSumExistence
theorem PointSum₂.ptSum_holds : PtSum := PointSumExistence.ptSum_of InverseCyclotomicCharacter.cyc
end WeightedShifting
end
end
section
open NumberField
noncomputable section
namespace WeightedShifting
namespace SatakeParabolicCompatibility

theorem sat_par : GaloisOfStatements.SatPar := by
  intro F _ _ n P w s
  obtain ⟨α, h⟩ := RankinSelbergTheory.hecke_ex (LocalCoefficients.locF_holds F n P w).1.1 s
  have e : AutomorphicTensorProduct.sat (P.loc w) = AutomorphicRepresentationsGL.ms α := AutomorphicTensorProduct.sat_of_hecke h
  obtain ⟨-, z, -, hz⟩ := h
  rw [e]
  refine ⟨by simp [AutomorphicRepresentationsGL.ms], fun hm => ?_⟩
  obtain ⟨a, -, ha⟩ := Multiset.mem_map.1 hm
  rw [hz a] at ha
  have hq : (SymplecticTransfer.qv w : ℂ) ≠ 0 := by
    have := SymplecticTransfer.residueCard_pos₃ w
    exact_mod_cast this.ne'
  exact (Complex.cpow_eq_zero_iff _ _).not.2 (fun c => hq c.1) ha

end SatakeParabolicCompatibility
end WeightedShifting
end
end
section
open Polynomial
open scoped Classical
noncomputable section
namespace WeightedShifting
namespace GeneratorPolynomialBaseChange

theorem roots_fin (s : Multiset ℂ) : ∃ α : Fin s.card → ℂ, (∀ i, α i ∈ s) ∧
    ∏ i, (X - C (α i)) = (s.map fun a => X - C a).prod := by
  have hl : s.toList.length = s.card := Multiset.length_toList s
  refine ⟨fun i => s.toList.get (Fin.cast hl.symm i), fun i => Multiset.mem_toList.1 (List.get_mem _ _), ?_⟩
  rw [← Fintype.prod_equiv (finCongr hl) (fun i : Fin s.toList.length => X - C (s.toList.get i)) _
    (fun i => by simp)]
  refine (Fin.prod_univ_fun_getElem s.toList (fun a : ℂ => X - C a)).trans ?_
  conv_rhs => rw [← Multiset.coe_toList s]
  rw [Multiset.map_coe, Multiset.prod_coe]

theorem pres_ne (q : ℕ) (t : ℕ → ℂ) (s : Multiset ℂ)
    (h : UnitarySimilitudeShimura.hpoly s.card q t = (s.map fun a => X - C a).prod)
    (hne : ∀ x ∈ s, ∀ y ∈ s, (q : ℂ) * x ≠ y) : MvPolynomial.aeval t (UnitarySimilitudeShimura.CC.Pres s.card q) ≠ 0 := by
  obtain ⟨α, hα, he⟩ := roots_fin s
  rw [UnitarySimilitudeShimura.CC.Pres_eig q t α (h.trans he.symm)]
  exact Finset.prod_ne_zero_iff.2 fun i _ => Finset.prod_ne_zero_iff.2 fun j _ =>
    sub_ne_zero.2 (hne _ (hα i) _ (hα j))

theorem aeval_map {A B : Type} [CommRing A] [CommRing B] (f : A →+* B) (t : ℕ → A) (P : MvPolynomial ℕ ℤ) :
    f (MvPolynomial.aeval t P) = MvPolynomial.aeval (f ∘ t) P := by
  rw [MvPolynomial.aeval_def, MvPolynomial.hom_eval₂, MvPolynomial.aeval_def]
  congr 1
  exact RingHom.ext_int _ _

theorem genN_map {A B : Type} [CommRing A] [CommRing B] (f : A →+* B) (N ℓ : ℕ) (t : ℕ → A) :
    f (heckeResultantGenericElement N ℓ t) = heckeResultantGenericElement N ℓ (f ∘ t) := by
  simp only [heckeResultantGenericElement, map_mul, map_prod, map_sub, map_pow, map_natCast, map_one, aeval_map]

end GeneratorPolynomialBaseChange
end WeightedShifting
end
end
section
open NumberField MvPolynomial Filter
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open CharactersWithLocalConditions WeilDeligneTheory
open AutomorphyLiftingStatement hiding Pl
set_option linter.unusedVariables false
noncomputable section
namespace WeightedShifting
namespace PlaceEigenvalueEvaluation
open GaloisOfStatements

theorem satake_heckeValue_eq_eigenvalue (hSE : SatEv) {F : Fld} [NumberField F] [IsCMField F] {p : ℕ} [Fact p.Prime] (ι : Ql p ≃+* ℂ)
    {n : ℕ} (P : AutomorphicRepresentationsGL.Cusp F (Fin n)) {S : Finset (Pl F)} (hn : 0 < n) (hS : ∀ w ∈ S, cP w ≠ w ∧ cP w ∈ S)
    (hp : UnitaryTraceFormula.ovP F p ⊆ S) (hSph : ∀ w ∉ S, (P.loc w).Sph) (j : ℤ) {w : Pl F} (hw : w ∉ S) (hc : cP w ≠ w)
    (i : ℕ) (hi : i ≤ 2 * n) :
    ι (thP p ι n S P (siegelSatake p n S j (tu p (2 * n) S w i))) = UnitaryTraceFormula.ev w (2 * n) i (doubledSatakeMultiset n P j w) := by
  by_cases h0 : i = 0
  · subst h0; simp [tu, UnitaryTraceFormula.ev, Multiset.esymm]
  · have e : tu p (2 * n) S w i = X (⟨⟨w, hw, hc⟩, ⟨i, by omega⟩⟩ : UnitaryTraceFormula.Ix (2 * n) S) := by
      simp [tu, h0, hw, hc, hi]
    rw [e, hSE F p ι n P S j hn hS hp hSph]

theorem qw_eq_and_qv_eq_ell {F : Fld} [NumberField F] [IsCMField F] {ℓ : ℕ} (hspl : MiddleDegreeVanishing.SplitsCompletelyIn F ℓ) {w : Pl F}
    (hw : (ℓ : 𝓞 F) ∈ w.asIdeal) : UnitarySimilitudeShimura.qw w = ℓ ∧ (SymplecticTransfer.qv w : ℝ) = ℓ := by
  have hqw : UnitarySimilitudeShimura.qw w = ℓ := (hspl w hw).1
  refine ⟨hqw, ?_⟩
  have := UnitarySimilitudeShimura.HeckePolynomialTransfer.residueCard_cast_eq₂ w
  rw [hqw] at this
  exact_mod_cast this.symm

theorem place_ev (hSE : SatEv) (hSP : SatPar) {F : Fld} [NumberField F] [IsCMField F] {p : ℕ} [Fact p.Prime]
    (ι : Ql p ≃+* ℂ) {n : ℕ} (P : AutomorphicRepresentationsGL.Cusp F (Fin n)) {S : Finset (Pl F)} (ℓ : ℕ) (hn : 0 < n)
    (hS : ∀ w ∈ S, cP w ≠ w ∧ cP w ∈ S) (hp : UnitaryTraceFormula.ovP F p ⊆ S) (hSph : ∀ w ∉ S, (P.loc w).Sph) (hℓ : ℓ.Prime)
    (hspl : MiddleDegreeVanishing.SplitsCompletelyIn F ℓ) (hℓS : ∀ w ∈ S, (ℓ : 𝓞 F) ∉ w.asIdeal) (σ : ℝ)
    (hσ : ∀ w, (P.loc w).Sph → ∀ z ∈ AutomorphicTensorProduct.sat (P.loc w), ‖z‖ = (SymplecticTransfer.qv w : ℝ) ^ σ) {w : Pl F}
    (hw : (ℓ : 𝓞 F) ∈ w.asIdeal) :
    ∀ᶠ j : ℤ in atTop, thP p ι n S P (siegelSatake p n S j (heckeResultantGenericElement (2 * n) ℓ (tu p (2 * n) S w))) ≠ 0 := by
  have hwS : w ∉ S := fun h => hℓS w h hw
  have hc : cP w ≠ w := AutomorphicCohomology.splitC_ne F ℓ hℓ hspl w hw
  have hcS : cP w ∉ S := TwistedSatakeMultiset.cP_not_mem₂ hS hwS
  obtain ⟨hqw, hq⟩ := qw_eq_and_qv_eq_ell hspl hw
  have hℓ1 : 1 < ℓ := hℓ.one_lt
  have hq1 : (1 : ℝ) < SymplecticTransfer.qv w := by rw [hq]; exact_mod_cast hℓ1
  have hq0 : (0 : ℝ) < SymplecticTransfer.qv w := by linarith
  have ha : 0 < (SymplecticTransfer.qv w : ℝ) ^ σ := Real.rpow_pos_of_pos hq0 σ
  have hb : 0 < (SymplecticTransfer.qv (cP w) : ℝ) ^ σ := by rw [UnitaryLift.residueCard_conjPlace₅]; exact ha
  have hℓa : (0 : ℝ) < ℓ * (SymplecticTransfer.qv w : ℝ) ^ σ * (SymplecticTransfer.qv (cP w) : ℝ) ^ σ := by
    have : (0 : ℝ) < ℓ := by exact_mod_cast hℓ.pos
    positivity
  filter_upwards [EigenvalueNormLowerBound.ev_big _ hq1 n 1,
    EigenvalueNormLowerBound.ev_big _ hq1 n (1 / (ℓ * (SymplecticTransfer.qv w : ℝ) ^ σ * (SymplecticTransfer.qv (cP w) : ℝ) ^ σ)),
    EigenvalueNormLowerBound.ev_big _ hq1 n (ℓ / ((SymplecticTransfer.qv w : ℝ) ^ σ * (SymplecticTransfer.qv (cP w) : ℝ) ^ σ))] with j h1 h2 h3
  intro h0
  have hcard : (doubledSatakeMultiset n P j w).card = 2 * n := TwistedSatakeMultiset.card_doubledSatakeMultiset hSP P hS hSph j hwS
  have key := congrArg ι h0
  rw [map_zero] at key
  have e1 := GeneratorPolynomialBaseChange.genN_map ((ι : Ql p →+* ℂ).comp ((thP p ι n S P).comp (siegelSatake p n S j)).toRingHom) (2 * n) ℓ
    (tu p (2 * n) S w)
  simp only [RingHom.coe_comp, Function.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
    AlgHom.coe_comp] at e1
  rw [e1, heckeResultantGenericElement, mul_eq_zero] at key
  rcases key with k | k
  · obtain ⟨i, hi, hz⟩ := Finset.prod_eq_zero_iff.1 k
    have hi1 : 1 ≤ i := (Finset.mem_Icc.1 hi).1
    have h' : (ℓ : ℂ) ^ i = 1 := sub_eq_zero.1 hz
    have h'' : ℓ ^ i = 1 := by exact_mod_cast h'
    exact (Nat.one_lt_pow (by omega) hℓ1).ne' h''
  · set t : ℕ → ℂ := fun i => ι (thP p ι n S P (siegelSatake p n S j (tu p (2 * n) S w i))) with ht
    have hHP := UnitaryTraceFormula.HeckePolynomialLimits.HP_eq w hcard (t := t) (fun i hi => satake_heckeValue_eq_eigenvalue hSE ι P hn hS hp hSph j hwS hc i hi)
    set Λ' := (doubledSatakeMultiset n P j w).map (fun α => (SymplecticTransfer.qv w : ℂ) ^ ((((2 * n : ℕ) : ℂ) - 1) / 2) * α) with hΛ'
    have hc' : Λ'.card = 2 * n := by rw [hΛ', Multiset.card_map, hcard]
    have hHP' : UnitarySimilitudeShimura.hpoly Λ'.card ℓ t = (Λ'.map fun a => Polynomial.X - Polynomial.C a).prod := by
      rw [hc', ← hqw, ← hHP, hΛ', Multiset.map_map]; rfl
    refine GeneratorPolynomialBaseChange.pres_ne ℓ t Λ' hHP' ?_ (by rw [hc']; exact k)
    have hR := EigenvalueNormLowerBound.norm_c _ hq0 n j
    have hsep := EigenvalueNormLowerBound.sep (s := AutomorphicTensorProduct.sat (P.loc w)) (s' := AutomorphicTensorProduct.sat (P.loc (cP w))) ℓ hℓ1 ha hb
      (hσ w (hSph w hwS)) (hσ (cP w) (hSph _ hcS)) ((SymplecticTransfer.qv w : ℂ) ^ ((n : ℂ) / 2 + (j : ℂ)))
      (by rw [hR]; exact h1.le)
      (by
        have := (div_lt_iff₀ hℓa).1 h2
        rw [hR]
        linarith [this, mul_comm ((SymplecticTransfer.qv w : ℝ) ^ ((n : ℝ) / 2 + (j : ℝ)))
          (ℓ * (SymplecticTransfer.qv w : ℝ) ^ σ * (SymplecticTransfer.qv (cP w) : ℝ) ^ σ)])
      (by
        have hab : (0 : ℝ) < (SymplecticTransfer.qv w : ℝ) ^ σ * (SymplecticTransfer.qv (cP w) : ℝ) ^ σ := by positivity
        have := (div_lt_iff₀ hab).1 h3
        rw [hR]
        linarith [this, mul_comm ((SymplecticTransfer.qv w : ℝ) ^ ((n : ℝ) / 2 + (j : ℝ)))
          ((SymplecticTransfer.qv w : ℝ) ^ σ * (SymplecticTransfer.qv (cP w) : ℝ) ^ σ)])
    have eL : doubledSatakeMultiset n P j w = (AutomorphicTensorProduct.sat (P.loc w)).map (· * (SymplecticTransfer.qv w : ℂ) ^ ((n : ℂ) / 2 + (j : ℂ))) +
        ((AutomorphicTensorProduct.sat (P.loc (cP w))).map (·⁻¹)).map (· * ((SymplecticTransfer.qv w : ℂ) ^ ((n : ℂ) / 2 + (j : ℂ)))⁻¹) := by
      simp only [doubledSatakeMultiset, Complex.cpow_neg]
    intro x hx y hy hxy
    rw [hΛ'] at hx hy
    obtain ⟨x0, hx0, rfl⟩ := Multiset.mem_map.1 hx
    obtain ⟨y0, hy0, rfl⟩ := Multiset.mem_map.1 hy
    have hk : (SymplecticTransfer.qv w : ℂ) ^ ((((2 * n : ℕ) : ℂ) - 1) / 2) ≠ 0 := by
      rw [Ne, Complex.cpow_eq_zero_iff]
      exact fun h => (Complex.ofReal_ne_zero.2 hq0.ne') h.1
    rw [eL] at hx0 hy0
    exact hsep x0 hx0 y0 hy0 (mul_left_cancel₀ hk (by rw [← hxy]; ring))

end PlaceEigenvalueEvaluation
end WeightedShifting
end
end
section
open NumberField Polynomial
open AdelicSymplecticBasics (Pl Fv)
open CharactersWithLocalConditions WeilDeligneTheory
open AutomorphyLiftingStatement hiding Pl
noncomputable section
namespace WeightedShifting.CyclotomicTwistCore
open FrobeniusTracePolynomial

theorem core_holds : CyclotomicTwistStatements.Core := by
  intro hDiv hP F _ _ p _ ι E₀ N S a b z s hB hN hS hab hs hz hR
  have hR' : ∀ i, ∃ R : Rep (2 * N) (Ol p), IsRep (Gal F) R ∧ (i ≤ 2 * N + 1 →
      UnitaryTraceFormula.AtS ι E₀ (S : Set (Pl F)) (fun w => a w + (b w).map (· * z w ^ i)) R) := fun i => by
    by_cases hi : i ≤ 2 * N + 1
    · obtain ⟨R, h⟩ := hR i hi
      exact ⟨R, h.1, fun _ => h⟩
    · refine ⟨1, ⟨fun _ _ _ _ => by simp, ?_⟩, fun h => absurd h hi⟩
      exact (continuousOn_const (c := (1 : Matrix (Fin (2 * N)) (Fin (2 * N)) (Ql p)))).congr
        fun g _ => by simp [AutomorphyLiftingStatement.gen]
  choose R hRr hRa using hR'
  have h0 : 0 ≤ 2 * N + 1 := Nat.zero_le _
  obtain ⟨a', b', A, B, -, sA, -, htr, ⟨I, P, hPI, hI⟩, -⟩ := hDiv (Ql p) ↥(Gal F) (2 * N) (chr hs)
    (fun i => AutomorphicRepresentationsGL.GaloisRepresentationBasics.toH (hom_gen (hRr i)))
    (fun e he h1 => by
      obtain ⟨_, w, v, φ, ⟨hw, hsp⟩, hφ, rfl⟩ := DenseFrobeniusTraceRelation.dn_ne hB S
      have := congrArg (fun f => ((f ⟨φ⁻¹, inv_mem hφ.1⟩ : (Ql p)ˣ) : Ql p)) h1
      simp only [MonoidHom.pow_apply, MonoidHom.one_apply, Units.val_pow_eq_pow_val, Units.val_one,
        chr_val hs] at this
      have := congrArg ι this
      rw [map_pow, UnitaryTraceFormula.HeckePolynomialLimits.character_inv_frobenius_eq ι (hz w v hw hsp) hφ, map_one] at this
      exact (hab w hw).2.2.2.2 e he this)
    (fun i hi U hU => ((hRa i hi).2.1 U fun g hg => hU ⟨g, hg⟩).imp fun _ h => ⟨fun g => h.1 g g.2, h.2⟩)
    (fun i hi g => by
      rw [chr_val hs]
      exact DenseFrobeniusTraceRelation.rel ι hB hs hz (R := R) (fun j hj => hRa j hj) hi g g.2)
  have hA : ∀ i ≤ 2 * N + 1, ∀ g : ↥(Gal F),
      (AutomorphyLiftingStatement.gen (R i) (g : G)).val.trace = (A g).trace + (AutomorphyLiftingStatement.gen s (g : G)).val 0 0 ^ i * (B g).trace :=
    fun i hi g => by rw [← chr_val hs]; exact htr i hi g
  have hF := fun (w : Pl F) (v : UnitarySimilitudeShimura.Over F w) (hw : w ∉ S) (hsp : UnitarySimilitudeShimura.SplitE E₀ w) (φ : G)
      (hφ : IsFrob F v.P φ) =>
    FrobeniusCharpolyRoots.frobA ι hs hz (fun j hj => hRa j hj) hA hP v hw hsp (hab w hw).2.2.1 (hab w hw).2.2.2.2 hφ
  have ha' : a' = N := by
    obtain ⟨_, w, v, φ, ⟨hw, hsp⟩, hφ, rfl⟩ := DenseFrobeniusTraceRelation.dn_ne hB S
    obtain ⟨Ms, hM⟩ := ex_pol (A ⟨φ⁻¹, inv_mem hφ.1⟩)
    have e := hF w v hw hsp φ hφ
    rw [hM, UnitarySimilitudeShimura.SemisimpleMatrixFamilies.pol_map] at e
    have e2 := congrArg Multiset.card (AutomorphicRepresentationsGL.GaloisRepresentationBasics.pol_inj e)
    rw [Multiset.card_map, Multiset.card_map, (hab w hw).1] at e2
    rw [← AutomorphicRepresentationsGL.GaloisRepresentationBasics.pol_card hM, e2]
  subst ha'
  exact TwistedSummandConstruction.build ι sA (hRr 0) (fun w v hw hsp => ((hRa 0 h0).2.2 w v hw hsp).1) hPI hI
    (fun w v hw hsp φ hφ => hF w v hw hsp φ hφ)

end WeightedShifting.CyclotomicTwistCore

namespace WeightedShifting
theorem divGal_closed : DivGal := divGal_holds CyclotomicTwistCore.core_holds
end WeightedShifting
end
end
section
open NumberField
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open CharactersWithLocalConditions WeilDeligneTheory
open AutomorphyLiftingStatement hiding Pl
open ArithmeticGroupCohomology (Level GLa GLq rationalToAdelicGL₅ localToAdelicGL localComponentGL prodGL)
set_option linter.unusedVariables false
open scoped Classical
noncomputable section
namespace WeightedShifting
namespace UnipotentCoordinateStatements
def IsBlk {F : Fld} [NumberField F] {a b : ℕ} {S : Finset (Pl F)} {m : Pl F → ℕ} {σ : Finset ℕ}
    (π : ↥(faceCongruenceSubgroup a b S m σ) →* ↥(cong a S m) × ↥(cong b S m ⊓ AutomorphicCohomology.standardParabolic F b σ)) : Prop :=
  ∀ γ, ((π γ).1.1.val = fun i j => γ.1.val (Fin.castAdd b i) (Fin.castAdd b j)) ∧
    (π γ).2.1.val = fun i j => γ.1.val (Fin.natAdd a i) (Fin.natAdd a j)
abbrev ParabolicLevelFullAtS {F : Fld} [NumberField F] (p : ℕ) [Fact p.Prime] (a b : ℕ) (S : Finset (Pl F)) : Subgroup (AutomorphicCohomology.parJ (AutomorphicRepresentationsGL.FiniteAdeles₄ F) (a + b) a) :=
  (hyperspecialAwayLevel p (a + b) S).K.comap (AutomorphicCohomology.parJ (AutomorphicRepresentationsGL.FiniteAdeles₄ F) (a + b) a).subtype
def Blk : Prop := ∀ (F : Fld) [NumberField F] [IsCMField F] (a b : ℕ) (S : Finset (Pl F)) (m : Pl F → ℕ) (σ : Finset ℕ),
  ∃ π : ↥(faceCongruenceSubgroup a b S m σ) →* ↥(cong a S m) × ↥(cong b S m ⊓ AutomorphicCohomology.standardParabolic F b σ), IsBlk π ∧ Function.Surjective π
def UpperRightBlockCoordsModPrimePowLattice : Prop := ∀ (F : Fld) [NumberField F] [IsCMField F] (p : ℕ) [Fact p.Prime] (a b k : ℕ) (S : Finset (Pl F))
  (m : Pl F → ℕ) (σ : Finset ℕ) (ιP : ↥(faceCongruenceSubgroup a b S m σ) →* AutomorphicCohomology.parJ (AutomorphicRepresentationsGL.FiniteAdeles₄ F) (a + b) a)
  (π : ↥(faceCongruenceSubgroup a b S m σ) →* ↥(cong a S m) × ↥(cong b S m ⊓ AutomorphicCohomology.standardParabolic F b σ)), 0 < a → 0 < b → 0 < k →
  (∀ w ∈ S, cP w ≠ w ∧ cP w ∈ S) → UnitaryTraceFormula.ovP F p ⊆ S → (∀ w ∈ UnitaryTraceFormula.ovP F p, k * Module.finrank ℚ F ≤ m w) →
  (∀ γ, (ιP γ).1 = rationalToAdelicGL₅ F (a + b) γ.1) → IsBlk π →
  ∃ y : ↥(faceCongruenceSubgroup a b S m σ) → Fin (a * b * Module.finrank ℚ F) → ZMod (p ^ k), (∀ g h, y (g * h) = y g + y h) ∧
    HasLatticeOfIndexPrimeTo p (ZMod (p ^ k)) π.ker y ∧ ∀ g, HasLatticeOfIndexPrimeTo p (ZMod (p ^ k)) (π.ker ⊓ ArithmeticGroupCohomology.stabAt ιP (ParabolicLevelFullAtS p a b S) g) y
def Dense : Prop := ∀ (F : Fld) [NumberField F] [IsCMField F] (p : ℕ) [Fact p.Prime] (a b : ℕ) (S : Finset (Pl F))
  (m : Pl F → ℕ) (σ : Finset ℕ) (pj : AutomorphicCohomology.parJ (AutomorphicRepresentationsGL.FiniteAdeles₄ F) (a + b) a →* GLa F a × GLa F b)
  (ιP : ↥(faceCongruenceSubgroup a b S m σ) →* AutomorphicCohomology.parJ (AutomorphicRepresentationsGL.FiniteAdeles₄ F) (a + b) a)
  (π : ↥(faceCongruenceSubgroup a b S m σ) →* ↥(cong a S m) × ↥(cong b S m ⊓ AutomorphicCohomology.standardParabolic F b σ)), 0 < a → 0 < b →
  UnitaryTraceFormula.ovP F p ⊆ S → AutomorphicCohomology.ParabolicLevelStatements.IsLeviProjection a b pj → (∀ γ, (ιP γ).1 = rationalToAdelicGL₅ F (a + b) γ.1) → IsBlk π →
  ∀ g, ∀ x ∈ pj.ker, ∃ γ ∈ π.ker, g⁻¹ * ((ιP γ)⁻¹ * x) * g ∈ ParabolicLevelFullAtS p a b S
abbrev Sm {F : Fld} [NumberField F] (w : Pl F) (e : ℕ) (x : F) : Prop :=
  ‖AutomorphicRepresentationsGL.ev w (algebraMap F (AutomorphicRepresentationsGL.FiniteAdeles₄ F) x)‖ ≤ (SymplecticTransfer.qv w)⁻¹ ^ e
def InIntegralDivisibleLattice {F : Fld} [NumberField F] (p : ℕ) {a b : ℕ} (m : Pl F → ℕ) (X : Matrix (Fin a) (Fin b) F) : Prop :=
  ∀ i j, (∀ w, Sm w 0 (X i j)) ∧ ∀ w ∈ UnitaryTraceFormula.ovP F p, Sm w (m w) (X i j)
def LatticeCoordinatesAdditive : Prop := ∀ (F : Fld) [NumberField F] [IsCMField F] (p : ℕ) [Fact p.Prime] (a b k : ℕ) (m : Pl F → ℕ), 0 < k →
  (∀ w ∈ UnitaryTraceFormula.ovP F p, k * Module.finrank ℚ F ≤ m w) →
  ∃ c : Matrix (Fin a) (Fin b) F → Fin (a * b * Module.finrank ℚ F) → ZMod (p ^ k),
    (∀ X X' Z : Matrix (Fin a) (Fin b) F,
      (∀ i j, ∀ w ∈ UnitaryTraceFormula.ovP F p, Sm w (m w) (X i j) ∧ Sm w (m w) (X' i j) ∧ Sm w (2 * m w) (Z i j)) →
      c (X + X' + Z) = c X + c X') ∧
    ∀ (L : AddSubgroup (Matrix (Fin a) (Fin b) F)) (s : ℕ), s.Coprime p → (∀ X ∈ L, InIntegralDivisibleLattice p m X) →
      (∀ X, InIntegralDivisibleLattice p m X → s • X ∈ L) →
      ∃ (e : (Fin (a * b * Module.finrank ℚ F) → ℤ) ≃+ L)
        (B : Module.Basis (Fin (a * b * Module.finrank ℚ F)) (ZMod (p ^ k)) (Fin (a * b * Module.finrank ℚ F) → ZMod (p ^ k))),
        ∀ i, B i = c (e (Pi.single i 1))
def CoprimeDenominatorClearing : Prop := ∀ (F : Fld) [NumberField F] [IsCMField F] (p : ℕ) [Fact p.Prime] (S : Finset (Pl F)), UnitaryTraceFormula.ovP F p ⊆ S →
  ∀ (m : Pl F → ℕ) (x : AutomorphicRepresentationsGL.FiniteAdeles₄ F), ∃ n : ℕ, n ≠ 0 ∧ n.Coprime p ∧ (∀ w ∉ S, ‖(n : Fv F w) * AutomorphicRepresentationsGL.ev w x‖ ≤ 1) ∧
    ∀ w ∈ S, w ∉ UnitaryTraceFormula.ovP F p → ‖(n : Fv F w)‖ ≤ (SymplecticTransfer.qv w)⁻¹ ^ m w
end UnipotentCoordinateStatements
end WeightedShifting
end
end
section
open NumberField
open AdelicSymplecticBasics (Pl Fv)
open UnitaryLift (cP)
open CharactersWithLocalConditions WeilDeligneTheory
open AutomorphyLiftingStatement hiding Pl
open ArithmeticGroupCohomology (Level GLa GLq rationalToAdelicGL₅ localToAdelicGL localComponentGL prodGL)
set_option linter.unusedVariables false
noncomputable section
namespace WeightedShifting
namespace CongruenceParabolicEmbedding
theorem parabolicCongruenceSubgroup_le {F : Fld} [NumberField F] (a b : ℕ) (S : Finset (Pl F)) (m : Pl F → ℕ) (σ : Finset ℕ) :
    faceCongruenceSubgroup a b S m σ ≤ AutomorphicCohomology.ParabolicLevelStatements.RefinedParabolic F a b σ := inf_le_right
def congruenceParabolicInclusion (F : Fld) [NumberField F] [IsCMField F] (a b : ℕ) (S : Finset (Pl F)) (m : Pl F → ℕ) (σ : Finset ℕ) :
    ↥(faceCongruenceSubgroup a b S m σ) →* AutomorphicCohomology.parJ (AutomorphicRepresentationsGL.FiniteAdeles₄ F) (a + b) a :=
  (AutomorphicCohomology.RationalParabolicEmbedding.lvIota F a b σ).choose.comp (Subgroup.inclusion (parabolicCongruenceSubgroup_le a b S m σ))
theorem congruenceParabolicInclusion_val (F : Fld) [NumberField F] [IsCMField F] (a b : ℕ) (S : Finset (Pl F)) (m : Pl F → ℕ) (σ : Finset ℕ)
    (γ : ↥(faceCongruenceSubgroup a b S m σ)) : (congruenceParabolicInclusion F a b S m σ γ).1 = rationalToAdelicGL₅ F (a + b) γ.1 :=
  (AutomorphicCohomology.RationalParabolicEmbedding.lvIota F a b σ).choose_spec _
theorem deepLevelUnipotentCoordinateHom_of (hB : UnipotentCoordinateStatements.Blk) (hY : UnipotentCoordinateStatements.UpperRightBlockCoordsModPrimePowLattice) (hD : UnipotentCoordinateStatements.Dense) : DeepLevelUnipotentCoordinateHom := by
  intro F _ _ p _ a b k S m σ pj ha hb hk hS hp hm hpj
  obtain ⟨π, hπ, hπs⟩ := hB F a b S m σ
  obtain ⟨y, hy, hpl, hl⟩ := hY F p a b k S m σ (congruenceParabolicInclusion F a b S m σ) π ha hb hk hS hp hm (congruenceParabolicInclusion_val F a b S m σ) hπ
  have hD' := hD F p a b S m σ pj (congruenceParabolicInclusion F a b S m σ) π ha hb hp hpj (congruenceParabolicInclusion_val F a b S m σ) hπ
  have hpe := AutomorphicCohomology.UnipotentCoordinateConjugation.p_eq pj hpj
  subst hpe
  refine ⟨_, congruenceParabolicInclusion F a b S m σ, π, y, rfl, congruenceParabolicInclusion_val F a b S m σ, hπ, hy, ⟨?_, ⟨hπs, ?_⟩, hpl, hl, hD'⟩⟩
  · intro γ
    refine Prod.ext (Units.ext (Matrix.ext fun i j => ?_)) (Units.ext (Matrix.ext fun i j => ?_))
    · change (congruenceParabolicInclusion F a b S m σ γ).1.val (Fin.castAdd b i) (Fin.castAdd b j) = algebraMap F (AutomorphicRepresentationsGL.FiniteAdeles₄ F) ((π γ).1.1.val i j)
      rw [congruenceParabolicInclusion_val, (hπ γ).1]; rfl
    · change (congruenceParabolicInclusion F a b S m σ γ).1.val (Fin.natAdd a i) (Fin.natAdd a j) = algebraMap F (AutomorphicRepresentationsGL.FiniteAdeles₄ F) ((π γ).2.1.val i j)
      rw [congruenceParabolicInclusion_val, (hπ γ).2]; rfl
  · rintro ⟨x, z⟩
    exact ⟨⟨AutomorphicCohomology.blockDiagonalGL a b (x, z), AutomorphicCohomology.UnipotentCoordinateConjugation.blockDiagonalGL_mem_maximalParabolic x z⟩, AutomorphicCohomology.UnipotentCoordinateConjugation.leviProjection_blockDiagonalGL _ x z rfl⟩
end CongruenceParabolicEmbedding
end WeightedShifting
end
end
section
open NumberField
open AdelicSymplecticBasics (Pl Fv)
open CharactersWithLocalConditions WeilDeligneTheory
open AutomorphyLiftingStatement hiding Pl
open ArithmeticGroupCohomology (GLa GLq rationalToAdelicGL₅ localComponentGL)
set_option linter.unusedVariables false
noncomputable section
namespace WeightedShifting
namespace BlockProjectionSurjective
open AutomorphicCohomology AutomorphicCohomology.BlockMatrixDecomposition AutomorphicCohomology.UnipotentCoordinateConjugation AutomorphicCohomology.BlockCongruences AutomorphicCohomology.LeviImageOfLevel
theorem mem_congruenceSubgroup_iff₄ {F : Fld} [NumberField F] {n : ℕ} {S : Finset (Pl F)} {m : Pl F → ℕ} (g : GLq F n) :
    g ∈ cong n S m ↔ ∀ w ∈ S, SymplecticTransfer.Cong w (m w) (localComponentGL w (rationalToAdelicGL₅ F n g)).val ∧
      SymplecticTransfer.Cong w (m w) (localComponentGL w (rationalToAdelicGL₅ F n g)⁻¹).val := by
  simp only [cong, Subgroup.mem_iInf, Subgroup.mem_comap, MonoidHom.comp_apply, UnitaryTraceFormula.UltrametricIntegralMatrices.Km_eq_principalCongruenceSubgroupGL, SymplecticTransfer.mem_principalCongruenceSubgroupGL, map_inv]
section
variable {F : Fld} [NumberField F] (a b : ℕ) (S : Finset (Pl F)) (m : Pl F → ℕ) (σ : Finset ℕ)
def inc : ↥(faceCongruenceSubgroup a b S m σ) →* parJ F (a + b) a := incl.comp (Subgroup.inclusion (CongruenceParabolicEmbedding.parabolicCongruenceSubgroup_le a b S m σ))
variable {a b S m σ}
theorem fstMem (γ : ↥(faceCongruenceSubgroup a b S m σ)) : (leviProjection F a b (inc a b S m σ γ)).1 ∈ cong a S m := by
  have h := (mem_congruenceSubgroup_iff₄ γ.1).1 γ.2.1
  have hX : ((leviProjection F a b (inc a b S m σ γ)).1)⁻¹ = (leviProjection F a b (inc a b S m σ γ⁻¹)).1 := by
    rw [map_inv, map_inv]; rfl
  refine (mem_congruenceSubgroup_iff₄ _).2 fun w hw => ⟨?_, ?_⟩
  · have e : (localComponentGL w (rationalToAdelicGL₅ F a (leviProjection F a b (inc a b S m σ γ)).1)).val = topLeftBlock (localComponentGL w (rationalToAdelicGL₅ F (a + b) γ.1)).val := by
      ext i j; rfl
    rw [e]; exact cong_topLeftBlock (h w hw).1
  · have e : (localComponentGL w (rationalToAdelicGL₅ F a (leviProjection F a b (inc a b S m σ γ)).1)⁻¹).val = topLeftBlock (localComponentGL w (rationalToAdelicGL₅ F (a + b) γ.1)⁻¹).val := by
      rw [← map_inv (rationalToAdelicGL₅ F a), hX, ← map_inv (rationalToAdelicGL₅ F (a + b))]; ext i j; rfl
    rw [e]; exact cong_topLeftBlock (h w hw).2
theorem sndMem (γ : ↥(faceCongruenceSubgroup a b S m σ)) : (leviProjection F a b (inc a b S m σ γ)).2 ∈ cong b S m ⊓ AutomorphicCohomology.standardParabolic F b σ := by
  have h := (mem_congruenceSubgroup_iff₄ γ.1).1 γ.2.1
  have hX : ((leviProjection F a b (inc a b S m σ γ)).2)⁻¹ = (leviProjection F a b (inc a b S m σ γ⁻¹)).2 := by
    rw [map_inv, map_inv]; rfl
  refine ⟨(mem_congruenceSubgroup_iff₄ _).2 fun w hw => ⟨?_, ?_⟩, proj_mem (Subgroup.inclusion (CongruenceParabolicEmbedding.parabolicCongruenceSubgroup_le a b S m σ) γ)⟩
  · have e : (localComponentGL w (rationalToAdelicGL₅ F b (leviProjection F a b (inc a b S m σ γ)).2)).val = bottomRightBlock (localComponentGL w (rationalToAdelicGL₅ F (a + b) γ.1)).val := by
      ext i j; rfl
    rw [e]; exact cong_bottomRightBlock (h w hw).1
  · have e : (localComponentGL w (rationalToAdelicGL₅ F b (leviProjection F a b (inc a b S m σ γ)).2)⁻¹).val = bottomRightBlock (localComponentGL w (rationalToAdelicGL₅ F (a + b) γ.1)⁻¹).val := by
      rw [← map_inv (rationalToAdelicGL₅ F b), hX, ← map_inv (rationalToAdelicGL₅ F (a + b))]; ext i j; rfl
    rw [e]; exact cong_bottomRightBlock (h w hw).2
variable (a b S m σ)
def piB : ↥(faceCongruenceSubgroup a b S m σ) →* ↥(cong a S m) × ↥(cong b S m ⊓ AutomorphicCohomology.standardParabolic F b σ) :=
  (((MonoidHom.fst _ _).comp ((leviProjection F a b).comp (inc a b S m σ))).codRestrict _ fstMem).prod
    (((MonoidHom.snd _ _).comp ((leviProjection F a b).comp (inc a b S m σ))).codRestrict _ sndMem)
theorem leviProjection_isBlock : UnipotentCoordinateStatements.IsBlk (piB a b S m σ) := fun γ => ⟨rfl, rfl⟩
end
theorem blk_inv {R : Type} [CommRing R] {a b : ℕ} (u : GL (Fin a) R) (v : GL (Fin b) R) :
    (blockDiagonalGL a b (u, v))⁻¹ = blockDiagonalGL a b (u⁻¹, v⁻¹) := by rw [← map_inv]; rfl
theorem leviProjection_surjective {F : Fld} [NumberField F] (a b : ℕ) (S : Finset (Pl F)) (m : Pl F → ℕ) (σ : Finset ℕ) :
    Function.Surjective (piB a b S m σ) := by
  rintro ⟨⟨x, hx⟩, ⟨z, hz⟩⟩
  have hq : blockDiagonalGL a b (x, z) ∈ faceCongruenceSubgroup a b S m σ := by
    refine ⟨(mem_congruenceSubgroup_iff₄ _).2 fun w hw => ?_, sec_mem (x, ⟨z, hz.2⟩)⟩
    have hx' := (mem_congruenceSubgroup_iff₄ x).1 hx w hw
    have hz' := (mem_congruenceSubgroup_iff₄ z).1 hz.1 w hw
    have e1 : rationalToAdelicGL₅ F (a + b) (blockDiagonalGL a b (x, z)) = blockDiagonalGL a b (rationalToAdelicGL₅ F a x, rationalToAdelicGL₅ F b z) := map_blockDiagonalGL _ x z
    refine ⟨?_, ?_⟩
    · rw [e1, cmp_blk]; exact cong_blk hx'.1 hz'.1
    · rw [e1, blk_inv, cmp_blk]; exact cong_blk hx'.2 hz'.2
  refine ⟨⟨_, hq⟩, Prod.ext (Subtype.ext (Units.ext (Matrix.ext fun i j => ?_))) (Subtype.ext (Units.ext (Matrix.ext fun i j => ?_)))⟩
  · exact blk_cc x z i j
  · exact blk_nn x z i j
theorem blk_holds : UnipotentCoordinateStatements.Blk := fun F _ _ a b S m σ => ⟨piB a b S m σ, leviProjection_isBlock a b S m σ, leviProjection_surjective a b S m σ⟩
end BlockProjectionSurjective
end WeightedShifting
end
end
section
open NumberField
open AdelicSymplecticBasics (Pl Fv)
open CharactersWithLocalConditions WeilDeligneTheory
open AutomorphyLiftingStatement hiding Pl
open ArithmeticGroupCohomology (GLa GLq rationalToAdelicGL₅ localComponentGL prodGL)
set_option linter.unusedVariables false
noncomputable section
namespace WeightedShifting
namespace IntegralityOffFiniteSet
open AutomorphicCohomology AutomorphicCohomology.UnipotentRadicalStructureProof AutomorphicCohomology.BlockMatrixDecomposition AutomorphicCohomology.UnipotentCoordinateConjugation
variable {F : Fld} [NumberField F]
open Classical in
def zeroAtPlaces (S : Finset (Pl F)) (y : AutomorphicRepresentationsGL.FiniteAdeles₄ F) : AutomorphicRepresentationsGL.FiniteAdeles₄ F := ⟨fun v => if v ∈ S then 0 else y v, by
  filter_upwards [y.2, S.finite_toSet.eventually_cofinite_notMem] with w h h'
  rw [if_neg (by simpa using h')]; exact h⟩
theorem eval_zeroAtPlaces_of_mem {S : Finset (Pl F)} {w : Pl F} (hw : w ∈ S) (y : AutomorphicRepresentationsGL.FiniteAdeles₄ F) : AutomorphicRepresentationsGL.ev w (zeroAtPlaces S y) = 0 := by
  classical
  show (if w ∈ S then 0 else y w) = 0
  rw [if_pos hw]
theorem eval_zeroAtPlaces_of_notMem {S : Finset (Pl F)} {w : Pl F} (hw : w ∉ S) (y : AutomorphicRepresentationsGL.FiniteAdeles₄ F) : AutomorphicRepresentationsGL.ev w (zeroAtPlaces S y) = AutomorphicRepresentationsGL.ev w y := by
  classical
  show (if w ∈ S then 0 else y w) = y w
  rw [if_neg hw]
theorem cmpGL_nG_mem_km {a b : ℕ} (w : Pl F) (k : ℕ) (Y : Matrix (Fin a) (Fin b) (AutomorphicRepresentationsGL.FiniteAdeles₄ F))
    (h : ∀ i j, ‖AutomorphicRepresentationsGL.ev w (Y i j)‖ ≤ (SymplecticTransfer.qv w)⁻¹ ^ k) : localComponentGL w (nG Y) ∈ UnitaryTraceFormula.PrincipalCongruenceSubgroup₆ w (a + b) k := by
  have h0 : (0 : ℝ) ≤ (SymplecticTransfer.qv w)⁻¹ ^ k := by unfold SymplecticTransfer.qv; positivity
  rw [UnitaryTraceFormula.UltrametricIntegralMatrices.Km_eq_principalCongruenceSubgroupGL, SymplecticTransfer.mem_principalCongruenceSubgroupGL]
  refine ⟨AutomorphicCohomology.UnipotentEntryBounds.norm_nG_sub_one_entry_le w Y h0 h, ?_⟩
  rw [← map_inv, ← nG_neg_eq_inv]
  exact AutomorphicCohomology.UnipotentEntryBounds.norm_nG_sub_one_entry_le w (-Y) h0 fun i j => by simpa using h i j
theorem component_unipotent_congr {a b : ℕ} (w : Pl F) (Z₁ Z₂ : Matrix (Fin a) (Fin b) (AutomorphicRepresentationsGL.FiniteAdeles₄ F))
    (h : ∀ i j, AutomorphicRepresentationsGL.ev w (Z₁ i j) = AutomorphicRepresentationsGL.ev w (Z₂ i j)) : localComponentGL w (nG Z₁) = localComponentGL w (nG Z₂) := by
  change Matrix.GeneralLinearGroup.map (AutomorphicRepresentationsGL.ev w) (nG Z₁) = Matrix.GeneralLinearGroup.map (AutomorphicRepresentationsGL.ev w) (nG Z₂)
  rw [map_unipotentBlock, map_unipotentBlock, show Z₁.map (AutomorphicRepresentationsGL.ev w) = Z₂.map (AutomorphicRepresentationsGL.ev w) from Matrix.ext fun i j => h i j]
theorem mem_integralGL_of_mem_level {n : ℕ} (w : Pl F) (G : GLa F n) (h : G ∈ (principalLevel₂ (E := F) n (fun _ => 0)).K) : localComponentGL w G ∈ SymplecticTransfer.IntegralGLSubgroup w (Fin n) := by
  rw [AutomorphicCohomology.LeviImageOfLevel.memJ] at h
  have h1 := (h w).1
  have h2 := (h w).2
  rw [map_inv] at h2
  exact (SymplecticTransfer.mem_principalCongruenceSubgroupGL_iff.1 (SymplecticTransfer.mem_principalCongruenceSubgroupGL.2 ⟨h1, h2⟩)).1
end IntegralityOffFiniteSet
end WeightedShifting
end
end
section
open NumberField
open AdelicSymplecticBasics (Pl Fv)
open CharactersWithLocalConditions WeilDeligneTheory
open AutomorphyLiftingStatement hiding Pl
open ArithmeticGroupCohomology (GLa GLq rationalToAdelicGL₅ localComponentGL prodGL)
set_option linter.unusedVariables false
noncomputable section
namespace WeightedShifting
namespace UnipotentDensity
open AutomorphicCohomology AutomorphicCohomology.UnipotentRadicalStructureProof AutomorphicCohomology.BlockMatrixDecomposition AutomorphicCohomology.UnipotentCoordinateConjugation
theorem dense_holds : UnipotentCoordinateStatements.Dense := by
  intro F _ _ p _ a b S m σ pj ιP π ha hb hp hpj hι hπ g x hx
  have hpe := AutomorphicCohomology.UnipotentCoordinateConjugation.p_eq pj hpj
  subst hpe
  obtain ⟨Y, hx1⟩ : ∃ Y, x.1 = nG Y := ⟨_, eq_unipotentBlock_of_leviProjection_eq_one x (MonoidHom.mem_ker.1 hx)⟩
  obtain ⟨n₁, hn₁, hs⟩ := AutomorphicCohomology.DenominatorNormBounds.small S m
  obtain ⟨N, N', hN, hN', h2⟩ := (AutomorphicCohomology.UnipotentLevelBoundsProof.unipotentLevelBounds_holds F).1 a b (fun _ => 0) g (by simp)
  have hC : n₁ * N ≠ 0 := mul_ne_zero hn₁ hN
  choose q hq using fun i j => (AutomorphicCohomology.UnipotentLevelBoundsProof.unipotentLevelBounds_holds F).2.1 (n₁ * N) (IntegralityOffFiniteSet.zeroAtPlaces S (Y i j)) hC
  have hev : ∀ v, ‖AutomorphicRepresentationsGL.ev v ((n₁ * N : ℕ) : AutomorphicRepresentationsGL.FiniteAdeles₄ F)‖ ≤ ‖AutomorphicRepresentationsGL.ev v (N : AutomorphicRepresentationsGL.FiniteAdeles₄ F)‖ := by
    intro v; rw [map_natCast, map_natCast, Nat.cast_mul, norm_mul]
    exact mul_le_of_le_one_left (norm_nonneg _) (AutomorphicCohomology.DenominatorNormBounds.natNorm_le v n₁)
  let B : Matrix (Fin a) (Fin b) F := Matrix.of q
  have hBc : nG B ∈ cong (a + b) S m := by
    simp only [cong, Subgroup.mem_iInf, Subgroup.mem_comap, MonoidHom.comp_apply]
    intro w hw
    have e : rationalToAdelicGL₅ F (a + b) (nG B) = nG (B.map (algebraMap F (AutomorphicRepresentationsGL.FiniteAdeles₄ F))) := map_unipotentBlock _ B
    rw [e]
    refine IntegralityOffFiniteSet.cmpGL_nG_mem_km w (m w) _ fun i j => ?_
    have h1 := hq i j w
    rw [map_sub, IntegralityOffFiniteSet.eval_zeroAtPlaces_of_mem hw, zero_sub, norm_neg] at h1
    refine h1.trans ?_
    rw [map_natCast, Nat.cast_mul, norm_mul]
    exact (mul_le_of_le_one_right (norm_nonneg _) (AutomorphicCohomology.DenominatorNormBounds.natNorm_le w N)).trans (hs w hw)
  let γ : ↥(faceCongruenceSubgroup a b S m σ) := ⟨nG B, hBc, (unipotentElementOfMatrix (σ := σ) B).2⟩
  have hγ : γ ∈ π.ker := by
    rw [MonoidHom.mem_ker]
    have hp1 := leviProjection_unipotentBlock (BlockProjectionSurjective.inc a b S m σ γ) B rfl
    refine Prod.ext (Subtype.ext (Units.ext ?_)) (Subtype.ext (Units.ext ?_))
    · rw [(hπ γ).1]; exact congrArg (fun z => z.1.val) hp1
    · rw [(hπ γ).2]; exact congrArg (fun z => z.2.val) hp1
  refine ⟨γ, hγ, ?_⟩
  let Z : Matrix (Fin a) (Fin b) (AutomorphicRepresentationsGL.FiniteAdeles₄ F) := fun i j => IntegralityOffFiniteSet.zeroAtPlaces S (Y i j) - algebraMap F (AutomorphicRepresentationsGL.FiniteAdeles₄ F) (q i j)
  have hZ := (h2 Z).1 fun i j v => (hq i j v).trans (hev v)
  show (g⁻¹ * ((ιP γ)⁻¹ * x) * g).1 ∈ (hyperspecialAwayLevel p (a + b) S).K
  simp only [hyperspecialAwayLevel, ArithmeticGroupCohomology.Level.triv, prodGL, Subgroup.mem_iInf, Subgroup.mem_comap]
  intro w
  by_cases hw : w ∈ S
  · simp [hw]
  · simp only [hw, if_false]
    have hK := IntegralityOffFiniteSet.mem_integralGL_of_mem_level w _ hZ
    have hι' : (ιP γ).1 = nG (B.map (algebraMap F (AutomorphicRepresentationsGL.FiniteAdeles₄ F))) := by rw [hι γ]; exact map_unipotentBlock _ B
    have key2 : (ιP γ).1⁻¹ * x.1 = nG (-(B.map (algebraMap F (AutomorphicRepresentationsGL.FiniteAdeles₄ F))) + Y) := by
      rw [hι', hx1, ← nG_neg_eq_inv, ← unipotentBlock_add]
    have e : (g⁻¹ * ((ιP γ)⁻¹ * x) * g).1 = g.1⁻¹ * nG (-(B.map (algebraMap F (AutomorphicRepresentationsGL.FiniteAdeles₄ F))) + Y) * g.1 := by
      rw [← key2]; rfl
    rw [e, map_mul, map_mul, IntegralityOffFiniteSet.component_unipotent_congr w _ Z (fun i j => ?_), ← map_mul, ← map_mul]
    · exact hK
    · simp only [Z, B, Matrix.add_apply, Matrix.neg_apply, Matrix.map_apply, Matrix.of_apply, map_add, map_neg, map_sub,
        IntegralityOffFiniteSet.eval_zeroAtPlaces_of_notMem hw]
      ring
end UnipotentDensity
end WeightedShifting
end
end
section
open NumberField
open AdelicSymplecticBasics (Pl Fv toV)
open CharactersWithLocalConditions WeilDeligneTheory
open AutomorphyLiftingStatement hiding Pl
set_option linter.unusedVariables false
noncomputable section
namespace WeightedShifting
namespace PrimeToPPart
variable {F : Fld} [NumberField F]
theorem pnorm (p : ℕ) {w : Pl F} (hw : w ∉ UnitaryTraceFormula.ovP F p) : ‖(p : Fv F w)‖ = 1 := by
  have h1 := SymplecticTransfer.norm_toCompletion_integer_le_one (v := w) (p : 𝓞 F)
  have h2 : ¬ ‖toV w ((p : 𝓞 F) : F)‖ < 1 := fun h => hw ((SymplecticTransfer.norm_toCompletion_lt_one_iff₂ _).1 h)
  have e : toV w ((p : 𝓞 F) : F) = (p : Fv F w) := by simp
  rw [e] at h1 h2
  exact le_antisymm h1 (not_lt.1 h2)
theorem exists_coprime_norm_eq_away_p (p : ℕ) [hp : Fact p.Prime] {n : ℕ} (hn : n ≠ 0) :
    ∃ c : ℕ, c ≠ 0 ∧ c.Coprime p ∧ ∀ w : Pl F, w ∉ UnitaryTraceFormula.ovP F p → ‖(n : Fv F w)‖ = ‖(c : Fv F w)‖ := by
  obtain ⟨e, c, hc, rfl⟩ := Nat.exists_eq_pow_mul_and_not_dvd hn p hp.out.ne_one
  refine ⟨c, fun h => by simp [h] at hn, ((Nat.Prime.coprime_iff_not_dvd hp.out).2 hc).symm, fun w hw => ?_⟩
  rw [Nat.cast_mul, Nat.cast_pow, norm_mul, norm_pow, pnorm p hw, one_pow, one_mul]
theorem unipotentCoordinateA_holds : UnipotentCoordinateStatements.CoprimeDenominatorClearing := by
  intro F _ _ p hp S hS m x
  classical
  obtain ⟨n₁, hn₁, h₁⟩ := AutomorphicCohomology.DenominatorNormBounds.den_one x
  obtain ⟨n₂, hn₂, h₂⟩ := AutomorphicCohomology.DenominatorNormBounds.small (S.filter (· ∉ UnitaryTraceFormula.ovP F p)) m
  obtain ⟨c₁, hc₁, hcp₁, hnc₁⟩ := exists_coprime_norm_eq_away_p (F := F) p hn₁
  obtain ⟨c₂, hc₂, hcp₂, hnc₂⟩ := exists_coprime_norm_eq_away_p (F := F) p hn₂
  refine ⟨c₁ * c₂, mul_ne_zero hc₁ hc₂, Nat.Coprime.mul_left hcp₁ hcp₂, fun w hw => ?_, fun w hw hwp => ?_⟩
  · have hwp : w ∉ UnitaryTraceFormula.ovP F p := fun h => hw (hS h)
    rw [Nat.cast_mul, mul_comm (c₁ : Fv F w), mul_assoc, norm_mul]
    refine mul_le_one₀ (AutomorphicCohomology.DenominatorNormBounds.natNorm_le w c₂) (norm_nonneg _) ?_
    rw [norm_mul, ← hnc₁ w hwp, ← norm_mul]; exact h₁ w
  · rw [Nat.cast_mul, norm_mul, ← hnc₂ w hwp]
    exact (mul_le_of_le_one_left (norm_nonneg _) (AutomorphicCohomology.DenominatorNormBounds.natNorm_le w c₁)).trans
      (h₂ w (Finset.mem_filter.2 ⟨hw, hwp⟩))
end PrimeToPPart
end WeightedShifting
end
end
section
open NumberField
open AdelicSymplecticBasics (Pl Fv)
open CharactersWithLocalConditions WeilDeligneTheory
open AutomorphyLiftingStatement hiding Pl
open ArithmeticGroupCohomology (GLa GLq rationalToAdelicGL₅ localComponentGL prodGL)
set_option linter.unusedVariables false
noncomputable section
namespace WeightedShifting
namespace UpperRightBlockCrossTermBound
open AutomorphicCohomology AutomorphicCohomology.UnipotentRadicalStructureProof AutomorphicCohomology.BlockMatrixDecomposition AutomorphicCohomology.UnipotentCoordinateConjugation AutomorphicCohomology.BlockCongruences
theorem tr_mul' {R : Type} [CommRing R] {a b : ℕ} (g h : Matrix (Fin (a + b)) (Fin (a + b)) R) :
    tr (g * h) = topLeftBlock g * tr h + tr g * bottomRightBlock h := by
  ext i j
  simp only [tr, topLeftBlock, bottomRightBlock, Matrix.mul_apply, Matrix.add_apply, Fin.sum_univ_add]
theorem cross_eq {R : Type} [CommRing R] {a b : ℕ} (g h : Matrix (Fin (a + b)) (Fin (a + b)) R) :
    tr (g * h) = tr g + tr h + ((topLeftBlock g - 1) * tr h + tr g * (bottomRightBlock h - 1)) := by
  rw [tr_mul', Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one]
  abel
theorem map_cross {R T : Type} [CommRing R] [CommRing T] {a b : ℕ} (f : R →+* T) (G H : Matrix (Fin (a + b)) (Fin (a + b)) R) :
    ((topLeftBlock G - 1) * tr H + tr G * (bottomRightBlock H - 1)).map f =
      (topLeftBlock (G.map f) - 1) * tr (H.map f) + tr (G.map f) * (bottomRightBlock (H.map f) - 1) := by
  ext i j
  simp only [Matrix.map_apply, Matrix.add_apply, Matrix.mul_apply, Matrix.sub_apply, map_add, map_sum, map_mul, map_sub,
    tr, topLeftBlock, bottomRightBlock, Matrix.one_apply, apply_ite f, map_one, map_zero]
theorem bd_tr {F : Type} [Field F] [NumberField F] {a b : ℕ} {w : Pl F} {k : ℕ}
    {M : Matrix (Fin (a + b)) (Fin (a + b)) (Fv F w)} (h : SymplecticTransfer.Cong w k M) (i : Fin a) (j : Fin b) :
    ‖tr M i j‖ ≤ (SymplecticTransfer.qv w)⁻¹ ^ k := by
  have hne : Fin.castAdd b i ≠ Fin.natAdd a j := by
    intro h; have := congrArg Fin.val h; simp at this; omega
  simpa [tr, Matrix.sub_apply, Matrix.one_apply, hne] using h (Fin.castAdd b i) (Fin.natAdd a j)
theorem bd_cross {F : Type} [Field F] [NumberField F] {a b : ℕ} {w : Pl F} {k : ℕ}
    {M N : Matrix (Fin (a + b)) (Fin (a + b)) (Fv F w)} (hM : SymplecticTransfer.Cong w k M) (hN : SymplecticTransfer.Cong w k N) (i : Fin a) (j : Fin b) :
    ‖(((topLeftBlock M - 1) * tr N + tr M * (bottomRightBlock N - 1) : Matrix (Fin a) (Fin b) (Fv F w))) i j‖ ≤ (SymplecticTransfer.qv w)⁻¹ ^ (2 * k) := by
  have h0 : (0 : ℝ) ≤ (SymplecticTransfer.qv w)⁻¹ ^ k := by unfold SymplecticTransfer.qv; positivity
  have e : (SymplecticTransfer.qv w)⁻¹ ^ (2 * k) = (SymplecticTransfer.qv w)⁻¹ ^ k * (SymplecticTransfer.qv w)⁻¹ ^ k := by rw [two_mul, pow_add]
  rw [e, Matrix.add_apply]
  exact SymplecticTransfer.norm_add_le_of_le_local (SymplecticTransfer.norm_mul_entry_le_nonarchimedean h0 h0 (cong_topLeftBlock hM) (bd_tr hN) i j) (SymplecticTransfer.norm_mul_entry_le_nonarchimedean h0 h0 (bd_tr hM) (cong_bottomRightBlock hN) i j)
end UpperRightBlockCrossTermBound
end WeightedShifting
end
end
section
open NumberField
open AdelicSymplecticBasics (Pl Fv)
open CharactersWithLocalConditions WeilDeligneTheory
open AutomorphyLiftingStatement hiding Pl
open ArithmeticGroupCohomology (GLa GLq rationalToAdelicGL₅ localComponentGL prodGL)
set_option linter.unusedVariables false
noncomputable section
namespace WeightedShifting
namespace UnipotentCoordinateKernel
open AutomorphicCohomology AutomorphicCohomology.UnipotentRadicalStructureProof AutomorphicCohomology.BlockMatrixDecomposition AutomorphicCohomology.UnipotentCoordinateConjugation AutomorphicCohomology.BlockCongruences UpperRightBlockCrossTermBound
variable {F : Fld} [NumberField F] {a b : ℕ} {S : Finset (Pl F)} {m : Pl F → ℕ} {σ : Finset ℕ}
def UpperRightBlock₇ (γ : ↥(faceCongruenceSubgroup a b S m σ)) : Matrix (Fin a) (Fin b) F := tr γ.1.val
abbrev toLocalCompletionHom (w : Pl F) : F →+* Fv F w := (AutomorphicRepresentationsGL.ev w).comp (algebraMap F (AutomorphicRepresentationsGL.FiniteAdeles₄ F))
theorem congruent_map_of_mem_parabolicCongruence (γ : ↥(faceCongruenceSubgroup a b S m σ)) {w : Pl F} (hw : w ∈ S) : SymplecticTransfer.Cong w (m w) (γ.1.val.map (toLocalCompletionHom w)) :=
  ((BlockProjectionSurjective.mem_congruenceSubgroup_iff₄ γ.1).1 γ.2.1 w hw).1
theorem coords_upperRightBlock_mul (p : ℕ) {R k : ℕ} (c : Matrix (Fin a) (Fin b) F → Fin R → ZMod (p ^ k))
    (hc : ∀ X X' Z : Matrix (Fin a) (Fin b) F,
      (∀ i j, ∀ w ∈ UnitaryTraceFormula.ovP F p, UnipotentCoordinateStatements.Sm w (m w) (X i j) ∧ UnipotentCoordinateStatements.Sm w (m w) (X' i j) ∧ UnipotentCoordinateStatements.Sm w (2 * m w) (Z i j)) →
      c (X + X' + Z) = c X + c X') (hp : UnitaryTraceFormula.ovP F p ⊆ S) (g h : ↥(faceCongruenceSubgroup a b S m σ)) :
    c (UpperRightBlock₇ (g * h)) = c (UpperRightBlock₇ g) + c (UpperRightBlock₇ h) := by
  have e : UpperRightBlock₇ (g * h) = UpperRightBlock₇ g + UpperRightBlock₇ h + ((topLeftBlock g.1.val - 1) * tr h.1.val + tr g.1.val * (bottomRightBlock h.1.val - 1)) :=
    cross_eq g.1.val h.1.val
  rw [e]
  apply hc
  intro i j w hw
  have hg := congruent_map_of_mem_parabolicCongruence g (hp hw)
  have hh := congruent_map_of_mem_parabolicCongruence h (hp hw)
  refine ⟨bd_tr hg i j, bd_tr hh i j, ?_⟩
  have := bd_cross hg hh i j
  rw [← map_cross] at this
  exact this
theorem eq_unipotent_upperRightBlock_of_mem_ker {π : ↥(faceCongruenceSubgroup a b S m σ) →* ↥(cong a S m) × ↥(cong b S m ⊓ AutomorphicCohomology.standardParabolic F b σ)} (hπ : UnipotentCoordinateStatements.IsBlk π)
    {γ : ↥(faceCongruenceSubgroup a b S m σ)} (hγ : γ ∈ π.ker) : γ.1 = nG (UpperRightBlock₇ γ) := by
  have h1 := MonoidHom.mem_ker.1 hγ
  have e : leviProjection F a b (BlockProjectionSurjective.inc a b S m σ γ) = 1 := by
    refine Prod.ext (Units.ext ?_) (Units.ext ?_)
    · have := (hπ γ).1; rw [h1] at this; exact this.symm
    · have := (hπ γ).2; rw [h1] at this; exact this.symm
  exact eq_unipotentBlock_of_leviProjection_eq_one _ e
theorem upperRightBlock_eq_of_eq_unipotent {γ : ↥(faceCongruenceSubgroup a b S m σ)} {X : Matrix (Fin a) (Fin b) F} (h : γ.1 = nG X) : UpperRightBlock₇ γ = X := by
  unfold UpperRightBlock₇; rw [h]; exact topRightBlock_unipotentBlock X
theorem upperRightBlock_mul_of_mem_ker₂ {π : ↥(faceCongruenceSubgroup a b S m σ) →* ↥(cong a S m) × ↥(cong b S m ⊓ AutomorphicCohomology.standardParabolic F b σ)} (hπ : UnipotentCoordinateStatements.IsBlk π)
    {γ δ : ↥(faceCongruenceSubgroup a b S m σ)} (hγ : γ ∈ π.ker) (hδ : δ ∈ π.ker) : UpperRightBlock₇ (γ * δ) = UpperRightBlock₇ γ + UpperRightBlock₇ δ := by
  apply upperRightBlock_eq_of_eq_unipotent
  show γ.1 * δ.1 = _
  rw [eq_unipotent_upperRightBlock_of_mem_ker hπ hγ, eq_unipotent_upperRightBlock_of_mem_ker hπ hδ, unipotentBlock_add, upperRightBlock_eq_of_eq_unipotent (eq_unipotent_upperRightBlock_of_mem_ker hπ hγ), upperRightBlock_eq_of_eq_unipotent (eq_unipotent_upperRightBlock_of_mem_ker hπ hδ)]
theorem nG_pow_eq_nG_nsmul {R : Type} [CommRing R] (X : Matrix (Fin a) (Fin b) R) (e : ℕ) : nG X ^ e = nG (e • X) := by
  induction e with
  | zero => rw [pow_zero, zero_smul, nG_zero_eq_one]
  | succ e ih => rw [pow_succ, ih, ← unipotentBlock_add, succ_nsmul]
end UnipotentCoordinateKernel
end WeightedShifting
end
end
section
open NumberField
open AdelicSymplecticBasics (Pl Fv)
open CharactersWithLocalConditions WeilDeligneTheory
open AutomorphyLiftingStatement hiding Pl
set_option linter.unusedVariables false
noncomputable section
namespace WeightedShifting
namespace UnipotentLatticeBijection
open AutomorphicCohomology AutomorphicCohomology.UnipotentRadicalStructureProof AutomorphicCohomology.BlockMatrixDecomposition AutomorphicCohomology.UnipotentCoordinateConjugation UnipotentCoordinateKernel
variable {F : Fld} [NumberField F] {a b : ℕ} {S : Finset (Pl F)} {m : Pl F → ℕ} {σ : Finset ℕ}
  {π : ↥(faceCongruenceSubgroup a b S m σ) →* ↥(cong a S m) × ↥(cong b S m ⊓ AutomorphicCohomology.standardParabolic F b σ)}
theorem tr_one {R : Type} [CommRing R] : tr (1 : Matrix (Fin (a + b)) (Fin (a + b)) R) = 0 := by
  ext i j
  have hne : Fin.castAdd b i ≠ Fin.natAdd a j := by
    intro h; have := congrArg Fin.val h; simp at this; omega
  simp [tr, hne]
theorem upperRightBlock_one : UpperRightBlock₇ (1 : ↥(faceCongruenceSubgroup a b S m σ)) = 0 := tr_one
def imL (hπ : UnipotentCoordinateStatements.IsBlk π) (N₀ : Subgroup ↥(faceCongruenceSubgroup a b S m σ)) (hN₀ : N₀ ≤ π.ker) :
    AddSubgroup (Matrix (Fin a) (Fin b) F) where
  carrier := UpperRightBlock₇ '' (N₀ : Set ↥(faceCongruenceSubgroup a b S m σ))
  add_mem' := by
    rintro _ _ ⟨γ, hγ, rfl⟩ ⟨δ, hδ, rfl⟩
    exact ⟨γ * δ, N₀.mul_mem hγ hδ, upperRightBlock_mul_of_mem_ker₂ hπ (hN₀ hγ) (hN₀ hδ)⟩
  zero_mem' := ⟨1, N₀.one_mem, upperRightBlock_one⟩
  neg_mem' := by
    rintro _ ⟨γ, hγ, rfl⟩
    refine ⟨γ⁻¹, N₀.inv_mem hγ, ?_⟩
    have := upperRightBlock_mul_of_mem_ker₂ hπ (hN₀ hγ) (hN₀ (N₀.inv_mem hγ))
    rw [mul_inv_cancel, upperRightBlock_one] at this
    exact (neg_eq_of_add_eq_zero_right this.symm).symm
def upperRightBlockHom (hπ : UnipotentCoordinateStatements.IsBlk π) (N₀ : Subgroup ↥(faceCongruenceSubgroup a b S m σ)) (hN₀ : N₀ ≤ π.ker) :
    ↥N₀ →* Multiplicative ↥(imL hπ N₀ hN₀) where
  toFun γ := Multiplicative.ofAdd ⟨UpperRightBlock₇ γ.1, γ.1, γ.2, rfl⟩
  map_one' := by
    show Multiplicative.ofAdd _ = Multiplicative.ofAdd 0
    congr 1; exact Subtype.ext (upperRightBlock_one (S := S) (m := m) (σ := σ))
  map_mul' γ δ := by
    show Multiplicative.ofAdd _ = Multiplicative.ofAdd (_ + _)
    congr 1; exact Subtype.ext (upperRightBlock_mul_of_mem_ker₂ hπ (hN₀ γ.2) (hN₀ δ.2))
theorem upperRightBlockHom_bijective (hπ : UnipotentCoordinateStatements.IsBlk π) (N₀ : Subgroup ↥(faceCongruenceSubgroup a b S m σ)) (hN₀ : N₀ ≤ π.ker) :
    Function.Bijective (upperRightBlockHom hπ N₀ hN₀) := by
  refine ⟨fun γ δ h => ?_, fun z => ?_⟩
  · have h' : UpperRightBlock₇ γ.1 = UpperRightBlock₇ δ.1 := congrArg (fun z => (Multiplicative.toAdd z).1) h
    apply Subtype.ext; apply Subtype.ext
    rw [eq_unipotent_upperRightBlock_of_mem_ker hπ (hN₀ γ.2), eq_unipotent_upperRightBlock_of_mem_ker hπ (hN₀ δ.2), h']
  · rcases hz : Multiplicative.toAdd z with ⟨X, γ, hγ, rfl⟩
    refine ⟨⟨γ, hγ⟩, ?_⟩
    show Multiplicative.ofAdd _ = z
    rw [← ofAdd_toAdd z, hz]
end UnipotentLatticeBijection
end WeightedShifting
end
end
section
open NumberField
open AdelicSymplecticBasics (Pl Fv)
open CharactersWithLocalConditions WeilDeligneTheory
open AutomorphyLiftingStatement hiding Pl
set_option linter.unusedVariables false
noncomputable section
namespace WeightedShifting
namespace ParabolicLattice
open AutomorphicCohomology AutomorphicCohomology.UnipotentRadicalStructureProof AutomorphicCohomology.BlockMatrixDecomposition AutomorphicCohomology.UnipotentCoordinateConjugation UnipotentCoordinateKernel UnipotentLatticeBijection
variable {F : Fld} [NumberField F] {a b : ℕ} {S : Finset (Pl F)} {m : Pl F → ℕ} {σ : Finset ℕ}
  {π : ↥(faceCongruenceSubgroup a b S m σ) →* ↥(cong a S m) × ↥(cong b S m ⊓ AutomorphicCohomology.standardParabolic F b σ)}
theorem hasLatticeOfIndexPrimeTo_of_pow_mem (hπ : UnipotentCoordinateStatements.IsBlk π) (p : ℕ) {R k : ℕ} (c : Matrix (Fin a) (Fin b) F → Fin R → ZMod (p ^ k))
    (hyadd : ∀ g h : ↥(faceCongruenceSubgroup a b S m σ), c (UpperRightBlock₇ (g * h)) = c (UpperRightBlock₇ g) + c (UpperRightBlock₇ h))
    (hL : ∀ (L : AddSubgroup (Matrix (Fin a) (Fin b) F)) (s : ℕ), s.Coprime p → (∀ X ∈ L, UnipotentCoordinateStatements.InIntegralDivisibleLattice p m X) →
      (∀ X, UnipotentCoordinateStatements.InIntegralDivisibleLattice p m X → s • X ∈ L) →
      ∃ (e : (Fin R → ℤ) ≃+ L) (B : Module.Basis (Fin R) (ZMod (p ^ k)) (Fin R → ZMod (p ^ k))),
        ∀ i, B i = c (e (Pi.single i 1)))
    (N N₀ : Subgroup ↥(faceCongruenceSubgroup a b S m σ)) (hN : N ≤ π.ker) (hN₀ : N₀ ≤ N) (s : ℕ) (hs : s.Coprime p)
    (h0 : ∀ γ ∈ N₀, UnipotentCoordinateStatements.InIntegralDivisibleLattice p m (UpperRightBlock₇ γ)) (h1 : ∀ X, UnipotentCoordinateStatements.InIntegralDivisibleLattice p m X → ∃ γ ∈ N₀, UpperRightBlock₇ γ = s • X)
    (h2 : ∀ γ ∈ N, ∃ e : ℕ, e.Coprime p ∧ γ ^ e ∈ N₀) : HasLatticeOfIndexPrimeTo p (ZMod (p ^ k)) N (fun γ => c (UpperRightBlock₇ γ)) := by
  refine ⟨fun x hx z hz => ⟨?_, hyadd x z⟩, fun x hx e he hxe => ?_, N₀, hN₀, ?_, h2⟩
  · apply Subtype.ext
    show x.1 * z.1 = z.1 * x.1
    rw [eq_unipotent_upperRightBlock_of_mem_ker hπ (hN hx), eq_unipotent_upperRightBlock_of_mem_ker hπ (hN hz), ← unipotentBlock_add, ← unipotentBlock_add]
    exact congrArg nG (add_comm _ _)
  · have hx1 := eq_unipotent_upperRightBlock_of_mem_ker hπ (hN hx)
    have h3 : nG (e • UpperRightBlock₇ x) = 1 := by
      rw [← nG_pow_eq_nG_nsmul, ← hx1]; exact congrArg Subtype.val hxe
    have h4 : e • UpperRightBlock₇ x = 0 := by
      have := topRightBlock_unipotentBlock (e • UpperRightBlock₇ x); rw [h3] at this; rw [← this]; exact tr_one
    have h5 : UpperRightBlock₇ x = 0 := by
      refine Matrix.ext fun i j => ?_
      have := congrFun (congrFun h4 i) j
      simp only [Matrix.smul_apply, Matrix.zero_apply, nsmul_eq_mul] at this
      exact (mul_eq_zero.1 this).resolve_left (Nat.cast_ne_zero.2 he.ne')
    apply Subtype.ext
    rw [hx1, h5, nG_zero_eq_one]; rfl
  · have hLs : N₀ ≤ π.ker := hN₀.trans hN
    obtain ⟨e, B, hB⟩ := hL (imL hπ N₀ hLs) s hs (by rintro _ ⟨γ, hγ, rfl⟩; exact h0 γ hγ)
      (fun X hX => by obtain ⟨γ, hγ, h⟩ := h1 X hX; exact ⟨γ, hγ, h⟩)
    let E := (AddEquiv.toMultiplicative e).trans (MulEquiv.ofBijective _ (upperRightBlockHom_bijective hπ N₀ hLs)).symm
    refine ⟨R, E, B, fun i => ?_⟩
    have hE : upperRightBlockHom hπ N₀ hLs (E (Multiplicative.ofAdd (Pi.single i 1))) = Multiplicative.ofAdd (e (Pi.single i 1)) :=
      MulEquiv.apply_symm_apply (MulEquiv.ofBijective _ (upperRightBlockHom_bijective hπ N₀ hLs)) _
    have hE' : UpperRightBlock₇ (E (Multiplicative.ofAdd (Pi.single i 1)) : ↥(faceCongruenceSubgroup a b S m σ)) = (e (Pi.single i 1) : Matrix (Fin a) (Fin b) F) :=
      congrArg (fun z => (Multiplicative.toAdd z).1) hE
    rw [hB i]
    show _ = c (UpperRightBlock₇ _)
    rw [hE']
end ParabolicLattice
end WeightedShifting
end
end
section
open NumberField
open AdelicSymplecticBasics (Pl Fv)
open CharactersWithLocalConditions WeilDeligneTheory
open AutomorphyLiftingStatement hiding Pl
open ArithmeticGroupCohomology (GLa GLq rationalToAdelicGL₅ localComponentGL prodGL)
set_option linter.unusedVariables false
noncomputable section
namespace WeightedShifting
namespace SmallMatrixSubgroup
open AutomorphicCohomology AutomorphicCohomology.UnipotentRadicalStructureProof AutomorphicCohomology.BlockMatrixDecomposition AutomorphicCohomology.UnipotentCoordinateConjugation UpperRightBlockCrossTermBound UnipotentCoordinateKernel UnipotentLatticeBijection UnipotentCoordinateStatements
variable {F : Fld} [NumberField F] {a b : ℕ} {S : Finset (Pl F)} {m : Pl F → ℕ} {σ : Finset ℕ}
  {π : ↥(faceCongruenceSubgroup a b S m σ) →* ↥(cong a S m) × ↥(cong b S m ⊓ AutomorphicCohomology.standardParabolic F b σ)}
theorem smallAt_add {w : Pl F} {e : ℕ} {x y : F} (hx : Sm w e x) (hy : Sm w e y) : Sm w e (x + y) := by
  unfold Sm at *; rw [map_add, map_add]; exact SymplecticTransfer.norm_add_le_of_le_local hx hy
theorem smallAt_neg {w : Pl F} {e : ℕ} {x : F} (hx : Sm w e x) : Sm w e (-x) := by
  unfold Sm at *; rw [map_neg, map_neg, norm_neg]; exact hx
theorem smallAt_zero {w : Pl F} {e : ℕ} : Sm w e (0 : F) := by
  unfold Sm; rw [map_zero, map_zero, norm_zero]; unfold SymplecticTransfer.qv; positivity
theorem qv_inv_pow_le_one (w : Pl F) (e : ℕ) : (SymplecticTransfer.qv w)⁻¹ ^ e ≤ 1 :=
  pow_le_one₀ (by unfold SymplecticTransfer.qv; positivity) (inv_le_one_of_one_le₀ (SymplecticTransfer.one_lt_residueCard₇ w).le)
theorem norm_smul_ent (w : Pl F) (s : ℕ) (X : Matrix (Fin a) (Fin b) F) (i : Fin a) (j : Fin b) :
    ‖AutomorphicRepresentationsGL.ev w (algebraMap F (AutomorphicRepresentationsGL.FiniteAdeles₄ F) ((s • X) i j))‖ = ‖(s : Fv F w)‖ * ‖AutomorphicRepresentationsGL.ev w (algebraMap F (AutomorphicRepresentationsGL.FiniteAdeles₄ F) (X i j))‖ := by
  rw [Matrix.smul_apply, nsmul_eq_mul, map_mul, map_mul, map_natCast, map_natCast, norm_mul]
theorem inIntegralDivisibleLattice_add {p : ℕ} {X Y : Matrix (Fin a) (Fin b) F} (hX : InIntegralDivisibleLattice p m X) (hY : InIntegralDivisibleLattice p m Y) : InIntegralDivisibleLattice p m (X + Y) :=
  fun i j => ⟨fun w => smallAt_add ((hX i j).1 w) ((hY i j).1 w), fun w hw => smallAt_add ((hX i j).2 w hw) ((hY i j).2 w hw)⟩
theorem inIntegralDivisibleLattice_neg {p : ℕ} {X : Matrix (Fin a) (Fin b) F} (hX : InIntegralDivisibleLattice p m X) : InIntegralDivisibleLattice p m (-X) :=
  fun i j => ⟨fun w => smallAt_neg ((hX i j).1 w), fun w hw => smallAt_neg ((hX i j).2 w hw)⟩
theorem inIntegralDivisibleLattice_zero {p : ℕ} : InIntegralDivisibleLattice p m (0 : Matrix (Fin a) (Fin b) F) := fun i j => ⟨fun w => smallAt_zero, fun w hw => smallAt_zero⟩
theorem inIntegralDivisibleLattice_nsmul {p : ℕ} (s : ℕ) {X : Matrix (Fin a) (Fin b) F} (hX : InIntegralDivisibleLattice p m X) : InIntegralDivisibleLattice p m (s • X) := by
  intro i j
  refine ⟨fun w => ?_, fun w hw => ?_⟩
  · show ‖_‖ ≤ _
    rw [norm_smul_ent]; exact mul_le_of_le_one_left (norm_nonneg _) (AutomorphicCohomology.DenominatorNormBounds.natNorm_le w s) |>.trans ((hX i j).1 w)
  · show ‖_‖ ≤ _
    rw [norm_smul_ent]; exact mul_le_of_le_one_left (norm_nonneg _) (AutomorphicCohomology.DenominatorNormBounds.natNorm_le w s) |>.trans ((hX i j).2 w hw)
theorem upperRightBlock_inv_of_mem_ker (hπ : IsBlk π) {γ : ↥(faceCongruenceSubgroup a b S m σ)} (hγ : γ ∈ π.ker) : UpperRightBlock₇ γ⁻¹ = -UpperRightBlock₇ γ := by
  have := upperRightBlock_mul_of_mem_ker₂ hπ hγ (π.ker.inv_mem hγ)
  rw [mul_inv_cancel, upperRightBlock_one] at this
  exact (neg_eq_of_add_eq_zero_right this.symm).symm
def N0 (hπ : IsBlk π) (p : ℕ) : Subgroup ↥(faceCongruenceSubgroup a b S m σ) where
  carrier := {γ | γ ∈ π.ker ∧ InIntegralDivisibleLattice p m (UpperRightBlock₇ γ)}
  mul_mem' := fun {x y} hx hy => ⟨π.ker.mul_mem hx.1 hy.1, by rw [upperRightBlock_mul_of_mem_ker₂ hπ hx.1 hy.1]; exact inIntegralDivisibleLattice_add hx.2 hy.2⟩
  one_mem' := ⟨π.ker.one_mem, by rw [upperRightBlock_one]; exact inIntegralDivisibleLattice_zero⟩
  inv_mem' := fun {x} hx => ⟨π.ker.inv_mem hx.1, by rw [upperRightBlock_inv_of_mem_ker hπ hx.1]; exact inIntegralDivisibleLattice_neg hx.2⟩
theorem mk_ker (hπ : IsBlk π) (Y : Matrix (Fin a) (Fin b) F) (h : nG Y ∈ faceCongruenceSubgroup a b S m σ) :
    (⟨nG Y, h⟩ : ↥(faceCongruenceSubgroup a b S m σ)) ∈ π.ker := by
  rw [MonoidHom.mem_ker]
  have hp1 := leviProjection_unipotentBlock (BlockProjectionSurjective.inc a b S m σ ⟨nG Y, h⟩) Y rfl
  refine Prod.ext (Subtype.ext (Units.ext ?_)) (Subtype.ext (Units.ext ?_))
  · rw [(hπ _).1]; exact congrArg (fun z => z.1.val) hp1
  · rw [(hπ _).2]; exact congrArg (fun z => z.2.val) hp1
theorem mk_mem (p : ℕ) {s : ℕ} (hs : ∀ w ∈ S, w ∉ UnitaryTraceFormula.ovP F p → ‖(s : Fv F w)‖ ≤ (SymplecticTransfer.qv w)⁻¹ ^ m w)
    {X : Matrix (Fin a) (Fin b) F} (hX : InIntegralDivisibleLattice p m X) : nG (s • X) ∈ faceCongruenceSubgroup a b S m σ := by
  refine Subgroup.mem_inf.2 ⟨?_, (unipotentElementOfMatrix (σ := σ) (s • X)).2⟩
  show nG (s • X) ∈ cong (a + b) S m
  simp only [cong, Subgroup.mem_iInf, Subgroup.mem_comap, MonoidHom.comp_apply]
  intro w hw
  have e : rationalToAdelicGL₅ F (a + b) (nG (s • X)) = nG ((s • X).map (algebraMap F (AutomorphicRepresentationsGL.FiniteAdeles₄ F))) := map_unipotentBlock _ _
  rw [e]
  refine IntegralityOffFiniteSet.cmpGL_nG_mem_km w (m w) _ fun i j => ?_
  show ‖AutomorphicRepresentationsGL.ev w (algebraMap F (AutomorphicRepresentationsGL.FiniteAdeles₄ F) ((s • X) i j))‖ ≤ _
  rw [norm_smul_ent]
  by_cases hwp : w ∈ UnitaryTraceFormula.ovP F p
  · exact mul_le_of_le_one_left (norm_nonneg _) (AutomorphicCohomology.DenominatorNormBounds.natNorm_le w s) |>.trans ((hX i j).2 w hwp)
  · have h1 : ‖AutomorphicRepresentationsGL.ev w (algebraMap F (AutomorphicRepresentationsGL.FiniteAdeles₄ F) (X i j))‖ ≤ 1 := by simpa using (hX i j).1 w
    exact (mul_le_of_le_one_right (norm_nonneg _) h1).trans (hs w hw hwp)
theorem mk_N0 (hπ : IsBlk π) (p : ℕ) {s : ℕ} (hs : ∀ w ∈ S, w ∉ UnitaryTraceFormula.ovP F p → ‖(s : Fv F w)‖ ≤ (SymplecticTransfer.qv w)⁻¹ ^ m w)
    {X : Matrix (Fin a) (Fin b) F} (hX : InIntegralDivisibleLattice p m X) :
    (⟨nG (s • X), mk_mem (σ := σ) p hs hX⟩ : ↥(faceCongruenceSubgroup a b S m σ)) ∈ N0 hπ p ∧
      UpperRightBlock₇ (⟨nG (s • X), mk_mem (σ := σ) p hs hX⟩ : ↥(faceCongruenceSubgroup a b S m σ)) = s • X := by
  have hb : UpperRightBlock₇ (⟨nG (s • X), mk_mem (σ := σ) p hs hX⟩ : ↥(faceCongruenceSubgroup a b S m σ)) = s • X := upperRightBlock_eq_of_eq_unipotent rfl
  exact ⟨⟨mk_ker hπ _ _, by rw [hb]; exact inIntegralDivisibleLattice_nsmul s hX⟩, hb⟩
end SmallMatrixSubgroup
end WeightedShifting
end
end
section
open NumberField
open AdelicSymplecticBasics (Pl Fv)
open CharactersWithLocalConditions WeilDeligneTheory
open AutomorphyLiftingStatement hiding Pl
open ArithmeticGroupCohomology (GLa GLq rationalToAdelicGL₅ localComponentGL prodGL)
set_option linter.unusedVariables false
noncomputable section
namespace WeightedShifting
namespace DenominatorPowerMembership
open AutomorphicCohomology AutomorphicCohomology.UnipotentRadicalStructureProof AutomorphicCohomology.BlockMatrixDecomposition AutomorphicCohomology.UnipotentCoordinateConjugation UpperRightBlockCrossTermBound UnipotentCoordinateKernel UnipotentLatticeBijection UnipotentCoordinateStatements SmallMatrixSubgroup
variable {F : Fld} [NumberField F] {a b : ℕ} {S : Finset (Pl F)} {m : Pl F → ℕ} {σ : Finset ℕ}
  {π : ↥(faceCongruenceSubgroup a b S m σ) →* ↥(cong a S m) × ↥(cong b S m ⊓ AutomorphicCohomology.standardParabolic F b σ)}
theorem den_prod [IsCMField F] (p : ℕ) [Fact p.Prime] (hYA : CoprimeDenominatorClearing) (hp : UnitaryTraceFormula.ovP F p ⊆ S) {ι : Type} [Fintype ι]
    (f : ι → AutomorphicRepresentationsGL.FiniteAdeles₄ F) : ∃ n : ℕ, n ≠ 0 ∧ n.Coprime p ∧ ∀ w ∉ S, ∀ i, ‖(n : Fv F w) * AutomorphicRepresentationsGL.ev w (f i)‖ ≤ 1 := by
  classical
  choose n hn0 hcop hoff _ using fun i => hYA F p S hp (fun _ => 0) (f i)
  refine ⟨∏ i, n i, Finset.prod_ne_zero_iff.2 fun i _ => hn0 i, Nat.Coprime.prod_left fun i _ => hcop i, fun w hw i => ?_⟩
  rw [← Finset.mul_prod_erase Finset.univ n (Finset.mem_univ i)]
  calc ‖((n i * ∏ j ∈ Finset.univ.erase i, n j : ℕ) : Fv F w) * AutomorphicRepresentationsGL.ev w (f i)‖
        = ‖((∏ j ∈ Finset.univ.erase i, n j : ℕ) : Fv F w)‖ * ‖(n i : Fv F w) * AutomorphicRepresentationsGL.ev w (f i)‖ := by
          rw [Nat.cast_mul, norm_mul, norm_mul, norm_mul]; ring
    _ ≤ 1 := mul_le_one₀ (AutomorphicCohomology.DenominatorNormBounds.natNorm_le w _) (norm_nonneg _) (hoff i w hw)
theorem pow_in [IsCMField F] (hπ : IsBlk π) (p : ℕ) [Fact p.Prime] (hYA : CoprimeDenominatorClearing) (hp : UnitaryTraceFormula.ovP F p ⊆ S)
    (γ : ↥(faceCongruenceSubgroup a b S m σ)) (hγ : γ ∈ π.ker) : ∃ e : ℕ, e.Coprime p ∧ γ ^ e ∈ N0 hπ p := by
  obtain ⟨e, he0, hcop, hoff⟩ := den_prod p hYA hp fun ij : Fin a × Fin b =>
    algebraMap F (AutomorphicRepresentationsGL.FiniteAdeles₄ F) (UpperRightBlock₇ γ ij.1 ij.2)
  refine ⟨e, hcop, π.ker.pow_mem hγ _, ?_⟩
  have hb : UpperRightBlock₇ (γ ^ e) = e • UpperRightBlock₇ γ := by
    apply upperRightBlock_eq_of_eq_unipotent
    rw [← nG_pow_eq_nG_nsmul, ← eq_unipotent_upperRightBlock_of_mem_ker hπ hγ]; rfl
  rw [hb]
  intro i j
  have hS' : ∀ w ∈ S, ‖AutomorphicRepresentationsGL.ev w (algebraMap F (AutomorphicRepresentationsGL.FiniteAdeles₄ F) (UpperRightBlock₇ γ i j))‖ ≤ (SymplecticTransfer.qv w)⁻¹ ^ m w :=
    fun w hw => bd_tr (congruent_map_of_mem_parabolicCongruence γ hw) i j
  refine ⟨fun w => ?_, fun w hw => ?_⟩
  · show ‖_‖ ≤ _
    rw [norm_smul_ent, pow_zero]
    by_cases hw : w ∈ S
    · exact mul_le_one₀ (AutomorphicCohomology.DenominatorNormBounds.natNorm_le w _) (norm_nonneg _) ((hS' w hw).trans (qv_inv_pow_le_one w _))
    · rw [← norm_mul]; exact hoff w hw (i, j)
  · show ‖_‖ ≤ _
    rw [norm_smul_ent]
    exact mul_le_of_le_one_left (norm_nonneg _) (AutomorphicCohomology.DenominatorNormBounds.natNorm_le w _) |>.trans (hS' w (hp hw))
end DenominatorPowerMembership
end WeightedShifting
end
end
section
open NumberField
open AdelicSymplecticBasics (Pl Fv)
open CharactersWithLocalConditions WeilDeligneTheory
open AutomorphyLiftingStatement hiding Pl
open ArithmeticGroupCohomology (GLa GLq rationalToAdelicGL₅ localComponentGL prodGL)
set_option linter.unusedVariables false
noncomputable section
namespace WeightedShifting
namespace LatticeStabiliser
open AutomorphicCohomology AutomorphicCohomology.UnipotentRadicalStructureProof AutomorphicCohomology.BlockMatrixDecomposition AutomorphicCohomology.UnipotentCoordinateConjugation UnipotentCoordinateStatements
variable {F : Fld} [NumberField F] {a b : ℕ} {S : Finset (Pl F)} {m : Pl F → ℕ} {σ : Finset ℕ}
theorem stab_mem (p : ℕ) [Fact p.Prime] {ιP : ↥(faceCongruenceSubgroup a b S m σ) →* AutomorphicCohomology.parJ (AutomorphicRepresentationsGL.FiniteAdeles₄ F) (a + b) a}
    (hι : ∀ γ, (ιP γ).1 = rationalToAdelicGL₅ F (a + b) γ.1) (g : AutomorphicCohomology.parJ (AutomorphicRepresentationsGL.FiniteAdeles₄ F) (a + b) a) {ng : ℕ} (hng0 : ng ≠ 0)
    (hng : ∀ w ∉ S, ∀ i j, ‖(ng : Fv F w) * AutomorphicRepresentationsGL.ev w (g.1.val i j)‖ ≤ 1 ∧ ‖(ng : Fv F w) * AutomorphicRepresentationsGL.ev w ((g.1⁻¹).val i j)‖ ≤ 1)
    (γ : ↥(faceCongruenceSubgroup a b S m σ)) (Y : Matrix (Fin a) (Fin b) F) (hγ : γ.1 = nG Y)
    (hY : ∀ w ∉ S, ∀ i j, ‖AutomorphicRepresentationsGL.ev w (algebraMap F (AutomorphicRepresentationsGL.FiniteAdeles₄ F) (Y i j))‖ ≤ ‖(ng : Fv F w)‖ * ‖(ng : Fv F w)‖ * 1) :
    γ ∈ ArithmeticGroupCohomology.stabAt ιP (ParabolicLevelFullAtS p a b S) g := by
  have hι' : (ιP γ).1 = nG (Y.map (algebraMap F (AutomorphicRepresentationsGL.FiniteAdeles₄ F))) := by rw [hι γ, hγ]; exact map_unipotentBlock _ Y
  have hι'' : ((ιP γ)⁻¹).1 = nG (-(Y.map (algebraMap F (AutomorphicRepresentationsGL.FiniteAdeles₄ F)))) := by
    rw [Subgroup.coe_inv, hι', nG_neg_eq_inv]
  simp only [ArithmeticGroupCohomology.stabAt, Subgroup.mem_comap, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, MulAut.conj_apply, inv_inv]
  show (g⁻¹ * ιP γ * g).1 ∈ (hyperspecialAwayLevel p (a + b) S).K
  simp only [hyperspecialAwayLevel, ArithmeticGroupCohomology.Level.triv, prodGL, Subgroup.mem_iInf, Subgroup.mem_comap]
  intro w
  by_cases hw : w ∈ S
  · simp [hw]
  simp only [hw, if_false]
  have hd : 0 < ‖(ng : Fv F w)‖ := AutomorphicCohomology.DenominatorNormBounds.natNorm_pos w hng0
  have hG : ∀ i j, ‖AutomorphicRepresentationsGL.ev w (g.1.val i j)‖ ≤ ‖(ng : Fv F w)‖⁻¹ := fun i j =>
    AutomorphicCohomology.UnipotentEntryBounds.inv_bd hd (by rw [← norm_mul]; exact (hng w hw i j).1)
  have hG' : ∀ i j, ‖AutomorphicRepresentationsGL.ev w ((g.1⁻¹).val i j)‖ ≤ ‖(ng : Fv F w)‖⁻¹ := fun i j =>
    AutomorphicCohomology.UnipotentEntryBounds.inv_bd hd (by rw [← norm_mul]; exact (hng w hw i j).2)
  have hZ : ∀ i j, ‖AutomorphicRepresentationsGL.ev w ((Y.map (algebraMap F (AutomorphicRepresentationsGL.FiniteAdeles₄ F))) i j)‖ ≤ ‖(ng : Fv F w)‖ * ‖(ng : Fv F w)‖ * 1 :=
    fun i j => hY w hw i j
  have hZ' : ∀ i j, ‖AutomorphicRepresentationsGL.ev w ((-(Y.map (algebraMap F (AutomorphicRepresentationsGL.FiniteAdeles₄ F)))) i j)‖ ≤ ‖(ng : Fv F w)‖ * ‖(ng : Fv F w)‖ * 1 :=
    fun i j => by rw [Matrix.neg_apply, map_neg, norm_neg]; exact hZ i j
  have e : (g⁻¹ * ιP γ * g)⁻¹ = g⁻¹ * (ιP γ)⁻¹ * g := by group
  have hinv : (localComponentGL w (g⁻¹ * ιP γ * g).1)⁻¹ = localComponentGL w (g⁻¹ * (ιP γ)⁻¹ * g).1 := by
    rw [← map_inv, ← Subgroup.coe_inv, e]
  have h1 : SymplecticTransfer.Cong w 0 (localComponentGL w (g⁻¹ * ιP γ * g).1).val := by
    intro i j
    rw [AutomorphicCohomology.ConjugateLevelMembership.conj_eq, hι', pow_zero]
    exact AutomorphicCohomology.ConjugateLevelMembership.key_in w g.1 _ hd hG hG' zero_le_one hZ i j
  have h2 : SymplecticTransfer.Cong w 0 ((localComponentGL w (g⁻¹ * ιP γ * g).1)⁻¹).val := by
    rw [hinv]
    intro i j
    rw [AutomorphicCohomology.ConjugateLevelMembership.conj_eq, hι'', pow_zero]
    exact AutomorphicCohomology.ConjugateLevelMembership.key_in w g.1 _ hd hG hG' zero_le_one hZ' i j
  exact ((SymplecticTransfer.mem_principalCongruenceSubgroupGL_iff (m := 0)).1 (SymplecticTransfer.mem_principalCongruenceSubgroupGL.2 ⟨h1, h2⟩)).1
end LatticeStabiliser
end WeightedShifting
end
end
section
open NumberField
open AdelicSymplecticBasics (Pl Fv)
open CharactersWithLocalConditions WeilDeligneTheory
open AutomorphyLiftingStatement hiding Pl
open ArithmeticGroupCohomology (GLa GLq rationalToAdelicGL₅ localComponentGL prodGL)
set_option linter.unusedVariables false
noncomputable section
namespace WeightedShifting
namespace UnipotentCoordinateLattice
open AutomorphicCohomology AutomorphicCohomology.UnipotentRadicalStructureProof AutomorphicCohomology.BlockMatrixDecomposition AutomorphicCohomology.UnipotentCoordinateConjugation UnipotentCoordinateStatements UnipotentCoordinateKernel SmallMatrixSubgroup DenominatorPowerMembership
theorem coordinateLattice_of_coordinateHom (hYC : LatticeCoordinatesAdditive) : UpperRightBlockCoordsModPrimePowLattice := by
  intro F _ _ p _ a b k S m σ ιP π ha hb hk hS hp hm hι hπ
  obtain ⟨c, hc, hL⟩ := hYC F p a b k m hk hm
  have hyadd : ∀ g h : ↥(faceCongruenceSubgroup a b S m σ), c (UpperRightBlock₇ (g * h)) = c (UpperRightBlock₇ g) + c (UpperRightBlock₇ h) := fun g h => coords_upperRightBlock_mul p c hc hp g h
  obtain ⟨s₁, hs₁0, hs₁c, -, hs₁⟩ := PrimeToPPart.unipotentCoordinateA_holds F p S hp m 0
  refine ⟨fun γ => c (UpperRightBlock₇ γ), hyadd, ?_, fun g => ?_⟩
  · refine ParabolicLattice.hasLatticeOfIndexPrimeTo_of_pow_mem hπ p c hyadd hL π.ker (N0 hπ p) le_rfl (fun γ hγ => hγ.1) s₁ hs₁c (fun γ hγ => hγ.2)
      (fun X hX => ?_) (fun γ hγ => pow_in hπ p PrimeToPPart.unipotentCoordinateA_holds hp γ hγ)
    exact ⟨_, (mk_N0 hπ p hs₁ hX).1, (mk_N0 hπ p hs₁ hX).2⟩
  · obtain ⟨ng, hng0, hngc, hng⟩ := den_prod p PrimeToPPart.unipotentCoordinateA_holds hp
      (fun ijb : Fin (a + b) × Fin (a + b) × Bool => if ijb.2.2 then g.1.val ijb.1 ijb.2.1 else (g.1⁻¹).val ijb.1 ijb.2.1)
    have hs : ∀ w ∈ S, w ∉ UnitaryTraceFormula.ovP F p → ‖((s₁ * ng * ng : ℕ) : Fv F w)‖ ≤ (SymplecticTransfer.qv w)⁻¹ ^ m w := fun w hw hwp => by
      rw [Nat.cast_mul, Nat.cast_mul, norm_mul, norm_mul, mul_assoc]
      exact (mul_le_of_le_one_right (norm_nonneg _) (mul_le_one₀ (AutomorphicCohomology.DenominatorNormBounds.natNorm_le w ng) (norm_nonneg _)
        (AutomorphicCohomology.DenominatorNormBounds.natNorm_le w ng))).trans (hs₁ w hw hwp)
    have hsc : (s₁ * ng * ng).Coprime p := Nat.Coprime.mul_left (Nat.Coprime.mul_left hs₁c hngc) hngc
    have hg : ∀ w ∉ S, ∀ i j, ‖(ng : Fv F w) * AutomorphicRepresentationsGL.ev w (g.1.val i j)‖ ≤ 1 ∧
        ‖(ng : Fv F w) * AutomorphicRepresentationsGL.ev w ((g.1⁻¹).val i j)‖ ≤ 1 := fun w hw i j =>
      ⟨by simpa using hng w hw (i, j, true), by simpa using hng w hw (i, j, false)⟩
    have hN₀ : N0 hπ p ⊓ ArithmeticGroupCohomology.stabAt ιP (ParabolicLevelFullAtS p a b S) g ≤ π.ker ⊓ ArithmeticGroupCohomology.stabAt ιP (ParabolicLevelFullAtS p a b S) g :=
      inf_le_inf_right _ fun γ hγ => hγ.1
    refine ParabolicLattice.hasLatticeOfIndexPrimeTo_of_pow_mem hπ p c hyadd hL _ _ inf_le_left hN₀ (s₁ * ng * ng) hsc (fun γ hγ => hγ.1.2)
      (fun X hX => ?_) (fun γ hγ => ?_)
    · obtain ⟨h0, hb'⟩ := mk_N0 (σ := σ) hπ p hs hX
      refine ⟨_, ⟨h0, ?_⟩, hb'⟩
      refine LatticeStabiliser.stab_mem p hι g hng0 hg _ ((s₁ * ng * ng) • X) rfl fun w hw i j => ?_
      rw [norm_smul_ent]
      have hX1 : ‖AutomorphicRepresentationsGL.ev w (algebraMap F (AutomorphicRepresentationsGL.FiniteAdeles₄ F) (X i j))‖ ≤ 1 := by simpa using (hX i j).1 w
      have hs1 : ‖(s₁ : Fv F w)‖ ≤ 1 := AutomorphicCohomology.DenominatorNormBounds.natNorm_le w s₁
      calc ‖((s₁ * ng * ng : ℕ) : Fv F w)‖ * ‖AutomorphicRepresentationsGL.ev w (algebraMap F (AutomorphicRepresentationsGL.FiniteAdeles₄ F) (X i j))‖
            ≤ ‖((s₁ * ng * ng : ℕ) : Fv F w)‖ * 1 := mul_le_mul_of_nonneg_left hX1 (norm_nonneg _)
        _ = ‖(s₁ : Fv F w)‖ * (‖(ng : Fv F w)‖ * ‖(ng : Fv F w)‖) := by
            rw [Nat.cast_mul, Nat.cast_mul, norm_mul, norm_mul]; ring
        _ ≤ ‖(ng : Fv F w)‖ * ‖(ng : Fv F w)‖ * 1 := by
            rw [mul_one]; exact mul_le_of_le_one_left (by positivity) hs1
    · obtain ⟨e, he, hpow⟩ := pow_in hπ p PrimeToPPart.unipotentCoordinateA_holds hp γ hγ.1
      exact ⟨e, he, hpow, Subgroup.pow_mem _ hγ.2 e⟩
end UnipotentCoordinateLattice
end WeightedShifting
end
end
section
set_option linter.unusedVariables false
namespace WeightedShifting
namespace DeepLevelCoordinateReduction
theorem deepLevelUnipotentCoordinateHom_of_yc (hYC : UnipotentCoordinateStatements.LatticeCoordinatesAdditive) : DeepLevelUnipotentCoordinateHom :=
  CongruenceParabolicEmbedding.deepLevelUnipotentCoordinateHom_of BlockProjectionSurjective.blk_holds (UnipotentCoordinateLattice.coordinateLattice_of_coordinateHom hYC) UnipotentDensity.dense_holds
end DeepLevelCoordinateReduction
end WeightedShifting
end
