import Mathlib.FieldTheory.IsAlgClosed.Classification
import Gln.ForMathlib.Compatibility.MemLp
import Mathlib.NumberTheory.Padics.Complex
import Mathlib.Topology.Algebra.Module.Cardinality
import Mathlib.Analysis.Complex.Cardinality
import Mathlib.Algebra.AlgebraicCard
import Mathlib.Analysis.Complex.Polynomial.Basic
import Gln.Functoriality.SmallRank.GaloisRepresentations.LiftingRings.FontaineLaffailleStatements
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.Polarisations.SymmetricPairing
import Gln.Reciprocity.RegularWeight.LinearAlgebra.Matrices.UltrametricPerturbation
import Mathlib.Topology.Algebra.InfiniteSum.Nonarchimedean
import Mathlib.RingTheory.Polynomial.Cyclotomic.Roots
import Mathlib.RingTheory.PowerSeries.Inverse
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import Mathlib.RingTheory.PowerSeries.Derivative
import Mathlib.RingTheory.Ideal.Quotient.Operations
section

open Cardinal

noncomputable section
namespace DeRhamReciprocity.N
namespace PadicComplexIso

theorem padic_le (p : ℕ) [Fact p.Prime] : #ℚ_[p] ≤ 𝔠 := by
  have h1 : #ℚ_[p] ≤ #(CauSeq ℚ (padicNorm p)) :=
    Cardinal.mk_le_of_surjective (f := fun s => (CauSeq.Completion.mk s : ℚ_[p])) (fun x =>
      Quotient.inductionOn (x : CauSeq.Completion.Cauchy (padicNorm p)) fun s => ⟨s, rfl⟩)
  have h2 : #(CauSeq ℚ (padicNorm p)) ≤ #(ℕ → ℚ) := Cardinal.mk_subtype_le _
  have h3 : #(ℕ → ℚ) = 𝔠 := by
    rw [← Cardinal.power_def, Cardinal.mkRat, Cardinal.mk_nat, Cardinal.aleph0_power_aleph0]
  exact h1.trans (h2.trans h3.le)

theorem card_eq (p : ℕ) [Fact p.Prime] : #(PadicAlgCl p) = 𝔠 := by
  apply le_antisymm
  · refine (Algebra.IsAlgebraic.cardinalMk_le_max ℚ_[p] (PadicAlgCl p)).trans (max_le (padic_le p) ?_)
    exact Cardinal.aleph0_le_continuum
  · exact (continuum_le_cardinal_of_nontriviallyNormedField ℚ_[p]).trans
      (Cardinal.mk_le_of_injective (algebraMap ℚ_[p] (PadicAlgCl p)).injective)

theorem io (p : ℕ) [Fact p.Prime] : Nonempty (PadicAlgCl p ≃+* ℂ) := by
  exact IsAlgClosed.ringEquiv_of_equiv_of_charZero (by rw [card_eq]; exact Cardinal.aleph0_lt_continuum)
    (Cardinal.eq.1 (by rw [card_eq, Cardinal.mk_complex]))

end PadicComplexIso
end DeRhamReciprocity.N
end
end
section

open Matrix

noncomputable section
namespace DeRhamReciprocity.N
namespace JordanShapeGrading
open TameTaylorWilesSystems.TameRingJordanTypes
variable {a : ℕ} (μ : Sh a) (F : Type) [Field F]

def hv (x : Fin a) : ℤ := (μ.ν (μ.blk x) : ℤ) - 1 - 2 * μ.lev x
def cv (x : Fin a) : ℤ := ((μ.lev x : ℤ) + 1) * ((μ.ν (μ.blk x) : ℤ) - 1 - μ.lev x)
def dv (x : Fin a) : ℤ := (μ.lev x : ℤ) * ((μ.ν (μ.blk x) : ℤ) - μ.lev x)
def fM : Matrix (Fin a) (Fin a) F := fun x y =>
  if μ.blk x = μ.blk y ∧ μ.lev y + 1 = μ.lev x then (cv μ y : F) else 0
def hM : Matrix (Fin a) (Fin a) F := diagonal fun x => (hv μ x : F)

theorem formMatrix_mul_eq_diagonal (x z : Fin a) : (μ.J F 1 * fM μ F) x z = diagonal (fun x => (cv μ x : F)) x z := by
  rw [mul_apply, diagonal_apply]
  by_cases hx : μ.lev x + 1 < μ.ν (μ.blk x)
  · obtain ⟨y, hy1, hy2⟩ := μ.ex _ _ hx
    rw [Finset.sum_eq_single y]
    · simp only [Sh.J, fM, hy1, hy2, true_and, if_true, one_mul]
      by_cases e : x = z
      · subst e; simp
      · rw [if_neg e, if_neg]
        exact fun h => e (μ.inj _ _ h.1 (by omega))
    · intro b _ hb
      rw [Sh.J, if_neg, zero_mul]
      rintro ⟨h1, h2⟩
      exact hb (μ.inj _ _ (h1.symm.trans hy1.symm) (by omega))
    · simp
  · rw [Finset.sum_eq_zero]
    · have h0 : cv μ x = 0 := by
        have := μ.lt x
        have e : (μ.ν (μ.blk x) : ℤ) - 1 - μ.lev x = 0 := by omega
        rw [cv, e, mul_zero]
      split_ifs with e
      · subst e; rw [h0]; simp
      · rfl
    · intro y _
      rw [Sh.J, if_neg, zero_mul]
      rintro ⟨h1, h2⟩
      have := μ.lt y
      rw [← h1] at this
      omega

theorem fJ (x z : Fin a) : (fM μ F * μ.J F 1) x z = diagonal (fun x => (dv μ x : F)) x z := by
  rw [diagonal_apply]
  by_cases hz : 1 ≤ μ.lev z
  · obtain ⟨w, hw1, hw2⟩ := μ.down z (j := μ.lev z - 1) (by omega)
    rw [μ.mul_J _ hw1 (by omega)]
    simp only [fM]
    by_cases e : x = z
    · subst e
      rw [if_pos ⟨hw1.symm, by omega⟩, if_pos rfl]
      congr 1
      simp only [cv, dv, hw1, hw2]
      push_cast [Nat.cast_sub hz]
      ring
    · rw [if_neg e, if_neg]
      exact fun h => e (μ.inj _ _ (h.1.trans hw1) (by omega))
  · rw [μ.mul_J0 _ (by omega)]
    split_ifs with e
    · subst e
      have : μ.lev x = 0 := by omega
      simp [dv, this]
    · rfl

theorem hJ : hM μ F * μ.J F 1 - μ.J F 1 * hM μ F = (2 : F) • μ.J F 1 := by
  ext x y
  simp only [hM, Matrix.sub_apply, diagonal_mul, mul_diagonal, Matrix.smul_apply, Sh.J, smul_eq_mul]
  split_ifs with h
  · have e : hv μ x = hv μ y + 2 := by simp only [hv, h.1]; omega
    rw [e]; push_cast; ring
  · simp

theorem hF : hM μ F * fM μ F - fM μ F * hM μ F = -((2 : F) • fM μ F) := by
  ext x y
  simp only [hM, Matrix.sub_apply, diagonal_mul, mul_diagonal, Matrix.smul_apply, fM, smul_eq_mul, Matrix.neg_apply]
  split_ifs with h
  · have e : hv μ x = hv μ y - 2 := by simp only [hv, h.1]; omega
    rw [e]; push_cast; ring
  · simp

theorem jFH : μ.J F 1 * fM μ F - fM μ F * μ.J F 1 = hM μ F := by
  ext x z
  rw [Matrix.sub_apply, formMatrix_mul_eq_diagonal, fJ, hM, diagonal_apply, diagonal_apply, diagonal_apply]
  split_ifs
  · simp only [cv, dv, hv]; push_cast; ring
  · simp

end JordanShapeGrading
end DeRhamReciprocity.N
end
end
section

open scoped NumberField Polynomial Matrix Pointwise Classical
open Polynomial NumberField IsDedekindDomain DworkFamily.St
set_option linter.unusedVariables false
noncomputable section
namespace DeRhamReciprocity.N.InducedRepProperties.InducedIrreducibleFinite
open RegularReciprocity RegularReciprocity.St

theorem nodup_disj {I : Type} [Fintype I] (f : I → Multiset ℤ) (h : (∑ i, f i).Nodup) (i i' : I) (hne : i ≠ i') :
    Disjoint (f i) (f i') := by
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i),
    ← Finset.add_sum_erase _ _ (Finset.mem_erase.2 ⟨hne.symm, Finset.mem_univ i'⟩), ← add_assoc] at h
  exact (Multiset.nodup_add.1 (Multiset.nodup_add.1 h).1).2.2

theorem irreducible_of_cyclotomic_ker_le (B : Basic) (H : Hodge) {p d N : ℕ} [Fact p.Prime] {I : Type} [Fintype I] (L M : Fld) (x : I → AbsGaloisRat)
    (Z : Rep p d) (V : Rep p N) (ν : HTw p) (hfdM : IsFiniteOverRat M) (hLM : L ≤ M) (hst : Stable (Gal L) M)
    (hx : ∀ i, eps p (x i) = 1) (hd : 0 < d) (hiZ : IrrInf M Z) (hgZ : Geo .dR M ν Z) (hV : IsRep L V)
    (hind : IsInd L M x Z V) (hreg : ∃ j : Qb →+* Ql p, (∑ i, ν (j.comp (x i : Qb →+* Qb))).Nodup)
    (K : Fld) (hfdK : IsFiniteOverRat K) (hLK : L ≤ K) (hK : ∀ g ∈ Gal L, eps p g = 1 → g ∈ Gal K) : Irr K V := by
  have hfdL : IsFiniteOverRat L := ((B.gal.1 L M).2.2.2 hfdM hLM).1
  have hZM : IsRep M Z := hgZ.rep
  have hI := (B.ind p d L M I x Z hfdM hLM hZM).2 N V hV hind
  have hreps : Reps L M x := hind.1
  have hxL : ∀ i, x i ∈ Gal L := hreps.1
  have hxK : ∀ i, x i ∈ Gal K := fun i => hK _ (hxL i) (hx i)
  have hindK : IsInd K (K ⊔ M) x Z V :=
    hI.2.2.2.2.2.2 K x hLK (fun i => ⟨hxK i, by rw [inv_mul_cancel]; exact one_mem _⟩)
  have hfdKM : IsFiniteOverRat (K ⊔ M) := (B.gal.1 K M).2.2.1 hfdK hfdM
  have hgKM : Gal (K ⊔ M) = Gal K ⊓ Gal M := (B.gal.1 K M).2.1
  have hMKM : M ≤ K ⊔ M := le_sup_right
  have hKKM : K ≤ K ⊔ M := le_sup_left
  have hGM : Gal M ≤ Gal L := (B.gal.1 L M).1.2 hLM
  have hGK : Gal K ≤ Gal L := (B.gal.1 L K).1.2 hLK
  have hVK : IsRep K V := ((B.ops _ _ L V hfdL hV).2.2.2.2.2 K hfdK hLK).1
  have hZKM : IsRep (K ⊔ M) Z := ((B.ops p d M Z hfdM hZM).2.2.2.2.2 _ hfdKM hMKM).1
  have hirr : Irr (K ⊔ M) Z := by
    intro W hW
    exact hiZ W fun g hg he1 v hv => hW g (by rw [hgKM]; exact ⟨hK g (hGM hg) he1, hg⟩) v hv
  have hmv : ∀ s ∈ Gal L, Moves s M M := (((B.gal.1 L M).2.2.2 hfdM hLM).2.2.1).1 hst
  have hmvKM : ∀ s ∈ Gal K, Moves s (K ⊔ M) (K ⊔ M) := fun s hs g => by
    rw [hgKM]; simp only [Subgroup.mem_inf]; rw [hmv s (hGK hs) g, ConjugateIrreducibilityLemmas.conjIff (Gal K) s g hs]
  have hstKM : Stable (Gal K) (K ⊔ M) := (((B.gal.1 K (K ⊔ M)).2.2.2 hfdKM hKKM).2.2.1).2 hmvKM
  have hcrit := ((B.ind p d K (K ⊔ M) I x Z hfdKM hKKM hZKM).2 _ V hVK hindK).2.2.2.2.2.1 hd hstKM hirr
  refine hcrit.2 fun i i' ht => ?_
  by_contra hne
  obtain ⟨j, hj⟩ := hreg
  have hdis := nodup_disj _ hj i i' hne
  have hirri : Irr (K ⊔ M) (conjugateRep (x i) Z) :=
    ((B.ops p d (K ⊔ M) _ hfdKM hZKM).2.2.2.1 (x i) _ (hmvKM _ (hxK i))).2.1 hirr
  have he := ConjugateIrreducibilityLemmas.wt_eq B H M (K ⊔ M) (x i) (x i') hfdM hfdKM hMKM (hmv _ (hxL i)) (hmv _ (hxL i')) Z ν hZM
    hirri hgZ ht j
  rw [he] at hdis
  have hcard : 0 < (ν (j.comp (x i' : Qb →+* Qb))).card := by rw [hgZ.card]; exact hd
  obtain ⟨y, hy⟩ := Multiset.card_pos_iff_exists_mem.1 hcard
  exact Multiset.disjoint_left.1 hdis hy hy

end DeRhamReciprocity.N.InducedRepProperties.InducedIrreducibleFinite
end
end
section

open scoped NumberField Polynomial Matrix Pointwise Classical
open Polynomial NumberField IsDedekindDomain DworkFamily.St
set_option linter.unusedVariables false
noncomputable section
namespace DeRhamReciprocity.N.InducedRepProperties.InducedIrreducibleInfinite
open RegularReciprocity RegularReciprocity.St

theorem irrInf (B : Basic) (H : Hodge) {p d N : ℕ} [Fact p.Prime] {I : Type} [Fintype I] (L M : Fld) (x : I → AbsGaloisRat)
    (Z : Rep p d) (V : Rep p N) (ν : HTw p) (hfdM : IsFiniteOverRat M) (hLM : L ≤ M) (hst : Stable (Gal L) M)
    (hx : ∀ i, eps p (x i) = 1) (hd : 0 < d) (hiZ : IrrInf M Z) (hgZ : Geo .dR M ν Z) (hV : IsRep L V)
    (hind : IsInd L M x Z V) (hreg : ∃ j : Qb →+* Ql p, (∑ i, ν (j.comp (x i : Qb →+* Qb))).Nodup)
    (hN : 0 < N) : IrrInf L V := by
  have hfdL : IsFiniteOverRat L := ((B.gal.1 L M).2.2.2 hfdM hLM).1
  have irrK' := fun K hfdK hLK hK =>
    InducedIrreducibleFinite.irreducible_of_cyclotomic_ker_le B H L M x Z V ν hfdM hLM hst hx hd hiZ hgZ hV hind hreg K hfdK hLK hK
  have hirrL : Irr L V := irrK' L hfdL le_rfl (fun g hg _ => hg)
  obtain ⟨K, m, c, y, σ, hfdK, hLK, hKe, hm, hσK, hσi, hyind⟩ := B.cliff p N L V hfdL hN hV hirrL
  have hGK : Gal K ≤ Gal L := (B.gal.1 L K).1.2 hLK
  have hyL : ∀ i, y i ∈ Gal L := hyind.1.1
  have heps := fun a b => (B.ab.2 p).2.2.2.1 a b
  have h1 : eps p (1 : AbsGaloisRat) = 1 := by
    have e := (heps 1 1).1
    rw [one_mul] at e
    have h0 := (heps 1 1).2
    exact mul_left_cancel₀ h0 (e.symm.trans (mul_one _).symm)
  have hconj : ∀ s g, eps p g = 1 → eps p (s⁻¹ * g * s) = 1 := by
    intro s g hg
    rw [(heps _ _).1, (heps _ _).1, hg, mul_one, ← (heps s⁻¹ s).1, inv_mul_cancel, h1]
  obtain ⟨K', hfdK', hK'⟩ := ConjugateIrreducibilityLemmas.core B L K y hfdL hfdK
  have hLK' : L ≤ K' := (B.gal.1 L K').1.1 (fun g hg => ((hK' g).1 hg).1)
  have hirrK' : Irr K' V := irrK' K' hfdK' hLK' (fun g hg he => (hK' g).2
    ⟨hg, fun i => hKe _ (mul_mem (mul_mem (inv_mem (hyL i)) hg) (hyL i)) (hconj _ _ he)⟩)
  have hVK' : IsRep K' V := ((B.ops _ _ L V hfdL hV).2.2.2.2.2 K' hfdK' hLK').1
  have hIy := (B.ind p m L K (Fin c) y σ hfdK hLK hσK).2 _ V hV hyind
  have hsum := hIy.2.2.1 (Gal K') (fun i g hg => ⟨((hK' g).1 hg).1, ((hK' g).1 hg).2 i⟩)
  have hc1 := ((B.bn p N K' V hfdK' hVK').2.2.2.2 (Fin c) (fun _ => m) (fun i => conjugateRep (y i) σ) hsum).2.2.2.2
    hN hirrK' (fun _ => hm)
  have hc : c = 1 := by simpa using hc1
  subst hc
  have hs : y 0 ∈ Gal K := by
    obtain ⟨i, hi, -⟩ := hyind.1.2 1 (one_mem _)
    have hi0 : i = 0 := Subsingleton.elim _ _
    rw [hi0, mul_one] at hi
    simpa using hi
  have hmv : Moves (y 0) K K := fun g => (ConjugateIrreducibilityLemmas.conjIff (Gal K) (y 0) g hs).symm
  have hcj := (B.ops p m K σ hfdK hσK).2.2.2.1 (y 0) K hmv
  have hmc : m = N := by simpa using hIy.1.symm
  obtain ⟨ρ', htr', hrep', -, hinf'⟩ := ConjugateIrreducibilityLemmas.castRep hmc (conjugateRep (y 0) σ)
  have hVK : IsRep K V := ((B.ops _ _ L V hfdL hV).2.2.2.2.2 K hfdK hLK).1
  have htr : ∀ g ∈ Gal K, trc V g = trc ρ' g := by
    intro g hg
    rw [htr', hIy.2.1 g (hGK hg), Fin.sum_univ_one, if_pos ((ConjugateIrreducibilityLemmas.conjIff _ _ _ hs).2 hg)]
    rfl
  have hiso := (B.bn p _ K V hfdK hVK).2.1 ρ' (hrep' K hcj.1) (irrK' K hfdK hLK hKe) htr
  have hiso' := ((B.ops p _ K V hfdK hVK).2.2.2.2.1 ρ' hiso).2.1
  have hinfK : IrrInf K V := ((B.ops p _ K ρ' hfdK (hrep' K hcj.1)).2.2.2.2.1 V hiso').2.2.2.1 (hinf' K (hcj.2.2.1 hσi))
  exact ((B.ops p _ L V hfdL hV).2.2.2.2.2 K hfdK hLK).2.2.1 hinfK

end DeRhamReciprocity.N.InducedRepProperties.InducedIrreducibleInfinite
end
end
section

open scoped Classical
open Filter Topology
noncomputable section
namespace DeRhamReciprocity.TateCurveTheta.LaurentSummability
variable {p : ℕ} [Fact p.Prime]

theorem summable_iff_tendsto_cofinite_zero_padicComplex {ι : Type*} (f : ι → ℂ_[p]) : Summable f ↔ Tendsto f cofinite (𝓝 0) :=
  NonarchimedeanAddGroup.summable_iff_tendsto_cofinite_zero f

theorem summable_mul_prod_padicComplex {α β : Type*} {f : α → ℂ_[p]} {g : β → ℂ_[p]} (hf : Summable f) (hg : Summable g) :
    Summable (fun i : α × β => f i.1 * g i.2) :=
  (summable_iff_tendsto_cofinite_zero_padicComplex _).2 (tendsto_mul_cofinite_nhds_zero hf.tendsto_cofinite_zero hg.tendsto_cofinite_zero)

theorem hs_prod {α β : Type*} {f : α → ℂ_[p]} {g : β → ℂ_[p]} {a b : ℂ_[p]} (hf : HasSum f a)
    (hg : HasSum g b) : HasSum (fun i : α × β => f i.1 * g i.2) (a * b) :=
  hf.mul hg (summable_mul_prod_padicComplex hf.summable hg.summable)

theorem summable_of_norm_le_padicComplex {ι : Type*} {f g : ι → ℂ_[p]} (hg : Summable g) (h : ∀ i, ‖f i‖ ≤ ‖g i‖) :
    Summable f := by
  rw [summable_iff_tendsto_cofinite_zero_padicComplex]
  have h2 := hg.tendsto_cofinite_zero
  rw [tendsto_zero_iff_norm_tendsto_zero] at h2 ⊢
  exact squeeze_zero (fun i => norm_nonneg _) h h2

theorem nrm_int (n : ℤ) : ‖(n : ℂ_[p])‖ ≤ 1 := IsUltrametricDist.norm_intCast_le_one _ n

theorem nrm_hs_le {ι : Type*} {f : ι → ℂ_[p]} {s : ℂ_[p]} {C : ℝ} (hs : HasSum f s) (hC : 0 ≤ C)
    (h : ∀ i, ‖f i‖ ≤ C) : ‖s‖ ≤ C := by
  have h1 := (continuous_norm.tendsto s).comp hs
  exact le_of_tendsto' h1 (fun t => IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg hC
    (fun i _ => h i))

theorem norm_intCast_pow_mul_le (k : ℕ) (n : ℤ) (x : ℂ_[p]) : ‖(n : ℂ_[p]) ^ k * x‖ ≤ ‖x‖ := by
  rw [norm_mul, norm_pow]
  exact mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) (nrm_int n))

theorem laurent_summable_pow_mul {a : ℤ → ℂ_[p]} {f : ℂ_[p]ˣ → ℂ_[p]} (h : HasL a f) (u : ℂ_[p]ˣ) (k : ℕ) :
    Summable (fun n : ℤ => (n : ℂ_[p]) ^ k * a n * ((u ^ n : ℂ_[p]ˣ) : ℂ_[p])) :=
  summable_of_norm_le_padicComplex (h u).summable (fun n => by rw [mul_assoc]; exact norm_intCast_pow_mul_le k n _)

theorem laurent_coeff_summable {a : ℤ → ℂ_[p]} {f : ℂ_[p]ˣ → ℂ_[p]} (h : HasL a f) : Summable a := by
  have := (h 1).summable
  simpa using this

def jt (a : ℤ → ℂ_[p]) (k : ℕ) (u : ℂ_[p]ˣ) : ℂ_[p] :=
  ∑' n : ℤ, (n : ℂ_[p]) ^ k * a n * ((u ^ n : ℂ_[p]ˣ) : ℂ_[p])

theorem jet_laurent_and_zero_eq {a : ℤ → ℂ_[p]} {f : ℂ_[p]ˣ → ℂ_[p]} (h : HasL a f) : Jet (jt a) ∧ jt a 0 = f := by
  refine ⟨⟨a, fun k u => (laurent_summable_pow_mul h u k).hasSum⟩, ?_⟩
  funext u
  simp only [jt, pow_zero, one_mul]
  exact (h u).tsum_eq

end DeRhamReciprocity.TateCurveTheta.LaurentSummability
end
end
section

open scoped Classical
noncomputable section
namespace DeRhamReciprocity.TateCurveTheta.LaurentProduct
variable {p : ℕ} [Fact p.Prime]

def shearReindex : ℤ × ℤ ≃ ℤ × ℤ where
  toFun x := (x.2, x.1 - x.2)
  invFun y := (y.1 + y.2, y.1)
  left_inv x := by simp
  right_inv y := by simp

theorem laurent_mul_convolution {a b : ℤ → ℂ_[p]} {f g : ℂ_[p]ˣ → ℂ_[p]} (ha : HasL a f) (hb : HasL b g) :
    HasL (fun n => ∑' m : ℤ, a m * b (n - m)) (fun u => f u * g u) := by
  intro u
  have h1 : HasSum (fun i : ℤ × ℤ => (a i.1 * ((u ^ i.1 : ℂ_[p]ˣ) : ℂ_[p])) *
      (b i.2 * ((u ^ i.2 : ℂ_[p]ˣ) : ℂ_[p]))) (f u * g u) := 
    LaurentSummability.hs_prod (f := fun m => a m * ((u ^ m : ℂ_[p]ˣ) : ℂ_[p]))
      (g := fun m => b m * ((u ^ m : ℂ_[p]ˣ) : ℂ_[p])) (ha u) (hb u)
  have h2 : HasSum (fun x : ℤ × ℤ => (a x.2 * ((u ^ x.2 : ℂ_[p]ˣ) : ℂ_[p])) *
      (b (x.1 - x.2) * ((u ^ (x.1 - x.2) : ℂ_[p]ˣ) : ℂ_[p]))) (f u * g u) :=
    (shearReindex.hasSum_iff).2 h1
  have key : ∀ n m : ℤ, (a m * ((u ^ m : ℂ_[p]ˣ) : ℂ_[p])) *
      (b (n - m) * ((u ^ (n - m) : ℂ_[p]ˣ) : ℂ_[p])) =
      a m * b (n - m) * ((u ^ n : ℂ_[p]ˣ) : ℂ_[p]) := by
    intro n m
    have hu : ((u ^ m : ℂ_[p]ˣ) : ℂ_[p]) * ((u ^ (n - m) : ℂ_[p]ˣ) : ℂ_[p]) =
        ((u ^ n : ℂ_[p]ˣ) : ℂ_[p]) := by
      rw [← Units.val_mul, ← zpow_add, add_sub_cancel]
    rw [← hu]; ring
  refine h2.prod_fiberwise (fun n => ?_)
  have hs : Summable (fun m => a m * b (n - m) * ((u ^ n : ℂ_[p]ˣ) : ℂ_[p])) := by
    simpa only [key] using h2.summable.prod_factor n
  have h3 := hs.hasSum
  rw [tsum_mul_right] at h3
  simpa only [key] using h3

theorem summable_convolution_coeff {a b : ℤ → ℂ_[p]} (ha : Summable a) (hb : Summable b) (n : ℤ) :
    Summable (fun m : ℤ => a m * b (n - m)) := by
  have h2 : Summable (fun x : ℤ × ℤ => a x.2 * b (x.1 - x.2)) :=
    (shearReindex.summable_iff).2 (LaurentSummability.summable_mul_prod_padicComplex ha hb)
  exact h2.prod_factor n

end DeRhamReciprocity.TateCurveTheta.LaurentProduct
end
end
section

open scoped Classical
open Filter Topology
noncomputable section
namespace DeRhamReciprocity.TateCurveTheta.LaurentIdentityTheorem
variable {p : ℕ} [Fact p.Prime]

theorem ex_prim (M : ℕ) (hM : 0 < M) : ∃ ζ : ℂ_[p], IsPrimitiveRoot ζ M := by
  haveI : NeZero (M : ℂ_[p]) := ⟨Nat.cast_ne_zero.2 hM.ne'⟩
  obtain ⟨z, hz⟩ := IsAlgClosed.exists_root (Polynomial.cyclotomic M ℂ_[p])
    (Polynomial.degree_cyclotomic_pos M ℂ_[p] hM).ne'
  exact ⟨z, Polynomial.isRoot_cyclotomic_iff.1 hz⟩

theorem geo (ζ : ℂ_[p]) (M : ℕ) (hζ : IsPrimitiveRoot ζ M) (k : ℤ) :
    ∑ j ∈ Finset.range M, (ζ ^ k) ^ j = if (M : ℤ) ∣ k then (M : ℂ_[p]) else 0 := by
  split_ifs with h
  · have : ζ ^ k = 1 := (hζ.zpow_eq_one_iff_dvd k).2 h
    simp [this]
  · have h1 : ζ ^ k ≠ 1 := fun e => h ((hζ.zpow_eq_one_iff_dvd k).1 e)
    rw [geom_sum_eq h1]
    have : (ζ ^ k) ^ M = 1 := by
      rw [← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul, zpow_natCast, hζ.pow_eq_one, one_zpow]
    simp [this]

theorem pz (ζ : ℂ_[p]) (j : ℕ) (n : ℤ) : (ζ ^ j) ^ n = (ζ ^ n) ^ j := by
  rw [← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul, zpow_natCast]

theorem avg {c : ℤ → ℂ_[p]} {g : ℂ_[p]ˣ → ℂ_[p]} (hc : HasL c g)
    (hg : ∀ w : ℂ_[p]ˣ, (∃ M : ℕ, 0 < M ∧ (w : ℂ_[p]) ^ M = 1) → g w = 0)
    (N : ℤ) (M : ℕ) (hM : 0 < M) :
    HasSum (fun n : ℤ => if (M : ℤ) ∣ n - N then c n else 0) 0 := by
  obtain ⟨ζ, hζ⟩ := ex_prim (p := p) M hM
  have hζ0 : ζ ≠ 0 := hζ.ne_zero hM.ne'
  have hj : ∀ j : ℕ, HasSum (fun n : ℤ => c n * (ζ ^ (n - N)) ^ j) 0 := by
    intro j
    have h0 := hc (Units.mk0 ζ hζ0 ^ j)
    rw [hg _ ⟨M, hM, by
      rw [Units.val_pow_eq_pow_val, Units.val_mk0, ← pow_mul, mul_comm, pow_mul, hζ.pow_eq_one, one_pow]⟩] at h0
    have h1 := h0.mul_left (((ζ ^ N)⁻¹) ^ j)
    rw [mul_zero] at h1
    have he : (fun n : ℤ => c n * (ζ ^ (n - N)) ^ j) = fun n : ℤ =>
        ((ζ ^ N)⁻¹) ^ j * (c n * ((Units.mk0 ζ hζ0 ^ j) ^ n : ℂ_[p]ˣ)) := by
      funext n
      rw [Units.val_zpow_eq_zpow_val, Units.val_pow_eq_pow_val, Units.val_mk0, pz,
        zpow_sub₀ hζ0, div_eq_mul_inv, mul_pow]
      ring
    rw [he]
    exact h1
  have hs := hasSum_sum (s := Finset.range M) (fun j _ => hj j)
  simp only [Finset.sum_const_zero, ← Finset.mul_sum, geo ζ M hζ] at hs
  have hd := hs.mul_left ((M : ℂ_[p])⁻¹)
  rw [mul_zero] at hd
  have hM0 : (M : ℂ_[p]) ≠ 0 := Nat.cast_ne_zero.2 hM.ne'
  have he : (fun n : ℤ => if (M : ℤ) ∣ n - N then c n else 0) =
      (fun i => (M : ℂ_[p])⁻¹ * (c i * if (M : ℤ) ∣ i - N then (M : ℂ_[p]) else 0)) := by
    funext n
    split_ifs
    · field_simp
    · simp
  rw [he]
  exact hd

theorem coef_zero {c : ℤ → ℂ_[p]} {g : ℂ_[p]ˣ → ℂ_[p]} (hc : HasL c g)
    (hg : ∀ w : ℂ_[p]ˣ, (∃ M : ℕ, 0 < M ∧ (w : ℂ_[p]) ^ M = 1) → g w = 0) : c = 0 := by
  funext N
  by_contra hN
  have hpos : 0 < ‖c N‖ := norm_pos_iff.2 hN
  have hC : 0 < ‖c N‖ / 2 := by positivity
  have hev : ∀ᶠ n in cofinite, ‖c n‖ < ‖c N‖ / 2 := by
    have h1 := (LaurentSummability.laurent_coeff_summable hc).tendsto_cofinite_zero
    rw [tendsto_zero_iff_norm_tendsto_zero] at h1
    exact h1.eventually (gt_mem_nhds hC)
  have hfin : {n | ¬ ‖c n‖ < ‖c N‖ / 2}.Finite := Filter.eventually_cofinite.1 hev
  set M : ℕ := ∑ n ∈ hfin.toFinset, (n - N).natAbs + 1 with hMdef
  have hM : 0 < M := Nat.succ_pos _
  have hd := (avg hc hg N M hM).update N 0
  have hb := LaurentSummability.nrm_hs_le hd hC.le (fun n => by
    by_cases hn : n = N
    · subst hn; simp; positivity
    rw [Function.update_of_ne hn]
    split_ifs with hdv
    · by_contra hlt
      push_neg at hlt
      have hnF : n ∈ hfin.toFinset := hfin.mem_toFinset.2 (not_lt.2 hlt.le)
      have h1 : (n - N).natAbs ≤ ∑ n ∈ hfin.toFinset, (n - N).natAbs :=
        Finset.single_le_sum (f := fun n => (n - N).natAbs) (fun _ _ => Nat.zero_le _) hnF
      have h2 : M ≤ (n - N).natAbs := Nat.le_of_dvd (Int.natAbs_pos.2 (sub_ne_zero.2 hn))
        (by simpa using Int.natAbs_dvd_natAbs.2 hdv)
      omega
    · simp; positivity)
  simp at hb
  linarith

theorem ident {a : ℤ → ℂ_[p]} {f : ℂ_[p]ˣ → ℂ_[p]} (q z : ℂ_[p]ˣ) (hq : ‖(q : ℂ_[p])‖ < 1)
    (h : HasL a f) (hv : ∀ u : ℂ_[p]ˣ, (∀ m : ℤ, u ≠ z * q ^ m) → f u = 0) : a = 0 := by
  obtain ⟨v, hv2⟩ := IsAlgClosed.exists_pow_nat_eq ((z : ℂ_[p]) ^ 2 * q) two_pos
  have hv0 : v ≠ 0 := by
    rintro rfl
    exact mul_ne_zero (pow_ne_zero 2 z.ne_zero) q.ne_zero (by simpa using hv2.symm)
  have hc : HasL (fun n => a n * ((Units.mk0 v hv0 ^ n : ℂ_[p]ˣ) : ℂ_[p]))
      (fun u => f (Units.mk0 v hv0 * u)) := by
    intro u
    have h1 := h (Units.mk0 v hv0 * u)
    simp only [mul_zpow, Units.val_mul, ← mul_assoc] at h1
    exact h1
  have hq0 : 0 < ‖(q : ℂ_[p])‖ := norm_pos_iff.2 q.ne_zero
  have hz0 : 0 < ‖(z : ℂ_[p])‖ := norm_pos_iff.2 z.ne_zero
  have h0 := coef_zero hc (fun w ⟨M, hM, hw⟩ => hv _ (fun m hm => by
    have hw1 : ‖(w : ℂ_[p])‖ = 1 := by
      have : ‖(w : ℂ_[p])‖ ^ M = 1 := by rw [← norm_pow, hw, norm_one]
      exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) hM.ne').1 this
    have h1 := congrArg (fun x : ℂ_[p]ˣ => ‖(x : ℂ_[p])‖) hm
    simp only [Units.val_mul, Units.val_zpow_eq_zpow_val, Units.val_mk0, norm_mul, norm_zpow,
      hw1, mul_one] at h1
    have h2 := congrArg norm hv2
    rw [norm_pow, norm_mul, norm_pow, h1, mul_pow] at h2
    have h3 : ‖(q : ℂ_[p])‖ ^ (m * ((2 : ℕ) : ℤ)) = ‖(q : ℂ_[p])‖ ^ (1 : ℤ) := by
      rw [zpow_one, zpow_mul, zpow_natCast]
      have : ‖(z : ℂ_[p])‖ ^ 2 ≠ 0 := by positivity
      exact mul_left_cancel₀ this h2
    have h4 := zpow_right_injective₀ hq0 hq.ne h3
    omega))
  funext n
  have h5 := congrFun h0 n
  simp only [Pi.zero_apply, mul_eq_zero] at h5 ⊢
  rcases h5 with h5 | h5
  · exact h5
  · exact absurd h5 (Units.ne_zero _)

end DeRhamReciprocity.TateCurveTheta.LaurentIdentityTheorem
end
end
section

open scoped Classical
noncomputable section
namespace DeRhamReciprocity.TateCurveTheta.JetTaylorLinearity
variable {p : ℕ} [Fact p.Prime]

theorem laurent_coeff_unique {a b : ℤ → ℂ_[p]} {f : ℂ_[p]ˣ → ℂ_[p]} (ha : HasL a f) (hb : HasL b f) : a = b := by
  have h : HasL (a - b) (fun _ => 0) := by
    intro u
    have h1 := (ha u).sub (hb u)
    simp only [sub_self, ← sub_mul] at h1
    exact h1
  exact sub_eq_zero.1 (LaurentIdentityTheorem.coef_zero h (fun _ _ => rfl))

theorem laurent_of_pow_zero_mul {a : ℤ → ℂ_[p]} {f : ℂ_[p]ˣ → ℂ_[p]} (h : HasL (fun n => (n : ℂ_[p]) ^ 0 * a n) f) :
    HasL a f := by
  simpa only [pow_zero, one_mul] using h

theorem jet_uniq {F G : ℕ → ℂ_[p]ˣ → ℂ_[p]} (hF : Jet F) (hG : Jet G) (h : F 0 = G 0) : F = G := by
  obtain ⟨a, ha⟩ := hF
  obtain ⟨b, hb⟩ := hG
  have hab : a = b := laurent_coeff_unique (laurent_of_pow_zero_mul (ha 0)) (h ▸ laurent_of_pow_zero_mul (hb 0))
  subst hab
  funext k u
  exact (ha k u).unique (hb k u)

theorem jet_succ {F : ℕ → ℂ_[p]ˣ → ℂ_[p]} (hF : Jet F) : Jet (fun k => F (k + 1)) := by
  obtain ⟨a, ha⟩ := hF
  refine ⟨fun n : ℤ => (n : ℂ_[p]) * a n, fun k => ?_⟩
  have h1 := ha (k + 1)
  have e : (fun n : ℤ => (n : ℂ_[p]) ^ (k + 1) * a n) = fun n : ℤ => (n : ℂ_[p]) ^ k * ((n : ℂ_[p]) * a n) := by
    funext n; ring
  rw [e] at h1
  exact h1

theorem tay_succ (F : ℕ → ℂ_[p]ˣ → ℂ_[p]) :
    tay (fun k => F (k + 1)) = CompatibilityTheory.PowerSeries.derivative ℂ_[p] (tay F) := by
  ext k
  simp only [tay, PowerSeries.coeff_mk, PowerSeries.coeff_derivative, Nat.factorial_succ]
  have : (k.factorial : ℂ_[p]) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero k)
  push_cast
  field_simp

theorem jet_lin {F G : ℕ → ℂ_[p]ˣ → ℂ_[p]} (hF : Jet F) (hG : Jet G) (c : ℂ_[p]) :
    Jet (fun k u => F k u + c * G k u) := by
  obtain ⟨a, ha⟩ := hF
  obtain ⟨b, hb⟩ := hG
  refine ⟨fun n => a n + c * b n, fun k u => ?_⟩
  have h1 := (ha k u).add ((hb k u).mul_left c)
  have e : (fun n : ℤ => (n : ℂ_[p]) ^ k * (a n + c * b n) * ((u ^ n : ℂ_[p]ˣ) : ℂ_[p])) =
      fun n : ℤ => (n : ℂ_[p]) ^ k * a n * ((u ^ n : ℂ_[p]ˣ) : ℂ_[p]) +
        c * ((n : ℂ_[p]) ^ k * b n * ((u ^ n : ℂ_[p]ˣ) : ℂ_[p])) := by
    funext n; ring
  show HasSum (fun n : ℤ => (n : ℂ_[p]) ^ k * (a n + c * b n) * ((u ^ n : ℂ_[p]ˣ) : ℂ_[p])) _
  rw [e]
  exact h1

theorem tay_lin (F G : ℕ → ℂ_[p]ˣ → ℂ_[p]) (c : ℂ_[p]) :
    tay (fun k u => F k u + c * G k u) = tay F + PowerSeries.C c * tay G := by
  ext k
  simp only [tay, PowerSeries.coeff_mk, map_add, PowerSeries.coeff_C_mul]
  ring

end DeRhamReciprocity.TateCurveTheta.JetTaylorLinearity
end
end
section

open scoped Classical
noncomputable section
namespace DeRhamReciprocity.TateCurveTheta.TaylorProduct
variable {p : ℕ} [Fact p.Prime]

def hpr (F G : ℕ → ℂ_[p]ˣ → ℂ_[p]) (k : ℕ) (u : ℂ_[p]ˣ) : ℂ_[p] :=
  ∑ i ∈ Finset.range (k + 1), (k.choose i : ℂ_[p]) * (F i u * G (k - i) u)

theorem conv_eq (a b : ℤ → ℂ_[p]) (ha : ∀ i : ℕ, Summable (fun m : ℤ => (m : ℂ_[p]) ^ i * a m))
    (hb : ∀ i : ℕ, Summable (fun m : ℤ => (m : ℂ_[p]) ^ i * b m)) (k : ℕ) (n : ℤ) :
    ∑ i ∈ Finset.range (k + 1), (k.choose i : ℂ_[p]) *
      ∑' m : ℤ, ((m : ℂ_[p]) ^ i * a m) * (((n - m : ℤ) : ℂ_[p]) ^ (k - i) * b (n - m)) =
    (n : ℂ_[p]) ^ k * ∑' m : ℤ, a m * b (n - m) := by
  simp_rw [← tsum_mul_left]
  rw [← Summable.tsum_finsetSum (fun i _ => (LaurentProduct.summable_convolution_coeff (ha i) (hb (k - i)) n).mul_left _)]
  congr 1
  funext m
  have e : (n : ℂ_[p]) ^ k = ∑ i ∈ Finset.range (k + 1),
      (m : ℂ_[p]) ^ i * ((n - m : ℤ) : ℂ_[p]) ^ (k - i) * (k.choose i : ℂ_[p]) := by
    rw [← add_pow]; push_cast; ring
  rw [e, Finset.sum_mul]
  exact Finset.sum_congr rfl (fun i _ => by ring)

theorem jet_mul {F G : ℕ → ℂ_[p]ˣ → ℂ_[p]} {a b : ℤ → ℂ_[p]}
    (ha : ∀ k, HasL (fun n => (n : ℂ_[p]) ^ k * a n) (F k))
    (hb : ∀ k, HasL (fun n => (n : ℂ_[p]) ^ k * b n) (G k)) (k : ℕ) :
    HasL (fun n => (n : ℂ_[p]) ^ k * ∑' m : ℤ, a m * b (n - m)) (hpr F G k) := by
  intro u
  have hs := hasSum_sum (s := Finset.range (k + 1))
    (fun i _ => ((LaurentProduct.laurent_mul_convolution (ha i) (hb (k - i))) u).mul_left (k.choose i : ℂ_[p]))
  have e : (fun n : ℤ => (n : ℂ_[p]) ^ k * (∑' m : ℤ, a m * b (n - m)) * ((u ^ n : ℂ_[p]ˣ) : ℂ_[p])) =
      fun n : ℤ => ∑ i ∈ Finset.range (k + 1), (k.choose i : ℂ_[p]) *
        ((∑' m : ℤ, ((m : ℂ_[p]) ^ i * a m) * (((n - m : ℤ) : ℂ_[p]) ^ (k - i) * b (n - m))) *
          ((u ^ n : ℂ_[p]ˣ) : ℂ_[p])) := by
    funext n
    rw [← conv_eq a b (fun i => LaurentSummability.laurent_coeff_summable (ha i)) (fun i => LaurentSummability.laurent_coeff_summable (hb i)) k n,
      Finset.sum_mul]
    exact Finset.sum_congr rfl (fun i _ => by ring)
  show HasSum (fun n : ℤ => (n : ℂ_[p]) ^ k * (∑' m : ℤ, a m * b (n - m)) *
    ((u ^ n : ℂ_[p]ˣ) : ℂ_[p])) _
  rw [e]
  exact hs

theorem hpr_zero_eq_mul (F G : ℕ → ℂ_[p]ˣ → ℂ_[p]) : hpr F G 0 = fun u => F 0 u * G 0 u := by
  funext u
  simp [hpr]

theorem tay_mul (F G : ℕ → ℂ_[p]ˣ → ℂ_[p]) : tay (hpr F G) = tay F * tay G := by
  ext k
  rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  simp only [tay, PowerSeries.coeff_mk, hpr, div_eq_mul_inv, Finset.sum_mul]
  refine Finset.sum_congr rfl (fun i hi => ?_)
  have hik : i ≤ k := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
  have h1 := Nat.choose_mul_factorial_mul_factorial hik
  have h2 : (k.choose i : ℂ_[p]) * (i.factorial : ℂ_[p]) * ((k - i).factorial : ℂ_[p]) =
      (k.factorial : ℂ_[p]) := by exact_mod_cast h1
  have h3 : (i.factorial : ℂ_[p]) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero i)
  have h4 : ((k - i).factorial : ℂ_[p]) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _)
  have h5 : (k.choose i : ℂ_[p]) ≠ 0 := Nat.cast_ne_zero.2 (Nat.choose_pos hik).ne'
  rw [← h2]
  field_simp

end DeRhamReciprocity.TateCurveTheta.TaylorProduct
end
end
section

open scoped Classical
noncomputable section
namespace DeRhamReciprocity.TateCurveTheta

theorem lau_of_prime (p : ℕ) [Fact p.Prime] : LaurentSeriesProperties p := by
  refine ⟨fun a b f g ha hb => LaurentProduct.laurent_mul_convolution ha hb,
    fun a f q z hq h hv => LaurentIdentityTheorem.ident q z hq h hv,
    fun a f h => ⟨LaurentSummability.jt a, LaurentSummability.jet_laurent_and_zero_eq h⟩,
    fun F G hF hG => ⟨JetTaylorLinearity.jet_uniq hF hG, JetTaylorLinearity.jet_succ hF, JetTaylorLinearity.tay_succ F,
      fun c => ⟨JetTaylorLinearity.jet_lin hF hG c, JetTaylorLinearity.tay_lin F G c⟩, ?_⟩⟩
  obtain ⟨a, ha⟩ := hF
  obtain ⟨b, hb⟩ := hG
  exact ⟨TaylorProduct.hpr F G, ⟨fun n => ∑' m : ℤ, a m * b (n - m), TaylorProduct.jet_mul ha hb⟩,
    TaylorProduct.hpr_zero_eq_mul F G, TaylorProduct.tay_mul F G⟩

end DeRhamReciprocity.TateCurveTheta

end
end
section

open scoped Classical
noncomputable section
namespace DeRhamReciprocity.TateCurveTheta
namespace ThetaCoefficientNorm
variable {p : ℕ} [Fact p.Prime]

def co (q : ℂ_[p]) (n : ℤ) : ℂ_[p] := (-1) ^ n * q ^ (n * (n - 1) / 2).toNat

def tw (w : ℤ → ℂ_[p]) (q : ℂ_[p]) (u : ℂ_[p]ˣ) : ℂ_[p] :=
  ∑' n : ℤ, w n * co q n * ((u ^ n : ℂ_[p]ˣ) : ℂ_[p])

theorem thk_eq_tw_natCast_pow (k : ℕ) (q : ℂ_[p]) (u : ℂ_[p]ˣ) : thetaLogDerivIterate k q u = tw (fun n => (n : ℂ_[p]) ^ k) q u := rfl

theorem tri_two (n : ℤ) : 2 * (n * (n - 1) / 2) = n * (n - 1) :=
  Int.mul_ediv_cancel' (even_iff_two_dvd.mp (Int.even_mul_pred_self n))

theorem tri_nonneg (n : ℤ) : 0 ≤ n * (n - 1) / 2 := by
  have h : 0 ≤ n * (n - 1) := by
    rcases le_or_gt n 0 with h | h <;> nlinarith
  exact Int.ediv_nonneg h (by norm_num)

theorem tri_cast (n : ℤ) : (((n * (n - 1) / 2).toNat : ℕ) : ℤ) = n * (n - 1) / 2 :=
  Int.toNat_of_nonneg (tri_nonneg n)

theorem norm_co (q : ℂ_[p]) (n : ℤ) : ‖co q n‖ = ‖q‖ ^ (n * (n - 1) / 2).toNat := by
  simp [co, norm_zpow]

theorem norm_units_zpow (u : ℂ_[p]ˣ) (n : ℤ) : ‖((u ^ n : ℂ_[p]ˣ) : ℂ_[p])‖ = ‖(u : ℂ_[p])‖ ^ n := by
  rw [Units.val_zpow_eq_zpow_val, norm_zpow]

theorem key_tri (M : ℕ) (n : ℤ) (hc : ¬(-(2 * (M : ℤ) + 3) ≤ n ∧ n ≤ 2 * M + 3)) :
    (((M + 1) * n.natAbs : ℕ) : ℤ) ≤ n * (n - 1) / 2 := by
  have h2 := tri_two n
  push_cast
  rcases le_or_gt 0 n with h0 | h0
  · rw [abs_of_nonneg h0]
    have : 2 * (M : ℤ) + 3 < n := by omega
    nlinarith
  · rw [abs_of_neg h0]
    have : n < -(2 * (M : ℤ) + 3) := by omega
    nlinarith

theorem aux_pow (r s : ℝ) (M m : ℕ) (hr : 0 ≤ r) (hs : 0 ≤ s) (h : r ^ M * s ≤ 1) :
    r ^ ((M + 1) * m) * s ^ m ≤ r ^ m := by
  have e : r ^ ((M + 1) * m) * s ^ m = (r ^ M * s) ^ m * r ^ m := by ring
  rw [e]
  exact mul_le_of_le_one_left (pow_nonneg hr _) (pow_le_one₀ (by positivity) h)

theorem bound_ev (q : ℂ_[p]) (u : ℂ_[p]ˣ) (hq0 : 0 < ‖q‖) (hq : ‖q‖ < 1) :
    ∀ᶠ n : ℤ in Filter.cofinite,
      ‖q‖ ^ (n * (n - 1) / 2).toNat * ‖(u : ℂ_[p])‖ ^ n ≤ ‖q‖ ^ n.natAbs := by
  have s0 : 0 < ‖(u : ℂ_[p])‖ := norm_pos_iff.2 u.ne_zero
  obtain ⟨M1, hM1⟩ := exists_pow_lt_of_lt_one (inv_pos.2 s0) hq
  obtain ⟨M2, hM2⟩ := exists_pow_lt_of_lt_one s0 hq
  have hA : ‖q‖ ^ (M1 + M2) * ‖(u : ℂ_[p])‖ ≤ 1 := by
    have h1 : ‖q‖ ^ (M1 + M2) ≤ ‖q‖ ^ M1 := pow_le_pow_of_le_one hq0.le hq.le (by omega)
    calc ‖q‖ ^ (M1 + M2) * ‖(u : ℂ_[p])‖ ≤ ‖(u : ℂ_[p])‖⁻¹ * ‖(u : ℂ_[p])‖ := by
          gcongr; linarith
      _ = 1 := inv_mul_cancel₀ s0.ne'
  have hB : ‖q‖ ^ (M1 + M2) * ‖(u : ℂ_[p])‖⁻¹ ≤ 1 := by
    have h1 : ‖q‖ ^ (M1 + M2) ≤ ‖q‖ ^ M2 := pow_le_pow_of_le_one hq0.le hq.le (by omega)
    rw [← div_eq_mul_inv, div_le_one s0]; linarith
  rw [Filter.eventually_cofinite]
  refine (Set.finite_Icc (-(2 * ((M1 + M2 : ℕ) : ℤ) + 3)) (2 * ((M1 + M2 : ℕ) : ℤ) + 3)).subset ?_
  intro n hn
  simp only [Set.mem_ofPred_eq] at hn
  simp only [Set.mem_Icc]
  by_contra hc
  apply hn
  have key := key_tri (M1 + M2) n hc
  rw [← tri_cast] at key
  have key' : (M1 + M2 + 1) * n.natAbs ≤ (n * (n - 1) / 2).toNat := by exact_mod_cast key
  have hle : ‖q‖ ^ (n * (n - 1) / 2).toNat ≤ ‖q‖ ^ ((M1 + M2 + 1) * n.natAbs) :=
    pow_le_pow_of_le_one hq0.le hq.le key'
  refine le_trans (mul_le_mul_of_nonneg_right hle (zpow_nonneg (norm_nonneg _) _)) ?_
  have s1 := s0.le
  obtain ⟨m, hm | hm⟩ := Int.eq_nat_or_neg n <;> subst hm
  · simp only [Int.natAbs_natCast, zpow_natCast]
    exact aux_pow _ _ _ _ hq0.le s1 hA
  · simp only [Int.natAbs_neg, Int.natAbs_natCast, zpow_neg, zpow_natCast, ← inv_pow]
    exact aux_pow _ _ _ _ hq0.le (inv_nonneg.2 s1) hB

theorem summable_norm_pow_natAbs (q : ℂ_[p]) (hq : ‖q‖ < 1) : Summable (fun n : ℤ => ‖q‖ ^ n.natAbs) := by
  apply Summable.of_nat_of_neg <;> simpa using summable_geometric_of_lt_one (norm_nonneg q) hq

theorem summable_weighted_theta (w : ℤ → ℂ_[p]) (hw : ∀ n, ‖w n‖ ≤ 1) (q : ℂ_[p]) (hq0 : 0 < ‖q‖) (hq : ‖q‖ < 1)
    (u : ℂ_[p]ˣ) : Summable (fun n : ℤ => w n * co q n * ((u ^ n : ℂ_[p]ˣ) : ℂ_[p])) := by
  refine Summable.of_norm_bounded_eventually (summable_norm_pow_natAbs q hq) ?_
  filter_upwards [bound_ev q u hq0 hq] with n hn
  rw [norm_mul, norm_mul, norm_co, norm_units_zpow]
  calc ‖w n‖ * ‖q‖ ^ (n * (n - 1) / 2).toNat * ‖(u : ℂ_[p])‖ ^ n
      ≤ 1 * ‖q‖ ^ (n * (n - 1) / 2).toNat * ‖(u : ℂ_[p])‖ ^ n := by
        gcongr
        exact hw n
    _ ≤ _ := by rw [one_mul]; exact hn

theorem norm_le_of_hasSum {ι : Type*} {f : ι → ℂ_[p]} {s : ℂ_[p]} {C : ℝ} (hC : 0 ≤ C)
    (hf : HasSum f s) (h : ∀ i, ‖f i‖ ≤ C) : ‖s‖ ≤ C := by
  have hs : s ∈ Metric.closedBall (0 : ℂ_[p]) C := by
    refine Metric.isClosed_closedBall.mem_of_tendsto hf (Filter.Eventually.of_forall fun t => ?_)
    rw [mem_closedBall_zero_iff]
    exact IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg hC (fun i _ => h i)
  simpa using hs

theorem norm_pow_cast (n : ℤ) (k : ℕ) : ‖(n : ℂ_[p]) ^ k‖ ≤ 1 := by
  rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) (IsUltrametricDist.norm_intCast_le_one _ n)

end ThetaCoefficientNorm
end DeRhamReciprocity.TateCurveTheta
end
end
section

open scoped Classical
noncomputable section
namespace DeRhamReciprocity.TateCurveTheta
namespace ThetaDerivativeInversion
open ThetaCoefficientNorm
variable {p : ℕ} [Fact p.Prime]

theorem co_succ (q : ℂ_[p]) (hq : q ≠ 0) (n : ℤ) : co q n * q ^ n = -co q (n + 1) := by
  unfold co
  have e : ((((n + 1) * (n + 1 - 1) / 2).toNat : ℕ) : ℤ) = (((n * (n - 1) / 2).toNat : ℕ) : ℤ) + n := by
    rw [tri_cast, tri_cast]
    have h1 := tri_two n
    have h3 : (n + 1) * (n + 1 - 1) = n * (n - 1) + 2 * n := by ring
    rw [h3]
    generalize n * (n - 1) = X at h1 ⊢
    omega
  rw [← zpow_natCast q ((n + 1) * (n + 1 - 1) / 2).toNat, e, zpow_add₀ hq, zpow_natCast,
    zpow_add_one₀ (by norm_num : (-1 : ℂ_[p]) ≠ 0)]
  ring

theorem co_refl (q : ℂ_[p]) (n : ℤ) : co q (1 - n) = -co q n := by
  unfold co
  have e : (1 - n) * (1 - n - 1) = n * (n - 1) := by ring
  rw [e, zpow_sub₀ (by norm_num : (-1 : ℂ_[p]) ≠ 0), zpow_one]
  rcases Int.even_or_odd n with h | h
  · rw [h.neg_one_zpow]; ring
  · rw [h.neg_one_zpow]; ring

theorem shift_q (w : ℤ → ℂ_[p]) (q u : ℂ_[p]ˣ) :
    tw w (q : ℂ_[p]) (q * u) * u = -tw (fun n => w (n - 1)) (q : ℂ_[p]) u := by
  unfold tw
  rw [← tsum_mul_right, ← tsum_neg]
  conv_rhs => rw [← (Equiv.addRight (1 : ℤ)).tsum_eq]
  refine tsum_congr fun n => ?_
  simp only [Equiv.coe_addRight, add_sub_cancel_right, Units.val_zpow_eq_zpow_val, Units.val_mul,
    mul_zpow]
  have hu : (u : ℂ_[p]) ≠ 0 := u.ne_zero
  have h := co_succ (q : ℂ_[p]) q.ne_zero n
  have e : (u : ℂ_[p]) ^ (n + 1) = (u : ℂ_[p]) ^ n * u := zpow_add_one₀ hu n
  linear_combination (w n * (u : ℂ_[p]) ^ n * u) * h + (w n * co (q : ℂ_[p]) (n + 1)) * e

theorem shift_inv (w : ℤ → ℂ_[p]) (q : ℂ_[p]) (u : ℂ_[p]ˣ) :
    tw w q u⁻¹ * u = -tw (fun n => w (1 - n)) q u := by
  unfold tw
  rw [← tsum_mul_right, ← tsum_neg]
  conv_lhs => rw [← (Equiv.subLeft (1 : ℤ)).tsum_eq]
  refine tsum_congr fun n => ?_
  simp only [Equiv.subLeft_apply, Units.val_zpow_eq_zpow_val, Units.val_inv_eq_inv_val, co_refl]
  have hu : (u : ℂ_[p]) ≠ 0 := u.ne_zero
  rw [inv_zpow', neg_sub, zpow_sub_one₀ hu]
  have e : (u : ℂ_[p]) ^ n * (u : ℂ_[p])⁻¹ * u = (u : ℂ_[p]) ^ n := inv_mul_cancel_right₀ hu _
  linear_combination (-(w (1 - n)) * co q n) * e

theorem comb (q : ℂ_[p]ˣ) (hq : ‖(q : ℂ_[p])‖ < 1) (u : ℂ_[p]ˣ) (a b c d : ℂ_[p]) (w : ℤ → ℂ_[p])
    (hw : ∀ n : ℤ, w n = a * (n : ℂ_[p]) ^ 3 + b * (n : ℂ_[p]) ^ 2 + c * (n : ℂ_[p]) ^ 1 + d * (n : ℂ_[p]) ^ 0) :
    tw w (q : ℂ_[p]) u = a * thetaLogDerivIterate 3 (q : ℂ_[p]) u + b * thetaLogDerivIterate 2 (q : ℂ_[p]) u + c * thetaLogDerivIterate 1 (q : ℂ_[p]) u +
      d * thetaLogDerivIterate 0 (q : ℂ_[p]) u := by
  have hq0 : 0 < ‖(q : ℂ_[p])‖ := norm_pos_iff.2 q.ne_zero
  have H := fun k : ℕ => (summable_weighted_theta (fun n => (n : ℂ_[p]) ^ k) (fun n => norm_pow_cast n k) q hq0 hq u).hasSum
  have h4 := ((((H 3).mul_left a).add ((H 2).mul_left b)).add ((H 1).mul_left c)).add ((H 0).mul_left d)
  rw [thk_eq_tw_natCast_pow, thk_eq_tw_natCast_pow, thk_eq_tw_natCast_pow, thk_eq_tw_natCast_pow]
  unfold tw
  refine HasSum.tsum_eq ?_
  have e : ∀ n : ℤ, w n * co (q : ℂ_[p]) n * ((u ^ n : ℂ_[p]ˣ) : ℂ_[p]) =
      a * ((n : ℂ_[p]) ^ 3 * co (q : ℂ_[p]) n * ((u ^ n : ℂ_[p]ˣ) : ℂ_[p])) +
        b * ((n : ℂ_[p]) ^ 2 * co (q : ℂ_[p]) n * ((u ^ n : ℂ_[p]ˣ) : ℂ_[p])) +
        c * ((n : ℂ_[p]) ^ 1 * co (q : ℂ_[p]) n * ((u ^ n : ℂ_[p]ˣ) : ℂ_[p])) +
        d * ((n : ℂ_[p]) ^ 0 * co (q : ℂ_[p]) n * ((u ^ n : ℂ_[p]ˣ) : ℂ_[p])) := fun n => by
    rw [hw]; ring
  simp only [e]
  exact h4

theorem s0 (q : ℂ_[p]ˣ) (hq : ‖(q : ℂ_[p])‖ < 1) (u : ℂ_[p]ˣ) :
    thetaLogDerivIterate 0 (q : ℂ_[p]) (q * u) * u =
      -(0 * thetaLogDerivIterate 3 (q : ℂ_[p]) u + 0 * thetaLogDerivIterate 2 (q : ℂ_[p]) u + 0 * thetaLogDerivIterate 1 (q : ℂ_[p]) u + 1 * thetaLogDerivIterate 0 (q : ℂ_[p]) u) := by
  rw [thk_eq_tw_natCast_pow, shift_q, comb q hq u (0) (0) (0) (1)]
  intro n; push_cast; ring

theorem s1 (q : ℂ_[p]ˣ) (hq : ‖(q : ℂ_[p])‖ < 1) (u : ℂ_[p]ˣ) :
    thetaLogDerivIterate 1 (q : ℂ_[p]) (q * u) * u =
      -(0 * thetaLogDerivIterate 3 (q : ℂ_[p]) u + 0 * thetaLogDerivIterate 2 (q : ℂ_[p]) u + 1 * thetaLogDerivIterate 1 (q : ℂ_[p]) u + -1 * thetaLogDerivIterate 0 (q : ℂ_[p]) u) := by
  rw [thk_eq_tw_natCast_pow, shift_q, comb q hq u (0) (0) (1) (-1)]
  intro n; push_cast; ring

theorem s2 (q : ℂ_[p]ˣ) (hq : ‖(q : ℂ_[p])‖ < 1) (u : ℂ_[p]ˣ) :
    thetaLogDerivIterate 2 (q : ℂ_[p]) (q * u) * u =
      -(0 * thetaLogDerivIterate 3 (q : ℂ_[p]) u + 1 * thetaLogDerivIterate 2 (q : ℂ_[p]) u + -2 * thetaLogDerivIterate 1 (q : ℂ_[p]) u + 1 * thetaLogDerivIterate 0 (q : ℂ_[p]) u) := by
  rw [thk_eq_tw_natCast_pow, shift_q, comb q hq u (0) (1) (-2) (1)]
  intro n; push_cast; ring

theorem s3 (q : ℂ_[p]ˣ) (hq : ‖(q : ℂ_[p])‖ < 1) (u : ℂ_[p]ˣ) :
    thetaLogDerivIterate 3 (q : ℂ_[p]) (q * u) * u =
      -(1 * thetaLogDerivIterate 3 (q : ℂ_[p]) u + -3 * thetaLogDerivIterate 2 (q : ℂ_[p]) u + 3 * thetaLogDerivIterate 1 (q : ℂ_[p]) u + -1 * thetaLogDerivIterate 0 (q : ℂ_[p]) u) := by
  rw [thk_eq_tw_natCast_pow, shift_q, comb q hq u (1) (-3) (3) (-1)]
  intro n; push_cast; ring

theorem i0 (q : ℂ_[p]ˣ) (hq : ‖(q : ℂ_[p])‖ < 1) (u : ℂ_[p]ˣ) :
    thetaLogDerivIterate 0 (q : ℂ_[p]) u⁻¹ * u =
      -(0 * thetaLogDerivIterate 3 (q : ℂ_[p]) u + 0 * thetaLogDerivIterate 2 (q : ℂ_[p]) u + 0 * thetaLogDerivIterate 1 (q : ℂ_[p]) u + 1 * thetaLogDerivIterate 0 (q : ℂ_[p]) u) := by
  rw [thk_eq_tw_natCast_pow, shift_inv, comb q hq u (0) (0) (0) (1)]
  intro n; push_cast; ring

theorem i1 (q : ℂ_[p]ˣ) (hq : ‖(q : ℂ_[p])‖ < 1) (u : ℂ_[p]ˣ) :
    thetaLogDerivIterate 1 (q : ℂ_[p]) u⁻¹ * u =
      -(0 * thetaLogDerivIterate 3 (q : ℂ_[p]) u + 0 * thetaLogDerivIterate 2 (q : ℂ_[p]) u + -1 * thetaLogDerivIterate 1 (q : ℂ_[p]) u + 1 * thetaLogDerivIterate 0 (q : ℂ_[p]) u) := by
  rw [thk_eq_tw_natCast_pow, shift_inv, comb q hq u (0) (0) (-1) (1)]
  intro n; push_cast; ring

theorem i2 (q : ℂ_[p]ˣ) (hq : ‖(q : ℂ_[p])‖ < 1) (u : ℂ_[p]ˣ) :
    thetaLogDerivIterate 2 (q : ℂ_[p]) u⁻¹ * u =
      -(0 * thetaLogDerivIterate 3 (q : ℂ_[p]) u + 1 * thetaLogDerivIterate 2 (q : ℂ_[p]) u + -2 * thetaLogDerivIterate 1 (q : ℂ_[p]) u + 1 * thetaLogDerivIterate 0 (q : ℂ_[p]) u) := by
  rw [thk_eq_tw_natCast_pow, shift_inv, comb q hq u (0) (1) (-2) (1)]
  intro n; push_cast; ring

theorem i3 (q : ℂ_[p]ˣ) (hq : ‖(q : ℂ_[p])‖ < 1) (u : ℂ_[p]ˣ) :
    thetaLogDerivIterate 3 (q : ℂ_[p]) u⁻¹ * u =
      -(-1 * thetaLogDerivIterate 3 (q : ℂ_[p]) u + 3 * thetaLogDerivIterate 2 (q : ℂ_[p]) u + -3 * thetaLogDerivIterate 1 (q : ℂ_[p]) u + 1 * thetaLogDerivIterate 0 (q : ℂ_[p]) u) := by
  rw [thk_eq_tw_natCast_pow, shift_inv, comb q hq u (-1) (3) (-3) (1)]
  intro n; push_cast; ring

end ThetaDerivativeInversion
end DeRhamReciprocity.TateCurveTheta
end
end
section

open scoped Classical
noncomputable section
namespace DeRhamReciprocity.TateCurveTheta
namespace TateNumeratorIdentities
open ThetaCoefficientNorm ThetaDerivativeInversion
variable {p : ℕ} [Fact p.Prime]

theorem fe0 (q : ℂ_[p]ˣ) (hq : ‖(q : ℂ_[p])‖ < 1) (u : ℂ_[p]ˣ) :
    thetaLogDerivIterate 0 (q : ℂ_[p]) (q * u) * u = -thetaLogDerivIterate 0 (q : ℂ_[p]) u := by
  rw [s0 q hq u]; ring

theorem tateXNumerator_functional_equation (q : ℂ_[p]ˣ) (hq : ‖(q : ℂ_[p])‖ < 1) (u : ℂ_[p]ˣ) :
    tateXNumerator (q : ℂ_[p]) (q * u) * (u : ℂ_[p]) ^ 2 = 1 * tateXNumerator (q : ℂ_[p]) u := by
  have hu : (u : ℂ_[p]) ≠ 0 := u.ne_zero
  unfold tateXNumerator
  rw [(eq_mul_inv_iff_mul_eq₀ hu).2 (s0 q hq u), (eq_mul_inv_iff_mul_eq₀ hu).2 (s1 q hq u), (eq_mul_inv_iff_mul_eq₀ hu).2 (s2 q hq u)]
  field_simp
  ring

theorem tateYNumerator_functional_equation (q : ℂ_[p]ˣ) (hq : ‖(q : ℂ_[p])‖ < 1) (u : ℂ_[p]ˣ) :
    tateYNumerator (q : ℂ_[p]) (q * u) * (u : ℂ_[p]) ^ 3 = -1 * tateYNumerator (q : ℂ_[p]) u := by
  have hu : (u : ℂ_[p]) ≠ 0 := u.ne_zero
  unfold tateYNumerator
  rw [(eq_mul_inv_iff_mul_eq₀ hu).2 (s0 q hq u), (eq_mul_inv_iff_mul_eq₀ hu).2 (s1 q hq u), (eq_mul_inv_iff_mul_eq₀ hu).2 (s2 q hq u), (eq_mul_inv_iff_mul_eq₀ hu).2 (s3 q hq u)]
  field_simp
  ring

theorem per_x (q : ℂ_[p]ˣ) (hq : ‖(q : ℂ_[p])‖ < 1) (u : ℂ_[p]ˣ) :
    tateXCoordinate (q : ℂ_[p]) (q * u) = tateXCoordinate (q : ℂ_[p]) u := by
  have hu : (u : ℂ_[p]) ≠ 0 := u.ne_zero
  unfold tateXCoordinate tateXNumerator
  rw [(eq_mul_inv_iff_mul_eq₀ hu).2 (s0 q hq u), (eq_mul_inv_iff_mul_eq₀ hu).2 (s1 q hq u), (eq_mul_inv_iff_mul_eq₀ hu).2 (s2 q hq u)]
  by_cases h0 : thetaLogDerivIterate 0 (q : ℂ_[p]) u = 0
  · simp [h0]
  · simp only [zero_mul, one_mul, zero_add, add_zero]
    field_simp
    ring

theorem per_y (q : ℂ_[p]ˣ) (hq : ‖(q : ℂ_[p])‖ < 1) (u : ℂ_[p]ˣ) :
    tateYCoordinate (q : ℂ_[p]) (q * u) = tateYCoordinate (q : ℂ_[p]) u := by
  have hu : (u : ℂ_[p]) ≠ 0 := u.ne_zero
  unfold tateYCoordinate tateYNumerator
  rw [(eq_mul_inv_iff_mul_eq₀ hu).2 (s0 q hq u), (eq_mul_inv_iff_mul_eq₀ hu).2 (s1 q hq u), (eq_mul_inv_iff_mul_eq₀ hu).2 (s2 q hq u), (eq_mul_inv_iff_mul_eq₀ hu).2 (s3 q hq u)]
  by_cases h0 : thetaLogDerivIterate 0 (q : ℂ_[p]) u = 0
  · simp [h0]
  · simp only [zero_mul, one_mul, zero_add, add_zero]
    field_simp
    ring

theorem par_x (q : ℂ_[p]ˣ) (hq : ‖(q : ℂ_[p])‖ < 1) (u : ℂ_[p]ˣ) :
    tateXCoordinate (q : ℂ_[p]) u⁻¹ = tateXCoordinate (q : ℂ_[p]) u := by
  have hu : (u : ℂ_[p]) ≠ 0 := u.ne_zero
  unfold tateXCoordinate tateXNumerator
  rw [(eq_mul_inv_iff_mul_eq₀ hu).2 (i0 q hq u), (eq_mul_inv_iff_mul_eq₀ hu).2 (i1 q hq u), (eq_mul_inv_iff_mul_eq₀ hu).2 (i2 q hq u)]
  by_cases h0 : thetaLogDerivIterate 0 (q : ℂ_[p]) u = 0
  · simp [h0]
  · simp only [zero_mul, one_mul, zero_add, add_zero]
    field_simp
    ring

theorem par_y (q : ℂ_[p]ˣ) (hq : ‖(q : ℂ_[p])‖ < 1) (u : ℂ_[p]ˣ) :
    tateYCoordinate (q : ℂ_[p]) u⁻¹ = -tateYCoordinate (q : ℂ_[p]) u := by
  have hu : (u : ℂ_[p]) ≠ 0 := u.ne_zero
  unfold tateYCoordinate tateYNumerator
  rw [(eq_mul_inv_iff_mul_eq₀ hu).2 (i0 q hq u), (eq_mul_inv_iff_mul_eq₀ hu).2 (i1 q hq u), (eq_mul_inv_iff_mul_eq₀ hu).2 (i2 q hq u), (eq_mul_inv_iff_mul_eq₀ hu).2 (i3 q hq u)]
  by_cases h0 : thetaLogDerivIterate 0 (q : ℂ_[p]) u = 0
  · simp [h0]
  · simp only [zero_mul, one_mul, zero_add, add_zero]
    field_simp
    ring

theorem th_one (q : ℂ_[p]ˣ) (hq : ‖(q : ℂ_[p])‖ < 1) : thetaLogDerivIterate 0 (q : ℂ_[p]) 1 = 0 := by
  have h := i0 q hq 1
  rw [inv_one] at h
  push_cast at h
  linear_combination h / 2

theorem thetaMoment_eq (q : ℂ_[p]ˣ) (hq : ‖(q : ℂ_[p])‖ < 1) : ssk 1 (q : ℂ_[p]) = thetaLogDerivIterate 1 (q : ℂ_[p]) 1 := by
  have hq0 : 0 < ‖(q : ℂ_[p])‖ := norm_pos_iff.2 q.ne_zero
  have H : ∀ k : ℕ, HasSum (fun n : ℤ => (n : ℂ_[p]) ^ k * co (q : ℂ_[p]) n * ((1 ^ n : ℂ_[p]ˣ) : ℂ_[p]))
      (thetaLogDerivIterate k (q : ℂ_[p]) 1) := fun k =>
    (summable_weighted_theta (fun n => (n : ℂ_[p]) ^ k) (fun n => norm_pow_cast n k) q hq0 hq 1).hasSum
  have h2 := (H 1).sub ((H 0).mul_left (1 / 2))
  rw [th_one q hq, mul_zero, sub_zero] at h2
  unfold ssk
  refine HasSum.tsum_eq ?_
  have e : ∀ n : ℤ, ((n : ℂ_[p]) - 1 / 2) ^ 1 * ((-1) ^ n * (q : ℂ_[p]) ^ (n * (n - 1) / 2).toNat) =
      (n : ℂ_[p]) ^ 1 * co (q : ℂ_[p]) n * ((1 ^ n : ℂ_[p]ˣ) : ℂ_[p]) -
        1 / 2 * ((n : ℂ_[p]) ^ 0 * co (q : ℂ_[p]) n * ((1 ^ n : ℂ_[p]ˣ) : ℂ_[p])) := fun n => by
    simp only [one_zpow, Units.val_one, co]; ring
  simp only [e]
  exact h2

theorem xnum_one_eq_ssk_sq (q : ℂ_[p]ˣ) (hq : ‖(q : ℂ_[p])‖ < 1) : tateXNumerator (q : ℂ_[p]) 1 = ssk 1 (q : ℂ_[p]) ^ 2 := by
  unfold tateXNumerator; rw [thetaMoment_eq q hq, th_one q hq]; ring

theorem ynum_one_eq_neg_ssk_cube (q : ℂ_[p]ˣ) (hq : ‖(q : ℂ_[p])‖ < 1) : tateYNumerator (q : ℂ_[p]) 1 = -ssk 1 (q : ℂ_[p]) ^ 3 := by
  unfold tateYNumerator; rw [thetaMoment_eq q hq, th_one q hq]; ring

end TateNumeratorIdentities
end DeRhamReciprocity.TateCurveTheta
end
end
section

open scoped Classical
noncomputable section
namespace DeRhamReciprocity.TateCurveTheta
namespace ThetaLaurentExpansion
open ThetaCoefficientNorm ThetaDerivativeInversion
variable {p : ℕ} [Fact p.Prime]

def HasLaurentExpansion (f : ℂ_[p]ˣ → ℂ_[p]) : Prop := ∃ a, HasL a f

theorem hasLaurentExpansion_add {f g : ℂ_[p]ˣ → ℂ_[p]} (hf : HasLaurentExpansion f) (hg : HasLaurentExpansion g) : HasLaurentExpansion (fun u => f u + g u) := by
  obtain ⟨a, ha⟩ := hf
  obtain ⟨b, hb⟩ := hg
  refine ⟨fun n => a n + b n, fun u => ?_⟩
  have h := (ha u).add (hb u)
  simp only [add_mul]
  exact h

theorem hasLaurentExpansion_const_mul (c : ℂ_[p]) {f : ℂ_[p]ˣ → ℂ_[p]} (hf : HasLaurentExpansion f) : HasLaurentExpansion (fun u => c * f u) := by
  obtain ⟨a, ha⟩ := hf
  refine ⟨fun n => c * a n, fun u => ?_⟩
  have h := (ha u).mul_left c
  simp only [mul_assoc]
  exact h

theorem hasLaurentExpansion_mul (hL : LaurentSeriesProperties p) {f g : ℂ_[p]ˣ → ℂ_[p]} (hf : HasLaurentExpansion f) (hg : HasLaurentExpansion g) :
    HasLaurentExpansion (fun u => f u * g u) := by
  obtain ⟨a, ha⟩ := hf
  obtain ⟨b, hb⟩ := hg
  exact ⟨_, hL.1 a b f g ha hb⟩

theorem jet_th (q : ℂ_[p]ˣ) (hq : ‖(q : ℂ_[p])‖ < 1) : Jet (fun k => thetaLogDerivIterate k (q : ℂ_[p])) := by
  have hq0 : 0 < ‖(q : ℂ_[p])‖ := norm_pos_iff.2 q.ne_zero
  exact ⟨co (q : ℂ_[p]), fun k u =>
    (summable_weighted_theta (fun n => (n : ℂ_[p]) ^ k) (fun n => norm_pow_cast n k) q hq0 hq u).hasSum⟩

theorem hasLaurentExpansion_theta (q : ℂ_[p]ˣ) (hq : ‖(q : ℂ_[p])‖ < 1) (k : ℕ) : HasLaurentExpansion (thetaLogDerivIterate k (q : ℂ_[p])) := by
  obtain ⟨a, ha⟩ := jet_th q hq
  exact ⟨_, ha k⟩

theorem hasLaurentExpansion_tateXNumerator (hL : LaurentSeriesProperties p) (q : ℂ_[p]ˣ) (hq : ‖(q : ℂ_[p])‖ < 1) : HasLaurentExpansion (tateXNumerator (q : ℂ_[p])) := by
  have e : tateXNumerator (q : ℂ_[p]) = fun u => (thetaLogDerivIterate 1 (q : ℂ_[p]) u * thetaLogDerivIterate 1 (q : ℂ_[p]) u +
      (-1) * (thetaLogDerivIterate 0 (q : ℂ_[p]) u * thetaLogDerivIterate 2 (q : ℂ_[p]) u)) +
      (2 * thetaThirdCoefficientRatio (q : ℂ_[p])) * (thetaLogDerivIterate 0 (q : ℂ_[p]) u * thetaLogDerivIterate 0 (q : ℂ_[p]) u) := by
    funext u; unfold tateXNumerator; ring
  rw [e]
  exact hasLaurentExpansion_add (hasLaurentExpansion_add (hasLaurentExpansion_mul hL (hasLaurentExpansion_theta q hq 1) (hasLaurentExpansion_theta q hq 1))
    (hasLaurentExpansion_const_mul _ (hasLaurentExpansion_mul hL (hasLaurentExpansion_theta q hq 0) (hasLaurentExpansion_theta q hq 2))))
    (hasLaurentExpansion_const_mul _ (hasLaurentExpansion_mul hL (hasLaurentExpansion_theta q hq 0) (hasLaurentExpansion_theta q hq 0)))

theorem hasLaurentExpansion_tateYNumerator (hL : LaurentSeriesProperties p) (q : ℂ_[p]ˣ) (hq : ‖(q : ℂ_[p])‖ < 1) : HasLaurentExpansion (tateYNumerator (q : ℂ_[p])) := by
  have e : tateYNumerator (q : ℂ_[p]) = fun u =>
      ((-1 / 2) * ((thetaLogDerivIterate 0 (q : ℂ_[p]) u * thetaLogDerivIterate 0 (q : ℂ_[p]) u) * thetaLogDerivIterate 3 (q : ℂ_[p]) u) +
      (3 / 2) * ((thetaLogDerivIterate 0 (q : ℂ_[p]) u * thetaLogDerivIterate 1 (q : ℂ_[p]) u) * thetaLogDerivIterate 2 (q : ℂ_[p]) u)) +
      (-1) * ((thetaLogDerivIterate 1 (q : ℂ_[p]) u * thetaLogDerivIterate 1 (q : ℂ_[p]) u) * thetaLogDerivIterate 1 (q : ℂ_[p]) u) := by
    funext u; unfold tateYNumerator; ring
  rw [e]
  exact hasLaurentExpansion_add (hasLaurentExpansion_add (hasLaurentExpansion_const_mul _ (hasLaurentExpansion_mul hL (hasLaurentExpansion_mul hL (hasLaurentExpansion_theta q hq 0) (hasLaurentExpansion_theta q hq 0)) (hasLaurentExpansion_theta q hq 3)))
    (hasLaurentExpansion_const_mul _ (hasLaurentExpansion_mul hL (hasLaurentExpansion_mul hL (hasLaurentExpansion_theta q hq 0) (hasLaurentExpansion_theta q hq 1)) (hasLaurentExpansion_theta q hq 2))))
    (hasLaurentExpansion_const_mul _ (hasLaurentExpansion_mul hL (hasLaurentExpansion_mul hL (hasLaurentExpansion_theta q hq 1) (hasLaurentExpansion_theta q hq 1)) (hasLaurentExpansion_theta q hq 1)))

theorem inv_th (q : ℂ_[p]ˣ) (hq : ‖(q : ℂ_[p])‖ < 1) (z : ℂ_[p]ˣ) :
    InV q 1 (-z) fun u => thetaLogDerivIterate 0 (q : ℂ_[p]) (u * z⁻¹) := by
  have hq0 : 0 < ‖(q : ℂ_[p])‖ := norm_pos_iff.2 q.ne_zero
  refine ⟨⟨fun n => co (q : ℂ_[p]) n * ((z⁻¹ ^ n : ℂ_[p]ˣ) : ℂ_[p]), fun u => ?_⟩, fun u => ?_⟩
  · have h := (summable_weighted_theta (fun n => (n : ℂ_[p]) ^ 0) (fun n => norm_pow_cast n 0) q hq0 hq (u * z⁻¹)).hasSum
    have e : ∀ n : ℤ, co (q : ℂ_[p]) n * ((z⁻¹ ^ n : ℂ_[p]ˣ) : ℂ_[p]) * ((u ^ n : ℂ_[p]ˣ) : ℂ_[p]) =
        (n : ℂ_[p]) ^ 0 * co (q : ℂ_[p]) n * (((u * z⁻¹) ^ n : ℂ_[p]ˣ) : ℂ_[p]) := fun n => by
      rw [mul_zpow]; push_cast; ring
    simp only [e]
    exact h
  · have h := s0 q hq (u * z⁻¹)
    have e2 : ((u * z⁻¹ : ℂ_[p]ˣ) : ℂ_[p]) * z = u := by
      push_cast; field_simp [z.ne_zero]
    beta_reduce
    rw [pow_one, ← e2, mul_assoc q u z⁻¹]
    push_cast at h ⊢
    linear_combination (z : ℂ_[p]) * h

end ThetaLaurentExpansion
end DeRhamReciprocity.TateCurveTheta
end
end
section

open scoped Classical
noncomputable section
namespace DeRhamReciprocity.TateCurveTheta
namespace ThetaNonvanishing
open ThetaCoefficientNorm ThetaDerivativeInversion
variable {p : ℕ} [Fact p.Prime]

def tF (q : ℂ_[p]) (u : ℂ_[p]ˣ) (n : ℤ) : ℂ_[p] := co q n * (u : ℂ_[p]) ^ n

theorem hasSum_theta_terms (q : ℂ_[p]ˣ) (hq : ‖(q : ℂ_[p])‖ < 1) (u : ℂ_[p]ˣ) :
    HasSum (tF (q : ℂ_[p]) u) (thetaLogDerivIterate 0 (q : ℂ_[p]) u) := by
  have hq0 : 0 < ‖(q : ℂ_[p])‖ := norm_pos_iff.2 q.ne_zero
  have h : HasSum (fun n : ℤ => (n : ℂ_[p]) ^ 0 * co (q : ℂ_[p]) n * ((u ^ n : ℂ_[p]ˣ) : ℂ_[p]))
      (thetaLogDerivIterate 0 (q : ℂ_[p]) u) :=
    (summable_weighted_theta (fun n => (n : ℂ_[p]) ^ 0) (fun n => norm_pow_cast n 0) q hq0 hq u).hasSum
  show HasSum (fun n : ℤ => co (q : ℂ_[p]) n * (u : ℂ_[p]) ^ n) _
  simpa [Units.val_zpow_eq_zpow_val] using h

theorem one_le_triangular_toNat (n : ℤ) (h0 : n ≠ 0) (h1 : n ≠ 1) : 1 ≤ (n * (n - 1) / 2).toNat := by
  have h := tri_two n
  have h2 : 2 ≤ n * (n - 1) := by
    rcases lt_trichotomy n 0 with h3 | h3 | h3
    · nlinarith
    · exact absurd h3 h0
    · have : 2 ≤ n := by omega
      nlinarith
  have key : (1 : ℤ) ≤ n * (n - 1) / 2 := by
    generalize n * (n - 1) = X at h h2
    omega
  rw [← tri_cast] at key
  exact_mod_cast key

theorem le_triangular_neg_toNat (k : ℕ) : k ≤ ((-(k : ℤ)) * (-(k : ℤ) - 1) / 2).toNat := by
  have h := tri_two (-(k : ℤ))
  have h2 : 2 * (k : ℤ) ≤ (-(k : ℤ)) * (-(k : ℤ) - 1) := by
    rcases Nat.eq_zero_or_pos k with hk | hk
    · subst hk; simp
    · have : (1 : ℤ) ≤ k := by exact_mod_cast hk
      nlinarith
  have key : (k : ℤ) ≤ (-(k : ℤ)) * (-(k : ℤ) - 1) / 2 := by
    generalize (-(k : ℤ)) * (-(k : ℤ) - 1) = X at h h2
    omega
  rw [← tri_cast] at key
  exact_mod_cast key

theorem pow_sub_one_le (x : ℂ_[p]) (hx : ‖x‖ ≤ 1) (k : ℕ) : ‖x ^ k - 1‖ ≤ ‖x - 1‖ := by
  induction k with
  | zero => simp
  | succ k ih =>
    have e : x ^ (k + 1) - 1 = x * (x ^ k - 1) + (x - 1) := by ring
    rw [e]
    refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ le_rfl)
    rw [norm_mul]
    calc ‖x‖ * ‖x ^ k - 1‖ ≤ 1 * ‖x - 1‖ := mul_le_mul hx ih (norm_nonneg _) zero_le_one
      _ = ‖x - 1‖ := one_mul _

theorem ne_small (q : ℂ_[p]ˣ) (hq : ‖(q : ℂ_[p])‖ < 1) (u : ℂ_[p]ˣ)
    (hrs : ‖(q : ℂ_[p])‖ < ‖(u : ℂ_[p])‖) (hs : ‖(u : ℂ_[p])‖ < 1) : thetaLogDerivIterate 0 (q : ℂ_[p]) u ≠ 0 := by
  have r0 : 0 < ‖(q : ℂ_[p])‖ := norm_pos_iff.2 q.ne_zero
  have s0 : 0 < ‖(u : ℂ_[p])‖ := norm_pos_iff.2 u.ne_zero
  have hrs1 : ‖(q : ℂ_[p])‖ / ‖(u : ℂ_[p])‖ ≤ 1 := (div_le_one s0).2 hrs.le
  have h2 := (hasSum_theta_terms q hq u).update 0 0
  have hC : max ‖(u : ℂ_[p])‖ (‖(q : ℂ_[p])‖ / ‖(u : ℂ_[p])‖) < 1 := max_lt hs ((div_lt_one s0).2 hrs)
  have hb := norm_le_of_hasSum (C := max ‖(u : ℂ_[p])‖ (‖(q : ℂ_[p])‖ / ‖(u : ℂ_[p])‖)) (le_max_of_le_left (norm_nonneg _)) h2 (fun n => by
    by_cases hn : n = 0
    · subst hn; simp
    rw [Function.update_of_ne hn, tF, norm_mul, norm_co, norm_zpow]
    obtain ⟨m, hm | hm⟩ := Int.eq_nat_or_neg n <;> subst hm
    · have m0 : m ≠ 0 := by rintro rfl; exact hn rfl
      rw [zpow_natCast]
      refine le_max_of_le_left ?_
      calc ‖(q : ℂ_[p])‖ ^ _ * ‖(u : ℂ_[p])‖ ^ m ≤ 1 * ‖(u : ℂ_[p])‖ ^ m := by
            gcongr; exact pow_le_one₀ (norm_nonneg _) hq.le
        _ ≤ ‖(u : ℂ_[p])‖ := by rw [one_mul]; exact pow_le_of_le_one s0.le hs.le m0
    · have m0 : m ≠ 0 := by rintro rfl; exact hn rfl
      rw [zpow_neg, zpow_natCast]
      refine le_max_of_le_right ?_
      calc ‖(q : ℂ_[p])‖ ^ _ * (‖(u : ℂ_[p])‖ ^ m)⁻¹ ≤ ‖(q : ℂ_[p])‖ ^ m * (‖(u : ℂ_[p])‖ ^ m)⁻¹ :=
          mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one r0.le hq.le (le_triangular_neg_toNat m))
            (inv_nonneg.2 (pow_nonneg s0.le _))
        _ = (‖(q : ℂ_[p])‖ / ‖(u : ℂ_[p])‖) ^ m := by rw [div_pow, div_eq_mul_inv]
        _ ≤ _ := pow_le_of_le_one (div_nonneg r0.le s0.le) hrs1 m0)
  intro h0
  rw [h0] at hb
  have e : tF (q : ℂ_[p]) u 0 = 1 := by simp [tF, co]
  rw [e] at hb
  norm_num at hb
  have := le_max_left ‖(u : ℂ_[p])‖ (‖(q : ℂ_[p])‖ / ‖(u : ℂ_[p])‖)
  have := le_max_right ‖(u : ℂ_[p])‖ (‖(q : ℂ_[p])‖ / ‖(u : ℂ_[p])‖)
  rcases hb with hb | hb <;> linarith

end ThetaNonvanishing
end DeRhamReciprocity.TateCurveTheta
end
end
section

open scoped Classical
noncomputable section
namespace DeRhamReciprocity.TateCurveTheta
namespace ThetaSpaceCoefficients
variable {p : ℕ} [Fact p.Prime]

theorem coe_zpow (u : ℂ_[p]ˣ) (n : ℤ) : ((u ^ n : ℂ_[p]ˣ) : ℂ_[p]) = (u : ℂ_[p]) ^ n :=
  Units.val_zpow_eq_zpow_val u n

theorem laurent_add₂ {a b : ℤ → ℂ_[p]} {f g : ℂ_[p]ˣ → ℂ_[p]} (ha : HasL a f) (hb : HasL b g) :
    HasL (a + b) (f + g) := fun u => by
  simpa [add_mul] using (ha u).add (hb u)

theorem laurent_smul₂ (k : ℂ_[p]) {a : ℤ → ℂ_[p]} {f : ℂ_[p]ˣ → ℂ_[p]} (ha : HasL a f) :
    HasL (k • a) (k • f) := fun u => by
  simpa [mul_assoc] using (ha u).mul_left k

theorem laurent_zero₂ : HasL (0 : ℤ → ℂ_[p]) (0 : ℂ_[p]ˣ → ℂ_[p]) := fun u => by
  simp only [Pi.zero_apply, zero_mul]; exact hasSum_zero

theorem eq_zero_of {f : ℂ_[p]ˣ → ℂ_[p]} (h : HasL 0 f) : f = 0 := by
  funext u
  have h1 := h u
  simp only [Pi.zero_apply, zero_mul] at h1
  exact h1.unique hasSum_zero

theorem uniq (hL : LaurentSeriesProperties p) {q : ℂ_[p]ˣ} (hq : ‖(q : ℂ_[p])‖ < 1) {a b : ℤ → ℂ_[p]}
    {f : ℂ_[p]ˣ → ℂ_[p]} (ha : HasL a f) (hb : HasL b f) : a = b := by
  have h : HasL (a - b) (fun _ => 0) := fun u => by
    simpa [sub_mul] using (ha u).sub (hb u)
  exact sub_eq_zero.mp (hL.2.1 (a - b) _ q 1 hq h (fun _ _ => rfl))

theorem recur (hL : LaurentSeriesProperties p) {q : ℂ_[p]ˣ} (hq : ‖(q : ℂ_[p])‖ < 1) {d : ℕ} {c : ℂ_[p]}
    {f : ℂ_[p]ˣ → ℂ_[p]} (hf : InV q d c f) {a : ℤ → ℂ_[p]} (ha : HasL a f) (n : ℤ) :
    a n * (q : ℂ_[p]) ^ n = c * a (n + d) := by
  have h1 : HasL (fun n => a (n - d) * (q : ℂ_[p]) ^ (n - d)) (fun u => c * f u) := by
    intro u
    have h2 := (ha (q * u)).mul_right ((u : ℂ_[p]) ^ d)
    rw [hf.2 u, ← (Equiv.subRight (d : ℤ)).hasSum_iff] at h2
    refine (congrArg (fun F => HasSum F (c * f u)) ?_).mpr h2
    funext n
    have hu : (u : ℂ_[p]) ≠ 0 := u.ne_zero
    simp only [Function.comp_apply, Equiv.subRight_apply, coe_zpow, Units.val_mul, mul_zpow]
    rw [← zpow_natCast (u : ℂ_[p]) d, mul_assoc, mul_assoc, mul_assoc, ← zpow_add₀ hu]
    simp
  have h3 : HasL (fun n => c * a n) (fun u => c * f u) := fun u => by
    simpa [mul_assoc] using (ha u).mul_left c
  have h4 := congrFun (uniq hL hq h1 h3) (n + d)
  simpa using h4

theorem zero_of (hL : LaurentSeriesProperties p) {q : ℂ_[p]ˣ} (hq : ‖(q : ℂ_[p])‖ < 1) {d : ℕ} (hd : 0 < d) {c : ℂ_[p]}
    (hc : c ≠ 0) {f : ℂ_[p]ˣ → ℂ_[p]} (hf : InV q d c f) {a : ℤ → ℂ_[p]} (ha : HasL a f)
    (h0 : ∀ i : ℕ, i < d → a i = 0) : a = 0 := by
  have key : ∀ i : ℕ, i < d → ∀ k : ℤ, a (i + k * d) = 0 := by
    intro i hi k
    induction k using Int.induction_on with
    | zero => simpa using h0 i hi
    | succ k ih =>
      have h1 := recur hL hq hf ha (i + k * d)
      rw [ih, zero_mul] at h1
      have h' : ((i : ℤ) + ((k : ℤ) + 1) * d) = i + k * d + d := by ring
      rw [h']
      exact (mul_eq_zero.mp h1.symm).resolve_left hc
    | pred k ih =>
      have h1 := recur hL hq hf ha (i + (-(k : ℤ) - 1) * d)
      have h' : (i : ℤ) + (-(k : ℤ) - 1) * d + d = i + -(k : ℤ) * d := by ring
      rw [h', ih, mul_zero] at h1
      exact (mul_eq_zero.mp h1).resolve_right (zpow_ne_zero _ q.ne_zero)
  funext n
  have hd' : (d : ℤ) ≠ 0 := by exact_mod_cast hd.ne'
  have hnn : 0 ≤ n % (d : ℤ) := Int.emod_nonneg n hd'
  have hlt : n % (d : ℤ) < d := Int.emod_lt_of_pos n (by exact_mod_cast hd)
  have hi : (n % (d : ℤ)).toNat < d := by omega
  have h2 := key _ hi (n / d)
  have h3 : (((n % (d : ℤ)).toNat : ℕ) : ℤ) + n / d * d = n := by
    rw [Int.toNat_of_nonneg hnn]; exact Int.emod_add_ediv_mul n d
  rw [h3] at h2
  exact h2

def V (q : ℂ_[p]ˣ) (d : ℕ) (c : ℂ_[p]) : Submodule ℂ_[p] (ℂ_[p]ˣ → ℂ_[p]) where
  carrier := {f | InV q d c f}
  add_mem' := by
    rintro f g ⟨⟨a, ha⟩, hf⟩ ⟨⟨b, hb⟩, hg⟩
    exact ⟨⟨a + b, laurent_add₂ ha hb⟩, fun u => by simp only [Pi.add_apply]; rw [add_mul, hf, hg, mul_add]⟩
  zero_mem' := ⟨⟨0, laurent_zero₂⟩, fun u => by simp⟩
  smul_mem' := by
    rintro k f ⟨⟨a, ha⟩, hf⟩
    exact ⟨⟨k • a, laurent_smul₂ k ha⟩, fun u => by
      simp only [Pi.smul_apply, smul_eq_mul]; rw [mul_assoc, hf]; ring⟩

theorem mem_V {q : ℂ_[p]ˣ} {d : ℕ} {c : ℂ_[p]} {f : ℂ_[p]ˣ → ℂ_[p]} : f ∈ V q d c ↔ InV q d c f :=
  Iff.rfl

def coef (f : ℂ_[p]ˣ → ℂ_[p]) : ℤ → ℂ_[p] := if h : ∃ a, HasL a f then h.choose else 0

theorem coef_eq (hL : LaurentSeriesProperties p) {q : ℂ_[p]ˣ} (hq : ‖(q : ℂ_[p])‖ < 1) {a : ℤ → ℂ_[p]}
    {f : ℂ_[p]ˣ → ℂ_[p]} (ha : HasL a f) : coef f = a := by
  have h : ∃ a, HasL a f := ⟨a, ha⟩
  unfold coef; rw [dif_pos h]; exact uniq hL hq h.choose_spec ha

def initialCoefficientMap (hL : LaurentSeriesProperties p) {q : ℂ_[p]ˣ} (hq : ‖(q : ℂ_[p])‖ < 1) (d : ℕ) (c : ℂ_[p]) :
    V q d c →ₗ[ℂ_[p]] (Fin d → ℂ_[p]) where
  toFun f i := coef (f : ℂ_[p]ˣ → ℂ_[p]) i
  map_add' f g := by
    obtain ⟨⟨a, ha⟩, -⟩ := f.2
    obtain ⟨⟨b, hb⟩, -⟩ := g.2
    funext i
    simp only [Submodule.coe_add, Pi.add_apply]
    rw [coef_eq hL hq ha, coef_eq hL hq hb, coef_eq hL hq (laurent_add₂ ha hb)]; rfl
  map_smul' k f := by
    obtain ⟨⟨a, ha⟩, -⟩ := f.2
    funext i
    simp only [Submodule.coe_smul, RingHom.id_apply, Pi.smul_apply, smul_eq_mul]
    rw [coef_eq hL hq ha, coef_eq hL hq (laurent_smul₂ k ha)]; rfl

theorem initialCoefficientMap_injective (hL : LaurentSeriesProperties p) {q : ℂ_[p]ˣ} (hq : ‖(q : ℂ_[p])‖ < 1) {d : ℕ} (hd : 0 < d)
    {c : ℂ_[p]} (hc : c ≠ 0) : Function.Injective (initialCoefficientMap hL hq d c) := by
  rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
  intro f hf
  obtain ⟨⟨a, ha⟩, hfi⟩ := f.2
  have h0 : a = 0 := by
    refine zero_of hL hq hd hc f.2 ha fun i hi => ?_
    have h1 := congrFun (LinearMap.mem_ker.mp hf) ⟨i, hi⟩
    simp only [initialCoefficientMap, LinearMap.coe_mk, AddHom.coe_mk, Pi.zero_apply] at h1
    rw [coef_eq hL hq ha] at h1
    exact h1
  rw [h0] at ha
  exact Subtype.ext (eq_zero_of ha)

theorem fin_le (hL : LaurentSeriesProperties p) {q : ℂ_[p]ˣ} (hq : ‖(q : ℂ_[p])‖ < 1) {d : ℕ} (hd : 0 < d)
    {c : ℂ_[p]} (hc : c ≠ 0) :
    FiniteDimensional ℂ_[p] (V q d c) ∧ Module.finrank ℂ_[p] (V q d c) ≤ d := by
  have hi := initialCoefficientMap_injective hL hq hd hc
  refine ⟨Module.Finite.of_injective _ hi, ?_⟩
  have := LinearMap.finrank_le_finrank_of_injective hi
  simpa using this

end ThetaSpaceCoefficients
end DeRhamReciprocity.TateCurveTheta

end
end
section

open scoped Classical
noncomputable section
namespace DeRhamReciprocity.TateCurveTheta
namespace ThetaDivisionBase
open ThetaSpaceCoefficients
variable {p : ℕ} [Fact p.Prime]

def th (q z : ℂ_[p]ˣ) (u : ℂ_[p]ˣ) : ℂ_[p] := thetaLogDerivIterate 0 (q : ℂ_[p]) (u * z⁻¹)

theorem eq_one_of_eq_zpow_of_norm_eq_one {q x : ℂ_[p]ˣ} (hq : ‖(q : ℂ_[p])‖ < 1) {m : ℤ} (h : x = q ^ m)
    (hx : ‖(x : ℂ_[p])‖ = 1) : x = 1 := by
  have hm : m = 0 := by
    rw [h, coe_zpow, norm_zpow] at hx
    exact (zpow_eq_one_iff_right₀ (norm_nonneg _) hq.ne).mp hx
  rw [h, hm, zpow_zero]

theorem neg_one_ne : (-1 : ℂ_[p]) ≠ 1 := by
  intro h
  have h2 : (2 : ℂ_[p]) = 0 := by linear_combination -h
  exact two_ne_zero h2

theorem th_mem (hT : ThetaFunctionProperties p) {q : ℂ_[p]ˣ} (hq : ‖(q : ℂ_[p])‖ < 1) (z : ℂ_[p]ˣ) :
    th q z ∈ V q 1 (-(z : ℂ_[p])) :=
  (hT q hq).2.1 z

theorem th_eq_zero (hT : ThetaFunctionProperties p) {q : ℂ_[p]ˣ} (hq : ‖(q : ℂ_[p])‖ < 1) (z u : ℂ_[p]ˣ) :
    th q z u = 0 ↔ ∃ m : ℤ, u = z * q ^ m := by
  unfold th
  rw [(hT q hq).2.2.1]
  constructor
  · rintro ⟨m, hm⟩; exact ⟨m, by rw [← hm, mul_comm z, inv_mul_cancel_right]⟩
  · rintro ⟨m, hm⟩; exact ⟨m, by rw [hm, mul_comm z, mul_inv_cancel_right]⟩

theorem th_neg (hT : ThetaFunctionProperties p) {q : ℂ_[p]ˣ} (hq : ‖(q : ℂ_[p])‖ < 1) (z : ℂ_[p]ˣ) : th q z (-z) ≠ 0 := by
  intro h
  obtain ⟨m, hm⟩ := (th_eq_zero hT hq z (-z)).mp h
  have h1 : (-1 : ℂ_[p]ˣ) = q ^ m := by
    have := congrArg (fun v => z⁻¹ * v) hm
    simp only [mul_neg, inv_mul_cancel_left] at this
    rw [← this]; simp
  have h2 := eq_one_of_eq_zpow_of_norm_eq_one hq h1 (by simp)
  exact neg_one_ne (by simpa using congrArg Units.val h2)

theorem th_ne (hT : ThetaFunctionProperties p) {q : ℂ_[p]ˣ} (hq : ‖(q : ℂ_[p])‖ < 1) (z : ℂ_[p]ˣ) : th q z ≠ 0 :=
  fun h => th_neg hT hq z (congrFun h (-z))

theorem deg1 (hL : LaurentSeriesProperties p) (hT : ThetaFunctionProperties p) {q : ℂ_[p]ˣ} (hq : ‖(q : ℂ_[p])‖ < 1) (c : ℂ_[p]ˣ)
    {f : ℂ_[p]ˣ → ℂ_[p]} (hf : f ∈ V q 1 (c : ℂ_[p])) : ∃ κ : ℂ_[p], f = κ • th q (-c) := by
  have ht : th q (-c) ∈ V q 1 (c : ℂ_[p]) := by
    have := th_mem hT hq (-c); simpa using this
  obtain ⟨⟨e, he⟩, -⟩ := id ht
  obtain ⟨⟨a, ha⟩, -⟩ := id hf
  have hc : (c : ℂ_[p]) ≠ 0 := c.ne_zero
  have he0 : e 0 ≠ 0 := by
    intro h0
    have := zero_of hL hq one_pos hc ht he (fun i hi => by interval_cases i; simpa using h0)
    rw [this] at he
    exact th_ne hT hq (-c) (eq_zero_of he)
  refine ⟨a 0 / e 0, ?_⟩
  have hg : f + (-(a 0 / e 0)) • th q (-c) ∈ V q 1 (c : ℂ_[p]) := add_mem hf (Submodule.smul_mem _ _ ht)
  have hgl := laurent_add₂ ha (laurent_smul₂ (-(a 0 / e 0)) he)
  have h0 := zero_of hL hq one_pos hc hg hgl (fun i hi => by
    interval_cases i
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Nat.cast_zero]
    rw [neg_mul, div_mul_cancel₀ _ he0, add_neg_cancel])
  rw [h0] at hgl
  have h1 := eq_zero_of hgl
  rw [neg_smul, ← sub_eq_add_neg, sub_eq_zero] at h1
  exact h1

theorem deg0 (hL : LaurentSeriesProperties p) {q : ℂ_[p]ˣ} (hq : ‖(q : ℂ_[p])‖ < 1) (c : ℂ_[p]) {f : ℂ_[p]ˣ → ℂ_[p]}
    (hf : InV q 0 c f) : f = 0 ∨ ∃ (m : ℤ) (κ : ℂ_[p]), κ ≠ 0 ∧ c = ((q ^ m : ℂ_[p]ˣ) : ℂ_[p]) ∧
      ∀ u : ℂ_[p]ˣ, f u = κ * ((u ^ m : ℂ_[p]ˣ) : ℂ_[p]) := by
  obtain ⟨⟨a, ha⟩, -⟩ := id hf
  by_cases h : a = 0
  · left; rw [h] at ha; exact eq_zero_of ha
  right
  obtain ⟨m, hm⟩ : ∃ m, a m ≠ 0 := by
    by_contra hc; exact h (funext fun n => by_contra fun hn => hc ⟨n, hn⟩)
  have hr := recur hL hq hf ha
  have hcm : c = ((q ^ m : ℂ_[p]ˣ) : ℂ_[p]) := by
    have h1 := hr m
    simp only [Nat.cast_zero, add_zero] at h1
    rw [coe_zpow]; exact (mul_left_cancel₀ hm (h1.trans (mul_comm _ _))).symm
  have hz : ∀ n, n ≠ m → a n = 0 := by
    intro n hn
    have h1 := hr n
    simp only [Nat.cast_zero, add_zero] at h1
    by_contra hne
    rw [hcm, coe_zpow] at h1
    have h2 := congrArg norm (mul_left_cancel₀ hne (h1.trans (mul_comm _ _)))
    rw [norm_zpow, norm_zpow] at h2
    exact hn (zpow_right_injective₀ (norm_pos_iff.mpr q.ne_zero) hq.ne h2)
  refine ⟨m, a m, hm, hcm, fun u => ?_⟩
  have h4 : (fun n => a n * ((u ^ n : ℂ_[p]ˣ) : ℂ_[p])) =
      fun n => if n = m then a m * ((u ^ m : ℂ_[p]ˣ) : ℂ_[p]) else 0 := by
    funext n
    split_ifs with hn
    · rw [hn]
    · rw [hz n hn, zero_mul]
  have h5 := ha u
  rw [h4] at h5
  exact h5.unique (hasSum_ite_eq m _)

theorem laurent_shift {a : ℤ → ℂ_[p]} {f : ℂ_[p]ˣ → ℂ_[p]} (ha : HasL a f) (k : ℤ) :
    HasL (fun n => a (n - k)) (fun u => (u : ℂ_[p]) ^ k * f u) := by
  intro u
  have h2 := (ha u).mul_left ((u : ℂ_[p]) ^ k)
  rw [← (Equiv.subRight k).hasSum_iff] at h2
  refine (congrArg (fun F => HasSum F ((u : ℂ_[p]) ^ k * f u)) ?_).mpr h2
  funext n
  have hu : (u : ℂ_[p]) ≠ 0 := u.ne_zero
  simp only [Function.comp_apply, Equiv.subRight_apply, coe_zpow]
  rw [mul_left_comm, ← zpow_add₀ hu]
  simp

theorem laurent_monomial₃ (κ : ℂ_[p]) (m : ℤ) :
    HasL (fun n => if n = m then κ else 0) (fun u => κ * (u : ℂ_[p]) ^ m) := by
  intro u
  have h4 : (fun n => (if n = m then κ else 0) * ((u ^ n : ℂ_[p]ˣ) : ℂ_[p])) =
      fun n => if n = m then κ * (u : ℂ_[p]) ^ m else 0 := by
    funext n
    split_ifs with hn
    · rw [hn, coe_zpow]
    · rw [zero_mul]
  rw [h4]
  exact hasSum_ite_eq m _

theorem div0 (hL : LaurentSeriesProperties p) (hT : ThetaFunctionProperties p) {q : ℂ_[p]ˣ} (hq : ‖(q : ℂ_[p])‖ < 1) {c : ℂ_[p]} (hc : c ≠ 0)
    {f : ℂ_[p]ˣ → ℂ_[p]} (hf : InV q 1 c f) (z : ℂ_[p]ˣ) (hz : f z = 0) :
    ∃ g, InV q 0 (-c * ((z⁻¹ : ℂ_[p]ˣ) : ℂ_[p])) g ∧ ∀ u, f u = th q z u * g u := by
  obtain ⟨κ, hκ⟩ := deg1 hL hT hq (Units.mk0 c hc) hf
  by_cases hk : κ = 0
  · refine ⟨0, (V q 0 _).zero_mem, fun u => ?_⟩
    rw [hκ, hk]; simp
  have h1 : th q (-Units.mk0 c hc) z = 0 := by
    rw [hκ] at hz; simpa [hk] using hz
  obtain ⟨m, hm⟩ := (th_eq_zero hT hq _ _).mp h1
  have hzc : (z : ℂ_[p]) = -c * (q : ℂ_[p]) ^ m := by rw [hm]; simp
  have hqm : (q : ℂ_[p]) ^ (-m) * (q : ℂ_[p]) ^ m = 1 := by
    rw [← zpow_add₀ q.ne_zero]; simp
  have hh : (fun u : ℂ_[p]ˣ => (u : ℂ_[p]) ^ (-m) * th q z u) ∈ V q 1 (Units.mk0 c hc : ℂ_[p]) := by
    obtain ⟨⟨b, hb⟩, hfe⟩ := th_mem hT hq z
    refine ⟨⟨_, laurent_shift hb (-m)⟩, fun u => ?_⟩
    have e1 := hfe u
    beta_reduce
    rw [Units.val_mul, mul_zpow, Units.val_mk0]
    calc (q : ℂ_[p]) ^ (-m) * (u : ℂ_[p]) ^ (-m) * th q z (q * u) * (u : ℂ_[p]) ^ 1
        = (q : ℂ_[p]) ^ (-m) * (u : ℂ_[p]) ^ (-m) * (th q z (q * u) * (u : ℂ_[p]) ^ 1) := by ring
      _ = c * ((u : ℂ_[p]) ^ (-m) * th q z u) := by
        rw [e1, hzc]; linear_combination (c * (u : ℂ_[p]) ^ (-m) * th q z u) * hqm
  obtain ⟨κ0, hκ0⟩ := deg1 hL hT hq (Units.mk0 c hc) hh
  have hk0 : κ0 ≠ 0 := by
    intro h0
    have h2 := congrFun hκ0 (-z)
    rw [h0] at h2
    simp only [zero_smul, Pi.zero_apply, mul_eq_zero] at h2
    rcases h2 with h2 | h2
    · exact zpow_ne_zero _ (-z).ne_zero h2
    · exact th_neg hT hq z h2
  refine ⟨fun u => κ * κ0⁻¹ * (u : ℂ_[p]) ^ (-m), ⟨⟨_, laurent_monomial₃ (κ * κ0⁻¹) (-m)⟩, fun u => ?_⟩, fun u => ?_⟩
  · beta_reduce
    rw [Units.val_mul, mul_zpow, Units.val_inv_eq_inv_val, hzc]
    have hq0 : (q : ℂ_[p]) ^ m ≠ 0 := zpow_ne_zero _ q.ne_zero
    have : (q : ℂ_[p]) ^ (-m) = ((q : ℂ_[p]) ^ m)⁻¹ := zpow_neg _ _
    rw [this]; field_simp
  · have e2 := congrFun hκ0 u
    simp only [Pi.smul_apply, smul_eq_mul] at e2
    rw [hκ]
    simp only [Pi.smul_apply, smul_eq_mul]
    have e3 : th q (-Units.mk0 c hc) u = κ0⁻¹ * ((u : ℂ_[p]) ^ (-m) * th q z u) := by
      rw [e2]; field_simp
    rw [e3]; ring

end ThetaDivisionBase
end DeRhamReciprocity.TateCurveTheta

end
end
section

open scoped Classical
noncomputable section
namespace DeRhamReciprocity.TateCurveTheta
namespace ThetaMultiplicationMap
open ThetaSpaceCoefficients ThetaDivisionBase
variable {p : ℕ} [Fact p.Prime]

theorem prod_mem (hL : LaurentSeriesProperties p) (hT : ThetaFunctionProperties p) {q : ℂ_[p]ˣ} (hq : ‖(q : ℂ_[p])‖ < 1) {d : ℕ} {c : ℂ_[p]}
    (z : ℂ_[p]ˣ) {g : ℂ_[p]ˣ → ℂ_[p]} (hg : g ∈ V q d (-c * ((z⁻¹ : ℂ_[p]ˣ) : ℂ_[p]))) :
    (fun u => th q z u * g u) ∈ V q (d + 1) c := by
  obtain ⟨⟨b, hb⟩, hfe⟩ := th_mem hT hq z
  obtain ⟨⟨a, ha⟩, hge⟩ := hg
  refine ⟨⟨_, hL.1 b a _ _ hb ha⟩, fun u => ?_⟩
  have e1 := hfe u
  have e2 := hge u
  beta_reduce
  have hz : (z : ℂ_[p]) * ((z⁻¹ : ℂ_[p]ˣ) : ℂ_[p]) = 1 := by simp
  calc th q z (q * u) * g (q * u) * (u : ℂ_[p]) ^ (d + 1)
      = (th q z (q * u) * (u : ℂ_[p]) ^ 1) * (g (q * u) * (u : ℂ_[p]) ^ d) := by ring
    _ = c * (th q z u * g u) := by
      rw [e1, e2]; linear_combination (c * th q z u * g u) * hz

theorem prod_inj (hL : LaurentSeriesProperties p) (hT : ThetaFunctionProperties p) {q : ℂ_[p]ˣ} (hq : ‖(q : ℂ_[p])‖ < 1) {d : ℕ} {c : ℂ_[p]}
    (z : ℂ_[p]ˣ) {g : ℂ_[p]ˣ → ℂ_[p]} (hg : g ∈ V q d c) (h0 : ∀ u, th q z u * g u = 0) : g = 0 := by
  obtain ⟨⟨a, ha⟩, -⟩ := hg
  have h1 := hL.2.1 a g q z hq ha (fun u hu => by
    have ht : th q z u ≠ 0 := fun h => by
      obtain ⟨m, hm⟩ := (th_eq_zero hT hq z u).mp h
      exact hu m hm
    exact (mul_eq_zero.mp (h0 u)).resolve_left ht)
  rw [h1] at ha
  exact eq_zero_of ha

def mulM (hL : LaurentSeriesProperties p) (hT : ThetaFunctionProperties p) {q : ℂ_[p]ˣ} (hq : ‖(q : ℂ_[p])‖ < 1) (d : ℕ) (c : ℂ_[p])
    (z : ℂ_[p]ˣ) : V q d (-c * ((z⁻¹ : ℂ_[p]ˣ) : ℂ_[p])) →ₗ[ℂ_[p]] V q (d + 1) c where
  toFun g := ⟨fun u => th q z u * (g : ℂ_[p]ˣ → ℂ_[p]) u, prod_mem hL hT hq z g.2⟩
  map_add' f g := by
    apply Subtype.ext; funext u
    simp [mul_add]
  map_smul' k f := by
    apply Subtype.ext; funext u
    simp [mul_left_comm]

theorem mulM_apply (hL : LaurentSeriesProperties p) (hT : ThetaFunctionProperties p) {q : ℂ_[p]ˣ} (hq : ‖(q : ℂ_[p])‖ < 1) (d : ℕ) (c : ℂ_[p])
    (z : ℂ_[p]ˣ) (g : V q d (-c * ((z⁻¹ : ℂ_[p]ˣ) : ℂ_[p]))) (u : ℂ_[p]ˣ) :
    ((mulM hL hT hq d c z g : V q (d + 1) c) : ℂ_[p]ˣ → ℂ_[p]) u = th q z u * (g : ℂ_[p]ˣ → ℂ_[p]) u :=
  rfl

theorem mulM_inj (hL : LaurentSeriesProperties p) (hT : ThetaFunctionProperties p) {q : ℂ_[p]ˣ} (hq : ‖(q : ℂ_[p])‖ < 1) (d : ℕ) (c : ℂ_[p])
    (z : ℂ_[p]ˣ) : Function.Injective (mulM hL hT hq d c z) := by
  rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
  intro g hg
  have h1 := LinearMap.mem_ker.mp hg
  exact Subtype.ext (prod_inj hL hT hq z g.2 fun u => by
    have := congrFun (congrArg Subtype.val h1) u
    rw [mulM_apply] at this
    exact this)

def ev (q : ℂ_[p]ˣ) (d : ℕ) (c : ℂ_[p]) (z : ℂ_[p]ˣ) : V q d c →ₗ[ℂ_[p]] ℂ_[p] where
  toFun f := (f : ℂ_[p]ˣ → ℂ_[p]) z
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem th_self (hT : ThetaFunctionProperties p) {q : ℂ_[p]ˣ} (hq : ‖(q : ℂ_[p])‖ < 1) (z : ℂ_[p]ˣ) : th q z z = 0 :=
  (th_eq_zero hT hq z z).mpr ⟨0, by simp⟩

theorem key (hL : LaurentSeriesProperties p) (hT : ThetaFunctionProperties p) {q : ℂ_[p]ˣ} (hq : ‖(q : ℂ_[p])‖ < 1) (d : ℕ) {c : ℂ_[p]}
    (hc : c ≠ 0) (z : ℂ_[p]ˣ) (hW : Module.finrank ℂ_[p] (V q d (-c * ((z⁻¹ : ℂ_[p]ˣ) : ℂ_[p]))) = d)
    (hne : ∃ f ∈ V q (d + 1) c, f z ≠ 0) :
    LinearMap.range (mulM hL hT hq d c z) = LinearMap.ker (ev q (d + 1) c z) ∧
      Module.finrank ℂ_[p] (V q (d + 1) c) = d + 1 := by
  obtain ⟨hfd, hle⟩ := fin_le hL hq (d := d + 1) (by omega) hc
  have hR : Module.finrank ℂ_[p] (LinearMap.range (mulM hL hT hq d c z)) = d := by
    rw [LinearMap.finrank_range_of_inj (mulM_inj hL hT hq d c z), hW]
  have hsub : LinearMap.range (mulM hL hT hq d c z) ≤ LinearMap.ker (ev q (d + 1) c z) := by
    rintro _ ⟨g, rfl⟩
    rw [LinearMap.mem_ker]
    show ((mulM hL hT hq d c z g : V q (d + 1) c) : ℂ_[p]ˣ → ℂ_[p]) z = 0
    rw [mulM_apply, th_self hT hq, zero_mul]
  have htop : LinearMap.ker (ev q (d + 1) c z) ≠ ⊤ := by
    obtain ⟨f, hf, hfz⟩ := hne
    intro h
    have : (⟨f, hf⟩ : V q (d + 1) c) ∈ LinearMap.ker (ev q (d + 1) c z) := by rw [h]; trivial
    exact hfz (LinearMap.mem_ker.mp this)
  have hlt := Submodule.finrank_lt htop
  have hmo := Submodule.finrank_mono hsub
  refine ⟨Submodule.eq_of_le_of_finrank_le hsub (by omega), by omega⟩

end ThetaMultiplicationMap
end DeRhamReciprocity.TateCurveTheta

end
end
section

open scoped Classical
noncomputable section
namespace DeRhamReciprocity.TateCurveTheta
namespace ThetaSpaceDimension
open ThetaSpaceCoefficients ThetaDivisionBase ThetaMultiplicationMap
variable {p : ℕ} [Fact p.Prime]

theorem nq1 {q : ℂ_[p]ˣ} (hq : ‖(q : ℂ_[p])‖ < 1) {m : ℤ} {x : ℂ_[p]} (hx : ‖x‖ = 1)
    (h : (q : ℂ_[p]) ^ m = x) : x = 1 := by
  have hm : m = 0 := by
    rw [← h, norm_zpow] at hx
    exact (zpow_eq_one_iff_right₀ (norm_nonneg _) hq.ne).mp hx
  rw [← h, hm, zpow_zero]

theorem theta_neg_ne_zero (hT : ThetaFunctionProperties p) {q : ℂ_[p]ˣ} (hq : ‖(q : ℂ_[p])‖ < 1) (z : ℂ_[p]ˣ) : th q (-z) z ≠ 0 := by
  intro h
  obtain ⟨m, hm⟩ := (th_eq_zero hT hq _ _).mp h
  have h1 := congrArg Units.val hm
  simp only [Units.val_mul, Units.val_neg, coe_zpow] at h1
  have hz : (z : ℂ_[p]) ≠ 0 := z.ne_zero
  have h2 : (q : ℂ_[p]) ^ m = -1 := by
    apply mul_left_cancel₀ hz; linear_combination h1
  exact neg_one_ne (nq1 hq (by simp) h2)

theorem two_of (hL : LaurentSeriesProperties p) (hT : ThetaFunctionProperties p) {q : ℂ_[p]ˣ} (hq : ‖(q : ℂ_[p])‖ < 1) {c : ℂ_[p]} (hc : c ≠ 0)
    (z w : ℂ_[p]ˣ) (h1 : th q w z ≠ 0)
    (h2 : ∀ m : ℤ, (z : ℂ_[p]) ≠ c * (w : ℂ_[p])⁻¹ * (q : ℂ_[p]) ^ m) :
    ∃ f ∈ V q 2 c, f z ≠ 0 := by
  have hw : -c * ((w⁻¹ : ℂ_[p]ˣ) : ℂ_[p]) ≠ 0 := mul_ne_zero (neg_ne_zero.mpr hc) (Units.ne_zero _)
  set cw := Units.mk0 _ hw with hcw
  have hg : th q (-cw) ∈ V q 1 (-c * ((w⁻¹ : ℂ_[p]ˣ) : ℂ_[p])) := by
    have := th_mem hT hq (-cw)
    rwa [Units.val_neg, neg_neg, hcw, Units.val_mk0] at this
  refine ⟨_, prod_mem hL hT hq (d := 1) w hg, mul_ne_zero h1 fun h => ?_⟩
  obtain ⟨m, hm⟩ := (th_eq_zero hT hq _ _).mp h
  have h3 := congrArg Units.val hm
  simp only [Units.val_mul, Units.val_neg, coe_zpow, hcw, Units.val_mk0, Units.val_inv_eq_inv_val] at h3
  exact h2 m (by rw [h3]; ring)

theorem base (hL : LaurentSeriesProperties p) (hT : ThetaFunctionProperties p) {q : ℂ_[p]ˣ} (hq : ‖(q : ℂ_[p])‖ < 1) {c : ℂ_[p]} (hc : c ≠ 0)
    (z : ℂ_[p]ˣ) : ∃ f ∈ V q 2 c, f z ≠ 0 := by
  have hz : (z : ℂ_[p]) ≠ 0 := z.ne_zero
  by_cases hA : ∀ m : ℤ, (z : ℂ_[p]) ≠ c * ((-z : ℂ_[p]ˣ) : ℂ_[p])⁻¹ * (q : ℂ_[p]) ^ m
  · exact two_of hL hT hq hc z (-z) (theta_neg_ne_zero hT hq z) hA
  simp only [not_forall, not_not] at hA
  obtain ⟨m, hm⟩ := hA
  obtain ⟨i0, hi⟩ := IsAlgClosed.exists_pow_nat_eq (-1 : ℂ_[p]) two_pos
  have hi0 : i0 ≠ 0 := by
    rintro rfl
    have h0 : (-1 : ℂ_[p]) = 0 := by rw [← hi]; ring
    exact one_ne_zero (neg_eq_zero.mp h0)
  have hin : ‖-i0‖ = 1 := by
    rw [norm_neg]
    have h1 := congrArg norm hi
    rw [norm_pow, norm_neg, norm_one] at h1
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).mp h1
  have hbad : -i0 ≠ 1 := by
    intro h
    have h1 : i0 = -1 := by linear_combination -h
    rw [h1] at hi
    exact neg_one_ne (by linear_combination -hi)
  refine two_of hL hT hq hc z (Units.mk0 i0 hi0 * z) ?_ ?_
  · intro h
    obtain ⟨k, hk⟩ := (th_eq_zero hT hq _ _).mp h
    have h1 := congrArg Units.val hk
    simp only [Units.val_mul, coe_zpow, Units.val_mk0] at h1
    have e' : i0 * (q : ℂ_[p]) ^ k = 1 := by
      apply mul_left_cancel₀ hz; linear_combination -h1
    exact hbad (nq1 hq hin (by linear_combination (q : ℂ_[p]) ^ k * hi - i0 * e'))
  · intro k hk
    simp only [Units.val_neg, Units.val_mul, Units.val_mk0] at hm hk
    have A1 : (-(z : ℂ_[p])) * (-(z : ℂ_[p]))⁻¹ = 1 := mul_inv_cancel₀ (neg_ne_zero.mpr hz)
    have A2 : (i0 * (z : ℂ_[p])) * (i0 * (z : ℂ_[p]))⁻¹ = 1 := mul_inv_cancel₀ (mul_ne_zero hi0 hz)
    have e1 : (z : ℂ_[p]) * z = -c * (q : ℂ_[p]) ^ m := by
      linear_combination (z : ℂ_[p]) * hm - c * (q : ℂ_[p]) ^ m * A1
    have e2 : i0 * z * z = c * (q : ℂ_[p]) ^ k := by
      linear_combination i0 * (z : ℂ_[p]) * hk + c * (q : ℂ_[p]) ^ k * A2
    have e3 : (q : ℂ_[p]) ^ k = -i0 * (q : ℂ_[p]) ^ m :=
      mul_left_cancel₀ hc (by linear_combination -e2 + i0 * e1)
    have e4 : (q : ℂ_[p]) ^ (k - m) = -i0 := by
      have hq0 : (q : ℂ_[p]) ^ m ≠ 0 := zpow_ne_zero _ q.ne_zero
      apply mul_right_cancel₀ hq0
      rw [← zpow_add₀ q.ne_zero, sub_add_cancel, e3]
    exact hbad (nq1 hq hin e4)

theorem nz (hL : LaurentSeriesProperties p) (hT : ThetaFunctionProperties p) {q : ℂ_[p]ˣ} (hq : ‖(q : ℂ_[p])‖ < 1) :
    ∀ n : ℕ, ∀ c : ℂ_[p], c ≠ 0 → ∀ z : ℂ_[p]ˣ, ∃ f ∈ V q (n + 2) c, f z ≠ 0
  | 0 => fun c hc z => base hL hT hq hc z
  | n + 1 => fun c hc z => by
    obtain ⟨g, hg, hgz⟩ := nz hL hT hq n (-c * (((-z)⁻¹ : ℂ_[p]ˣ) : ℂ_[p]))
      (mul_ne_zero (neg_ne_zero.mpr hc) (Units.ne_zero _)) z
    exact ⟨_, prod_mem hL hT hq (-z) hg, mul_ne_zero (theta_neg_ne_zero hT hq z) hgz⟩

theorem dim (hL : LaurentSeriesProperties p) (hT : ThetaFunctionProperties p) {q : ℂ_[p]ˣ} (hq : ‖(q : ℂ_[p])‖ < 1) :
    ∀ n : ℕ, ∀ c : ℂ_[p], c ≠ 0 → Module.finrank ℂ_[p] (V q (n + 1) c) = n + 1
  | 0 => fun c hc => by
    obtain ⟨hfd, hle⟩ := fin_le hL hq (d := 1) one_pos hc
    have hm : th q (-Units.mk0 c hc) ∈ V q 1 c := by
      have := th_mem hT hq (-Units.mk0 c hc)
      rwa [Units.val_neg, neg_neg, Units.val_mk0] at this
    have hpos : 0 < Module.finrank ℂ_[p] (V q 1 c) :=
      Module.finrank_pos_iff_exists_ne_zero.mpr
        ⟨⟨_, hm⟩, fun h => th_ne hT hq _ (congrArg Subtype.val h)⟩
    show Module.finrank ℂ_[p] (V q 1 c) = 1
    omega
  | n + 1 => fun c hc =>
    (key hL hT hq (n + 1) hc 1
      (dim hL hT hq n _ (mul_ne_zero (neg_ne_zero.mpr hc) (Units.ne_zero _))) (nz hL hT hq n c hc 1)).2

end ThetaSpaceDimension
end DeRhamReciprocity.TateCurveTheta

end
end
section

open scoped Classical
noncomputable section
namespace DeRhamReciprocity.TateCurveTheta
namespace ThetaDivision
open ThetaSpaceCoefficients ThetaDivisionBase ThetaMultiplicationMap ThetaSpaceDimension
variable {p : ℕ} [Fact p.Prime]

theorem exists_eq_theta_mul_of_eq_zero (hL : LaurentSeriesProperties p) (hT : ThetaFunctionProperties p) {q : ℂ_[p]ˣ} (hq : ‖(q : ℂ_[p])‖ < 1) (n : ℕ) {c : ℂ_[p]}
    (hc : c ≠ 0) {f : ℂ_[p]ˣ → ℂ_[p]} (hf : InV q (n + 2) c f) (z : ℂ_[p]ˣ) (hz : f z = 0) :
    ∃ g, InV q (n + 1) (-c * ((z⁻¹ : ℂ_[p]ˣ) : ℂ_[p])) g ∧ ∀ u, f u = th q z u * g u := by
  have hk := (key hL hT hq (n + 1) hc z
    (dim hL hT hq n _ (mul_ne_zero (neg_ne_zero.mpr hc) (Units.ne_zero _))) (nz hL hT hq n c hc z)).1
  have hmem : (⟨f, hf⟩ : V q (n + 1 + 1) c) ∈ LinearMap.ker (ev q (n + 1 + 1) c z) :=
    LinearMap.mem_ker.mpr hz
  rw [← hk] at hmem
  obtain ⟨g, hg⟩ := hmem
  refine ⟨g, g.2, fun u => ?_⟩
  have h1 := congrFun (congrArg Subtype.val hg) u
  rw [mulM_apply] at h1
  exact h1.symm

end ThetaDivision

theorem div_of (p : ℕ) [Fact p.Prime] (hL : LaurentSeriesProperties p) (hT : ThetaFunctionProperties p) : Div p := by
  intro q hq
  refine ⟨fun d c f z hc hf hz => ?_, fun c f hf => ThetaDivisionBase.deg0 hL hq c hf, fun c f hf => ?_⟩
  · rcases d with _ | n
    · exact ThetaDivisionBase.div0 hL hT hq hc hf z hz
    · exact ThetaDivision.exists_eq_theta_mul_of_eq_zero hL hT hq n hc hf z hz
  · obtain ⟨κ, hκ⟩ := ThetaDivisionBase.deg1 hL hT hq c hf
    exact ⟨κ, fun u => by rw [hκ]; rfl⟩

end DeRhamReciprocity.TateCurveTheta



end
end
section

open scoped Classical
open PowerSeries
noncomputable section
namespace DeRhamReciprocity.TateCurveTheta.TaylorRepresentation
variable {p : ℕ} [Fact p.Prime]

def Rep (f : ℂ_[p]ˣ → ℂ_[p]) (S : PowerSeries ℂ_[p]) : Prop := ∃ F, Jet F ∧ F 0 = f ∧ tay F = S

theorem rep_mul (hL : LaurentSeriesProperties p) {f g : ℂ_[p]ˣ → ℂ_[p]} {S S' : PowerSeries ℂ_[p]} (hf : Rep f S)
    (hg : Rep g S') : Rep (fun u => f u * g u) (S * S') := by
  obtain ⟨F, hF, rfl, rfl⟩ := hf
  obtain ⟨G, hG, rfl, rfl⟩ := hg
  exact (hL.2.2.2 F G hF hG).2.2.2.2

theorem rep_lin (hL : LaurentSeriesProperties p) {f g : ℂ_[p]ˣ → ℂ_[p]} {S S' : PowerSeries ℂ_[p]} (hf : Rep f S)
    (hg : Rep g S') (c : ℂ_[p]) : Rep (fun u => f u + c * g u) (S + C c * S') := by
  obtain ⟨F, hF, rfl, rfl⟩ := hf
  obtain ⟨G, hG, rfl, rfl⟩ := hg
  exact ⟨_, ((hL.2.2.2 F G hF hG).2.2.2.1 c).1, rfl, ((hL.2.2.2 F G hF hG).2.2.2.1 c).2⟩

theorem rep_unique (hL : LaurentSeriesProperties p) {f : ℂ_[p]ˣ → ℂ_[p]} {S S' : PowerSeries ℂ_[p]} (hf : Rep f S)
    (hg : Rep f S') : S = S' := by
  obtain ⟨F, hF, h0, rfl⟩ := hf
  obtain ⟨G, hG, h1, rfl⟩ := hg
  rw [(hL.2.2.2 F G hF hG).1 (h0.trans h1.symm)]

theorem rep_congr {f g : ℂ_[p]ˣ → ℂ_[p]} {S S' : PowerSeries ℂ_[p]} (hf : Rep f S) (h1 : f = g)
    (h2 : S = S') : Rep g S' := by
  subst h1 h2; exact hf

theorem rep_coeff (f : ℂ_[p]ˣ → ℂ_[p]) (S : PowerSeries ℂ_[p]) (hf : Rep f S) : coeff 0 S = f 1 := by
  obtain ⟨F, _, rfl, rfl⟩ := hf
  simp [tay]

theorem rep_of (hL : LaurentSeriesProperties p) (a : ℤ → ℂ_[p]) (f : ℂ_[p]ˣ → ℂ_[p]) (ha : HasL a f) : ∃ S, Rep f S := by
  obtain ⟨F, hF, h0⟩ := hL.2.2.1 a f ha
  exact ⟨_, F, hF, h0, rfl⟩

theorem jet_shift (hL : LaurentSeriesProperties p) (F : ℕ → ℂ_[p]ˣ → ℂ_[p]) (hF : Jet F) : ∀ j : ℕ,
    Jet (fun k => F (k + j)) ∧ tay (fun k => F (k + j)) = (CompatibilityTheory.PowerSeries.derivative ℂ_[p])^[j] (tay F)
  | 0 => by simpa using hF
  | j + 1 => by
    obtain ⟨h1, h2⟩ := jet_shift hL F hF j
    have hh := hL.2.2.2 _ _ h1 h1
    have e : (fun k => F (k + (j + 1))) = fun k => F (k + 1 + j) := by
      funext k; rw [show k + (j + 1) = k + 1 + j by omega]
    rw [e]
    refine ⟨hh.2.1, ?_⟩
    rw [hh.2.2.1, h2, Function.iterate_succ_apply']

theorem rep_jet (hL : LaurentSeriesProperties p) (F : ℕ → ℂ_[p]ˣ → ℂ_[p]) (hF : Jet F) (j : ℕ) :
    Rep (F j) ((CompatibilityTheory.PowerSeries.derivative ℂ_[p])^[j] (tay F)) :=
  ⟨_, (jet_shift hL F hF j).1, by simp, (jet_shift hL F hF j).2⟩

theorem dvd_cancel (T S : PowerSeries ℂ_[p]) (n : ℕ) (h0 : coeff 0 T = 0) (h1 : coeff 1 T ≠ 0)
    (h : X ^ (n + 1) ∣ T * S) : X ^ n ∣ S := by
  obtain ⟨T1, rfl⟩ : X ∣ T := by rw [X_dvd_iff, ← coeff_zero_eq_constantCoeff_apply]; exact h0
  have hu : IsUnit T1 := by
    rw [isUnit_iff_constantCoeff, ← coeff_zero_eq_constantCoeff_apply, isUnit_iff_ne_zero]
    rwa [coeff_succ_X_mul] at h1
  rw [pow_succ', mul_assoc] at h
  have h2 : X ^ n ∣ T1 * S := (mul_dvd_mul_iff_left X_ne_zero).1 h
  exact (hu.dvd_mul_left).1 h2

end DeRhamReciprocity.TateCurveTheta.TaylorRepresentation
end
end
section

open scoped Classical
open PowerSeries
noncomputable section
namespace DeRhamReciprocity.TateCurveTheta.ThetaSpaceVanishing
variable {p : ℕ} [Fact p.Prime]
open DeRhamReciprocity.TateCurveTheta.TaylorRepresentation

theorem thetaSpace_mul (hL : LaurentSeriesProperties p) {q : ℂ_[p]ˣ} {d e : ℕ} {c c' : ℂ_[p]} {f g : ℂ_[p]ˣ → ℂ_[p]}
    (hf : InV q d c f) (hg : InV q e c' g) : InV q (d + e) (c * c') (fun u => f u * g u) := by
  obtain ⟨⟨a, ha⟩, hf⟩ := hf
  obtain ⟨⟨b, hb⟩, hg⟩ := hg
  refine ⟨⟨_, hL.1 a b f g ha hb⟩, fun u => ?_⟩
  rw [pow_add]
  linear_combination (g (q * u) * (u : ℂ_[p]) ^ e) * hf u + (c * f u) * hg u

theorem inv_lin {q : ℂ_[p]ˣ} {d : ℕ} {c : ℂ_[p]} {f g : ℂ_[p]ˣ → ℂ_[p]}
    (hf : InV q d c f) (hg : InV q d c g) (k : ℂ_[p]) : InV q d c (fun u => f u + k * g u) := by
  obtain ⟨⟨a, ha⟩, hf⟩ := hf
  obtain ⟨⟨b, hb⟩, hg⟩ := hg
  refine ⟨⟨fun n => a n + k * b n, fun u => ?_⟩, fun u => ?_⟩
  · convert (ha u).add ((hb u).mul_left k) using 1
    funext n; ring
  · linear_combination hf u + k * hg u

theorem inv_congr {q : ℂ_[p]ˣ} {d d' : ℕ} {c c' : ℂ_[p]} {f : ℂ_[p]ˣ → ℂ_[p]}
    (hf : InV q d c f) (h1 : d = d') (h2 : c = c') : InV q d' c' f := by
  subst h1 h2; exact hf

theorem inv_theta (hT : ThetaFunctionProperties p) (q : ℂ_[p]ˣ) (hq : ‖(q : ℂ_[p])‖ < 1) :
    InV q 1 (-1) (thetaLogDerivIterate 0 (q : ℂ_[p])) := by
  simpa using (hT q hq).2.1 1

theorem vanish (hL : LaurentSeriesProperties p) (hT : ThetaFunctionProperties p) (hD : Div p) (q : ℂ_[p]ˣ) (hq : ‖(q : ℂ_[p])‖ < 1) :
    ∀ (k : ℕ) (c : ℂ_[p]) (f : ℂ_[p]ˣ → ℂ_[p]) (S : PowerSeries ℂ_[p]), c ≠ 0 → InV q k c f →
      Rep f S → X ^ (k + 1) ∣ S → f = 0 := by
  have hRT : Rep (thetaLogDerivIterate 0 (q : ℂ_[p])) (tay fun k => thetaLogDerivIterate k (q : ℂ_[p])) :=
    rep_jet hL _ (hT q hq).1 0
  have hT0 : coeff 0 (tay fun k => thetaLogDerivIterate k (q : ℂ_[p])) = 0 := by
    rw [rep_coeff _ _ hRT]
    exact ((hT q hq).2.2.1 1).2 ⟨0, by simp⟩
  have hT1 : coeff 1 (tay fun k => thetaLogDerivIterate k (q : ℂ_[p])) ≠ 0 := by
    simp only [tay, coeff_mk, Nat.factorial_one, Nat.cast_one, div_one]
    rw [(hT q hq).2.2.2.1]
    exact (hT q hq).2.2.2.2.1
  have f1 : ∀ (j : ℕ) (f : ℂ_[p]ˣ → ℂ_[p]) (S : PowerSeries ℂ_[p]), Rep f S → X ^ (j + 1) ∣ S →
      f 1 = 0 := fun j f S hf h => by
    rw [← rep_coeff f S hf]
    exact X_pow_dvd_iff.1 h 0 (by omega)
  intro k
  induction k with
  | zero =>
    intro c f S hc hf hS h
    rcases (hD q hq).2.1 c f hf with h' | ⟨m, κ, hκ, -, hfm⟩
    · exact h'
    · exfalso
      have := f1 0 f S hS h
      rw [hfm 1] at this
      simp at this
      exact hκ this
  | succ k ih =>
    intro c f S hc hf hS h
    obtain ⟨g, hg, hfg⟩ := (hD q hq).1 k c f 1 hc hf (f1 _ f S hS h)
    obtain ⟨a, ha⟩ := hg.1
    obtain ⟨Sg, hSg⟩ := rep_of hL a g ha
    have hfe : (fun u => thetaLogDerivIterate 0 (q : ℂ_[p]) u * g u) = f := funext fun u => by rw [hfg u]; simp
    have hprod := rep_congr (rep_mul hL hRT hSg) hfe rfl
    rw [rep_unique hL hS hprod] at h
    have hg0 := ih _ g Sg (by simp [hc]) hg hSg (DeRhamReciprocity.TateCurveTheta.TaylorRepresentation.dvd_cancel _ Sg (k + 1) hT0 hT1 h)
    funext u
    rw [hfg u, hg0]
    simp

end DeRhamReciprocity.TateCurveTheta.ThetaSpaceVanishing
end
end
section

open scoped Classical
open Filter Topology
noncomputable section
namespace DeRhamReciprocity.TateCurveTheta.ThetaMomentSeries
variable {p : ℕ} [Fact p.Prime]

theorem sub_one_le_triangular_and_neg_le (n : ℤ) : n - 1 ≤ n * (n - 1) / 2 ∧ -n ≤ n * (n - 1) / 2 := by
  have h1 : 2 * (n - 1) ≤ n * (n - 1) := by
    rcases le_or_gt n 1 with h | h
    · nlinarith [mul_nonneg (sub_nonneg.2 h) (by linarith : (0:ℤ) ≤ 2 - n)]
    · nlinarith [mul_nonneg (by linarith : (0:ℤ) ≤ n - 1) (by omega : (0:ℤ) ≤ n - 2)]
  have h2 : -2 * n ≤ n * (n - 1) := by
    rcases le_or_gt n (-1) with h | h
    · nlinarith [mul_nonneg (by linarith : (0:ℤ) ≤ -n) (by linarith : (0:ℤ) ≤ -n - 1)]
    · nlinarith [mul_nonneg (by omega : (0:ℤ) ≤ n) (by omega : (0:ℤ) ≤ n + 1)]
  generalize n * (n - 1) = t at h1 h2 ⊢
  constructor <;> omega

theorem tendsto_toNat_triangular_cofinite_atTop : Tendsto (fun n : ℤ => (n * (n - 1) / 2).toNat) cofinite atTop := by
  rw [tendsto_atTop]
  intro M
  rw [eventually_cofinite]
  refine (Set.finite_Icc (-(M : ℤ)) (M + 1)).subset ?_
  intro n hn
  simp only [Set.mem_ofPred_eq, not_le] at hn
  obtain ⟨h1, h2⟩ := sub_one_le_triangular_and_neg_le n
  generalize n * (n - 1) / 2 = t at h1 h2 hn
  simp only [Set.mem_Icc]
  omega

theorem summable_thetaMoment_terms (q : ℂ_[p]) (hq : ‖q‖ < 1) (k : ℕ) :
    Summable (fun n : ℤ => ((n : ℂ_[p]) - 1 / 2) ^ k * ((-1) ^ n * q ^ (n * (n - 1) / 2).toNat)) := by
  rw [NonarchimedeanAddGroup.summable_iff_tendsto_cofinite_zero]
  have hg : Tendsto (fun n : ℤ => (1 + ‖(1 / 2 : ℂ_[p])‖) ^ k * ‖q‖ ^ (n * (n - 1) / 2).toNat)
      cofinite (𝓝 0) := by
    have := ((tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg q) hq).comp tendsto_toNat_triangular_cofinite_atTop).const_mul
      ((1 + ‖(1 / 2 : ℂ_[p])‖) ^ k)
    simpa [Function.comp_def] using this
  refine squeeze_zero_norm (fun n => ?_) hg
  rw [norm_mul, norm_mul, norm_pow, norm_pow, norm_zpow, norm_neg, norm_one, one_zpow, one_mul]
  gcongr
  calc ‖(n : ℂ_[p]) - 1 / 2‖ ≤ ‖(n : ℂ_[p])‖ + ‖(1 / 2 : ℂ_[p])‖ := norm_sub_le _ _
    _ ≤ 1 + ‖(1 / 2 : ℂ_[p])‖ := by
      gcongr
      exact IsUltrametricDist.norm_intCast_le_one ℂ_[p] n

theorem thetaMoment_even_eq_zero (q : ℂ_[p]) (j : ℕ) : ssk (2 * j) q = 0 := by
  unfold ssk
  set f := fun n : ℤ => ((n : ℂ_[p]) - 1 / 2) ^ (2 * j) * ((-1) ^ n * q ^ (n * (n - 1) / 2).toNat)
    with hf
  have key : ∀ n, f (1 - n) = -f n := by
    intro n
    simp only [hf]
    have e1 : (1 - n) * (1 - n - 1) = n * (n - 1) := by ring
    have e2 : (((1 - n : ℤ) : ℂ_[p]) - 1 / 2) ^ (2 * j) = ((n : ℂ_[p]) - 1 / 2) ^ (2 * j) := by
      rw [pow_mul, pow_mul]; congr 1; push_cast; ring
    have e3 : (-1 : ℂ_[p]) ^ (1 - n) = -((-1) ^ n) := by
      rcases Int.even_or_odd n with ⟨m, rfl⟩ | ⟨m, rfl⟩
      · rw [(show Odd (1 - (m + m)) from ⟨-m, by ring⟩).neg_one_zpow,
          (show Even (m + m) from ⟨m, rfl⟩).neg_one_zpow]
      · rw [(show Even (1 - (2 * m + 1)) from ⟨-m, by ring⟩).neg_one_zpow,
          (show Odd (2 * m + 1) from ⟨m, rfl⟩).neg_one_zpow, neg_neg]
    rw [e1, e2, e3]; ring
  have h2 : ∑' n, f (1 - n) = ∑' n, f n := (Equiv.subLeft (1 : ℤ)).tsum_eq f
  simp only [key, tsum_neg] at h2
  have h3 : (2 : ℂ_[p]) * ∑' n, f n = 0 := by linear_combination -h2
  exact (mul_eq_zero.1 h3).resolve_left two_ne_zero

theorem thk_one_eq_sum_ssk (q : ℂ_[p]) (hq : ‖q‖ < 1) (k : ℕ) :
    thetaLogDerivIterate k q 1 = ∑ i ∈ Finset.range (k + 1), ssk i q * ((1 / 2) ^ (k - i) * (k.choose i : ℂ_[p])) := by
  calc thetaLogDerivIterate k q 1 = ∑' n : ℤ, (n : ℂ_[p]) ^ k * ((-1) ^ n * q ^ (n * (n - 1) / 2).toNat) := by
        simp [thetaLogDerivIterate]
    _ = ∑' n : ℤ, ∑ i ∈ Finset.range (k + 1), ((n : ℂ_[p]) - 1 / 2) ^ i *
          ((-1) ^ n * q ^ (n * (n - 1) / 2).toNat) * ((1 / 2) ^ (k - i) * (k.choose i : ℂ_[p])) := by
        congr 1; funext n
        rw [show (n : ℂ_[p]) ^ k = ((n : ℂ_[p]) - 1 / 2 + 1 / 2) ^ k by ring, add_pow, Finset.sum_mul]
        exact Finset.sum_congr rfl fun i _ => by ring
    _ = ∑ i ∈ Finset.range (k + 1), ∑' n : ℤ, ((n : ℂ_[p]) - 1 / 2) ^ i *
          ((-1) ^ n * q ^ (n * (n - 1) / 2).toNat) * ((1 / 2) ^ (k - i) * (k.choose i : ℂ_[p])) :=
        Summable.tsum_finsetSum fun i _ => (summable_thetaMoment_terms q hq i).mul_right _
    _ = _ := Finset.sum_congr rfl fun i _ => by rw [tsum_mul_right, ssk]

end DeRhamReciprocity.TateCurveTheta.ThetaMomentSeries
end
end
section

open scoped Classical
open PowerSeries
noncomputable section
namespace DeRhamReciprocity.TateCurveTheta.ThetaTaylorSeries
variable {p : ℕ} [Fact p.Prime]

def expHalfSeries (p : ℕ) [Fact p.Prime] : PowerSeries ℂ_[p] := PowerSeries.mk fun k => (1 / 2 : ℂ_[p]) ^ k / (k.factorial : ℂ_[p])

def thetaMomentExpGeneratingSeries (q : ℂ_[p]) : PowerSeries ℂ_[p] := PowerSeries.mk fun k => ssk k q / (k.factorial : ℂ_[p])

theorem fact_ne (k : ℕ) : (k.factorial : ℂ_[p]) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero k)

theorem derivative_expHalfSeries : CompatibilityTheory.PowerSeries.derivative ℂ_[p] (expHalfSeries p) = C (1 / 2) * expHalfSeries p := by
  ext k
  rw [coeff_derivative, coeff_C_mul, expHalfSeries, coeff_mk, coeff_mk, Nat.factorial_succ]
  have := fact_ne (p := p) k
  push_cast
  field_simp
  ring

theorem tay_theta (q : ℂ_[p]) (hq : ‖q‖ < 1) : tay (fun k => thetaLogDerivIterate k q) = expHalfSeries p * thetaMomentExpGeneratingSeries q := by
  ext k
  rw [tay, coeff_mk, mul_comm, coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
    DeRhamReciprocity.TateCurveTheta.ThetaMomentSeries.thk_one_eq_sum_ssk q hq, div_eq_mul_inv, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i hi => ?_
  have hik : i ≤ k := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
  rw [Nat.cast_choose ℂ_[p] hik, thetaMomentExpGeneratingSeries, expHalfSeries, coeff_mk, coeff_mk]
  have h1 := fact_ne (p := p) k
  have h2 := fact_ne (p := p) i
  have h3 := fact_ne (p := p) (k - i)
  field_simp

theorem thetaMomentExpGeneratingSeries_split (q : ℂ_[p]) (hs : ssk 1 q ≠ 0) : ∃ R, thetaMomentExpGeneratingSeries q = C (ssk 1 q) *
    (X + C (thetaThirdCoefficientRatio q) * X ^ 3 + C (thetaFifthCoefficientRatio q) * X ^ 5 + C (gam q) * X ^ 7 + X ^ 9 * R) := by
  have e0 : ssk 0 q = 0 := DeRhamReciprocity.TateCurveTheta.ThetaMomentSeries.thetaMoment_even_eq_zero q 0
  have e2 : ssk 2 q = 0 := DeRhamReciprocity.TateCurveTheta.ThetaMomentSeries.thetaMoment_even_eq_zero q 1
  have e4 : ssk 4 q = 0 := DeRhamReciprocity.TateCurveTheta.ThetaMomentSeries.thetaMoment_even_eq_zero q 2
  have e6 : ssk 6 q = 0 := DeRhamReciprocity.TateCurveTheta.ThetaMomentSeries.thetaMoment_even_eq_zero q 3
  have e8 : ssk 8 q = 0 := DeRhamReciprocity.TateCurveTheta.ThetaMomentSeries.thetaMoment_even_eq_zero q 4
  have hd : (X : PowerSeries ℂ_[p]) ^ 9 ∣ thetaMomentExpGeneratingSeries q - C (ssk 1 q) *
      (X + C (thetaThirdCoefficientRatio q) * X ^ 3 + C (thetaFifthCoefficientRatio q) * X ^ 5 + C (gam q) * X ^ 7) := by
    rw [X_pow_dvd_iff]
    intro m hm
    interval_cases m <;> simp [thetaMomentExpGeneratingSeries, coeff_X, e0, e2, e4, e6, e8, Nat.factorial, thetaThirdCoefficientRatio, thetaFifthCoefficientRatio, gam] <;>
      field_simp <;> ring
  obtain ⟨R0, hR0⟩ := hd
  refine ⟨C (ssk 1 q)⁻¹ * R0, ?_⟩
  have hinv : C (ssk 1 q) * C (ssk 1 q)⁻¹ = 1 := by rw [← map_mul, mul_inv_cancel₀ hs, map_one]
  linear_combination hR0 - X ^ 9 * R0 * hinv

end DeRhamReciprocity.TateCurveTheta.ThetaTaylorSeries
end
end
section

namespace DeRhamReciprocity.TateCurveTheta.WeierstrassFormalIdentity

theorem odd_polynomial_identity_of_pow_seven_eq_zero {S : Type*} [CommRing S] (x a b c y : S) (hx : x ^ 7 = 0) (hy : 4 * y = 1) :
    y * ((x + a * x ^ 3 + b * x ^ 5 + c * x ^ 7) ^ 2 * (6 * a + 60 * b * x ^ 2 + 210 * c * x ^ 4) - 3 * (x + a * x ^ 3 + b * x ^ 5 + c * x ^ 7) * (1 + 3 * a * x ^ 2 + 5 * b * x ^ 4 + 7 * c * x ^ 6) * (6 * a * x + 20 * b * x ^ 3 + 42 * c * x ^ 5) + 2 * (1 + 3 * a * x ^ 2 + 5 * b * x ^ 4 + 7 * c * x ^ 6) ^ 3) ^ 2 - ((1 + 3 * a * x ^ 2 + 5 * b * x ^ 4 + 7 * c * x ^ 6) ^ 2 - (x + a * x ^ 3 + b * x ^ 5 + c * x ^ 7) * (6 * a * x + 20 * b * x ^ 3 + 42 * c * x ^ 5) + 2 * a * (x + a * x ^ 3 + b * x ^ 5 + c * x ^ 7) ^ 2) ^ 3 + (-60 * b + 30 * a ^ 2) * ((1 + 3 * a * x ^ 2 + 5 * b * x ^ 4 + 7 * c * x ^ 6) ^ 2 - (x + a * x ^ 3 + b * x ^ 5 + c * x ^ 7) * (6 * a * x + 20 * b * x ^ 3 + 42 * c * x ^ 5) + 2 * a * (x + a * x ^ 3 + b * x ^ 5 + c * x ^ 7) ^ 2) * (x + a * x ^ 3 + b * x ^ 5 + c * x ^ 7) ^ 4 + (-210 * c + 210 * a * b - 70 * a ^ 3) * (x + a * x ^ 3 + b * x ^ 5 + c * x ^ 7) ^ 6 = 0 := by
  linear_combination (y * (-72*a^9*x^11 - 432*a^8*b*x^13 - 432*a^8*c*x^15 - 216*a^8*x^9 - 1080*a^7*b^2*x^15 - 2160*a^7*b*c*x^17 - 648*a^7*b*x^11 - 1080*a^7*c^2*x^19 - 1728*a^7*c*x^13 - 432*a^7*x^7 - 1440*a^6*b^3*x^17 - 4320*a^6*b^2*c*x^19 + 648*a^6*b^2*x^13 - 4320*a^6*b*c^2*x^21 - 3888*a^6*b*c*x^15 - 864*a^6*b*x^9 - 1440*a^6*c^3*x^23 - 4248*a^6*c^2*x^17 - 5880*a^6*c*x^11 - 576*a^6*x^5 - 1080*a^5*b^4*x^19 - 4320*a^5*b^3*c*x^21 + 5112*a^5*b^3*x^15 - 6480*a^5*b^2*c^2*x^23 + 5040*a^5*b^2*c*x^17 + 2616*a^5*b^2*x^11 - 4320*a^5*b*c^3*x^25 - 4104*a^5*b*c^2*x^19 - 13680*a^5*b*c*x^13 - 432*a^5*b*x^7 - 1080*a^5*c^4*x^27 - 4032*a^5*c^3*x^21 - 20520*a^5*c^2*x^15 - 10656*a^5*c*x^9 - 360*a^5*x^3 - 432*a^4*b^5*x^21 - 2160*a^4*b^4*c*x^23 + 8568*a^4*b^4*x^17 - 4320*a^4*b^3*c^2*x^25 + 23328*a^4*b^3*c*x^19 + 8496*a^4*b^3*x^13 - 4320*a^4*b^2*c^3*x^27 + 20304*a^4*b^2*c^2*x^21 + 1224*a^4*b^2*c*x^15 + 6624*a^4*b^2*x^9 - 2160*a^4*b*c^4*x^29 + 4896*a^4*b*c^3*x^23 - 38304*a^4*b*c^2*x^17 - 19800*a^4*b*c*x^11 + 1296*a^4*b*x^5 - 432*a^4*c^5*x^31 - 648*a^4*c^4*x^25 - 28152*a^4*c^3*x^19 - 57384*a^4*c^2*x^13 - 14976*a^4*c*x^7 - 72*a^4*x - 72*a^3*b^6*x^23 - 432*a^3*b^5*c*x^25 + 6696*a^3*b^5*x^19 - 1080*a^3*b^4*c^2*x^27 + 26784*a^3*b^4*c*x^21 + 6048*a^3*b^4*x^15 - 1440*a^3*b^3*c^3*x^29 + 41328*a^3*b^3*c^2*x^23 + 14016*a^3*b^3*c*x^17 + 15488*a^3*b^3*x^11 - 1080*a^3*b^2*c^4*x^31 + 30240*a^3*b^2*c^3*x^25 - 18432*a^3*b^2*c^2*x^19 + 24192*a^3*b^2*c*x^13 + 12456*a^3*b^2*x^7 - 432*a^3*b*c^5*x^33 + 10152*a^3*b*c^4*x^27 - 46656*a^3*b*c^3*x^21 - 83808*a^3*b*c^2*x^15 - 33552*a^3*b*c*x^9 + 1368*a^3*b*x^3 - 72*a^3*c^6*x^35 + 1152*a^3*c^5*x^29 - 20640*a^3*c^4*x^23 - 77184*a^3*c^3*x^17 - 114840*a^3*c^2*x^11 - 17184*a^3*c*x^5 + 2520*a^2*b^6*x^21 + 12816*a^2*b^5*c*x^23 - 2400*a^2*b^5*x^17 + 26568*a^2*b^4*c^2*x^25 - 9288*a^2*b^4*c*x^19 + 8688*a^2*b^4*x^13 + 28512*a^2*b^3*c^3*x^27 - 34080*a^2*b^3*c^2*x^21 + 49584*a^2*b^3*c*x^15 + 27264*a^2*b^3*x^9 + 16488*a^2*b^2*c^4*x^29 - 62064*a^2*b^2*c^3*x^23 + 1680*a^2*b^2*c^2*x^17 + 39360*a^2*b^2*c*x^11 + 10104*a^2*b^2*x^5 + 4752*a^2*b*c^5*x^31 - 47808*a^2*b*c^4*x^25 - 77904*a^2*b*c^3*x^19 - 138240*a^2*b*c^2*x^13 - 42624*a^2*b*c*x^7 + 288*a^2*b*x + 504*a^2*c^6*x^33 - 12936*a^2*c^5*x^27 - 40464*a^2*c^4*x^21 - 122976*a^2*c^3*x^15 - 115320*a^2*c^2*x^9 - 10296*a^2*c*x^3 + 360*a*b^7*x^23 + 2160*a*b^6*c*x^25 - 4200*a*b^6*x^19 + 5400*a*b^5*c^2*x^27 - 21840*a*b^5*c*x^21 - 3120*a*b^5*x^15 + 7200*a*b^4*c^3*x^29 - 55416*a*b^4*c^2*x^23 + 2880*a*b^4*c*x^17 + 19440*a*b^4*x^11 + 5400*a*b^3*c^4*x^31 - 83040*a*b^3*c^3*x^25 - 9216*a*b^3*c^2*x^19 + 82464*a*b^3*c*x^13 + 21960*a*b^3*x^7 + 2160*a*b^2*c^5*x^33 - 72408*a*b^2*c^4*x^27 - 53568*a*b^2*c^3*x^21 + 37152*a*b^2*c^2*x^15 + 33072*a*b^2*c*x^9 + 3960*a*b^2*x^3 + 360*a*b*c^6*x^35 - 33360*a*b*c^5*x^29 - 55152*a*b*c^4*x^23 - 56736*a*b*c^3*x^17 - 70296*a*b*c^2*x^11 - 16848*a*b*c*x^5 - 6216*a*c^6*x^31 - 16800*a*c^5*x^25 - 33264*a*c^4*x^19 - 61152*a*c^3*x^13 - 40488*a*c^2*x^7 - 2016*a*c*x - 1200*b^7*x^21 - 7560*b^6*c*x^23 - 2800*b^6*x^17 - 21600*b^5*c^2*x^25 - 12600*b^5*c*x^19 + 3360*b^5*x^13 - 35640*b^4*c^3*x^27 - 32760*b^4*c^2*x^21 + 23280*b^4*c*x^15 + 11040*b^4*x^9 - 35760*b^3*c^4*x^29 - 55888*b^3*c^3*x^23 + 34560*b^3*c^2*x^17 + 46800*b^3*c*x^11 + 6800*b^3*x^5 - 21240*b^2*c^5*x^31 - 56112*b^2*c^4*x^25 + 10368*b^2*c^3*x^19 + 54288*b^2*c^2*x^13 + 18840*b^2*c*x^7 + 720*b^2*x - 6720*b*c^6*x^33 - 29400*b*c^5*x^27 - 8640*b*c^4*x^21 + 26256*b*c^3*x^15 + 12576*b*c^2*x^9 + 360*b*c*x^3 - 840*c^7*x^35 - 6216*c^6*x^29 - 4368*c^5*x^23 + 6720*c^4*x^17 + 5880*c^3*x^11 + 168*c^2*x^5)) * hx + (((1 + 3 * a * x ^ 2 + 5 * b * x ^ 4 + 7 * c * x ^ 6) ^ 2 - (x + a * x ^ 3 + b * x ^ 5 + c * x ^ 7) * (6 * a * x + 20 * b * x ^ 3 + 42 * c * x ^ 5) + 2 * a * (x + a * x ^ 3 + b * x ^ 5 + c * x ^ 7) ^ 2) ^ 3 - (-60 * b + 30 * a ^ 2) * ((1 + 3 * a * x ^ 2 + 5 * b * x ^ 4 + 7 * c * x ^ 6) ^ 2 - (x + a * x ^ 3 + b * x ^ 5 + c * x ^ 7) * (6 * a * x + 20 * b * x ^ 3 + 42 * c * x ^ 5) + 2 * a * (x + a * x ^ 3 + b * x ^ 5 + c * x ^ 7) ^ 2) * (x + a * x ^ 3 + b * x ^ 5 + c * x ^ 7) ^ 4 - (-210 * c + 210 * a * b - 70 * a ^ 3) * (x + a * x ^ 3 + b * x ^ 5 + c * x ^ 7) ^ 6) * hy

theorem gen {S : Type*} [CommRing S] (x a b c y g k v v1 v2 v3 : S) (hx : x ^ 7 = 0) (hy : 4 * y = 1)
    (hg : g = (-60 * b + 30 * a ^ 2)) (hk : k = (-210 * c + 210 * a * b - 70 * a ^ 3)) (hv : v = (x + a * x ^ 3 + b * x ^ 5 + c * x ^ 7)) (hv1 : v1 = (1 + 3 * a * x ^ 2 + 5 * b * x ^ 4 + 7 * c * x ^ 6)) (hv2 : v2 = (6 * a * x + 20 * b * x ^ 3 + 42 * c * x ^ 5))
    (hv3 : x ^ 2 * v3 = x ^ 2 * (6 * a + 60 * b * x ^ 2 + 210 * c * x ^ 4)) :
    y * (v ^ 2 * v3 - 3 * v * v1 * v2 + 2 * v1 ^ 3) ^ 2 - (v1 ^ 2 - v * v2 + 2 * a * v ^ 2) ^ 3 + g * (v1 ^ 2 - v * v2 + 2 * a * v ^ 2) * v ^ 4 + k * v ^ 6 = 0 := by
  subst hg hk hv hv1 hv2
  linear_combination odd_polynomial_identity_of_pow_seven_eq_zero x a b c y hx hy + y * (((x + a * x ^ 3 + b * x ^ 5 + c * x ^ 7) ^ 2 * v3 - 3 * (x + a * x ^ 3 + b * x ^ 5 + c * x ^ 7) * (1 + 3 * a * x ^ 2 + 5 * b * x ^ 4 + 7 * c * x ^ 6) * (6 * a * x + 20 * b * x ^ 3 + 42 * c * x ^ 5) + 2 * (1 + 3 * a * x ^ 2 + 5 * b * x ^ 4 + 7 * c * x ^ 6) ^ 3) + ((x + a * x ^ 3 + b * x ^ 5 + c * x ^ 7) ^ 2 * (6 * a + 60 * b * x ^ 2 + 210 * c * x ^ 4) - 3 * (x + a * x ^ 3 + b * x ^ 5 + c * x ^ 7) * (1 + 3 * a * x ^ 2 + 5 * b * x ^ 4 + 7 * c * x ^ 6) * (6 * a * x + 20 * b * x ^ 3 + 42 * c * x ^ 5) + 2 * (1 + 3 * a * x ^ 2 + 5 * b * x ^ 4 + 7 * c * x ^ 6) ^ 3)) * (1 + a * x ^ 2 + b * x ^ 4 + c * x ^ 6) ^ 2 * hv3

end DeRhamReciprocity.TateCurveTheta.WeierstrassFormalIdentity
end
section

open PowerSeries
namespace DeRhamReciprocity.TateCurveTheta.TruncatedSeriesIdentity
variable {K : Type*} [CommRing K]

theorem derivative_ofNat_eq_zero (n : ℕ) [n.AtLeastTwo] : CompatibilityTheory.PowerSeries.derivative K (ofNat(n) : K⟦X⟧) = 0 := by
  rw [← map_ofNat C n]; exact derivative_C

theorem dv1 (a b c : K) (V R : K⟦X⟧) (hV : V = X + C a * X ^ 3 + C b * X ^ 5 + C c * X ^ 7 + X ^ 9 * R) :
    CompatibilityTheory.PowerSeries.derivative K V = 1 + 3 * C a * X ^ 2 + 5 * C b * X ^ 4 + 7 * C c * X ^ 6
      + X ^ 7 * (X * (9 * R + X * CompatibilityTheory.PowerSeries.derivative K R)) := by
  subst hV
  simp [Derivation.leibniz, Derivation.leibniz_pow, smul_eq_mul]
  ring

theorem dv2 (a b c : K) (V R : K⟦X⟧) (hV : V = X + C a * X ^ 3 + C b * X ^ 5 + C c * X ^ 7 + X ^ 9 * R) :
    CompatibilityTheory.PowerSeries.derivative K (CompatibilityTheory.PowerSeries.derivative K V) = 6 * C a * X + 20 * C b * X ^ 3 + 42 * C c * X ^ 5
      + X ^ 7 * (72 * R + 18 * X * CompatibilityTheory.PowerSeries.derivative K R + X ^ 2 * CompatibilityTheory.PowerSeries.derivative K (CompatibilityTheory.PowerSeries.derivative K R)) := by
  rw [dv1 a b c V R hV]
  simp [Derivation.leibniz, Derivation.leibniz_pow, smul_eq_mul, derivative_ofNat_eq_zero]
  ring

theorem dv3 (a b c : K) (V R : K⟦X⟧) (hV : V = X + C a * X ^ 3 + C b * X ^ 5 + C c * X ^ 7 + X ^ 9 * R) :
    X ^ 2 * CompatibilityTheory.PowerSeries.derivative K (CompatibilityTheory.PowerSeries.derivative K (CompatibilityTheory.PowerSeries.derivative K V)) = X ^ 2 * (6 * C a + 60 * C b * X ^ 2 + 210 * C c * X ^ 4)
      + X ^ 7 * (X * (504 * R + 216 * X * CompatibilityTheory.PowerSeries.derivative K R + 27 * X ^ 2 * CompatibilityTheory.PowerSeries.derivative K (CompatibilityTheory.PowerSeries.derivative K R) + X ^ 3 * CompatibilityTheory.PowerSeries.derivative K (CompatibilityTheory.PowerSeries.derivative K (CompatibilityTheory.PowerSeries.derivative K R)))) := by
  rw [dv2 a b c V R hV]
  simp [Derivation.leibniz, Derivation.leibniz_pow, smul_eq_mul, derivative_ofNat_eq_zero]
  ring

theorem trunc7 (a b c y : K) (V R : K⟦X⟧) (hy : 4 * y = 1) (hV : V = X + C a * X ^ 3 + C b * X ^ 5 + C c * X ^ 7 + X ^ 9 * R) :
    X ^ 7 ∣ C y * (V ^ 2 * CompatibilityTheory.PowerSeries.derivative K (CompatibilityTheory.PowerSeries.derivative K (CompatibilityTheory.PowerSeries.derivative K V)) - 3 * V * CompatibilityTheory.PowerSeries.derivative K V * CompatibilityTheory.PowerSeries.derivative K (CompatibilityTheory.PowerSeries.derivative K V) + 2 * CompatibilityTheory.PowerSeries.derivative K V ^ 3) ^ 2 - (CompatibilityTheory.PowerSeries.derivative K V ^ 2 - V * CompatibilityTheory.PowerSeries.derivative K (CompatibilityTheory.PowerSeries.derivative K V) + 2 * C a * V ^ 2) ^ 3 + C (-60 * b + 30 * a ^ 2) * (CompatibilityTheory.PowerSeries.derivative K V ^ 2 - V * CompatibilityTheory.PowerSeries.derivative K (CompatibilityTheory.PowerSeries.derivative K V) + 2 * C a * V ^ 2) * V ^ 4 + C (-210 * c + 210 * a * b - 70 * a ^ 3) * V ^ 6 := by
  have h1 := dv1 a b c V R hV
  have h2 := dv2 a b c V R hV
  have h3 := dv3 a b c V R hV
  rw [← Ideal.mem_span_singleton, ← Ideal.Quotient.eq_zero_iff_mem]
  set mk := Ideal.Quotient.mk (Ideal.span {(X : K⟦X⟧) ^ 7})
  have hz : ∀ Z : K⟦X⟧, mk (X ^ 7 * Z) = 0 := fun Z => by
    rw [Ideal.Quotient.eq_zero_iff_mem]
    exact Ideal.mul_mem_right _ _ (Ideal.mem_span_singleton_self _)
  have hx : mk X ^ 7 = 0 := by simpa using hz 1
  have hV' : V = X + C a * X ^ 3 + C b * X ^ 5 + C c * X ^ 7 + X ^ 7 * (X ^ 2 * R) := by
    rw [hV]; ring
  have e0 := congrArg mk hV'
  have e1 := congrArg mk h1
  have e2 := congrArg mk h2
  have e3 := congrArg mk h3
  simp only [map_add, hz, add_zero] at e0 e1 e2 e3
  simp only [map_add, map_sub, map_neg, map_mul, map_pow, map_ofNat, map_one] at e0 e1 e2 e3 ⊢
  have hy' : 4 * mk (C y) = 1 := by
    have : (4 : K⟦X⟧) * C y = 1 := by rw [← map_ofNat C 4, ← map_mul, hy, map_one]
    rw [← map_ofNat mk 4, ← map_mul, this, map_one]
  exact DeRhamReciprocity.TateCurveTheta.WeierstrassFormalIdentity.gen _ _ _ _ _ _ _ _ _ _ _ hx hy' (by ring) (by ring) e0 e1 e2 e3

theorem keyT (h s a b c y : K) (T E V R : K⟦X⟧) (hy : 4 * y = 1) (hE : CompatibilityTheory.PowerSeries.derivative K E = C h * E)
    (hT : T = E * (C s * V)) (hV : V = X + C a * X ^ 3 + C b * X ^ 5 + C c * X ^ 7 + X ^ 9 * R) :
    X ^ 7 ∣ C y * (T ^ 2 * CompatibilityTheory.PowerSeries.derivative K (CompatibilityTheory.PowerSeries.derivative K (CompatibilityTheory.PowerSeries.derivative K T)) - 3 * T * CompatibilityTheory.PowerSeries.derivative K T * CompatibilityTheory.PowerSeries.derivative K (CompatibilityTheory.PowerSeries.derivative K T) + 2 * CompatibilityTheory.PowerSeries.derivative K T ^ 3) ^ 2 - (CompatibilityTheory.PowerSeries.derivative K T ^ 2 - T * CompatibilityTheory.PowerSeries.derivative K (CompatibilityTheory.PowerSeries.derivative K T) + 2 * C a * T ^ 2) ^ 3 + C (-60 * b + 30 * a ^ 2) * (CompatibilityTheory.PowerSeries.derivative K T ^ 2 - T * CompatibilityTheory.PowerSeries.derivative K (CompatibilityTheory.PowerSeries.derivative K T) + 2 * C a * T ^ 2) * T ^ 4 + C (-210 * c + 210 * a * b - 70 * a ^ 3) * T ^ 6 := by
  have e1 : CompatibilityTheory.PowerSeries.derivative K T = E * (C s * (C h * V + CompatibilityTheory.PowerSeries.derivative K V)) := by
    rw [hT]; simp [Derivation.leibniz, smul_eq_mul, hE]; ring
  have e2 : CompatibilityTheory.PowerSeries.derivative K (CompatibilityTheory.PowerSeries.derivative K T) = E * (C s * (C h ^ 2 * V + 2 * C h * CompatibilityTheory.PowerSeries.derivative K V + CompatibilityTheory.PowerSeries.derivative K (CompatibilityTheory.PowerSeries.derivative K V))) := by
    rw [e1]; simp [Derivation.leibniz, smul_eq_mul, hE]; ring
  have e3 : CompatibilityTheory.PowerSeries.derivative K (CompatibilityTheory.PowerSeries.derivative K (CompatibilityTheory.PowerSeries.derivative K T)) = E * (C s * (C h ^ 3 * V + 3 * C h ^ 2 * CompatibilityTheory.PowerSeries.derivative K V + 3 * C h * CompatibilityTheory.PowerSeries.derivative K (CompatibilityTheory.PowerSeries.derivative K V) + CompatibilityTheory.PowerSeries.derivative K (CompatibilityTheory.PowerSeries.derivative K (CompatibilityTheory.PowerSeries.derivative K V)))) := by
    rw [e2]; simp [Derivation.leibniz, smul_eq_mul, hE, derivative_ofNat_eq_zero]; ring
  obtain ⟨Z, hZ⟩ := trunc7 a b c y V R hy hV
  refine ⟨E ^ 6 * C s ^ 6 * Z, ?_⟩
  rw [e3, e2, e1, hT]
  linear_combination (E ^ 6 * C s ^ 6) * hZ

end DeRhamReciprocity.TateCurveTheta.TruncatedSeriesIdentity
end
section

open scoped Classical
open PowerSeries
noncomputable section
namespace DeRhamReciprocity.TateCurveTheta.WeierstrassEquation
variable {p : ℕ} [Fact p.Prime]
open DeRhamReciprocity.TateCurveTheta.TaylorRepresentation DeRhamReciprocity.TateCurveTheta.ThetaSpaceVanishing

theorem rep_smul (hL : LaurentSeriesProperties p) {f : ℂ_[p]ˣ → ℂ_[p]} {S : PowerSeries ℂ_[p]} (hf : Rep f S) (c : ℂ_[p]) :
    Rep (fun u => c * f u) (C c * S) :=
  rep_congr (rep_lin hL hf hf (c - 1)) (funext fun u => by ring) (by rw [map_sub, map_one]; ring)

theorem theta_weierstrass_equation (hL : LaurentSeriesProperties p) (hT : ThetaFunctionProperties p) (hD : Div p) (q : ℂ_[p]ˣ) (hq : ‖(q : ℂ_[p])‖ < 1)
    (u : ℂ_[p]ˣ) : tateYNumerator (q : ℂ_[p]) u ^ 2 = tateXNumerator (q : ℂ_[p]) u ^ 3 -
      tateG2 (q : ℂ_[p]) / 4 * tateXNumerator (q : ℂ_[p]) u * thetaLogDerivIterate 0 (q : ℂ_[p]) u ^ 4 -
      tateG3 (q : ℂ_[p]) / 4 * thetaLogDerivIterate 0 (q : ℂ_[p]) u ^ 6 := by
  have hJ := (hT q hq).1
  set Q : ℂ_[p] := (q : ℂ_[p]) with hQ
  set T := tay fun k => thetaLogDerivIterate k Q with hTdef
  have r0 : Rep (thetaLogDerivIterate 0 Q) T := rep_jet hL _ hJ 0
  have r1 : Rep (thetaLogDerivIterate 1 Q) (CompatibilityTheory.PowerSeries.derivative ℂ_[p] T) := rep_jet hL _ hJ 1
  have r2 : Rep (thetaLogDerivIterate 2 Q) (CompatibilityTheory.PowerSeries.derivative ℂ_[p] (CompatibilityTheory.PowerSeries.derivative ℂ_[p] T)) := rep_jet hL _ hJ 2
  have r3 : Rep (thetaLogDerivIterate 3 Q) (CompatibilityTheory.PowerSeries.derivative ℂ_[p] (CompatibilityTheory.PowerSeries.derivative ℂ_[p] (CompatibilityTheory.PowerSeries.derivative ℂ_[p] T))) :=
    rep_jet hL _ hJ 3
  have rx := rep_congr (rep_lin hL (rep_lin hL (rep_mul hL r1 r1) (rep_mul hL r0 r2) (-1))
    (rep_mul hL r0 r0) (2 * thetaThirdCoefficientRatio Q)) (show _ = tateXNumerator Q from funext fun u => by simp only [tateXNumerator]; ring) rfl
  have rA := rep_mul hL (rep_mul hL r0 r0) r3
  have ry := rep_congr (rep_smul hL (rep_lin hL (rep_lin hL rA (rep_mul hL (rep_mul hL r0 r1) r2) (-3))
    (rep_mul hL (rep_mul hL r1 r1) r1) 2) (-1 / 2))
    (show _ = tateYNumerator Q from funext fun u => by simp only [tateYNumerator]; ring) rfl
  have r02 := rep_mul hL r0 r0
  have r04 := rep_mul hL r02 r02
  have rG := rep_lin hL (rep_lin hL (rep_lin hL (rep_mul hL ry ry) (rep_mul hL (rep_mul hL rx rx) rx) (-1))
    (rep_mul hL rx r04) (tateG2 Q / 4)) (rep_mul hL r04 r02) (tateG3 Q / 4)
  have ix : InV q 2 1 (tateXNumerator Q) := (hT q hq).2.2.2.2.2.1
  have iy : InV q 3 (-1) (tateYNumerator Q) := (hT q hq).2.2.2.2.2.2.1
  have it := inv_theta hT q hq
  have i02 := thetaSpace_mul hL it it
  have i04 := thetaSpace_mul hL i02 i02
  have iG := inv_lin (inv_lin (inv_lin (inv_congr (thetaSpace_mul hL iy iy) (by norm_num : (3 : ℕ) + 3 = 6) (by norm_num : (-1 : ℂ_[p]) * -1 = 1))
    (inv_congr (thetaSpace_mul hL (thetaSpace_mul hL ix ix) ix) (by norm_num : (2 : ℕ) + 2 + 2 = 6) (by norm_num : (1 : ℂ_[p]) * 1 * 1 = 1)) (-1))
    (inv_congr (thetaSpace_mul hL ix i04) (by norm_num : (2 : ℕ) + (1 + 1 + (1 + 1)) = 6) (by norm_num : (1 : ℂ_[p]) * ((-1) * -1 * ((-1) * -1)) = 1))
    (tateG2 Q / 4))
    (inv_congr (thetaSpace_mul hL i04 i02) (by norm_num : (1 : ℕ) + 1 + (1 + 1) + (1 + 1) = 6) (by norm_num : (-1 : ℂ_[p]) * -1 * ((-1) * -1) * ((-1) * -1) = 1))
    (tateG3 Q / 4)
  have hs : ssk 1 Q ≠ 0 := (hT q hq).2.2.2.2.1
  obtain ⟨R, hR⟩ := DeRhamReciprocity.TateCurveTheta.ThetaTaylorSeries.thetaMomentExpGeneratingSeries_split Q hs
  have hTT : T = DeRhamReciprocity.TateCurveTheta.ThetaTaylorSeries.expHalfSeries p * (C (ssk 1 Q) *
      (X + C (thetaThirdCoefficientRatio Q) * X ^ 3 + C (thetaFifthCoefficientRatio Q) * X ^ 5 + C (gam Q) * X ^ 7 + X ^ 9 * R)) := by
    rw [← hR, hTdef, DeRhamReciprocity.TateCurveTheta.ThetaTaylorSeries.tay_theta Q hq]
  have hk := DeRhamReciprocity.TateCurveTheta.TruncatedSeriesIdentity.keyT (1 / 2) (ssk 1 Q) (thetaThirdCoefficientRatio Q) (thetaFifthCoefficientRatio Q) (gam Q) (1 / 4) T (DeRhamReciprocity.TateCurveTheta.ThetaTaylorSeries.expHalfSeries p)
    _ R (by norm_num) DeRhamReciprocity.TateCurveTheta.ThetaTaylorSeries.derivative_expHalfSeries hTT rfl
  have h0 := congrFun (vanish hL hT hD q hq 6 1 _ _ one_ne_zero iG rG (by
    convert hk using 1
    have c1 : C (-1 : ℂ_[p]) = -1 := by rw [map_neg, map_one]
    have c2 : C (-1 / 2 : ℂ_[p]) = -C (1 / 2) := by rw [← map_neg]; norm_num
    have c3 : C (-3 : ℂ_[p]) = -3 := by rw [map_neg, map_ofNat]
    have c6 : C (2 : ℂ_[p]) = 2 := map_ofNat C 2
    have c4 : C (1 / 4 : ℂ_[p]) = C (1 / 2) ^ 2 := by rw [← map_pow]; norm_num
    have c5 : C (2 * thetaThirdCoefficientRatio Q) = 2 * C (thetaThirdCoefficientRatio Q) := by rw [map_mul, map_ofNat]
    have g2 : tateG2 Q / 4 = -60 * thetaFifthCoefficientRatio Q + 30 * thetaThirdCoefficientRatio Q ^ 2 := by simp only [tateG2]; ring
    have g3 : tateG3 Q / 4 = -210 * gam Q + 210 * thetaThirdCoefficientRatio Q * thetaFifthCoefficientRatio Q - 70 * thetaThirdCoefficientRatio Q ^ 3 := by simp only [tateG3]; ring
    rw [c1, c2, c3, c6, c4, c5, g2, g3]
    ring)) u
  simp only [Pi.zero_apply] at h0
  linear_combination h0

end DeRhamReciprocity.TateCurveTheta.WeierstrassEquation
end
end
section

namespace DeRhamReciprocity.TateCurveTheta

theorem differentialEquation_holds (p : ℕ) [Fact p.Prime] (hL : LaurentSeriesProperties p) (hT : ThetaFunctionProperties p) (hD : Div p) : Ode p :=
  fun q hq u => DeRhamReciprocity.TateCurveTheta.WeierstrassEquation.theta_weierstrass_equation hL hT hD q hq u

theorem differentialEquation_of_laurent_theta_div (p : ℕ) [Fact p.Prime] (hL : LaurentSeriesProperties p) (hT : ThetaFunctionProperties p) (hD : Div p) : Ode p :=
  differentialEquation_holds p hL hT hD

end DeRhamReciprocity.TateCurveTheta

end
section

noncomputable section
namespace DeRhamReciprocity.TateCurveTheta.ThetaMomentBound
namespace ThetaTermExponent
variable {p : ℕ} [Fact p.Prime]

def triangularExponent (n : ℤ) : ℕ := (n * (n - 1) / 2).toNat

theorem eq_neg_one_or_two_of_exq_eq_one (n : ℤ) (h : triangularExponent n = 1) : n = -1 ∨ n = 2 := by
  unfold triangularExponent at h
  generalize hm : n * (n - 1) = m at h
  have h1 : 2 ≤ m := by omega
  have h2 : m ≤ 3 := by omega
  subst hm
  have : n ≤ 2 := by nlinarith
  have : -1 ≤ n := by nlinarith
  interval_cases n <;> simp_all

theorem eq_zero_or_one_of_exponent_eq_zero (n : ℤ) (h : triangularExponent n = 0) : n = 0 ∨ n = 1 := by
  unfold triangularExponent at h
  generalize hm : n * (n - 1) = m at h
  have h2 : m ≤ 1 := by omega
  subst hm
  have : n ≤ 1 := by nlinarith
  have : 0 ≤ n := by nlinarith
  interval_cases n <;> simp_all

theorem pow_sub_bd (x y : ℂ_[p]) (e : ℕ) : ‖x ^ e - y ^ e‖ ≤ max ‖x‖ ‖y‖ ^ (e - 1) * ‖x - y‖ := by
  rcases e with _ | m
  · simp
  rw [← geom_sum₂_mul x y (m + 1), norm_mul]
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
  simp only [Nat.add_sub_cancel]
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (pow_nonneg (le_max_of_le_left (norm_nonneg _)) _) ?_
  intro i hi
  have hi' : i ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  rw [norm_mul, norm_pow, norm_pow]
  calc ‖x‖ ^ i * ‖y‖ ^ (m - i) ≤ max ‖x‖ ‖y‖ ^ i * max ‖x‖ ‖y‖ ^ (m - i) :=
        mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) (le_max_left _ _) i)
          (pow_le_pow_left₀ (norm_nonneg _) (le_max_right _ _) _) (pow_nonneg (norm_nonneg _) _)
          (pow_nonneg (le_max_of_le_left (norm_nonneg _)) _)
    _ = max ‖x‖ ‖y‖ ^ m := by rw [← pow_add, Nat.add_sub_cancel' hi']

theorem norm_sgn (n : ℤ) : ‖((-1 : ℂ_[p]) ^ n)‖ = 1 := by
  rw [norm_zpow, norm_neg, norm_one, one_zpow]

theorem sub_half_values : ((-1 : ℂ_[p]) - 1 / 2) = -3 / 2 ∧ ((2 : ℂ_[p]) - 1 / 2) = 3 / 2 := by
  constructor <;> ring

end ThetaTermExponent
end DeRhamReciprocity.TateCurveTheta.ThetaMomentBound
end
end
section

noncomputable section
namespace DeRhamReciprocity.TateCurveTheta.ThetaMomentBound
namespace ThetaMomentTerms
open ThetaTermExponent
variable {p : ℕ} [Fact p.Prime]

def trm (k : ℕ) (q : ℂ_[p]) (n : ℤ) : ℂ_[p] := ((n : ℂ_[p]) - 1 / 2) ^ k * ((-1) ^ n * q ^ triangularExponent n)

theorem thetaMoment_eq (k : ℕ) (q : ℂ_[p]) : ssk k q = ∑' n, trm k q n := rfl

theorem summable_trm_of_norm_lt_one (k : ℕ) (q : ℂ_[p]) (hq : ‖q‖ < 1) : Summable (trm k q) :=
  DeRhamReciprocity.TateCurveTheta.PadicThetaSummability.summable_shifted_pow_mul_thetaCoeff k q hq

theorem thetaMoment_at_zero (k : ℕ) : ssk k (0 : ℂ_[p]) = (-1 / 2) ^ k - (1 / 2) ^ k := by
  have h : HasSum (trm k (0 : ℂ_[p])) (∑ n ∈ ({0, 1} : Finset ℤ), trm k 0 n) := hasSum_sum_of_ne_finset_zero (fun n hn => by
    have h0 : triangularExponent n ≠ 0 := fun h => by rcases eq_zero_or_one_of_exponent_eq_zero n h with rfl | rfl <;> simp at hn
    simp only [trm, zero_pow h0, mul_zero])
  rw [thetaMoment_eq, h.tsum_eq, Finset.sum_pair (by norm_num)]
  have e0 : triangularExponent 0 = 0 := rfl
  have e1 : triangularExponent 1 = 0 := rfl
  simp only [trm, e0, e1, pow_zero, mul_one]
  push_cast
  have : (1 : ℂ_[p]) - 1 / 2 = 1 / 2 := by ring
  rw [this]; simp; ring

def lin (k : ℕ) (x y : ℂ_[p]) (n : ℤ) : ℂ_[p] :=
  ((n : ℂ_[p]) - 1 / 2) ^ k * (-1) ^ n * (if triangularExponent n = 1 then x - y else 0)

theorem hasSum_lin (k : ℕ) (x y : ℂ_[p]) :
    HasSum (lin k x y) (((3 / 2) ^ k - (-3 / 2) ^ k) * (x - y)) := by
  have h : HasSum (lin k x y) (∑ n ∈ ({-1, 2} : Finset ℤ), lin k x y n) := hasSum_sum_of_ne_finset_zero (fun n hn => by
    have h1 : triangularExponent n ≠ 1 := fun h => by rcases eq_neg_one_or_two_of_exq_eq_one n h with rfl | rfl <;> simp at hn
    simp only [lin, if_neg h1, mul_zero])
  rw [Finset.sum_pair (by norm_num)] at h
  convert h using 1
  have e1 : triangularExponent (-1) = 1 := rfl
  have e2 : triangularExponent 2 = 1 := rfl
  simp only [lin, e1, e2, if_true]
  push_cast
  rw [sub_half_values.1, sub_half_values.2]
  have s1 : (-1 : ℂ_[p]) ^ (-1 : ℤ) = -1 := by simp
  have s2 : (-1 : ℂ_[p]) ^ (2 : ℤ) = 1 := by simp
  rw [s1, s2]; ring

end ThetaMomentTerms
end DeRhamReciprocity.TateCurveTheta.ThetaMomentBound
end
end
section

noncomputable section
namespace DeRhamReciprocity.TateCurveTheta.ThetaMomentBound
namespace ThetaMomentTailBound
open ThetaTermExponent ThetaMomentTerms
variable {p : ℕ} [Fact p.Prime]

theorem inner_bd (x y : ℂ_[p]) (hx : ‖x‖ ≤ 1 / 2) (hy : ‖y‖ ≤ 1 / 2) (e : ℕ) :
    ‖x ^ e - y ^ e - (if e = 1 then x - y else 0)‖ ≤ max ‖x‖ ‖y‖ * ‖x - y‖ := by
  have hM0 : 0 ≤ max ‖x‖ ‖y‖ := le_max_of_le_left (norm_nonneg _)
  rcases Nat.lt_or_ge e 2 with h | h
  · interval_cases e
    · simp only [pow_zero, sub_self, zero_ne_one, if_false, norm_zero]; positivity
    · simp only [pow_one, if_true, sub_self, norm_zero]; positivity
  · rw [if_neg (by omega), sub_zero]
    refine (pow_sub_bd x y e).trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
    exact pow_le_of_le_one hM0 (max_le (by linarith) (by linarith)) (by omega)

theorem norm_thetaMoment_sub_sub_linear_le (k : ℕ) (x y : ℂ_[p]) (hx : ‖x‖ ≤ 1 / 2) (hy : ‖y‖ ≤ 1 / 2) :
    ‖ssk k x - ssk k y - ((3 / 2) ^ k - (-3 / 2) ^ k) * (x - y)‖ ≤
      max 1 ‖(1 / 2 : ℂ_[p])‖ ^ k * max ‖x‖ ‖y‖ * ‖x - y‖ := by
  have hsx := summable_trm_of_norm_lt_one k x (by linarith)
  have hsy := summable_trm_of_norm_lt_one k y (by linarith)
  have key := (hsx.hasSum.sub hsy.hasSum).sub (hasSum_lin k x y)
  rw [thetaMoment_eq, thetaMoment_eq, ← key.tsum_eq]
  have hM0 : 0 ≤ max ‖x‖ ‖y‖ := le_max_of_le_left (norm_nonneg _)
  refine IsUltrametricDist.norm_tsum_le_of_forall_le_of_nonneg (by positivity) fun n => ?_
  have hfe : trm k x n - trm k y n - lin k x y n = ((n : ℂ_[p]) - 1 / 2) ^ k * (-1) ^ n *
      (x ^ triangularExponent n - y ^ triangularExponent n - (if triangularExponent n = 1 then x - y else 0)) := by
    simp only [trm, lin]; ring
  rw [hfe, norm_mul, norm_mul, norm_sgn, mul_one, mul_assoc]
  exact mul_le_mul (DeRhamReciprocity.TateCurveTheta.PadicThetaSummability.norm_half_le k n) (inner_bd x y hx hy _) (norm_nonneg _) (by positivity)

end ThetaMomentTailBound
end DeRhamReciprocity.TateCurveTheta.ThetaMomentBound
end
end
section

noncomputable section
namespace DeRhamReciprocity.TateCurveTheta.ThetaMomentBound

theorem thetaSeriesFirstOrder_holds (p : ℕ) [Fact p.Prime] : ThetaSeriesFirstOrder p := fun k =>
  ⟨⟨max 1 ‖(1 / 2 : ℂ_[p])‖ ^ k, by positivity, fun x y hx hy => ThetaMomentTailBound.norm_thetaMoment_sub_sub_linear_le k x y hx hy⟩,
    ThetaMomentTerms.thetaMoment_at_zero k⟩

end DeRhamReciprocity.TateCurveTheta.ThetaMomentBound

end
end
