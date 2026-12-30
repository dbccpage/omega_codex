import Gln.GaussianModel.SteinbergForms.Leaf.Affinoid.Defs
import Gln.GaussianModel.SteinbergForms.Leaf.Affinoid.UniformLimits
import Gln.GaussianModel.SteinbergRankThree.PadicHalfSpace.Finiteness.Integers

noncomputable section

namespace SteinbergForms.Leaf

open SteinbergRankThree.Datum (ℓ)
open SteinbergRankThree.Half (Cl Coef)
open Filter
open scoped NNReal Topology
open Rigid

attribute [local irreducible] spectralNorm

variable [SteinbergRankThree.Datum] {S ι R E : Type} [CommRing R] [CommRing E] {Y V : Set S} {T U : Set (S → Cl)} {f g : S → Cl} {l : Filter S} {𝒰 : Ultrafilter S} {t : ι → S → Cl}

namespace Rigid

variable (l) in
def ball : Subring (S → Cl) where
  carrier := {f | ∀ᶠ z in l, ‖f z‖₊ ≤ 1}
  add_mem' a b := (a.and b).mono fun _ h => add_le h.1 h.2
  mul_mem' a b := (a.and b).mono fun _ h => (nnnorm_mul_le ..).trans (mul_le_one' h.1 h.2)
  one_mem' := by simp
  zero_mem' := by simp
  neg_mem' := by simp

variable (l) in
def faint : Ideal (ball l) where
  carrier := {f | ∀ᶠ z in l, ‖f.1 z‖₊ < 1}
  add_mem' a b := (a.and b).mono fun _ h => add_lt h.1 h.2
  zero_mem' := by simp
  smul_mem' a _ b := (Eventually.and a.2 b).mono fun _ h => (nnnorm_mul_le ..).trans_lt (mul_lt_of_le_one_of_lt h.1 h.2)

variable (l) in
def Res := ball l ⧸ faint l
deriving CommRing

variable (l) in
def red : ball l →+* Res l := Ideal.Quotient.mk _

theorem red_eq_zero {f} : red l f = 0 ↔ ∀ᶠ z in l, ‖f.1 z‖₊ < 1 := Ideal.Quotient.eq_zero_iff_mem

theorem red_eq {f g} : red l f = red l g ↔ ∀ᶠ z in l, ‖f.1 z - g.1 z‖₊ < 1 := Ideal.Quotient.eq

theorem red_ne_zero {f} : red (𝒰 : Filter S) f ≠ 0 ↔ ∀ᶠ z in 𝒰, ‖f.1 z‖₊ = 1 := by
  rw [Ne, red_eq_zero, ← Ultrafilter.eventually_not]; exact eventually_congr (Eventually.mono f.2 fun _ h => h.not_lt_iff_eq)

instance : IsDomain (Res (𝒰 : Filter S)) := (Ideal.Quotient.isDomain_iff_prime _).2 ⟨(Ideal.ne_top_iff_one _).2 fun h => by simpa using Eventually.exists h,
  fun h => Ultrafilter.eventually_or.1 (Eventually.mono h fun z h => by contrapose! h; simpa using one_le_mul h.1 h.2)⟩

instance : CharP (Res (𝒰 : Filter S)) ℓ := (CharP.charP_iff_prime_eq_zero Fact.out).2 <| by
  rw [← map_natCast (red _), red_eq_zero]; exact .of_forall fun _ => SteinbergRankThree.Half.nnnorm_ell.trans_lt inv_ell_lt

instance : Algebra (ZMod ℓ) (Res (𝒰 : Filter S)) := ZMod.algebra ..

open MvPolynomial in
theorem independent_iff [Algebra (ZMod ℓ) E] {x : ι → E} :
    AlgebraicIndependent (ZMod ℓ) x ↔ ∀ F : MvPolynomial ι ℤ, F.map (Int.castRingHom (ZMod ℓ)) ≠ 0 → aeval x F ≠ 0 := by
  simp only [algebraicIndependent_iff, (MvPolynomial.map_surjective (σ := ι) (algebraMap ℤ (ZMod ℓ)) (ZMod.ringHom_surjective _)).forall, aeval_map_algebraMap, not_imp_not]; rfl

omit [SteinbergRankThree.Datum] in
theorem map_aeval_int (φ : R →+* E) (x : ι → R) (F : MvPolynomial ι ℤ) : φ (F.aeval x) = F.aeval fun i => φ (x i) := MvPolynomial.comp_aeval_apply x φ.toIntAlgHom F

theorem free_iff {x : ι → ball (𝒰 : Filter S)} : Free (𝒰 : Filter S) (fun i => (x i).1) ↔ AlgebraicIndependent (ZMod ℓ) fun i => red _ (x i) := by
  have this (z) := map_aeval_int ((Pi.evalRingHom (fun _ : S => Cl) z).comp (ball 𝒰).subtype) x
  simp only [independent_iff, ← map_aeval_int (red _), red_ne_zero, Free]
  exact forall₂_congr fun F _ => eventually_congr (.of_forall fun z => iff_of_eq (congrArg (‖·‖₊ = 1) (this z F).symm))

omit [SteinbergRankThree.Datum] in
theorem integral_trans {B : Type} [CommRing B] {ρ : R →+* E} {σ : B →+* E} {x} (h : ρ.IsIntegralElem x) (k : ∀ r, σ.IsIntegralElem (ρ r)) : σ.IsIntegralElem x := by
  let := σ.toAlgebra
  obtain ⟨P, m, e⟩ := h
  exact isIntegral_trans (A := integralClosure B E) x ⟨_, m.map (ρ.codRestrict (integralClosure B E) k), by rwa [Polynomial.eval₂_map]⟩

variable (Y T) in
def toBall : Subring.closure {t ∈ T | ∀ z ∈ Y, ‖t z‖₊ ≤ 1} →+* ball (𝓟 Y) := Subring.inclusion (Subring.closure_le.2 fun _ => And.right)

theorem red_eval₂ (φ : R →+* ball (𝓟 Y)) (P : Polynomial R) (f) :
    P.eval₂ ((red _).comp φ) (red _ f) = 0 ↔ ∀ z ∈ Y, ‖P.eval₂ ((Subring.subtype _).comp φ) f.1 z‖₊ < 1 := by
  rw [← Polynomial.hom_eval₂, red_eq_zero, ← Subring.subtype_apply f, ← Polynomial.hom_eval₂]; rfl

theorem subtype_toBall : (Subring.subtype _).comp (toBall Y T) = Subring.subtype _ := RingHom.ext fun _ => rfl

omit [SteinbergRankThree.Datum] in
theorem aeval_subring (B : Subring R) (P : Polynomial B) (f : R) : P.aeval f = P.eval₂ B.subtype f := rfl

end Rigid

variable (Y T f) in
structure Over : Prop where
  le : ∀ z ∈ Y, ‖f z‖₊ ≤ 1
  out : ∃ P : Polynomial (Subring.closure {t ∈ T | ∀ z ∈ Y, ‖t z‖₊ ≤ 1}), P.Monic ∧ ∀ z ∈ Y, ‖P.aeval f z‖₊ < 1

namespace Over

theorem of_integral {f} (h : ((red _).comp (toBall Y T)).IsIntegralElem (red _ f)) : Over Y T f.1 := 
  ⟨f.2, by simpa only [RingHom.IsIntegralElem, red_eval₂, subtype_toBall, aeval_subring] using h⟩

theorem integral (h : Over Y T f) : ((red _).comp (toBall Y T)).IsIntegralElem (red _ ⟨f, h.le⟩) := by
  simpa only [RingHom.IsIntegralElem, red_eval₂, subtype_toBall, aeval_subring] using h.2

theorem of_monic (φ : R →+* S → Cl) (h : ∀ r, Over Y T (φ r)) {P : Polynomial R} (m : P.Monic) (l : ∀ z ∈ Y, ‖f z‖₊ ≤ 1) (e : ∀ z ∈ Y, ‖P.eval₂ φ f z‖₊ < 1) : Over Y T f :=
  of_integral (f := ⟨f, l⟩) (integral_trans ⟨P, m, (red_eval₂ (φ.codRestrict (ball (𝓟 Y)) fun r => (h r).le) ..).2 e⟩ fun r => (h r).integral)

theorem of_mem (m : f ∈ T) (l : ∀ z ∈ Y, ‖f z‖₊ ≤ 1) : Over Y T f :=
  of_integral (f := ⟨f, l⟩) (RingHom.isIntegralElem_map ((red _).comp (toBall Y T)) (x := ⟨f, Subring.subset_closure ⟨m, l⟩⟩))

theorem of_lt (l : ∀ z ∈ Y, ‖f z‖₊ < 1) : Over Y T f := ⟨fun z m => (l z m).le, _, Polynomial.monic_X, by simpa⟩

theorem add (h : Over Y T f) (k : Over Y T g) : Over Y T (f + g) := of_integral (f := ⟨f, h.le⟩ + ⟨g, k.le⟩) (h.integral.add _ k.integral)

theorem mul (h : Over Y T f) (k : Over Y T g) : Over Y T (f * g) := of_integral (f := ⟨f, h.le⟩ * ⟨g, k.le⟩) (h.integral.mul _ k.integral)

theorem congr (h : Over Y T f) (l : ∀ z ∈ Y, ‖g z - f z‖₊ < 1) : Over Y T g := by simpa using h.add (of_lt (f := g - f) l)

theorem natCast (k : ℕ) : Over Y T k := of_integral (f := k) (by simpa only [map_natCast] using RingHom.isIntegralElem_map ((red _).comp (toBall Y T)) (x := k))

theorem const {c : Cl} (l : ‖c‖₊ ≤ 1) : Over Y T fun _ => c := by
  obtain ⟨P, m, e⟩ := (SteinbergRankThree.Half.isIntegral_of_nnnorm_le l).map (Pi.constAlgHom ℤ_[ℓ] S Cl)
  refine of_monic (algebraMap _ _) (fun a => (natCast a.zmodRepr).congr fun _ _ => ?_) m (fun _ _ => l) fun z _ => by rw [show P.eval₂ _ (fun _ : S => c) = 0 from e]; simp
  show ‖algebraMap ℤ_[ℓ] Cl a - a.zmodRepr‖ < 1
  rw [← map_natCast (algebraMap ℤ_[ℓ] Cl), ← map_sub]
  exact (norm_algebraMap' Cl (a - a.zmodRepr : ℤ_[ℓ]).1).trans_lt (PadicInt.mem_nonunits.1 a.sub_zmodRepr_mem)

variable (Y T) in
def alg (𝕜 : Coef) : Subalgebra 𝕜.int (S → Cl) where
  carrier := {f | Over Y T f}
  add_mem' := add
  mul_mem' := mul
  algebraMap_mem' c := const c.2.2

theorem of_pow {k : ℕ} (h : Over Y T (f ^ k)) (p : k ≠ 0) : Over Y T f :=
  of_monic (alg Y T ⊥).val.toRingHom (·.2) (Polynomial.monic_X_pow_sub_C ⟨_, h⟩ p) (fun z m => (pow_le_one_iff p).1 (by simpa using h.le z m)) (by simp)

theorem of_forall (h : Over Y T f) (l : V ⊆ Y) (k : ∀ t ∈ T, (∀ z ∈ Y, ‖t z‖₊ ≤ 1) → Over V U t) : Over V U f := by
  obtain ⟨b, P, m, e⟩ := h
  simp only [aeval_subring] at e
  have L : Subring.closure {t ∈ T | ∀ z ∈ Y, ‖t z‖₊ ≤ 1} ≤ (alg V U ⊥).toSubring := Subring.closure_le.2 fun t m => k t m.1 m.2
  generalize Subring.closure {t ∈ T | ∀ z ∈ Y, ‖t z‖₊ ≤ 1} = B at *
  exact of_monic B.subtype (fun r => L r.2) m (fun z m => b z (l m)) fun z m => e z (l m)

theorem subset (h : Over Y T f) (l : V ⊆ Y) : Over V T f := h.of_forall l fun _ m b => of_mem m fun z m => b z (l m)

theorem mono (h : Over Y T f) (l : T ⊆ U) : Over Y U f := h.of_forall le_rfl fun _ m => of_mem (l m)

theorem trans (h : Over Y T f) (k : ∀ t ∈ T, Over Y U t) : Over Y U f := h.of_forall le_rfl fun t m _ => k t m

theorem isIntegral [Algebra R (Res l)] {f : ball l} (h : Over Y T f) (m : Y ∈ l) (k : ∀ t : ball l, t.1 ∈ T → IsIntegral R (red l t)) : IsIntegral R (red l f) := by
  obtain ⟨P, o, e⟩ := h.2
  have L : Subring.closure {t ∈ T | ∀ z ∈ Y, ‖t z‖₊ ≤ 1} ≤ ((integralClosure R _).toSubring.comap (red l)).map (Subring.subtype _) :=
    Subring.closure_le.2 fun t i => ⟨⟨t, mem_of_superset m i.2⟩, k _ i.1, rfl⟩
  refine integral_trans (ρ := (red l).comp (Subring.inclusion fun _ m => let ⟨t, _, e⟩ := L m; e ▸ t.2)) ⟨P, o, ?_⟩ fun ⟨t, m⟩ => ?_
  · rw [← Polynomial.hom_eval₂, red_eq_zero, ← Subring.subtype_apply, Polynomial.hom_eval₂]; exact mem_of_superset m e
  · obtain ⟨t, i, rfl⟩ := L m; exact i

end Over

theorem Free.mem_ball (h : Free l t) (i) : t i ∈ ball l := (h (.X i) (by simp)).mono fun _ e => by simpa using e.le

theorem Rigid.free_congr (h : Free l t) {u : ι → S → Cl} (e : ∀ i, ∀ᶠ z in l, ‖t i z - u i z‖₊ < 1) : Free l u := fun F p => mem_iff_ultrafilter.2 fun 𝒰 l => by
  have a (i) : t i ∈ ball 𝒰 := l (h.mem_ball i)
  have b (i) : u i ∈ ball 𝒰 := Eventually.filter_mono l (((e i).and (h.mem_ball i)).mono fun _ h => (le_iff h.1.le).1 h.2)
  refine (free_iff (x := fun i => ⟨_, b i⟩)).2 ?_ F p
  convert (free_iff (x := fun i => ⟨_, a i⟩)).1 fun F p => l (h F p) using 2 with i
  exact ((red_eq (f := ⟨_, a i⟩) (g := ⟨_, b i⟩)).2 (l (e i))).symm

open MvPolynomial in
theorem Free.nnnorm_eval (h : Free l t) (F : MvPolynomial ι Cl) : ∀ᶠ z in l, ‖F.eval (t · z)‖₊ = F.support.sup (‖F.coeff ·‖₊) := by
  classical
  obtain rfl | p := eq_or_ne F 0; · simp
  obtain ⟨d, m, e⟩ := F.support.exists_mem_eq_sup (support_nonempty.2 p) (‖F.coeff ·‖₊)
  have p := mem_support_iff.1 m
  refine mem_iff_ultrafilter.2 fun 𝒰 l => ?_
  have h : Free (𝒰 : Filter S) t := fun F p => l (h F p)
  let x (i) : ball (𝒰 : Filter S) := ⟨_, h.mem_ball i⟩
  have b (a) : ‖F.coeff a / F.coeff d‖₊ ≤ 1 := by
    by_cases m : a ∈ F.support
    exacts [(nnnorm_div ..).trans_le (div_le_one_of_le₀ (e ▸ Finset.le_sup (f := (‖F.coeff ·‖₊)) m) zero_le), by simp [notMem_support_iff.1 m]]
  let c (a) : ball (𝒰 : Filter S) := ⟨fun _ => F.coeff a / F.coeff d, .of_forall fun _ => b a⟩
  have i (a) : IsIntegral (ZMod ℓ) (red _ (c a)) := (Over.const (T := ∅) (b a)).isIntegral univ_mem nofun
  have : red _ (∑ a ∈ F.support, c a * a.prod (x · ^ ·)) ≠ 0 := fun e => by
    have := (free_iff.1 (show Free _ fun i => (x i).1 from h)).integralClosure.eq_zero_of_aeval_eq_zero (∑ a ∈ F.support, monomial a ⟨_, i a⟩)
      (by simpa [aeval_monomial, map_finsuppProd] using e)
    have one : c d = 1 := by ext; exact div_self p
    simpa [coeff_sum, p, one, Subtype.ext_iff] using congr(($this).coeff d)
  refine (red_ne_zero.1 this).mono fun z h => ?_
  refine (eq_of_div_eq_one ?_).trans e.symm
  simpa [eval_eq, ← nnnorm_div, Finset.sum_div, c, x, Finsupp.prod, div_mul_eq_mul_div] using h

end SteinbergForms.Leaf
