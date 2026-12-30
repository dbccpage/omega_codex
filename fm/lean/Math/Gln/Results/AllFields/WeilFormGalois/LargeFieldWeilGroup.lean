import Gln.Results.AllFields.WeilFormLifts.TateMapsInfinite
import Gln.Results.AllFields.WeilForm.ConjugateCharacters
import Gln.Results.AllFields.Lifts.ChartsReindexing

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open NumberField Filter Matrix Topology

noncomputable section
namespace SectionsAndComplements.Close.Gr.Realise
open MainClauses.ArithmeticGeometry FunctorialLifts
open CharactersWithLocalConditions (Qb)
open GeneralLinearForms.MainStatements₂.Weil2 (Candidate IdeleClass)
open GeneralLinearForms.WeilForms (Pre)
open GeneralLinearForms.WeilForms.Lim (l)
open GaussianFoundations.Motives.Fields (layer)
open GaussianFoundations.Motives.Fields.NumberFieldEmbedding (eventually_factors)

variable {𝒲 : Candidate} {F : Type} [Field F] {J : Qb ≃+* AlgebraicClosure F} {K : Type} [Field K] [Algebra F K] {t : Emb F K} {m : ℕ}

variable (t) in
def fix : Subgroup (Γ F) where
  carrier := {g | ∀ y, g (t y) = t y}
  one_mem' _ := rfl
  mul_mem' {a _} h h' y := (congrArg a (h' y)).trans (h y)
  inv_mem' {a} h y := a.symm_apply_eq.2 (h y).symm

variable (𝒲 J t) in
abbrev sub : Subgroup (Weil 𝒲 J) := (fix t).comap gal

variable [NumberField K]

theorem mem_sub {w : Weil 𝒲 J} : w ∈ sub 𝒲 J t ↔ w.1.2 ∈ 𝒲.pre.H (J.symm.toRingHom.comp t.toRingHom) := ⟨Arch.mem_sub, fun h y =>
  (congrArg w.1.1 (J.apply_symm_apply _).symm).trans ((w.2 _).trans ((congrArg J (Pre.mem_H.1 h y)).trans (J.apply_symm_apply _)))⟩

theorem isOpen_sub : IsOpen (sub 𝒲 J t : Set (Weil 𝒲 J)) :=
  (congrArg IsOpen (Set.ext fun _ => mem_sub)).mpr ((Pre.isOpen_H (F := 𝒲.pre) (i := J.symm.toRingHom.comp t.toRingHom)).preimage (continuous_snd.comp continuous_subtype_val))

variable [NumberField F]

omit [NumberField K] in
theorem inducing : IsInducing (fun w : Weil 𝒲 J => w.1.2) ∧ ∀ x, (∀ y : F, 𝒲.gal x (J.symm (algebraMap F _ y)) = J.symm (algebraMap F _ y)) → ∃ w : Weil 𝒲 J, w.1.2 = x := by
  obtain ⟨k, _, σ, h⟩ := exists_model (J.symm.toRingHom.comp (algebraMap F (AlgebraicClosure F)))
  have e : Lies σ J := fun y => (J.symm_apply_eq.1 (h y)).symm
  exact ⟨IsInducing.subtypeVal.comp (eqv 𝒲 e).symm.toHomeomorph.isInducing, fun x f => ⟨eqv 𝒲 e ⟨x, mem_gal.2 fun y => h y ▸ f (σ y)⟩, rfl⟩⟩

variable (W : 𝒲.IsWeil)
include W

omit [NumberField F] in
theorem continuousAt_artin : ContinuousAt (artin t : Weil 𝒲 J → _) 1 :=
  ((GeneralLinearForms.WeilForms.Lim.contAt (W.pre.1.basic.2 _ _) (one_mem _)).comp_of_eq (continuous_snd.comp continuous_subtype_val).continuousAt rfl).inv

omit [NumberField F] in
theorem artin_conj (y : Weil 𝒲 J) {w} (h : w ∈ sub 𝒲 J (act (gal y)⁻¹ t)) : artin t (y * w * y⁻¹) = artin (act (gal y)⁻¹ t) w :=
  congrArg Inv.inv (.trans (congrArg (𝒲.artin · _) (RingHom.ext fun _ => J.symm_apply_eq.2
    ((((gal y).apply_symm_apply _).symm.trans (congrArg y.1.1 (J.apply_symm_apply _).symm)).trans (y.2 _)))) ((W.abelian K _).move y.1.2 _ (mem_sub.1 h)))

theorem hecke (χ : sub 𝒲 J t →* ℂˣ) (c : Continuous χ) (k : ∀ h, artin t h.1 = 1 → χ h = 1) : ∃ ξ : IdeleClass K →ₜ* ℂˣ, ∀ h, ξ (artin t h.1) = χ h := by
  have A := W.abelian K (J.symm.toRingHom.comp t.toRingHom)
  choose s hs using fun x : 𝒲.sub (J.symm.toRingHom.comp t.toRingHom) => (inducing (J := J)).2 x.1 fun y => by
    rw [← t.commutes]
    exact (Pre.mem_H (F := 𝒲.pre)).1 x.2 (algebraMap F K y)
  have mem (x) : s x ∈ sub 𝒲 J t := mem_sub.2 (hs x ▸ x.2)
  let a : sub 𝒲 J t →* IdeleClass K := .mk' (fun h => artin t h.1) fun h h' => Arch.artin_mul W h.2 h'.2
  have val (x) : a ⟨s x, mem x⟩⁻¹ = 𝒲.artin _ x.1 := (map_inv a _).trans ((inv_inv _).trans (congrArg _ (hs x)))
  have onto : Function.Surjective fun x : 𝒲.sub (J.symm.toRingHom.comp t.toRingHom) => 𝒲.artin _ x.1 := fun y => (A.onto y).elim fun x e => ⟨⟨x, e.1⟩, e.2⟩
  have on : Function.Surjective a := fun y => (onto y).elim fun x e => ⟨_, (val x).trans e⟩
  have e := a.liftOfRightInverse_comp_apply _ (Function.rightInverse_surjInv on) ⟨χ, k⟩
  refine ⟨⟨_, (A.proper.isClosedMap.isQuotientMap A.proper.continuous onto).continuous_iff.2 ?_⟩, e⟩
  have cs : Continuous s := inducing.1.continuous_iff.2 (continuous_subtype_val.congr fun x => (hs x).symm)
  exact (c.comp (cs.subtype_mk mem).inv).congr fun x => (e _).symm.trans (congrArg _ (val x))

omit [NumberField K] in
theorem level (ρ : Weil 𝒲 J →* GL (Fin m) ℂ) (c : Continuous ρ) {s : ℕ} (E : Fin s → Type) [∀ i, Field (E i)] [∀ i, NumberField (E i)] [∀ i, Algebra F (E i)] :
    ∃ (K : Type) (_ : Field K) (_ : NumberField K) (_ : Algebra F K) (_ : IsTotallyComplex K) (t : Emb F K), (∀ g : Γ F, ∃ σ : K ≃+* K, ∀ y, t (σ y) = g (t y)) ∧
      (∀ g ∈ fix t, ∀ i (u : Emb F (E i)), act g u = u) ∧ ∀ w ∈ sub 𝒲 J t, artin t w = 1 → ρ w = 1 := by
  have h := W.pre
  obtain ⟨V, hV, small⟩ : GaussianFoundations.Galois.NoSmallSubgroups (GL (Fin m) ℂ) := by
    open scoped Matrix.Norms.Operator in
    exact GaussianFoundations.Galois.noSmallSubgroups_of_injective (Units.coeHom _) Units.continuous_val Units.val_injective
  have : ∀ n, ∃ u : Weil 𝒲 J, 𝒲.pre.Kills (l n) u.1.2 ∧ (ρ u ∈ V → ∀ u : Weil 𝒲 J, 𝒲.pre.Kills (l n) u.1.2 → ρ u ∈ V) := fun n => by
    by_cases a : ∀ u : Weil 𝒲 J, 𝒲.pre.Kills (l n) u.1.2 → ρ u ∈ V
    · exact ⟨1, ⟨one_mem _, (h.1.basic.2 _ _).one⟩, fun _ => a⟩
    · push Not at a
      exact a.imp fun u b => ⟨b.1, fun d => (b.2 d).elim⟩
  choose κ a b using this
  have lim : Tendsto κ atTop (𝓝 1) := inducing.1.tendsto_nhds_iff.2 (GeneralLinearForms.WeilForms.Lim.tendsto_kills h a)
  obtain ⟨z⟩ := nonempty_algHom ℚ (CyclotomicField 3 ℚ) Qb
  obtain ⟨n, ⟨v, f, e⟩, ⟨z, -⟩, eE⟩ := (((((c.tendsto' _ _ (map_one ρ)).comp lim).eventually_mem hV).and (eventually_factors (J.symm.toRingHom.comp (algebraMap F _)))).and
    ((eventually_factors z.toRingHom).and (eventually_all.2 fun i => eventually_all.2 fun j : E i →+* Qb => eventually_factors j))).exists
  have A := h.1.basic.2 _ (l n)
  let _ := f.toAlgebra
  let _ := z.toAlgebra
  have := IsCyclotomicExtension.Rat.isTotallyComplex (n := 3) (CyclotomicField 3 ℚ) (by decide)
  let t : Emb F (layer n) := ⟨J.toRingHom.comp (l n), fun y => J.eq_symm_apply.1 (RingHom.congr_fun e y)⟩
  have e : J.symm.toRingHom.comp t.toRingHom = l n := RingHom.ext fun y => J.symm_apply_apply _
  refine ⟨layer n, _, inferInstance, _, isTotallyComplex_of_algebra (CyclotomicField 3 ℚ) _, t, fun g => ?_, fun g k i u => AlgHom.ext fun y => ?_, fun w k o => ?_⟩
  · obtain ⟨σ, q⟩ := Pre.exists_aut (K := ℚ) (i := l n) (j := J.symm.toRingHom.comp (act g t).toRingHom) (Subsingleton.elim ..)
    exact ⟨σ.toRingEquiv, fun y => (J.symm_apply_eq.1 (RingHom.congr_fun q y)).symm⟩
  · obtain ⟨j, q⟩ := eE i (J.symm.toRingHom.comp u.toRingHom)
    have q : t (j y) = u y := J.eq_symm_apply.1 (RingHom.congr_fun q y)
    exact (congrArg g q.symm).trans ((k _).trans q)
  · refine Subgroup.mem_bot.1 (small (((𝒲.pre.J (l n)).comap ((MonoidHom.snd _ _).comp (Subgroup.subtype _))).map ρ) ?_ ▸ ⟨w, A.mem_J.2 (e ▸ ⟨mem_sub.1 k, inv_eq_one.1 o⟩), rfl⟩)
    rintro _ ⟨u, k, rfl⟩
    exact b n v u (A.mem_J.1 k)

end SectionsAndComplements.Close.Gr.Realise
