import Gln.Functoriality.SmallRank.PadicHodgeTheory.CrystallineComparison.EtaleCohomology
import Gln.Functoriality.SmallRank.EtaleCohomology.WeilCohomology.FiniteLevel
import Gln.Functoriality.SmallRank.EtaleCohomology.Kummer.ArrowLemmas
import Gln.Reciprocity.AllWeights.PadicHodgeTheory.PeriodSheaf.BaerLinearForms

set_option maxHeartbeats 200000

noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian AlgebraicGeometry PadicHodge PerfectRingCohomology

namespace ReciprocityAllWeights.EtaleCohomologyOfVarieties.DeRhamComparison

variable {p : ℕ} [Fact p.Prime]

namespace Duality

open EtaleCohomologyTheory in
theorem trace_injective {Λ : Type} [CommRing Λ] {X : Scheme.{0}} [ConnectedSpace X] {e : ℤ}
    {t : EtaleHypercohomology (done Λ X) e →ₗ[Λ] Λ} (ht : Perfect t)
    (sep : ∀ y : EtaleHypercohomology (done Λ X) e, (∀ φ : EtaleHypercohomology (done Λ X) e →ₗ[Λ] Λ, φ y = 0) → y = 0) : Function.Injective t := by
  refine (injective_iff_map_eq_zero t).2 fun y hy => sep y fun φ => ?_
  obtain ⟨v, rfl⟩ := (ht (done Λ X) 0 0 e 0 (zero_add e)).2 φ
  obtain ⟨r, rfl⟩ := h1_h0_conn v
  change t ((r • DerivedArrowOver.id (done Λ X)).act y e (zero_add e)) = 0
  rw [DerivedArrowOver.smul_act _ _ _ (zero_add e), DerivedArrowOver.act_id_map _ _ (zero_add e), DerivedArrowOver.id_comp, map_smul, hy, smul_zero]

open EtaleCohomologyTheory in
theorem perfect_of_eq {Λ : Type} [CommRing Λ] {X : Scheme.{0}} {e e' : ℤ} (h : e = e')
    {t : EtaleHypercohomology (done Λ X) e →ₗ[Λ] Λ} (ht : Perfect t) : ∃ t' : EtaleHypercohomology (done Λ X) e' →ₗ[Λ] Λ, Perfect t' := by
  subst h
  exact ⟨t, ht⟩

open EtaleCohomologyTheory in
theorem exists_ext {Λ : Type} [CommRing Λ] {X : Scheme.{0}} {m i j : ℕ} {t : EtaleHypercohomology (done Λ X) (m : ℤ) →ₗ[Λ] Λ}
    (ht : Perfect t) (inj : Function.Injective t) {F : Sh Λ X} (hij : i + j = m)
    (l : Ext.{0} (one Λ X) F i →ₗ[Λ] Λ) (h : Ext.{0} (one Λ X) (one Λ X) m) :
    ∃ v : Ext.{0} F (one Λ X) j, ∀ x, x.comp v hij = l x • h := by
  have hji : (j : ℤ) + i = m := by omega
  obtain ⟨w, hw⟩ := (ht ((singleTerm₂ Λ X).obj F) 0 0 i j hji).2
    (t (extEquiv _ _ m h) • (l ∘ₗ (extEquiv (one Λ X) F i).symm.toLinearMap))
  obtain ⟨v, rfl⟩ := (extEquiv F (one Λ X) j).surjective w
  refine ⟨v, fun x => (extEquiv _ _ m).injective (inj ?_)⟩
  have e := LinearMap.congr_fun hw (extEquiv (one Λ X) F i x)
  rw [extEquiv_comp, ← DerivedArrowOver.act_id_map _ _ hji, map_smul, map_smul]
  refine e.trans ?_
  rw [LinearMap.smul_apply, LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply, smul_eq_mul,
    smul_eq_mul, mul_comm]

theorem separate {n : ℕ} {H : Type*} [AddCommGroup H] [Module (ZMod (p ^ (n + 1))) H] (y : H)
    (h : ∀ φ : H →ₗ[ZMod (p ^ (n + 1))] ZMod (p ^ (n + 1)), φ y = 0) : y = 0 := by
  by_contra hy
  obtain ⟨l, hl⟩ := exists_form (p := p) (n := n + 1) (c := n) (H := H)
    (fun z => by rw [← Nat.cast_smul_eq_nsmul (ZMod (p ^ (n + 1))), ZMod.natCast_self, zero_smul]) y fun k hk => by
      obtain _ | k := k
      · rw [pow_zero, one_smul] at hk
        exact (hy hk).elim
      · omega
  have h0 : ((p ^ n : ℕ) : ZMod (p ^ (n + 1))) = 0 := by
    rw [Nat.cast_pow, ← hl]
    exact h (l.toZModLinearMap _)
  have := (Nat.pow_dvd_pow_iff_le_right (Fact.out : p.Prime).one_lt).1 ((CharP.cast_eq_zero_iff _ (p ^ (n + 1)) _).1 h0)
  omega

theorem comp_iso {C : Type*} [Category* C] [Abelian C] [HasExt.{0} C] {O O' A A' Q Q' : C} {i j m : ℕ} (hij : i + j = m)
    (a : Ext.{0} O O' 0) (x : Ext.{0} O' A i) (e : A ≅ A') (v : Ext.{0} A Q j) (b : Ext.{0} Q Q' 0) :
    ((a.comp x (zero_add i)).comp (Ext.mk₀ e.hom) (add_zero i)).comp
      ((Ext.mk₀ e.inv).comp (v.comp b (add_zero j)) (zero_add j)) hij =
      (a.comp (x.comp v hij) (zero_add m)).comp b (add_zero m) := by
  rw [Ext.comp_assoc_of_second_deg_zero _ (Ext.mk₀ e.hom), Ext.mk₀_comp_mk₀_assoc, Iso.hom_inv_id, Ext.mk₀_id_comp,
    ← Ext.comp_assoc_of_third_deg_zero _ v b, Ext.comp_assoc a x v (zero_add i) hij (by omega)]

section

variable {Λ Λ' : Type} [CommRing Λ] [CommRing Λ'] {σ : Λ →+* Λ'} {X : Scheme.{0}} {F F' : EtaleCohomologyTheory.Sh Λ' X} {G G' : EtaleCohomologyTheory.Sh Λ X}

def chg (e : (EtaleCohomologyTheory.restrictScalarsSheaf σ X).obj F ≅ G) (i : ℕ) : Ext.{0} (EtaleCohomologyTheory.one Λ' X) F i →+ Ext.{0} (EtaleCohomologyTheory.one Λ X) G i :=
  AddMonoidHom.mk' (fun x => ((Ext.mk₀ (EtaleCohomologyTheory.restrictScalarsUnit σ X)).comp (x.mapExactFunctor (EtaleCohomologyTheory.restrictScalarsSheaf σ X)) (zero_add i)).comp
    (Ext.mk₀ e.hom) (add_zero i)) fun x y => by rw [Ext.mapExactFunctor_add, Ext.comp_add, Ext.add_comp]

theorem chg_surjective (e : (EtaleCohomologyTheory.restrictScalarsSheaf σ X).obj F ≅ G) (i : ℕ) : Function.Surjective (chg e i) :=
  ((EtaleCohomologyTheory.bijective_ext_comp_mk_iso e i).comp (EtaleCohomologyTheory.bijective_ext_restrictScalars σ F i)).2

theorem exists_chg_comp (e : (EtaleCohomologyTheory.restrictScalarsSheaf σ X).obj F ≅ G) (e' : (EtaleCohomologyTheory.restrictScalarsSheaf σ X).obj F' ≅ G') {i j m : ℕ} (hij : i + j = m)
    (v : Ext.{0} F F' j) : ∃ w : Ext.{0} G G' j, ∀ x, (chg e i x).comp w hij = chg e' m (x.comp v hij) :=
  ⟨(Ext.mk₀ e.inv).comp ((v.mapExactFunctor (EtaleCohomologyTheory.restrictScalarsSheaf σ X)).comp (Ext.mk₀ e'.hom) (add_zero j)) (zero_add j), fun x => by
    rw [chg, chg, AddMonoidHom.mk'_apply, AddMonoidHom.mk'_apply, Ext.mapExactFunctor_comp]
    exact comp_iso hij _ _ e _ _⟩

theorem subsingleton_ext [Subsingleton Λ'] (e : (EtaleCohomologyTheory.restrictScalarsSheaf σ X).obj F ≅ G) (i : ℕ) :
    Subsingleton (Ext.{0} (EtaleCohomologyTheory.one Λ X) G i) :=
  have : Subsingleton (Ext.{0} (EtaleCohomologyTheory.one Λ' X) F i) := Module.subsingleton Λ' _
  (chg_surjective e i).subsingleton

end

variable (p) in
def constantSheafZModPowIso (X : Scheme.{0}) (n : ℕ) : (EtaleCohomologyTheory.restrictScalarsSheaf (PadicInt.toZModPow n) X).obj (EtaleCohomologyTheory.one (ZMod (p ^ n)) X) ≅ cZ p X n :=
  EtaleCohomologyTheory.RestrictScalarsIdentification.sh (σ := PadicInt.toZModPow n) (N := EtaleSheafToFunctor.ZModPowModule p n) (M := ModuleCat.of (ZMod (p ^ n)) (ZMod (p ^ n)))
    ⟨AddEquiv.refl _, fun _ _ => rfl⟩ X

end Duality

variable {κ : Type} [Field κ] [IsAlgClosed κ] [CharZero κ] {P : Scheme.{0}} {π : P ⟶ UnitarySimilitudeShimura.Sp κ} {N n : ℕ} {B : EtaleCohomologyTheory.Sh ℤ_[p] P}
  {B' : EtaleCohomologyTheory.Sh (ZMod (p ^ n)) P}

theorem exists_gysin (sp : UnitarySimilitudeShimura.SP N π) [ConnectedSpace P] (e : B ≅ (EtaleCohomologyTheory.restrictScalarsSheaf (PadicInt.toZModPow n) P).obj B') {i j : ℕ}
    (hij : i + j = N + N) (l : Ext (EtaleCohomologyTheory.one ℤ_[p] P) B i →+ ZMod (p ^ n)) (h : PerfectRingCohomology.EtaleCohomologyModPower p P (N + N) n) :
    ∃ v : Ext B (cZ p P n) j, ∀ x, x.comp v hij = (l x).val • h := by
  obtain _ | n := n
  · have : Subsingleton (ZMod (p ^ 0)) := ZMod.subsingleton_iff.2 (pow_zero p)
    have := Duality.subsingleton_ext (Duality.constantSheafZModPowIso p P 0) (N + N)
    exact ⟨0, fun x => Subsingleton.elim _ _⟩
  have hp : (p : κ) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  have : NeZero (p ^ (n + 1)) := ⟨pow_ne_zero _ (Fact.out : p.Prime).ne_zero⟩
  obtain ⟨t, ht, -⟩ := EtaleCohomologyTheory.poincare (Λ := ZMod (p ^ (n + 1))) hp N
  obtain ⟨t', ht'⟩ := Duality.perfect_of_eq (show (2 * N : ℤ) = ((N + N : ℕ) : ℤ) by omega)
    (ht π (EtaleCohomologyTheory.good_of_smoothProper hp.isUnit sp n))
  obtain ⟨h, rfl⟩ := Duality.chg_surjective (Duality.constantSheafZModPowIso p P (n + 1)) (N + N) h
  obtain ⟨v, hv⟩ := Duality.exists_ext ht' (Duality.trace_injective ht' Duality.separate) hij
    ((l.comp (Duality.chg e.symm i)).toZModLinearMap _) h
  obtain ⟨w, hw⟩ := Duality.exists_chg_comp e.symm (Duality.constantSheafZModPowIso p P (n + 1)) hij v
  refine ⟨w, fun x => ?_⟩
  obtain ⟨x, rfl⟩ := Duality.chg_surjective e.symm i x
  rw [hw, hv, ← map_nsmul, ← Nat.cast_smul_eq_nsmul (ZMod (p ^ (n + 1))), ZMod.natCast_zmod_val,
    AddMonoidHom.coe_toZModLinearMap, AddMonoidHom.comp_apply]

theorem eq_zero_of_lt (sp : UnitarySimilitudeShimura.SP N π) (e : B ≅ (EtaleCohomologyTheory.restrictScalarsSheaf (PadicInt.toZModPow n) P).obj B') {i : ℕ} (hi : N + N < i)
    (x : Ext (EtaleCohomologyTheory.one ℤ_[p] P) B i) : x = 0 := by
  obtain _ | n := n
  · have : Subsingleton (ZMod (p ^ 0)) := ZMod.subsingleton_iff.2 (pow_zero p)
    exact (Duality.subsingleton_ext e.symm i).elim _ _
  have hp : (p : κ) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  have := (EtaleCohomologyTheory.good_of_smoothProper hp.isUnit sp n).cd hp B' (i : ℤ) (by omega)
  have := (EtaleCohomologyTheory.extEquiv (EtaleCohomologyTheory.one (ZMod (p ^ (n + 1))) P) B' i).injective.subsingleton
  exact (Duality.chg_surjective e.symm i).subsingleton.elim _ _

end ReciprocityAllWeights.EtaleCohomologyOfVarieties.DeRhamComparison
