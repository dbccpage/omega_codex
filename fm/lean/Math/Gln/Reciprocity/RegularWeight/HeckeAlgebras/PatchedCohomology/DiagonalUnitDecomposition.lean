import Gln.Reciprocity.RegularWeight.Families.Classicality.Lemmas
import Gln.Reciprocity.RegularWeight.HomologicalAlgebra.Towers.Defs
import Gln.Reciprocity.RegularWeight.HomologicalAlgebra.CochainTowers.Statements
import Mathlib.Algebra.Module.ZMod
import Mathlib.GroupTheory.Perm.Cycle.Type
import Gln.Reciprocity.RegularWeight.Families.Patching.FiniteSlopeFunctor
section

open ChangeOfWeight Filter MvPolynomial IsLocalRing
open scoped Classical Matrix

set_option linter.unusedVariables false
noncomputable section
namespace IntegralDuality
namespace DiagonalUnitDecomposition
open Classicality

theorem eq_zero_of_pows {O : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] {ϖ : O} (hϖ : Irreducible ϖ)
    (x : O) (h : ∀ R : ℕ, ϖ ^ R ∣ x) : x = 0 := by
  by_contra hx
  obtain ⟨n, hn⟩ := FiniteMultiplicity.of_not_isUnit hϖ.not_isUnit hx
  exact hn (h (n + 1))

theorem prodZeroPow {J O : Type} [CommRing O] (l : J →₀ ℕ) :
    (l.prod fun x k => (0 : O) ^ k) = if l = 0 then 1 else 0 := by
  split_ifs with hl
  · simp [hl]
  · obtain ⟨a, ha⟩ := Finsupp.ne_iff.1 hl
    apply Finset.prod_eq_zero (i := a) (Finsupp.mem_support_iff.2 (by simpa using ha))
    exact zero_pow (by simpa using ha)

section dec
variable {p : ℕ} [Fact p.Prime] {O E : Type} [CommRing O] [Field E] [Algebra O E] [Algebra ℚ_[p] E] {L : LocalDataAtPrime p O E} {N : ℕ}

def unitEntryRatio (u : L.Emb → Fin N → Oˣ) (x : L.Var N) : O := ((u x.1 x.2.1.1 * (u x.1 x.2.1.2)⁻¹ : Oˣ) : O)

theorem decDiag (D : L.G N) (dd : ∀ v, Fin N → L.K v) (u : L.Emb → Fin N → Oˣ)
    (hD : ∀ v i j, (D v).val i j = if i = j then dd v i else 0)
    (hu : ∀ e i, algebraMap O E (u e i) = L.τ e (dd (L.pl e) i)) (y : L.Var N → O) :
    LocalDataAtPrime.Dec D y (fun x => unitEntryRatio u x * y x) u := by
  intro e
  refine ⟨Matrix.diagonal fun i => algebraMap O E (u e i), fun _ => 0, fun i j hij => ?_, fun i => ?_, ?_⟩
  · simp [hij.ne]
  · simp
  · have h1 : (D (L.pl e)).val.map (L.τ e) = Matrix.diagonal fun i => algebraMap O E (u e i) := by
      ext a b
      simp only [Matrix.map_apply, hD, Matrix.diagonal_apply]
      split_ifs <;> simp [*]
    rw [h1]
    ext a b
    rw [Matrix.mul_diagonal, Matrix.diagonal_mul]
    rcases lt_trichotomy a b with hab | rfl | hab
    · rw [UpperLowerDecomposition.uni_up (algebraMap O E) (fun x => y (e, x)) ⟨(a, b), hab⟩,
        UpperLowerDecomposition.uni_up (algebraMap O E) (fun x => unitEntryRatio u (e, x) * y (e, x)) ⟨(a, b), hab⟩]
      simp only [unitEntryRatio, map_mul, Units.val_mul]
      have : algebraMap O E ((u e b)⁻¹ : Oˣ) * algebraMap O E (u e b) = 1 := by
        rw [← map_mul, Units.inv_mul, map_one]
      linear_combination (-(algebraMap O E (u e a) * algebraMap O E (y (e, ⟨(a, b), hab⟩)))) * this
    · rw [UpperLowerDecomposition.uni_one, UpperLowerDecomposition.uni_one, mul_comm]
    · rw [UpperLowerDecomposition.uni_low _ _ _ _ hab, UpperLowerDecomposition.uni_low _ _ _ _ hab, zero_mul, mul_zero]

theorem decDiag_uniq (hi : Function.Injective (algebraMap O E)) (D : L.G N) (dd : ∀ v, Fin N → L.K v) (u : L.Emb → Fin N → Oˣ)
    (hD : ∀ v i j, (D v).val i j = if i = j then dd v i else 0)
    (hu : ∀ e i, algebraMap O E (u e i) = L.τ e (dd (L.pl e) i)) (y y' : L.Var N → O) (u' : L.Emb → Fin N → Oˣ)
    (h : LocalDataAtPrime.Dec D y y' u') : u' = u ∧ y' = fun x => unitEntryRatio u x * y x := by
  obtain ⟨e1, e2⟩ := UpperLowerDecomposition.decRel hi D D (fun _ _ => 1) (fun _ _ => one_ne_zero) (fun e a b => by rw [mul_one, one_mul])
    y y y' (fun x => unitEntryRatio u x * y x) u' u (fun x => by rw [mul_one, one_mul]) h (decDiag D dd u hD hu y)
  exact ⟨e1, funext fun x => hi (by simpa using (e2 x).symm)⟩
end dec

theorem kapSplit {O ι κ : Type} [CommRing O] [Fintype ι] [Fintype κ] (u : ι → κ → Oˣ) (β η : ι → κ → ℤ) (n : ℕ) :
    (∏ e, ∏ i, u e i ^ (β e i + n * η e i) : Oˣ) = (∏ e, ∏ i, u e i ^ β e i) * (∏ e, ∏ i, u e i ^ η e i) ^ n := by
  rw [← Finset.prod_pow, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun e _ => ?_
  rw [← Finset.prod_pow, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [zpow_add, mul_comm (n : ℤ), zpow_mul, zpow_natCast]
end DiagonalUnitDecomposition
end IntegralDuality
end
end
section

open ChangeOfWeight Filter MvPolynomial IsLocalRing
open scoped Classical Matrix

set_option linter.unusedVariables false
noncomputable section
namespace Classicality
open IntegralDuality.DiagonalUnitDecomposition in
theorem diagonalUnitsOnMonomials_holds : T.DiagonalUnitsOnMonomials := by
  intro p _ O E _ _ _ _ _ _ _ ϖ L hO N C Δ β η 𝔞 hP hPI D dd u hD hu
  have hi : Function.Injective (algebraMap O E) := by
    have := hO.frac
    exact IsFractionRing.injective O E
  have hId := hPI p O E ϖ L hO
  have evC : ∀ (ev : PowerSeries O →ₐ[O] O) (a : O), ev (PowerSeries.C a) = a := fun ev a => ev.commutes a
  have key : ∀ (y : L.Var N → O) (ev : PowerSeries O →ₐ[O] O) (r : ℕ), ev PowerSeries.X = p * r →
      ∀ (j : L.MonomialExponent N) (R : ℕ) (S : Finset (L.MonomialExponent N)), (∀ l, LocalDataAtPrime.deg l ≤ LocalDataAtPrime.deg j + C * R → l ∈ S) →
      ϖ ^ R ∣ ∑ l ∈ S, ev (𝔞.a D j l) * (l.prod fun x k => y x ^ k) -
        ((∏ e, ∏ i, u e i ^ (β e i + p * r * η e i) : Oˣ) : O) * j.prod fun x k => (unitEntryRatio u x * y x) ^ k := by
    intro y ev r hr j R S hS
    obtain ⟨y', u', hd, hf⟩ := hP D y
    obtain ⟨rfl, rfl⟩ := decDiag_uniq hi D dd u hD hu y y' u' hd
    exact hf ev r hr j R S hS
  have hItp : ∀ (ev : PowerSeries O →ₐ[O] O) (r : ℕ), ev PowerSeries.X = p * r →
      ev (𝔞.a D 0 0) = ((∏ e, ∏ i, u e i ^ (β e i + p * r * η e i) : Oˣ) : O) := by
    intro ev r hr
    refine sub_eq_zero.1 (eq_zero_of_pows hO.irr _ fun R => ?_)
    have h0 : (0 : L.MonomialExponent N) ∈ (𝔞.fin (LocalDataAtPrime.deg (0 : L.MonomialExponent N) + C * R)).toFinset := by simp
    have g := key (fun _ => 0) ev r hr 0 R (𝔞.fin (LocalDataAtPrime.deg (0 : L.MonomialExponent N) + C * R)).toFinset (fun l hl => by simpa using hl)
    simp only [prodZeroPow, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', h0, if_true, Finsupp.prod_zero_index] at g
    exact g
  refine ⟨fun j l => ?_, fun ev r hr => ?_⟩
  · have hc := hId (L.Var N) (fun l => 𝔞.a D j l - if j = l then
        PowerSeries.C ((j.prod fun x k => ((u x.1 x.2.1.1 * (u x.1 x.2.1.2)⁻¹ : Oˣ) : O) ^ k)) * 𝔞.a D 0 0 else 0)
      (fun R => ?_) (fun y ev r hr R => ?_) l
    · exact sub_eq_zero.1 hc
    · refine (𝔞.fin (LocalDataAtPrime.deg j + C * R)).subset fun l hl => ?_
      by_contra hc
      simp only [Set.mem_ofPred_eq] at hc hl
      have hlj : j ≠ l := by rintro rfl; omega
      rw [if_neg hlj, sub_zero] at hl
      exact hl (𝔞.bnd D j l R (by omega))
    · refine ⟨(𝔞.fin (LocalDataAtPrime.deg j + C * R)).toFinset, fun S hS => ?_⟩
      have hS' : ∀ l, LocalDataAtPrime.deg l ≤ LocalDataAtPrime.deg j + C * R → l ∈ S := fun l hl => hS (by simpa using hl)
      have hjS : j ∈ S := hS' j (by omega)
      have g := key y ev r hr j R S hS'
      have hm := Classicality.UpperLowerDecomposition.mono_mul (unitEntryRatio u) y j
      simp only [Classicality.UpperLowerDecomposition.mono] at hm
      convert g using 1
      simp only [map_sub, sub_mul, Finset.sum_sub_distrib]
      congr 1
      rw [Finset.sum_eq_single j (fun b _ hb => by rw [if_neg (Ne.symm hb), map_zero, zero_mul]) (fun h => absurd hjS h),
        if_pos rfl, map_mul, evC, hItp ev r hr, hm]
      simp only [unitEntryRatio]
      ring
  · have := kapSplit u β η (p * r)
    push_cast at this
    rw [hItp ev r hr, this, Units.val_mul, Units.val_pow_eq_pow_val]
end Classicality

end
end
section

open ChangeOfWeight CategoryTheory Classicality
open scoped Classical

set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace IntegralDuality.SectionFunctorData
variable {A R Γ 𝒢 σ H 𝒰 Z V : Type} [CommRing A] [CommRing R] [Group Γ] [Group 𝒢] [Group H] [Group 𝒰]
  [MulAction H Z] [MulAction Γ Z] [MulAction 𝒰 Z] [AddCommGroup V]

structure SectionFunctor (P : HeckeMonoidDatum Γ 𝒢 σ) (F : ModuleCat.{0} A ⥤ Rep.{0} R Γ) (a : FiniteCoefficientModule A P.Δ) (θ : P.Δ →* AddMonoid.End V)
    (K' : Subgroup H) (e : FX P F a →+ (Z → V)) : Prop where
  inj : Function.Injective e
  rng : ∀ φ, φ ∈ Set.range e ↔ (∀ k ∈ K', ∀ z, φ (k • z) = φ z) ∧ ∀ (u : 𝒰) z, φ (u • z) = φ z
  nat : ∀ d x z, e (fm F (a.act d) x) z = θ d (e x z)
  act : ∀ γ x z, e ((F.obj (ModuleCat.of A a.X)).ρ γ x) z = e x (γ⁻¹ • z)

structure IsCommutingSection (P : HeckeMonoidDatum Γ 𝒢 σ) (jH : H →* 𝒢) (jz : Z → 𝒢) (ju : 𝒰 →* 𝒢) (K' : Subgroup H) (sp : 𝒢 →* H) : Prop where
  iot : ∀ (γ : Γ) (z : Z), jz (γ • z) = P.ι γ * jz z
  jzH : ∀ (h : H) (z : Z), jz (h • z) = jz z * (jH h)⁻¹
  jzU : ∀ (u : 𝒰) (z : Z), jz (u • z) = ju u * jz z
  sec : ∀ y, jH (sp y) = y
  spK : ∀ y, sp y ∈ K'
  cm : ∀ y g, jH g = 1 → Commute (sp y) g
  cUH : ∀ (u : 𝒰) (h : H) (z : Z), u • h • z = h • u • z
  dec : ∀ (u : 𝒰) (z : Z), ∃ u' : 𝒰, ju u' = 1 ∧ ∃ h ∈ K', u • z = u' • h • z

variable {P : HeckeMonoidDatum Γ 𝒢 σ} {F : ModuleCat.{0} A ⥤ Rep.{0} R Γ} {a : FiniteCoefficientModule A P.Δ}

def gFun (e : FX P F a →+ (Z → V)) (jz : Z → 𝒢) : (indRep P F a).V →+ (Z → V) where
  toFun f z := e ((show IndS P F a from f).1 (jz z)) z
  map_zero' := funext fun z => by
    show e (0 : FX P F a) z = 0
    rw [map_zero]; rfl
  map_add' f f' := funext fun z => by
    show e ((show IndS P F a from f).1 (jz z) + (show IndS P F a from f').1 (jz z)) z = _
    rw [map_add]; rfl

theorem G_apply (e : FX P F a →+ (Z → V)) (jz : Z → 𝒢) (f : (indRep P F a).V) (z : Z) :
    gFun e jz f z = e ((show IndS P F a from f).1 (jz z)) z := rfl

def ptAt (sp : 𝒢 →* H) (jz : Z → 𝒢) (x : 𝒢) (z : Z) : Z := (sp ((jz z)⁻¹ * x))⁻¹ • z

theorem th_one (θ : P.Δ →* AddMonoid.End V) (d : P.Δ) (h : (d : 𝒢) = 1) (v : V) : θ d v = v := by
  rw [show d = 1 from Subtype.ext h, map_one]; rfl

theorem th_inv (θ : P.Δ →* AddMonoid.End V) (d d' : P.Δ) (h : (d : 𝒢) * d' = 1) (v : V) : θ d (θ d' v) = v := by
  show (θ d * θ d') v = v
  rw [← map_mul, show d * d' = 1 from Subtype.ext h, map_one]; rfl

variable {θ : P.Δ →* AddMonoid.End V} {K' K : Subgroup H} {e : FX P F a →+ (Z → V)} {jH : H →* 𝒢} {jz : Z → 𝒢}
  {ju : 𝒰 →* 𝒢} {sp : 𝒢 →* H}

theorem jz_ptAt (hs : IsCommutingSection P jH jz ju K' sp) (x : 𝒢) (z : Z) : jz (ptAt sp jz x z) = x := by
  rw [ptAt, hs.jzH, map_inv, inv_inv, hs.sec, mul_inv_cancel_left]

theorem e_K' (he : SectionFunctor (𝒰 := 𝒰) P F a θ K' e) (v : FX P F a) {k : H} (hk : k ∈ K') (z : Z) : e v (k • z) = e v z :=
  ((he.rng _).1 ⟨v, rfl⟩).1 k hk z

theorem sectionFunctor_aux (he : SectionFunctor (𝒰 := 𝒰) P F a θ K' e) (v : FX P F a) (u : 𝒰) (z : Z) : e v (u • z) = e v z :=
  ((he.rng _).1 ⟨v, rfl⟩).2 u z

theorem G_inj (he : SectionFunctor (𝒰 := 𝒰) P F a θ K' e) (hs : IsCommutingSection P jH jz ju K' sp) : Function.Injective (gFun e jz) := by
  intro f f' h
  have key : ∀ x z, e ((show IndS P F a from f).1 x) z = e ((show IndS P F a from f').1 x) z := fun x z => by
    have h1 := congrFun h (ptAt sp jz x z)
    rw [G_apply, G_apply, jz_ptAt hs] at h1
    rwa [ptAt, e_K' he _ (inv_mem (hs.spK _)), e_K' he _ (inv_mem (hs.spK _))] at h1
  exact Subtype.ext (funext fun x => he.inj (funext fun z => key x z))

theorem G_act (he : SectionFunctor (𝒰 := 𝒰) P F a θ K' e) (hs : IsCommutingSection P jH jz ju K' sp) (γ : Γ) (f : (indRep P F a).V) (z : Z) :
    gFun e jz ((indRep P F a).ρ γ f) z = gFun e jz f (γ⁻¹ • z) := by
  rw [G_apply, G_apply]
  show e ((F.obj (ModuleCat.of A a.X)).ρ γ ((show IndS P F a from f).1 (P.ι γ⁻¹ * jz z))) z = _
  rw [he.act, hs.iot]
theorem psi_K (hs : IsCommutingSection P jH jz ju K' sp) (hK : ∀ h, h ∈ K ↔ h ∈ K' ∧ jH h ∈ P.K) {φ : Z → V}
    (hφK : ∀ k (hk : k ∈ K) z, φ (k • z) = θ ⟨jH k, P.le _ ((hK k).1 hk).2⟩ (φ z)) (x : 𝒢) {k : H} (hk : k ∈ K') (z : Z) :
    φ (ptAt sp jz x (k • z)) = φ (ptAt sp jz x z) := by
  have hk0 : jH ((sp (jH k))⁻¹ * k) = 1 := by rw [map_mul, map_inv, hs.sec, inv_mul_cancel]
  have hmem : (sp (jH k))⁻¹ * k ∈ K := (hK _).2 ⟨mul_mem (inv_mem (hs.spK _)) hk, by rw [hk0]; exact one_mem _⟩
  have hc := ((hs.cm ((jz z)⁻¹ * x) _ hk0).inv_left).eq
  have heq : ptAt sp jz x (k • z) = ((sp (jH k))⁻¹ * k) • ptAt sp jz x z := by
    rw [ptAt, ptAt, hs.jzH, smul_smul, smul_smul, mul_inv_rev, inv_inv, mul_assoc, map_mul, mul_inv_rev, mul_assoc, hc, mul_assoc]
  rw [heq, hφK _ hmem, th_one]
  exact hk0

theorem psi_U (hs : IsCommutingSection P jH jz ju K' sp) (hK : ∀ h, h ∈ K ↔ h ∈ K' ∧ jH h ∈ P.K) {φ : Z → V}
    (hφK : ∀ k (hk : k ∈ K) z, φ (k • z) = θ ⟨jH k, P.le _ ((hK k).1 hk).2⟩ (φ z))
    (hφU : ∀ u : 𝒰, ju u = 1 → ∀ z, φ (u • z) = φ z) (x : 𝒢) (u : 𝒰) (z : Z) :
    φ (ptAt sp jz x (u • z)) = φ (ptAt sp jz x z) := by
  have hk₁K : (sp ((jz (u • z))⁻¹ * x))⁻¹ * sp ((jz z)⁻¹ * x) ∈ K' := mul_mem (inv_mem (hs.spK _)) (hs.spK _)
  have e1 : ptAt sp jz x (u • z) = u • ((sp ((jz (u • z))⁻¹ * x))⁻¹ * sp ((jz z)⁻¹ * x)) • ptAt sp jz x z := by
    rw [ptAt, ptAt, smul_smul, mul_inv_cancel_right, hs.cUH]
  obtain ⟨u', hu', h, hh, e2⟩ := hs.dec u (((sp ((jz (u • z))⁻¹ * x))⁻¹ * sp ((jz z)⁻¹ * x)) • ptAt sp jz x z)
  have hj : jH (h * ((sp ((jz (u • z))⁻¹ * x))⁻¹ * sp ((jz z)⁻¹ * x))) = 1 := by
    have h1 := jz_ptAt hs x (u • z)
    rw [e1, e2, hs.jzU, hu', one_mul, hs.jzH, hs.jzH, jz_ptAt hs, mul_assoc] at h1
    have h2 := mul_left_cancel (h1.trans (mul_one x).symm)
    rw [← mul_inv_rev, inv_eq_one] at h2
    rw [map_mul]; exact h2
  have hmem : h * ((sp ((jz (u • z))⁻¹ * x))⁻¹ * sp ((jz z)⁻¹ * x)) ∈ K :=
    (hK _).2 ⟨mul_mem hh hk₁K, by rw [hj]; exact one_mem _⟩
  rw [e1, e2, hφU u' hu', smul_smul, hφK _ hmem, th_one]
  exact hj

theorem G_rng (he : SectionFunctor (𝒰 := 𝒰) P F a θ K' e) (hs : IsCommutingSection P jH jz ju K' sp) (hK : ∀ h, h ∈ K ↔ h ∈ K' ∧ jH h ∈ P.K)
    (φ : Z → V) : φ ∈ Set.range (gFun e jz) ↔ (∀ k (hk : k ∈ K) z, φ (k • z) = θ ⟨jH k, P.le _ ((hK k).1 hk).2⟩ (φ z)) ∧
      ∀ u : 𝒰, ju u = 1 → ∀ z, φ (u • z) = φ z := by
  constructor
  · rintro ⟨f, rfl⟩
    refine ⟨fun k hk z => ?_, fun u hu z => ?_⟩
    · have hk' := (hK k).1 hk
      rw [G_apply, G_apply, hs.jzH, e_K' he _ hk'.1, ← he.nat]
      have := (show IndS P F a from f).2 (jH k) hk'.2 (jz z * (jH k)⁻¹)
      rw [inv_mul_cancel_right] at this
      rw [← this]
    · rw [G_apply, G_apply, hs.jzU, hu, one_mul, sectionFunctor_aux he]
  · rintro ⟨hφK, hφU⟩
    have hψ : ∀ x, (fun z => φ (ptAt sp jz x z)) ∈ Set.range e := fun x =>
      (he.rng _).2 ⟨fun k hk z => psi_K hs hK hφK x hk z, fun u z => psi_U hs hK hφK hφU x u z⟩
    choose v hv using hψ
    have hvI : ∀ k (hk : k ∈ P.K) x, fm F (a.act ⟨k, P.le k hk⟩) (v (x * k)) = v x := fun k hk x => he.inj (funext fun z => by
      have hmem : (sp k)⁻¹ ∈ K := (hK _).2 ⟨inv_mem (hs.spK k), by rw [map_inv, hs.sec]; exact inv_mem hk⟩
      have hpt : ptAt sp jz (x * k) z = (sp k)⁻¹ • ptAt sp jz x z := by
        rw [ptAt, ptAt, smul_smul, ← mul_inv_rev, ← map_mul, mul_assoc]
      rw [he.nat, hv, hv]
      dsimp only
      rw [hpt, hφK _ hmem, th_inv]
      show k * jH (sp k)⁻¹ = 1
      rw [map_inv, hs.sec, mul_inv_cancel])
    refine ⟨(show (indRep P F a).V from (⟨v, fun k hk x => hvI k hk x⟩ : IndS P F a)), funext fun z => ?_⟩
    show e (v (jz z)) z = φ z
    rw [hv]; dsimp only; rw [ptAt, inv_mul_cancel, map_one, inv_one, one_smul]
abbrev punitTrivialMulAction (Z : Type) : MulAction PUnit Z where
  smul _ z := z
  one_smul _ := rfl
  mul_smul _ _ _ := rfl

attribute [local instance] punitTrivialMulAction in
theorem isCommutingSection_punit (hs : IsCommutingSection (𝒰 := 𝒰) P jH jz ju K' sp) : IsCommutingSection (𝒰 := PUnit) P jH jz 1 K' sp where
  iot := hs.iot
  jzH := hs.jzH
  jzU u z := (one_mul _).symm
  sec := hs.sec
  spK := hs.spK
  cm := hs.cm
  cUH u h z := rfl
  dec u z := ⟨1, rfl, 1, one_mem _, (one_smul H z).symm⟩
end IntegralDuality.SectionFunctorData
end
end
section

open ChangeOfWeight CategoryTheory Classicality
open scoped Classical

set_option linter.unusedVariables false
noncomputable section
namespace IntegralDuality.PrimePowerQuotientFinite

theorem card_eq_pow_of_forall_prime_divisible {G : Type} [Group G] [Finite G] {l : ℕ} (hdiv : ∀ p : ℕ, p.Prime → p ≠ l → ∀ g : G, ∃ h : G, h ^ p = g) :
    ∃ e : ℕ, Nat.card G = l ^ e := by
  refine ⟨_, Nat.eq_prime_pow_of_unique_prime_dvd Nat.card_pos.ne' fun {p} hp hdvd => ?_⟩
  by_contra hne
  have := Fact.mk hp
  obtain ⟨g, hg⟩ := exists_prime_orderOf_dvd_card' p hdvd
  have hinj : Function.Injective fun h : G => h ^ p := Finite.injective_iff_surjective.2 fun g => hdiv p hp hne g
  have h1 : g = 1 := hinj (by
    show g ^ p = 1 ^ p
    rw [← hg, pow_orderOf_eq_one, one_pow])
  rw [h1, orderOf_one] at hg
  exact hp.one_lt.ne hg

theorem exists_subgroup_trivial_card_quotient_eq_pow {G k V : Type} [Group G] [CommRing k] [AddCommGroup V] [Module k V] [Finite V] {l : ℕ}
    (ρ : G →* (V →ₗ[k] V)) (hdiv : ∀ p : ℕ, p.Prime → p ≠ l → ∀ c : G, ∃ d : G, d ^ p = c) :
    ∃ N : Subgroup G, (∀ x ∈ N, ρ x = 1) ∧ ∃ e, Nat.card (G ⧸ N) = l ^ e := by
  refine ⟨ρ.toHomUnits.ker, fun x hx => congrArg Units.val (MonoidHom.mem_ker.1 hx), ?_⟩
  have : Finite (V →ₗ[k] V) := Finite.of_injective (fun f : V →ₗ[k] V => (f : V → V)) DFunLike.coe_injective
  have : Finite (V →ₗ[k] V)ˣ := Finite.of_injective _ Units.val_injective
  have : Finite (G ⧸ ρ.toHomUnits.ker) := Finite.of_equiv _ (QuotientGroup.quotientKerEquivRange ρ.toHomUnits).symm.toEquiv
  refine card_eq_pow_of_forall_prime_divisible fun p hp hne q => ?_
  obtain ⟨c, rfl⟩ := QuotientGroup.mk_surjective q
  obtain ⟨d, hd⟩ := hdiv p hp hne c
  exact ⟨QuotientGroup.mk d, by rw [← QuotientGroup.mk_pow, hd]⟩

theorem quot_lpow' {Γ k V : Type} [Group Γ] [CommRing k] [AddCommGroup V] [Module k V] [Finite V] {l : ℕ} (Λ₁ : Subgroup Γ)
    (ρ : Λ₁ →* (V →ₗ[k] V)) (hdiv : ∀ p : ℕ, p.Prime → p ≠ l → ∀ c ∈ Λ₁, ∃ d ∈ Λ₁, d ^ p = c) :
    ∃ N : Subgroup Λ₁, (∀ x ∈ N, ρ x = 1) ∧ ∃ e, Nat.card (Λ₁ ⧸ N) = l ^ e :=
  exists_subgroup_trivial_card_quotient_eq_pow ρ fun p hp hne c => by
    obtain ⟨d, hd, e⟩ := hdiv p hp hne c.1 c.2
    exact ⟨⟨d, hd⟩, Subtype.ext (by rw [Subgroup.coe_pow]; exact e)⟩

def wRep {G V : Type} [Group G] [AddCommGroup V] (l : ℕ) [NeZero l] (hl : ∀ v : V, l • v = 0) (θ : G →* AddMonoid.End V) :
    Rep.{0} (ZMod l) G :=
  letI := AddCommGroup.zmodModule hl
  Rep.of
    { toFun := fun g => (θ g).toZModLinearMap l
      map_one' := LinearMap.ext fun v => by
        show θ 1 v = v
        rw [map_one]; rfl
      map_mul' := fun g h => LinearMap.ext fun v => by
        show θ (g * h) v = θ g (θ h v)
        rw [map_mul]; rfl }

theorem wRep_apply {G V : Type} [Group G] [AddCommGroup V] (l : ℕ) [NeZero l] (hl : ∀ v : V, l • v = 0)
    (θ : G →* AddMonoid.End V) (g : G) (v : V) : (wRep l hl θ).ρ g v = θ g v := rfl

theorem quo_l {A : Type} [CommRing A] {X : Type} [AddCommGroup X] [Module A X] (I : Ideal A) (l : ℕ)
    (hl : ∀ v : X, (l : A) • v = 0) (v : X ⧸ (I • ⊤ : Submodule A X)) : l • v = 0 := by
  obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective (I • ⊤ : Submodule A X) v
  have h := map_nsmul (Submodule.mkQ (I • ⊤ : Submodule A X)) l x
  rw [Submodule.mkQ_apply, Submodule.mkQ_apply] at h
  rw [← h, ← Nat.cast_smul_eq_nsmul A, hl, Submodule.Quotient.mk_zero]

theorem red_l {A : Type} [CommRing A] {X : Type} [AddCommGroup X] [Module A X] (I : Ideal A) (l : ℕ)
    (hl : ∀ v : X, (l : A) • v = 0) (v : (moduleReductionFunctor I).obj (ModuleCat.of A X)) : l • v = 0 :=
  quo_l I l hl v

theorem red_fin {A : Type} [CommRing A] {X : Type} [AddCommGroup X] [Module A X] [Finite X] (I : Ideal A) :
    Finite ((moduleReductionFunctor I).obj (ModuleCat.of A X)) :=
  Finite.of_surjective _ (Submodule.mkQ_surjective (I • ⊤ : Submodule A X))
end IntegralDuality.PrimePowerQuotientFinite
end
end
section

set_option synthInstance.maxHeartbeats 100000
noncomputable section
namespace IntegralDuality
namespace LimitAnnihilatorEquality
open ChangeOfWeight ChangeOfWeight.Pk

section
variable {A : Type} [CommRing A] {Δ : Type} [Monoid Δ] {Tp : Type} [One Tp] {U : Ultrafilter ℕ}
  (𝔇 : PatchedFunctor A Δ Tp U) (M : ProfiniteCoefficientModule A Δ)

def opF (k : ℕ) : OpenStableSubmodule M := ⟨M.F k, ⟨k, le_rfl⟩, fun δ v hv => M.stab k δ v hv⟩

theorem qW_opF_eq_q (k : ℕ) : finiteQuotientModule M (opF M k) = M.q k := rfl

theorem tr_eq (k : ℕ) (h : opF M (k + 1) ≤ opF M k) : qHom M h = M.tr k := rfl

def restrictToLimit (j : ℕ) : klSub0 𝔇 M j →ₗ[∀ n, 𝔇.H n] 𝔇.PatchedCohomologyLimit M j where
  toFun x := ⟨fun k => x.1 (opF M k), fun k => by
    have := x.2 (opF M (k + 1)) (opF M k) (M.anti (Nat.le_succ k))
    exact this⟩
  map_add' x y := rfl
  map_smul' c x := rfl

end

section
variable {A : Type} [CommRing A] {Δ : Type} [Monoid Δ] {Tp : Type} [One Tp] {U : Ultrafilter ℕ}
  (𝔇 : PatchedFunctor A Δ Tp U) (M : ProfiniteCoefficientModule A Δ)

theorem qHom_comp {W W' W'' : OpenStableSubmodule M} (h1 : W ≤ W') (h2 : W' ≤ W'') :
    (qHom M h2).comp (qHom M h1) = qHom M (h1.trans h2) :=
  Subtype.ext (LinearMap.ext fun v => by induction v using Submodule.Quotient.induction_on; rfl)

def yv (j : ℕ) (y : 𝔇.PatchedCohomologyLimit M j) (k : ℕ) : PlainCohomologyUltraproduct 𝔇 (finiteQuotientModule M (opF M k)) j := y.1 k

theorem lim_add (j : ℕ) (y : 𝔇.PatchedCohomologyLimit M j) (k d : ℕ) (h : opF M (k + d) ≤ opF M k) :
    plainUltraproductMap 𝔇 (qHom M h) j (yv 𝔇 M j y (k + d)) = yv 𝔇 M j y k := by
  induction d with
  | zero => exact plainUltraproductMap_id 𝔇 _ (fun v => by induction v using Submodule.Quotient.induction_on; rfl) j _
  | succ d ih =>
    have h1 : opF M (k + (d + 1)) ≤ opF M (k + d) := M.anti (by omega)
    have h2 : opF M (k + d) ≤ opF M k := M.anti (by omega)
    rw [← qHom_comp M h1 h2, plainUltraproductMap_comp]
    have hy : plainUltraproductMap 𝔇 (qHom M h1) j (yv 𝔇 M j y (k + d + 1)) = yv 𝔇 M j y (k + d) := y.2 (k + d)
    exact (congrArg (plainUltraproductMap 𝔇 (qHom M h2) j) hy).trans (ih h2)

theorem lim_le (j : ℕ) (y : 𝔇.PatchedCohomologyLimit M j) {k k' : ℕ} (h : opF M k' ≤ opF M k) (hk : k ≤ k') :
    plainUltraproductMap 𝔇 (qHom M h) j (yv 𝔇 M j y k') = yv 𝔇 M j y k := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hk
  exact lim_add 𝔇 M j y k d h

theorem restrictToLimit_injective (j : ℕ) : Function.Injective (restrictToLimit 𝔇 M j) := by
  intro x y hxy
  refine Subtype.ext (funext fun W => ?_)
  obtain ⟨i, hi⟩ := W.2.1
  have h0 : x.1 (opF M i) = y.1 (opF M i) := congrFun (congrArg Subtype.val hxy) i
  rw [← x.2 (opF M i) W hi, ← y.2 (opF M i) W hi, h0]

def limitExtensionValue (j : ℕ) (y : 𝔇.PatchedCohomologyLimit M j) (W : OpenStableSubmodule M) : UPr U 𝔇.H (fun n => (𝔇.D n (finiteQuotientModule M W)).H j) :=
  plainUltraproductMap 𝔇 (qHom M (show opF M W.2.1.choose ≤ W from W.2.1.choose_spec)) j (yv 𝔇 M j y W.2.1.choose)

theorem plainUltraproductMap_eq_limitExtensionValue (j : ℕ) (y : 𝔇.PatchedCohomologyLimit M j) (W : OpenStableSubmodule M) (i : ℕ) (hi : opF M i ≤ W) :
    plainUltraproductMap 𝔇 (qHom M hi) j (yv 𝔇 M j y i) = limitExtensionValue 𝔇 M j y W := by
  set c := W.2.1.choose
  have hc : opF M c ≤ W := W.2.1.choose_spec
  have e1 : opF M (max i c) ≤ opF M i := M.anti (le_max_left _ _)
  have e2 : opF M (max i c) ≤ opF M c := M.anti (le_max_right _ _)
  unfold limitExtensionValue
  rw [← lim_le 𝔇 M j y e1 (le_max_left _ _), ← lim_le 𝔇 M j y e2 (le_max_right _ _), ← plainUltraproductMap_comp,
    ← plainUltraproductMap_comp, qHom_comp, qHom_comp]

def ext (j : ℕ) (y : 𝔇.PatchedCohomologyLimit M j) : klSub0 𝔇 M j :=
  ⟨limitExtensionValue 𝔇 M j y, fun W W' h => by
    unfold limitExtensionValue
    rw [← plainUltraproductMap_comp, qHom_comp]
    exact plainUltraproductMap_eq_limitExtensionValue 𝔇 M j y W' _ _⟩

theorem restrictToLimit_ext (j : ℕ) (y : 𝔇.PatchedCohomologyLimit M j) : restrictToLimit 𝔇 M j (ext 𝔇 M j y) = y := by
  refine Subtype.ext (funext fun k => ?_)
  show limitExtensionValue 𝔇 M j y (opF M k) = yv 𝔇 M j y k
  rw [← plainUltraproductMap_eq_limitExtensionValue 𝔇 M j y (opF M k) k le_rfl]
  exact plainUltraproductMap_id 𝔇 _ (fun v => by induction v using Submodule.Quotient.induction_on; rfl) j _

theorem ann_eq (j : ℕ) : (𝔇.PatchedCohomologyLimit M j).annihilator = (klSub0 𝔇 M j).annihilator := by
  ext r
  rw [Submodule.mem_annihilator, Submodule.mem_annihilator]
  constructor
  · intro h x hx
    have hx' : r • x ∈ klSub0 𝔇 M j := Submodule.smul_mem _ r hx
    have h1 : restrictToLimit 𝔇 M j ⟨r • x, hx'⟩ = 0 := Subtype.ext (h _ (restrictToLimit 𝔇 M j ⟨x, hx⟩).2)
    have := restrictToLimit_injective 𝔇 M j (h1.trans (map_zero (restrictToLimit 𝔇 M j)).symm)
    exact congrArg Subtype.val this
  · intro h y hy
    have h1 := restrictToLimit_ext 𝔇 M j ⟨y, hy⟩
    set x := ext 𝔇 M j ⟨y, hy⟩
    have h2 : r • x.1 = 0 := h _ x.2
    have hx' : r • x.1 ∈ klSub0 𝔇 M j := Submodule.smul_mem _ r x.2
    have h3 : restrictToLimit 𝔇 M j ⟨r • x.1, hx'⟩ = 0 := by
      have : (⟨r • x.1, hx'⟩ : klSub0 𝔇 M j) = 0 := Subtype.ext h2
      rw [this, map_zero]
    have h5 : (restrictToLimit 𝔇 M j ⟨r • x.1, hx'⟩).1 = 0 := congrArg Subtype.val h3
    have h6 : (restrictToLimit 𝔇 M j x).1 = y := congrArg Subtype.val h1
    rw [← h6]
    exact h5
end
end LimitAnnihilatorEquality
end IntegralDuality
end
end
