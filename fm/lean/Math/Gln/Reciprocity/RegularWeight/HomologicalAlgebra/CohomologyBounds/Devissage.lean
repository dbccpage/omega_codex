import Gln.Reciprocity.RegularWeight.Families.Classicality.LiftingCochains
import Gln.Reciprocity.RegularWeight.HeckeAlgebras.TaylorWilesLevel.PatchedHeckeAlgebra
section

open ChangeOfWeight CategoryTheory
open scoped Classical

set_option linter.unusedVariables false
noncomputable section
namespace IntegralDuality
namespace FixedLevelDevissage
open Classicality Classicality.FreeActionCochainLift Classicality.CoefficientFunctorKernelLift Classicality.InducedCochainLift Classicality.CoefficientFunctorMiddleExact

section kill
variable {A X : Type} [CommRing A] [AddCommGroup X] [Module A X]
theorem kill_iff (J : Ideal A) : (J • ⊤ : Submodule A X) = ⊥ ↔ ∀ x ∈ J, ∀ v : X, x • v = 0 := by
  constructor
  · intro h x hx v
    have : x • v ∈ (J • ⊤ : Submodule A X) := Submodule.smul_mem_smul hx trivial
    rw [h] at this
    exact (Submodule.mem_bot A).1 this
  · intro h
    exact eq_bot_iff.2 (Submodule.smul_le.2 fun r hr v _ => (Submodule.mem_bot A).2 (h r hr v))
end kill

section fmod
variable {A Δ : Type} [CommRing A] [Monoid Δ] (a : FiniteCoefficientModule A Δ) (W : Submodule A a.X) (hW : ∀ d, ∀ v ∈ W, a.act d v ∈ W)
def stableSubmodule₂ : FiniteCoefficientModule A Δ where
  X := W
  fin := by have := a.fin; exact Subtype.finite
  act := { toFun := fun d => (a.act d).restrict (hW d)
           map_one' := LinearMap.ext fun w => Subtype.ext (by simp)
           map_mul' := fun d d' => LinearMap.ext fun w => Subtype.ext (by simp) }
def stableQuotient : FiniteCoefficientModule A Δ where
  X := a.X ⧸ W
  fin := by have := a.fin; exact Finite.of_surjective _ (Submodule.mkQ_surjective W)
  act := { toFun := fun d => W.mapQ W (a.act d) (hW d)
           map_one' := LinearMap.ext fun v => by induction v using Submodule.Quotient.induction_on; simp
           map_mul' := fun d d' => LinearMap.ext fun v => by induction v using Submodule.Quotient.induction_on; simp }
def stableSubmoduleIncl : FiniteCoefficientModule.Hom (stableSubmodule₂ a W hW) a := ⟨W.subtype, fun d v => rfl⟩
def stableQuotientMk : FiniteCoefficientModule.Hom a (stableQuotient a W hW) := ⟨W.mkQ, fun d v => rfl⟩
end fmod

section cpx
variable {S : Type} [CommRing S]
theorem hcMid {X Y Z : NonnegCochainComplex S} (a : NonnegCochainMap X Y) (b : NonnegCochainMap Y Z) (ha : ∀ j, Function.Injective (a.f j))
    (hb : ∀ j, Function.Surjective (b.f j)) (hab : ∀ j v, b.f j v = 0 → ∃ w, a.f j w = v) (j : ℕ)
    (y : ComplexCohomology Y j) (hy : hm b j y = 0) : ∃ x, hm a j x = y := by
  obtain ⟨⟨z, hz⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ y
  have hz' : Y.d j z = 0 := hz
  have h1 : b.f j z ∈ Z.B j :=
    (Submodule.Quotient.mk_eq_zero ((Z.B j).submoduleOf (LinearMap.ker (Z.d j)))).1 hy
  have key : ∀ w : X.X j, a.f j w = z → ∃ x, hm a j x = Submodule.Quotient.mk ⟨z, hz⟩ := fun w hw => by
    have hw' : X.d j w = 0 := ha (j + 1) (by rw [map_zero, a.comm, hw]; exact hz')
    exact ⟨Submodule.Quotient.mk ⟨w, LinearMap.mem_ker.2 hw'⟩, congrArg Submodule.Quotient.mk (Subtype.ext hw)⟩
  cases j with
  | zero =>
    have : b.f 0 z = 0 := (Submodule.mem_bot S).1 h1
    obtain ⟨w, hw⟩ := hab 0 z this
    exact key w hw
  | succ k =>
    obtain ⟨c, hc⟩ := LinearMap.mem_range.1 h1
    obtain ⟨c', rfl⟩ := hb k c
    have h2 : b.f (k + 1) (z - Y.d k c') = 0 := by rw [map_sub, b.comm, hc, sub_self]
    obtain ⟨w, hw⟩ := hab _ _ h2
    have hw' : X.d (k + 1) w = 0 := ha (k + 2) (by rw [map_zero, a.comm, hw, map_sub, Y.dd, sub_zero]; exact hz')
    refine ⟨Submodule.Quotient.mk ⟨w, LinearMap.mem_ker.2 hw'⟩,
      (Submodule.Quotient.eq ((Y.B (k + 1)).submoduleOf (LinearMap.ker (Y.d (k + 1))))).2 ?_⟩
    show a.f (k + 1) w - z ∈ Y.B (k + 1)
    rw [hw, sub_sub_cancel_left]
    exact LinearMap.mem_range.2 ⟨-c', by rw [map_neg]⟩

theorem subMid {X Y Z : NonnegCochainComplex S} (a : NonnegCochainMap X Y) (b : NonnegCochainMap Y Z) (ha : ∀ j, Function.Injective (a.f j))
    (hb : ∀ j, Function.Surjective (b.f j)) (hab : ∀ j v, b.f j v = 0 → ∃ w, a.f j w = v) (j : ℕ)
    (hX : Subsingleton (ComplexCohomology X j)) (hZ : Subsingleton (ComplexCohomology Z j)) : Subsingleton (ComplexCohomology Y j) := by
  refine ⟨fun y y' => ?_⟩
  have e : ∀ y : ComplexCohomology Y j, y = 0 := fun y => by
    obtain ⟨x, rfl⟩ := hcMid a b ha hb hab j y (Subsingleton.elim _ _)
    rw [Subsingleton.elim x 0, map_zero]
  rw [e y, e y']
end cpx

section lev
variable {A Γ 𝒢 σ Y : Type} [CommRing A] [Group Γ] [Group 𝒢] [MulAction Γ Y] {U : Ultrafilter ℕ} {R : ℕ → Type}
  [∀ n, CommRing (R n)] (𝒳 : PrimeToPFunctor A Γ U R) (P : HeckeMonoidDatum Γ 𝒢 σ) (𝒜 ℬ : IntegralDuality.InvariantDownwardFamily Γ Y) (n : ℕ)

theorem levelFunctorMap_id_apply {X : Type} [AddCommGroup X] [Module A X] (v) : fm (𝒳.F n) (LinearMap.id : X →ₗ[A] X) v = v := by
  show ((𝒳.F n).map (𝟙 (ModuleCat.of A X))).hom v = v
  rw [(𝒳.F n).map_id]; rfl

theorem coefficientChangeMap_injective {a b : FiniteCoefficientModule A P.Δ} (f : FiniteCoefficientModule.Hom a b) (hb : IsFiniteKilledByIdealPow 𝒳 n b.X) (hf : Function.Injective f.1) (j : ℕ) :
    Function.Injective ((coefficientChangeMap 𝒜 ℬ (indMap P (𝒳.F n) f)).f j) := by
  intro c c' h
  refine Subtype.ext (funext fun y => ind_ext P (𝒳.F n) _ _ fun g => ex_inj 𝒳 n f.1 hb hf ?_)
  have h' := congrArg (fun w => (show IntegralDuality.coch 𝒜.fr ℬ.fr (indRep P (𝒳.F n) b) j from w).1 y) h
  simp only at h'
  rw [coefficientChangeMap_val 𝒜 ℬ (indMap P (𝒳.F n) f) j c y, coefficientChangeMap_val 𝒜 ℬ (indMap P (𝒳.F n) f) j c' y] at h'
  exact congrArg (fun w => (show IndS P (𝒳.F n) b from w).1 g) h'

theorem induced_cochainMap_surjective {b c : FiniteCoefficientModule A P.Δ} (g : FiniteCoefficientModule.Hom b c) (hb : IsFiniteKilledByIdealPow 𝒳 n b.X) (hs : Function.Surjective g.1) (j : ℕ) :
    Function.Surjective ((coefficientChangeMap 𝒜 ℬ (indMap P (𝒳.F n) g)).f j) := fun v =>
  ci_lift 𝒜 ℬ P (𝒳.F n) g (indMap P (𝒳.F n) g) (fun _ _ => rfl) j v fun y g' => ex_surj 𝒳 n g.1 hb hs _

theorem cyMid {a b c : FiniteCoefficientModule A P.Δ} (f : FiniteCoefficientModule.Hom a b) (g : FiniteCoefficientModule.Hom b c) (ha : IsFiniteKilledByIdealPow 𝒳 n a.X) (hb : IsFiniteKilledByIdealPow 𝒳 n b.X)
    (hc : IsFiniteKilledByIdealPow 𝒳 n c.X) (hex : ∀ x, g.1 x = 0 → x ∈ LinearMap.range f.1) (j : ℕ) (v)
    (hv : (coefficientChangeMap 𝒜 ℬ (indMap P (𝒳.F n) g)).f j v = 0) : ∃ w, (coefficientChangeMap 𝒜 ℬ (indMap P (𝒳.F n) f)).f j w = v :=
  ci_lift 𝒜 ℬ P (𝒳.F n) f (indMap P (𝒳.F n) f) (fun _ _ => rfl) j v fun y g' => by
    have h' := congrArg (fun w => (show IntegralDuality.coch 𝒜.fr ℬ.fr (indRep P (𝒳.F n) c) j from w).1 y) hv
    simp only at h'
    rw [coefficientChangeMap_val 𝒜 ℬ (indMap P (𝒳.F n) g) j v y] at h'
    have h0 := congrArg (fun w => (show IndS P (𝒳.F n) c from w).1 g') h'
    simp only at h0
    obtain ⟨z, hz⟩ := exists_preimage_of_map_eq_zero 𝒳 n g.1 f.1 LinearMap.id hb hc ha (fun x hx => hex x hx) _ h0
    exact ⟨z, hz.trans (levelFunctorMap_id_apply 𝒳 n _)⟩
end lev

section top
variable {A Γ 𝒢 σ Y : Type} [CommRing A] [Group Γ] [Group 𝒢] [MulAction Γ Y] {U : Ultrafilter ℕ} {R : ℕ → Type}
  [∀ n, CommRing (R n)] (𝒳 : PrimeToPFunctor A Γ U R) (P : HeckeMonoidDatum Γ 𝒢 σ) (𝒜 ℬ : IntegralDuality.InvariantDownwardFamily Γ Y) (n : ℕ)

theorem powStabF (a : FiniteCoefficientModule A P.Δ) (J : Ideal A) (d : P.Δ) : ∀ v ∈ (J • ⊤ : Submodule A a.X), a.act d v ∈ (J • ⊤ : Submodule A a.X) := by
  intro v hv
  refine Submodule.smul_induction_on hv (fun r hr w _ => ?_) (fun x y hx hy => ?_)
  · rw [map_smul]; exact Submodule.smul_mem_smul hr trivial
  · rw [map_add]; exact add_mem hx hy

theorem topLev (D : ℕ) (H : ∀ a : FiniteCoefficientModule A P.Δ, IsFiniteKilledByIdealPow 𝒳 n a.X → (∀ x ∈ 𝒳.I, ∀ v : a.X, x • v = 0) → ∀ j, D < j →
    Subsingleton (ComplexCohomology (cyC 𝒜 ℬ (indRep P (𝒳.F n) a)) j)) :
    ∀ (k : ℕ) (a : FiniteCoefficientModule A P.Δ), IsFiniteKilledByIdealPow 𝒳 n a.X → (∀ x ∈ 𝒳.I ^ k, ∀ v : a.X, x • v = 0) → ∀ j, D < j →
      Subsingleton (ComplexCohomology (cyC 𝒜 ℬ (indRep P (𝒳.F n) a)) j) := by
  intro k
  induction k with
  | zero =>
    intro a ha hk
    refine H a ha fun x _ v => ?_
    have h1 := hk 1 (by simp) v
    rw [one_smul] at h1
    rw [h1, smul_zero]
  | succ k ih =>
    intro a ha hk j hj
    let W : Submodule A a.X := 𝒳.I ^ k • ⊤
    have hW := powStabF P a (𝒳.I ^ k)
    have ka := (kill_iff _).1 ha.2
    have hsub : ∀ x ∈ 𝒳.I, ∀ w ∈ W, x • w = 0 := fun x hx w hw => by
      refine Submodule.smul_induction_on hw (fun r hr v _ => ?_) (fun u u' hu hu' => ?_)
      · rw [smul_smul]; exact hk _ (by rw [pow_succ']; exact Ideal.mul_mem_mul hx hr) v
      · rw [smul_add, hu, hu', add_zero]
    have kS : IsFiniteKilledByIdealPow 𝒳 n (stableSubmodule₂ a W hW).X := ⟨(stableSubmodule₂ a W hW).fin, (kill_iff _).2 fun x hx w => Subtype.ext (ka x hx w.1)⟩
    have kQ : IsFiniteKilledByIdealPow 𝒳 n (stableQuotient a W hW).X := ⟨(stableQuotient a W hW).fin, (kill_iff _).2 fun x hx v => by
      induction v using Submodule.Quotient.induction_on with
      | H v => exact (Submodule.Quotient.mk_smul W x v).symm.trans ((Submodule.Quotient.mk_eq_zero W).2 (by rw [ka x hx v]; exact zero_mem _))⟩
    refine FixedLevelDevissage.subMid (coefficientChangeMap 𝒜 ℬ (indMap P (𝒳.F n) (stableSubmoduleIncl a W hW))) (coefficientChangeMap 𝒜 ℬ (indMap P (𝒳.F n) (stableQuotientMk a W hW)))
      (coefficientChangeMap_injective 𝒳 P 𝒜 ℬ n _ ha Subtype.val_injective) (induced_cochainMap_surjective 𝒳 P 𝒜 ℬ n _ ha (Submodule.mkQ_surjective W))
      (cyMid 𝒳 P 𝒜 ℬ n _ _ kS ha kQ (fun x hx => ⟨⟨x, (Submodule.Quotient.mk_eq_zero W).1 hx⟩, rfl⟩)) j
      (H _ kS (fun x hx w => Subtype.ext (hsub x hx w.1 w.2)) j hj) (ih _ kQ (fun x hx v => ?_) j hj)
    induction v using Submodule.Quotient.induction_on with
    | H v =>
      exact (Submodule.Quotient.mk_smul W x v).symm.trans
        ((Submodule.Quotient.mk_eq_zero W).2 (Submodule.smul_mem_smul hx trivial))
end top
end FixedLevelDevissage
end IntegralDuality
end
end
section

open scoped Classical
open TameTaylorWilesSystems (Fv Gv)

set_option linter.unusedVariables false
noncomputable section
namespace IntegralDuality
namespace LevelClosure
open NormFunctor

variable {F : Type} [Field F] [NumberField F] {q : ℕ} {w : Fin q → IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers F)}
  {m : ℕ} {𝒢 : Type} [Group 𝒢] {K : Subgroup 𝒢}

def diagonalEnlargedSubgroup (J₀ : ∀ i, Subgroup (Gv (w i) m)) (u : ∀ i, (Fv (w i))ˣ) (S : Set (Fin q × Fin m)) (i : Fin q) :
    Subgroup (Gv (w i) m) :=
  J₀ i ⊔ Subgroup.closure {g | ∃ k, (i, k) ∈ S ∧ g = diagonalUnitAt (u i) k}

theorem lev_mono (D : HyperspecialFactorData w m 𝒢 K) {J J' : Subgroup (GQ w m)} (h : J ≤ J') : D.lev J ≤ D.lev J' :=
  inf_le_inf_left _ (Subgroup.comap_mono h)

theorem diamondElementPi_mem_pi (J₀ : ∀ i, Subgroup (Gv (w i) m)) (u : ∀ i, (Fv (w i))ˣ) (S : Set (Fin q × Fin m)) (x) (hx : x ∈ S) :
    diamondElementPi u x ∈ Subgroup.pi Set.univ (diagonalEnlargedSubgroup J₀ u S) := fun i _ => by
  unfold diamondElementPi
  by_cases h : i = x.1
  · subst h
    rw [Pi.mulSingle_eq_same]
    exact le_sup_right (a := J₀ x.1) (Subgroup.subset_closure ⟨x.2, hx, rfl⟩)
  · rw [Pi.mulSingle_eq_of_ne h]; exact (diagonalEnlargedSubgroup J₀ u S i).one_mem

theorem mem_lev (D : HyperspecialFactorData w m 𝒢 K) (J : Subgroup (GQ w m)) (g : 𝒢) : g ∈ D.lev J ↔ g ∈ K ∧ D.p g ∈ J := by
  unfold HyperspecialFactorData.lev; rw [Subgroup.mem_inf, Subgroup.mem_comap]

theorem lev_closure (D : HyperspecialFactorData w m 𝒢 K) (J₀ : ∀ i, Subgroup (Gv (w i) m)) (u : ∀ i, (Fv (w i))ˣ) (S : Set (Fin q × Fin m))
    (hJ : Subgroup.pi Set.univ J₀ ≤ MaximalCompactAtQ w m) (hd : ∀ x ∈ S, diamondElementPi u x ∈ MaximalCompactAtQ w m) :
    Subgroup.closure ((D.lev (Subgroup.pi Set.univ J₀) : Set 𝒢) ∪ (fun x => D.j (diamondElementPi u x)) '' S) =
      D.lev (Subgroup.pi Set.univ (diagonalEnlargedSubgroup J₀ u S)) := by
  set T := Subgroup.closure ((D.lev (Subgroup.pi Set.univ J₀) : Set 𝒢) ∪ (fun x => D.j (diamondElementPi u x)) '' S)
  apply le_antisymm
  · refine (Subgroup.closure_le _).2 ?_
    rintro g (hg | ⟨x, hx, rfl⟩)
    · exact lev_mono D (fun x hx => (Subgroup.mem_pi _).2 fun i hi =>
        le_sup_left (a := J₀ i) (b := Subgroup.closure {g | ∃ k, (i, k) ∈ S ∧ g = diagonalUnitAt (u i) k})
          ((Subgroup.mem_pi _).1 hx i hi)) hg
    · refine (mem_lev D _ _).2 ⟨D.jK _ (hd x hx), ?_⟩
      rw [D.pj]; exact diamondElementPi_mem_pi J₀ u S x hx
  · have key : Subgroup.pi Set.univ (diagonalEnlargedSubgroup J₀ u S) ≤ (T ⊓ K).map D.p := by
      refine (Subgroup.pi_le_iff).2 fun i => ?_
      rw [Subgroup.map_le_iff_le_comap]
      refine sup_le ?_ ((Subgroup.closure_le _).2 ?_)
      · intro y hy
        have hm : Pi.mulSingle i y ∈ Subgroup.pi Set.univ J₀ := fun i' _ => by
          by_cases h : i' = i
          · subst h; rw [Pi.mulSingle_eq_same]; exact hy
          · rw [Pi.mulSingle_eq_of_ne h]; exact (J₀ i').one_mem
        have hj : D.j (Pi.mulSingle i y) ∈ D.lev (Subgroup.pi Set.univ J₀) :=
          (mem_lev D _ _).2 ⟨D.jK _ (hJ hm), by rw [D.pj]; exact hm⟩
        exact ⟨D.j (Pi.mulSingle i y), Subgroup.mem_inf.2 ⟨Subgroup.subset_closure (Or.inl hj), ((mem_lev D _ _).1 hj).1⟩,
          D.pj _⟩
      · rintro g ⟨k, hk, rfl⟩
        exact ⟨D.j (diamondElementPi u (i, k)), Subgroup.mem_inf.2 ⟨Subgroup.subset_closure (Or.inr ⟨(i, k), hk, rfl⟩), D.jK _ (hd _ hk)⟩,
          D.pj _⟩
    intro g hg
    obtain ⟨hgK, hgp⟩ := (mem_lev D _ _).1 hg
    obtain ⟨t, htTK, ht⟩ := key hgp
    obtain ⟨htT, htK⟩ := Subgroup.mem_inf.1 htTK
    have h1 : t⁻¹ * g ∈ D.lev (Subgroup.pi Set.univ J₀) := by
      refine (mem_lev D _ _).2 ⟨mul_mem (inv_mem htK) hgK, ?_⟩
      rw [map_mul, map_inv, ht, inv_mul_cancel]; exact one_mem _
    have : g = t * (t⁻¹ * g) := by group
    rw [this]
    exact mul_mem htT (Subgroup.subset_closure (Or.inl h1))

end LevelClosure
end IntegralDuality
end
end
