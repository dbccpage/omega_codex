import Mathlib
import Gln.Reciprocity.RegularWeight.PadicGroups.ProPIwahori.GeneralisedEigenspaces
import Gln.Reciprocity.RegularWeight.PadicGroups.ProPIwahori.Invariants
import Gln.Reciprocity.RegularWeight.GaloisRepresentations.IwahoriPatching.Statements
import Gln.Reciprocity.RegularWeight.Algebra.CompleteLocalRings.FiniteDomains
import Gln.Reciprocity.RegularWeight.HeckeAlgebras.TaylorWilesLevel.GoodPlaces
import Gln.Reciprocity.RegularWeight.Algebra.CompleteLocalRings.MatrixUltralimits
import Gln.Reciprocity.RegularWeight.HeckeAlgebras.TaylorWilesLevel.CommonEigenvectors
import Gln.Reciprocity.RegularWeight.HeckeAlgebras.TaylorWilesLevel.BlockPath
section

noncomputable section
namespace FramedDeformation.LocallyNilpotentCommuting

section ln
variable {K V : Type} [Field K] [AddCommGroup V] [Module K V]

def IsNilpotentAt (f : Module.End K V) (z : V) : Prop := ∃ k : ℕ, (f ^ k) z = 0

theorem add_pow_apply_eq_zero_of_commute {f g : Module.End K V} (hc : Commute f g) (n : ℕ) :
    ∀ a b (z : V), a + b = n → (f ^ a) z = 0 → (g ^ b) z = 0 → ((f + g) ^ n) z = 0 := by
  induction n with
  | zero =>
    intro a b z h ha _
    have : a = 0 := by omega
    subst this; simpa using ha
  | succ n ih =>
    intro a b z h ha hb
    rcases Nat.eq_zero_or_pos a with h0 | h0
    · subst h0; simp only [pow_zero, Module.End.one_apply] at ha; rw [ha, map_zero]
    rcases Nat.eq_zero_or_pos b with h1 | h1
    · subst h1; simp only [pow_zero, Module.End.one_apply] at hb; rw [hb, map_zero]
    rw [pow_succ, Module.End.mul_apply, LinearMap.add_apply, map_add]
    have e1 : (f ^ (a - 1)) (f z) = 0 := by
      rw [← Module.End.mul_apply, ← pow_succ, Nat.sub_add_cancel h0, ha]
    have e2 : (g ^ b) (f z) = 0 := by
      rw [← Module.End.mul_apply, ← (hc.pow_right b).eq, Module.End.mul_apply, hb, map_zero]
    have e3 : (f ^ a) (g z) = 0 := by
      rw [← Module.End.mul_apply, (hc.pow_left a).eq, Module.End.mul_apply, ha, map_zero]
    have e4 : (g ^ (b - 1)) (g z) = 0 := by
      rw [← Module.End.mul_apply, ← pow_succ, Nat.sub_add_cancel h1, hb]
    rw [ih (a - 1) b (f z) (by omega) e1 e2, ih a (b - 1) (g z) (by omega) e3 e4, add_zero]

theorem isNilpotentAt_add {f g : Module.End K V} {z : V} (hc : Commute f g) (hf : IsNilpotentAt f z) (hg : IsNilpotentAt g z) :
    IsNilpotentAt (f + g) z := by
  obtain ⟨a, ha⟩ := hf
  obtain ⟨b, hb⟩ := hg
  exact ⟨a + b, add_pow_apply_eq_zero_of_commute hc (a + b) a b z rfl ha hb⟩

theorem isNilpotentAt_mul {f g : Module.End K V} {z : V} (hc : Commute f g) (hf : IsNilpotentAt f z) : IsNilpotentAt (f * g) z := by
  obtain ⟨a, ha⟩ := hf
  refine ⟨a, ?_⟩
  rw [hc.mul_pow, (hc.pow_pow a a).eq, Module.End.mul_apply, ha, map_zero]

theorem isNilpotentAt_smul {f : Module.End K V} {z : V} (c : K) (hf : IsNilpotentAt f z) : IsNilpotentAt (c • f) z := by
  obtain ⟨a, ha⟩ := hf
  refine ⟨a, ?_⟩
  rw [smul_pow, LinearMap.smul_apply, ha, smul_zero]

theorem isNilpotentAt_add_vector {f : Module.End K V} {z z' : V} (h : IsNilpotentAt f z) (h' : IsNilpotentAt f z') : IsNilpotentAt f (z + z') := by
  obtain ⟨a, ha⟩ := h
  obtain ⟨b, hb⟩ := h'
  refine ⟨a + b, ?_⟩
  have h1 : (f ^ (a + b)) z = 0 := by rw [add_comm, pow_add, Module.End.mul_apply, ha, map_zero]
  have h2 : (f ^ (a + b)) z' = 0 := by rw [pow_add, Module.End.mul_apply, hb, map_zero]
  rw [map_add, h1, h2, add_zero]

theorem locallyNilpotent_smul_vector {f : Module.End K V} {z : V} (c : K) (h : IsNilpotentAt f z) : IsNilpotentAt f (c • z) := by
  obtain ⟨a, ha⟩ := h
  exact ⟨a, by rw [map_smul, ha, smul_zero]⟩

theorem isNilpotentAt_zero (f : Module.End K V) : IsNilpotentAt f 0 := ⟨0, by simp⟩
end ln

section poly
variable {K V : Type} [Field K] [AddCommGroup V] [Module K V]

theorem isNilpotentAt_sub_aeval_of_mem_adjoin {R σ : Type} [CommRing R] [Algebra R K] (A : MvPolynomial σ R →+* Module.End K V)
    (hC : ∀ r, A (MvPolynomial.C r) = algebraMap R K r • 1) (χ : σ → K) (T : Set σ) (z : V)
    (h : ∀ s ∈ T, IsNilpotentAt (A (MvPolynomial.X s) - χ s • 1) z) :
    ∀ p ∈ Algebra.adjoin R (MvPolynomial.X '' T), IsNilpotentAt (A p - MvPolynomial.aeval χ p • 1) z := by
  intro p hp
  induction hp using Algebra.adjoin_induction with
  | mem x hx =>
    obtain ⟨s, hs, rfl⟩ := hx
    rw [MvPolynomial.aeval_X]; exact h s hs
  | algebraMap r =>
    rw [MvPolynomial.algebraMap_eq, hC, MvPolynomial.aeval_C, sub_self]
    exact ⟨1, by simp⟩
  | add x y _ _ hx hy =>
    have e : A (x + y) - MvPolynomial.aeval χ (x + y) • 1 =
        (A x - MvPolynomial.aeval χ x • 1) + (A y - MvPolynomial.aeval χ y • 1) := by
      rw [map_add, map_add, add_smul]; abel
    have c : Commute (A x - MvPolynomial.aeval χ x • 1) (A y - MvPolynomial.aeval χ y • 1) :=
      (((Commute.all x y).map A).sub_right ((Commute.one_right _).smul_right _)).sub_left
        ((Commute.one_left _).smul_left _)
    rw [e]; exact isNilpotentAt_add c hx hy
  | mul x y _ _ hx hy =>
    have e : A (x * y) - MvPolynomial.aeval χ (x * y) • 1 =
        (A x - MvPolynomial.aeval χ x • 1) * A y + MvPolynomial.aeval χ x • (A y - MvPolynomial.aeval χ y • 1) := by
      rw [map_mul, map_mul, sub_mul, smul_mul_assoc, one_mul, smul_sub, smul_smul]; abel
    have cxy : Commute (A x) (A y) := (Commute.all x y).map A
    have c1 : Commute (A x - MvPolynomial.aeval χ x • 1) (A y) :=
      cxy.sub_left ((Commute.one_left _).smul_left _)
    have c2 : Commute (A x - MvPolynomial.aeval χ x • 1) (MvPolynomial.aeval χ x • (A y - MvPolynomial.aeval χ y • 1)) :=
      ((cxy.sub_right ((Commute.one_right _).smul_right _)).sub_left
        (((Commute.one_left _).smul_left _))).smul_right _
    have c3 : Commute (A y) (MvPolynomial.aeval χ x • (A y - MvPolynomial.aeval χ y • 1)) :=
      (((Commute.refl _).sub_right ((Commute.one_right _).smul_right _))).smul_right _
    rw [e]; exact isNilpotentAt_add (c2.mul_left c3) (isNilpotentAt_mul c1 hx) (isNilpotentAt_smul _ hy)

theorem coe_pow_restrict' (f : Module.End K V) (Z : Submodule K V) (hs : ∀ z ∈ Z, f z ∈ Z) (k : ℕ) (u : Z) :
    (((f.restrict hs) ^ k) u : V) = (f ^ k) (u : V) := by
  induction k generalizing u with
  | zero => simp
  | succ k ih => rw [pow_succ, Module.End.mul_apply, ih, pow_succ, Module.End.mul_apply]; rfl

theorem pow_apply_eq_zero_of_isNilpotentAt (f : Module.End K V) (Z : Submodule K V) [FiniteDimensional K Z]
    (hs : ∀ z ∈ Z, f z ∈ Z) (hn : ∀ z ∈ Z, IsNilpotentAt f z) (d : ℕ) (hd : Module.finrank K Z ≤ d) :
    ∀ z ∈ Z, (f ^ d) z = 0 := by
  intro z hz
  have hm : (⟨z, hz⟩ : Z) ∈ Module.End.maxGenEigenspace (f.restrict hs : Module.End K Z) 0 := by
    rw [Module.End.mem_maxGenEigenspace]
    obtain ⟨k, hk⟩ := hn z hz
    refine ⟨k, Subtype.ext ?_⟩
    rw [zero_smul, sub_zero, coe_pow_restrict']; simpa using hk
  rw [Module.End.maxGenEigenspace_eq_genEigenspace_finrank, Module.End.mem_genEigenspace_nat,
    LinearMap.mem_ker, zero_smul, sub_zero] at hm
  have := congrArg Subtype.val hm
  rw [coe_pow_restrict'] at this
  rw [← Nat.sub_add_cancel hd, pow_add, Module.End.mul_apply]
  simp only [Submodule.coe_zero] at this
  rw [this, map_zero]
end poly

section abs
variable {R σv τ K V W : Type} [CommRing R] [Field K] [Algebra R K] [AddCommGroup V] [Module K V]
  [AddCommGroup W] [Module ℂ W]

theorem iter_stab (f : Module.End ℂ W) (I : Submodule ℂ W) (hI : ∀ y ∈ I, f y ∈ I) (a : ℂ) (k : ℕ) :
    ∀ y ∈ I, ((f - a • 1) ^ k) y ∈ I := by
  induction k with
  | zero => intro y hy; simpa using hy
  | succ k ih =>
    intro y hy
    rw [pow_succ', Module.End.mul_apply, LinearMap.sub_apply, LinearMap.smul_apply, Module.End.one_apply]
    exact I.sub_mem (hI _ (ih y hy)) (I.smul_mem _ (ih y hy))

theorem iter_comm (f g : Module.End ℂ W) (I : Submodule ℂ W) (hf : ∀ y ∈ I, f y ∈ I)
    (hc : ∀ y ∈ I, f (g y) = g (f y)) (a : ℂ) (k : ℕ) :
    ∀ y ∈ I, ((f - a • 1) ^ k) (g y) = g (((f - a • 1) ^ k) y) := by
  induction k with
  | zero => intro y _; simp
  | succ k ih =>
    intro y hy
    rw [pow_succ', Module.End.mul_apply, Module.End.mul_apply, ih y hy]
    have hz := iter_stab f I hf a k y hy
    simp only [LinearMap.sub_apply, LinearMap.smul_apply, Module.End.one_apply, map_sub, map_smul, hc _ hz]

def GEa (I : Submodule ℂ W) (opL : τ → Module.End ℂ W) (ψ : τ → ℂ) : Submodule ℂ W :=
  I ⊓ ⨅ s, (opL s).maxGenEigenspace (ψ s)

theorem ge_stab (I : Submodule ℂ W) (opL : τ → Module.End ℂ W) (ψ : τ → ℂ)
    (hI : ∀ s, ∀ y ∈ I, opL s y ∈ I) (hc : ∀ s t, ∀ y ∈ I, opL s (opL t y) = opL t (opL s y)) :
    ∀ s, ∀ y ∈ GEa I opL ψ, opL s y ∈ GEa I opL ψ := by
  intro s y hy
  simp only [GEa, Submodule.mem_inf, Submodule.mem_iInf, Module.End.mem_maxGenEigenspace] at hy ⊢
  refine ⟨hI s y hy.1, fun t => ?_⟩
  obtain ⟨k, hk⟩ := hy.2 t
  exact ⟨k, by rw [iter_comm (opL t) (opL s) I (hI t) (fun z hz => hc t s z hz) _ k y hy.1, hk, map_zero]⟩

theorem int_pow (ι : K ≃+* ℂ) (Φ : W →ₛₗ[ι.symm.toRingHom] V) (I : Submodule ℂ W) (f : Module.End ℂ W)
    (T : Module.End K V) (a : K) (hI : ∀ y ∈ I, f y ∈ I) (hint : ∀ y ∈ I, Φ (f y) = T (Φ y)) (k : ℕ) :
    ∀ y ∈ I, ((T - a • 1) ^ k) (Φ y) = Φ (((f - ι a • 1) ^ k) y) := by
  induction k with
  | zero => intro y _; simp
  | succ k ih =>
    intro y hy
    rw [pow_succ', Module.End.mul_apply, ih y hy, pow_succ', Module.End.mul_apply]
    have hz := iter_stab f I hI (ι a) k y hy
    simp only [LinearMap.sub_apply, LinearMap.smul_apply, Module.End.one_apply]
    rw [map_sub, LinearMap.map_smulₛₗ, hint _ hz]
    simp
end abs

end FramedDeformation.LocallyNilpotentCommuting
end
end
section

noncomputable section
namespace FramedDeformation.GeneralizedEigenspaceSemisimple
open FramedDeformation.LocallyNilpotentCommuting

variable {R σv τ K V W : Type} [CommRing R] [Field K] [Algebra R K] [AddCommGroup V] [Module K V]
  [AddCommGroup W] [Module ℂ W]

theorem ge_le (I : Submodule ℂ W) (opL : τ → Module.End ℂ W) (ψ : τ → ℂ) : GEa I opL ψ ≤ I := inf_le_left

theorem ge_gen (I : Submodule ℂ W) (opL : τ → Module.End ℂ W) (ψ : τ → ℂ) (y : W) (hy : y ∈ GEa I opL ψ)
    (s : τ) : ∃ k : ℕ, ((opL s - ψ s • 1) ^ k) y = 0 := by
  simp only [GEa, Submodule.mem_inf, Submodule.mem_iInf, Module.End.mem_maxGenEigenspace] at hy
  exact hy.2 s

theorem semi_abs (ι : K ≃+* ℂ) (A : MvPolynomial σv R →+* Module.End K V) (χ : σv → K) (gv : τ → σv)
    (I : Submodule ℂ W) (opL : τ → Module.End ℂ W) (Φ : W →ₛₗ[ι.symm.toRingHom] V)
    (hint : ∀ s, ∀ y ∈ I, Φ (opL s y) = A (MvPolynomial.X (gv s)) (Φ y))
    (hline : ∀ y ∈ GEa I opL (fun s => ι (χ (gv s))), ∀ s, opL s y = ι (χ (gv s)) • y) :
    ∀ y ∈ GEa I opL (fun s => ι (χ (gv s))), ∀ s, A (MvPolynomial.X (gv s)) (Φ y) = χ (gv s) • Φ y := by
  intro y hy s
  rw [← hint s y (ge_le I opL _ hy), hline y hy s, LinearMap.map_smulₛₗ]
  simp

theorem nil_abs (ι : K ≃+* ℂ) (A : MvPolynomial σv R →+* Module.End K V)
    (hC : ∀ r, A (MvPolynomial.C r) = algebraMap R K r • 1) (χ : σv → K) (gv : τ → σv)
    (I : Submodule ℂ W) (opL : τ → Module.End ℂ W)
    (hI : ∀ s, ∀ y ∈ I, opL s y ∈ I) (hc : ∀ s t, ∀ y ∈ I, opL s (opL t y) = opL t (opL s y))
    (Φ : W →ₛₗ[ι.symm.toRingHom] V) (hint : ∀ s, ∀ y ∈ I, Φ (opL s y) = A (MvPolynomial.X (gv s)) (Φ y))
    (d : ℕ) (hd : Module.rank ℂ (GEa I opL (fun s => ι (χ (gv s)))) ≤ d)
    (p : MvPolynomial σv R) (hp : p ∈ Algebra.adjoin R (MvPolynomial.X '' Set.range gv))
    (h0 : MvPolynomial.aeval χ p = 0) :
    ∀ y ∈ GEa I opL (fun s => ι (χ (gv s))), ((A p) ^ d) (Φ y) = 0 := by
  set G := GEa I opL (fun s => ι (χ (gv s))) with hG
  haveI : FiniteDimensional ℂ G :=
    Module.rank_lt_aleph0_iff.mp (lt_of_le_of_lt hd (Cardinal.nat_lt_aleph0 d))
  have hfr : Module.finrank ℂ G ≤ d := by
    have h := hd
    rw [← Module.finrank_eq_rank] at h
    exact_mod_cast h
  set b := Module.finBasis ℂ G
  set e : Fin (Module.finrank ℂ G) → V := fun k => Φ (b k : W)
  set Z := Submodule.span K (Set.range e)
  have hZ : Module.finrank K Z ≤ d := (finrank_range_le_card e).trans (by simpa using hfr)
  have hmem : ∀ y ∈ G, Φ y ∈ Z := by
    intro y hy
    have hs := congrArg Subtype.val (b.sum_repr ⟨y, hy⟩)
    simp only [Submodule.coe_sum, Submodule.coe_smul] at hs
    rw [← hs, map_sum]
    refine Z.sum_mem fun k _ => ?_
    rw [LinearMap.map_smulₛₗ]
    exact Z.smul_mem _ (Submodule.subset_span ⟨k, rfl⟩)
  have hbI : ∀ k, (b k : W) ∈ I := fun k => ge_le I opL _ (b k).2
  have hgs : ∀ s, ∀ z ∈ Z, A (MvPolynomial.X (gv s)) z ∈ Z := by
    intro s z hz
    induction hz using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨k, rfl⟩ := hx
      rw [← hint s _ (hbI k)]
      exact hmem _ (ge_stab I opL _ hI hc s _ (b k).2)
    | zero => rw [map_zero]; exact Z.zero_mem
    | add x y _ _ hx hy => rw [map_add]; exact Z.add_mem hx hy
    | smul a x _ hx => rw [map_smul]; exact Z.smul_mem a hx
  have hstab : ∀ q ∈ Algebra.adjoin R (MvPolynomial.X '' Set.range gv), ∀ z ∈ Z, A q z ∈ Z := by
    intro q hq
    induction hq using Algebra.adjoin_induction with
    | mem x hx =>
      obtain ⟨s', ⟨t, rfl⟩, rfl⟩ := hx
      exact hgs t
    | algebraMap r =>
      intro z hz
      rw [MvPolynomial.algebraMap_eq, hC, LinearMap.smul_apply, Module.End.one_apply]
      exact Z.smul_mem _ hz
    | add x y _ _ hx hy =>
      intro z hz; rw [map_add, LinearMap.add_apply]; exact Z.add_mem (hx z hz) (hy z hz)
    | mul x y _ _ hx hy =>
      intro z hz; rw [map_mul, Module.End.mul_apply]; exact hx _ (hy z hz)
  have hln : ∀ s, ∀ z ∈ Z, IsNilpotentAt (A (MvPolynomial.X (gv s)) - χ (gv s) • 1) z := by
    intro s z hz
    induction hz using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨k, rfl⟩ := hx
      obtain ⟨j, hj⟩ := ge_gen I opL _ _ (b k).2 s
      refine ⟨j, ?_⟩
      show ((A (MvPolynomial.X (gv s)) - χ (gv s) • 1) ^ j) (Φ (b k : W)) = 0
      rw [int_pow ι Φ I (opL s) _ _ (hI s) (hint s) j _ (hbI k), hj, map_zero]
    | zero => exact isNilpotentAt_zero _
    | add x y _ _ hx hy => exact isNilpotentAt_add_vector hx hy
    | smul a x _ hx => exact locallyNilpotent_smul_vector a hx
  intro y hy
  haveI : FiniteDimensional K Z := FiniteDimensional.span_of_finite K (Set.finite_range e)
  exact pow_apply_eq_zero_of_isNilpotentAt (A p) Z (hstab p hp)
    (fun z hz => by
      have := isNilpotentAt_sub_aeval_of_mem_adjoin A hC χ (Set.range gv) z (fun s hs => by obtain ⟨t, rfl⟩ := hs; exact hln t z hz) p hp
      rwa [h0, zero_smul, sub_zero] at this) d hZ (Φ y) (hmem y hy)

end FramedDeformation.GeneralizedEigenspaceSemisimple
end
end
section

open scoped Matrix Classical NumberField TensorProduct
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Filter IsDedekindDomain
open PolarisedDeformation hiding IsAttachedIntegerExponent hp hf Rg Known Out Res
open AutomorphyLifting.E (IsAttachedHalfExponent hf)
open AutomorphicRepresentationsGL (Cusp)

noncomputable section
namespace FramedDeformation.LocallyNilpotentBaseChange
open FramedDeformation.DefiniteUnitaryForms FramedDeformation.AuxiliaryLevelStatements FramedDeformation.TameSemisimpleStatements FramedDeformation.GeneralizedEigenvectorStatements FramedDeformation.LocallyNilpotentCommuting FramedDeformation.GeneralizedEigenspaceSemisimple

def bcA {l : ℕ} [Fact l.Prime] (E : Cf l) {σ M : Type} [AddCommGroup M] [Module (OE E) M]
    (act : MvPolynomial σ (OE E) →ₐ[OE E] Module.End (OE E) M) :
    MvPolynomial σ (OE E) →+* Module.End (Ql l) (Ql l ⊗[OE E] M) :=
  (Module.End.baseChangeHom (OE E) (Ql l) M).toRingHom.comp act.toRingHom

theorem baseChangeAction_apply {l : ℕ} [Fact l.Prime] (E : Cf l) {σ M : Type} [AddCommGroup M] [Module (OE E) M]
    (act : MvPolynomial σ (OE E) →ₐ[OE E] Module.End (OE E) M) (p : MvPolynomial σ (OE E)) :
    bcA E act p = (act p).baseChange (Ql l) := rfl

theorem baseChangeAction_C {l : ℕ} [Fact l.Prime] (E : Cf l) {σ M : Type} [AddCommGroup M] [Module (OE E) M]
    (act : MvPolynomial σ (OE E) →ₐ[OE E] Module.End (OE E) M) (r : OE E) :
    bcA E act (MvPolynomial.C r) = algebraMap (OE E) (Ql l) r • 1 := by
  rw [baseChangeAction_apply, ← MvPolynomial.algebraMap_eq, AlgHom.commutes, Module.algebraMap_end_eq_smul_id,
    LinearMap.baseChange_smul, LinearMap.baseChange_id]
  rw [algebraMap_smul]; rfl

theorem fI_apply_mem {l : ℕ} [Fact l.Prime] {m : ℕ} (E : Cf l) (F : Fld) (I : Type) {q : ℕ} (P : Fin q → Ideal Zb)
    (i : Fin q) : fI (m := m) E F I P i ∈ Algebra.adjoin (OE E) (MvPolynomial.X (R := OE E) '' Set.range (gv (I := I) (m := m) i)) := by
  set S := Algebra.adjoin (OE E) (MvPolynomial.X (R := OE E) '' Set.range (gv (I := I) (m := m) i))
  have hu : ∀ k : Fin m, (DefiniteSystemTruncation.uI (i, k) : DefiniteSystemTruncation.THk E I q m) ∈ S := fun k =>
    Algebra.subset_adjoin ⟨gv i (Sum.inr k), ⟨Sum.inr k, rfl⟩, rfl⟩
  have hp : ∀ s : Fin m, (DefiniteSystemTruncation.uPrev i s : DefiniteSystemTruncation.THk E I q m) ∈ S := by
    intro s; unfold DefiniteSystemTruncation.uPrev; split_ifs
    · exact S.one_mem
    · exact hu _
  have hc : ∀ c : OE E, (MvPolynomial.C c : DefiniteSystemTruncation.THk E I q m) ∈ S := fun c => by
    rw [← MvPolynomial.algebraMap_eq]; exact S.algebraMap_mem c
  unfold fI DefiniteSystemTruncation.xiI DefiniteSystemTruncation.clearedEigenvalueDiscriminant
  refine S.mul_mem (S.mul_mem ?_ ?_) (Subalgebra.prod_mem _ fun k _ => hu k)
  · exact Subalgebra.prod_mem _ fun s _ => Subalgebra.prod_mem _ fun s' _ =>
      S.sub_mem (S.mul_mem (S.mul_mem (hc _) (hu _)) (hp _)) (S.mul_mem (S.mul_mem (hc _) (hu _)) (hp _))
  · exact Subalgebra.prod_mem _ fun s _ => Subalgebra.prod_mem _ fun s' _ =>
      S.sub_mem (S.mul_mem (S.mul_mem (hc _) (hu _)) (hp _)) (S.mul_mem (S.mul_mem (hc _) (hu _)) (hp _))

theorem locNil_of (hR : FramedDeformation.GeneralizedEigenvectorStatements.T.Red) (hF : FramedDeformation.GeneralizedEigenvectorStatements.T.LocalOperatorsPreserveCommute) (hD : FramedDeformation.GeneralizedEigenvectorStatements.T.LocalGenEigenspaceDimLeFactorial) : FramedDeformation.GeneralizedEigenvectorStatements.T.LocNil := by
  intro l _ E m D _ C iw ι wt R' q Q n 𝒜 hy act hr x hirr χ v hv hgen i hi
  obtain ⟨htw, _, ρ, hg, N, Φ, y, hyG, hvs, hint⟩ := hR l E m D C iw ι wt R' q Q n 𝒜 hy act hr x hirr χ v hv hgen i
  obtain ⟨hI, hc⟩ := hF D.L (taylorWilesPlace (D := D) Q i) m ρ (l ^ n) (pQ (D := D) Q i) (uQ (D := D) Q i) hg htw
  have hd := hD D.L (taylorWilesPlace (D := D) Q i) m ρ (l ^ n) (pQ (D := D) Q i) (uQ (D := D) Q i) hg htw
    (fun s => ι (χ (gv (I := PlacesAwayFromTaylorWiles D Q) i s)))
  change (bcA E act (fI (m := m) E D.F (PlacesAwayFromTaylorWiles D Q) Q.P i ^ m.factorial)) v = 0
  rw [map_pow, hvs, map_sum]
  refine Finset.sum_eq_zero fun j _ => ?_
  exact nil_abs ι (bcA E act) (baseChangeAction_C E act) χ (gv (I := PlacesAwayFromTaylorWiles D Q) i) _ _ hI hc (Φ j)
    (fun s y' hy' => hint j y' hy' s) m.factorial hd _ (fI_apply_mem E D.F (PlacesAwayFromTaylorWiles D Q) Q.P i) hi (y j) (hyG j)

theorem locSemi_of (hR : FramedDeformation.GeneralizedEigenvectorStatements.T.Red) (hL : FramedDeformation.GeneralizedEigenvectorStatements.T.LocalRegularGenEigenspaceLine) : FramedDeformation.GeneralizedEigenvectorStatements.T.LocSemi := by
  intro l _ E m D _ C iw ι wt R' q Q n 𝒜 hy act hr x hirr χ v hv hgen i hne k
  obtain ⟨htw, hq, ρ, hg, N, Φ, y, hyG, hvs, hint⟩ := hR l E m D C iw ι wt R' q Q n 𝒜 hy act hr x hirr χ v hv hgen i
  unfold fI at hne
  rw [map_mul, map_mul] at hne
  obtain ⟨⟨hxi, hdi⟩, hpr⟩ := mul_ne_zero_iff.mp hne |>.imp_left mul_ne_zero_iff.mp
  have hU : ∀ k : Fin m, (fun s => ι (χ (gv (I := PlacesAwayFromTaylorWiles D Q) i s))) (Sum.inr k) ≠ 0 := by
    intro k
    rw [map_prod] at hpr
    have h1 := Finset.prod_ne_zero_iff.mp hpr k (Finset.mem_univ _)
    rw [MvPolynomial.aeval_X] at h1
    exact (map_ne_zero ι).mpr h1
  have hup : ∀ t : Fin m, ι (MvPolynomial.aeval χ (DefiniteSystemTruncation.uPrev (E := E) (I := PlacesAwayFromTaylorWiles D Q) (m := m) i t)) =
      upL (fun s => ι (χ (gv (I := PlacesAwayFromTaylorWiles D Q) i s))) t := by
    intro t; unfold DefiniteSystemTruncation.uPrev upL; split_ifs <;> simp [gv]
  have hev : ∀ (c₁ c₂ : ℕ) (s s' : Fin m), ι (MvPolynomial.aeval χ
      (MvPolynomial.C ((DefiniteSystemTruncation.residueCardinality D.F (Q.P i) : OE E) ^ c₁) * DefiniteSystemTruncation.uI (i, s) * DefiniteSystemTruncation.uPrev i s' -
        MvPolynomial.C ((DefiniteSystemTruncation.residueCardinality D.F (Q.P i) : OE E) ^ c₂) * DefiniteSystemTruncation.uI (i, s') * DefiniteSystemTruncation.uPrev i s :
        DefiniteSystemTruncation.THk E (PlacesAwayFromTaylorWiles D Q) q m)) =
      (Ideal.absNorm (taylorWilesPlace (D := D) Q i).asIdeal : ℂ) ^ c₁ * (fun s => ι (χ (gv (I := PlacesAwayFromTaylorWiles D Q) i s))) (Sum.inr s) *
          upL (fun s => ι (χ (gv (I := PlacesAwayFromTaylorWiles D Q) i s))) s' -
        (Ideal.absNorm (taylorWilesPlace (D := D) Q i).asIdeal : ℂ) ^ c₂ * (fun s => ι (χ (gv (I := PlacesAwayFromTaylorWiles D Q) i s))) (Sum.inr s') *
          upL (fun s => ι (χ (gv (I := PlacesAwayFromTaylorWiles D Q) i s))) s := by
    intro c₁ c₂ s s'
    rw [map_sub, map_mul, map_mul, map_mul, map_mul, map_sub, map_mul, map_mul, map_mul, map_mul, hup, hup, hq]
    simp [gv]
  have hdisc : ∀ s s' : Fin m, s ≠ s' →
      (Ideal.absNorm (taylorWilesPlace (D := D) Q i).asIdeal : ℂ) ^ s.val * (fun s => ι (χ (gv (I := PlacesAwayFromTaylorWiles D Q) i s))) (Sum.inr s) *
          upL (fun s => ι (χ (gv (I := PlacesAwayFromTaylorWiles D Q) i s))) s' -
        (Ideal.absNorm (taylorWilesPlace (D := D) Q i).asIdeal : ℂ) ^ s'.val * (fun s => ι (χ (gv (I := PlacesAwayFromTaylorWiles D Q) i s))) (Sum.inr s') *
          upL (fun s => ι (χ (gv (I := PlacesAwayFromTaylorWiles D Q) i s))) s ≠ 0 := by
    intro s s' hss
    unfold DefiniteSystemTruncation.clearedEigenvalueDiscriminant at hdi
    rw [map_prod] at hdi
    have h1 := Finset.prod_ne_zero_iff.mp hdi s (Finset.mem_univ _)
    rw [map_prod] at h1
    have h2 := Finset.prod_ne_zero_iff.mp h1 s' (Finset.mem_erase.mpr ⟨Ne.symm hss, Finset.mem_univ _⟩)
    rw [← hev]; exact (map_ne_zero ι).mpr h2
  have hxi' : ∀ s s' : Fin m, s ≠ s' →
      (Ideal.absNorm (taylorWilesPlace (D := D) Q i).asIdeal : ℂ) ^ (s.val + 1) * (fun s => ι (χ (gv (I := PlacesAwayFromTaylorWiles D Q) i s))) (Sum.inr s) *
          upL (fun s => ι (χ (gv (I := PlacesAwayFromTaylorWiles D Q) i s))) s' -
        (Ideal.absNorm (taylorWilesPlace (D := D) Q i).asIdeal : ℂ) ^ s'.val * (fun s => ι (χ (gv (I := PlacesAwayFromTaylorWiles D Q) i s))) (Sum.inr s') *
          upL (fun s => ι (χ (gv (I := PlacesAwayFromTaylorWiles D Q) i s))) s ≠ 0 := by
    intro s s' hss
    unfold DefiniteSystemTruncation.xiI at hxi
    rw [map_prod] at hxi
    have h1 := Finset.prod_ne_zero_iff.mp hxi s (Finset.mem_univ _)
    rw [map_prod] at h1
    have h2 := Finset.prod_ne_zero_iff.mp h1 s' (Finset.mem_erase.mpr ⟨Ne.symm hss, Finset.mem_univ _⟩)
    rw [← hev]; exact (map_ne_zero ι).mpr h2
  have hline := hL D.L (taylorWilesPlace (D := D) Q i) m ρ (l ^ n) (pQ (D := D) Q i) (uQ (D := D) Q i) hg htw (fun s => ι (χ (gv (I := PlacesAwayFromTaylorWiles D Q) i s))) hU hdisc hxi'
  have key : ∀ s, bcA E act (MvPolynomial.X (gv (I := PlacesAwayFromTaylorWiles D Q) i s)) v = χ (gv (I := PlacesAwayFromTaylorWiles D Q) i s) • v := by
    intro s
    rw [hvs, map_sum, Finset.smul_sum]
    exact Finset.sum_congr rfl fun j _ => semi_abs ι (bcA E act) χ (gv (I := PlacesAwayFromTaylorWiles D Q) i) _ _ (Φ j)
      (fun s y' hy' => hint j y' hy' s) hline (y j) (hyG j) s
  exact ⟨key (Sum.inl k), key (Sum.inr k)⟩

end FramedDeformation.LocallyNilpotentBaseChange
end
end
section

open scoped Matrix Classical NumberField TensorProduct
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Filter IsDedekindDomain
open PolarisedDeformation hiding IsAttachedIntegerExponent hp hf Rg Known Out Res
open AutomorphyLifting.E (IsAttachedHalfExponent hf)
open AutomorphicRepresentationsGL (Cusp)

noncomputable section
namespace FramedDeformation.EigenvalueOfGeneralizedEigenvector

section alg
variable {R K M σ : Type} [CommRing R] [Field K] [Algebra R K] [AddCommGroup M] [Module R M]

theorem pow_sub_apply {V : Type} [AddCommGroup V] [Module K V] (f : Module.End K V) (v : V) (c a : K)
    (h : f v = c • v) (k : ℕ) : ((f - a • 1) ^ k) v = (c - a) ^ k • v := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, Module.End.mul_apply, LinearMap.sub_apply, h, LinearMap.smul_apply, Module.End.one_apply,
      ← sub_smul, map_smul, ih, smul_smul, pow_succ, mul_comm]

theorem eig_all (act : MvPolynomial σ R →ₐ[R] Module.End R M) (χ : σ → K) (v : K ⊗[R] M)
    (h : ∀ s, (act (MvPolynomial.X s)).baseChange K v = χ s • v) :
    ∀ p, (act p).baseChange K v = MvPolynomial.aeval χ p • v := by
  intro p
  induction p using MvPolynomial.induction_on with
  | C a =>
    rw [← MvPolynomial.algebraMap_eq, AlgHom.commutes, AlgHom.commutes, Module.algebraMap_end_eq_smul_id,
      LinearMap.baseChange_smul, LinearMap.baseChange_id, LinearMap.smul_apply, LinearMap.id_apply,
      algebraMap_smul]
  | add p r hp hr => rw [map_add, LinearMap.baseChange_add, LinearMap.add_apply, hp, hr, map_add, add_smul]
  | mul_X p s hp =>
    rw [map_mul, LinearMap.baseChange_mul, Module.End.mul_apply, h s, map_smul, hp, map_mul,
      MvPolynomial.aeval_X, smul_smul, mul_comm]

theorem eig_of_gen {V : Type} [AddCommGroup V] [Module K V] (f : Module.End K V) (v : V) (c a : K)
    (h : f v = c • v) (hg : ∃ k : ℕ, ((f - a • 1) ^ k) v = 0) : f v = a • v := by
  obtain ⟨k, hk⟩ := hg
  rw [pow_sub_apply f v c a h k] at hk
  rcases smul_eq_zero.1 hk with h0 | h0
  · rw [h, sub_eq_zero.1 (pow_eq_zero_iff'.1 h0).1]
  · rw [h0, smul_zero, map_zero]
end alg

open FramedDeformation.DefiniteUnitaryForms FramedDeformation.AuxiliaryLevelStatements FramedDeformation.TameSemisimpleStatements

theorem pS_eq {l : ℕ} [Fact l.Prime] {m : ℕ} (E : Cf l) (F : Fld) (I : Type) {q : ℕ} (P : Fin q → Ideal Zb) :
    FramedDeformation.TameHeckeElementStatements.pS (m := m) E F I P = ∏ i, FramedDeformation.GeneralizedEigenvectorStatements.fI (m := m) E F I P i := rfl

end FramedDeformation.EigenvalueOfGeneralizedEigenvector

open FramedDeformation.DefiniteUnitaryForms FramedDeformation.AuxiliaryLevelStatements FramedDeformation.TameSemisimpleStatements in
theorem FramedDeformation.genEig_holds (hX : FramedDeformation.TameSemisimpleStatements.T.TrX) (hN : FramedDeformation.GeneralizedEigenvectorStatements.T.LocNil) (hS : FramedDeformation.GeneralizedEigenvectorStatements.T.LocSemi) :
    FramedDeformation.TameHeckeElementStatements.T.GenEig := by
  intro l _ E m D _ C iw ι wt R' q Q n 𝒜 hy act hr x hirr χ v hv hgen s
  rw [FramedDeformation.EigenvalueOfGeneralizedEigenvector.pS_eq]
  by_cases h0 : ∃ i, MvPolynomial.aeval χ (FramedDeformation.GeneralizedEigenvectorStatements.fI (m := m) E D.F (PlacesAwayFromTaylorWiles D Q) Q.P i) = 0
  · obtain ⟨i, hi⟩ := h0
    have hz := hN l E m D C iw ι wt R' q Q n 𝒜 hy act hr x hirr χ v hv hgen i hi
    have e : (∏ j, FramedDeformation.GeneralizedEigenvectorStatements.fI (m := m) E D.F (PlacesAwayFromTaylorWiles D Q) Q.P j) ^ m.factorial =
        (∏ j ∈ Finset.univ.erase i, FramedDeformation.GeneralizedEigenvectorStatements.fI (m := m) E D.F (PlacesAwayFromTaylorWiles D Q) Q.P j) ^ m.factorial *
          FramedDeformation.GeneralizedEigenvectorStatements.fI (m := m) E D.F (PlacesAwayFromTaylorWiles D Q) Q.P i ^ m.factorial := by
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i), mul_pow, mul_comm]
    rw [e, map_mul, LinearMap.baseChange_mul, Module.End.mul_apply, hz, map_zero, map_zero, smul_zero]
  · push Not at h0
    have hall : ∀ s, (act (MvPolynomial.X s)).baseChange (Ql l) v = χ s • v := by
      intro s
      rcases s with j | (z | z)
      · exact FramedDeformation.EigenvalueOfGeneralizedEigenvector.eig_of_gen _ v _ _
          (hX l E m D C iw ι wt R' q Q n 𝒜 hy act hr j x v hv) (hgen _)
      · exact (hS l E m D C iw ι wt R' q Q n 𝒜 hy act hr x hirr χ v hv hgen z.1 (h0 z.1) z.2).1
      · exact (hS l E m D C iw ι wt R' q Q n 𝒜 hy act hr x hirr χ v hv hgen z.1 (h0 z.1) z.2).2
    rw [FramedDeformation.EigenvalueOfGeneralizedEigenvector.eig_all act χ v hall, map_smul, hall, smul_comm]

theorem FramedDeformation.genEig_holds' (hX : FramedDeformation.TameSemisimpleStatements.T.TrX) (hR : FramedDeformation.GeneralizedEigenvectorStatements.T.Red) (hF : FramedDeformation.GeneralizedEigenvectorStatements.T.LocalOperatorsPreserveCommute)
    (hD : FramedDeformation.GeneralizedEigenvectorStatements.T.LocalGenEigenspaceDimLeFactorial) (hL : FramedDeformation.GeneralizedEigenvectorStatements.T.LocalRegularGenEigenspaceLine) : FramedDeformation.TameHeckeElementStatements.T.GenEig :=
  FramedDeformation.genEig_holds hX (FramedDeformation.LocallyNilpotentBaseChange.locNil_of hR hF hD) (FramedDeformation.LocallyNilpotentBaseChange.locSemi_of hR hL)

end
end
section
open NumberField Matrix
open AutomorphicComparison (Rp GLv)
set_option linter.unusedSectionVars false
noncomputable section
namespace FramedDeformation.GlDMain

theorem mem_iwahoriPowerSubgroup_of_proP {K : Type} [Field K] [NumberField K] {w : IsDedekindDomain.HeightOneSpectrum (𝓞 K)} {m M : ℕ}
    {g : GLv (Fin m) w} (hg : FramedDeformation.GlDSt.ProP g) : g ∈ NormFunctor.IwahoriPowerSubgroup w m M := by
  have iw : g ∈ TameTaylorWilesSystems.IwahoriSubgroup₃ w m := (FramedDeformation.IwahoriBorelFunctional.iwahori_eq_parahoric_m0 K w m) ▸ hg.1
  exact Subgroup.mem_inf.2 ⟨iw, Subgroup.subset_closure ⟨iw, fun i => ⟨1, by simp,
    by simpa using (Valued.toNormedField.norm_lt_one_iff).1 (hg.2 i)⟩⟩⟩

end FramedDeformation.GlDMain

theorem FramedDeformation.GeLSt.diamondEigenspaceDim_holds (h1 : FramedDeformation.GlDSt.T.SuppOne) : FramedDeformation.GeLSt.T.DiamondEigenspaceDim := by
  intro K _ w m ρ M ϖ u hG hT φ
  refine (Submodule.rank_mono (fun y hy => FramedDeformation.IwahoriRankBound.mem_proPIwahoriInvariants.2 fun g hg =>
    FramedDeformation.PermutationEvaluationInjective.mem_iso.1 (Submodule.mem_inf.1 hy).1 g (FramedDeformation.GlDMain.mem_iwahoriPowerSubgroup_of_proP hg))).trans ?_
  by_cases h0 : FramedDeformation.IwahoriRankBound.ProPIwahoriInvariants ρ = ⊥
  · rw [h0, rank_bot]; exact zero_le
  obtain ⟨y, hy, y0⟩ := (Submodule.ne_bot_iff _).1 h0
  refine FramedDeformation.IwahoriRankBound.rank_le hG.2 ?_
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · obtain ⟨q, q0, hq⟩ := FramedDeformation.BorelFunctionalRankZero.borel_functional_rank_zero hG
    exact ⟨q, q0, _, hq⟩
  · exact FramedDeformation.BorelCuspidalSupport.borelFunctionalOfCharacterSupport_holds (WeilDeligneTheory.ptV K w) m ρ hm hG (h1 (WeilDeligneTheory.ptV K w) m ρ hG ⟨y, y0, FramedDeformation.IwahoriRankBound.mem_proPIwahoriInvariants.1 hy⟩)

end
end
section

open FramedDeformation.GeneralizedEigenvectorStatements

namespace FramedDeformation.GlLMain

theorem rank_le_of_inf {V W : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
    (f : V →ₗ[ℂ] W) (S : Submodule ℂ V) (h : S ⊓ LinearMap.ker f = ⊥) :
    Module.rank ℂ S = Module.rank ℂ (S.map f) := by
  have inj : Function.Injective (f.domRestrict S) := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro x hx
    have hm : (x : V) ∈ S ⊓ LinearMap.ker f := ⟨x.2, by simpa using hx⟩
    rw [h] at hm
    exact Subtype.ext (by simpa using hm)
  have e := (LinearEquiv.ofInjective _ inj).rank_eq
  rw [LinearMap.range_domRestrict] at e
  exact e

end FramedDeformation.GlLMain

theorem FramedDeformation.uLine_holds (h1 : FramedDeformation.GlLSt.T.IwahoriReduction) (h2 : FramedDeformation.GlLSt.T.JacInj) (h3 : FramedDeformation.GlLSt.T.JacMult) :
    FramedDeformation.GeLSt.T.UOperatorGenEigenspaceLine := by
  intro K _ w m ρ M ϖ u hg ht ψ h0 hr1 hr2
  obtain ⟨χ, hχ, hle⟩ := h1 K w m ρ M ϖ u hg ht ψ
  have hinj := h2 K w m ρ ϖ χ (fun k => ψ (Sum.inr k)) hg ht.unif hχ h0
  have hm := h3 K w m ρ ϖ χ ψ hg ht.unif hχ h0 hr1 hr2
  have hk : FramedDeformation.GlLSt.IwahoriHeckeGenEigenspace ρ ϖ χ (fun k => ψ (Sum.inr k)) ⊓
      LinearMap.ker (SymplecticTransfer.LB.cv ρ.π (TameTaylorWilesSystems.ParahoricBlocks.UpperUnipotentGroup₃ w m)).mkQ = ⊥ := by
    rw [Submodule.ker_mkQ]; exact hinj
  calc Module.rank ℂ (JointGeneralisedEigenspace ρ M ϖ u ψ) ≤ Module.rank ℂ (FramedDeformation.GlLSt.IwahoriHeckeGenEigenspace ρ ϖ χ (fun k => ψ (Sum.inr k))) :=
        Submodule.rank_mono hle
    _ = _ := FramedDeformation.GlLMain.rank_le_of_inf _ _ hk
    _ ≤ 1 := hm

end
section

open scoped Classical NumberField
open IsDedekindDomain

noncomputable section
namespace FramedDeformation.GeneralizedEigenspaceEigenvector
open FramedDeformation.IwahoriTameCharacter FramedDeformation.IwahoriBorelCharacter FramedDeformation.IwahoriIsotypic FramedDeformation.IwahoriHeckeAgreement FramedDeformation.GeneralizedEigenvectorStatements

theorem m_pos {K : CharactersWithLocalConditions.Fld} [NumberField K] {w : TameTaylorWilesSystems.Pl K} {M : ℕ} {ϖ u : (TameTaylorWilesSystems.Fv w)ˣ}
    (hT : NormFunctor.TaylorWilesLocalData₂ M ϖ u) : 0 < M := by
  rcases Nat.eq_zero_or_pos M with h | h
  · exfalso
    have h1 := hT.dvd
    rw [h, zero_dvd_iff] at h1
    have h2 : Ideal.absNorm w.asIdeal ≠ 0 := fun e => w.ne_bot (Ideal.absNorm_eq_zero_iff.1 e)
    have h3 : Ideal.absNorm w.asIdeal ≠ 1 := fun e => w.isPrime.ne_top (Ideal.absNorm_eq_one_iff.1 e)
    omega
  · exact h

theorem ge_eig {K : CharactersWithLocalConditions.Fld} [NumberField K] {w : TameTaylorWilesSystems.Pl K} {m : ℕ} (ρ : AutomorphicComparison.Rp (AutomorphicComparison.GLv (Fin m) w)) {M : ℕ}
    {ϖ u : (TameTaylorWilesSystems.Fv w)ˣ} {ψ : Fin m ⊕ Fin m → ℂ} (hM : 0 < M) (hu : Valued.v (u : TameTaylorWilesSystems.Fv w) = 1) {y : ρ.Y}
    (hy : y ∈ JointGeneralisedEigenspace ρ M ϖ u ψ) : y ∈ TameTaylorWilesSystems.Iso ρ.π (NormFunctor.IwahoriPowerSubgroup w m M) 1 ∧
      (∀ j, ρ.π (NormFunctor.diagonalUnitAt u j) y = ψ (Sum.inl j) • y) ∧
      ∀ k, ∃ n : ℕ, ((opL ρ M ϖ u (Sum.inr k) - ψ (Sum.inr k) • 1) ^ n) y = 0 := by
  obtain ⟨hK, hI⟩ := Submodule.mem_inf.1 hy
  have hs := fun s => (Module.End.mem_maxGenEigenspace _ _ _).1 (Submodule.mem_iInf _ |>.1 hI s)
  refine ⟨hK, fun j => ?_, fun k => hs (Sum.inr k)⟩
  refine FramedDeformation.FiniteOrderGenEigenspace.gen_eig_fin (ρ.π (NormFunctor.diagonalUnitAt u j)) hM _ y ?_ (hs (Sum.inl j))
  rw [← map_pow]
  exact apply_eq_self_of_mem_iwahoriPower_isotypic hK (diU_pow_mem_iwahoriPowerSubgroup hu j (z := (u : TameTaylorWilesSystems.Fv w)) hu (by simp))

theorem _root_.FramedDeformation.iwahoriReduction_holds : FramedDeformation.GlLSt.T.IwahoriReduction := by
  intro K _ w m ρ M ϖ u _ hT ψ
  have hu := hT.unit
  have hM := m_pos hT
  have hgen : ∀ y : TameTaylorWilesSystems.Fv w, Valued.v y = 1 → ∃ e, Rep u M y e := fun y hy => by
    obtain ⟨e, z, hz, h⟩ := hT.gen y hy
    exact ⟨e, z, hz, h⟩
  by_cases h0 : JointGeneralisedEigenspace ρ M ϖ u ψ = ⊥
  · refine ⟨fun _ _ => 1, fun _ => ⟨rfl, fun _ _ _ _ => (mul_one 1).symm, fun _ _ => rfl⟩, ?_⟩
    rw [h0]; exact bot_le
  · obtain ⟨y0, hy0, hne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot h0
    have e0 := ge_eig ρ hM hu hy0
    have ha : ∀ j, Adm u M (ψ (Sum.inl j)) := fun j => adm_of ρ.π hu j hne e0.1 (e0.2.1 j)
    refine ⟨fun j => chi u M (ψ (Sum.inl j)), fun j => chi_tame hu (ha j) hgen, fun y hy => ?_⟩
    obtain ⟨hK, hE, hH⟩ := ge_eig ρ hM hu hy
    have hW := mem_iwahori_isotypic_of_eigen_diagonalUnitAt ρ.π hu ha hgen hK hE
    refine Submodule.mem_inf.2 ⟨hW, Submodule.mem_iInf _ |>.2 fun k => ?_⟩
    obtain ⟨n, hn⟩ := hH k
    have hag := heckeOp_iwahoriPower_eq_heckeOp_iwahori ρ.π hu ha hgen hT.unif (anti_first (m := m) (k.val + 1))
    refine (Module.End.mem_maxGenEigenspace _ _ _).2 ⟨n, ?_⟩
    exact (pow_agree _ _ _ hag.1 hag.2 (ψ (Sum.inr k)) n y hW).symm.trans hn

end FramedDeformation.GeneralizedEigenspaceEigenvector

end
end
section

open scoped Matrix Classical NumberField
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField IsDedekindDomain

noncomputable section
namespace FramedDeformation.HeckeCommutationAtLevel
open FramedDeformation.DefiniteUnitaryForms FramedDeformation.AuxiliaryLevelStatements FramedDeformation.DefiniteLevelStatements FramedDeformation.LevelCoinductionStatements FramedDeformation.LevelHeckeStatements
variable {l : ℕ} [Fact l.Prime] {m : ℕ} {E : Cf l} {D : GlobalLiftingData l E m} [NumberField D.L] {C : LocalRepCondition l m} {iw : Prop}
  {ι : Ql l ≃+* ℂ} {wt : (D.L →+* ℂ) → Fin m → ℤ} {R' : Rep m (Ol l)}

theorem hecke_eq_diagonalPowerOnSet (hD : D.Ok) {q : ℕ} {Q : TaylorWilesPrimes q} {n : ℕ} (hQ : Q.Ok l n D.F D.L D.T) (𝒜 : DefiniteAutomorphicForms E D C iw ι wt R')
    {A : Type} [CommRing A] (σ : OE E →+* A) (i : PlacesAwayFromTaylorWiles D Q) {f : 𝒜.Γ → 𝒜.ι₀ → A} (hf : f ∈ FormsOfLevelOverRing 𝒜 Q σ) :
    hkI 𝒜 Q σ i f = TameTaylorWilesSystems.hkR (FramedDeformation.LocalFactorTranslation.trGl (𝒜.Fc.i (frobeniusPlace i.1)) A 𝒜.ι₀) (TameTaylorWilesSystems.Kx (frobeniusPlace i.1) m) (TameTaylorWilesSystems.Kx (frobeniusPlace i.1) m) 1
      (TameTaylorWilesSystems.diagonalPowerOnSet (uf 𝒜 (frobeniusPlace i.1)) (TameTaylorWilesSystems.firstS m 1)) f := by
  have hw := FramedDeformation.LevelTranslationCommutation.goodPlace_plc i
  have hL : FramedDeformation.LocalFactorTranslation.LocalLevelFactor (𝒜.Fc.i (frobeniusPlace i.1)) (𝒜.Fc.p (frobeniusPlace i.1)) (Ulv 𝒜 Q) (TameTaylorWilesSystems.Kx (frobeniusPlace i.1) m) :=
    { pi := 𝒜.Fc.pi _ hw
      cm := 𝒜.Fc.cm _ hw
      iK := fun k hk => ⟨𝒜.Fc.iU _ hw k hk, Subgroup.mem_iInf.2 fun k' => MonoidHom.mem_ker.2
        (𝒜.Fc.po _ _ hw (FramedDeformation.LevelTranslationCommutation.goodPlace_wQ hD hQ k') (FramedDeformation.LevelTranslationCommutation.heckePlace_apart_taylorWilesPlace hD hQ i k') k)⟩
      pK := fun u hu => 𝒜.Fc.pU _ hw u hu.1 }
  have hrep : TameTaylorWilesSystems.RepOn (Ulv 𝒜 Q) (fun g => (𝒜.τ g).map σ) :=
    ⟨by simp [𝒜.A.rep.1], fun a ha b hb => by simp only [𝒜.A.rep.2 a ha.1 b hb.1, Matrix.map_mul]⟩
  have hinv : ∀ g h, (fun g => (𝒜.τ g).map σ) (g * 𝒜.Fc.i (frobeniusPlace i.1) h) = (fun g => (𝒜.τ g).map σ) g :=
    fun g h => by simp only [𝒜.A.inv _ hw g h]
  haveI : Finite (TameTaylorWilesSystems.Kx (frobeniusPlace i.1) m ⧸ TameTaylorWilesSystems.cap (TameTaylorWilesSystems.Kx (frobeniusPlace i.1) m) (TameTaylorWilesSystems.Kx (frobeniusPlace i.1) m)
      (TameTaylorWilesSystems.diagonalPowerOnSet (uf 𝒜 (frobeniusPlace i.1)) (TameTaylorWilesSystems.firstS m 1))) :=
    (TameTaylorWilesSystems.finIdx _ (frobeniusPlace i.1) m (fun _ => 0) (fun _ => 0) _).1
  exact FramedDeformation.LocalFactorHecke.hk_eq hL hrep hinv hf _

theorem mem_auxiliaryLevelSubgroup {𝒜 : DefiniteAutomorphicForms E D C iw ι wt R'} {q : ℕ} {Q : TaylorWilesPrimes q} {N : ℕ} {u : 𝒜.Γ} :
    u ∈ FramedDeformation.HeckeCommutationStatements.TaylorWilesCongruenceLevel 𝒜 Q N ↔ u ∈ 𝒜.U ∧ ∀ t, 𝒜.Fc.p (taylorWilesPlace (D := D) Q t) u ∈ TameTaylorWilesSystems.PrincipalCongruenceSubgroup₅ (taylorWilesPlace (D := D) Q t) m N := by
  simp [FramedDeformation.HeckeCommutationStatements.TaylorWilesCongruenceLevel, TameTaylorWilesSystems.Fac.levelAtPlaces, Subgroup.mem_iInf]

theorem Wn_inf_conj_eq_bot (𝒜 : DefiniteAutomorphicForms E D C iw ι wt R') {q : ℕ} (Q : TaylorWilesPrimes q) (N : ℕ) :
    ∀ x : 𝒜.Γ, FramedDeformation.HeckeCommutationStatements.TaylorWilesCongruenceLevel 𝒜 Q N ⊓ 𝒜.Δ.map (MulAut.conj x).toMonoidHom = ⊥ := fun x =>
  eq_bot_iff.2 ((inf_le_inf_right _ fun _ hu => (mem_auxiliaryLevelSubgroup.1 hu).1).trans (𝒜.neat x).le)

theorem levelSubgroup_le_auxiliaryLevelSubgroup (𝒜 : DefiniteAutomorphicForms E D C iw ι wt R') {q : ℕ} (Q : TaylorWilesPrimes q) (N : ℕ) : Ulv 𝒜 Q ≤ FramedDeformation.HeckeCommutationStatements.TaylorWilesCongruenceLevel 𝒜 Q N := by
  intro u hu
  rw [Ulv, Subgroup.mem_inf, Subgroup.mem_iInf] at hu
  refine mem_auxiliaryLevelSubgroup.2 ⟨hu.1, fun t => ?_⟩
  rw [MonoidHom.mem_ker.1 (hu.2 t)]; exact one_mem _

theorem cut (𝒜 : DefiniteAutomorphicForms E D C iw ι wt R') {q : ℕ} (Q : TaylorWilesPrimes q) :
    ∀ u ∈ 𝒜.U, u ∉ Ulv 𝒜 Q → ∃ N0, ∀ N ≥ N0, u ∉ FramedDeformation.HeckeCommutationStatements.TaylorWilesCongruenceLevel 𝒜 Q N := by
  intro u hu hv
  have : ∃ t, 𝒜.Fc.p (taylorWilesPlace (D := D) Q t) u ≠ 1 := by
    by_contra h
    simp only [not_exists, not_not] at h
    exact hv (Subgroup.mem_inf.2 ⟨hu, Subgroup.mem_iInf.2 fun t => MonoidHom.mem_ker.2 (h t)⟩)
  obtain ⟨t, ht⟩ := this
  obtain ⟨N0, hN0⟩ := FramedDeformation.LevelSubgroupSeparation.eventually_not_mem_congruenceSubgroup ht
  exact ⟨N0, fun N hN hw => hN0 N hN ((mem_auxiliaryLevelSubgroup.1 hw).2 t)⟩
end FramedDeformation.HeckeCommutationAtLevel

open FramedDeformation.DefiniteUnitaryForms FramedDeformation.AuxiliaryLevelStatements FramedDeformation.DefiniteLevelStatements FramedDeformation.LevelCoinductionStatements FramedDeformation.LevelHeckeStatements

theorem FramedDeformation.HeckeCommutationAtLevel.heckeCommutesOnLevelForms_of (hC : FramedDeformation.HeckeCommutationStatements.T.HeckeOperatorsCommuteOnQlForms) : FramedDeformation.LevelHeckeStatements.T.HeckeCommutesOnLevelForms := by
  intro l _ E m D _ C iw ι wt R' q Q n 𝒜 hD hQ hdec A _ σ i j f hf
  have hjf := FramedDeformation.LevelHeckePreservation.heckePreservesLevelForms_holds l E m D C iw ι wt R' q Q n 𝒜 hD hQ hdec A σ j f hf
  have hif := FramedDeformation.LevelHeckePreservation.heckePreservesLevelForms_holds l E m D C iw ι wt R' q Q n 𝒜 hD hQ hdec A σ i f hf
  rw [FramedDeformation.HeckeCommutationAtLevel.hecke_eq_diagonalPowerOnSet hD hQ 𝒜 σ i hjf, FramedDeformation.HeckeCommutationAtLevel.hecke_eq_diagonalPowerOnSet hD hQ 𝒜 σ j hf,
    FramedDeformation.HeckeCommutationAtLevel.hecke_eq_diagonalPowerOnSet hD hQ 𝒜 σ j hif, FramedDeformation.HeckeCommutationAtLevel.hecke_eq_diagonalPowerOnSet hD hQ 𝒜 σ i hf]
  funext x
  rw [← sub_eq_zero]
  have hfi : Finite (FramedDeformation.HeckeCoefficientCommutation₂.HeckeCosetSpace (frobeniusPlace i.1) m (TameTaylorWilesSystems.diagonalPowerOnSet (uf 𝒜 (frobeniusPlace i.1)) (TameTaylorWilesSystems.firstS m 1))) := (TameTaylorWilesSystems.finIdx _ (frobeniusPlace i.1) m (fun _ => 0) (fun _ => 0) _).1
  have hfj : Finite (FramedDeformation.HeckeCoefficientCommutation₂.HeckeCosetSpace (frobeniusPlace j.1) m (TameTaylorWilesSystems.diagonalPowerOnSet (uf 𝒜 (frobeniusPlace j.1)) (TameTaylorWilesSystems.firstS m 1))) := (TameTaylorWilesSystems.finIdx _ (frobeniusPlace j.1) m (fun _ => 0) (fun _ => 0) _).1
  letI := Fintype.ofFinite (FramedDeformation.HeckeCoefficientCommutation₂.HeckeCosetSpace (frobeniusPlace i.1) m (TameTaylorWilesSystems.diagonalPowerOnSet (uf 𝒜 (frobeniusPlace i.1)) (TameTaylorWilesSystems.firstS m 1)))
  letI := Fintype.ofFinite (FramedDeformation.HeckeCoefficientCommutation₂.HeckeCosetSpace (frobeniusPlace j.1) m (TameTaylorWilesSystems.diagonalPowerOnSet (uf 𝒜 (frobeniusPlace j.1)) (TameTaylorWilesSystems.firstS m 1)))
  rw [FramedDeformation.HeckeCoefficientCommutation₂.comm_sum _ _ (𝒜.Fc.i (frobeniusPlace i.1)) (𝒜.Fc.i (frobeniusPlace j.1)) (fun _ _ _ => rfl) (fun _ _ _ => rfl) (TameTaylorWilesSystems.diagonalPowerOnSet (uf 𝒜 (frobeniusPlace i.1)) (TameTaylorWilesSystems.firstS m 1)) (TameTaylorWilesSystems.diagonalPowerOnSet (uf 𝒜 (frobeniusPlace j.1)) (TameTaylorWilesSystems.firstS m 1))]
  let e := Fintype.equivFin (((FramedDeformation.HeckeCoefficientCommutation₂.HeckeCosetSpace (frobeniusPlace i.1) m (TameTaylorWilesSystems.diagonalPowerOnSet (uf 𝒜 (frobeniusPlace i.1)) (TameTaylorWilesSystems.firstS m 1))) × (FramedDeformation.HeckeCoefficientCommutation₂.HeckeCosetSpace (frobeniusPlace j.1) m (TameTaylorWilesSystems.diagonalPowerOnSet (uf 𝒜 (frobeniusPlace j.1)) (TameTaylorWilesSystems.firstS m 1)))) ⊕ ((FramedDeformation.HeckeCoefficientCommutation₂.HeckeCosetSpace (frobeniusPlace i.1) m (TameTaylorWilesSystems.diagonalPowerOnSet (uf 𝒜 (frobeniusPlace i.1)) (TameTaylorWilesSystems.firstS m 1))) × (FramedDeformation.HeckeCoefficientCommutation₂.HeckeCosetSpace (frobeniusPlace j.1) m (TameTaylorWilesSystems.diagonalPowerOnSet (uf 𝒜 (frobeniusPlace j.1)) (TameTaylorWilesSystems.firstS m 1)))))
  rw [← Equiv.sum_comp e.symm]
  obtain ⟨N, hsep⟩ := FramedDeformation.LevelSubgroupSeparation.sep_ex 𝒜.neat (FramedDeformation.HeckeCommutationStatements.TaylorWilesCongruenceLevel 𝒜 Q) (fun N _ hu => (FramedDeformation.HeckeCommutationAtLevel.mem_auxiliaryLevelSubgroup.1 hu).1)
    (FramedDeformation.HeckeCommutationAtLevel.cut 𝒜 Q) (fun k => (FramedDeformation.HeckeCoefficientCommutation₂.pts (𝒜.Fc.i (frobeniusPlace i.1)) (𝒜.Fc.i (frobeniusPlace j.1)) (TameTaylorWilesSystems.diagonalPowerOnSet (uf 𝒜 (frobeniusPlace i.1)) (TameTaylorWilesSystems.firstS m 1)) (TameTaylorWilesSystems.diagonalPowerOnSet (uf 𝒜 (frobeniusPlace j.1)) (TameTaylorWilesSystems.firstS m 1)) x) (e.symm k))
  refine FramedDeformation.LevelRelationTransport.transport (OE E).subtype Subtype.val_injective σ (FramedDeformation.HeckeCommutationAtLevel.levelSubgroup_le_auxiliaryLevelSubgroup 𝒜 Q N)
    (FramedDeformation.HeckeCommutationAtLevel.Wn_inf_conj_eq_bot 𝒜 Q N) (FramedDeformation.DoubleCosetTestForm.repOn_mono 𝒜.A.rep fun _ hu => (FramedDeformation.HeckeCommutationAtLevel.mem_auxiliaryLevelSubgroup.1 hu).1)
    (fun k => (FramedDeformation.HeckeCoefficientCommutation₂.pts (𝒜.Fc.i (frobeniusPlace i.1)) (𝒜.Fc.i (frobeniusPlace j.1)) (TameTaylorWilesSystems.diagonalPowerOnSet (uf 𝒜 (frobeniusPlace i.1)) (TameTaylorWilesSystems.firstS m 1)) (TameTaylorWilesSystems.diagonalPowerOnSet (uf 𝒜 (frobeniusPlace j.1)) (TameTaylorWilesSystems.firstS m 1)) x) (e.symm k)) (fun k => FramedDeformation.HeckeCoefficientCommutation₂.sumSignCoeff (e.symm k)) hsep ?_ f hf
  intro g hg
  rw [Equiv.sum_comp e.symm (fun s => FramedDeformation.HeckeCoefficientCommutation₂.sumSignCoeff s • g ((FramedDeformation.HeckeCoefficientCommutation₂.pts (𝒜.Fc.i (frobeniusPlace i.1)) (𝒜.Fc.i (frobeniusPlace j.1)) (TameTaylorWilesSystems.diagonalPowerOnSet (uf 𝒜 (frobeniusPlace i.1)) (TameTaylorWilesSystems.firstS m 1)) (TameTaylorWilesSystems.diagonalPowerOnSet (uf 𝒜 (frobeniusPlace j.1)) (TameTaylorWilesSystems.firstS m 1)) x) s)),
    ← FramedDeformation.HeckeCoefficientCommutation₂.comm_sum (𝒜.Fc.tr (frobeniusPlace i.1) (Ql l) 𝒜.ι₀) (𝒜.Fc.tr (frobeniusPlace j.1) (Ql l) 𝒜.ι₀) _ _
      (fun _ _ _ => rfl) (fun _ _ _ => rfl), sub_eq_zero]
  exact congrFun (hC l E m D C iw ι wt R' q Q n 𝒜 hD hQ hdec N i j g hg) x

theorem FramedDeformation.LevelHeckeStatements.heckeCommutesOnLevelForms_holds : FramedDeformation.LevelHeckeStatements.T.HeckeCommutesOnLevelForms := FramedDeformation.HeckeCommutationAtLevel.heckeCommutesOnLevelForms_of FramedDeformation.HeckeCommutationStatements.heckeOperatorsCommuteOnQlForms_holds

end
end
