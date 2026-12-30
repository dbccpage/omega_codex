import Mathlib

set_option maxSynthPendingDepth 1

noncomputable section
namespace ShtukaTheory.Abelian.Reference.Approx.Bertini
open Polynomial

theorem exists_extend {R S Ω : Type} [CommRing R] [CommRing S] [Algebra R S] [Algebra.IsIntegral R S] [FaithfulSMul R S]
    [Field Ω] [IsAlgClosed Ω] (φ : R →+* Ω) : ∃ ψ : S →+* Ω, ψ.comp (algebraMap R S) = φ := by
  have := RingHom.ker_isPrime φ
  obtain ⟨Q, _, _⟩ : Nonempty ((RingHom.ker φ).primesOver S) := inferInstance
  let _ := φ.kerLift.toAlgebra
  have : FaithfulSMul (R ⧸ RingHom.ker φ) Ω := (faithfulSMul_iff_algebraMap_injective _ _).2 φ.kerLift_injective
  let ψ : (S ⧸ Q) →ₐ[R ⧸ RingHom.ker φ] Ω := IsAlgClosed.lift
  exact ⟨ψ.toRingHom.comp (Ideal.Quotient.mk Q), RingHom.ext fun r => ψ.commutes (Ideal.Quotient.mk _ r)⟩

theorem exists_le_map {α β : Type} {f : α → β} {s : Multiset α} {t : Multiset β} (h : t ≤ s.map f) : ∃ r ≤ s, t = r.map f := by
  obtain ⟨s⟩ := s
  obtain ⟨t⟩ := t
  obtain ⟨l, p, h⟩ : t.Subperm (s.map f) := h
  obtain ⟨r, le, rfl⟩ := List.sublist_map_iff.1 h
  exact ⟨r, le.subperm, Quot.sound p.symm⟩

theorem exists_resolvents {R : Type} [CommRing R] [IsDomain R] {P : R[X]} (mo : P.Monic) (ir : Irreducible P) :
    ∃ G : Finset R[X], (∀ g ∈ G, g.Monic ∧ Irreducible g ∧ 2 ≤ g.natDegree) ∧
      ∀ (D : Type) [CommRing D] [IsDomain D] (φ : R →+* D) (f : D[X]), f.Monic → f ∣ P.map φ → 0 < f.natDegree →
        f.natDegree < P.natDegree → ∃ g ∈ G, ∃ i, g.eval₂ φ (f.coeff i) = 0 := by
  classical
  obtain ⟨S, _, _, _, _, _, s, hs⟩ : ∃ (S : Type) (_ : CommRing S) (_ : IsDomain S) (_ : Algebra R S) (_ : Algebra.IsIntegral R S)
      (_ : FaithfulSMul R S) (s : Multiset S), P.map (algebraMap R S) = (s.map (X - C ·)).prod := by
    let L := AlgebraicClosure (FractionRing R)
    have : FaithfulSMul R L := .trans R (FractionRing R) L
    refine ⟨integralClosure R L, inferInstance, inferInstance, inferInstance, inferInstance, .tower_bot R _ L, _,
      Splits.eq_prod_roots_of_monic ?_ (mo.map _)⟩
    refine Splits.of_splits_map_of_injective (i := algebraMap _ L) Subtype.val_injective (IsAlgClosed.splits _) fun a h =>
      ⟨⟨a, P, mo, ?_⟩, rfl⟩
    rw [map_map, ← IsScalarTower.algebraMap_eq] at h
    exact (eval_map _ _).symm.trans (isRoot_of_mem_roots h)
  refine ⟨{g ∈ (s.powerset.toFinset ×ˢ Finset.range P.natDegree).image
    fun x => minpoly R ((x.1.map (X - C ·)).prod.coeff x.2) | 2 ≤ g.natDegree}, fun g h => ?_, fun D _ _ φ f fm dv pos lt => ?_⟩
  · obtain ⟨h, d⟩ := Finset.mem_filter.1 h
    obtain ⟨x, -, rfl⟩ := Finset.mem_image.1 h
    exact ⟨minpoly.monic (Algebra.IsIntegral.isIntegral _), minpoly.irreducible (Algebra.IsIntegral.isIntegral _), d⟩
  obtain ⟨Ω, _, _, j, inj⟩ : ∃ (Ω : Type) (_ : Field Ω) (_ : IsAlgClosed Ω) (j : D →+* Ω), Function.Injective j :=
    ⟨AlgebraicClosure (FractionRing D), inferInstance, inferInstance, (algebraMap (FractionRing D) _).comp (algebraMap D _),
      (algebraMap (FractionRing D) (AlgebraicClosure (FractionRing D))).injective.comp (IsFractionRing.injective D (FractionRing D))⟩
  obtain ⟨ψ, hψ⟩ := exists_extend (S := S) (j.comp φ)
  have mp (r : Multiset S) : (r.map (X - C ·)).prod.map ψ = ((r.map ψ).map (X - C ·)).prod := by
    simp [Polynomial.map_multiset_prod]
  have le := roots.le_of_dvd ((mo.map φ).map j).ne_zero (Polynomial.map_dvd j dv)
  rw [map_map, ← hψ, ← map_map, hs, mp, roots_multiset_prod_X_sub_C] at le
  obtain ⟨r, le, hr⟩ := exists_le_map le
  have e : (r.map (X - C ·)).prod.map ψ = f.map j := by
    rw [mp, ← hr, ← (IsAlgClosed.splits _).eq_prod_roots_of_monic (fm.map j)]
  have Fm : (r.map (X - C ·)).prod.Monic := monic_multisetProd_X_sub_C r
  have Fd : (r.map (X - C ·)).prod.natDegree = f.natDegree := by rw [← Fm.natDegree_map ψ, e, fm.natDegree_map]
  obtain ⟨i, hi⟩ : ∃ i, (r.map (X - C ·)).prod.coeff i ∉ (algebraMap R S).range := by
    by_contra! h
    obtain ⟨q, hq, qd, qm⟩ := lifts_and_natDegree_eq_and_monic ((lifts_iff_coeff_lifts _).2 h) Fm
    have : q ∣ P := (map_dvd_map _ (FaithfulSMul.algebraMap_injective R S) qm).1 <| by
      rw [hq, hs]; exact Multiset.prod_dvd_prod_of_le (Multiset.map_le_map le)
    rcases ir.dvd_iff.1 this with u | u
    · have := natDegree_eq_zero_of_isUnit u; omega
    · have := natDegree_le_of_dvd u.dvd qm.ne_zero; omega
  have il := le_natDegree_of_ne_zero (p := (r.map (X - C ·)).prod) (n := i) fun h => hi (h ▸ zero_mem _)
  refine ⟨_, Finset.mem_filter.2 ⟨Finset.mem_image_of_mem _ (a := (r, i)) (by simp [le]; omega),
    (minpoly.two_le_natDegree_iff (Algebra.IsIntegral.isIntegral _)).2 hi⟩, i, inj ?_⟩
  rw [hom_eval₂, ← coeff_map, ← e, coeff_map, ← hψ, ← hom_eval₂, ← aeval_def, minpoly.aeval, map_zero, map_zero]

variable {k : Type} [Field k]

theorem exists_newton {A : Type} [CommRing A] (g : A[X]) {s r d : A} (h : s ∣ g.eval r) (u : s ∣ 1 - g.derivative.eval r * d) (n : ℕ) :
    ∃ P, s ∣ P - r ∧ s ^ (n + 1) ∣ g.eval P := by
  induction n with
  | zero => exact ⟨r, by simp, by simpa⟩
  | succ n ih =>
    obtain ⟨P, a, b⟩ := ih
    have c : s ∣ g.eval P := (dvd_pow_self _ n.succ_ne_zero).trans b
    obtain ⟨z, hz⟩ := g.binomExpansion P (g.eval P * -d)
    refine ⟨P + g.eval P * -d, by convert a.add (c.mul_right (-d)) using 1; ring, ?_⟩
    rw [hz, pow_succ]
    convert mul_dvd_mul b ((u.sub ((a.trans (sub_dvd_eval_sub P r g.derivative)).mul_right d)).add (c.mul_right (z * d ^ 2))) using 1
    ring

theorem exists_no_root {A : Type} [CommRing A] [IsDomain A] [Algebra k A] (g : A[X][X]) (no : ∀ P, g.eval P ≠ 0) (f : k[X])
    (hf : g.map constantCoeff = f.map (algebraMap k A)) (sep : ∀ r, f.eval r = 0 → f.derivative.eval r ≠ 0) :
    ∃ c : A, c ≠ 0 ∧ ∀ φ : A →ₐ[k] k, φ c ≠ 0 → ∀ Q, (g.map (mapRingHom φ)).eval Q ≠ (0 : k[X]) := by
  classical
  have f0 : f ≠ 0 := fun h => sep 0 (by simp [h]) (by simp [h])
  have ev {B : Type} [CommRing B] (g : B[X][X]) (P : B[X]) : (g.eval P).coeff 0 = (g.map constantCoeff).eval (P.coeff 0) :=
    (eval_map_apply constantCoeff P).symm
  have (r : f.roots.toFinset) : ∃ P, X ∣ P - C (algebraMap k A r) ∧ X ^ ((g.coeff 0).natDegree + 1) ∣ g.eval P := by
    have z : f.eval r.1 = 0 := isRoot_of_mem_roots (Multiset.mem_toFinset.1 r.2)
    refine exists_newton g (d := C (algebraMap k A (f.derivative.eval r.1)⁻¹)) ?_ ?_ _
    · rw [X_dvd_iff, ev, hf, coeff_C_zero, eval_map_apply, z, map_zero]
    · rw [X_dvd_iff, coeff_sub, coeff_mul_C, ev, ← derivative_map, hf, derivative_map, coeff_C_zero, eval_map_apply, ← map_mul,
        mul_inv_cancel₀ (sep _ z)]
      simp
  choose P P0 dv using this
  refine ⟨∏ r, (g.eval (P r %ₘ X ^ ((g.coeff 0).natDegree + 1))).leadingCoeff, Finset.prod_ne_zero_iff.2 fun r _ => by simpa using no _,
    fun φ hc Q hQ => hc ?_⟩
  set g' : k[X][X] := g.map (mapRingHom φ) with hg
  obtain ⟨Q, hQ, dQ⟩ : ∃ Q, g'.eval Q = 0 ∧ Q.natDegree ≤ (g.coeff 0).natDegree := by
    by_cases z : g'.coeff 0 = 0
    · exact ⟨0, by rwa [← coeff_zero_eq_eval_zero], by simp⟩
    · exact ⟨Q, hQ, (natDegree_le_of_dvd (IsRoot.dvd_coeff_zero hQ) z).trans (by rw [coeff_map]; exact natDegree_map_le)⟩
  have e : g'.map constantCoeff = f := by
    ext i
    simpa [hg] using congrArg (fun p => φ (p.coeff i)) hf
  have z : f.eval (Q.coeff 0) = 0 := by rw [← e, ← ev, hQ, coeff_zero]
  let r : f.roots.toFinset := ⟨Q.coeff 0, by simp [f0, z]⟩
  have y0 : ((P r).map (φ : A →+* k) - Q).coeff 0 = 0 := by simpa using congrArg φ (X_dvd_iff.1 (P0 r))
  obtain ⟨w, hw⟩ := g'.binomExpansion Q ((P r).map φ - Q)
  have mp (P : A[X]) : g'.eval (P.map φ) = (g.eval P).map φ := eval_map_apply (mapRingHom (φ : A →+* k)) P
  have : X ^ ((g.coeff 0).natDegree + 1) ∣ (P r).map φ - Q := by
    refine prime_X.pow_dvd_of_dvd_mul_left _ (a := g'.derivative.eval Q + w * ((P r).map φ - Q)) ?_ ?_
    · rw [X_dvd_iff, coeff_add, mul_coeff_zero, y0, ev, ← derivative_map, e]
      simpa using sep _ z
    · have := Polynomial.map_dvd (φ : A →+* k) (dv r)
      rw [add_sub_cancel, hQ, mp] at hw
      rw [hw, Polynomial.map_pow, map_X] at this
      convert this using 1; ring
  have eq : (P r %ₘ X ^ ((g.coeff 0).natDegree + 1)).map φ = Q := by
    rw [map_modByMonic _ (monic_X_pow _), Polynomial.map_pow, map_X, modByMonic_eq_of_dvd_sub (monic_X_pow _) this,
      modByMonic_eq_self_iff (monic_X_pow _)]
    exact degree_lt_degree (by simpa [Nat.lt_succ_iff] using dQ)
  rw [← eq, mp] at hQ
  rw [map_prod]
  exact Finset.prod_eq_zero (Finset.mem_univ r) ((coeff_map (φ : A →+* k) _).symm.trans (by rw [hQ, coeff_zero]))

theorem exists_simple {R : Type} [CommRing R] [IsDomain R] [CharZero R] [UniqueFactorizationMonoid R] {g : R[X]} (mo : g.Monic)
    (ir : Irreducible g) : ∃ c : R, c ≠ 0 ∧ ∀ φ : R →+* k, φ c ≠ 0 → ∀ r, g.eval₂ φ r = 0 → g.derivative.eval₂ φ r ≠ 0 := by
  have := AdjoinRoot.isDomain_of_prime ir.prime
  have := mo.finite_adjoinRoot
  have d : g.natDegree ≠ 0 := (mo.natDegree_pos_of_not_isUnit ir.not_isUnit).ne'
  obtain ⟨c, h, dv⟩ := (Algebra.IsIntegral.isIntegral (R := R) (AdjoinRoot.mk g g.derivative)).isAlgebraic.exists_nonzero_dvd
    (mem_nonZeroDivisors_of_ne_zero (AdjoinRoot.mk_ne_zero_of_natDegree_lt mo (by simpa using d) (natDegree_derivative_lt d)))
  exact ⟨c, h, fun φ n r z e => n (by simpa [e] using _root_.map_dvd (AdjoinRoot.lift φ r z) dv)⟩

variable {σ : Type} [CharZero k]

theorem exists_eval_ne {ι : Type} [Finite ι] {c : ι → MvPolynomial σ k} (h : ∀ i, c i ≠ 0) (a : σ → ℤ) {q : ℤ} (hq : q ≠ 0) :
    ∃ t : σ → ℤ, (∀ j, t j ≡ a j [ZMOD q]) ∧ ∀ i, MvPolynomial.eval (fun j => (t j : k)) (c i) ≠ 0 := by
  have := Fintype.ofFinite ι
  by_contra! n
  refine Finset.prod_ne_zero_iff.2 (fun i (_ : i ∈ Finset.univ) => h i) <|
    MvPolynomial.funext_set (fun j => Set.range fun z : ℤ => ((a j + q * z : ℤ) : k))
      (fun j => Set.infinite_range_of_injective fun x y e => by simpa [hq] using e) fun x hx => ?_
  choose z hz using fun j => hx j trivial
  obtain ⟨i, hi⟩ := n (fun j => a j + q * z j) (by simp [Int.ModEq])
  obtain rfl := _root_.funext hz
  rw [map_prod, map_zero]
  exact Finset.prod_eq_zero (Finset.mem_univ i) hi

def line (a b : σ → ℤ) : MvPolynomial σ k →+* k[X] := MvPolynomial.eval₂Hom C fun j => (a j : k[X]) + X * (b j : k[X])

theorem exists_line {P : (MvPolynomial σ k)[X]} (mo : P.Monic) (ir : Irreducible P) : ∃ a b, Irreducible (P.map (line a b)) := by
  obtain ⟨G, hG, res⟩ := exists_resolvents mo ir
  choose c c0 hc using fun g : G => exists_simple (k := k) (hG g g.2).1 (hG g g.2).2.1
  obtain ⟨a, -, ha⟩ := exists_eval_ne c0 0 one_ne_zero
  let L : MvPolynomial σ k →+* (MvPolynomial σ k)[X] :=
    MvPolynomial.eval₂Hom (C.comp MvPolynomial.C) fun j => (a j : (MvPolynomial σ k)[X]) + X * C (MvPolynomial.X j)
  have (g : G) := exists_no_root (g.1.map L) (fun Q h => by
      let back : (MvPolynomial σ k)[X] →+* MvPolynomial σ k :=
        eval₂RingHom (MvPolynomial.eval₂Hom MvPolynomial.C fun j => MvPolynomial.X j - (a j : MvPolynomial σ k)) 1
      have e : back.comp L = .id _ := MvPolynomial.ringHom_ext (by simp [back, L]) (fun j => by
        simp only [L, RingHom.comp_apply, MvPolynomial.eval₂Hom_X', map_add, map_mul, map_intCast]; simp [back])
      have := eval_map_apply (p := g.1.map L) back Q
      rw [h, map_map, e, map_id, map_zero] at this
      exact (hG g g.2).2.1.not_isRoot_of_natDegree_ne_one (by have := (hG g g.2).2.2; omega) this)
    (g.1.map (MvPolynomial.eval fun j => (a j : k)))
    (by rw [map_map, map_map]; congr 1; exact MvPolynomial.ringHom_ext (by simp [L]) (by simp [L]))
    (by simpa only [derivative_map, eval_map] using hc g _ (ha g))
  choose d d0 hd using this
  obtain ⟨b, -, hb⟩ := exists_eval_ne d0 0 one_ne_zero
  have pos := mo.natDegree_pos_of_not_isUnit ir.not_isUnit
  have deg := mo.natDegree_map (line a b)
  refine ⟨a, b, (mo.map _).irreducible_iff_natDegree.2 ⟨fun h => by rw [h, natDegree_one] at deg; omega, fun f f' m m' e => ?_⟩⟩
  rw [← e, m.natDegree_mul m'] at deg
  by_contra! n
  obtain ⟨g, mem, i, h⟩ := res _ (line a b) f m ⟨f', e.symm⟩ (by omega) (by omega)
  refine hd ⟨g, mem⟩ (MvPolynomial.aeval fun j => (b j : k)) (hb _) (f.coeff i) ?_
  rw [map_map, eval_map, ← h]
  congr 1
  exact MvPolynomial.ringHom_ext (by simp [L, line]) (by simp [L, line, Int.cast_comm])

end ShtukaTheory.Abelian.Reference.Approx.Bertini
