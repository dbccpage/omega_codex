import Gln.Results.Clauses.AutomorphicForms.LanglandsParameters.ComparisonStatement
import Gln.Results.Clauses.AutomorphicForms.LanglandsParameters.ComparisonLaws
import Gln.Results.Clauses.AutomorphicForms.LanglandsParameters.LocalWeilGroup
import Gln.Results.Clauses.AutomorphicForms.LanglandsParameters.BrauerNesbitt
import Gln.Results.Clauses.AutomorphicForms.CuspFormCorrespondence.Steps
import Gln.Reciprocity.LocalLanglands.Consequences.BaseChange

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open NumberField Filter Matrix
open scoped Classical ComplexConjugate

namespace MainClauses.ArithmeticGeometry.Param
open LocalLanglandsTheory WeilDeligneTheory
open CharactersWithLocalConditions (Fld Gal)
open GeneralLinearForms.MainStatements₂ (Langlands Isobaric UnitaryRep WeilReal logNorm)
open Transfer.Global (mem)

theorem mem_weil {k : Fld} [NumberField k] {P : Ideal (𝓞 Qb)} (hP : P.IsMaximal) {p : ℕ} (hp : p.Prime) (m : (p : 𝓞 Qb) ∈ P) {σ : GQ} {n : ℤ} (d : Deg P p σ n)
    (g : σ ∈ Gal k) : σ ∈ WW k P := by
  let x := ptP ⊥ inferInstance P hP
  obtain ⟨-, -, one, q⟩ := weil.phi x
  have mx : algebraMap ℤ (𝓞 x.k) p ∈ x.v.asIdeal := by
    rw [← x.ov, map_natCast, Ideal.under, Ideal.mem_comap, map_natCast]
    exact m
  have dv := Ideal.absNorm_dvd_norm_of_mem mx
  have rk : Module.finrank ℚ x.k = 1 := IntermediateField.finrank_bot
  rw [Algebra.norm_algebraMap, RingOfIntegers.rank, rk, pow_one, ← q] at dv
  have e : GaloisComparison.qq x.k x.P = p := ((Nat.dvd_prime hp).1 (Int.natCast_dvd_natCast.1 dv)).resolve_left one.ne'
  have s : WW k P = x.W ⊓ Gal k := (weil.sub x (ptP k inferInstance P hP) ⟨bot_le, rfl⟩).1
  rw [s]
  refine ⟨(weil.mem x σ).2 ⟨n, CharactersWithLocalConditions.Gal_anti bot_le g, ?_⟩, g⟩
  rw [e]
  exact d

variable {L : Langlands} {D : Datum} {θ : L.Z ≃ₜ* D.Z} (J : Identifies L D θ)
include J

theorem compact (s : GeneralLinearForms.MainStatements₂.Shape.Splitting L) : GeneralLinearForms.Langlands.Compact D := by
  refine ⟨s.G, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, θ.symm.trans s.f, fun p σ n c d => ?_, fun u => ?_, ?_⟩
  · obtain ⟨p, hp⟩ := p
    have : Fact p.Prime := ⟨hp⟩
    obtain ⟨w, rfl, rfl⟩ := ((J.weil p).2 σ n).1 d
    obtain ⟨e, he⟩ := J.unit
    obtain ⟨y, rfl⟩ := e.surjective c
    have t := J.fin p (w, y) (e y) (he y)
    rw [gal_fin] at t
    exact (congrArg (fun z => (s.f z).1.toAdd) (θ.symm_apply_eq.2 t.symm)).trans (s.fin p (w, y))
  · obtain ⟨w, a, t⟩ := J.inf u
    refine (congrArg (fun z => (s.f z).1.toAdd) (θ.symm_apply_eq.2 t.symm)).trans ((s.inf w).trans (congrArg Real.log ?_))
    rw [sq, ← Quaternion.normSq_eq_norm_mul_self, a, Complex.sq_norm, Complex.normSq_apply]
    simp [Quaternion.normSq_def', sq]
  · obtain ⟨w, a, t⟩ := J.j
    refine (congrArg (fun z => (s.f z).1.toAdd) (θ.symm_apply_eq.2 t.symm)).trans ((s.inf w).trans ((congrArg Real.log ?_).trans Real.log_one))
    rw [sq, ← Quaternion.normSq_eq_norm_mul_self, a]
    simp [Quaternion.normSq_def']

variable (S : GeneralLinearForms.MainStatements₂.Spectrum.Free) (O : Dict.Edition) (h : ∀ (F : Type) [Field F] [NumberField F], L.Laws F)
include S O h

theorem exists_param {k : Fld} [NumberField k] (P : Isobaric k) : ∃ R : D.Z → LocalLanglandsTheory.Mat P.rank, IsDual θ (inc k) R P ∧ ∀ A, Dict.Same P A → IsAttachedParameter A D R := by
  obtain ⟨R, r, d⟩ := exists_dual J ((h k).bijection _) P
  obtain ⟨Y, -, y⟩ := (s_forms S k (O k)).2 P
  refine ⟨R, d, fun A s => ⟨s.1, r, ?_⟩⟩
  filter_upwards [s.2, y] with v e y
  rw [e]
  exact (s_unramified s_weil s_reps L D θ J k _ (h k) (O k) _ R P r d v _).2 y.2

variable (B : Base D)
include B

theorem dual (W : AutomorphicFormDictionary) (K : Key D) : ParametersDualUnderIso L θ := fun k _ => by
  refine ⟨fun z => (J.H_iff z).symm.trans (mem B _), fun n m P A r ρ p a => ?_⟩
  obtain ⟨R, d, f⟩ := exists_param J S O h P
  obtain ⟨X, x, u⟩ := (W.2 k).bijection.1 P
  have o : IsUnitaryRepOnSubgroup ⊤ fun z => (r z).val := ⟨fun _ _ _ _ => by rw [map_mul]; rfl, fun z _ => (r z).2.1, fun _ a => (a trivial).elim⟩
  have t (z : L.sub (inc k)) : (r z⁻¹).valᵀ.trace = (R (θ z)).trace := by
    rw [trace_transpose, d _ z.2, ← chi_inv ((h k).bijection _) P z.2]
    exact (p z⁻¹).symm
  refine (show _ ↔ A = X from ⟨u A, fun e => e ▸ x⟩).trans (((B.lawsA k).inj _ _ _ _ _ _ ((K k m A ρ).1 a) (f X x)).trans (.trans ?_
    (iso_iff ((on_mat ρ).top (f := fun z : L.sub (inc k) => θ z) (fun z => (mem B _).1 ((J.H_iff _).2 z.2)) fun z z' => map_mul θ z.1 z'.1) o.dual).symm))
  refine ⟨fun e z _ => (e _ ((J.H_iff _).2 z.2)).trans (t z).symm, fun e g m => ?_⟩
  obtain ⟨z, rfl⟩ := θ.surjective g
  exact (e ⟨z, (J.H_iff z).1 m⟩ trivial).trans (t _)

theorem meets (cA : Compatibility D) : Meets L := fun k _ P A s x => by
  obtain ⟨R, d, f⟩ := exists_param J S O h P
  have c := cA k A _ R (f A s)
  have off := ((h k).bijection (inc k)).off P
  have val {z : L.Z} {g : D.Z} {a : ℂ} (e : θ z = g) (on : D.H (inc k) g → (R g).trace = a) (no : ¬ D.H (inc k) g → a = 0) : L.χ (inc k) P z = conj a := by
    subst e
    by_cases m : z ∈ L.sub (inc k)
    · rw [← on ((J.H_iff z).2 m), d z m, Complex.conj_conj]
    · rw [no (mt (J.H_iff z).1 m), off z m, map_zero]
  have emb : along L.complex (L.gal x) k = D.emb (inc k) (θ x) := by
    rw [← J.complex, ← J.gal]
    rfl
  have cj (z) : θ (x⁻¹ * z * x) = (θ x)⁻¹ * θ z * θ x := by rw [map_mul, map_mul, map_inv]
  refine ⟨fun p hp 𝔓 g y e q => ?_, fun u w => ?_⟩
  · obtain rfl : 𝔓 = D.prime ⟨p, hp.out⟩ (θ x) := Ideal.ext fun a => (e a).trans (by
      rw [Datum.prime, Ideal.mem_comap, J.prime, J.gal]
      rfl)
    have eσ : L.gal (L.fin p (g.1, 1)) = L.gal x * L.gal (x⁻¹ * L.fin p g * x) * (L.gal x)⁻¹ := by
      rw [← gal_fin, ← map_inv, ← map_mul, ← map_mul]
      congr 1
      group
    have l := J.loc_eq x q eσ
    have M := B.weil.max ⟨p, hp.out⟩ (θ x)
    have H : D.H (inc k) (θ (x⁻¹ * L.fin p g * x)) ↔ L.gal (x⁻¹ * L.fin p g * x) ∈ Gal k := by rw [← J.gal]; exact mem B _
    refine val rfl (fun m => ?_) fun m => Tr.finiteParameterCharacter_eq_zero_of_notMem A (fun i => m (H.2 ((Subgroup.closure_le _).2 (fun _ f => f.1) i))) y
    rw [← l]
    refine c.fin _ _ y _ (mem_weil M.1 hp.out M.2 (n := g.1.val.2.toAdd) ((deg_conj_iff (D.gal (θ x))).2 ?_) (H.1 m))
    rw [J.gal, ← eσ]
    exact ((J.weil p).2 _ _).2 ⟨g.1, rfl, rfl⟩
  · obtain ⟨w₀, a, t⟩ := J.inf u
    obtain ⟨j, b, t'⟩ := J.j
    rw [emb]
    refine ⟨fun e => ?_, fun e => ?_⟩
    · obtain rfl : w = w₀ := Subtype.ext (Units.ext (e.trans a.symm))
      exact val (by rw [cj, t]) (fun _ => c.complex _ u) fun m => (m fun a => by simp [D.ι_gal]).elim
    · obtain rfl : w = j * w₀ := Subtype.ext (Units.ext (e.trans (by rw [← a, ← b]; rfl)))
      have drop : D.H (inc k) ((θ x)⁻¹ * (D.j * D.ι u) * θ x) ↔ D.H (inc k) ((θ x)⁻¹ * D.j * θ x) := by simp only [Datum.H, map_mul, D.ι_gal, mul_one]
      exact val (by rw [cj, map_mul, map_mul, t, t']) (fun m => c.real _ u (drop.1 m)) fun m => Tr.characterOnNontrivialCoset_of_not_isReal A (fun i => m (drop.2 ((B.weil.real k _ _).2 i))) u

end MainClauses.ArithmeticGeometry.Param
