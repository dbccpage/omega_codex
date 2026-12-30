import Gln.Results.Clauses.AutomorphicForms.Functoriality.BlockDiagonalEmbedding
import Gln.Results.Clauses.AutomorphicForms.Functoriality.LocalParameterCharacters
import Gln.Results.Clauses.GaloisRepresentations.CompatibleSystems.IsobaricSum
import Gln.Results.Clauses.LFunctions.Poles.NormCharacters

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open NumberField Filter Matrix Complex
open scoped Classical ComplexConjugate Pointwise

noncomputable section
namespace MainClauses.ArithmeticGeometry.FunctorialOperations
open AutomorphicRepresentationsGL WeilDeligneTheory SymmetricPowerDeduction.Loc LocalLanglandsTheory
open CharactersWithLocalConditions (Fld Gal)
open AutomorphicTensorProduct (Isob dualI twI satI)
open BaseChangeAndInduction (pE)
namespace Std

variable {k : Fld} [NumberField k] {s n m : ℕ} {r : GL (Fin n) ℂ →* GL (Fin m) ℂ} {A Y : Isob k}

theorem decompose (A : Isob k) : ∃ (s : ℕ) (f : Fin s → Isob k) (x : Fin s → ℝ), (∀ i, AutomorphicTensorProduct.Unit (f i)) ∧ A = ∑ i, (f i).map (normTwist (x i)) := by
  obtain ⟨s, π, rfl⟩ := IsobaricReciprocityDirectSums.exists_fam A
  choose π₀ x u e using fun i => ReciprocityAllWeights.GaloisAwayFromEll.exists_unitary (π i).2 (π i).f
  refine ⟨s, fun i => {AutomorphicTensorProduct.cf (π₀ i) (π i).2}, x, fun i => Pairs.unit (u i), (Multiset.sum_map_singleton _).symm.trans ((IsobaricReciprocityDirectSums.sum_fam π _).trans ?_)⟩
  exact Finset.sum_congr rfl fun i _ => congrArg _ (congrArg (AutomorphicTensorProduct.cf · (π i).2) (e i))

theorem exists_rec (h : AutomorphicTensorProduct.rank A = n) (v) : ∃ V : ComplexWeilDeligne (ptV k v) n, IsLocalReciprocityFinite A v V := by
  rw [← h, ← Grand.dim A v]
  exact WeilDeligneTheory.monodromy_and_kummer_and_steinberg.2.2.2.2.1.surj _ _

theorem trace_eq (al : St_alg) (alg : IsAlgebraic r) {g g' : GL (Fin n) ℂ} (h : ∀ j : ℕ, (g ^ j).val.trace = (g' ^ j).val.trace) : (r g).val.trace = (r g').val.trace := by
  rw [trace_eq_sum_roots_charpoly, trace_eq_sum_roots_charpoly,
    al.charpoly n m r g g' alg (al.newton n _ _ fun j => by rw [← Units.val_pow_eq_pow_val, h, Units.val_pow_eq_pow_val])]

theorem sq_real {w l} {J : GL (Fin n) ℂ} (h : IsLocalReciprocityReal A w l J) (u : ℂˣ) : (J * l u) ^ 2 = l (star u * -1 * u) := by
  rw [sq, map_mul, map_mul, ← h.2.1, ← mul_assoc (l _), ← h.2.2.1 u (star u) rfl]
  simp only [mul_assoc]

theorem pow_real {w l l'} {J J' : GL (Fin n) ℂ} (h : IsLocalReciprocityReal A w l J) (h' : IsLocalReciprocityReal A w l' J') (u : ℂˣ) (j : ℕ) :
    ((J * l u) ^ j).val.trace = ((J' * l' u) ^ j).val.trace := by
  obtain ⟨j, rfl | rfl⟩ := j.even_or_odd'
  · rw [pow_mul, pow_mul, sq_real h, sq_real h', ← map_pow, ← map_pow, h.1, h'.1]
  · rw [pow_succ', pow_succ' (J' * _), pow_mul, pow_mul, sq_real h, sq_real h', ← map_pow, ← map_pow, mul_assoc J, mul_assoc J', ← map_mul, ← map_mul,
      h.2.2.2, h'.2.2.2]

variable {f : Fin s → Isob k} {x : Fin s → ℝ} {β : ComplexLGroup k (fun _ => k) (fun i => AutomorphicTensorProduct.rank (f i)) →* GL (Fin n) ℂ} (st : IsStandard β)
  {l : Lift.Parameters (E := fun _ => k) k f} (par : IsParameter x l)

variable (x β l) in
def complexLiftParameter (w : InfinitePlace k) : ℂˣ →* GL (Fin n) ℂ := β.comp (twist x (l.inf w) (fun u => 2 * Real.log ‖(u : ℂ)‖) fun a b => by
  rw [Units.val_mul, norm_mul, Real.log_mul (norm_ne_zero_iff.2 a.ne_zero) (norm_ne_zero_iff.2 b.ne_zero), ofReal_add, mul_add])
variable (x β l) in
def finiteLiftParameter (v : AutomorphicTensorProduct.Pl k) : (ptV k v).W × SU2 →* GL (Fin n) ℂ := β.comp (twist x (l.fin v) (fun g => deg k (ptV k v).P g.1 * Real.log (ptV k v).q) fun a b => by
  rw [← add_mul, ← Int.cast_add]
  exact congrArg (fun z : ℤ => (z : ℂ) * _) (weil.mul (ptV k v) _ a.1.2 _ b.1.2))

include st par
theorem recC' (w) : IsLocalReciprocityComplex (∑ i, (f i).map (normTwist (x i))) w (complexLiftParameter x β l w) := fun u => by
  rw [trC_sum, ← l.lies]
  exact (trace_standard st _).trans (Finset.sum_congr rfl fun i _ => par.complex w u i 1)

theorem isLocalReciprocityReal_complexLift (w : RP k) : IsLocalReciprocityReal (∑ i, (f i).map (normTwist (x i))) w (complexLiftParameter x β l w.1) (β (compact (l.J w))) := by
  refine ⟨recC' st par _, ?_, fun u u' e => ?_, fun u => ?_⟩
  · rw [← map_mul, ← map_mul, (l.isReal w).2.2.1]
    show _ = β (_ * central x (2 * Real.log ‖((-1 : ℂˣ) : ℂ)‖))
    simp [central_zero]
  · show β _ * β (_ * central x (2 * Real.log ‖(u : ℂ)‖)) = β (_ * central x (2 * Real.log ‖(u' : ℂ)‖)) * β _
    rw [← map_mul, ← map_mul, e, norm_conj, mul_assoc, central_comm x _ (compact (l.J w)), ← mul_assoc, ← mul_assoc, ← map_mul, ← map_mul, (l.isReal w).2.2.2.1 u u' e]
  · rw [trR_sum, ← l.lies]
    refine (congrArg (fun g : GL (Fin n) ℂ => g.val.trace) (map_mul β _ _).symm).trans ((trace_standard st _).trans (Finset.sum_congr rfl fun i _ => par.real w u i 1 ?_))
    exact ((1 : Gal k)⁻¹ * (l.J w).right * 1).2

theorem recF' (v g) : (finiteLiftParameter x β l v g).val.trace = character (ptV k v) (finiteParameter (ptV k v) (∑ i, (f i).map (normTwist (x i)))) g.1 g.2.val := by
  rw [← characterAt_ptV, characterAt_sum]
  refine (trace_standard st _).trans (Finset.sum_congr rfl fun i _ => (par.fin v g i 1 ?_).trans ?_)
  · rw [← (l.isFin v g).1]
    exact ((1 : Gal k)⁻¹ * (l.fin v g).right * 1).2
  · simp only [OneMemClass.coe_one, inv_one, one_smul, one_mul, mul_one]

theorem of_complex (al : St_alg) (lo : St_local) (alg : IsAlgebraic r) (rk : AutomorphicTensorProduct.rank Y = m) (h : IsComplexLift (E := fun _ => k) f x (r.comp β) Y) :
    (∀ v V, IsLocalReciprocityFinite (∑ i, (f i).map (normTwist (x i))) v V → ∃! T, IsWeilDeligneComposite r V T) ∧ IsLift r (∑ i, (f i).map (normTwist (x i))) Y := by
  have key (v V) (a : IsLocalReciprocityFinite (∑ i, (f i).map (normTwist (x i))) v V) := lo (ptV k v) n m r V (finiteParameter (ptV k v) Y) (finiteLiftParameter x β l v) alg a.1 ((Grand.dim Y v).trans rk)
    (fun g => a.2 ▸ recF' st par v g) fun g => ((h l).1 v g).trans (characterAt_ptV Y v _ _)
  have c (w l') (a : IsLocalReciprocityComplex (∑ i, (f i).map (normTwist (x i))) w l') : IsLocalReciprocityComplex Y w (r.comp l') := fun u =>
    (trace_eq al alg (g' := complexLiftParameter x β l w u) fun j => by rw [← map_pow, ← map_pow, a, recC' st par]).trans ((h l).2.2 w u)
  refine ⟨fun v V a => (key v V a).1, fun v V T a => (key v V a).2 T, fun w l' J a => ⟨c _ _ a.1, ?_, fun u u' e => ?_, fun u => ?_⟩, c⟩
  · exact (map_mul r _ _).symm.trans (congrArg r a.2.1)
  · exact (map_mul r _ _).symm.trans ((congrArg r (a.2.2.1 u u' e)).trans (map_mul r _ _))
  · refine (congrArg (fun g : GL (Fin m) ℂ => g.val.trace) (map_mul r _ _).symm).trans ((trace_eq al alg (pow_real a (isLocalReciprocityReal_complexLift st par w) u)).trans ?_)
    exact (congrArg (fun g => (r g).val.trace) (map_mul β _ _).symm).trans ((h l).2.1 w u)

omit st par

theorem frobenius (A : Isob k) : ∀ᶠ v in cofinite, ∀ (V : ComplexWeilDeligne (ptV k v) n), IsLocalReciprocityFinite A v V →
    (V.ρ ⟨_, (weil.phi (ptV k v)).1⟩).charpoly.roots = satI A v := (Loc.sph_ae compatibilityPrerequisites_holds A).mono fun v s _ a =>
  (System.pol_iff (charpoly_monic _)).1 (System.charpoly_eq compatibilityPrerequisites_holds.supercuspidalCorrespondence₅ a.2 s _ (weil.phi (ptV k v)).2.1)

theorem weak (al : St_alg) (alg : IsAlgebraic r) (rk : AutomorphicTensorProduct.rank A = n) (ex : ∀ v V, IsLocalReciprocityFinite A v V → ∃! T, IsWeilDeligneComposite r V T) (h : IsLift r A Y) : IsWeakLift r A Y := by
  filter_upwards [frobenius (n := n) A, frobenius (n := m) Y] with v a y g e
  obtain ⟨V, p⟩ := exists_rec rk v
  obtain ⟨T, t, -⟩ := ex v V p
  rw [← y T (h.fin v V T p t), ← t.1 _ (V.ρ.toHomUnits _) rfl]
  exact congrArg _ (al.charpoly n m r _ _ alg (((System.pol_iff (charpoly_monic _)).2 e).trans ((System.pol_iff (charpoly_monic _)).2 (a V p)).symm))

theorem weak_unique (rk : AutomorphicTensorProduct.rank A = n) {Y'} (h : IsWeakLift r A Y) (h' : IsWeakLift r A Y') : Y = Y' := by
  refine AutomorphicTensorProduct.strongMultiplicityOneNonunitary_holds compatibilityPrerequisites_holds.inn k Y Y' ?_
  filter_upwards [frobenius (n := n) A, h, h'] with v a y y'
  obtain ⟨V, p⟩ := exists_rec rk v
  exact (y (V.ρ.toHomUnits _) (a V p)).symm.trans (y' _ (a V p))

theorem twist_zero (A : Isob k) : A.map (normTwist (0 : ℝ)) = A := (Multiset.map_congr rfl fun π _ => LFunctionPoles.twist_zero π).trans (Multiset.map_id' A)

end Std
open MainClauses.ArithmeticGeometry.FunctorialOperations.Std

variable (al : St_alg) (lo : St_local) (C : ComplexLifts)
include al lo C

theorem agreement : Agreement := fun k _ => ⟨decompose, fun s n f u rk => ⟨exists_standard rk, fun m r β alg st => ⟨holomorphic st alg, fun x Y => by
  obtain ⟨-, -, ⟨l⟩, c⟩ := C k s (fun _ => k) f fun i => ⟨le_rfl, u i⟩
  obtain ⟨⟨Z, z, -⟩, -, -, c'⟩ := (c x).2 m _ (holomorphic st alg)
  have key (Y) (y) := of_complex st ((c x).1 l) al lo alg (c' Y y).1 y
  have rk' : AutomorphicTensorProduct.rank (∑ i, (f i).map (normTwist (x i))) = n := by simp only [rank_sum, rank_twist, rk]
  exact ⟨fun y => (key Y y).2, fun y => weak_unique rk' (weak al alg rk' (key Z z).1 (key Z z).2) (weak al alg rk' (key Z z).1 y) ▸ z⟩⟩⟩⟩

theorem unitLift {k : Fld} [NumberField k] {n m : ℕ} {r : GL (Fin n) ℂ →* GL (Fin m) ℂ} {A Y : Isob k} (alg : IsAlgebraic r) (rk : AutomorphicTensorProduct.rank A = n) (y : IsLift r A Y) (uA : AutomorphicTensorProduct.Unit A) :
    AutomorphicTensorProduct.Unit Y ∧ Riemann Y 0 (poles Y) ∧ ∀ (x : ℝ) (d : ℤ), HasDegree r d →
      IsLift r (A.map (normTwist x)) (Y.map (normTwist (d * x : ℝ))) ∧ Riemann (Y.map (normTwist (d * x : ℝ))) (d * x) (poles Y) := by
  obtain ⟨⟨β, st⟩, ag⟩ := (agreement al lo C k).2 1 n (fun _ => A) (fun _ => uA) ((Fin.sum_univ_one _).trans rk)
  obtain ⟨hol, ag⟩ := ag m r β alg st
  replace ag (x : ℝ) (Z) : IsComplexLift (E := fun _ => k) (fun _ : Fin 1 => A) (fun _ => x) (r.comp β) Z ↔ IsLift r (A.map (normTwist x)) Z := by
    rw [ag, Fin.sum_univ_one]
  obtain ⟨-, -, ⟨l⟩, c⟩ := C k 1 (fun _ => k) (fun _ => A) fun _ => ⟨le_rfl, uA⟩
  obtain ⟨-, ⟨r₀, form⟩, -, c₀⟩ := (c fun _ => 0).2 m _ hol
  have y' : IsLift r (A.map (normTwist (0 : ℝ))) Y := by rwa [twist_zero]
  obtain ⟨Y₀, y₀, -, -, e, ri⟩ := (c₀ Y ((ag 0 Y).2 y')).2 r₀ 0 form fun z => by
    have : β (central (fun _ => 0) z) = 1 := Units.ext ((standard_central st 0 z).trans (by rw [ofReal_zero, mul_zero, exp_zero, one_smul]; rfl))
    rw [MonoidHom.comp_apply, this, map_one, ofReal_zero, mul_zero, exp_zero, one_smul]
    rfl
  rw [twist_zero] at e
  subst e
  refine ⟨y₀.1, ri, fun x d deg => ?_⟩
  obtain ⟨⟨Z, z, -⟩, -, -, c₁⟩ := (c fun _ => x).2 m _ hol
  obtain ⟨Y₁, y₁, -, -, e, ri⟩ := (c₁ Z z).2 r₀ (d * x) form fun z => by
    rw [MonoidHom.comp_apply, deg _ _ (exp_ne_zero _) (standard_central st x z), ← exp_int_mul, ofReal_mul, ofReal_intCast, mul_left_comm]
  have same : Y₁ = Y := by
    obtain ⟨-, F, a, b, -⟩ := y₀
    obtain ⟨-, F', a', b', -⟩ := y₁
    have := (a l F').1 ((a' l F').2 rfl)
    exact eq_of_recF (.of_forall fun v => by rw [b, b', this])
  rw [same] at e ri
  rw [← e]
  exact ⟨(ag x Z).1 z, ri⟩

theorem algebraicLifts : AlgebraicLifts := fun k _ n m r A alg rk => by
  obtain ⟨s, f, x, u, e⟩ := decompose A
  obtain ⟨β, st⟩ := exists_standard (k := k) (n := fun i => AutomorphicTensorProduct.rank (f i)) (N := n) (by
    rw [← rk, e, rank_sum]
    exact Finset.sum_congr rfl fun i _ => (rank_twist _ _).symm)
  obtain ⟨-, -, ⟨l⟩, c⟩ := C k s (fun _ => k) f fun i => ⟨le_rfl, u i⟩
  obtain ⟨⟨Z, z, -⟩, -, -, c'⟩ := (c x).2 m _ (holomorphic st alg)
  obtain ⟨ex, z'⟩ := of_complex st ((c x).1 l) al lo alg (c' Z z).1 z
  have rc := recC' st ((c x).1 l)
  have rr := isLocalReciprocityReal_complexLift st ((c x).1 l)
  rw [← e] at ex z' rc rr
  have w {Y} := weak (Y := Y) al alg rk ex
  refine ⟨fun v => ⟨exists_rec rk v, ex v⟩, fun w => ⟨_, rc w⟩, fun w => ⟨_, _, rr w⟩, ⟨Z, z', fun Y y => weak_unique rk (w y) (w z')⟩,
    fun Y => ⟨⟨w, fun y => ?_⟩, fun y => ⟨?_, unitLift al lo C alg rk y⟩⟩⟩
  · rwa [← weak_unique rk (w z') y]
  · rw [← weak_unique rk (w z') (w y)]
    exact (c' Z z).1

end MainClauses.ArithmeticGeometry.FunctorialOperations
