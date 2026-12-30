import Gln.Results.AllFields.LHomomorphisms.TransferEntries

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open NumberField Filter Matrix Complex
open scoped Classical Pointwise

noncomputable section
namespace MainClauses.ArithmeticGeometry.Rest.Hom
open AutomorphicRepresentationsGL WeilDeligneTheory SymmetricPowerDeduction.Loc LocalLanglandsTheory FunctorialOperations LGroupGaloisRepresentations
open CharactersWithLocalConditions (Fld Gal)
open AutomorphicTensorProduct (Isob dualI)
open LGroupGaloisRepresentations.Hom
open Transfer (Grp IsGlobal)
open scoped ComplexConjugate

variable {k : Fld} [NumberField k] {s s' s'' m m' : ℕ} {E : Fin s → Fld} {E' : Fin s' → Fld} {E'' : Fin s'' → Fld} [∀ i, NumberField (E i)] [∀ i, NumberField (E' i)] [∀ i, NumberField (E'' i)]
  {n' : Fin s' → ℕ} {f : ∀ i, Isob (E i)} {f' : ∀ i, Isob (E'' i)} (x : Fin s → ℝ) {x' : Fin s'' → ℝ} (l : Lift.Parameters k f) (l' : Lift.Parameters k f')

def finHom (v : AutomorphicTensorProduct.Pl k) : WW k (ptV k v).P × SU2 →* ComplexLGroup k E fun i => AutomorphicTensorProduct.rank (f i) :=
  Std.twist x (l.fin v) (fun g => deg k (ptV k v).P g.1 * Real.log (ptV k v).q) fun a b => by
    rw [← add_mul, ← Int.cast_add]
    exact congrArg (fun z : ℤ => (z : ℂ) * _) (weil.mul (ptV k v) _ a.1.2 _ b.1.2)

def infHom (w : InfinitePlace k) : ℂˣ →* ComplexLGroup k E fun i => AutomorphicTensorProduct.rank (f i) :=
  Std.twist x (l.inf w) (fun z => 2 * Real.log ‖(z : ℂ)‖) fun a b => by
    rw [Units.val_mul, norm_mul, Real.log_mul (norm_ne_zero_iff.2 a.ne_zero) (norm_ne_zero_iff.2 b.ne_zero), ofReal_add, mul_add]

theorem twistC_right (w z) : (normTwistComplex x l w z).right = 1 := (mul_one _).trans (l.isInf w z).1
theorem twistR_right (w z) : (normTwistReal x l w z).right = (l.J w).right := (congrArg (_ * ·) (twistC_right x l w.1 z)).trans (mul_one _)

theorem relations (w : RP k) : compact (l.J w) * compact (l.J w) = normTwistComplex x l w.1 (-1) ∧
    ∀ z z' : ℂˣ, (z' : ℂ) = conj (z : ℂ) → compact (l.J w) * normTwistComplex x l w.1 z = normTwistComplex x l w.1 z' * compact (l.J w) := by
  refine ⟨?_, fun z z' e => ?_⟩
  · rw [← map_mul, (l.isReal w).2.2.1, normTwistComplex, Units.val_neg, Units.val_one, norm_neg, norm_one, Real.log_one, ofReal_zero, mul_zero, Std.central_zero, mul_one]
  · rw [normTwistComplex, normTwistComplex, e, Complex.norm_conj, mul_assoc, Std.central_comm, ← mul_assoc, ← mul_assoc, ← map_mul, ← map_mul, (l.isReal w).2.2.2.1 z z' e]

variable {x} {u : ComplexLGroup k E (fun i => AutomorphicTensorProduct.rank (f i)) →* ComplexLGroup k E' n'} {u' : ComplexLGroup k E'' (fun i => AutomorphicTensorProduct.rank (f' i)) →* ComplexLGroup k E' n'} {A A' : ∀ j, Isob (E' j)}

theorem eq_of_conj (h' : ∀ i, k ≤ E' i) (o : IsOver u) (a : IsTransfer f x u A) (a' : IsTransfer f' x' u' A')
    (c : ∀ᶠ v in cofinite, IsDualConjugate (u ∘ normTwistFinite x l v) (u' ∘ normTwistFinite x' l' v)) : A = A' :=
  funext fun j => eq_ae (h' j) (c.mono fun v ⟨b, b1, e⟩ t g q => by
    rw [← (a l j t).1 v g q, ← (a' l' j t).1 v g q]
    refine .symm ((congrArg (fun y => (y.left j t).val.trace) (e g)).trans (AdicHom.trace_conj _ _ b1 _ _ ?_))
    rw [Function.comp_apply, o, FunctorialityConsequences.fix_iff, twistF_right]
    exact q)

theorem lift_iff (h : ∀ i, k ≤ E i ∧ AutomorphicTensorProduct.Unit (f i)) (h'' : ∀ i, k ≤ E'' i ∧ AutomorphicTensorProduct.Unit (f' i)) {r : _ →* GL (Fin m) ℂ} {r' : _ →* GL (Fin m') ℂ} (H : IsHolomorphic r) (H' : IsHolomorphic r')
    (e : ∀ v g, (r (normTwistFinite x l v g)).val.trace = (r' (normTwistFinite x' l' v g)).val.trace) (Y) : IsComplexLift f x r Y ↔ IsComplexLift f' x' r' Y := by
  obtain ⟨Z, z, one⟩ := (((complex k s E f h).2.2.2 x).2 m r H).1
  obtain ⟨Z', z', one'⟩ := (((complex k s'' E'' f' h'').2.2.2 x').2 m' r' H').1
  obtain rfl : Z = Z' := eq_of_characterAt fun v g p c => ((z l).1 v (⟨g, p⟩, c)).symm.trans ((e ..).trans ((z' l').1 v (⟨g, p⟩, c)))
  exact ⟨fun y => one Y y ▸ z', fun y => one' Y y ▸ z⟩

section
variable (h : ∀ i, k ≤ E i) (h' : ∀ i, k ≤ E' i) (h'' : ∀ i, k ≤ E'' i) (hu : IsLHomomorphism u) (hu' : IsLHomomorphism u') (a : IsTransfer f x u A) (a' : IsTransfer f' x' u' A)
include h h' h'' hu hu' a a'

theorem conj_fin (v) : IsDualConjugate (u ∘ normTwistFinite x l v) (u' ∘ normTwistFinite x' l' v) :=
  Hom.conj h h' h'' hu hu' (finHom x l v) (finHom x' l' v) (fun _ => ⟨_, _, _, rfl⟩) (fun _ => ⟨_, _, _, rfl⟩)
    (fun g => Subtype.ext ((twistF_right l' v g).trans (twistF_right l v g).symm)) fun g j y p => by
      replace p : (y : GQ)⁻¹ * (normTwistFinite x l v g).right * y ∈ Gal (E' j) := p
      rw [twistF_right] at p
      exact ((a l j y).1 v g p).trans ((a' l' j y).1 v g p).symm

theorem conj_inf (w) (e : l'.e w = l.e w) : IsDualConjugate (u ∘ normTwistComplex x l w) (u' ∘ normTwistComplex x' l' w) :=
  Hom.conj h h' h'' hu hu' (infHom x l w) (infHom x' l' w) (fun _ => ⟨_, _, _, rfl⟩) (fun _ => ⟨_, _, _, rfl⟩)
    (fun z => (twistC_right x' l' w z).trans (twistC_right x l w z).symm) fun z j y _ => ((a l j y).2.2 w z).trans (by
      rw [← e]
      exact ((a' l' j y).2.2 w z).symm)

theorem conj_real (w : RP k) (e : l'.e w.1 = l.e w.1) : IsDualConjugate (u ∘ Sum.elim (normTwistComplex x l w.1) (normTwistReal x l w)) (u' ∘ Sum.elim (normTwistComplex x' l' w.1) (normTwistReal x' l' w)) := by
  obtain ⟨S, hS⟩ := Lift.weilImage ((infHom x l w.1).prod (infHom x' l' w.1)) (compact (l.J w), compact (l'.J w)) (Prod.ext (relations x l w).1 (relations x' l' w).1)
    fun z z' p => Prod.ext ((relations x l w).2 z z' p) ((relations x' l' w).2 z z' p)
  replace hS (p) : p ∈ S ↔ ∃ z, p = (normTwistComplex x l w.1 z, normTwistComplex x' l' w.1 z) ∨ p = (normTwistReal x l w z, normTwistReal x' l' w z) := hS p
  have eJ : (l'.J w).right = (l.J w).right := Subtype.ext (AlgEquiv.ext fun b => (l.e w.1).injective (.trans (by
    rw [← e]
    exact (l'.isReal w).2.1 b) ((l.isReal w).2.1 b).symm))
  obtain ⟨c, c1, H⟩ := Hom.conj h h' h'' hu hu' ((MonoidHom.fst _ _).comp S.subtype) ((MonoidHom.snd _ _).comp S.subtype) (by
    rintro ⟨p, hp⟩
    obtain ⟨z, rfl | rfl⟩ := (hS p).1 hp
    exacts [⟨_, _, _, rfl⟩, ⟨_, _, _, twistR_eq x l w z⟩]) (by
    rintro ⟨p, hp⟩
    obtain ⟨z, rfl | rfl⟩ := (hS p).1 hp
    exacts [⟨_, _, _, rfl⟩, ⟨_, _, _, twistR_eq x' l' w z⟩]) (by
    rintro ⟨p, hp⟩
    obtain ⟨z, rfl | rfl⟩ := (hS p).1 hp
    exacts [(twistC_right x' l' w.1 z).trans (twistC_right x l w.1 z).symm, (twistR_right x' l' w z).trans (eJ.trans (twistR_right x l w z).symm)]) (by
    rintro ⟨p, hp⟩ j y q
    obtain ⟨z, rfl | rfl⟩ := (hS p).1 hp
    · refine ((a l j y).2.2 w.1 z).trans ?_
      rw [← e]
      exact ((a' l' j y).2.2 w.1 z).symm
    · replace q : (y : GQ)⁻¹ * (normTwistReal x l w z).right * y ∈ Gal (E' j) := q
      rw [twistR_right] at q
      refine ((a l j y).2.1 w z q).trans ?_
      rw [← e]
      exact ((a' l' j y).2.1 w z (by rwa [eJ])).symm)
  refine ⟨c, c1, ?_⟩
  rintro (z | z)
  exacts [H ⟨_, (hS _).2 ⟨z, .inl rfl⟩⟩, H ⟨_, (hS _).2 ⟨z, .inr rfl⟩⟩]

theorem conj_global (un : ∀ i, AutomorphicTensorProduct.Unit (f i)) (un' : ∀ i, AutomorphicTensorProduct.Unit (f' i)) {D : Datum} (hD : D.IsLanglands) {φ φ'} (gl : IsGlobal D k f φ) (gl' : IsGlobal D k f' φ')
    (x0 : x = 0) (x0' : x' = 0) : IsDualConjugate (u ∘ compact ∘ φ) (u' ∘ compact ∘ φ') := by
  have B := Pairs.base hD
  refine Hom.conj h h' h'' hu hu' (compact.comp φ) (compact.comp φ') (fun g => ⟨φ g, 0, 0, by rw [Std.central_zero, mul_one]; rfl⟩)
    (fun g => ⟨φ' g, 0, 0, by rw [Std.central_zero, mul_one]; rfl⟩) (fun g => Subtype.ext ((gl'.1 g).trans (gl.1 g).symm)) fun g j y p => ?_
  replace p : (y : GQ)⁻¹ * (φ g).right * y ∈ Gal (E' j) := p
  rw [gl.1] at p
  obtain ⟨b, hb⟩ := D.onto y
  obtain ⟨c, d, z, R, Y, hY, z0, e, key⟩ := split hD gl h h' un hu a j
  obtain ⟨c', d', z', R', Y', hY', z0', e', key'⟩ := split hD gl' h'' h' un' hu' a' j
  obtain ⟨N, T, t, tr⟩ := exists_attached_sum_trace B hY Finset.univ
  obtain ⟨N', T', t', tr'⟩ := exists_attached_sum_trace B hY' Finset.univ
  have mem : D.H (inc (E' j)) (b⁻¹ * g * b) := (Transfer.Global.mem B _).2 (by rw [Subgroup.mem_comap, map_mul, map_mul, map_inv, hb]; exact p)
  replace key := key y 0 g b hb p
  replace key' := key' y 0 g b hb p
  simp only [Std.central_zero, mul_one, zero_mul, Complex.exp_zero, one_mul] at key key'
  simp only [z0 x0, Pi.zero_apply, twist_zero] at e
  simp only [z0' x0', Pi.zero_apply, twist_zero] at e'
  exact (key.trans (tr _ mem).symm).trans ((((B.lawsA (E' j)).inj _ _ _ _ _ _ t t').1 (e.symm.trans e') _ mem).trans (key'.trans (tr' _ mem).symm).symm)
end

omit [∀ i, NumberField (E' i)] in
theorem conj_local {D : Datum} (hD : D.IsLanglands) {φ φ'} (gl : IsGlobal D k f φ) (gl' : IsGlobal D k f' φ') (o : IsOver u) (o' : IsOver u')
    (c : IsDualConjugate (u ∘ compact ∘ φ) (u' ∘ compact ∘ φ')) {P : Ideal (𝓞 Qb)} (hP : P.IsMaximal) {l l'} (hl : Lift.IsFin k f P l) (hl' : Lift.IsFin k f' P l') :
    IsDualConjugate (u ∘ compact ∘ l) (u' ∘ compact ∘ l') := by
  obtain ⟨p, y, rfl⟩ := (Pairs.base hD).weil.onto P hP
  obtain ⟨l₀, h₀, z⟩ := gl.fin p y
  obtain ⟨l₀', h₀', z'⟩ := gl'.fin p y
  obtain ⟨b, b1, e⟩ := Lift.fin_conj Lift.s_unitary h₀ hl
  obtain ⟨b', b1', e'⟩ := Lift.fin_conj Lift.s_unitary h₀' hl'
  obtain ⟨c, c1, H⟩ := c
  refine ⟨u' (compact b') * c * (u (compact b))⁻¹, ?_, fun g => ?_⟩
  · rw [SemidirectProduct.mul_right, SemidirectProduct.mul_right, SemidirectProduct.inv_right, o, o', c1, mul_one]
    exact mul_inv_eq_one.2 (b1'.trans b1.symm)
  · obtain ⟨z, z1, z2⟩ := z g
    obtain ⟨z', z1', z2'⟩ := z' g
    obtain rfl : z = z' := Subtype.ext (z1.trans z1'.symm)
    have := H z
    simp only [Function.comp_apply] at this ⊢
    simp only [e, e', z2, z2', map_mul, map_inv, this]
    group

theorem conjugacy : Conjugacy := fun k _ s' E' _ h' n' s E _ h f x u A un hu a s'' E'' _ h'' f' x' u' A' un' hu' a' => by
  refine ⟨fun l => ⟨?_, fun l' => ⟨?_, eq_of_conj l l' h' hu.1 a a'⟩⟩, fun D hD φ φ' gl gl' x0 x0' => ⟨?_, fun c => ?_⟩⟩
  · obtain ⟨-, p, ⟨l'⟩, -⟩ := complex k s'' E'' f' fun i => ⟨h'' i, un' i⟩
    choose inf isInf using fun w => (p.inf (l.e w)).1
    choose J isReal using fun w : RP k => ((p.inf (l.e w.1)).2 _ (isInf w.1)).2.1 (by rw [l.lies]; exact InfinitePlace.isReal_iff.1 w.2)
    exact ⟨⟨l'.fin, l'.isFin, l.e, l.lies, inf, isInf, J, isReal⟩, rfl⟩
  · rintro rfl
    exact ⟨conj_fin l l' h h' h'' hu hu' a a', conj_inf l l' h h' h'' hu hu' a a', conj_real l l' h h' h'' hu hu' a a'⟩
  · rintro rfl
    exact conj_global h h' h'' hu hu' a a' un un' hD gl gl' x0 x0'
  · obtain ⟨l⟩ := params h un
    obtain ⟨l'⟩ := params h'' un'
    subst x0 x0'
    refine eq_of_conj l l' h' hu.1 a a' (.of_forall fun v => ?_)
    rw [funext (twistF_zero l v), funext (twistF_zero l' v)]
    exact conj_local hD gl gl' hu.1 hu'.1 c (ptV k v).max (l.isFin v) (l'.isFin v)

theorem composition : Composition := fun k _ s' E' _ h' => by
  have both {p q : Prop} (i : p → q) (j : p) : p ∧ q := ⟨j, i j⟩
  refine both (fun first g y ug => ⟨fun s E _ h f x u A un hu a e => ?_, fun m m' r r' Y alg alg' a => ?_⟩) ?_
  · obtain ⟨i, b⟩ := (homs k s' E' h' g y ug).1
    exact first _ s E h f x u A un hu a s' E' h' g y _ _ ug i b e
  · have al : IsAlgebraicLGroupRep (r'.comp r) := by
      refine ⟨alg.1.imp fun N p => ⟨p.1, fun g q => by rw [MonoidHom.comp_apply, p.2 g q, map_one]⟩, fun p q => ?_⟩
      have pull : ∀ φ ∈ SatoTateMaximalCompact.regularFunctionsGL (Fin m), (fun a => φ (r ⟨a, 1⟩)) ∈ regularFunctionsOnDual₂ k E' fun j => AutomorphicTensorProduct.rank (g j) := by
        refine SatoTateMaximalCompact.ZariskiClosure.ind (fun b c => alg.2 b c) (fun b c => ?_) (fun c => algebraMap_mem _ c) (fun _ _ => add_mem) fun _ _ => mul_mem
        exact Set.mem_of_eq_of_mem (funext fun a => congrArg (fun z : GL (Fin m) ℂ => z.val b c) (map_inv (r.comp SemidirectProduct.inl) a).symm) (reg_inv (alg.2 b c))
      exact pull _ (alg' p q)
    refine ⟨al, fun Z => ?_⟩
    have rk := ((((complex k s' E' g fun i => ⟨h' i, ug i⟩).2.2.2 y).2 m r ((algebraic k s' E' h' _ m r).1 alg)).2.2.2 Y a).1
    obtain ⟨s, f, x, un, rfl⟩ := Std.decompose Y
    simp only [rank_sum, rank_twist] at rk
    obtain ⟨⟨β, st⟩, ag⟩ := (exactLifts.2.2.2.2.2.2.2.1 k).2 s m f un rk
    obtain ⟨H, ag⟩ := ag m' r' β alg' st
    obtain ⟨l⟩ := params (E := fun _ => k) (fun _ => le_rfl) un
    obtain ⟨l'⟩ := params h' ug
    refine (ag x Z).symm.trans (lift_iff l l' (fun i => ⟨le_rfl, un i⟩) (fun i => ⟨h' i, ug i⟩) H ((algebraic k s' E' h' _ _ _).1 al) (fun v γ => ?_) Z)
    have key (γ) : (β (finHom x l v γ)).val.trace = (r (finHom y l' v γ)).val.trace := by
      refine .trans ?_ ((a l').1 v γ).symm
      rw [Std.trace_standard st, characterAt_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      have := (((complex k s _ f fun i => ⟨le_rfl, un i⟩).2.2.2 x).1 l).fin v γ i 1 (one_mid ((weil.le (ptV k v)).2 γ.1.2).2)
      rwa [OneMemClass.coe_one, inv_one, one_mul, mul_one, one_smul] at this
    refine Std.trace_eq st_alg alg' fun j => ?_
    have := key (γ ^ j)
    rwa [map_pow, map_pow, map_pow, map_pow] at this
  rintro n' s E _ h f x u A un hu a s'' E'' _ h'' f' x' u' _ un' hu' a' rfl
  obtain ⟨l⟩ := params h un
  obtain ⟨l'⟩ := params h'' un'
  have c := conj_fin l l' h h' h'' hu hu' a a'
  refine ⟨fun t F _ hF n w B hw => ?_, fun m r Y alg => lift_iff l' l (fun i => ⟨h'' i, un' i⟩) (fun i => ⟨h i, un i⟩)
    ((algebraic k _ _ h'' _ _ _).1 (hu'.2 _ _ alg)) ((algebraic k _ _ h _ _ _).1 (hu.2 _ _ alg)) (fun v g => ?_) Y⟩
  · have p := (criterion k _ _ h _ _ h' _ _ u).2.2.2 t F hF n w hu hw
    obtain ⟨Z, z, one⟩ := ((homs k _ _ h f x un).2 t F n _ hF p).1
    obtain ⟨Z', z', one'⟩ := ((homs k _ _ h'' f' x' un').2 t F n _ hF ((criterion k _ _ h'' _ _ h' _ _ u').2.2.2 t F hF n w hu' hw)).1
    obtain rfl : Z = Z' := eq_of_conj l l' hF p.1 z z' (.of_forall fun v => (c v).elim fun b e => ⟨w b, (hw.1 b).trans e.1, fun g =>
      (congrArg w (e.2 g)).trans (by rw [map_mul, map_mul, map_inv]; rfl)⟩)
    exact ⟨fun y => one' B y ▸ z, fun y => one B y ▸ z'⟩
  · obtain ⟨b, -, e⟩ := c v
    refine (congrArg (fun y => (r y).val.trace) (e g)).trans ?_
    beta_reduce
    rw [map_mul, map_mul, map_inv, Units.val_mul, Units.val_mul, trace_units_conj]
    rfl

theorem lifts : Lifts := fun k _ s E _ h m => by
  have left {n} {r : ComplexLGroup k E n →* GL (Fin m) ℂ} {u} (g : IsGraph r u) (a j t) : (u a).left j t = r a := by
    rw [Subsingleton.elim j 0, Subsingleton.elim t (1 : Gal k), g.2]
  have alg {n} (r : ComplexLGroup k E n →* GL (Fin m) ℂ) (u) (g : IsGraph r u) : IsLHomomorphism u ↔ IsAlgebraicLGroupRep r := by
    refine ((criterion k s E h 1 _ (fun _ => le_rfl) _ _ u).1.trans (and_iff_right g.1)).trans (and_congr (exists_congr fun N => and_congr_right fun _ => forall₂_congr fun a _ =>
      ⟨fun e => (g.2 _).symm.trans (congrFun₂ e _ _), fun e => funext₂ fun j t => (left g ..).trans e⟩) ?_)
    simp only [left g]
    exact ⟨fun p => p 0 (1 : Gal k), fun p _ _ => p⟩
  refine ⟨fun n => ⟨fun r => ?_, fun u o => ?_, alg⟩, fun f x r Y un a => ?_⟩
  · exact ⟨.mk' (fun a => ⟨fun _ _ => r a, a.right⟩) fun a b => SemidirectProduct.ext (funext₂ fun _ _ => map_mul r a b) rfl, ⟨fun _ => rfl, fun _ => rfl⟩,
      fun u g => MonoidHom.ext fun a => SemidirectProduct.ext (funext₂ (left g a)) (g.1 a)⟩
  · refine ⟨.mk' (fun a => (u a).left 0 (1 : Gal k)) fun a b => ?_, ⟨o, fun _ => rfl⟩, fun r g => MonoidHom.ext fun a => (g.2 a).symm⟩
    rw [map_mul]
    exact mul_left _ _ 1 1 (one_mid (u a).right.2)
  obtain ⟨Z, z, one⟩ := (((complex k s E f fun i => ⟨h i, un i⟩).2.2.2 x).2 m r ((algebraic k s E h _ m r).1 a)).1
  have ae (l : Lift.Parameters k f) (Y) (p : ∀ᶠ v in cofinite, ∀ g, (r (normTwistFinite x l v g)).val.trace = characterAt Y (ptV k v).P g.1 g.2) : Y = Z :=
    eq_of_recF (p.mono fun v p => characters.1 _ _ _ fun g q c =>
      (characterAt_ptV Y v g c).symm.trans (((p (⟨g, q⟩, c)).symm.trans ((z l).1 v _)).trans (characterAt_ptV Z v g c)))
  refine ⟨fun u g => ?_, fun l => ⟨fun y => .of_forall (y l).1, fun p => ae l Y p ▸ z⟩⟩
  obtain ⟨l⟩ := params h un
  have eq (A) (b : IsTransfer f x u A) : A 0 = Z := ae l _ (.of_forall fun v γ => by
    have := (b l 0 1).1 v γ (one_mid ((weil.le (ptV k v)).2 γ.1.2).2)
    rwa [g.2, OneMemClass.coe_one, inv_one, one_mul, mul_one, one_smul] at this)
  refine ⟨fun b => (eq _ b : Y = Z) ▸ z, fun y => ?_⟩
  obtain ⟨A, b, -⟩ := ((homs k s E h f x un).2 1 _ _ u (fun _ => le_rfl) ((alg r u g).2 a)).1
  obtain rfl : A = fun _ => Y := funext fun j => by rw [Subsingleton.elim j 0, eq A b, one Y y]
  exact b

theorem result : Result := ⟨words, lGroupsMore.2, criterion, conjugacy, composition, lifts, entriesOf, weightsOf⟩

end MainClauses.ArithmeticGeometry.Rest.Hom
