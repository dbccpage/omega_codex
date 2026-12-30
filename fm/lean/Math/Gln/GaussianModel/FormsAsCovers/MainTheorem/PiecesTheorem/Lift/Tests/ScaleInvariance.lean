import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.Lift.Tests.FullNorm
import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.Lift.FirstTest.Main
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Fibres.FarTests.DirectImage
import Gln.GaussianModel.FormsAsCovers.Boundary.NearlyFlatSheaves.DivisorEquations

set_option backward.isDefEq.respectTransparency false

namespace FormsAsCovers.Summit.Generic

open CategoryTheory RamanujanBound RamanujanBound.Axes Transport Filter Topology Finset Robustness Robustness.Ranks Fibres Grand.GradedComplexes NumberField
open Grand.Limit (Divisors IsConvex)
open FormsAsCovers.Tests.Cox (ob const)
open FormsAsCovers.Near.Copy (whole)
open Infinity.True.Finite (isClosed_thick)
open FormsAsCovers.Shear (tw)

variable {ι : Type} (d : ℕ) [NeZero d]

theorem exists_derive_le (n : ℕ) (θ : MvPolynomial ι ℝ) : ∃ (J : ℕ) (C : NNReal), ∀ {P : Type} [Divisors P] {X : Summit.Model P d} {Y : X.Over} {H} {h : Deg H} {v : ι → Deg H} {F} {a : ℝ},
    h ∈ (Y.all.rich H).nef → (∀ i, Dom (Y.all.rich H) h (v i)) → (∀ g, Dom (Y.all.rich H) ((J : ℝ) • h) g → |F g| ≤ a) → |Fibres.derive H n (θ.rename (v · |>.1)) F 0| ≤ C * a := by
  suffices ∀ θ : MvPolynomial ι ℝ, ∃ (J : ℕ) (C : NNReal), ∀ {P : Type} [Divisors P] {X : Summit.Model P d} {Y : X.Over} {H} {h : Deg H} {v : ι → Deg H} {F} {a : ℝ}, h ∈ (Y.all.rich H).nef →
      (∀ i, Dom (Y.all.rich H) h (v i)) → (∀ g, Dom (Y.all.rich H) ((J : ℝ) • h) g → |F g| ≤ a) → |Fibres.translate H (θ.aeval fun i => .single (-v i) 1) F 0| ≤ C * a by
    refine (this (θ.aeval fun i => Polynomial.aeval (1 - .X i) (.X * (open FormsAsCovers.Tests FormsAsCovers.Tests.Sheaves in exists_logPoly (2 * n)).choose))).imp fun J => .imp fun C k P _ X Y H h v F a nef dom le => .trans (le_of_eq ?_) (k nef dom le)
    refine congrArg (|Fibres.translate H · F 0|) ((MvPolynomial.aeval_rename ..).trans (.trans (congrArg (MvPolynomial.aeval · θ) (funext fun i => ?_)) (MvPolynomial.comp_aeval_apply ..).symm))
    rw [← Polynomial.aeval_algHom_apply, map_sub, map_one, MvPolynomial.aeval_X, Function.comp_apply, Fibres.difference, dite_eq_left (neg_mem (v i).2)]; rfl
  intro θ
  induction θ using MvPolynomial.induction_on with
  | C c => exact ⟨0, ‖c‖₊, fun _ _ le => by simpa [Fibres.translate] using mul_le_mul_of_nonneg_left (le 0 ⟨by simp, by simp⟩) (abs_nonneg c)⟩
  | add p q x y =>
    obtain ⟨⟨J, C, x⟩, K, D, y⟩ := And.intro x y
    refine ⟨J + K, C + D, fun nef dom le => ?_⟩
    rw [map_add, map_add, NNReal.coe_add, add_mul]
    exact (abs_add_le ..).trans (add_le_add (x nef dom fun g k => le g (k.of_le nef (by simp))) (y nef dom fun g k => le g (k.of_le nef (by simp))))
  | mul_X p i k =>
    obtain ⟨J, C, k⟩ := k
    refine ⟨J + 1, C, fun {_ _ _ _ _ h v _ _} nef dom le => ?_⟩
    rw [map_mul, map_mul]
    exact k nef dom fun g l => by simpa [Fibres.translate] using le (-v i + g) (((dom i).neg.add l).congr (by module) rfl)

variable {P : Type} [Divisors P] {Z : P → ℝ} {n N : ℕ} [Grand.HasField n] [IsPrincipalIdealRing (𝓞 (Grand.Fld n))] [NeZero N] [NeZero n] {pr : P → Graph.Pair n}
  {f : Tests.Global.Lattices n N → ℝ} {σ : ℝ}

variable {d} {P' R : Type} [Divisors P'] [Ring R] [Algebra ℚ R] [BigLength R] {d' : ℕ} [NeZero d'] {X : Summit.Model P d} {X' : Summit.Model P' d'} {Y : X.Over} {Y' : X'.Over}
  {H : (convex P).Convex} {H' : (convex P').Convex} {ρ : P' → P} {z : Deg H}

open FormsAsCovers.Tests.Cox (IsomorphismClass.out isoClass_out)

theorem op_derive (ξ χ M) : (theoryOf H R Y).op ξ χ M = Fibres.derive H (const d 0) ξ (fun g => χ ((theoryOf H R Y).twist g M)) 0 :=
  (congrArg _ ((theoryOf H R Y).twist_zero M).symm).trans (congrFun (Fibres.derive_eq (T := theoryOf H R Y) (H := H) 
    (Submodule.ext fun _ => (Y.all.cox H).mem_div.trans ⟨fun ⟨g, e⟩ => e ▸ g.2, fun m => ⟨⟨_, m⟩, rfl⟩⟩)
    ξ χ M) 0).symm

theorem op_twists (ξ χ) (E : (Y.all.axes H).Mod R) : (theoryOf H R Y).op ξ χ (ob E) = Fibres.derive H (const d 0) ξ (fun g => χ (ob ((tw _ _ g).obj E))) 0 :=
  (op_derive ..).trans (congrArg (Fibres.derive H _ ξ · 0) (funext fun g => congrArg χ ((Y.all.cox H).twist_eq (g := g) (reg := Y.all.regular H))))

theorem Lives.twist (cz : IsConvex z.1) (pz : 0 ≤ z.1) {M} (k : Lives (R := R) Z Y z M) (g : Deg H) : Lives Z Y z ((theoryOf H R Y).twist g M) := by
  refine ⟨?_, k.2.imp fun _ => (theoryOf H R Y).kills_twist _⟩
  rw [← isoClass_out M, show (theoryOf H R Y).twist g (ob (IsomorphismClass.out M)) = _ from (Y.all.cox H).twist_eq (g := g) (reg := Y.all.regular H)]
  exact IsAway.out ((isClosed_thick (R := R) (Y.all.cox H) (Y.narrow H) (g := z) cz pz).twist g k.1) cz pz

theorem Lives.thick {Ω} (cz : IsConvex z.1) (pz : 0 ≤ z.1) (sees : SeesOnly Y z Ω) : (theoryOf H R Y).IsThick (Lives Z Y z) :=
  ((isClosed_thick (R := R) (Y.all.cox H) (Y.narrow H) (g := z) cz pz).isFinite (sees R) (Y.all.regular H)).toIsThick.and (Tests.Sheaves.thick_liesOn _)

open Polynomial in
theorem exists_comp_near {L : ℝ[X]} (one : L.eval 0 = 1) (n : ℕ) : ∃ q r : ℝ[X], .X - q.comp (.X * L) = .X ^ n * r := by
  induction n with
  | zero => exact ⟨0, .X, by simp⟩
  | succ n ih =>
    obtain ⟨q, r, e⟩ := ih
    obtain ⟨s, k⟩ := X_dvd_iff.2 (show (r - C (r.eval 0) * L ^ n).coeff 0 = 0 by simp [coeff_zero_eq_eval_zero, one, -coeff_sub])
    exact ⟨q + C (r.eval 0) * .X ^ n, s, by simp only [add_comp, Polynomial.mul_comp, C_comp, X_pow_comp]; linear_combination e + .X ^ n * k⟩

variable (d) in
set_option maxHeartbeats 800000 in
open FormsAsCovers.Tests FormsAsCovers.Tests.Sheaves in
theorem exists_twisted_poly (o : Deg H) : ∃ θ : Tests.Poly P, ∀ {X : Summit.Model P d} {Y : X.Over} {R : Type} [Ring R] [Algebra ℚ R] [BigLength R] {z : Deg H} {Ω Z} {Φ : Formula Z} {ξ χ τ},
    IsConvex z.1 → 0 ≤ z.1 → SeesOnly Y z Ω → (theoryOf H R Y).Additive (Lives Z Y z) χ → Doubles Y z Φ ξ χ τ → Doubles Y z Φ (θ * ξ) χ (τ <| (Shear.tw _ _ o).obj ·) := by
  obtain ⟨q, r, eq⟩ := exists_comp_near (FormsAsCovers.Boundary.Flat.logPoly_zero (n := 2 * const d 0 + 2) (by omega)) (2 * const d 0)
  refine ⟨1 - q.aeval (.X (-o.1)), fun {X Y R} _ _ _ z Ω Z Φ ξ χ τ cz pz sees add ⟨s, term, sum⟩ => ?_⟩
  let T := theoryOf H R Y
  have thick := Lives.thick (R := R) (Z := Z) cz pz sees
  have div : o.1 ∈ T.Div := (Y.all.cox H).mem_div.2 ⟨o, rfl⟩
  have null : MvPolynomial.aeval T.log (1 - q.aeval (.X (-o.1)) : Tests.Poly P) - T.shift o ∈ T.triv := by
    have one := Ideal.Quotient.eq.2 (Infinity.True.Finite.log_sub_mem (S := T) (Nat.le_succ _) (-o.1))
    have two := Ideal.Quotient.eq_zero_iff_mem.2 (show (1 - T.shift o.1) ^ (2 * const d 0) ∈ T.triv from T.pow_mem_triv o.1)
    replace eq := congrArg (Polynomial.aeval (Ideal.Quotient.mkₐ ℝ T.triv (1 - T.shift o))) eq
    rw [← Ideal.Quotient.eq]
    simp only [← Ideal.Quotient.mkₐ_eq_mk ℝ, neg_neg, ← Polynomial.aeval_algHom_apply, map_pow] at one two ⊢
    rw [map_mul, map_pow, map_sub (Polynomial.aeval _), Polynomial.aeval_X, two, zero_mul, sub_eq_zero, Polynomial.aeval_comp] at eq
    rw [map_sub, map_sub, map_one, map_one, ← Polynomial.aeval_algHom_apply, ← Polynomial.aeval_algHom_apply, MvPolynomial.aeval_X, one]
    erw [← eq]; simp
  refine ⟨fun l M => s l (T.twist o M), fun l => ⟨fun _ _ _ t x y z => (term l).1 (T.ext_twist _ t) (x.twist cz pz o) (y.twist cz pz o) (z.twist cz pz o), fun x M live on =>
    ((term l).2 x _ (live.twist cz pz o) (on.imp fun _ => T.kills_twist _)).trans ?_⟩, fun E away on => ?_⟩
  · have key := thick.act_triv null (thick.additive_op (thick.additive_op add ξ) (Φ.ζ l x)) live
    rw [map_sub T.act, LinearMap.sub_apply, Pi.sub_apply, sub_eq_zero, act_shift div] at key
    refine key.symm.trans ?_
    change T.op _ (T.op _ (T.op ξ χ)) M = T.op _ (T.op _ χ) M
    simp only [← op_mul]; rw [mul_left_comm]
  have same := (Y.all.cox H).twist_eq (g := o) (reg := Y.all.regular H) (M := E)
  exact (sum _ ((isClosed_thick (R := R) (Y.all.cox H) (Y.narrow H) (g := z) cz pz).twist o away) (same ▸ on.imp fun _ => T.kills_twist _)).trans (tsum_congr fun l => congrArg _ same.symm)

variable (e : Link.Proper Y Y' ρ) (m : H.1 ∘ ρ ∈ Deg H')

noncomputable abbrev descent (M : (theoryOf H' R Y').Ob) : (theoryOf H R Y).Ob := ob (e.cx m (IsomorphismClass.out M))

open FormsAsCovers.Tests FormsAsCovers.Tests.Sheaves MvPolynomial in
theorem op_along {T : Tests.Sheaves P'} {T' : Tests.Sheaves P} {ρ' G V Q Q' χ} {ζ : Tests.Poly P} (h : FormsAsCovers.Summit.Fibres.Commutes Z ρ ρ' T T' G V) (q : T.IsThick Q) (q' : T'.IsThick Q')
    (onto : ∀ M, Q M → T.LiesOn (Z ∘ ρ) M ∧ Q' (G M)) (m : ζ ∈ supported ℝ V) (a : T'.Additive Q' χ) : ∀ M, Q M → T'.op (ζ.rename (· ∘ ρ')) χ (G M) = T.op (ζ.rename (· ∘ ρ)) (χ ∘ G) M := by
  induction m using Algebra.adjoin_induction generalizing χ with intro M o
  | algebraMap c => simp
  | add _ _ _ _ x y => simp only [map_add, LinearMap.add_apply, Pi.add_apply, x a M o, y a M o]
  | mul _ _ _ _ x y => rw [map_mul, op_mul, x (q'.additive_op a _) M o, map_mul (rename _), op_mul]; exact q.op_congr (y a) _ o
  | mem _ m =>
    obtain ⟨u, m, rfl⟩ := m
    have one (χ : T'.Ob → ℝ) M (o : Q M) : T'.act (1 - T'.shift (-u ∘ ρ')) χ (G M) = T.act (1 - T.shift (-u ∘ ρ)) (χ ∘ G) M := by
      simp [act_shift (neg_mem (h.div m).1), act_shift (neg_mem (h.div m).2), show G (T.twist (-u ∘ ρ) M) = T'.twist (-u ∘ ρ') (G M) from h.twist (neg_mem m) (onto M o).1]
    rw [MvPolynomial.rename_X, MvPolynomial.rename_X, Period.op_X_eq q (χ := χ ∘ G) (fun _ _ _ t x y z => a (h.ext t (onto _ x).1 (onto _ z).1) (onto _ x).2 (onto _ y).2 (onto _ z).2)
      o (le_max_left _ (2 * T'.C)),
      Period.op_X_eq q' a (onto M o).2 (le_max_right (2 * T.C) _)]
    clear a
    induction (Polynomial.X * (exists_logPoly (max (2 * T.C) (2 * T'.C))).choose) using Polynomial.induction_on generalizing χ with
    | C c => simp only [Polynomial.aeval_C, AlgHom.commutes]; rfl
    | add _ _ a b => simp only [map_add, LinearMap.add_apply, Pi.add_apply, a, b]
    | monomial n c a =>
      rw [pow_succ, ← mul_assoc]; simp only [map_mul _ _ Polynomial.X, map_mul T'.act, map_mul T.act, Module.End.mul_apply, a, Polynomial.aeval_X]
      exact q.act_congr (one χ) _ o

variable (Z z) in
def Descends (β : ℝ) (ξ : Tests.Poly P') (χ : (theoryOf H' R Y').Ob → ℝ) : Prop := ∃ χ₀, (theoryOf H R Y).IsTest (Lives Z Y z) β χ₀ ∧
  ∀ M, Lives (Z ∘ ρ) Y' (e.deg m z) M → χ M = (theoryOf H' R Y').op ξ (χ₀ <| descent e m ·) M

theorem descends_euler {β} (k : (theoryOf H R Y).IsTest (fun _ => True) β ((theoryOf H R Y).op 1 Period.Local.euler)) : Descends (R := R) Z z e m β 1 Period.Local.euler := by
  rw [map_one] at k
  exact ⟨Period.Local.euler, ⟨by intro _ _ _ e _ _ _; apply k.1 e <;> trivial, k.2, by intro _ _; apply k.3; trivial⟩, fun M _ => by
    rw [map_one]; exact (Period.Local.euler_ob_eq_chi.trans ((e.eulerChar_directImage m _ 0).trans (congrArg _ (map_zero _)))).symm⟩

variable (d) in
set_option maxHeartbeats 1600000 in
theorem PullbackFormula.eventually_descends (Φ : PullbackFormula Z pr f σ) : ∀ᶠ H in polars P, ∀ {X : Summit.Model P d} (Y : X.Over) {z : Deg H}, Φ.Within (Deg H) → IsConvex z.1 → 0 ≤ z.1 → SeesOnly Y z (sharp pr) →
    ∃ B, ∀ {P' : Type} [Divisors P'] (d' : ℕ) [NeZero d'] {ρ : P' → P} (k : Summit.Exact.Pulls ρ) (U), ∀ᶠ H' in polars P', ∀ {X' : Summit.Model P' d'} {Y' : X'.Over} (e : Link.Proper Y Y' ρ)
      (m : H.1 ∘ ρ ∈ Deg H'), IsConvex (e.deg m z).1 → SeesOnly Y' (e.deg m z) (sharp (pr ∘ ρ)) → ∀ {R : Type} [Ring R] [Algebra ℚ R] [BigLength R] {β ξ ζ χ τ},
        Descends (R := R) Z z e m β ζ χ → Doubles Y' (e.deg m z) (Φ.pull k U).1 ξ χ τ → Descends Z z e m (B * β) (ξ * ζ) (τ <| IsomorphismClass.out ·) := by
  filter_upwards [Φ.exists_double d, Prime.Lift.First.isTest_double d Φ] with H terms tests X Y z has cz pz sees
  have sees₀ := sees
  obtain ⟨a, sum, terms⟩ := terms Y cz pz sees 1
  refine (tests Y cz pz sees 1).imp fun B tests P' _ d' _ ρ k U => ?_
  filter_upwards [polars_values (eventually_theories_of_rich (d := d') (term_unique (Ω := sharp (pr ∘ ρ)) (Φ.pull k U).1 (Φ.pull k U).eff.1 (Φ.pull k U).eff.2 le_rfl))]
    with H' unique X' Y' e m cv sees R _ _ _ β ξ ζ χ τ ⟨χ₀, test, same'⟩ ⟨s', term', val⟩
  let T := theoryOf H' R Y'
  obtain ⟨s, term, bound, -⟩ := terms test
  have pos : 0 ≤ (e.deg m z).1 := fun _ => pz _
  have c := e.commutes R Z m
  have mem {M : T.Ob} (k : Lives (Z ∘ ρ) Y' (e.deg m z) M) (g : Deg H') : Lives Z Y z (descent e m (T.twist g M)) := have k := k.twist cv pos g
    ⟨Link.away_iso (e.isAway_directImage m has.1 Φ.eff.2 pz k.1 (by rw [LiesOn, isoClass_out]; exact k.2)) (FormsAsCovers.Tests.Cox.outIso _).symm, c.liesOn has.1 Φ.eff.2 k.2 k.2⟩
  have same {ξ χ χ' M} (e : ∀ g : Deg H', χ (T.twist g M) = χ' (T.twist g M)) : T.op ξ χ M = T.op ξ χ' M := by rw [op_derive, op_derive, funext e]
  have next (l) : IsTerm (Φ.pull k U).1 T (Lives (Z ∘ ρ) Y' (e.deg m z)) (T.op ξ χ) l (T.op (ξ * ζ) (s l <| descent e m ·)) := by
    refine ⟨fun _ _ _ t x y z => ?_, fun x M live o => ?_⟩
    · rw [op_derive, op_derive, op_derive, ← Pi.add_apply, ← map_add]
      exact congrArg (Fibres.derive H' _ _ · 0) (funext fun g => (term l).1 (c.ext (T.ext_twist _ t) (x.twist cv pos _).2 (z.twist cv pos _).2) (mem x _) (mem y _) (mem z _))
    refine (same (χ' := T.op ((Φ.pull k U).ζ l x) (χ₀ <| descent e m ·)) fun g => ((term l).2 x _ (mem live _)
      (c.liesOn (has.2 l x).1 (Φ.div l x).2 (live.twist cv pos _).2 (o.imp fun _ => T.kills_twist _))).trans (by
        rw [map_one, ← MvPolynomial.rename_id_apply (Φ.ζ l x)]
        exact op_along c (Lives.thick (Z := Z ∘ ρ) cv pos sees) (Lives.thick cz pz sees₀) (fun M k => ⟨k.2, T.twist_zero M ▸ mem k 0⟩) (has.2 l x).2 test.1 _ (live.twist cv pos g))).trans ?_
    rw [← Tests.Sheaves.op_mul, mul_comm, ← mul_assoc, Tests.Sheaves.op_mul, ← Tests.Sheaves.op_mul (χ := χ)]
    exact same fun g => (same' _ (live.twist cv pos _)).symm
  refine ⟨_, (tests test).2 (fun E => ∑' l, s l (ob E)) ⟨s, term, fun _ _ _ => rfl⟩, fun M live => ?_⟩
  refine (val _ live.1 (by rw [isoClass_out]; exact live.2)).trans ?_
  simp only [isoClass_out]
  refine (tsum_congr fun l => (unique Y' R ((isClosed_thick (R := R) (Y'.all.cox H') (Y'.narrow H') (g := e.deg m z) cv pos).isFinite (sees R) (Y'.all.regular H')) (term' l) (next l)
    (fun _ a b => ⟨⟨a, b⟩, a, b⟩) _ live.1 live.2).trans (op_derive ..)).trans (.trans ?_ (op_derive ..).symm)
  suffices ∀ x, HasSum (fun l => Fibres.translate H' x (fun g => s l (descent e m (T.twist g M))) 0) (Fibres.translate H' x (fun g => ∑' l, s l (descent e m (T.twist g M))) 0) from (this _).tsum_eq
  intro x
  induction x using AddMonoidAlgebra.induction_linear with
  | zero => simp
  | add _ _ a b => simp only [map_add]; exact a.add b
  | single g c => simpa [Fibres.translate] using (Summable.of_norm_bounded ((sum.mul_right β).mul_right _) fun l => bound l _ (mem live g)).hasSum.mul_left c

variable (d d') in
theorem exists_descends_le (θ : MvPolynomial ι ℝ) (K : ℝ) : ∃ C ≥ (0 : ℝ), ∀ {P P' R : Type} [Divisors P] [Divisors P'] [Ring R] [Algebra ℚ R] [BigLength R] {X : Summit.Model P d}
    {X' : Summit.Model P' d'} {Y : X.Over} {Y' : X'.Over} {H H' ρ} {z W : Deg H} {e : Link.Proper Y Y' ρ} {m : H.1 ∘ ρ ∈ Deg H'} {v : ι → Deg H'} {h β χ} {b : ℕ} {E : (Y'.all.axes H').Mod R},
    Descends W.1 z e m β (θ.rename (v · |>.1)) χ → 0 ≤ z.1 → 0 ≤ W.1 → IsAmple (Y'.all.rich H') h → (∀ i, Dom (Y'.all.rich H') h (v i)) →
      Dom (Y'.all.rich H') (K • h) (e.deg m (Tests.Space.polar H)) → (kind Y' (e.deg m z) (b • e.deg m W)).Has h E → |χ (ob E)| ≤ C * |β| * size h E := by
  obtain ⟨J, C, le⟩ := exists_derive_le d' (const d' 0) θ
  have := cost_twist_constant_pos d' d; have := cost_twist_constant_pos d' K; have := cost_twist_constant_pos d' J
  refine ⟨C * ((d + 1) * cost d' d * (cost d' K * cost d' J)), by positivity, ?_⟩
  intro P P' R _ _ _ _ _ X X' Y Y' H H' ρ z W e m v h β χ b E ⟨χ₀, test, same'⟩ pz pW am dom big has
  rw [same' _ ⟨Link.away_iso (isAway_of am has) (FormsAsCovers.Tests.Cox.outIso _).symm, liesOn_of has fun _ => pW _⟩, op_twists]
  refine (le (a := |β| * ((d + 1) * cost d' d * (cost d' K * (cost d' J * size h E)))) am.nef dom fun g near => ?_).trans_eq (by ring)
  have k := e.has_cx m (W := b • W) (h := Tests.Space.polar H) pz (nsmul_nonneg pW b) H.2 am (by rw [map_nsmul]; exact Prime.Lift.First.has_tw am has g)
  rw [descent, e.isoClass_directImage_out m]
  refine (test.3 ⟨Link.away_iso (isAway_of .polar k) (FormsAsCovers.Tests.Cox.outIso _).symm, liesOn_of k pW⟩).trans
    (mul_le_mul (le_abs_self β) ?_ ((theoryOf H R Y).mass_nonneg _) (abs_nonneg β))
  exact Tests.Cox.mass_isoClass.trans_le ((size_polar _).ge.trans ((e.size_directImage_le m _ (h := Tests.Space.polar H) H.2).trans (by grw [size_le am.nef big, size_tw am.nef near])))

end FormsAsCovers.Summit.Generic
