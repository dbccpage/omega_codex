import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.TestFunctionals.FiniteTestNatural

set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false

namespace FormsAsCovers.Summit.Generic

open FormsAsCovers.Tests FormsAsCovers.Tests.Global FormsAsCovers.Tests.Space FormsAsCovers.Tests.Sheaves NumberField Filter Finset Fibres Robustness
open Grand (HasField Fld)
open Grand.Limit (Divisors IsConvex)
open FormsAsCovers.Graph (Pair graph)
open FormsAsCovers.Near.Copy (whole)
open FormsAsCovers.Infinity.True.Finite (Inside IsFinite on isClosed_thick log_sub_mem)
open MvPolynomial (supported)
open FormsAsCovers.Tests.Cox (ob)

variable {P : Type} [Divisors P] {Z D : P → ℝ} {n N d : ℕ} [NeZero d] [HasField n] [IsPrincipalIdealRing (𝓞 (Fld n))] [NeZero N] [NeZero n] {pr : P → Pair n} {f : Lattices n N → ℝ} {σ : ℝ}

theorem op_inside {Ω : Set P} {S : Sheaves P} {T : Sheaves Ω} {Q V ι χ} {ζ : Tests.Poly P} (h : Inside (S := S) (T := T) Q V ι) (mD : D ∈ V) (pD : 0 ≤ D)
    (m : ζ ∈ supported ℝ {u | u ∈ V ∧ on Ω u ∈ T.Div}) (t : S.Additive (fun M => Q M ∧ S.LiesOn D M) χ) : ∀ M, T.LiesOn (on Ω D) M → S.op ζ χ (ι M) = T.op (ζ.rename (on Ω)) (χ ∘ ι) M := by
  have thick := h.thick.and (thick_liesOn (T := S) D)
  induction m using Algebra.adjoin_induction generalizing χ with intro M o
  | algebraMap c => simp
  | add _ _ _ _ a b => simp only [map_add, LinearMap.add_apply, Pi.add_apply, a t M o, b t M o]
  | mul _ ξ _ _ a b => rw [op_mul, a (thick.additive_op t ξ) M o, map_mul, op_mul]; exact (thick_liesOn (T := T) _).op_congr (b t) _ o
  | mem _ m =>
    obtain ⟨u, ⟨m, d⟩, rfl⟩ := m
    have one (χ : S.Ob → ℝ) : S.act (1 - S.shift (-u)) χ ∘ ι = T.act (1 - T.shift (-on Ω u)) (χ ∘ ι) := by
      ext M; simp [act_shift (neg_mem d), act_shift (h.div (neg_mem m)), ← h.twist (neg_mem m)]
    have all (q : Polynomial ℝ) : ∀ χ, S.act (q.aeval (1 - S.shift (-u))) χ ∘ ι = T.act (q.aeval (1 - T.shift (-on Ω u))) (χ ∘ ι) := by
      induction q using Polynomial.induction_on with intro χ
      | C c => simp only [Polynomial.aeval_C, AlgHom.commutes]; rfl
      | add _ _ a b => simp only [map_add, LinearMap.add_apply, ← a, ← b]; rfl
      | monomial n c a => rw [pow_succ, ← mul_assoc]; simp only [map_mul _ _ Polynomial.X, map_mul S.act, map_mul T.act, Module.End.mul_apply, a, Polynomial.aeval_X, one]
    rw [MvPolynomial.rename_X, op_X, op_X]
    refine .trans ?_ (congrFun ((all (.X * (exists_logPoly (2 * T.C)).choose) χ).trans (by rw [map_mul _ Polynomial.X, Polynomial.aeval_X]; rfl)) M)
    simpa only [map_sub S.act, LinearMap.sub_apply, Pi.sub_apply, sub_eq_zero, Function.comp_apply] using thick.act_triv (log_sub_mem h.le u) t ⟨h.mem M, (h.liesOn mD pD).1 o⟩

namespace PullbackFormula

variable (Φ : PullbackFormula Z pr f σ)

theorem isTerm_on {c} (pD : 0 ≤ D) (adm : (atlas N (sharp pr) (fun p => (pr p).chain) fun p => graph (pr p).det).Admits {z | |spot z - σ| ≤ 1 / 4} (on _ D) c) :
    ∀ᶠ T in (space (sharp pr)).rich, ∀ ⦃S : Sheaves P⦄ ⦃Q V a χ⦄ ⦃ι : T.Ob → S.Ob⦄, Inside Q V ι → Φ.Within V → D ∈ V → S.IsTest (fun M => Q M ∧ S.LiesOn D M) a χ →
      ∀ l, IsTerm Φ.1 S (fun M => Q M ∧ S.LiesOn D M) χ l (Function.extend ι (Φ.sectionSystem.net.term T f (on _ D) (χ ∘ ι) l) 0) := by
  have := Φ.finite
  filter_upwards [Φ.sectionSystem.net.isFar adm Φ.rapid.1.mem Φ.rapid.2, eventually_countable_forall.2 fun l => eventually_all.2 fun x =>
    ((Φ.bears l x).eq (Φ.sectionSystem.net.part_smooth l Φ.rapid.1.mem) adm.div (on_div (Φ.div l x).1)).and
      ((eventually_all_finset (Φ.ζ l x).vars).2 fun _ k => eventually_div (on_div (Ω := sharp pr) (MvPolynomial.mem_supported.1 (Φ.mem l x) k)))] with T far k S Q V a χ ι I has mD t l
  have t' : T.IsTest (T.LiesOn (on _ D)) a _ := I.isTest t fun M o => ⟨I.mem M, (I.liesOn mD pD).1 o⟩
  replace far := far l a _ t'
  have on {M} := (I.liesOn (M := M) mD pD).2
  refine ⟨fun A B C e a b c => ?_, fun x M m o => ?_⟩
  · obtain ⟨⟨A, rfl⟩, ⟨B, rfl⟩, C, rfl⟩ := And.intro (I.range.1 a.1) (And.intro (I.range.1 b.1) (I.range.1 c.1))
    simp only [I.injective.extend_apply]; exact far.1 (I.ext.1 e) (on a.2) (on b.2) (on c.2)
  obtain ⟨M, rfl⟩ := I.range.1 m.1
  rw [I.injective.extend_apply, op_inside I mD pD (MvPolynomial.mem_supported.2 fun u m => ⟨MvPolynomial.mem_supported.1 (has.2 l x).2 m, (k l x).2 u m⟩) t.1 M (on m.2)]
  exact (k l x).1 t' far (on m.2) ((I.liesOn (has.2 l x).1 (Φ.div l x).2).2 o)

theorem bound_on : ∃ H, IsConvex H ∧ ∀ C, ∃ a : ℝ → ℕ → ℝ, (∀ R, Summable (a R)) ∧ ∀ᶠ S in (whole P).rich, ∀ ⦃Q β χ⦄, IsFinite (whole P) S (sharp pr) Q C →
    S.IsTest (fun M => Q M ∧ S.LiesOn Z M) β χ → ∀ R ≥ (1 : ℝ), R • S.H - H ∈ S.Nef → ∀ l, ∃ s, IsTerm Φ.1 S (fun M => Q M ∧ S.LiesOn Z M) χ l s ∧
      ∀ M, Q M → S.LiesOn Z M → |s M| ≤ a R l * β * S.mass M := by
  obtain ⟨⟨c, adm⟩, _, m, b⟩ := And.intro Φ.supportCondition.admits Φ.sectionSystem.bounded
  obtain ⟨H, cH, rfl⟩ := Atlas.Net.Bounded.convex (N := Φ.sectionSystem.net) b
  refine ⟨H, cH, fun C => ?_⟩
  obtain ⟨a, sum, le⟩ := exists_terms (N := Φ.sectionSystem.net) b adm Φ.supportCondition.convexOn (Φ.sectionSystem.rapid Φ.rapid) C
  refine ⟨(a <| 2 * ·), fun _ => sum _, (exists_inside (le.and (Φ.isTerm_on Φ.eff.2 adm)) Φ.within cH).mono fun S k Q β χ fin t R one nef l => ?_⟩
  obtain ⟨V, T, ι, I, e, big, ⟨le, main⟩, has⟩ := k fin R (by linarith) nef
  refine ⟨_, main I has has.1 t l, fun M q o => ?_⟩
  obtain ⟨M, rfl⟩ := I.range.1 q
  rw [I.injective.extend_apply, I.mass]
  exact (le e _ _ l (by linarith) big (I.isTest t fun M o => ⟨I.mem M, (I.liesOn has.1 Φ.eff.2).1 o⟩)).le ((I.liesOn has.1 Φ.eff.2).2 o)

variable (d) in
theorem special_on (s : IsSpecial D N pr) : ∀ᶠ S in theories P d, ∀ ⦃β χ⦄, S.IsTest (S.LiesOn D) β χ → ∃ s : ℕ → S.Ob → ℝ, (∀ l, IsTerm Φ.1 S (S.LiesOn D) χ l (s l)) ∧
    ∀ M, S.LiesOn D M → HasSum (s · M) (Fibres.test pr S f D χ M) := s.1.of_inner <| by
  obtain ⟨⟨_, _, b⟩, _, adm⟩ := And.intro Φ.sectionSystem.bounded (admits_atlas s.fibre σ)
  filter_upwards [s.test_eq_net_test rfl Φ.sectionSystem Φ.rapid, eventually_inner_of_rich (Φ.isTerm_on s.1.nonneg adm), eventually_inner_of_rich (Φ.sectionSystem.net.isTest b adm s.fibre.convexOn (Φ.sectionSystem.rapid Φ.rapid)),
    (tendsto_spaces fun _ => inner_mem).eventually Φ.within] with I same main ⟨_, sum⟩ has β χ t
  refine ⟨fun l => I.extend (Φ.sectionSystem.net.term I.T f (on _ D) (χ ∘ I.ι) l),
    fun l => by simpa only [and_self, Inner.extend] using main I.inside has I.mem (t.mono fun _ => And.right) l, I.forall_iff.2 fun M => ?_⟩
  simp only [I.extend_apply, same t]
  exact ((sum β _ (I.isTest_iff.2 t)).1 M (I.liesOn M)).hasSum

end PullbackFormula

section

variable {X : Summit.Model P d} (Y : X.Over) {H : (convex P).Convex} (z : Deg H) {R : Type} [Ring R] [Algebra ℚ R] [RamanujanBound.BigLength R]

variable (H) in
theorem exists_shifts (ζ : Tests.Poly P) : ∃ f : Deg H →₀ ℝ, ∀ {R : Type} [Ring R] [Algebra ℚ R] [RamanujanBound.BigLength R] (χ) (E : (Y.all.axes H).Mod R),
    (theoryOf H R Y).op ζ χ (ob E) = f.linearCombination ℝ fun a => χ (ob ((Shear.tw _ _ a).obj E)) := by
  obtain ⟨R₀, _, _, ⟨_⟩⟩ := Tests.exists_values
  let K := Y.all.cox H
  suffices ∀ x : AddMonoidAlgebra ℝ (Submodule.span ℝ (K.nef.map K.ord : Set (P → ℝ))), ∃ f : Deg H →₀ ℝ, ∀ {R : Type} [Ring R] [Algebra ℚ R] [RamanujanBound.BigLength R] (χ) (E : (Y.all.axes H).Mod R),
      (K.sheaves (Y.all.regular H) R).act x χ (ob E) = f.linearCombination ℝ fun a => χ (ob ((Shear.tw _ _ a).obj E)) from this (MvPolynomial.aeval (K.sheaves (Y.all.regular H) R₀).log ζ)
  intro x
  induction x using AddMonoidAlgebra.induction_linear with
  | zero => exact ⟨0, fun {R} _ _ _ χ E => congr($(map_zero (K.sheaves (Y.all.regular H) R).act) χ (ob E))⟩
  | add x y a b =>
    obtain ⟨⟨f, a⟩, g, b⟩ := And.intro a b
    exact ⟨f + g, fun {R} _ _ _ χ E => by rw [map_add _ f, ← a, ← b]; exact congrFun (LinearMap.congr_fun (map_add (K.sheaves (Y.all.regular H) R).act x y) _) _⟩
  | single u c =>
    refine ⟨.single (K.deg u) c, fun {R} _ _ _ χ E => (act_single (T := K.sheaves (Y.all.regular H) R) u).trans ?_⟩
    rw [Finsupp.linearCombination_single]; exact congrArg (c * χ ·) Cox.twist_isoClass

variable (Z) in
abbrev Lives (M : (theoryOf H R Y).Ob) : Prop := IsAway Y z (Cox.IsomorphismClass.out M) ∧ (theoryOf H R Y).LiesOn Z M

def Doubles (Φ : Formula Z) (ξ : Tests.Poly P) (χ : (theoryOf H R Y).Ob → ℝ) (τ : (Y.all.axes H).Mod R → ℝ) : Prop := letI T := theoryOf H R Y
  ∃ s : ℕ → T.Ob → ℝ, (∀ l, IsTerm Φ T (Lives Z Y z) (T.op ξ χ) l (s l)) ∧ ∀ E, IsAway Y z E → T.LiesOn Z (ob E) → τ E = ∑' l, s l (ob E)

variable (H) in
theorem isTest_shifts (ξ) : ∃ B ≥ 0, ∀ {R : Type} [Ring R] [Algebra ℚ R] [RamanujanBound.BigLength R] {Q β χ}, letI T := theoryOf H R Y; T.IsThick Q → T.IsTest Q β χ → T.IsTest Q (B * β) (T.op ξ χ) := by
  obtain ⟨f, e⟩ := exists_shifts Y H ξ
  choose K dom using fun a => ((Transport.IsAmple.polar (A := Y.all.rich H)).eventually a).exists
  have pos : 0 ≤ ∑ a ∈ f.support, |f a| * Transport.cost d (K a) := sum_nonneg fun _ _ => mul_nonneg (abs_nonneg _) (Transport.cost_twist_constant_pos ..).le
  refine ⟨_, pos, fun {R} _ _ _ Q β χ q t => ⟨q.additive_op t.1 ξ, mul_nonneg pos t.2, fun {M} m => ?_⟩⟩
  have := t.2; rw [mul_assoc]
  obtain ⟨E, rfl⟩ : ∃ E, ob E = M := ⟨_, Cox.isoClass_out M⟩
  refine (congrArg abs (e χ E)).trans_le ((abs_sum_le_sum_abs ..).trans ((sum_le_sum fun a _ => (abs_mul ..).trans_le ?_).trans (sum_mul ..).ge))
  have k : |χ (ob ((Shear.tw _ _ a).obj E))| ≤ β * ‖(Shear.tw _ _ a).obj E‖ :=
    (t.3 ((congrArg Q ((Y.all.cox H).twist_eq (g := a) (reg := Y.all.regular H))).mp (q.twist _ m))).trans_eq (congrArg _ Cox.mass_isoClass)
  rw [show (theoryOf H R Y).mass (ob E) = ‖E‖ from Cox.mass_isoClass]
  grw [LinearMap.id_apply, k, ← Transport.size_polar, Transport.size_tw (Y.all.rich H).mem (dom a), Transport.size_polar]; linarith only

end

variable (d) (Φ : PullbackFormula Z pr f σ)

set_option maxHeartbeats 800000 in
theorem PullbackFormula.exists_double : ∀ᶠ H in polars P, ∀ {X : Summit.Model P d} (Y : X.Over) {z : Deg H}, IsConvex z.1 → 0 ≤ z.1 → SeesOnly Y z (sharp pr) →
    ∀ ξ, ∃ a : ℕ → ℝ, Summable a ∧ ∀ {R : Type} [Ring R] [Algebra ℚ R] [RamanujanBound.BigLength R] {β χ}, letI T := theoryOf H R Y; T.IsTest (Lives Z Y z) β χ → ∃ s : ℕ → T.Ob → ℝ,
      (∀ l, IsTerm Φ.1 T (Lives Z Y z) (T.op ξ χ) l (s l)) ∧ (∀ l M, Lives Z Y z M → |s l M| ≤ a l * β * T.mass M) ∧
        ∀ ⦃τ⦄, Doubles Y z Φ.1 ξ χ τ → ∀ E, IsAway Y z E → T.LiesOn Z (ob E) → τ E = ∑' l, s l (ob E) := by
  obtain ⟨H₀, cH, norm⟩ := Φ.bound_on
  obtain ⟨a, sum, terms⟩ := norm (Infinity.True.Finite.const d 0)
  filter_upwards [polars_values (eventually_theories_of_rich (d := d) (terms.and ((eventually_absorbs (Y := whole P) cH).and (term_unique (Ω := sharp pr) Φ.1 Φ.eff.1 Φ.eff.2 le_rfl))))] with
    H rich X Y z cz pz sees ξ
  obtain ⟨R₀, _, _, ⟨_⟩⟩ := Tests.exists_values
  obtain ⟨⟨ρ, one, nef⟩, B, -, shifts⟩ := And.intro (rich Y R₀).2.1 (isTest_shifts Y H ξ)
  refine ⟨_, (sum ρ).mul_right B, fun {R} _ _ _ β χ t => ?_⟩
  obtain ⟨terms, -, unique⟩ := rich Y R
  have fin := (isClosed_thick (R := R) (Y.all.cox H) (Y.narrow H) (g := z) cz pz).isFinite (sees R) (Y.all.regular H)
  choose s term bound using terms fin (shifts (fin.1.and (thick_liesOn Z)) t) ρ one nef
  exact ⟨s, term, fun l M m => mul_assoc (a ρ l) B β ▸ bound l M m.1 m.2, fun τ ⟨r, k, e⟩ E x y =>
    (e E x y).trans (tsum_congr fun l => unique fin (k l) (term l) (fun _ p q => ⟨⟨p, q⟩, p, q⟩) _ (x.out cz pz) y)⟩

theorem PullbackFormula.doubles_special (special : IsSpecial D N pr) : ∀ᶠ H in polars P, ∀ {X : Summit.Model P d} {Y : X.Over} {z : Deg H}, IsConvex z.1 → 0 ≤ z.1 → SeesOnly Y z (sharp pr) →
    ∀ {R : Type} [Ring R] [Algebra ℚ R] [RamanujanBound.BigLength R] {ξ χ χ' β τ} {E : (Y.all.axes H).Mod R}, letI T := theoryOf H R Y; Doubles Y z Φ.1 ξ χ τ → T.IsTest (T.LiesOn D) β χ' →
      (∀ M, Lives Z Y z M ∧ T.LiesOn D M → χ M = χ' M) → IsAway Y z E → T.LiesOn Z (ob E) → T.LiesOn D (ob E) → τ E = Fibres.test pr T f D (T.op ξ χ') (ob E) := by
  have div := (whole P).inf_div Φ.eff.1 special.1.div
  filter_upwards [polars_values ((eventually_theories_of_rich (d := d) (term_unique (Ω := sharp pr) Φ.1 div (le_inf Φ.eff.2 special.1.nonneg) inf_le_left)).and (Φ.special_on d special)),
    polars_mem Φ.eff.1, polars_mem special.1.div, polars_mem div] with H rich mZ mD mZD X Y z cz pz sees R _ _ _ ξ χ χ' β τ E ⟨s, term, sum⟩ t same away x y
  have fin := (isClosed_thick (R := R) (Y.all.cox H) (Y.narrow H) (g := z) cz pz).isFinite (sees R) (Y.all.regular H)
  obtain ⟨r, old, hs⟩ := (rich Y R).2 ((isTest_shifts Y H ξ).choose_spec.2 (thick_liesOn D) t)
  have mem {u} (m : u ∈ Deg H) : u ∈ (theoryOf H R Y).Div := (Y.all.cox H).mem_div.2 ⟨⟨u, m⟩, rfl⟩
  exact (sum E away x).trans ((tsum_congr fun l => (rich Y R).1 fin (Q₁ := fun M => Lives Z Y z M ∧ (theoryOf H R Y).LiesOn D M)
    ⟨(term l).1.mono fun _ => And.left, fun x M m o => ((term l).2 x M m.1 o).trans (by
      rw [← op_mul, ← op_mul]; exact ((fin.1.and (thick_liesOn Z)).and (thick_liesOn D)).op_congr same _ m)⟩ (old l)
    (fun M q m => have k := m.mono fun _ _ => inf_le_right; ⟨⟨⟨q, m.mono fun _ _ => inf_le_left⟩, k⟩, k⟩) (ob E) (away.out cz pz)
      (x.inf y ⟨mem mZ, Φ.eff.2⟩ ⟨mem mD, special.1.nonneg⟩ (mem mZD))).trans (hs _ y).tsum_eq)

end FormsAsCovers.Summit.Generic
