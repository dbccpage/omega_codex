import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.TestFunctionals.FiniteTestThickComplexes
import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.TestFunctionals.NaturalTestLimits
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.QuotientComparison.TestFunctional.PullbackFormula

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace FormsAsCovers.Summit.Generic
open CategoryTheory Limits RamanujanBound RamanujanBound.Axes Transport Filter Topology Finset Robustness Robustness.Ranks Fibres Grand.GradedComplexes NumberField
open Grand.Limit (Divisors IsConvex)
open FormsAsCovers.Tests.Cox (ob)
open FormsAsCovers.Near.Copy (whole)
open FormsAsCovers.Language (Rich)

@[simp] theorem form_g {G B S P : Type} [AddCommGroup G] [DecidableEq G] [Module ℝ G] [Ring B] [SetLike S B] [AddSubgroupClass S B] {𝒜 : G → S} [GradedRing 𝒜] {r : ℕ}
    {𝔸 : Axes 𝒜 r} (K : Tests.Cox 𝔸 P) (g) : (K.form g).g = g := rfl

theorem exists_chain {G B S P : Type} [AddCommGroup G] [DecidableEq G] [Module ℝ G] [Ring B] [SetLike S B] [AddSubgroupClass S B] {𝒜 : G → S} [GradedRing 𝒜] {r k b : ℕ}
    {𝔸 : Axes 𝒜 r} {A : Rich 𝔸} {h} (K : Tests.Cox 𝔸 P) (am : IsAmple A h) {g : ℕ → G} (pos : ∀ i, 0 ≤ K.ord (g i)) (pk : 0 < k) {δ : ℝ} (p : 0 < δ)
    (dom : Dom A (δ • h) (b • ∑ i ∈ range k, g i)) : ∃ (c : ℝ) (m : ℕ), 0 ≤ c ∧ (∀ j ≤ m, Dom A ((2 * δ) • h) (∑ i ∈ range j, c • g (i % k))) ∧
      ∏ i ∈ range m, K.form (c • g (i % k)) = K.form (b • ∑ i ∈ range k, g i) := by
  obtain ⟨q, pq, big⟩ := ((eventually_gt_atTop 0).and ((tendsto_natCast_atTop_atTop.atTop_mul_const p).eventually
    ((eventually_all_finset (range k)).2 fun j _ => am.eventually (∑ i ∈ range j, g i)))).exists
  have short {v} (l : v ≤ k) (u) : ∑ i ∈ range v, g ((k * u + i) % k) = ∑ i ∈ range v, g i :=
    sum_congr rfl fun i m => by rw [Nat.mul_add_mod, Nat.mod_eq_of_lt ((mem_range.1 m).trans_le l)]
  have long (u : ℕ) : ∑ i ∈ range (k * u), g (i % k) = u • ∑ i ∈ range k, g i := 
    Nat.rec (by simp) (fun u e => by rw [Nat.mul_succ, sum_range_add, short le_rfl, succ_nsmul, e]) u
  have eff (i) : 0 ≤ K.ord ((q : ℝ)⁻¹ • g i) := map_smul K.ord .. ▸ smul_nonneg (by positivity) (pos i)
  have prod (m) : ∏ i ∈ range m, K.form ((q : ℝ)⁻¹ • g (i % k)) = K.form (∑ i ∈ range m, (q : ℝ)⁻¹ • g (i % k)) := by
    induction m with
    | zero => exact K.form_zero.symm
    | succ m e => rw [prod_range_succ, sum_range_succ, e, K.form_add (map_sum K.ord .. ▸ sum_nonneg fun _ _ => eff _) (eff _)]
  refine ⟨(q : ℝ)⁻¹, k * (q * b), by positivity, fun j l => ?_, by rw [prod, ← smul_sum, long]; congr 1; match_scalars; field⟩
  have le : j / k ≤ q * b := Nat.div_le_of_le_mul l
  have x := (smul_smul _ δ h ▸ dom.smul (show (0 : ℝ) ≤ (j / k : ℕ) / (q * b) by positivity)).of_le am.nef
    (mul_le_of_le_one_left p.le (div_le_one_of_le₀ (mod_cast le) (by positivity)))
  rw [← smul_sum, ← Nat.div_add_mod j k, sum_range_add, long, short (j.mod_lt pk).le]
  refine (x.add ((big _ (mem_range.2 (j.mod_lt pk))).smul (show (0 : ℝ) ≤ (q : ℝ)⁻¹ by positivity))).congr (by match_scalars; field) ?_
  obtain rfl | pb := b.eq_zero_or_pos
  · simp [Nat.le_zero.1 le]
  · match_scalars <;> field

variable {P : Type} [Divisors P] {Z D : P → ℝ}

theorem exists_steps (Φ : Formula Z) [Nonempty Φ.ι] (l) : ∃ k > 0, ∃ g : ℕ → P → ℝ, ∑ i ∈ range k, g i = Z ∧
    ∀ i, g i ∈ (whole P).Div ∧ 0 ≤ g i ∧ ∃ x, ∃ c ≥ (0 : ℝ), g i ≤ c • Φ.F l x := by
  have := Φ.finite
  obtain ⟨⟨c, pos, cover⟩, x, onto⟩ := And.intro (Φ.cover l) (exists_surjective_nat Φ.ι)
  obtain ⟨k, big⟩ := Finite.exists_le (Function.surjInv onto)
  let E (j) := Z ⊓ c • ∑ i ∈ range j, Φ.F l (x i)
  have div (j) : E j ∈ (whole P).Div := (whole P).inf_div Φ.eff.1 (Submodule.smul_mem _ _ (sum_mem fun _ _ => (Φ.div ..).1))
  have nn (i p) : 0 ≤ c * Φ.F l (x i) p := mul_nonneg pos ((Φ.div ..).2 p)
  refine ⟨k + 1, k.succ_pos, fun i => E (i + 1) - E i, ?_, fun i => ⟨sub_mem (div _) (div _), fun p => ?_, x i, c, pos, fun p => ?_⟩⟩
  · rw [sum_range_sub, show E 0 = 0 by simpa [E] using Φ.eff.2, sub_zero]
    refine inf_eq_left.2 fun p => ?_
    simp only [Pi.smul_apply, Finset.sum_apply, smul_eq_mul, mul_sum]
    refine (le_or_gt (Z p) 0).elim (·.trans (sum_nonneg fun _ _ => nn ..)) fun q => (cover p q).elim fun y l => l.trans ?_
    simpa only [Function.surjInv_eq] using single_le_sum (fun i _ => nn i p) (mem_range_succ_iff.2 (big y))
  all_goals have := nn i p; simp only [E, sum_range_succ, smul_add]; dsimp; grind

theorem exists_isTest {d : ℕ} [NeZero d] {X : Summit.Model P d} (Y : X.Over) (H ξ) :
    ∃ β, ∀ (R : Type) [Ring R] [Algebra ℚ R] [BigLength R], (theoryOf H R Y).IsTest (fun _ => True) β ((theoryOf H R Y).op ξ Period.Local.euler) := by
  obtain ⟨f, e⟩ := (Y.all.cox H).exists_degree (Y.all.regular H) ξ
  choose K dom using fun a => ((IsAmple.polar (A := Y.all.rich H)).eventually a).exists
  refine ⟨∑ a ∈ f.support, |f a| * cost d (K a), fun R _ _ _ => 
    ⟨Tests.Sheaves.IsThick.additive_op (by constructor <;> simp) (isTest_euler H R Y _).1 ξ, sum_nonneg fun _ _ => mul_nonneg (abs_nonneg _) (cost_twist_constant_pos ..).le, fun {M} _ => ?_⟩⟩
  refine (congrArg abs (Tests.Cox.isoClass_out M ▸ e R (Tests.Cox.IsomorphismClass.out M) :)).trans_le ((abs_sum_le_sum_abs ..).trans ((sum_le_sum fun a _ => ?_).trans (sum_mul ..).ge))
  grw [abs_mul, Frame.abs_chi_le_row, row_le (Y.all.rich H).mem (dom a), size_polar, mul_assoc]; rfl

section
variable {d : ℕ} [NeZero d] {X : Summit.Model P d} {Y : X.Over} {H : (convex P).Convex} {z W h : Deg H} {R : Type} [Ring R] [Algebra ℚ R] [BigLength R] {E : (Y.all.axes H).Mod R}

variable (Y z) in
def Sums (Φ : Formula Z) (ξ : Tests.Poly P) (t : (Y.all.axes H).Mod R → ℝ) : Prop := letI T := theoryOf H R Y
  ∃ s : ℕ → T.Ob → ℝ, (∀ l, IsTerm Φ T (fun M => IsAway Y z (Tests.Cox.IsomorphismClass.out M) ∧ T.LiesOn Z M) (T.op ξ Period.Local.euler) l (s l)) ∧
    ∀ E, IsAway Y z E → T.LiesOn Z (ob E) → t E = ∑' l, s l (ob E)

variable (Y z W) in
def IsBounded (t : Generic.Test (Y.all.axes H)) (L : ℝ) : Prop := ∀ (b : ℕ) ⦃h⦄, IsAmple (Y.all.rich H) h →
  ∀ (R : Type) [Ring R] [Algebra ℚ R] [BigLength R] (E : (Y.all.axes H).Mod R), (kind Y z (b • W)).Has h E → |t E| ≤ L * ‖E‖

theorem IsAway.out (k : IsAway Y z E) (cz : IsConvex z.1) (pz : 0 ≤ z.1) : IsAway Y z (Tests.Cox.IsomorphismClass.out (ob E)) :=
  (Infinity.True.Finite.isClosed_thick (R := R) (Y.all.cox H) (Y.narrow H) (g := z) cz pz).1.iso (Tests.Cox.outIso E).symm k

theorem liesOn_of {b : ℕ} (k : (kind Y z (b • W)).Has h E) (pos : 0 ≤ W.1) : (theoryOf H R Y).LiesOn W (ob E) :=
  (((Y.all.cox H).liesOn_ord (g := b • W) (nsmul_nonneg pos b)).2 (Tests.Mods.nil_of_kills (kills_iff.2 (k.kill _ rfl)))).of_le b fun _ _ => (nsmul_eq_mul ..).le

end

variable {n N d : ℕ} [NeZero d] [Grand.HasField n] [IsPrincipalIdealRing (𝓞 (Grand.Fld n))] [NeZero N] [NeZero n] {pr : P → Graph.Pair n}
  {f : Tests.Global.Lattices n N → ℝ} {σ : ℝ}

variable (d) in
set_option maxHeartbeats 1000000 in
open Infinity.True.Finite in
theorem PullbackFormula.exists_bounded (Φ : PullbackFormula Z pr f σ) : ∃ H₀, IsConvex H₀ ∧ ∃ L : ℝ → ℝ, ∀ᶠ H in polars P, ∀ {X : Summit.Model P d} (Y : X.Over) {z W : Deg H},
    W.1 = Z → IsConvex z.1 → 0 ≤ z.1 → SeesOnly Y z (sharp pr) → ∀ {ξ} {β ρ : ℝ}, 1 ≤ ρ → IsConvex (ρ • H.1 - H₀) →
      (∀ (R : Type) [Ring R] [Algebra ℚ R] [BigLength R], (theoryOf H R Y).IsTest (fun _ => True) β ((theoryOf H R Y).op ξ Period.Local.euler)) →
      ∃ t : Generic.Test (Y.all.axes H), (∀ (R : Type) [Ring R] [Algebra ℚ R] [BigLength R], Sums Y z Φ.1 ξ (t (R := R))) ∧ IsBounded Y z W t (L ρ * β) ∧
        ∀ (b : ℕ) ⦃h⦄, IsAmple (Y.all.rich H) h → IsNatural (Y.all.rich H) (kind Y z (b • W)) h t := by
  obtain ⟨H₀, cH, norm⟩ := Φ.bound
  obtain ⟨a, sum, terms⟩ := norm (const d 0)
  have := Φ.nonempty
  choose k pk g total div pos x c pc below using exists_steps Φ.1
  refine ⟨H₀, cH, (∑' l, a · l), ?_⟩
  filter_upwards [polars_values (eventually_theories_of_rich (d := d) terms), polars_mem (Tests.Space.mem_div (Y := whole P) cH),
    eventually_countable_forall.2 fun l => eventually_countable_forall.2 fun i => polars_mem (div l i)] with H rich mH mem X Y z W eW cz pz sees ξ β ρ one nef isTest
  subst eW
  let K := Y.all.cox H
  let T (R : Type) [Ring R] [Algebra ℚ R] [BigLength R] := K.sheaves (Y.all.regular H) R
  have fin (R : Type) [Ring R] [Algebra ℚ R] [BigLength R] := (isClosed_thick (R := R) K (Y.narrow H) (g := z) cz pz).isFinite (sees R) (Y.all.regular H)
  replace sum := (sum ρ).mul_right β
  choose s term bound using fun l (R : Type) [Ring R] [Algebra ℚ R] [BigLength R] => 
    rich Y R (fin R) (isTest R) ρ one ⟨ρ • (convex P).polar H - ⟨H₀, mH⟩, nef, rfl⟩ l
  have on {b : ℕ} {h} (am : IsAmple (Y.all.rich H) h) {R : Type} [Ring R] [Algebra ℚ R] [BigLength R] {E : (Y.all.axes H).Mod R} (k : (kind Y z (b • W)).Has h E) :
      IsAway Y z (Tests.Cox.IsomorphismClass.out (ob E)) ∧ (T R).LiesOn W (ob E) := ⟨(isAway_of am k).out cz pz, liesOn_of k Φ.eff.2⟩
  have le {b : ℕ} {h} (am : IsAmple (Y.all.rich H) h) {R : Type} [Ring R] [Algebra ℚ R] [BigLength R] {E : (Y.all.axes H).Mod R} (k : (kind Y z (b • W)).Has h E) (l) :
      ‖s l R (ob E)‖ ≤ a ρ l * β * ‖E‖ := (bound l R _ (on am k).1 (on am k).2).trans_eq (congrArg _ Tests.Cox.mass_isoClass)
  refine ⟨fun R _ _ _ E => ∑' l, s l R (ob E), fun R _ _ _ => ⟨(s · R), (term · R), fun _ _ _ => rfl⟩,
    fun b h am R _ _ _ E k => (tsum_of_norm_bounded (sum.hasSum.mul_right _) (le am k)).trans_eq (by rw [tsum_mul_right]), fun b h am => ⟨fun l R _ _ _ E => s l R (ob E), fun l => ⟨fun R _ _ _ _ _ _ e x y z =>
    (term l R).1 (Tests.Cox.ext_ob_iff_isExt.2 e) (on am x) (on am y) (on am z), _, rfl, fun δ p dom => ?_⟩, fun ε p => ?_⟩⟩
  · obtain ⟨u, eu⟩ : ∃ u : ℕ → Deg H, ∀ i, K.ord (u i) = g l i := ⟨fun i => ⟨_, mem l i⟩, fun _ => rfl⟩
    have e : ∑ i ∈ range (k l), u i = W := Subtype.ext ((map_sum K.ord ..).trans (by simpa only [eu] using total l))
    obtain ⟨q, m, pq, small, prod⟩ := exists_chain (b := b) K am (g := u) (fun i => eu i ▸ pos l i) (pk l) p (e ▸ dom)
    refine ⟨m, fun i => K.form (q • u (i % k l)), fun j => ∑ i ∈ range j, q • u (i % k l), fun i => by simp only [form_g, sum_range_succ_sub_sum], small, by rw [prod, e], fun i => ?_⟩
    dsimp only
    generalize i % k l = i
    obtain ⟨F, eq⟩ := K.exists_degree (Y.all.regular H) (Φ.ζ l (x l i) * ξ)
    simp only [Tests.Sheaves.op_mul] at eq
    refine ⟨F, fun R _ _ _ E has kill => ((term l R).2 (x l i) (ob E) (on am has) ?_).trans (eq R E)⟩
    have o : (T R).LiesOn (K.ord (q • u i)) (ob E) := (K.liesOn_ord (by rw [map_smul, eu]; exact smul_nonneg pq (pos l i))).2 (Tests.Mods.nil_of_kills kill)
    rw [map_smul, eu] at o
    exact o.of_le (q * c l i) (fun p _ => (mul_le_mul_of_nonneg_left (below l i p) pq).trans_eq (mul_assoc ..).symm) (mul_nonneg pq (pc l i))
  · obtain ⟨C, dom⟩ := (am.eventually (Y.all.axes H).h).exists
    obtain ⟨m, small⟩ := (((tendsto_sum_nat_add (a ρ · * β)).abs.mul_const (cost d C)).eventually_le_const (show _ < ε by simpa)).exists
    refine ⟨m, fun R _ _ _ E has => ?_⟩
    dsimp only
    rw [← (sum.mul_right _ |>.of_norm_bounded (le am has)).sum_add_tsum_nat_add m, add_sub_cancel_left]
    refine (tsum_of_norm_bounded (((summable_nat_add_iff m).2 sum).hasSum.mul_right ‖E‖) fun _ => le am has _).trans ?_
    have := size_nonneg h E; have : 0 ≤ ‖E‖ := size_polar E ▸ size_nonneg ..
    grw [le_abs_self (tsum _), ← size_polar, size_le am.nef dom, ← mul_assoc, small]

theorem PullbackFormula.exists_natural (Φ : PullbackFormula Z pr f σ) (ξ : Tests.Poly P) : ∀ᶠ H in polars P, ∀ {X : Summit.Model P d} (Y : X.Over) {z W : Deg H},
    W.1 = Z → IsConvex z.1 → 0 ≤ z.1 → SeesOnly Y z (sharp pr) → ∃ t : Generic.Test (Y.all.axes H),
      (∀ (R : Type) [Ring R] [Algebra ℚ R] [BigLength R], Sums Y z Φ.1 ξ (t (R := R))) ∧ ∀ (b : ℕ) ⦃h⦄, IsAmple (Y.all.rich H) h → IsNatural (Y.all.rich H) (kind Y z (b • W)) h t := by
  obtain ⟨H₀, cH, _, k⟩ := Φ.exists_bounded d
  filter_upwards [k, polars_mem (Tests.Space.mem_div (Y := whole P) cH)] with H k m X Y z W a b c e
  obtain ⟨⟨K, one, dom⟩, β, t⟩ := And.intro ((eventually_ge_atTop 1).and ((IsAmple.polar (A := Y.all.rich H)).eventually ⟨H₀, m⟩)).exists (exists_isTest Y H ξ)
  exact (k Y a b c e (ρ := K) one dom.2 t).imp fun _ => .imp_right And.right

variable (d) in
open Infinity.True.Finite in
theorem PullbackFormula.sums_special (Φ : PullbackFormula Z pr f σ) (special : IsSpecial D N pr) : ∀ᶠ H in polars P, ∀ {X : Summit.Model P d} {Y : X.Over} {z : Deg H},
    IsConvex z.1 → 0 ≤ z.1 → SeesOnly Y z (sharp pr) → ∀ {R : Type} [Ring R] [Algebra ℚ R] [BigLength R] {ξ t} {E : (Y.all.axes H).Mod R}, Sums Y z Φ.1 ξ t → IsAway Y z E →
      LiesOn Z E → LiesOn D E → t E = test pr (theoryOf H R Y) f D ((theoryOf H R Y).op ξ Period.Local.euler) (ob E) := by
  have div := (whole P).inf_div Φ.eff.1 special.1.div
  filter_upwards [polars_values ((eventually_theories_of_rich (d := d) (term_unique (Ω := sharp pr) Φ.1 div (le_inf Φ.eff.2 special.1.nonneg) inf_le_left)).and (Φ.special d special)),
    polars_mem Φ.eff.1, polars_mem special.1.div, polars_mem div] with H rich mZ mD mZD X Y z cz pz sees R _ _ _ ξ t E ⟨s, term, sum⟩ away x y
  obtain ⟨r, old, hs⟩ := (rich Y R).2 ((exists_isTest Y H ξ).choose_spec R)
  refine (sum E away x).trans ((tsum_congr fun l => (rich Y R).1 ((isClosed_thick (R := R) (Y.all.cox H) (Y.narrow H) (g := z) cz pz).isFinite (sees R) (Y.all.regular H)) (term l) (old l)
    (fun M q m => ⟨⟨q, m.mono fun _ _ => inf_le_left⟩, m.mono fun _ _ => inf_le_right⟩) (ob E) (away.out cz pz) ?_).trans (hs _ y).tsum_eq)
  have mem {u} (m : u ∈ Deg H) : u ∈ (theoryOf H R Y).Div := (Y.all.cox H).mem_div.2 ⟨⟨u, m⟩, rfl⟩
  exact (show (theoryOf H R Y).LiesOn Z (ob E) from x).inf y ⟨mem mZ, Φ.eff.2⟩ ⟨mem mD, special.1.nonneg⟩ (mem mZD)

instance {X : Summit.Model P d} (Y : X.Over) (H) : HasStandard (Y.all.axes H) := ⟨fun R _ _ _ => let ⟨v, k⟩ := Grand.GradedComplexes.exists_standard d 0
  ⟨_, k ⟨1 / 10, by simp, le_rfl, 0, v⟩ le_rfl _ (Y.all.regular H) R⟩⟩

end FormsAsCovers.Summit.Generic
