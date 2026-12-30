import Gln.GaussianModel.FormsAsCovers.MainTheorem.NearSheaf.Volume.PointClass
import Gln.GaussianModel.FormsAsCovers.MainTheorem.NearSheaf.Nodes.FibreOnBand
import Gln.GaussianModel.FormsAsCovers.MainTheorem.NearSheaf.Nodes.ProductOfTests
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Fibres.Functoriality.ExactFunctor

noncomputable section
namespace FormsAsCovers.Summit.Near.Volume
open Filter FormsAsCovers.Tests FormsAsCovers.Tests.Global FormsAsCovers.Tests.Space FormsAsCovers.Tests.Sheaves NumberField Fibres
open Grand (HasField Fld frank)
open Grand.Limit (Divisors majorant majorant_pos)
open FormsAsCovers.Graph (Pair graph IsGauss)
open FormsAsCovers.Near.Copy (whole)
open FormsAsCovers.Near.Cross (factor)
open FormsAsCovers.Infinity.True (IsFamily FiniteCharts)
open FormsAsCovers.Infinity.True.Finite (on)
open GaussianFoundations.Ideles (Place)
open MvPolynomial (X C supported)

variable {P Q : Type} {z Z W : P → ℝ}

def HasSums (a : ℕ → ℕ → ℝ) (x : ℝ) : Prop := ∃ s, HasSum s x ∧ ∀ l, HasSum (a l) (s l)

section
variable {T : Sheaves P} (ez : T.Eff z) (meet : ∀ N, T.LiesOn z N → T.LiesOn W N → T.LiesOn Z N)
include ez meet

theorem res_res_congr {U} (e : T.Eff U) (le : U ≤ W) {t s : T.Ob → ℝ} (h : ∀ N, T.LiesOn Z N → T.LiesOn U N → t N = s N) (O) : T.res z (T.res U t) O = T.res z (T.res U s) O :=
  thick_top.res_congr ez (fun _ _ => (thick_liesOn z).res_congr e fun N a b => h N (meet N a (b.mono fun p _ => le p)) b) trivial

theorem hasSum_res (eW : T.Eff W) {U : ℕ → P → ℝ} (eU : ∀ l, T.Eff (U l)) (le : ∀ l, U l ≤ W) {t s : ℕ → T.Ob → ℝ} {r E} (test : ∀ l, T.IsTest (T.LiesOn Z) (E l) (t l))
    (sum : Summable E) (eq : ∀ N, T.LiesOn Z N → r N = ∑' l, t l N) (near : ∀ l N, T.LiesOn Z N → T.LiesOn (U l) N → t l N = s l N)
    (far : ∀ l N, T.LiesOn Z N → T.LiesOn (W - U l) N → t l N = 0) (O) : HasSum (fun l => T.res z (T.res (U l) (s l)) O) (T.res z (T.res W r) O) := by
  obtain ⟨⟨R, a, b⟩, R', a', b'⟩ := And.intro (exists_dom ez.1) (exists_dom eW.1)
  rw [res_res_congr ez meet eW le_rfl fun N m _ => eq N m]
  refine (hasSum_map_tsum_of_bounded_linear (Φ := fun t => T.res z (T.res W t) O) (E := T.price R ^ 2 * T.price R' ^ 2 * T.mass O) (fun c χ t => ?_) (by simp) test sum).congr_fun fun l => ?_
  · exact ((thick_top.isTest_res ez (((thick_liesOn z).isTest_res eW (t.mono fun N m => meet N m.1 m.2) a' b').mono fun _ => And.right) a b).le trivial).trans_eq (by ring)
  have e : T.Eff (W - U l) := ⟨sub_mem eW.1 (eU l).1, sub_nonneg.2 (le l)⟩
  rw [thick_top.res_congr (t := T.res W (t l)) (s := T.res (U l) (t l) + T.res (W - U l) (t l)) ez (fun N _ m => ?_) trivial, map_add, Pi.add_apply,
    res_res_congr ez meet (eU l) (le l) (near l), res_res_congr (s := 0) ez meet e (sub_le_self _ (eU l).2) (far l)]
  · simp
  simpa using (thick_liesOn z).res_add (eU l) e ((test l).1.mono fun N m => meet N m.1 (by simpa using m.2)) m

end

variable [Divisors P] [Divisors Q] {Ω : Set P} {n N d : ℕ} [NeZero d]

theorem op_eq_of_null (node : IsNode Ω z) {ζ ξ : Tests.Poly P} (a : ζ - ξ ∈ supported ℝ (whole P).Div) (h : (ζ - ξ).rename (on Ω) ∈ (space Ω).null (on Ω z)) :
    ∀ᶠ T in theories P d, ∀ ⦃a χ⦄, T.IsTest (fun _ => True) a χ → ∀ O, T.op (X z * ζ) χ O = T.op (X z * ξ) χ O := node.of_inner <| by
  filter_upwards [inner_whole_op a, eventually_inner_of_rich (eventually_null h (on_div node.div)), inner_whole (eventually_theories_of_rich (eventually_div node.div))] with I op null div a χ t O
  have e : I.S.Eff z := ⟨div, node.nonneg⟩
  simpa only [mul_sub, map_sub, LinearMap.sub_apply, Pi.sub_apply, sub_eq_zero] using thick_top.op_X_mul (ζ := ζ - ξ) (M := O) e t trivial fun _ _ t => by
    obtain ⟨M, eq⟩ := I.inside.range.1 (liesOn_cone e O)
    rw [← eq, op (t.1.mono (by simp))]
    exact null (I.isTest_iff.2 (t.mono (by simp))) (I.liesOn M)

variable [HasField n] [IsPrincipalIdealRing (𝓞 (Fld n))] [NeZero n] [NeZero N] {pr pr' : P → Pair n} {𝔭 : Place (Fld n)} {f g f' g' : Lattices n N → ℝ} {η c : ℝ}

variable (N Ω pr) in
structure Grid where
  eq : Ω = sharp pr
  family : IsFamily pr
  K : Charts Ω (fun p => (pr p).chain) (fun p => graph (pr p).det) N
  net : K.atlas.Net
  bounded : ∃ H m, net.Bounded H m
  rapid {f σ} : IsShort f σ → net.Rapid {z | |spot z - σ| ≤ 1 / 4} f
  test {Z f σ d} [NeZero d] : IsSpecial Z N pr → IsShort f σ → ∀ᶠ I in inner Ω Z d, ∀ ⦃a χ⦄, I.S.IsTest (I.S.LiesOn Z) a χ →
    ∀ M, test pr I.S f Z χ (I.ι M) = net.test I.T f (on _ Z) (χ ∘ I.ι) M

def pull {Ω' : Set Q} {ρ : P → Q} {c τ} (K : Charts (n := n) Ω' c τ N) (m : MapsTo Ω Ω' ρ) (U : Flat.IsUnits fun p => c (ρ p)) :
    Charts Ω (fun p => c (ρ p)) (fun p => τ (ρ p)) N := { K with
  units := U
  patch o := m.patch (K.patch o)
  isChart o := have k := K.isChart o
    ⟨k.frame, k.near, k.linear, @fun p => k.stays (p := m.map p), @fun p => k.accurate (p := m.map p), k.le, k.a, k.b, k.main, @fun p _ => k.core (p := m.map p)⟩
  convex o i := let ⟨_, c, e⟩ := K.convex o i; ⟨_, m.convex c, fun p => @e (m.map p)⟩
  bounded := by
    obtain ⟨⟨M, z, k, b⟩, A, l⟩ := And.intro K.bounded (Divisors.exists_le (m.pulls Divisors.majorant_mem))
    refine ⟨M * |A|, by positivity, k, fun o => let ⟨H, c, s, b⟩ := b o; ⟨_, m.pulls c, fun p => (s (ρ p)).trans ?_, m.bounded b⟩⟩
    have := size_pos o.1.1; have := majorant_pos p
    grw [show majorant (ρ p) ≤ _ from le_of_abs_le (l p), ← le_abs_self A]; linarith }

def ratio (k : ℕ) : ℝ := k * factor (k - 1)

namespace Grid

def of {pr : Q → Pair n} {ρ : P → Q} (K : FiniteCharts N pr) (m : MapsTo Ω (sharp pr) ρ) (eq : Ω = sharp fun p => pr (ρ p)) (h : IsFamily fun p => pr (ρ p)) :
    Grid Ω N fun p => pr (ρ p) :=
  let B := (ChartNet.of K).pull m ⟨h.chains.2, h.chains.3⟩
  { eq, family := h, K := pull K m ⟨h.chains.2, h.chains.3⟩
    net := ⟨K.net.chart, K.net.bump, fun l o => (K.net.smooth l o).imp fun _ k p => k (m.map p), K.net.mem, K.net.core, fun o => (K.net.finite o).imp fun _ k p => k (m.map p)⟩
    bounded := B.bounded
    rapid w := ⟨w.1.smooth _, fun _ => w.2, (B.rapid w.isRapid).3⟩
    test z w := z.test_eq_net_test eq B w.isRapid }

variable (G : Grid Ω N pr) (G' : Grid Ω N pr') (l l' : ℕ)

abbrev patch := G.K.patch (G.net.chart l)
abbrev weight (f : Lattices n N → ℝ) := G.K.atlas.weight (G.net.chart l) (G.net.part l * f)
abbrev value (f : Lattices n N → ℝ) (p : Ω) : ℝ := (G.net.part l * f) (G.K.point (G.net.chart l) p)

def poly (f : Lattices n N → ℝ) : Tests.Poly P := (dot (G.patch l) (G.weight l f)).rename up

theorem poly_mem : G.poly l f ∈ supported ℝ (whole P).Div := rename_mem (dot_mem _ _) fun _ _ => up_div _

theorem on_poly : (G.poly l f).rename (on Ω) = dot (G.patch l) (G.weight l f) := by
  rw [poly, MvPolynomial.rename_rename, rename_congr (g := on Ω ∘ up) (g' := id) (dot_mem _ _) fun _ => on_up]; simp

theorem weigh_eq (s : f ∈ G.K.atlas.smooth) {u} (b : Below u (G.patch l).e) : weigh (G.patch l).label (G.weight l f) u = G.value l f * u := funext fun p => by
  obtain ⟨_, _, b⟩ := b
  obtain e | e := (show 0 ≤ (G.patch l).e p from (G.patch l).isLabel.nonneg p).eq_or_lt'
  exacts [by simp [weigh, show u p = 0 by simpa [e] using b p], congrArg (· * u p) (Atlas.weight_eq (G.net.part_smooth l s) e)]

variable [IsGauss (Fld n)] (good : ↑N ∉ 𝔭.asIdeal)
include good

theorem tube (s : f ∈ G.K.atlas.smooth) {p : Ω} (q : 0 < leg pr 𝔭 p) (e : 0 < (G.patch l).e p) (ne : G.weight l f ((G.patch l).label p) ≠ 0) :
    (G.patch l).e p = Tube.duration (G.K.sees (G.net.chart l) p) ∧ 0 ≤ (G.patch l).main p ∧ ∃ z, f z ≠ 0 ∧ (G.patch l).e p + (G.patch l).main p = graph (pr p).det (spot z) := by
  obtain rfl := G.eq
  replace ne := (Atlas.weight_eq (G.net.part_smooth l s) e).symm.trans_ne ne
  have h := atPrime G.family good
  have a : (G.patch l).e p = Tube.duration (G.K.sees (G.net.chart l) p) := by
    rw [(G.K.of_core e (G.net.part_core l f ne)).1, Tube.view_zParameter, h.isGood.choose_spec.2.level p (q.trans_eq (congrFun on_leg p)), sub_zero]
  have b : (G.patch l).main p = graph (pr p).det (spot (G.K.point _ p)) - _ := (G.K.isChart _).main e
  exact ⟨a, b ▸ sub_nonneg.2 (h.duration_le (mul_mem (G.net.chart l).2 ((G.K.isChart _).linear e)) ((G.K.isChart _).stays e)), _, right_ne_zero_of_mul ne,
    by rw [a, b]; exact add_sub_cancel ..⟩

theorem linked (s : f ∈ G.K.atlas.smooth) : Linked (G.patch l) (G.weight l f) (on Ω (leg pr 𝔭)) := fun i j => by
  refine null_mono (G.K.link_null _ (D := {p | G.weight l f ((G.patch l).label p) ≠ 0}.indicator (on Ω (leg pr 𝔭)) ⊓ (G.patch l).piece i j) (G.patch l).isLabel.div
    (fun p q => ?_) i j) fun p _ => le_inf le_rfl inf_le_right
  obtain ⟨a, b⟩ := lt_min_iff.1 q
  exact (G.tube l good s (indicator_pos.1 a).2 (b.trans_le (Patch.piece_le _ _ _ p)) (indicator_pos.1 a).1).1

variable (wf : IsShort f 0) (wg : IsShort g 0) (band : OnBand pr η W) (c0 : 0 ≤ c) (le : ∀ (p : Ω) s, |s| ≤ 1 / 4 → 0 < graph (pr p).det s → W p ≤ c * graph (pr p).det s)
include wf wg band c0 le

theorem hasSum : ∀ᶠ T in theories P d, ∀ ⦃a χ⦄, T.IsTest (T.LiesOn (special pr 𝔭)) a χ → ∀ O,
    HasSum (fun l => T.res (leg pr 𝔭) (T.res (W ⊓ c • up (G.patch l).e) (ratio (frank n) • T.op (G.poly l (f * g)) χ)) O)
      (T.res (leg pr 𝔭) (T.res W (Fibres.test pr T g (special pr 𝔭) (Fibres.test pr T f (special pr 𝔭) χ))) O) := by
  obtain rfl := G.eq
  have h := isSpecial G.family (G.patch 0).two_le good
  obtain ⟨⟨_, _, b⟩, _, adm⟩ := And.intro G.bounded (h.fibre.admits G.K 0)
  have x := G.rapid wf; have y := G.rapid wg
  have s := mul_mem x.1 y.1
  have dz := (isInside_leg G.family 𝔭).div
  have dU (l) := inf_div band.div (Submodule.smul_mem _ c (up_div (G.patch l).e))
  have nU (l) := le_inf band.nonneg (smul_nonneg c0 (up_nonneg (G.patch l).isLabel.nonneg))
  have eU (l) (p : sharp pr) : (W ⊓ c • up (G.patch l).e) p = min (W p) (c * (G.patch l).e p) := congr(min _ (c * $(on_up (G.patch l).isLabel.div) p))
  let φ : ContDiffBump (0 : ℝ) := ⟨1 / 4, 1 / 3, by norm_num, by norm_num⟩
  have sq (l) := term_test G.net adm adm y.1 x.1 (G.K.smooth_profile (ψ := φ) φ.contDiff) y.2 x.2 (fun _ z => φ.one_of_mem_closedBall (y.2 z))
    (fun i j p e e' z z' => G.K.point_eq e e' <| by
      have a : |spot (G.K.point i p) - 0| ≤ 1 / 4 := x.2 z
      have b : |spot (G.K.point j p) - 0| < 1 / 3 := φ.support_eq.le z'
      rw [abs_lt]; constructor <;> linarith [abs_le.1 a, abs_lt.1 b, Real.log_two_gt_d9]) l (G.K.xi_null _)
  have zero (l) := (G.patch l).vanishes (w := G.weight l (f * g)) h.fibre.div (inf_div h.fibre.div (on_div (sub_mem band.div (dU l)))) c0 fun p q e ne => by
    obtain ⟨-, m, z, ne, eq⟩ := G.tube l good s (lt_min_iff.1 (lt_min_iff.1 q).1).1 e ne
    have k := le p (spot z) (by simpa using wg.2 (right_ne_zero_of_mul ne)) (by linarith)
    refine inf_le_right.trans (sub_le_comm.1 (le_of_le_of_eq (le_min (sub_le_self (W p) (by positivity)) ?_) (eU l p).symm))
    rw [← eq] at k; linarith
  refine h.1.of_inner ?_
  filter_upwards [eventually_countable_forall.2 fun l => inner_op (dot_mem (G.patch l) (G.weight l (f * g))),
    G.test h wf, G.test h wg, inner_whole (h.isLocal wf).bound, eventually_inner_of_rich (G.net.exists_terms b adm h.fibre.convexOn y),
    eventually_inner_of_rich (G.net.isFar adm s ((Function.support_mul_subset_left ..).trans x.2)), eventually_inner_of_rich (eventually_countable_forall.2 sq), eventually_inner_of_rich (eventually_countable_forall.2 zero),
    eventually_inner_of_rich (eventually_countable_forall.2 fun l => (G.linked l good s).far_eq h.fibre.div (fun _ => inf_le_left) (G.K.xi_null _)),
    eventually_inner_of_rich (eventually_countable_forall.2 fun l => eventually_inf h.fibre.div (on_div (sub_mem band.div (dU l)))),
    eventually_countable_forall.2 fun l => (inner_mem (dU l)).and ((inner_mem (sub_mem band.div (dU l))).and (inner_whole (eventually_theories_of_rich (eventually_div (dU l))))),
    inner_whole (eventually_theories_of_rich ((eventually_div dz).and ((eventually_div band.div).and (eventually_inf band.div dz))))]
    with I op tf tg ⟨B, bound⟩ ⟨E, sum, terms⟩ far sq zero top inf mem ⟨dz, dW, meet⟩ a χ t O
  have t₀ := I.isTest_iff.2 t
  have t₁ := I.isTest_iff.2 (bound t)
  replace tg := tg (bound t)
  rw [show Fibres.test pr I.S f _ χ ∘ I.ι = G.net.test I.T f _ _ from funext (tf t)] at t₁ tg
  obtain ⟨C, C0, below⟩ := band.below 𝔭
  refine hasSum_res (t := fun l => I.extend (G.net.term I.T g (on _ (special pr 𝔭)) (G.net.test I.T f (on _ (special pr 𝔭)) (χ ∘ I.ι)) l)) ⟨dz, leg_nonneg⟩
    (fun M a b => (meet M b a).of_le C (fun p _ => le_of_abs_le (below p)) C0) ⟨dW, band.nonneg⟩ (fun l => ⟨(mem l).2.2, nU l⟩) (fun _ => inf_le_left)
    (fun l => I.isTest_iff.1 (by rw [I.extend_comp]; exact terms l _ _ t₁)) (sum.mul_right _) (I.forall_iff.2 fun M => (tg M).trans (by simp only [I.extend_apply]; rfl))
    (fun l => I.forall_iff.2 fun M m => ?_) (fun l => I.forall_iff.2 fun M m => ?_) O <;> rw [I.extend_apply, sq l t₀ t₁ M (I.liesOn M)]
  · rw [top l t₀ (far l _ _ t₀) M (I.liesOn M) (((I.inside.liesOn (mem l).1 (nU l)).2 m).of_le c (fun p _ => (eU l p).trans_le (min_le_right ..)) c0),
      ← op l t.1, ← mul_assoc]; rfl
  · exact mul_eq_zero_of_right _ (zero l _ _ _ (((thick_liesOn _).exists_op t₀ _).choose_spec.mono fun M _ => I.liesOn M) (FormsAsCovers.Near.Cross.isFar_act (far l _ _ t₀) _) M
      (I.liesOn M) (inf l M (I.liesOn M) ((I.inside.liesOn (mem l).2.1 (sub_nonneg.2 inf_le_left)).2 m)))

theorem hasSums (wf' : IsShort f' 0) (wg' : IsShort g' 0) (same : ∀ p, (pr' p).det = (pr p).det) {V E : ℕ → ℕ → P → ℝ} (dV : ∀ l l', V l l' ∈ (whole P).Div)
    (dE : ∀ l l', E l l' ∈ (whole P).Div) (eE : ∀ l l', on Ω (E l l') = (G.patch l).e ⊓ (G'.patch l').e)
    (eV : ∀ l l', on Ω (V l l') = G.value l (f * g) * (G'.value l' (f' * g') * (on Ω W ⊓ c • (G.patch l).e ⊓ c • (G'.patch l').e))) :
    letI Z := special pr 𝔭
    ∀ᶠ T in theories P d, ∀ ⦃a χ⦄, T.IsTest (fun _ => True) a χ → ∀ O,
      HasSums (fun l l' => ratio (frank n) ^ 2 * T.op (X (leg pr 𝔭) * (X (V l l') * X (E l l') ^ (4 * (frank n - 1)))) χ O)
        (T.res (leg pr 𝔭) (T.res W (Fibres.test pr T g Z (Fibres.test pr T f Z (Fibres.test pr' T g' Z (Fibres.test pr' T f' Z χ))))) O) := by
  have ez : leg pr' 𝔭 = leg pr 𝔭 := by ext; simp [leg, same]
  have eZ : special pr' 𝔭 = special pr 𝔭 := by ext; simp [special, leg, leg', same]
  have h := eZ ▸ isSpecial G'.family (G.patch 0).two_le good
  have loc := (h.isLocal (d := d) wg').comp (h.isLocal wf') h.1.div
  have node : IsNode Ω (leg pr 𝔭) := by
    refine ⟨?_, fun p q => G.eq ▸ sharp_of_leg q⟩
    obtain ⟨v, rfl⟩ := Period.exists_good good
    have u := Set.mem_of_eq_of_mem (funext fun p => (Graph.val_anomalyExponent (pr p).det v.b).symm) (G.family.dets.unit _)
    exact ⟨_, u, _, u, (funext fun p => (Period.Local.zeros_fieldAnomaly v (pr p).det_fixed).1).trans (inf_idem _).symm⟩
  have s := mul_mem (G.rapid wf).1 (G.rapid wg).1; have s' := mul_mem (G'.rapid wf').1 (G'.rapid wg').1
  have cut {W} {e : Ω → ℝ} (b : OnBand pr η W) (p : 0 ≤ e) : OnBand pr η (W ⊓ c • up e) :=
    b.mono (inf_div b.div (Submodule.smul_mem _ c (up_div e))) (le_inf b.nonneg (smul_nonneg c0 (up_nonneg p))) inf_le_left
  have b (l) := cut band (G.patch l).isLabel.nonneg
  have b' (l l') := cut (b l) (G'.patch l').isLabel.nonneg
  have second (l) := G'.hasSum (d := d) good wf' wg' ⟨(b l).1, (b l).2, band.3, by simpa only [same, ← G'.eq, ← G.eq] using (b l).4⟩ c0
    fun p s a => same p ▸ fun q => inf_le_left.trans (le p s a q)
  rw [ez, eZ] at second
  have mem {u} (m : u ∈ (whole P).Div) : X u ∈ supported ℝ ((whole P).Div : Set (P → ℝ)) := Algebra.subset_adjoin ⟨u, m, rfl⟩
  have null (l l') := op_eq_of_null (d := d) node (sub_mem (mul_mem (mem (b' l l').1) (mul_mem (G'.poly_mem (f := f' * g') l') (G.poly_mem (f := f * g) l)))
    (mul_mem (mem (dV l l')) (pow_mem (mem (dE l l')) (4 * (frank n - 1))))) <| by
      have eU : on Ω (W ⊓ c • up (G.patch l).e ⊓ c • up (G'.patch l').e) = on Ω W ⊓ c • (G.patch l).e ⊓ c • (G'.patch l').e :=
        congr(on Ω W ⊓ c • $(on_up (G.patch l).isLabel.div) ⊓ c • $(on_up (G'.patch l').isLabel.div))
      have nU : 0 ≤ on Ω W ⊓ c • (G.patch l).e ⊓ c • (G'.patch l').e := eU ▸ fun p => (b' l l').2 p
      have x := below_of_le (v := (G.patch l).e) nU c (fun _ => inf_le_left.trans inf_le_right) c0
      have y := below_of_le (v := (G'.patch l').e) nU c (fun _ => inf_le_right) c0
      simp only [map_sub, map_mul, map_pow, MvPolynomial.rename_X, on_poly, eE, eV, eU]
      rw [← G'.weigh_eq l' s' y, ← G.weigh_eq l s ((G'.patch l').weigh_below _ y x)]
      refine (G.linked l good s).dot_dot (ez ▸ G'.linked l' good s') (eU ▸ on_div (b' l l').1) x y fun p q e e' ne ne' => ?_
      obtain ⟨⟨-, m, z, ne, eq⟩, -, m', z', ne', eq'⟩ := And.intro (G.tube l good s q e ne) (G'.tube l' good s' (ez ▸ q) e' ne')
      rw [same] at eq'
      rw [graph_apart (σ := spot z) (σ' := spot z') (pr p).det_fixed (by linarith) (by linarith) (by
        rw [abs_lt]; constructor <;> linarith [abs_le.1 (wg.2 (right_ne_zero_of_mul ne)), abs_le.1 (wg'.2 (right_ne_zero_of_mul ne')), Real.log_two_gt_d9])] at eq
      constructor <;> linarith
  obtain ⟨C, C0, below⟩ := band.below 𝔭
  filter_upwards [G.hasSum good wf wg band c0 le, eventually_countable_forall.2 second, loc.bound, loc.act, eventually_theories_of_rich (eventually_div node.div),
    eventually_theories_of_rich (eventually_inf band.div node.div), eventually_countable_forall.2 fun l => eventually_theories_of_rich (eventually_div (b l).1),
    eventually_countable_forall.2 fun x : ℕ × ℕ => (eventually_theories_of_rich (eventually_div (b' x.1 x.2).1)).and (null x.1 x.2)] with T first second ⟨_, bound⟩ act dz meet dU null a χ t O
  have on {a χ} (t : T.IsTest (fun _ => True) a χ) : T.IsTest (T.LiesOn (special pr 𝔭)) a χ := t.mono (by simp)
  refine ⟨_, first (bound (on t)) O, fun l => ?_⟩
  have := (second l (on (thick_top.exists_op t (G.poly l (f * g))).choose_spec) O).mul_left (ratio (frank n))
  rw [res_res_congr (s := T.op (G.poly l (f * g)) _) ⟨dz, node.nonneg⟩ (fun M a b => (meet M b a).of_le C (fun p _ => le_of_abs_le (below p)) C0) ⟨dU l, (b l).2⟩ inf_le_left
    (t := Fibres.test pr' T g' _ (Fibres.test pr' T f' _ (T.op _ χ))) fun M m _ => act (on t) _ M m] at this
  simp only [map_smul, Pi.smul_apply, smul_eq_mul] at this ⊢
  refine this.congr_fun fun l' => ?_
  rw [← (null (l, l')).2 t, ← op_mul, funext (f := T.res _ _) (g := T.op _ _) fun M => thick_top.res_eq_op (M := M) (D := W ⊓ c • up (G.patch l).e ⊓ c • up (G'.patch l').e) ⟨(null (l, l')).1, (b' l l').2⟩
    (thick_top.additive_op t.1 (G'.poly l' (f' * g') * G.poly l (f * g))) trivial, ← op_mul,
    thick_top.res_eq_op ⟨dz, node.nonneg⟩ (thick_top.additive_op t.1 _) trivial, ← op_mul, sq, mul_assoc]

end Grid
end FormsAsCovers.Summit.Near.Volume
