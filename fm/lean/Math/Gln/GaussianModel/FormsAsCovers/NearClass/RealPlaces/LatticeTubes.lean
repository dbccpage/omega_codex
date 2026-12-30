import Gln.GaussianModel.FormsAsCovers.FormsAtInfinity.Poles.Main
import Gln.GaussianModel.FormsAsCovers.FormsAtInfinity.Poles.GoodPlaces
import Gln.GaussianModel.FormsAsCovers.SheafTests.GlobalAtlas.PatchExistence
import Gln.GaussianModel.FormsAsCovers.NearClass.RealPlaces.Periods

noncomputable section
namespace FormsAsCovers.Near.Copy
open Grand Grand.Limit Real Set Filter Topology NumberField Infinity
open FormsAsCovers.Graph hiding seen
open FormsAsCovers.Tests.Flat (IsUnits Label std seen)
open FormsAsCovers.Tests.Global (frames size copies)
open FormsAsCovers.Tube (view)
open Deep (Sits Finds OnTube)
open Patch (rho)
open Pole (IsGood IsUnder IsOrder cutOff exists_onTube eventually_unique legs_det isQuaternion_det)
open scoped ContDiff

variable {n : ℕ} {P : Type} [Divisors P] {Y : Tests.Space P} {c : P → Chain n} {u : P → ℝ}

def IsWhole (Y : Tests.Space P) : Prop := ∀ u, u ∈ Y.Convex ↔ IsConvex u

variable (P) in
def whole : Tests.Space P := ⟨⟨⟨⟨{u | IsConvex u}, Divisors.add_mem⟩, Divisors.unit_mem (zero_mem _)⟩, fun c _ => Divisors.smul_mem c.2⟩, Divisors.sup_mem⟩

theorem isWhole : IsWhole (whole P) := fun _ => .rfl

theorem IsWhole.div (h : IsWhole Y) : u ∈ Y.Div ↔ IsDivisor u :=
  ⟨fun d => (Tests.Space.exists_dominates d).imp fun _ d => ⟨(h _).1 d.1, (h _).1 d.2⟩,
    fun ⟨H, d⟩ => Tests.Space.Dominates.div (H := H) ⟨(h _).2 d.1, (h _).2 d.2⟩⟩

theorem convex_z (U : IsUnits c) : IsConvex fun p => (c p).z :=
  let ⟨_, m, e⟩ := (Patch.HasUnits.mk U.1 U.2).exists_z; ((IsConvex.of_unit m).max .zero).congr fun p => by simp [e]

variable [HasField n] [IsPrincipalIdealRing (𝓞 (Fld n))] {pr : P → Pair n} {ψ : ℝ → ℝ}

theorem convex_view (U : IsUnits fun p => view (c p) 1) : IsConvex fun p => (c p).z := by simpa only [Tube.view_z] using convex_z U

inductive Labelled (c : Chain n) (N : ℕ) (ε e : ℝ) : Label n → Prop
  | sharp {g : Label n} : c.z = 0 → dist g std ≤ ε → Tube.Stays (seen c g) → Tube.Accurate (seen c g) N → e ≤ Tube.duration (seen c g) - c.zp N → Labelled c N ε e g
  | blurred {b : BlurredBall n n} : Patch.InPatch c ε b → Patch.HasCells b N (fun i => 𝔸.finite (Tube.diag (Pi.single i 1))) →
    e ≤ -(c.z * log (Patch.rho b)) → Labelled c N ε e (Deep.labelOf b)

structure IsBases (i : 𝓞 (Fld n)) (K : Patch.Complexify n (frank n)) (t l : Fin (frank n) → Fin n → ℤ) : Prop where
  rot : K.rot = Graph.GraphBandOrders.acting n i
  pair : Deep.IsPair K t l
  ages {c : Chain n} {h : GL (Fin n) 𝔸} : c.IsFixed → h ∈ linearGL n → Tube.Stays (view c h) →
    ∀ j, Tube.age (view c h) (t j) = Tube.left (view c h) j ∧ Tube.age (view c h).mirror (l j) = Tube.right (view c h) j

variable (pr) in
structure TrueTube (t l : Fin (frank n) → Fin n → ℤ) (N : ℕ) (ε δ : ℝ) (W D e : P → ℝ) where
  g : P → Label n
  (m ξ η : P → ℝ)
  (a b : Fin (frank n) → P → ℝ)
  tube : IsTube (whole P) (fun p => (pr p).chain.z) W D e m g ξ η a b
  labelled (p) : 0 < e p → Labelled (view (pr p).chain 1) N (ε / 2) (e p) (g p)
  band (p) : n * dist (g p) std ≤ δ → 0 < e p ∧ W p ≤ e p + m p
  finite : IsPeriods (fun p => view (pr p).chain 1) (whole P) t l e g ξ η
  infinite : ∃ C, ∀ p b, Patch.InPatch (view (pr p).chain 1) ε b →
    |ξ p - (pr p).chain.z * log √b.q.trace| ≤ C * (pr p).chain.z ∧ |η p - (pr p).chain.z * log √b.q'.trace| ≤ C * (pr p).chain.z

variable (pr) in
def IsQuarter (N d : ℕ) (M : ℝ) (W : P → ℝ) : Prop := ∀ p, IsUnder (pr p).det (4 * W p + (M * (pr p).chain.z + (pr p).chain.zp N + (pr p).chain.zp d))

omit [Divisors P] in
theorem IsQuarter.mono {N d M M'} (h : IsQuarter pr N d M u) (l : M' ≤ M) : IsQuarter pr N d M' u := fun p =>
  have := mul_le_mul_of_nonneg_right l (pr p).chain.z_nonneg
  ⟨fun a b => by linarith [(h p).finite a b], fun q _ => ((h p).pole q (by linarith)).imp_left fun _ => by linarith⟩

variable [IsGauss (Fld n)] {i : 𝓞 (Fld n)} (hi : i * i = -1) (two : fdeg n = 2)

include two in
theorem exists_quarter (U : IsUnits fun p => (pr p).chain) (V : IsChains fun p => (pr p).det) (N d : ℕ) [NeZero N] [NeZero d] {M₁} (pM₁ : 0 ≤ M₁)
    (smooth : ContDiff ℝ ∞ ψ) (near : ∀ σ, ψ σ ≠ 0 → |σ| ≤ 1 / 5) (one : ψ ≤ 1) : ∃ (B W : P → ℝ) (M : ℝ), B.FactorsThrough (pr · |>.det) ∧
      (∀ p, IsOrder (pr p).det ψ M (B p)) ∧
      (∀ p, 4 * W p = B p - M * (pr p).chain.mirror.z - (M + M₁) * (pr p).chain.z - (pr p).chain.zp N - (pr p).chain.zp d) ∧
      IsConvex (-W) ∧ IsQuarter pr N d M₁ W := by
  obtain ⟨M, pM, band⟩ := ((eventually_ge_atTop 0).and (Pole.exists_convex_equation_isOrder (n := base n) two V smooth.neg
    (HasCompactSupport.of_support_subset_isCompact isCompact_Icc fun σ m => abs_le.1 (near σ m)).neg)).exists
  obtain ⟨H, convex, -, base, order⟩ := band 0
  replace order (p) : IsOrder (pr p).det ψ M (-H p) := by simpa using (order p).mul (-1)
  have cz : IsConvex fun p : P => (pr p).chain.mirror.z := (((IsConvex.of_unit (neg_mem (U.unit _))).max .zero).const_mul (inv_pos.2 (log_pos one_lt_two)).le).congr
    fun p => by rw [Chain.z, Chain.anomaly, Chain.mirror_G, div_eq_inv_mul]; rfl
  refine ⟨(-H ·), fun p => (-H p - M * (pr p).chain.mirror.z - (M + M₁) * (pr p).chain.z - (pr p).chain.zp N - (pr p).chain.zp d) / 4, M,
    fun _ _ e => congrArg Neg.neg (base e), order, fun p => by ring,
    (((((convex.add (cz.const_mul pM)).add ((convex_z U).const_mul (add_nonneg pM pM₁))).add (U.isConvex_zp₂ N)).add (U.isConvex_zp₂ d)).const_mul
      (show (0 : ℝ) ≤ 4⁻¹ by simp)).congr fun p => by dsimp; ring, fun p => (order p).isUnder (pr p).det_fixed (fun σ => ?_) ?_⟩
  · split_ifs with l; exacts [one σ, (not_not.1 (mt (near σ) l)).le]
  simp only [legs_det]; linarith

include hi two in
theorem IsBases.onTube {K t l} (bases : IsBases i K t l) {η : ℝ} (pη : 0 < η) : ∃ C : ℝ,
    ∀ᶠ ε in 𝓝[>] 0, ∀ {p : Pair n} {g A B E}, IsGood η p → Sits (view p.chain 1) ε g A B E →
      ((∃ j, A (t j) ≤ C * (view p.chain 1).z) ∧ ∃ j, B (l j) ≤ C * (view p.chain 1).z) ∧
      ∀ {e W X} {edge : Prop}, IsUnder p.det X → e ≤ E → 0 ≤ W → (edge → E + 2 * W ≤ X) → OnTube K t l (view p.chain 1) ε 1 e W edge := by
  have : NeZero (frank n) := ⟨(fieldRank_pos n).ne'⟩
  obtain ⟨rot, pair, ages⟩ := bases
  obtain ⟨C, least⟩ := pair.exists_least
  obtain ⟨δ, pδ, leaf⟩ := Patch.exists_leaf K
  have small : ∀ᶠ h : GL (Fin n) 𝔸 in 𝓝 1, |Tube.position h| ≤ 1 / 5 :=
    ((𝔸.continuous_absDet.tendsto _).log (𝔸.absDet_pos _).ne').neg.abs.eventually_le_const (by simp)
  refine ⟨C, ?_⟩
  filter_upwards [Tests.Flat.eventually_near (Tests.Flat.eventually_frame (one_mem _) small), Ioc_mem_nhdsGT pδ, Ioc_mem_nhdsGT pη, Tests.Flat.eventually_fine (n := n),
    Deep.eventually_deep (n := n) 0] with ε frame l₁ l₂ fine deep p g A B E good sits
  have pE := (zero_mul _).symm.trans_lt (deep sits)
  obtain ⟨z, d, s⟩ | @⟨b, h⟩ := sits
  · obtain ⟨h, pos, lin, e⟩ := frame d _ p.fixed s
    have s' := e ▸ s
    replace ages := ages p.fixed lin s'
    refine ⟨?_, fun {_ W _ _} under le pW edge => .sharp z d s le ?_ ?_ ?_⟩ <;> simp only [← e, ages, z, mul_zero]
    · exact ⟨(s'.exists_left p.fixed lin).imp fun _ => Eq.le, (s'.exists_right p.fixed lin).imp fun _ => Eq.le⟩
    · exact s'.exists_left p.fixed lin
    · exact s'.exists_right p.fixed lin
    intro m j lt
    obtain ⟨⟨a, le⟩, twice⟩ := good.tropical h lin s'
    rw [← e] at pE edge
    unfold Tube.term at le twice
    have := under.finite pos (ne_of_gt (by
      linarith [show 0 ≤ Tube.left _ a from s'.age_nonneg _, show 0 ≤ Tube.right _ a from s'.mirror.age_nonneg _]))
    exact (twice j (by linarith [edge m])).imp fun _ => .imp_right fun _ => by linarith
  obtain ⟨x, r⟩ := leaf (Boundary.Leaf.isComplex_view hi rot p.fixed good.planar (one_mem _)) (h.mono l₁.2)
  have z := h.1.z_pos
  obtain ⟨a, a'⟩ := least h.1 r (fine (Deep.dist_labelOf h))
  refine ⟨⟨a.imp fun _ e => by nlinarith only [e, z], a'.imp fun _ e => by nlinarith only [e, z]⟩,
    fun {_ W X _} under le pW edge => .blurred h r le fun m _ => ?_⟩
  have z' : 0 < (view p.chain 1).mirror.z := h.1.mirror_z ▸ div_pos z (sqrt_pos.2 h.1.det_pos)
  simp only [Tube.view_z, Patch.view_one_mirror_z] at z z' edge pE ⊢
  obtain ⟨q, weak⟩ := isQuaternion_det hi two z z'
  replace weak := (good.weak (h.mono l₂.2) _).1 ((weak (-log (rho b) + 2 * (W / p.chain.z)) (add_pos_of_pos_of_nonneg (pos_of_mul_pos_right pE z.le) (by positivity))).2
    (le_of_eq_of_le (by field_simp) ((edge m).trans (under.pole q (by linarith [edge m])).1)))
  replace weak := (Boundary.Leaf.isWeak_iff r h.1).1 (weak.smul _)
  rw [← mul_pow, sq_le_sq₀ (norm_nonneg _) (by positivity)] at weak
  refine (norm_div ..).trans_le ((div_le_of_le_mul₀ (norm_nonneg _) (exp_nonneg _) weak).trans_eq ?_)
  rw [neg_add, neg_neg, exp_add, exp_log (Patch.rho_pos h.1), one_add_one_eq_two]

section
variable (U : IsUnits fun p => view (pr p).chain 1)
include hi two U

theorem exists_duration {η : ℝ} (pη : 0 < η) : ∃ (D : P → ℝ) (C : ℝ), IsDivisor D ∧
    ∀ᶠ ε in 𝓝[>] 0, ∀ {p g A B E}, IsGood η (pr p) → Sits (view (pr p).chain 1) ε g A B E → E ≤ D p ∧ D p ≤ E + C * (pr p).chain.z := by
  have : NeZero (frank n) := ⟨(fieldRank_pos n).ne'⟩
  obtain ⟨K, t, l, M, dual, on⟩ := exists_onTube hi two pη
  obtain ⟨δ, pδ, on, coords, unique⟩ := (eventually_mem_nhdsWithin.and (on.and
    ((Deep.exists_coords U (fun i => (dual.ne_zero i).1) fun i => (dual.ne_zero i).2).and (eventually_unique U)))).exists
  choose! g A B E sits using fun (p : P) (h : IsGood η (pr p) ∧ ∃ g A B E, Sits (view (pr p).chain 1) δ g A B E) => h.2
  obtain ⟨θ, Y, X, C, h⟩ := coords {p | IsGood η (pr p) ∧ ∃ g A B E, Sits (view (pr p).chain 1) δ g A B E} g A B E sits
  have top {Y : Fin (frank n) → P → ℝ} (h : ∀ j, IsConvex (Y j)) : IsDivisor (Deep.top Y) := (IsConvex.sup' _ fun j _ => h j).isDivisor
  refine ⟨_, 2 * (2 * M + 6 * C), ((convex_view U).isDivisor.const_mul (2 * M + 6 * C)).sub ((top fun j => (h.convex j).1).add (top fun j => (h.convex j).2)), ?_⟩
  filter_upwards [Ioc_mem_nhdsGT pδ, Deep.eventually_deep (n := n) (M + 3 * C)] with ε le deep p g' A' B' E' good s
  have m : IsGood η (pr p) ∧ ∃ g A B E, Sits (view (pr p).chain 1) δ g A B E := ⟨good, _, _, _, _, s.mono le.2⟩
  obtain ⟨-, rfl⟩ := unique (sits p m) (s.mono le.2)
  have := abs_le.1 (h.compare (K := M) (fun p m => (on m.1 (sits p m)).1) (p := p) m (deep s)).1
  simp only [Tube.view_z] at this ⊢
  constructor <;> linarith [this.1, this.2]

theorem exists_tube [NeZero n] {K t l} (bases : IsBases i K t l) {η : ℝ} (pη : 0 < η) (good : ∀ p, IsGood η (pr p)) :
    ∀ᶠ ε in 𝓝[>] 0, ∀ N ≠ 0, ∃ δ > 0, ∃ d ≠ 0, ∃ M ≥ 0, ∃ (C : ℝ) (F : P → ℝ), Finds N (fun p => view (pr p).chain 1) (ε / 2) δ C d F ∧
      ∀ W, IsDivisor W → IsQuarter pr N d M W → ∀ D, IsDivisor D → 0 ≤ D → D ≤ W ⊔ 0 → Nonempty (TrueTube pr t l N ε δ W D (cutOff F W)) := by
  have : NeZero (frank n) := ⟨(fieldRank_pos n).ne'⟩
  obtain ⟨_, on⟩ := bases.onTube hi two pη
  obtain ⟨r, pos, leaf⟩ := Patch.exists_leaf K
  obtain ⟨G, L, dG, duration⟩ := exists_duration hi two U pη
  filter_upwards [on, duration, eventually_periods U bases.pair isWhole, eventually_unique U, Ioc_mem_nhdsGT pos] with ε on duration tube unique ⟨pε, lε⟩ N nN
  have half := half_le_self pε.le
  have : NeZero N := ⟨nN⟩
  obtain ⟨δ, pδ, d, nd, C, F, finds⟩ := Deep.exists_finds N U (half_pos pε)
  have : NeZero d := ⟨nd⟩
  obtain ⟨M, pM, lC, lδ⟩ := ((eventually_ge_atTop 0).and ((eventually_ge_atTop (C + L)).and (eventually_ge_atTop (L - log δ)))).exists
  refine ⟨δ, pδ, d, nd, M, pM, C, F, finds, fun W dW under D dD pD le => ?_⟩
  have dF : IsDivisor F := finds.dominated
  obtain ⟨R, dR, eR⟩ : ∃ R : P → ℝ, IsDivisor R ∧ ∀ p, R p = M * (pr p).chain.z + (pr p).chain.zp N + (pr p).chain.zp d :=
    ⟨_, (((convex_view U).isDivisor.const_mul M).add (U.isConvex_zp₂ N).isDivisor).add (U.isConvex_zp₂ d).isDivisor, by simp [Tube.view_zParameter]⟩
  have pos p := And.intro ((pr p).chain.fibreWeight_nonneg N) ((pr p).chain.fibreWeight_nonneg d)
  have pR p : 0 ≤ R p := by linarith [eR p, pos p, mul_nonneg pM (pr p).chain.z_nonneg]
  replace under p : IsUnder (pr p).det (4 * W p + R p) := eR p ▸ under p
  have key p (q : 0 < cutOff F W p) : ∃ g A B E, Sits (view (pr p).chain 1) ε g A B E ∧ F p ≤ E ∧ Labelled (view (pr p).chain 1) N (ε / 2) (cutOff F W p) g ∧
      (n * dist g std ≤ δ → E + L * (pr p).chain.z - R p ≤ max (F p) 0) := by
    obtain ⟨lt, pW⟩ : W p < F p ∧ 0 < W p := by simpa [cutOff] using q
    have low : cutOff F W p ≤ F p := by clear * - lt pW; grind [cutOff]
    obtain z | z := (view (pr p).chain 1).z_nonneg.eq_or_lt'
    · obtain ⟨g, d, s, acc, le⟩ := finds.sharp z (pW.trans lt)
      refine ⟨_, _, _, _, .sharp z (d.trans half) s, le.trans (sub_le_self _ (Chain.fibreWeight_nonneg ..)), .sharp z d s acc (low.trans le), fun l =>
        le_of_eq_of_le ?_ (finds.le_sharp z (l.trans' (le_mul_of_one_le_left dist_nonneg (Nat.one_le_cast.2 NeZero.one_le))) s acc)⟩
      simp [eR, Tube.view_z.symm.trans z, sub_sub]
    obtain ⟨b, h, cells, le⟩ := finds.blurred z (by
      simp only [Tube.view_z, Patch.view_one_mirror_z] at z ⊢
      obtain z' | z' := le_or_gt (pr p).chain.mirror.z 0
      · linarith
      simpa only [legs_det] using ((under p).pole (isQuaternion_det hi two z z').1 (by linarith [pR p])).2) (pW.trans lt)
    refine ⟨_, _, _, _, .blurred (h.mono half), by rwa [mul_neg], .blurred h cells (low.trans le), fun l => ?_⟩
    simp only [Tube.view_z, eR] at z ⊢
    obtain big | small := le_total δ (Patch.rho b)
    · exact le_max_of_le_right (by nlinarith [pos p, log_le_log pδ big])
    have := finds.le_of_blurredBall (b := b) ⟨h.1, fun i => l.trans' ?_, small⟩ cells
    · simp only [Tube.view_z] at this; exact le_max_of_le_left (by nlinarith [pos p])
    have one : (1 : ℝ) ≤ n := Nat.one_le_cast.2 NeZero.one_le
    rw [EuclideanSpace.norm_eq, sqrt_le_left (by positivity)]
    refine (Finset.sum_le_card_nsmul _ _ (dist (Deep.labelOf b) std ^ 2) fun j _ => pow_le_pow_left₀ (norm_nonneg _) ?_ 2).trans
      (by rw [Finset.card_fin, nsmul_eq_mul, mul_pow]; gcongr; nlinarith)
    refine le_of_eq_of_le ?_ ((dist_le_pi_dist _ _ j).trans (dist_le_pi_dist (Deep.labelOf b) std i))
    simp [Deep.labelOf, std, Real.dist_eq, BallForms.pos, Pi.single_apply]
  obtain ⟨m, dm, em⟩ : ∃ m, IsDivisor m ∧ ∀ p, m p = max (2 * W p + R p - G p) 0 := ⟨_, (((dW.const_mul 2).add dR).sub dG).max .zero, fun _ => rfl⟩
  obtain ⟨g, ξ, η, a, b, A, tube, finite, sits, infinite⟩ := tube
    1 one_pos W D (isWhole.div.2 dD) (cutOff F W) (isWhole.div.2 (by unfold cutOff; fun_prop)) m (isWhole.div.2 dm) pD (fun _ => le_max_right ..)
    (fun _ => by simp [em]) le ⟨3, by simp, fun p => by simp only [Pi.inf_apply, Pi.sup_apply, Pi.zero_apply, em]; clear * -; grind [cutOff]⟩ fun p q => by
      obtain ⟨lt, pW⟩ : W p < F p ∧ 0 < W p := by simpa [cutOff] using q
      obtain ⟨_, _, _, E, s, le, -⟩ := key p q
      exact (on (good p) s).2 (under p) (by clear * - le lt pW; grind [cutOff]) pW.le fun pos => by
        linarith [(duration (good p) s).1, (lt_max_iff.1 (em p ▸ pos)).resolve_right (lt_irrefl _)]
  obtain ⟨g', same, off⟩ : ∃ g' : P → Label n, (∀ p, 0 < cutOff F W p → g' p = g p) ∧ ∀ p, n * dist (g' p) std ≤ δ → 0 < cutOff F W p :=
    ⟨fun p => if 0 < cutOff F W p then g p else (fun _ _ => 2 * δ) + std, by simp +contextual, fun p l => by_contra fun no => by
      simp only [no, ite_false, dist_eq_norm, add_sub_cancel_right, pi_norm_const, norm_of_nonneg (mul_pos two_pos pδ).le] at l
      nlinarith [Nat.one_le_cast (α := ℝ).2 (NeZero.one_le (n := n))]⟩
  have close p (q : 0 < cutOff F W p) (deep : A * (pr p).chain.z < W p) : |η p - (-ξ - G) p| ≤ |2 * A + L| * (pr p).chain.z := by
    obtain ⟨_, _, E, s, le⟩ := sits p q
    rw [Tube.view_z] at le
    replace le := abs_le.1 (le deep); have := duration (good p) s
    exact le_trans (abs_le.2 ⟨by dsimp; linarith, by dsimp; linarith⟩) (mul_le_mul_of_nonneg_right (le_abs_self _) (Chain.z_nonneg _))
  have flat {S T : Set P} {u v : P → ℝ} (h : (whole P).FlatOn S u) (e : ∀ p ∈ T, p ∈ S ∧ v p = u p) : (whole P).FlatOn T v :=
    ⟨h.1.imp fun _ => .imp_right fun h p m => (e p m).2.trans (h (e p m).1), h.2.imp fun _ => .imp_right fun h p m => (congrArg Neg.neg (e p m).2).trans (h (e p m).1)⟩
  simp only [Tube.view_z] at tube infinite
  refine ⟨g', m, ξ, -ξ - G, a, b, isTube_congr (C := |2 * A + L|) tube tube.edge.left.div (sub_mem (neg_mem tube.edge.left.div) (isWhole.div.2 dG))
    (.of_forall fun _ p _ _ => by simpa using mul_nonneg (abs_nonneg _) (Chain.z_nonneg _)) ((tendsto_natCast_atTop_atTop.eventually_ge_atTop A).mono fun _ l p q deep =>
      close p q (deep.trans_le' (mul_le_mul_of_nonneg_right l (Chain.z_nonneg _)))) same,
    fun p q => let ⟨_, _, _, _, s, _, label, _⟩ := key p q; let ⟨_, _, _, s', _⟩ := sits p q; (same p q).trans (unique s' s).1 ▸ label, fun p l => ⟨off p l, ?_⟩,
    ⟨fun i => flat (finite.left i) fun p m => ⟨m, by rw [same p m.1]⟩, fun i => flat (finite.right i) fun p ⟨m, l⟩ => ⟨⟨m, same p m.1 ▸ l⟩, by
      have := close p m.1
      simp only [Tube.view_z.symm.trans m.2, mul_zero, abs_nonpos_iff, sub_eq_zero] at this
      rw [same p m.1, this (show W p < F p ∧ 0 < W p by simpa [cutOff] using m.1).2]⟩⟩, A + |L|, fun p b h => by
      obtain ⟨x, r⟩ := leaf (Boundary.Leaf.isComplex_view hi bases.rot (pr p).fixed (good p).planar (one_mem _)) (h.mono lε)
      have a := abs_le.1 (infinite p b x h r); have e := duration (good p) (.blurred h)
      obtain ⟨z, z'⟩ := mul_ne_zero_iff.1 (Patch.rho_pos h.1).ne'
      rw [Tube.view_z, rho, log_mul z z'] at e
      have := mul_le_mul_of_nonneg_right (le_abs_self L) (pr p).chain.z_nonneg
      simp only [abs_le, Pi.sub_apply, Pi.neg_apply]; refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> linarith⟩
  obtain ⟨_, _, _, E, s, -, -, le⟩ := key p (off p l)
  obtain ⟨_, _, _, s', -⟩ := sits p (off p l)
  obtain rfl := (same p (off p l)).trans (unique s' s).1
  have := (duration (good p) s).2; have le := le l
  rw [em]
  generalize L * (pr p).chain.z = x at this le
  clear * - this le; grind [cutOff]

end

omit [IsGauss (Fld n)]
variable [NeZero n] {j : ℕ}

variable (n) in
abbrev Unimodular := {h : frames n // |h.1.1.1.det| = 1}

instance : Inhabited (Unimodular n) := ⟨1, by simp⟩

def Unimodular.size (h : Unimodular n) : ℝ := Tests.Global.size h.1.1.1

theorem Unimodular.one_le (h : Unimodular n) : 1 ≤ h.size := Tests.Global.one_le_size _

variable (n P) in
def Many (_ : ℕ) := Unimodular n × P

instance : Divisors (Many n P j) := copies P (fun h : Unimodular n => h.size ^ j) fun h => pow_pos (one_pos.trans_le h.one_le) _

variable (pr) in
def Many.pair (q : Many n P j) : Pair n := (pr q.2).move ⟨_, (linearGL n).inv_mem q.1.1.2⟩ 1 <| by
  have := Tests.Global.position_toGL q.1.1.1
  rw [q.1.2, log_one, Tube.position, neg_inj] at this
  simp [eq_one_of_pos_of_log_eq_zero (𝔸.absDet_pos _) this]

omit [Divisors P] in
theorem Many.view_eq (q : Many n P j) : view (q.pair pr).chain 1 = Tests.Global.look (view (pr q.2).chain 1) q.1.1 := by
  rw [← Tests.Global.view_toGL]; simp [Many.pair, Pair.move, view, mul_smul]

theorem Many.isUnits (U : IsUnits fun p => (pr p).chain) : ∀ᶠ j in atTop, IsUnits fun q : Many n P j => view (q.pair pr).chain 1 := by
  obtain ⟨m, unit, k, C, bound⟩ := Tests.Global.exists_isUnits (Tests.Global.isUnits_view U 1) fun h : Unimodular n => h.1.1
  filter_upwards [eventually_ge_atTop m] with j le
  simp only [Many.view_eq]
  have up (q : Many n P j) {x C a : ℝ} (p : 0 ≤ a) (h : x ≤ C * a * (q.1.size ^ m * majorant q.2)) : x ≤ |C| * a * (q.1.size ^ j * majorant q.2) := by
    have := majorant_pos q.2; have := q.1.one_le
    grw [h, ← pow_le_pow_right₀ q.1.one_le le, ← le_abs_self]
  exact ⟨fun φ => ⟨⟨_, fun q => up q (Test.gauge_nonneg ..) (bound φ q)⟩, (unit φ).2⟩, k, |C|, fun φ q => up q (Test.gauge_nonneg ..) (bound φ q)⟩

theorem Many.convex (h : IsConvex u) {a : ℕ} (le : a ≤ j) : IsConvex fun q : Many n P j => q.1.size ^ a * u q.2 := by
  obtain ⟨M, bound⟩ := Divisors.exists_le h
  refine ⟨⟨|M|, fun q => ?_⟩, fun g => h.const_mul (pow_nonneg (zero_le_one.trans g.one_le) _)⟩
  have := majorant_pos q.2; have := q.1.one_le
  grw [abs_mul, abs_of_pos (by positivity), bound, mul_left_comm, pow_le_pow_right₀ this le, ← le_abs_self M]
  exact nonneg_of_mul_nonneg_left ((abs_nonneg _).trans (bound q.2)) (majorant_pos _)

theorem Many.convex_snd (h : IsConvex u) : IsConvex fun q : Many n P j => u q.2 := by simpa using Many.convex (n := n) h j.zero_le

theorem Many.divisor : IsDivisor u → IsDivisor fun q : Many n P j => u q.2
  | ⟨H, h⟩ => ⟨fun q => H q.2, Many.convex_snd h.1, Many.convex_snd h.2⟩

omit [Divisors P] in
theorem Many.isQuarter {N d M} (h : IsQuarter pr N d M u) : IsQuarter (Many.pair pr) N d M fun q : Many n P j => u q.2 := fun q => by
  simpa [Many.pair, Pair.move] using h q.2

end FormsAsCovers.Near.Copy
