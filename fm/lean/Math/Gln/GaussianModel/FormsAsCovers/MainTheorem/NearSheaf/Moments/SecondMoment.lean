import Gln.GaussianModel.FormsAsCovers.MainTheorem.NearSheaf.Moments.BandIntersections
import Gln.GaussianModel.FormsAsCovers.MainTheorem.NearSheaf.Moments.LineRemoval
import Gln.GaussianModel.FormsAsCovers.MainTheorem.NearSheaf.Moments.NodeSums
import Gln.GaussianModel.FormsAsCovers.MainTheorem.NearSheaf.Cover.Main
import Gln.GaussianModel.FormsAsCovers.MainTheorem.NearSheaf.Nodes.FarTestOfSquare
import Gln.GaussianModel.FormsAsCovers.MainTheorem.NearSheaf.Volume.TotalSpaceSquare

namespace FormsAsCovers.Summit.Near

open FormsAsCovers.Tests FormsAsCovers.Tests.Global FormsAsCovers.Tests.Sheaves FormsAsCovers.Tests.Space NumberField Fibres Filter Topology Finset
open RamanujanBound.Statement (IsCuspForm HasSatake)
open FormsAsCovers.Near.Copy (whole)
open Grand (HasField Fld frank)
open Grand.Limit (Divisors units)
open FormsAsCovers.Graph (Pair graph step IsGauss)
open FormsAsCovers.Infinity.True (IsFamily)
open FormsAsCovers.Tests.Cusp (weight IsTame)
open GaussianFoundations.Ideles (Place)
open Exact (point)
open Twin (π)

variable {Q : Type} [Divisors Q] {n N d : ℕ} [HasField n] [IsPrincipalIdealRing (𝓞 (Fld n))] [NeZero n] [NeZero N] [NeZero d] [IsGauss (Fld n)] {pr : Q → Pair n}
  {bad : Finset (Place (Fld n))} {𝔭 : Place (Fld n)} {φ : RamanujanBound.Cusp.GA (frank n) (Fld n) → ℂ} {α : Place (Fld n) → Fin (frank n) → ℂ} {ψ ρ : ℝ → ℝ} {η r L : ℝ}
  {V W R υ υ' : Q → ℝ} {a : ℂ}

set_option linter.unusedSectionVars false

theorem extends_mono {ζ} {F : Lattices n N → ℝ} {σ} (h : Extends pr W ζ F σ) (le : V ≤ W ⊔ 0) : Extends pr V ζ F σ := by
  obtain ⟨a, t, s, valid, ⟨g, splits, carries⟩, rest⟩ := h
  refine ⟨a, t, s, valid, ⟨g, splits, fun Ω e i => (carries Ω e i).imp fun C k => { k with cover := fun p x y => le_trans ?_ (k.cover p x y) }⟩, rest⟩
  have x := (k.mem p).1; have y : V p ≤ max (W p) 0 := le p
  clear * - x y; grind

theorem weight_turn (a : ℂ) (γ : ℝ → ℂ) : weight N (a • φ) γ = weight (n := n) N φ (a * γ ·) := funext fun y => by
  have : Cusp.value N (a • φ) y = a * Cusp.value N φ y := by
    simpa [Cusp.value, Function.comp_def, Pi.zero_def] using (Function.apply_extend (a * ·) (Cusp.lattice N) (g := (φ ·⁻¹)) 0 y).symm
  rw [weight, weight, this, mul_left_comm, mul_assoc]

variable (n) in
noncomputable def farCutoff (a : ℂ) (ρ : ℝ → ℝ) (L t : ℝ) : ℂ := Real.exp (-((frank n - 1) / 2 * L)) * (a * ρ (t + L))

theorem weightOf_far : weightOf N (a • φ) (cutoffAt n ρ L) = weight (n := n) N φ (farCutoff n a ρ L) := (weight_turn ..).trans <| congrArg _ <| funext fun t => by
  rw [cutoffAt, mul_assoc, ← Real.exp_add, farCutoff, Complex.ofReal_mul]; ring_nf

theorem lipschitz_far (h : LocallyLipschitz ρ) : LocallyLipschitz (farCutoff n a ρ L) := (lipschitzWith_smul (_ : ℂ)).locallyLipschitz.comp
  ((FormsAsCovers.Near.Cross.lipschitz_turn h a).comp (LocallyLipschitz.id.add (.const L)))

theorem farCutoff_ne {t} (h : farCutoff n a ρ L t ≠ 0) : ρ (t + L) ≠ 0 := Complex.ofReal_ne_zero.1 (right_ne_zero_of_mul (right_ne_zero_of_mul h))

theorem crossed_far (rank : 1 ≤ frank n) (α) (j : ℕ) : crossed 𝔭 α j (farCutoff n a ρ L) =
    fun t => (∑ i, α i ^ j) * (Real.exp ((frank n - 1) / 2 * (j * step 𝔭 - L)) / frank n : ℝ) * a * ρ (t - (j * step 𝔭 - L)) := funext fun t =>
  (crossed_shift 𝔭 α j (a * ρ ·) _ L t rank).trans (by rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]; push_cast; ring)

theorem IsBell.bump (h : IsBell r ψ) : Volume.IsBump ψ 0 := ⟨h.smooth.lipschitzWith_of_hasCompactSupport h.compact (by simp), h.compact, h.nonneg, h.pos⟩

theorem IsBell.lipschitz (h : IsBell r ψ) : LocallyLipschitz ψ := h.bump.1.choose_spec.locallyLipschitz

theorem IsBell.mul (h : IsBell η ψ) (k : IsBell r ρ) : IsBell η (ψ * ρ) := ⟨h.1.mul k.1, fun t => mul_nonneg (h.2 t) (k.2 t), fun t => (mul_le_of_le_one_left (k.2 t) (h.3 t)).trans (k.3 t),
  mul_pos h.4 k.4, fun ne => h.near (left_ne_zero_of_mul ne)⟩

theorem IsBell.central (h : IsBell r ρ) (small : r ≤ 1 / 5) (tame : IsTame N φ) (a : ℂ) : IsCentral (weight (n := n) N φ (a * ρ ·)) :=
  ⟨FormsAsCovers.Near.Cross.isWeight_turn tame h.lipschitz h.compact a,
    fun _ ne => (h.near (Complex.ofReal_ne_zero.1 (right_ne_zero_of_mul (Cusp.support_weight ne)))).trans small⟩

theorem IsBell.exists_whole (h : IsBell η ψ) (small : η ≤ 1 / 10) (fam : IsFamily pr) : ∃ W, OnBand pr η W ∧ (∀ p ∈ sharp pr, W p = Graph.band (pr p).det ψ) ∧
    ∀ᶠ s in 𝓝 0, ∀ p ∈ sharp pr, ψ 0 / 2 * graph (pr p).det s ≤ W p := by
  obtain ⟨W, div, pos, eq⟩ := Period.Plain.exists_divisor fam.dets h.smooth h.compact h.nonneg
  replace eq p (m : p ∈ sharp pr) := eq p ((Graph.z_eq_of_fieldAnomaly (pr p).first).trans m)
  have near t (ne : ψ t ≠ 0) : |t - 0| ≤ 1 / 4 := by rw [sub_zero]; linarith [h.near ne]
  refine ⟨W, ⟨div, pos, small, 1, one_pos, fun p m q => ?_⟩, eq, ?_⟩
  · obtain ⟨t, ne⟩ : ∃ t, graph (pr p).det t * ψ t ≠ 0 := by by_contra! z; exact q.ne' ((eq p m).trans ((tsum_congr z).trans tsum_zero))
    refine ⟨t, h.near (right_ne_zero_of_mul ne), ?_⟩
    rw [eq p m, band_eq_graph_mul near (left_ne_zero_of_mul ne) (near t (right_ne_zero_of_mul ne)), one_mul]
    exact mul_le_of_le_one_right (Graph.graph_nonneg ..) (h.le _)
  filter_upwards [(h.smooth.continuous.tendsto 0).eventually_const_le (half_lt_self h.pos), eventually_abs_sub_lt (0 : ℝ) (ε := 1 / 4) (by simp)] with s big l p m
  obtain z | ne := eq_or_ne (graph (pr p).det s) 0
  · rw [z, mul_zero]; exact pos p
  · rw [eq p m, band_eq_graph_mul near ne l.le, mul_comm]; exact mul_le_mul_of_nonneg_left big (Graph.graph_nonneg ..)

structure IsCore (pr : Q → Pair n) (V R υ υ' : Q → ℝ) : Prop extends IsInner pr V R where
  unit : υ ∈ units Q ∧ υ' ∈ units Q
  nonneg : 0 ≤ R
  points {p : Q} : 0 < R p → υ p ≤ V p ∧ υ' p ≤ V p
  large (𝔭 : Place (Fld n)) : ∃ c ≥ 0, ∀ p, 0 < special pr 𝔭 p → V p - R p ≤ (υ ⊔ 0) p + (υ' ⊔ 0) p + c * leg pr 𝔭 p

theorem IsCore.point_eq (h : IsCore pr V R υ υ') (p) (q : 0 < R p) : point V υ p = (υ ⊔ 0) p ∧ point V υ' p = (υ' ⊔ 0) p := by simp [point, h.points q]

theorem IsCore.exists_gap (h : IsCore pr V R υ υ') (near : IsStrip pr bad ψ 0 V) (a : OnBand pr η R) (b : OnBand pr η W)
    (eq : ∀ p ∈ sharp pr, W p = Graph.band (pr p).det ψ) (good : 𝔭 ∉ bad) :
    ∃ c ≥ 0, ∀ p, 0 < leg pr 𝔭 p → |R p - W p| ≤ (υ ⊔ 0) p + (υ' ⊔ 0) p + c * leg pr 𝔭 p := by
  obtain ⟨c, hc, le⟩ := h.large 𝔭
  refine ⟨c, hc, fun p q => ?_⟩
  obtain z | z := (special_nonneg (pr := pr) (𝔭 := 𝔭) p).eq_or_lt'
  · have zero {W} (b : OnBand pr η W) : W p = 0 :=
      ((min_le_iff.1 (((b.meets 𝔭).choose_spec.2 p).trans_eq (mul_eq_zero_of_right _ z))).resolve_right q.not_ge).antisymm (b.nonneg p)
    rw [zero a, zero b, sub_self, abs_zero]; exact add_nonneg (add_nonneg le_sup_right le_sup_right) (mul_nonneg hc q.le)
  have e : V p = W p := by simp [near.eq good z, eq p (sharp_of_leg q)]
  rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.2 ((le_or_gt (R p) 0).elim (·.trans (b.nonneg p)) (e ▸ h.le ·))), ← e]
  exact le p z

variable (N φ) in
def AreClasses (pr : Q → Pair n) (ρ : ℝ → ℝ) (L : ℝ) (V : Q → ℝ) (ζ : ℂ → Exact.Class Q) : Prop :=
  ∀ a ∈ ({1, .I} : Finset ℂ), Extends pr V (ζ a) (weightOf N (a • φ) (cutoffAt n ρ L)) (-L)

def HasMoment (T : Sheaves Q) (ζ ξ : Fin 2 → ℂ → Exact.Class Q) (U U' D R : Q → ℝ) (χ : T.Ob → ℝ) (O : T.Ob) (x : ℝ) : Prop :=
  ∀ ⦃t' : ℂ → T.Ob → ℝ⦄ ⦃t : ℂ → ℂ → T.Ob → ℝ⦄, (∀ b, IsLimit U' (ζ 1 b) T χ (t' b)) → (∀ a b, IsLimit U (ζ 0 a) T (t' b) (t a b)) → ∀ K ≥ (0 : ℝ), ∀ g ∈ T.Div,
    ∃ y : ℂ → ℂ → ℝ, ∑ a ∈ {1, .I}, ∑ b ∈ {1, .I}, y a b = K * x ∧ ∀ a ∈ ({1, .I} : Finset ℂ), ∀ b ∈ ({1, .I} : Finset ℂ),
      Tendsto (fun j => T.op ((ξ 0 a * ξ 1 b).poly D j) (t a b) (T.twist g (T.cone (K • R) O))) atTop (𝓝 (y a b))

theorem cone_of_res {T : Sheaves Q} {t O x} (e : T.Eff R) (add : T.Additive (T.LiesOn R) t) (h : ∀ g ∈ T.Div, T.res R t (T.twist g O) = x) {g} (m : g ∈ T.Div) :
    t (T.twist g (T.cone R O)) = x := T.cone_twist e m O ▸
  todd_cancel (χ := fun M => t (T.cone R M)) (fun _ _ _ k _ _ _ => add (T.cone_ext e k) (liesOn_cone e _) (liesOn_cone e _) (liesOn_cone e _)) e.1
    (fun g m => (act_comp_cone e _).trans (h g m)) g m

variable (three : 3 ≤ frank n) (tame : IsTame N φ) (cusp : IsCuspForm φ) (good : ∀ 𝔭 ∉ bad, ↑N ∉ 𝔭.asIdeal ∧ HasSatake 𝔭 φ (α 𝔭) ∧ ∀ i, ‖α 𝔭 i‖ = 1)
  (bell : IsBell η ψ) (cut : IsBell (2 * η) ρ) (small : η ≤ 1 / 30)
include three tame cusp good bell cut small

theorem hasMoment_sum {pr : Fin 2 → Q → Pair n} (h : IsSquare (pr 0) (pr 1)) {B ζ ξ} (near : IsStrip (pr 0) bad ψ 0 V) (far : IsStrip (pr 0) bad ψ (-L) B)
    (core : IsCore (pr 0) V R υ υ') (classes : ∀ i, AreClasses N φ (pr i) ρ 0 V ((ζ : Fin 2 → _) i) ∧ AreClasses N φ (pr i) ρ L B ((ξ : Fin 2 → _) i)) (long : 1 < L)
    (band : OnBand (pr 0) η W) (eq : ∀ p ∈ sharp (pr 0), W p = Graph.band (pr 0 p).det ψ) {s : Finset (Place (Fld n))} {j : _ → ℕ} (out : ∀ 𝔭 ∈ s, 𝔭 ∉ bad)
    (period : ∀ 𝔭 ∈ s, |j 𝔭 * step 𝔭 - L| ≤ 3 * η) (all : ∀ 𝔭 (j : ℕ), |j * step 𝔭 - L| ≤ 3 * η → 𝔭 ∈ s) :
    ∀ᶠ T in theories Q d, ∀ ⦃A χ O⦄ ⦃x : Place (Fld n) → ℝ⦄, T.IsTest (fun _ => True) A χ → (∀ 𝔭 ∈ s, ∀ g ∈ T.Div, ∑ a ∈ {1, .I}, ∑ b ∈ {1, .I},
      Volume.number (pr 0) (pr 1) T 𝔭 W (weight N φ (a * ρ ·)) (weight N φ (crossed 𝔭 (α 𝔭) (j 𝔭) (farCutoff n a (ψ * ρ) L))) (weight N φ (b * ρ ·))
        (weight N φ (crossed 𝔭 (α 𝔭) (j 𝔭) (farCutoff n b ρ L))) (T.op (.X (υ ⊔ 0) * .X (υ' ⊔ 0)) χ) (T.twist g O) = x 𝔭) →
      HasMoment T ζ ξ (point V υ) (point V υ') (B ⊔ 0) R χ O (∑ 𝔭 ∈ s, x 𝔭) := by
  have hη := bell.radius
  have on := core.onBand core.nonneg near bell (by linarith)
  have central := cut.central (n := n) (by linarith) tame
  have first i a (m : a ∈ ({1, .I} : Finset ℂ)) : Extends (pr i) V (ζ i a) (weight N φ (a * ρ ·)) 0 := by
    have := (classes i).1 a m
    rwa [weightOf_far, neg_zero, show farCutoff n a ρ 0 = (a * ρ ·) from funext (by simp [farCutoff])] at this
  have second i a (m : a ∈ ({1, .I} : Finset ℂ)) : Extends (pr i) B (ξ i a) (weight N φ (farCutoff n a ρ L)) (-L) := by
    rw [← weightOf_far]; exact (classes i).2 a m
  have part {υ} (u : υ ∈ units Q) : point V υ ∈ (whole Q).Div ∧ 0 ≤ point V υ ∧ point V υ ≤ V ⊔ 0 := ⟨Exact.point_div near.div u, le_sup_right, Exact.point_le le_rfl⟩
  have lim a x b y := h.tendsto (d := d) (α := α) (j := j) (ψ := (ψ <| · + L)) (U := point V υ) (U' := point V υ') three tame cusp on (central a) (central b) (first 0 a x)
    (first 1 b y) (by simp [part core.unit.1, part core.unit.2]) (second 0 a x) (second 1 b y) le_rfl long (lipschitz_far cut.lipschitz) (lipschitz_far cut.lipschitz)
    (fun t ne => by linarith [cut.near (farCutoff_ne ne)]) (fun t ne => by linarith [cut.near (farCutoff_ne ne)]) (bell.smooth.comp (by fun_prop)) (fun t ne => by linarith [bell.near ne])
    (core.meet core.nonneg near bell (by linarith) h.1 far bell (by linarith) long (sup_div far.div (zero_mem _)) le_sup_right one_pos (by simp +contextual [le_of_lt])
      fun 𝔭 j l => all 𝔭 j (by linarith))
    (fun 𝔭 m p q => by simp [far.eq (out 𝔭 m) q, Graph.band_nonneg, bell.nonneg])
    fun 𝔭 m => ⟨(good 𝔭 (out 𝔭 m)).1, (good 𝔭 (out 𝔭 m)).2.1, by rw [abs_sub_comm]; linarith [period 𝔭 m]⟩
  have move a : (fun t => ψ (t + L) * farCutoff n a ρ L t) = farCutoff n a (ψ * ρ) L := funext fun t => by simp only [farCutoff, Pi.mul_apply]; push_cast; ring
  simp only [move] at lim
  have short {𝔭} (m : 𝔭 ∈ s) a {r ρ} (k : IsBell r ρ) (l : r ≤ 2 * η) := isShort_crossed (N := N) (𝔭 := 𝔭) (α := α 𝔭) (j := j 𝔭) tame (lipschitz_far (n := n) (a := a) (L := L) k.lipschitz)
    fun t ne => abs_le.2 (by constructor <;> linarith [abs_le.1 (k.near (farCutoff_ne ne)), abs_le.1 (period 𝔭 m)])
  have lines a b 𝔭 (m : 𝔭 ∈ s) :=
    have x := isSpecial h.1 (by omega) (good 𝔭 (out 𝔭 m)).1
    have y : IsSpecial (special (pr 0) 𝔭) N (pr 1) := h.special_eq ▸ isSpecial h.2 (by omega) (good 𝔭 (out 𝔭 m)).1
    have gap := (core.exists_gap near on band eq (out 𝔭 m)).choose_spec
    res_lines h.1 on band ((x.isLocal (d := d) (short m a (bell.mul cut) (by linarith))).comp ((x.isLocal (central a).isShort).comp
      ((y.isLocal (short m b cut le_rfl)).comp (y.isLocal (central b).isShort) x.1.div) x.1.div) x.1.div) core.unit.1 core.unit.2 (part core.unit.1).1 (part core.unit.2).1
      core.point_eq gap.1 gap.2
  generalize e : ({1, .I} : Finset ℂ) = I at lim ⊢
  filter_upwards [I.eventually_all.2 fun a x => I.eventually_all.2 (lim a x), I.eventually_all.2 fun a _ => I.eventually_all.2 fun b _ => s.eventually_all.2 (lines a b),
    eventually_theories_of_rich (eventually_div core.div)] with T lim lines div A χ O x test value t' t inner outer K hK g mem
  have eff : T.Eff (K • R) := ⟨T.Div.smul_mem K div, smul_nonneg hK core.nonneg⟩
  replace lines a x b y 𝔭 m := lines a x b y 𝔭 m (test.mono fun _ _ => trivial)
  let ν a b 𝔭 := letI Z := special (pr 0) 𝔭
    T.res (leg (pr 0) 𝔭) (Fibres.test (pr 0) T (weight N φ (crossed 𝔭 (α 𝔭) (j 𝔭) (farCutoff n a (ψ * ρ) L))) Z <| Fibres.test (pr 0) T (weight N φ (a * ρ ·)) Z <|
      Fibres.test (pr 1) T (weight N φ (crossed 𝔭 (α 𝔭) (j 𝔭) (farCutoff n b ρ L))) Z <| Fibres.test (pr 1) T (weight N φ (b * ρ ·)) Z <|
        T.op (.X (point V υ) * .X (point V υ')) χ)
  rw [e]
  refine ⟨fun a b => ∑ 𝔭 ∈ s, ν a b 𝔭 (T.twist g (T.cone (K • R) O)), ?_,
    fun a x b y => lim a x b y test (inner b) (outer a b) _ ((thick_liesOn R).twist g ((liesOn_cone eff O).of_smul hK))⟩
  refine cone_of_res (t := fun M => ∑ a ∈ I, ∑ b ∈ I, ∑ 𝔭 ∈ s, ν a b 𝔭 M) eff (fun _ _ _ e p q r => ?_) (fun g mem => ?_) mem
  · simp only [← sum_add_distrib]
    exact sum_congr rfl fun a x => sum_congr rfl fun b y => sum_congr rfl fun 𝔭 m => (lines a x b y 𝔭 m).1 e (p.of_smul hK) (q.of_smul hK) (r.of_smul hK)
  rw [show (fun M => ∑ a ∈ I, ∑ b ∈ I, ∑ 𝔭 ∈ s, ν a b 𝔭 M) = ∑ a ∈ I, ∑ b ∈ I, ∑ 𝔭 ∈ s, ν a b 𝔭 from funext fun _ => by simp only [Finset.sum_apply]]
  simp only [map_sum, Finset.sum_apply]
  rw [sum_congr rfl fun a x => sum_congr rfl fun b y => sum_congr rfl fun 𝔭 m => (lines a x b y 𝔭 m).2 K hK _, ← sum_congr rfl fun 𝔭 m => value 𝔭 m g mem, sum_comm (s := s)]
  simp only [sum_comm (s := s), mul_sum]; rfl

variable {𝕃 : GaussianFoundations.Lin} [GaussianFoundations.World 𝕃] [Grand.Arith 𝕃] {𝓖 : Grand.Setting 𝕃 n} {𝓗 : Grand.Setting 𝕃 (Graph.base n)} {F : Total.Surface 𝕃 n} (X : Total 𝓖 𝓗 F)
  {β : Type} {b : X.P → β} {m : ℕ} (S : Square b m)

theorem exists_moment (det : ∀ {p q}, b p = b q → (X.place p).1.det = (X.place q).1.det) {U} (ind : S.Independent U) (base : ∀ φ, (fun p => (X.place p).1.det.val φ) ∈ U)
    {x} (ne : φ x ≠ 0) (pos : RamanujanBound.Change.detPos x = 0) :
    ∃ Φ μ : ℝ → ℝ, ∃ c > 0, Continuous Φ ∧ HasCompactSupport Φ ∧ ∫ t, Φ t = 1 ∧ Tendsto (fun L => μ L - meanAt (fun 𝔭 => (∑ i, α 𝔭 i).re ^ 2) Φ L) atTop (𝓝 0) ∧
      ∀ {Q : Type} [Divisors Q] {σ : Q → Twin b} {d} [NeZero d] {L V B R υ υ'} {ζ ξ : Fin 2 → _}, letI pr i q := (X.place (π i (σ q))).1
        Exact.Pulls σ → (∀ i, IsFamily (pr i)) → 1 < L → Avoids bad (3 * η) L → IsStrip (pr 0) bad ψ 0 V → IsStrip (pr 0) bad ψ (-L) B →
        IsCore (pr 0) V R υ υ' → (∀ i, AreClasses N φ (pr i) ρ 0 V (ζ i) ∧ AreClasses N φ (pr i) ρ L B (ξ i)) →
          ∀ᶠ T in theories Q d, ∀ ⦃A χ O κ⦄, T.IsTest (fun _ => True) A χ → HasVolume σ S υ υ' χ O κ →
            IsTop (2 * frank n - 1 + m + 1 + 2) χ O →
            HasMoment T ζ ξ (point V υ) (point V υ') (B ⊔ 0) R χ O (κ * c * Real.exp L * μ L) := by
  have hη := bell.radius
  obtain ⟨W, band, eq, low⟩ := bell.exists_whole (pr := (X.place · |>.1)) (by linarith) ⟨X.places.chains, X.places.dets, X.good⟩
  have pull {Q : Type} [Divisors Q] {σ : Q → X.P} (k : Exact.Pulls σ) : OnBand (fun q => (X.place (σ q)).1) η (W ∘ σ) :=
    ⟨k.div band.1, fun _ => band.2 _, band.3, band.4.imp fun _ => .imp_right fun k q => k (σ q)⟩
  obtain ⟨Ψ, cont, ⟨nonneg, zero⟩, big, value⟩ := Volume.exists_true_profile X S det ind base tame ne (neg_eq_zero.2 pos) (pull fun _ c => Twin.convex c 0)
    ⟨_, half_pos bell.pos, low.mono fun _ l y z _ => l _ z⟩ cut.bump (bell.mul cut).bump cut.bump fun t z => by linarith [cut.near z]
  let Θ t := (Real.exp ((frank n - 1) / 2 * t) / frank n) ^ 2 * Ψ t
  have near s (ne : Θ s ≠ 0) : |s| ≤ 3 * η := by
    obtain ⟨t, z⟩ := Function.ne_iff.1 (mt (zero s) (right_ne_zero_of_mul ne))
    rw [abs_le]; constructor <;> linarith [abs_le.1 (cut.near (left_ne_zero_of_mul z)), abs_le.1 ((bell.mul cut).near (t := t - s) (right_ne_zero_of_mul z))]
  have compact : HasCompactSupport fun t => Real.exp t * Θ t :=
    .of_support_subset_isCompact (isCompact_closedBall 0 _) fun _ ne => mem_closedBall_zero_iff.2 (near _ (right_ne_zero_of_mul ne))
  have total : 0 < ∫ t, Real.exp t * Θ t := Continuous.integral_pos_of_hasCompactSupport_nonneg_nonzero (x := 0) (by fun_prop) compact
    (fun t => have : 0 ≤ Ψ t := nonneg t; show 0 ≤ Real.exp t * Θ t by positivity) (by positivity)
  choose! s j window using fun L (l : 3 * η < L) => exists_window n l
  have power {𝔭} (o : 𝔭 ∉ bad) (j : ℕ) : (∑ i, α 𝔭 i ^ j).re ^ 2 ≤ frank n ^ 2 := sq_le_sq.2 ((Complex.abs_re_le_norm _).trans ((norm_sum_le ..).trans (by simp [(good 𝔭 o).2.2])))
  obtain ⟨C, hC, le⟩ := (bddAbove_iff_exists_ge (frank n ^ 2 : ℝ)).1 <| IsBoundedUnder.bddAbove_range_of_cofinite (f := fun 𝔭 => (∑ i, α 𝔭 i ^ 1).re ^ 2)
    ⟨_, eventually_map.2 (bad.eventually_cofinite_notMem.mono fun 𝔭 o => power o 1)⟩
  have C0 := (sq_nonneg _).trans hC
  have lim := (tendsto_nodes (Ψ := Θ) (b := fun 𝔭 j => min ((∑ i, α 𝔭 i ^ j).re ^ 2) C) (by fun_prop) near (by linarith) C0
    (fun _ _ => (abs_of_nonneg (by positivity)).trans_le (min_le_right ..)) window).div_const (∫ t, Real.exp t * Θ t)
  simp only [zero_div, sub_div, fun 𝔭 => min_eq_left (le _ ⟨𝔭, rfl⟩)] at lim
  refine ⟨fun t => Real.exp t * Θ t / ∫ t, Real.exp t * Θ t,
    fun L => (∑ 𝔭 ∈ s L, Real.exp (-L) * step 𝔭 * (min ((∑ i, α 𝔭 i ^ j L 𝔭).re ^ 2) C * Θ (j L 𝔭 * step 𝔭 - L))) / ∫ t, Real.exp t * Θ t,
    _, total, by fun_prop, compact.mul_right, (MeasureTheory.integral_div ..).trans (div_self total.ne'),
    lim.congr fun L => congrArg₂ (· - ·) rfl (by simp only [meanAt, pow_one, ← tsum_div_const, mul_div_assoc]), ?_⟩
  intro Q _ σ d _ L V B R υ υ' ζ ξ pulls fam long avoids strip far core classes
  obtain ⟨period, all⟩ := window L (by linarith)
  have out 𝔭 (m : 𝔭 ∈ s L) : 𝔭 ∉ bad := fun k => (avoids 𝔭 k _).not_ge (abs_sub_comm L _ ▸ period 𝔭 m)
  have close {𝔭} (m : 𝔭 ∈ s L) {r ρ} (k : IsBell r ρ) (l : r ≤ 2 * η) t (ne : ρ (t - (j L 𝔭 * step 𝔭 - L)) ≠ 0) : |t| ≤ 1 / 4 :=
    abs_le.2 (by constructor <;> linarith [abs_le.1 (k.near ne), abs_le.1 (period 𝔭 m)])
  have pt {υ} (x : υ ∈ units Q) := eventually_theories_of_rich (d := d) (eventually_div (sup_div (Space.mem_div (unit_convex x)) (zero_mem _)))
  filter_upwards [hasMoment_sum three tame cusp good bell cut small (pr := fun i q => (X.place (π i (σ q))).1) ⟨fam 0, fam 1, fun _ => det (Twin.base ..)⟩ strip far core classes long
      (pull (σ := (π 0 <| σ ·)) fun _ c => pulls (Twin.convex c 0)) (fun _ => eq _) out period all, pt core.unit.1, pt core.unit.2,
    (s L).eventually_all.2 fun 𝔭 m => value pulls fam (good 𝔭 (out 𝔭 m)).1
      ((∑ i, α 𝔭 i ^ j L 𝔭) * (Real.exp ((frank n - 1) / 2 * (j L 𝔭 * step 𝔭 - L)) / frank n : ℝ)) _ (close m (bell.mul cut) (by linarith)) (close m cut le_rfl)]
    with T sum u u' value A χ O κ test vol dim
  refine (congrArg _ ?_).mp (sum test fun 𝔭 m g mem => by
    simp only [crossed_far (by omega : 1 ≤ frank n)]
    exact value 𝔭 m (thick_top.exists_op test _).choose_spec (vol.counts dim test u u' mem))
  rw [sum_div, mul_sum]
  refine sum_congr rfl fun 𝔭 m => ?_
  rw [min_eq_left ((power (out 𝔭 m) _).trans hC), Complex.re_mul_ofReal, Real.exp_neg]
  generalize (∫ t, Real.exp t * Θ t) = c at total
  simp only [Θ, step]; field_simp

end FormsAsCovers.Summit.Near
