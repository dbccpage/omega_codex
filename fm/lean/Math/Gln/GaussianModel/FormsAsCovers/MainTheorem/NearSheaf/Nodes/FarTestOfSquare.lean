import Gln.GaussianModel.FormsAsCovers.MainTheorem.NearSheaf.Nodes.Cycles
import Gln.GaussianModel.FormsAsCovers.MainTheorem.NearSheaf.Nodes.FarBandNodes
import Gln.GaussianModel.FormsAsCovers.MainTheorem.NearSheaf.Nodes.CrossingFormula

namespace FormsAsCovers.Summit.Near

open FormsAsCovers.Tests FormsAsCovers.Tests.Global FormsAsCovers.Tests.Sheaves FormsAsCovers.Tests.Space NumberField Fibres Filter Topology
open Grand (HasField Fld frank)
open Grand.Limit (Divisors IsConvex)
open FormsAsCovers.Graph (Pair graph step IsGauss)
open FormsAsCovers.Near.Copy (whole)
open FormsAsCovers.Infinity.True (IsFamily)
open FormsAsCovers.Infinity.True.Finite (on)
open GaussianFoundations.Ideles (Place)
open MvPolynomial (X)
open Exact (Class)
open FormsAsCovers.Tests.Cusp (weight IsTame)
open RamanujanBound.Statement

variable {P : Type} [Divisors P] {d m : ℕ} [NeZero d] {Z V W D : P → ℝ} {Φ Ψ Ξ : Operator P} {ζ : Class P}

variable (D ζ) in
structure IsLimit (T : Sheaves P) (χ t : T.Ob → ℝ) : Prop where
  additive : T.Additive (fun _ => True) t
  eq {M c} : Tendsto (fun j => T.op (ζ.poly D j) χ M) atTop (𝓝 c) → t M = c

omit [Divisors P] in
theorem isTest_congr {T : Sheaves P} {Q a t s} (h : T.IsTest Q a t) (e : ∀ M, Q M → s M = t M) : T.IsTest Q a s :=
  ⟨fun _ _ _ x a b c => by rw [e _ a, e _ b, e _ c]; exact h.1 x a b c, h.2, fun m => e _ m ▸ h.le m⟩

theorem Computes.limit (h : Computes d W Z ζ Φ) (valid : ζ.IsValid m) (a : IsLocal Z d Φ) (b : IsLocal Z d Ψ) (z : Z ∈ (whole P).Div) (div : D ∈ (whole P).Div) (pos : 0 ≤ D)
    (le : D ≤ W ⊔ 0) : ∀ᶠ T in theories P d, ∀ ⦃a χ s t⦄, T.IsTest (T.LiesOn Z) a χ → (∀ M, T.LiesOn Z M → s M = Ψ T χ M) → IsLimit D ζ T s t →
      ∀ M, T.LiesOn Z M → t M = Φ T (Ψ T (T.op (X D) χ)) M := by
  filter_upwards [h div pos le, eventually_theories_of_rich (degree_eq valid div pos), eventually_theories_of_rich (eventually_div div), a.bound, b.bound, a.congr z, (a.comp b z).act]
    with T lim eq div ⟨_, x⟩ ⟨_, y⟩ same act _ χ s t test e k M m
  have q := thick_liesOn (T := T) Z
  have ts := isTest_congr (y test) e
  rw [k.eq ((lim ts M (.inl m)).congr (eq q ts.1 m)), q.res_eq_op ⟨div, pos⟩ (x ts).1 m, q.op_congr (fun M m => same ts (y test) (fun M m _ => e M m) M m m) _ m]
  exact (act test _ M m).symm

variable {n N : ℕ} [HasField n] [IsPrincipalIdealRing (𝓞 (Fld n))] [NeZero n] [NeZero N] [IsGauss (Fld n)] {pr pr' : P → Pair n} {𝔭 : Place (Fld n)}
  {s : Finset (Place (Fld n))} {φ : RamanujanBound.Cusp.GA (frank n) (Fld n) → ℂ} {ρ ρ' : ℝ → ℂ} {f f' : Lattices n N → ℝ} {η L : ℝ}

theorem exists_glues (h : IsFamily pr) (s) : ∀ᶠ T in (whole P).rich, ∀ t : _ → _, (∀ 𝔭 ∈ s, T.Additive (T.LiesOn (special pr 𝔭)) (t 𝔭)) → ∃ u, Glues pr T s t u := by
  filter_upwards [eventually_glue (F := fun 𝔭 : s => special pr 𝔭) .univ (fun _ => (isNode_special h _).div) fun _ => special_nonneg] with T glue t a
  refine (glue (t ·) (fun 𝔭 => a 𝔭 𝔭.2) fun 𝔭 𝔮 M m => ?_).imp fun u k => ⟨s.sum_coe_sort (special pr) ▸ k.1, fun m => k.2 ⟨_, m⟩ (Finset.mem_univ _) _⟩
  by_cases e : 𝔭.1 = 𝔮
  · rw [e]
  have z := m.mass_eq fun p => not_lt.1 fun q => e (leg_unique (lt_min_iff.1 (lt_min_iff.1 q).1).1 (lt_min_iff.1 (lt_min_iff.1 q).2).1)
  exact ((a _ 𝔭.2).zero ((thick_liesOn _).zero z) z).trans ((a _ 𝔮.2).zero ((thick_liesOn _).zero z) z).symm

variable (pr pr') in
structure IsSquare : Prop where
  fst : IsFamily pr
  snd : IsFamily pr'
  det (p) : (pr' p).det = (pr p).det

def IsCentral (f : Lattices n N → ℝ) : Prop := Cusp.IsWeight f ∧ ∀ z, f z ≠ 0 → |spot z| ≤ 1 / 5

set_option linter.unusedSectionVars false

theorem IsCentral.isShort (h : IsCentral f) : IsShort f 0 := ⟨h.1, fun z => by rw [sub_zero]; linarith [h.2 _ z]⟩

namespace IsSquare

variable (h : IsSquare pr pr')
include h

theorem leg_eq : leg pr' = leg pr := by unfold leg; simp only [h.det]

theorem special_eq : special pr' = special pr := by unfold special leg leg'; simp only [h.det]

theorem sharp_eq : sharp pr = sharp pr' := Set.ext fun p => by
  change (pr p).chain.z = 0 ↔ (pr' p).chain.z = 0
  rw [← Graph.z_eq_of_fieldAnomaly (pr p).first, ← Graph.z_eq_of_fieldAnomaly (pr' p).first, h.det]

theorem onBand (band : OnBand pr η V) : OnBand pr' η V := ⟨band.1, band.2, band.3, by simpa only [h.det, h.sharp_eq] using band.4⟩

theorem crossing {α j} (rank : 2 ≤ frank n) (good : ↑N ∉ 𝔭.asIdeal) (tame : IsTame N φ) (cusp : IsCuspForm φ) (satake : HasSatake 𝔭 φ α) (pos : j ≠ 0)
    (lip : LocallyLipschitz ρ) (lip' : LocallyLipschitz ρ') (supp : ∀ t, ρ t ≠ 0 → |t + (j : ℕ) * step 𝔭| ≤ 1 / 5) (supp' : ∀ t, ρ' t ≠ 0 → |t + j * step 𝔭| ≤ 1 / 5)
    (w : IsCentral f) (w' : IsCentral f') (band : OnBand pr η V) : letI Z := special pr 𝔭
    ∀ᶠ T in theories P d, ∀ ⦃a χ⦄, T.IsTest (T.LiesOn Z) a χ → ∀ ⦃M⦄, T.LiesOn V M →
      T.res (leg pr 𝔭) (test pr T (weight N φ ρ) Z <| test pr' T (weight N φ ρ') Z <| test pr T f Z <| test pr' T f' Z χ) M = T.res (leg pr 𝔭)
        (test pr T (weight N φ (crossed 𝔭 α j ρ)) Z <| test pr T f Z <| test pr' T (weight N φ (crossed 𝔭 α j ρ')) Z <| test pr' T f' Z χ) M := by
  have sp := isSpecial h.1 rank good
  have sp' := h.special_eq ▸ isSpecial h.2 rank good
  have z := sp.1.div
  have g := isShort_weight (σ := -(j * step 𝔭)) tame lip (by simpa using supp)
  have g' := isShort_weight (σ := -(j * step 𝔭)) tame lip' (by simpa using supp')
  have v' := isShort_crossed (α := α) tame lip' supp'
  have second := Near.crossing (d := d) h.2 rank good tame cusp satake pos lip' supp' w'.1 w'.2 (h.onBand band)
  rw [h.special_eq, h.leg_eq] at second
  have A := sp.isLocal (d := d) g; have F := sp.isLocal (d := d) w.isShort; have F' := sp'.isLocal (d := d) w'.isShort
  have swap {Φ} (k : IsLocal (special pr 𝔭) d Φ) : ∀ᶠ T in theories P d, ∀ ⦃a χ⦄, T.IsTest (T.LiesOn (special pr 𝔭)) a χ → ∀ M, T.LiesOn (special pr 𝔭) M →
      test pr T (weight N φ ρ) (special pr 𝔭) (test pr T f (special pr 𝔭) (Φ T χ)) M = Φ T (test pr T (weight N φ ρ) (special pr 𝔭) (test pr T f (special pr 𝔭) χ)) M := by
    filter_upwards [A.congr z, sp.comm w.isShort k, sp.comm g k, k.bound, F.bound] with T same x y ⟨_, a⟩ ⟨_, b⟩ _ χ t M m
      using (same (b (a t)) (a (b t)) (fun M m _ => x t M m) M m m).trans (y (b t) M m)
  have ins := isInside_leg h.1 𝔭
  filter_upwards [Near.crossing h.1 rank good tame cusp satake pos lip supp w.1 w.2 band, second, swap ((sp'.isLocal g').comp F' z), swap ((sp'.isLocal v').comp F' z),
    eventually_theories_of_rich (eventually_res band.div ins.1 ins.2 (band.below 𝔭)), A.congr z, sp'.comm g' F, A.bound, F.bound, F'.bound, (sp'.isLocal g').bound, (sp'.isLocal v').bound]
    with T first second x y ⟨_, _, res⟩ same comm ⟨_, a⟩ ⟨_, b⟩ ⟨_, b'⟩ ⟨_, c⟩ ⟨_, e⟩ _ χ t M m
  rw [← first (e (b' t)) m, res (fun N k _ => y t N k) m, ← second (a (b t)) m]
  exact res (fun N k _ => (same (c (b (b' t))) (b (c (b' t))) (fun N k _ => comm (b' t) N k) N k k).trans (x t N k)) m

open scoped ContDiff in
theorem tendsto {α : _ → Fin (frank n) → ℂ} {j : Place (Fld n) → ℕ} {ψ : ℝ → ℝ} {U U' V₀}
    {ζ' ξ ξ' : Class P} (three : 3 ≤ frank n) (tame : IsTame N φ) (cusp : IsCuspForm φ) (band : OnBand pr η V) (w : IsCentral f) (w' : IsCentral f')
    (near : Fibres.Extends pr V₀ ζ f 0) (near' : Fibres.Extends pr' V₀ ζ' f' 0) (part : ∀ u ∈ [U, U'], u ∈ (whole P).Div ∧ 0 ≤ u ∧ u ≤ V₀ ⊔ 0)
    (far : Fibres.Extends pr W ξ (weight N φ ρ) (-L)) (far' : Fibres.Extends pr' W ξ' (weight N φ ρ') (-L)) (le : D ≤ W ⊔ 0) (long : 1 < L)
    (lip : LocallyLipschitz ρ) (lip₂ : LocallyLipschitz ρ') (supp : ∀ t, ρ t ≠ 0 → |t + L| ≤ 1 / 10) (supp₂ : ∀ t, ρ' t ≠ 0 → |t + L| ≤ 1 / 10)
    (smooth : ContDiff ℝ ∞ ψ) (narrow : ∀ t, ψ t ≠ 0 → |t + L| ≤ 1 / 4)
    (meet : ∀ᶠ c in atTop, Meet V D c pr s) (eq : ∀ 𝔭 ∈ s, ∀ p, 0 < special pr 𝔭 p → D p = Graph.band (pr p).det ψ)
    (good : ∀ 𝔭 ∈ s, ↑N ∉ 𝔭.asIdeal ∧ HasSatake 𝔭 φ (α 𝔭) ∧ |L - j 𝔭 * step 𝔭| ≤ 1 / 10) :
    ∀ᶠ T in theories P d, ∀ ⦃a χ t t'⦄, T.IsTest (fun _ => True) a χ → IsLimit U' ζ' T χ t' → IsLimit U ζ T t' t → ∀ M, T.LiesOn V M →
      Tendsto (fun i => T.op ((ξ * ξ').poly D i) t M) atTop (𝓝 <| ∑ 𝔭 ∈ s, letI Z := special pr 𝔭
        T.res (leg pr 𝔭) (test pr T (weight N φ (crossed 𝔭 (α 𝔭) (j 𝔭) fun t => ψ t * ρ t)) Z <| test pr T f Z <|
          test pr' T (weight N φ (crossed 𝔭 (α 𝔭) (j 𝔭) ρ')) Z <| test pr' T f' Z <| T.op (X U * X U') χ) M) := by
  have rank : 2 ≤ frank n := by omega
  have sp (𝔭 m) := isSpecial h.1 rank (good 𝔭 m).1
  have sp' (𝔭 m) := h.special_eq ▸ isSpecial h.2 rank (good 𝔭 m).1
  have lip' : LocallyLipschitz fun t => (ψ t : ℂ) * ρ t := (contDiff_mul (𝕜 := ℝ) (𝔸 := ℂ)).locallyLipschitz.comp
    ((Complex.isometry_ofReal.lipschitzWith.locallyLipschitz.comp (smooth.of_le (by simp)).locallyLipschitz).prodMk lip)
  have wide (t) (z : ρ t ≠ 0) : |t - -L| ≤ 1 / 5 := by rw [sub_neg_eq_add]; linarith [supp t z]
  have g := isShort_weight tame lip wide
  have g₂ := isShort_weight (σ := -L) tame lip₂ fun t z => by rw [sub_neg_eq_add]; linarith [supp₂ t z]
  have g' := isShort_weight tame lip' fun t z => wide t (right_ne_zero_of_mul z)
  have move : ψ ∘ spot * weight N φ ρ = weight (n := n) N φ fun t => ψ t * ρ t := funext fun z => by
    simp only [Pi.mul_apply, weight, mul_assoc, Complex.re_ofReal_mul, Function.comp_apply]
  have sum := res_band_eq_sum_fibres (d := d) three band meet (good · · |>.1) g (move ▸ g') (neg_lt_neg long) smooth (by simpa using narrow) eq
  obtain ⟨c, meet⟩ := meet.exists
  obtain ⟨𝔮⟩ : Nonempty (Place (Fld n)) := inferInstance
  have valid {pr : P → Pair n} {W ζ F σ} (k : IsFamily pr) (e : Fibres.Extends (N := N) pr W ζ F σ) := (e.exists_sum (isNode_special k 𝔮)).1
  obtain ⟨⟨u, u₀, u₁⟩, v, v₀, v₁⟩ := And.intro (part U (by simp)) (part U' (by simp))
  have F (𝔭 m) := ((sp 𝔭 m).isLocal (d := d) w.isShort).comp ((sp' 𝔭 m).isLocal w'.isShort) (meet.special_div 𝔭)
  have close (𝔭) (m : 𝔭 ∈ s) (t) (z : ρ t ≠ 0) : |t + j 𝔭 * step 𝔭| ≤ 1 / 5 := by rw [abs_le]; constructor <;> linarith [abs_le.1 (supp t z), abs_le.1 (good 𝔭 m).2.2]
  filter_upwards [sum, eventually_theories_of_rich (exists_glues h.1 s), eventually_theories_of_rich (degree_eq ((valid h.1 far).mul (valid h.2 far')) meet.div meet.nonneg),
    meet.tendsto ((valid h.1 far).mul (valid h.2 far')) (fun 𝔭 m => computes_mul three far (sp 𝔭 m) g far' (sp' 𝔭 m) g₂ h.sharp_eq) le,
    s.eventually_all.2 fun 𝔭 m => (computes three near' (sp' 𝔭 m) w'.isShort).limit (valid h.2 near') ((sp' 𝔭 m).isLocal w'.isShort) isLocal_id (meet.special_div 𝔭) v v₀ v₁,
    s.eventually_all.2 fun 𝔭 m => (computes three near (sp 𝔭 m) w.isShort).limit (valid h.1 near) ((sp 𝔭 m).isLocal w.isShort) ((sp' 𝔭 m).isLocal w'.isShort)
      (meet.special_div 𝔭) u u₀ u₁,
    s.eventually_all.2 fun 𝔭 m => h.crossing rank (good 𝔭 m).1 tame cusp (good 𝔭 m).2.1 (fun z => by have := (good 𝔭 m).2.2; simp [z, abs_le] at this; linarith) lip' lip₂
      (fun t z => close 𝔭 m t (right_ne_zero_of_mul z)) (fun t z => by rw [abs_le]; constructor <;> linarith [abs_le.1 (supp₂ t z), abs_le.1 (good 𝔭 m).2.2]) w w' band,
    s.eventually_all.2 fun 𝔭 m => (((sp 𝔭 m).isLocal g').comp ((sp' 𝔭 m).isLocal g₂) (meet.special_div 𝔭)).congr (meet.special_div 𝔭),
    s.eventually_all.2 fun 𝔭 _ => eventually_theories_of_rich (eventually_res band.div (isInside_leg h.1 𝔭).1 leg_nonneg (band.below 𝔭)),
    s.eventually_all.2 fun 𝔭 m => (F 𝔭 m).bound, s.eventually_all.2 fun 𝔭 m => ((sp' 𝔭 m).isLocal g₂).bound, s.eventually_all.2 fun 𝔭 m => ((sp 𝔭 m).isLocal g).bound]
    with T sum glue degree lim inner outer cross same res x y z a χ t t' all k' k M on
  have test (𝔭) := all.mono (Q' := T.LiesOn (special pr 𝔭)) (by simp)
  have both (𝔭) := ((thick_liesOn _).exists_op (test 𝔭) (X U * X U')).choose_spec
  replace outer (𝔭 m) := outer 𝔭 m ((thick_liesOn _).exists_op (test 𝔭) _).choose_spec (inner 𝔭 m (test 𝔭) (fun _ _ => rfl) k') k
  simp only [← op_mul] at outer
  replace x (𝔭 m) := (x 𝔭 m).choose_spec (both 𝔭)
  have tt (𝔭 m) := isTest_congr (x 𝔭 m) (outer 𝔭 m)
  replace y (𝔭 m) := (y 𝔭 m).choose_spec (tt 𝔭 m)
  obtain ⟨u, glues⟩ := glue _ fun 𝔭 m => ((z 𝔭 m).choose_spec (y 𝔭 m)).1
  convert (lim (k.1.mono (by simp)) (fun 𝔭 m => ⟨_, tt 𝔭 m⟩) glues M on).congr (degree thick_top k.1 trivial) using 2
  rw [sum (fun 𝔭 m => ⟨_, y 𝔭 m⟩) glues M on, move]
  exact Finset.sum_congr rfl fun 𝔭 m => (((res 𝔭 m).2.2 (fun N k _ => same 𝔭 m (tt 𝔭 m) (x 𝔭 m) (fun N k _ => outer 𝔭 m N k) N k k) on).trans (cross 𝔭 m (both 𝔭) on)).symm

end IsSquare

end FormsAsCovers.Summit.Near
