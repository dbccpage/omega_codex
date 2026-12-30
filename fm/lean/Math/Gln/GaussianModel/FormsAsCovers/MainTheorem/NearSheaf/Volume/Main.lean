import Gln.GaussianModel.FormsAsCovers.MainTheorem.NearSheaf.Volume.PositiveMass

noncomputable section
namespace FormsAsCovers.Summit.Near.Volume
open Filter Topology FormsAsCovers.Tests FormsAsCovers.Tests.Global FormsAsCovers.Tests.Space NumberField Fibres
open Grand (HasField Fld frank)
open Grand.Limit (Divisors)
open FormsAsCovers.Graph (Pair graph step IsGauss IsDivisor deg)
open FormsAsCovers.Graph.Covered (CoverPlaces pair)
open FormsAsCovers.Infinity.True (IsFamily FiniteCharts)
open FormsAsCovers.Infinity.True.Finite (on)
open FormsAsCovers.Tests.Cusp (weight IsTame)
open FormsAsCovers.Near.Cross (square isWeight_turn)
open GaussianFoundations.Ideles (Place)
open MvPolynomial (X)
open Twin (π)

theorem HasSums.sum {ι : Type} (s : Finset ι) {a : ι → ℕ → ℕ → ℝ} {x : ι → ℝ} (h : ∀ i ∈ s, HasSums (a i) (x i)) : HasSums (fun l l' => ∑ i ∈ s, a i l l') (∑ i ∈ s, x i) := by
  choose! f a b using h
  exact ⟨_, hasSum_sum a, fun l => hasSum_sum (b · · l)⟩

theorem HasSums.eq {a : ℕ × ℕ → ℝ} {c x : ℝ} (pos : 0 ≤ a) (h : HasSums (fun l l' => c * a (l, l')) x) : x = c * ∑' l, a l ∧ (c ≠ 0 → Summable a) := by
  obtain ⟨s, h, k⟩ := h
  obtain rfl : (fun l => c * ∑' l', a (l, l')) = s := funext fun l => tsum_mul_left.symm.trans (k l).tsum_eq
  have sum (ne : c ≠ 0) : Summable a := (summable_prod_of_nonneg pos).2 ⟨fun l => (summable_mul_left_iff ne).1 (k l).summable, (summable_mul_left_iff ne).1 h.summable⟩
  rw [← h.tsum_eq, tsum_mul_left]
  exact ⟨mul_eq_mul_left_iff.2 (or_iff_not_imp_right.2 fun ne => (sum ne).tsum_prod.symm), sum⟩

structure IsBump (r : ℝ → ℝ) (t : ℝ) : Prop where
  lipschitz : ∃ L, LipschitzWith L r
  compact : HasCompactSupport r
  nonneg : 0 ≤ r
  pos : 0 < r t

theorem IsBump.shift {r t} (h : IsBump r t) (s : ℝ) : LocallyLipschitz (r <| · - s) :=
  h.1.choose_spec.locallyLipschitz.comp (LocallyLipschitz.id.sub (.const s))

variable {n N m d : ℕ} [HasField n] [IsPrincipalIdealRing (𝓞 (Fld n))] [NeZero n] [NeZero N] [NeZero d] {P Q β : Type} [CoverPlaces n P] [Divisors Q] {b : P → β}
  {ρ : Q → Twin b} {𝔭 : Place (Fld n)} {f g f' g' : Lattices n N → ℝ} {φ : RamanujanBound.Cusp.GA (frank n) (Fld n) → ℂ} {r u v : ℝ → ℝ} {η c : ℝ} {W : Twin b → ℝ} (S : Square b m)

def Acts {P : Type} [Divisors P] (ρ : Q → P) (T : Sheaves Q) (u : P → ℝ) : Prop :=
  ∃ A, Grand.Limit.IsConvex A ∧ Grand.Limit.IsConvex (A + u) ∧ A ∘ ρ ∈ T.Div ∧ u ∘ ρ ∈ T.Div

def Counts {P e} [Graph.Meets e P] {b : P → β} (ρ : Q → Twin b) (S : Square b m) {T : Sheaves Q} (χ : T.Ob → ℝ) (O : T.Ob) (κ : ℝ) : Prop :=
  ∀ U : Fin (e + m + 1) → Twin b → ℝ, (∀ i, IsDivisor (U i) ∧ Acts ρ T (U i)) → T.op (∏ i, X (U i ∘ ρ)) χ O = κ * deg (∏ i, S.cl (U i))

def number (pr pr' : Q → Pair n) (T : Sheaves Q) (𝔭 : Place (Fld n)) (W : Q → ℝ) (f g f' g' : Lattices n N → ℝ) (χ : T.Ob → ℝ) (O : T.Ob) : ℝ :=
  letI Z := special pr 𝔭
  T.res (leg pr 𝔭) (T.res W (test pr T g Z (test pr T f Z (test pr' T g' Z (test pr' T f' Z χ))))) O

variable [IsGauss (Fld n)]

section
variable (self : Above fun x : Twin b => x) (h : Above ρ) (K : FiniteCharts N (pair (P := P))) (𝔮 : Place (Fld n)) (good : ↑N ∉ 𝔭.asIdeal)
  (band : OnBand (fun x : Twin b => pair (π 0 x)) η W) (c0 : 0 ≤ c)
  (le : ∀ x ∈ sharp fun x : Twin b => pair (π 0 x), ∀ s, |s| ≤ 1 / 4 → 0 < graph (pair (π 0 x)).det s → W x ≤ c * graph (pair (π 0 x)).det s)

variable (W c) in
abbrev mass (l : ℕ × ℕ) := ((isLeg (self.family 0) 𝔮).numbers S.toClosure).mass (self.grid K 0) (self.grid K 1) (on _ W) c l.1 l.2

include h good band c0 le

theorem hasSums (wf : IsShort f 0) (wg : IsShort g 0) (wf' : IsShort f' 0) (wg' : IsShort g' 0) :
    ∀ᶠ T in theories Q d, ∀ ⦃a χ O κ⦄, T.IsTest (fun _ => True) a χ → Counts ρ S χ O κ →
      HasSums (fun l l' => κ * step 𝔭 * (ratio (frank n) ^ 2 / step 𝔮) * mass c W S self K 𝔮 (l, l') (f * g) (f' * g'))
        (number (fun q => pair (π 0 (ρ q))) (fun q => pair (π 1 (ρ q))) T 𝔭 (W ∘ ρ) f g f' g' χ O) := by
  let G := self.grid K
  have dv (l l') := (Numbers.mass_div (G 0) (G 1) l l' (on_div band.div) (fun x => band.nonneg x.1) c0 (mul_mem ((G 0).rapid wf).1 ((G 0).rapid wg).1)
    (mul_mem ((G 1).rapid wf').1 ((G 1).rapid wg').1)).1
  let V (l l') := extend _ ((G 0).value l (f * g) * ((G 1).value l' (f' * g') * (on _ W ⊓ c • ((G 0).patch l).e ⊓ c • ((G 1).patch l').e)))
  let E (l l') := extend _ (((G 0).patch l).e ⊓ ((G 1).patch l').e)
  have div {u} (a : IsDivisor u) := div_comp h.pulls (mem_whole.2 a)
  have rich {u} (a : IsDivisor u) : ∀ᶠ T in theories Q d, Acts ρ T u :=
    have ⟨A, x, y⟩ := mem_span_cone.1 (mem_whole.2 a)
    eventually_theories_of_rich (((eventually_div (div_comp h.pulls (Space.mem_div x))).and (eventually_div (div a))).mono fun _ k => ⟨A, x, y, k⟩)
  have dz := (isLeg (self.family 0) 𝔭).convex.isDivisor
  have legs (𝔭) : S.cl (leg (fun x => pair (π 0 x)) 𝔭) = (step 𝔭 / Grand.fdeg n) • S.cl (Graph.Covered.pole ∘ π 0) := by
    rw [← sub_eq_zero, ← map_smul, ← map_sub, ← S.cl_unit (Twin.unit (Graph.Covered.unit_leg 𝔭) 0)]
    congr 1; ext x; exact congrArg (· * _ - _) ((pair (π 0 x)).zFin_det 𝔭)
  filter_upwards [(h.grid K 0).hasSums (h.grid K 1) (W := W ∘ ρ) good wf wg ⟨div_comp h.pulls band.1, fun _ => band.2 _, band.3, band.4.imp fun _ => .imp_right fun k q => k (ρ q)⟩ c0
      (fun q => le (ρ q) q.2) wf' wg' (fun q => h.det (Twin.base ..)) (V := (V · · ∘ ρ)) (E := (E · · ∘ ρ)) (fun _ _ => div (extend_div _)) (fun _ _ => div (extend_div _))
      (fun l l' => funext fun q => congrFun (on_extend (inf_div ((G 0).patch l).isLabel.div ((G 1).patch l').isLabel.div)) ⟨ρ q, q.2⟩)
      fun l l' => funext fun q => congrFun (on_extend (dv l l')) ⟨ρ q, q.2⟩, rich dz,
    eventually_countable_forall.2 fun l : ℕ × ℕ => (rich (u := V l.1 l.2) (extend_div _)).and (rich (u := E l.1 l.2) (extend_div _))] with T sum z mem a χ O κ t counts
  refine (congrArg (HasSums · _) (funext₂ fun l l' => ?_)).mpr (sum t O)
  have k {j} (e : j = 2 * frank n - 1 + m + 1) (U : Fin j → Twin b → ℝ) :
    (∀ i, IsDivisor (U i) ∧ Acts ρ T (U i)) → T.op (∏ i, X (U i ∘ ρ)) χ O = κ * deg (∏ i, S.cl (U i)) := by subst e; exact counts U
  replace k := k (j := 4 * (frank n - 1) + 1 + 1) (by have := S.dim; omega) (Fin.cons (leg (fun x => pair (π 0 x)) 𝔭) (Fin.cons (V l l') fun _ => E l l'))
    (Fin.cases ⟨dz, z⟩ (Fin.cases ⟨extend_div _, (mem (l, l')).1⟩ fun _ => ⟨extend_div _, (mem (l, l')).2⟩))
  simp only [Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ, Fin.prod_const] at k
  refine .trans ?_ (congrArg (_ * ·) k.symm)
  change _ * deg (S.cl _ * (S.cl (V l l') * S.cl (E l l') ^ _)) = _
  have := Graph.GraphBandOrders.step_pos (v := 𝔮)
  simp only [legs, smul_mul_assoc, map_smul, smul_eq_mul]; field_simp

theorem sum_number (tame : IsTame N φ) (all : ∀ w ∈ [r, u, v], LocallyLipschitz w ∧ 0 ≤ w ∧ ∀ t, w t ≠ 0 → |t| ≤ 1 / 4) (a : ℂ) :
    letI M l := mass c W S self K 𝔮 l (square N φ (r * u)) (square N φ (r * v))
    ∀ᶠ T in theories Q d, ∀ ⦃B χ O κ⦄, T.IsTest (fun _ => True) B χ → Counts ρ S χ O κ →
      ∑ i ∈ {1, Complex.I}, ∑ j ∈ {1, Complex.I}, number (fun q => pair (π 0 (ρ q))) (fun q => pair (π 1 (ρ q))) T 𝔭 (W ∘ ρ) (weight N φ (i * r ·))
        (weight N φ (a * i * u ·)) (weight N φ (j * r ·)) (weight N φ (a * j * v ·)) χ O = κ * step 𝔭 * a.re ^ 2 * (ratio (frank n) ^ 2 / step 𝔮) * ∑' l, M l ∧
      (κ * step 𝔭 * a.re ^ 2 * (ratio (frank n) ^ 2 / step 𝔮) ≠ 0 → Summable M) := by
  have cpt (w m) : HasCompactSupport w := .of_support_subset_isCompact (isCompact_closedBall 0 (1 / 4)) fun t ne => mem_closedBall_zero_iff.2 ((all w m).2.2 t ne)
  have short (w) (m : w ∈ [r, u, v]) (i : ℂ) : IsShort (weight N φ (i * w ·)) 0 := ⟨isWeight_turn tame (all w m).1 (cpt w m) i, fun ne => by
    rw [sub_zero]; exact (all w m).2.2 _ (Complex.ofReal_ne_zero.1 (right_ne_zero_of_mul (Cusp.support_weight ne)))⟩
  have sq (w : ℝ → ℝ) : ∑ i ∈ {1, Complex.I}, weight N φ (i * r ·) * weight N φ (a * i * w ·) = a.re • square N φ (r * w) := by
    rw [Finset.sum_pair (by simp [Complex.ext_iff])]; ext; simp [weight, square, Complex.normSq_apply]; ring
  have smooth (i w m) := smooth_square (self.grid K i).K tame (ρ := r * w) (Weight.mk r (all r (by simp)).1 * .mk w (all w m).1).lipschitz (cpt w m).mul_left
  have nn (w) (m : w ∈ [r, u, v]) : 0 ≤ square N φ (r * w) := fun _ => mul_nonneg (mul_nonneg ((all r (by simp)).2.1 _) ((all w m).2.1 _)) (Complex.normSq_nonneg _)
  filter_upwards [(eventually_all_finset {1, Complex.I}).2 fun i _ => (eventually_all_finset {1, Complex.I}).2 fun j _ =>
    hasSums S self h K 𝔮 good band c0 le (short r (by simp) i) (short u (by simp) (a * i)) (short r (by simp) j) (short v (by simp) (a * j))] with T sum B χ O κ t counts
  refine HasSums.eq (fun l => Numbers.mass_nonneg _ _ _ _ _ (on_div band.div) (fun x => band.nonneg x.1) c0 (smooth 0 u (by simp)) (smooth 1 v (by simp))
    (nn u (by simp)) (nn v (by simp))) ?_
  convert HasSums.sum _ fun i x => HasSums.sum _ fun j y => sum i x j y t counts using 3 with l l'
  simp only [← Finset.mul_sum, ← map_sum, ← LinearMap.sum_apply, sq, map_smul, LinearMap.smul_apply, smul_eq_mul]; ring

end

theorem exists_profile (family : IsFamily (pair (P := P))) (rank : 2 ≤ frank n) (det : ∀ {p q}, b p = b q → (pair p).det = (pair q).det) {U} (ind : S.Independent U)
    (base : ∀ φ, (fun p => (pair p).det.val φ) ∈ U) (Y : Grand.Shtukas n) (num : Graph.Covered.Seen.HasNumbers P Y.numbers) (tame : IsTame N φ) {x t} (ne : φ x ≠ 0)
    (pos : -RamanujanBound.Change.detPos x = t) (band : OnBand (fun x : Twin b => pair (π 0 x)) η W)
    (low : ∃ δ > 0, ∀ᶠ s in 𝓝 t, ∀ y : Twin b, (pair (π 0 y)).chain.z = 0 → (pair (π 0 y)).chain.zp N = 0 → δ * graph (pair (π 0 y)).det s ≤ W y)
    (hr : IsBump r t) (hu : IsBump u t) (hv : IsBump v t) (near : ∀ t, r t ≠ 0 → |t| ≤ 1 / 5) :
    ∃ Ψ : ℝ → ℝ, Continuous Ψ ∧ (0 ≤ Ψ ∧ ∀ s, r * (u <| · - s) = 0 → Ψ s = 0) ∧ 0 < Ψ 0 ∧ ∀ {Q : Type} [Divisors Q] {ρ : Q → Twin b} {d} [NeZero d] {𝔭 : Place (Fld n)}, Above ρ → ↑N ∉ 𝔭.asIdeal →
      ∀ (a : ℂ) (s : ℝ), (∀ t, u (t - s) ≠ 0 → |t| ≤ 1 / 4) → (∀ t, v (t - s) ≠ 0 → |t| ≤ 1 / 4) →
        ∀ᶠ T in theories Q d, ∀ ⦃B χ O κ⦄, T.IsTest (fun _ => True) B χ → Counts ρ S χ O κ →
          ∑ i ∈ {1, Complex.I}, ∑ j ∈ {1, Complex.I}, number (fun q => pair (π 0 (ρ q))) (fun q => pair (π 1 (ρ q))) T 𝔭 (W ∘ ρ) (weight N φ (i * r ·))
            (weight N φ fun t => a * i * u (t - s)) (weight N φ (j * r ·)) (weight N φ fun t => a * j * v (t - s)) χ O = κ * step 𝔭 * a.re ^ 2 * Ψ s := by
  have cont : Continuous fun s => u (t - s) := hu.1.choose_spec.continuous.comp (by fun_prop)
  have any : 0 ≤ (u <| t - ·) ∧ ∀ s, r * (u <| · - s) = 0 → u (t - s) = 0 := ⟨fun s => hu.3 (t - s), fun _ e => (mul_eq_zero.1 (congrFun e t)).resolve_left hr.pos.ne'⟩
  by_cases! some : ∀ 𝔮 : Place (Fld n), ↑N ∈ 𝔮.asIdeal
  · exact ⟨_, cont, any, by simpa using hu.pos, fun _ good => (good (some _)).elim⟩
  obtain ⟨⟨𝔮, good⟩, ⟨K⟩, ⟨c, c0, le⟩, δ, δ0, low⟩ := And.intro some (And.intro (family.nonempty_charts (N := N) rank) (And.intro band.le low))
  have self := Above.self det family
  replace le (y) (m : y ∈ sharp fun x : Twin b => pair (π 0 x)) (s) (l : |s| ≤ 1 / 4) (q : 0 < graph (pair (π 0 y)).det s) : W y ≤ c * graph (pair (π 0 y)).det s := by
    obtain z | z := le_or_gt (W y) 0; · exact z.trans (by positivity)
    obtain ⟨t, a, k⟩ := le y m z
    rwa [graph_apart (Pair.det_fixed _) q.ne' (right_ne_zero_of_mul (z.trans_le k).ne')
      (by rw [abs_lt]; constructor <;> linarith [abs_le.1 a, abs_le.1 l, band.small, Real.log_two_gt_d9])]
  have C0 : 0 < ratio (frank n) ^ 2 / step 𝔮 := div_pos (sq_pos_iff.2 (mul_ne_zero (by positivity) (FormsAsCovers.Near.Cross.factor_ne _))) Graph.GraphBandOrders.step_pos
  have lr := hr.1.choose_spec.locallyLipschitz
  have mr : LocallyLipschitz r ∧ 0 ≤ r ∧ ∀ t, r t ≠ 0 → |t| ≤ 1 / 4 := ⟨lr, hr.nonneg, fun t z => (near t z).trans (by norm_num)⟩
  have smooth (i) {w} (l : LocallyLipschitz w) := smooth_square (self.grid K i).K tame (ρ := r * w) (Weight.mk r lr * .mk w l).lipschitz hr.compact.mul_right
  have dW := on_div (Ω := sharp fun x : Twin b => pair (π 0 x)) band.div
  have nW : 0 ≤ on (sharp fun x : Twin b => pair (π 0 x)) W := fun x => band.nonneg x.1
  obtain ⟨M, eM⟩ : ∃ M : (ℝ → ℝ) → (ℝ → ℝ) → ℕ × ℕ → ℝ, ∀ u v l, M u v l = mass c W S self K 𝔮 l (square N φ (r * u)) (square N φ (r * v)) := ⟨_, fun _ _ _ => rfl⟩
  have bound {u v u' v'} (i : LocallyLipschitz u) (j : LocallyLipschitz v) (i' : LocallyLipschitz u') (j' : LocallyLipschitz v') {A B : ℝ} (x : ∀ t, |u t| ≤ A * u' t)
      (y : ∀ t, |v t| ≤ B * v' t) (l) : |M u v l| ≤ A * B * M u' v' l := by
    have k {u u' : ℝ → ℝ} {A} (x : ∀ t, |u t| ≤ A * u' t) (z) : |square N φ (r * u) z| ≤ A * square N φ (r * u') z := by
      have a : 0 ≤ r (spot z) := hr.nonneg _; have b := Complex.normSq_nonneg (Cusp.value N φ z)
      simp only [square, Pi.mul_apply, abs_mul, abs_of_nonneg a, abs_of_nonneg b]; grw [x]; linarith
    rw [eM, eM]
    exact Numbers.abs_mass _ _ _ _ _ dW nW c0.le (smooth 0 i) (smooth 1 j) (smooth 0 i') (smooth 1 j') (k x) (k y)
  by_cases sum : ¬Summable (M 1 1)
  · refine ⟨_, cont, any, by simpa using hu.pos, fun {Q _ ρ d _ 𝔭} h good a s su sv => ?_⟩
    let w : ContDiffBump (0 : ℝ) := ⟨1 / 5, 1 / 4, by norm_num, by norm_num⟩
    have e : r * w = r * 1 := funext fun t => mul_eq_mul_left_iff.2 (or_iff_not_imp_right.2 fun z => w.one_of_mem_closedBall (mem_closedBall_zero_iff.2 (near t z)))
    have mw : LocallyLipschitz w ∧ 0 ≤ ⇑w ∧ ∀ t, w t ≠ 0 → |t| ≤ 1 / 4 :=
      ⟨(w.contDiff (n := 1)).locallyLipschitz, w.nonneg', fun _ z => (mem_ball_zero_iff.1 (w.support_eq.le z)).le⟩
    filter_upwards [sum_number S self h K 𝔮 good band c0.le le tame (List.forall_iff_forall_mem.1 ⟨mr, mw, mw⟩) 1,
      sum_number S self h K 𝔮 good band c0.le le tame (List.forall_iff_forall_mem.1 ⟨mr, ⟨hu.shift s, fun t => hu.3 (t - s), su⟩, hv.shift s, fun t => hv.3 (t - s), sv⟩) a]
      with T one eq B χ O κ t counts
    obtain rfl : κ = 0 := by_contra fun z => sum (((one t counts).2 (mul_ne_zero (by simp [z, Graph.GraphBandOrders.step_pos.ne']) C0.ne')).congr fun l => by rw [eM, e])
    simpa using (eq t counts).1
  rw [not_not] at sum
  have nn (s l) : 0 ≤ M (u <| · - s) (v <| · - s) l := by
    simpa using (abs_nonneg _).trans (bound (A := 1) (B := 1) (.const 0) (.const 0) (hu.shift s) (hv.shift s) (by simpa using fun _ => hu.3 _) (by simpa using fun _ => hv.3 _) l)
  have small {u v} (i : LocallyLipschitz u) (j : LocallyLipschitz v) {A B : ℝ} (x : ∀ t, |u t| ≤ A) (y : ∀ t, |v t| ≤ B) : ∀ l, |M u v l| ≤ A * B * M 1 1 l :=
    bound i j (.const 1) (.const 1) (by simpa) (by simpa)
  obtain ⟨⟨A, bu⟩, B, bv⟩ := And.intro (hu.2.exists_bound_of_continuous hu.1.choose_spec.continuous) (hv.2.exists_bound_of_continuous hv.1.choose_spec.continuous)
  have dom (s) := small (hu.shift s) (hv.shift s) (fun _ => bu _) fun _ => bv _
  refine ⟨fun s => ratio (frank n) ^ 2 / step 𝔮 * ∑' l, M (u <| · - s) (v <| · - s) l, (continuous_tsum (fun l => ?_) (sum.mul_left (A * B)) fun l s => dom s l).const_mul _,
    ⟨fun s => mul_nonneg C0.le (tsum_nonneg (nn s)), fun s e => by simp [eM, e, show square N φ 0 = 0 from funext fun _ => zero_mul _]⟩, mul_pos C0 ?_, fun h good a s su sv => ?_⟩
  · obtain ⟨⟨L, lu⟩, L', lv⟩ := And.intro hu.1 hv.1
    refine (LipschitzWith.of_dist_le' (K := (L * B + A * L') * M 1 1 l) fun s s' => ?_).continuous
    have k {L} {u : ℝ → ℝ} (l : LipschitzWith L u) (t) : |u (t - s) - u (t - s')| ≤ L * dist s s' := (l.dist_le_mul ..).trans_eq (by rw [dist_sub_left])
    refine le_trans ?_ (((abs_add_le ..).trans (add_le_add (small ((hu.shift s).sub (hu.shift s')) (hv.shift s) (k lu) (fun _ => bv _) l)
      (small (hu.shift s') ((hv.shift s).sub (hv.shift s')) (fun _ => bu _) (k lv) l))).trans_eq (by ring))
    have e (u v : ℝ → ℝ) : square N φ (r * fun t => u t - v t) = square N φ (r * u) - square N φ (r * v) := by ext; simp [square]; ring
    simp only [eM, e, map_sub, LinearMap.sub_apply, sub_add_sub_cancel]; rfl
  · obtain ⟨w, one, supp⟩ := Weight.exists_bump t low
    have l := ((hu.shift 0).min (hv.shift 0)).min w.lipschitz
    have p (t) : 0 ≤ min (min (u (t - 0)) (v (t - 0))) (w t) := le_min (le_min (hu.3 _) (hv.3 _)) (supp t).1
    obtain ⟨j, k⟩ := exists_mass_pos S self ind base K family Y num good (smooth_square K tame (Weight.mk r lr * .mk _ l).lipschitz hr.compact.mul_right)
      (fun _ => mul_nonneg (mul_nonneg (hr.3 _) (p _)) (Complex.normSq_nonneg _)) (lives_square tame (Weight.lipschitz _) hr.compact.mul_right
        (fun _ => mul_nonneg (hr.3 _) (p _)) ne (pos ▸ mul_pos hr.pos (lt_min (by simp [hu.pos, hv.pos]) (one_pos.trans one)))) dW nW c0 δ0 fun y z q ne =>
      (supp _).2 (lt_min_iff.1 ((p _).lt_of_ne' (right_ne_zero_of_mul (left_ne_zero_of_mul ne)))).2.ne' y y.2
        ((atPrime (self.family 0) good).isGood.choose_spec.2.level y (q.trans_eq (congrFun on_leg y)))
    refine ((sum.mul_left (A * B)).of_norm_bounded (dom 0)).tsum_pos (nn 0) (j, j) (k.trans_le ((eM _ _ (j, j)).ge.trans ?_))
    exact (le_of_abs_le (bound (A := 1) (B := 1) l l (hu.shift 0) (hv.shift 0) (fun t => by rw [abs_of_nonneg (p t)]; simp)
      (fun t => by rw [abs_of_nonneg (p t)]; simp) _)).trans_eq (by rw [one_mul, one_mul])
  filter_upwards [sum_number S self h K 𝔮 good band c0.le le tame (List.forall_iff_forall_mem.1 ⟨mr, ⟨hu.shift s, fun t => hu.3 (t - s), su⟩, hv.shift s, fun t => hv.3 (t - s), sv⟩) a]
    with T eq B χ O κ t counts
  simp only [eM]; exact (eq t counts).1.trans (mul_assoc ..)

end FormsAsCovers.Summit.Near.Volume
