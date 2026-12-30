import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.Norm.BoundaryParts
import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.Norm.ThickComplex
import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.Norm.ExponentialGrowth
import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.Norm.Vanishing

set_option backward.isDefEq.respectTransparency false

noncomputable section

namespace FormsAsCovers.Summit.Strong
open FormsAsCovers.Tests FormsAsCovers.Tests.Sheaves FormsAsCovers.Period FormsAsCovers.Close Filter Topology NumberField Fibres
open FormsAsCovers.Summit.Boundary (Clipped IsSolid)
open Grand (HasField Fld frank)
open Grand.Limit (Divisors IsConvex)
open FormsAsCovers.Graph (Pair IsGauss)
open GaussianFoundations.Ideles (Place DegOne)
open Real (exp log)

variable {n N d : ℕ} [HasField n] [NeZero n] [IsPrincipalIdealRing (𝓞 (Fld n))] [NeZero N] [NeZero d] {φ : RamanujanBound.Cusp.GA (frank n) (Fld n) → ℂ} {P Q ι : Type} [Divisors P] [Divisors Q]
  {Z : GaussianFoundations.Flow} {B : Boxes (Fld n) Z ι} {𝒯 : AddSubmonoid (Z → ℝ)} {D : Base B (total P) 𝒯} {l : List ((P → Pair n) × ℂ)} {lines : List (P → ℝ)} {slow : P → ℝ}
  {V : Submodule ℝ (Z → ℝ)} {δ : ∀ H : (convex P).Convex, (Deg H → ℝ) →ₗ[ℝ] Z → ℝ} {X : Summit.Model P d} {y : ℝ}

def Admits (fast slow : P → ℝ) (lines : List (P → ℝ)) (h : P → ℝ) (w : ℝ) : Prop := ∃ A > (0 : ℚ), ∃ A' > (0 : ℚ), ∃ K > (0 : ℝ), (convex P).Dominates h ((A : ℝ) • fast) ∧
  (convex P).Dominates h ((A' : ℝ) • slow) ∧ (∀ υ ∈ lines, (convex P).Dominates h (K • (υ ⊔ 0))) ∧ |w| ≤ A * A' * K ^ lines.length

variable (D lines slow δ y) in
def values (H : (convex P).Convex) (h : Deg H) : Set (Transport.Test H) := {τ | ∃ w σ, Admits D.fast slow lines h w ∧ |Z.pos σ| ≤ y ∧ τ = w • (LinearMap.proj σ ∘ₗ δ H)}

omit [NeZero n] [IsPrincipalIdealRing (𝓞 (Fld n))] in
theorem grows_values (H) : Grows (values D lines slow δ y H) := by
  rintro h h' c τ ⟨w, σ, ⟨A, p, A', q, K, r, a, b, e, le⟩, k⟩
  have up {u} (k : (convex P).Dominates h.1 u) : (convex P).Dominates h'.1 u :=
    ⟨Set.mem_of_eq_of_mem (by push_cast; abel) (add_mem k.1 c), Set.mem_of_eq_of_mem (by push_cast; abel) (add_mem k.2 c)⟩
  exact ⟨w, σ, ⟨A, p, A', q, K, r, up a, up b, fun υ m => up (e υ m), le⟩, k⟩

variable (d) in
omit [NeZero d] in
theorem cost_exists_uniform_sheaf_constants [NeZero d] : ∃ c p : ℝ, ∀ {P : Type} {T : Sheaves P}, IsTrue d T → T.cost 1 = c ∧ T.price 1 = p :=
  ⟨(2 * 1) ^ Cox.const d 0, ((2 * 1) ^ Cox.const d 0) ^ ((exists_power ((exists_logPoly (2 * Cox.const d 0)).choose.comp (1 - .X))).choose + 2),
    by rintro _ _ ⟨_, _, _, _, _, _, _, _, _, rfl⟩; exact ⟨rfl, rfl⟩⟩

variable (N d φ D l slow) in
def Obeys (J : ι) (𝒢 𝒟 : Set (P → ℝ)) (V : Submodule ℝ (Z → ℝ)) (y R C : ℝ) : Prop := ∀ A > (0 : ℝ), ∀ᶠ T in theories P d, (∀ G ∈ 𝒢, R • T.H - G ∈ T.Nef) → T.Dom 1 (A • slow) →
  ∀ ⦃a χ M g c σ⦄, T.IsTest (fun _ => True) a χ → D.IsThick T M J → IsDensity N D φ l T χ M g → g ∈ V → Light T (D.fibre J) M c → (∀ E ∈ 𝒟, T.LiesOn E M) →
    |Z.pos σ| ≤ y → |g σ| ≤ C * a * c / A

variable (X lines) in
theorem exists_full : ∃ κ ≥ 0, ∀ {ι : Type} {Z : GaussianFoundations.Flow} {B : Boxes (Fld n) Z ι} {𝒯} {D : Base B (total P) 𝒯} {l slow V δ J 𝒢 𝒟 y R C}, HasDegrees D slow → IsRule N d φ D l lines V δ →
    Obeys N d φ D l slow J 𝒢 𝒟 V y R C → 0 ≤ C → 0 ≤ R → (∀ E ∈ 𝒟, 0 ≤ E) → ∀ᶠ H in polars P, ∀ U, (∀ G ∈ 𝒢, G ∈ Deg H ∧ IsConvex (R • U - G)) →
      Full X (values D lines slow δ y H) U 𝒟 (κ * C) := by
  obtain ⟨c, p, costs⟩ := cost_exists_uniform_sheaf_constants d
  refine ⟨|p ^ lines.length * (c * (c * c * (c + 1)))|, abs_nonneg _, fun {ι Z B 𝒯 D l slow V δ J 𝒢 𝒟 y R C} deg rule obeys C0 R0 eff => ?_⟩
  have late (A : ℚ) := eventually_imp_distrib_left.2 fun p : 0 < A => (obeys A (mod_cast p)).and (eventually_theories_of_rich (deg.light_le J (A := A) (mod_cast p)))
  filter_upwards [eventually_shows X (((eventually_countable_forall.2 late).and eventually_true).and rule.density)] with H shows U dom Y W _ _ _ E h am has thick on
  rintro _ ⟨w, σ, ⟨A, A0, A', A1, K, K0, fast, slow, line, le⟩, near, rfl⟩
  obtain ⟨T, χ, M, ⟨⟨late, true⟩, dens⟩, s⟩ := shows am thick
  obtain ⟨thick, dens⟩ := s.chi ▸ dens s.div s.test s.steady
  have key := (late A' A1).1 (fun G m => s.nef (dom G m).1 (Eq.subst (motive := IsConvex) (by module) (Divisors.add_mem (Divisors.smul_mem R0 has) (dom G m).2))) (s.dom slow)
    (isTest_points s.test K0 fun υ m => s.dom (line υ m)) (thick.2 J) dens (rule.mem ..) ((late A A0).2 1 le_rfl (s.dom fast) M)
    (fun E m => let ⟨g, e, k⟩ := on E m; e ▸ s.on g (e ▸ eff E m) k) near
  have := Transport.size_nonneg h E
  rw [(costs true).1, (costs true).2, s.mass] at key
  grw [← le_abs_self (p ^ _ * _)]
  exact (abs_mul ..).trans_le ((mul_le_mul le key (abs_nonneg _) (by positivity)).trans_eq (by rw [div_pow]; field_simp))

variable [IsGauss (Fld n)] {pr : Q → Pair n} (family : Infinity.True.IsFamily pr) (rank : 2 ≤ frank n) (tame : Cusp.IsTame N φ)
include tame

omit [IsGauss (Fld n)] in
theorem isRapid_weightAt : ∃ b > 1, FormsAsCovers.Boundary.Good.IsRapid b fun j => weightAt (n := n) N φ 1 (j * log 2) := by
  obtain ⟨b, one, rapid⟩ := Box.isRapid tame (ψ := fun y => (plateau (y + snap 0) * exp ((frank n - 1) / 2 * y) : ℝ)) (by unfold plateau; fun_prop)
    (.intro (isCompact_closedBall (-snap 0) 1) fun y o => by
      have : 2 - 8 * |y + snap 0| ≤ 0 := by simp [Real.dist_eq] at o; linarith
      simp [plateau, this]) (Real.log_pos one_lt_two)
  refine ⟨b, one, ?_⟩
  convert Boundary.isRapid_exp rapid 0 (-((frank n - 1) / 2 * log 2)) using 3 with j y
  have : snap (j * log 2) = snap 0 + j * log 2 := by
    have e (s) (j : ℕ) : snap (s + j * log 2) = snap s + j * log 2 := exists_countable_rounding.choose_spec.2.2 s j 2
    obtain ⟨j, rfl | rfl⟩ := j.eq_nat_or_neg
    exacts [by simpa using e 0 j, by simpa [eq_add_neg_iff_add_eq] using (e (-(j * log 2)) j).symm]
  refine .trans ?_ (congrFun (Boundary.weight_smul _ _ _) y)
  unfold weightAt
  congr 1; funext σ
  simp only [this, one_mul, ← Complex.ofReal_mul, mul_left_comm (exp _), ← Real.exp_add]; ring_nf

variable (N D pr) in
def AreFactors (S : Finset (Place (Fld n))) (k : List ((P → Q) × ℂ)) : Prop := ∀ π ∈ k, Exact.Pulls π.1 ∧ IsFactor N D S (pr ∘ π.1) ∧ ‖π.2‖ ≤ 1

include family rank

variable (X) in
theorem exists_round : ∃ G : Q → ℝ, IsConvex G ∧ ∀ (lines) (k : List ((P → Q) × ℂ)) (y), ∀ R ≥ (1 : ℝ), ∃ a ≥ 0, ∀ {ι : Type} {Z : GaussianFoundations.Flow} {B : Boxes (Fld n) Z ι} {𝒯 : AddSubmonoid _} [Countable 𝒯]
    {D : Base B (total P) 𝒯} {slow V δ J S}, HasDegrees D slow → IsRule N d φ D (k.map (.map (pr ∘ ·) id)) lines V δ → B.prime J ∉ S → AreFactors N D pr S k →
      ∀ᶠ H in polars P, ∀ U, (∀ π ∈ k, IsConvex (R • U - G ∘ π.1)) → Full X (values D lines slow δ y H) U ∅ a := by
  obtain ⟨G, c, bound⟩ := exists_bound family rank tame
  refine ⟨G, c, fun lines k y R one => ?_⟩
  obtain ⟨⟨C, bound⟩, κ, κ0, full⟩ := And.intro (bound d k.length y R one) (exists_full (N := N) (φ := φ) lines X)
  refine ⟨κ * |C|, by positivity, fun {ι Z B 𝒯 _ D slow V δ J S} deg rule good factors => ?_⟩
  have obeys : Obeys N d φ D (k.map (.map (pr ∘ ·) id)) slow J ((G ∘ ·.1) '' {π | π ∈ k}) ∅ V y R |C| := fun A p =>
    (bound deg good le_rfl factors p).mono fun T le nef dom a χ M g c σ test thick dens _ light _ near =>
      (le (fun π m => nef _ ⟨π, m, rfl⟩) (dom.mono one) test thick dens light near).trans (by
        have : 0 ≤ c := light.elim fun b l => le_of_multiples (b := b) fun n => by simpa using (T.mass_nonneg _).trans (l n)
        have := test.2; gcongr; exact le_abs_self C)
  filter_upwards [full deg rule obeys (abs_nonneg _) (by positivity) (by simp),
    k.finite_toSet.eventually_all.2 fun π m => polars_mem (Space.mem_div (Y := convex P) ((factors π m).1 c))] with H full mem U dom
  exact full U (Set.forall_mem_image.2 fun π m => ⟨mem π m, dom π m⟩)

set_option maxHeartbeats 1000000 in
theorem fades [Countable 𝒯] {k : List ((P → Q) × ℂ)} {Fr : DegOne (Fld n) → Z} {ρ : Recurrence (Fld n)} {J S π u} {W : (convex P).Convex} (deg : HasDegrees D slow)
    (rule : IsRule N d φ D (k.map (.map (pr ∘ ·) id)) lines (ρ.solutions Fr) δ) (cheb : IsChebotarev Fr) (lie : Z.Lie) (good : B.prime J ∉ S) (factors : AreFactors N D pr S k)
    (mem : π ∈ k) (solid : IsSolid X W u (pr ∘ π.1)) : HasSmallNormOnCover X W u (values D lines slow δ y) := by
  obtain ⟨G, cG, norm⟩ := exists_norm_at family rank tame
  obtain ⟨⟨q, E, E0, norm⟩, ⟨r, r0, sum⟩, ⟨c, _, costs⟩, ⟨A, A1, grows⟩, ⟨κ, κ0, full⟩, b, b1, rapid⟩ := And.intro (norm d) <| And.intro (exists_summands d) <|
    And.intro (cost_exists_uniform_sheaf_constants d) <| And.intro (exists_growth ρ cheb lie (r := 1 / 64) (by simp) (log 2) y) <| And.intro (exists_full (N := N) (φ := φ) lines X) (isRapid_weightAt (tame_smul tame π.2))
  have special (π m) := (factors π m).2.1.isSpecial good
  have fin (p) (l : 0 < D.special (B.prime J) p) : (pr (π.1 p)).chain.mirror.z = 0 := by
    rw [(factors π mem).2.1.special] at l
    exact (Infinity.Pole.legs_det _).2.symm.trans (by simpa using Graph.GraphBandOrders.sharp_of_pos (pos_of_mul_pos_left (lt_min_iff.1 l).2 Graph.GraphBandOrders.step_pos.le))
  have short (a : ℂ) (s) := isShort_weightAt (n := n) (tame_smul tame a) 1 s
  obtain ⟨G', cG', e, parts⟩ := Boundary.exists_decays d (factors π mem).2.1.family (special π mem) fin b1 rapid fun _ => ⟨_, short ..⟩
  obtain ⟨k₁, k₂, split⟩ := List.append_of_mem mem
  obtain ⟨m, len⟩ : ∃ m, (k₁ ++ k₂).length = m := ⟨_, rfl⟩
  have obeys {F ε R} (j : ℤ) (ε0 : 0 < ε) (one : 1 ≤ R)
      (clip : Clipped (D.special (B.prime J)) F G' d e (fun T => test (pr ∘ π.1) T (weightAt N (π.2 • φ) 1 (j * log 2)) (D.special (B.prime J))) (ε / (A * 2 ^ (q * m)) ^ j.natAbs)) :
      Obeys N d φ D (k.map (.map (pr ∘ ·) id)) slow J (insert G' ((G ∘ ·.1) '' {π | π ∈ k})) {F} (ρ.solutions Fr) y R (ε * (A * R ^ e * (E * R ^ q) ^ m * r * |growth c|)) := fun A' pos => by
    have two : exp |j * log 2| = 2 ^ j.natAbs := by
      rw [abs_mul, abs_of_pos (Real.log_pos one_lt_two), ← Int.cast_abs, ← Nat.cast_natAbs, Real.exp_nat_mul, Real.exp_log two_pos]
    replace grows {f c} := @grows f c j
    generalize j * log 2 = s at two clip grows
    have all := (eventually_all_finite (l := theories P d) k.finite_toSet).2 fun π i => norm (factors π i).1 (special π i) π.2 s (factors π i).2.2
    simp only [two, show ∀ a s, weightAt N φ a s = weightAt N (a • φ) 1 s from fun a s => funext fun z => by
      simp only [weightAt, Cusp.weight, Cusp.value, Function.extend]; split_ifs <;> congr 1 <;> dsimp <;> ring] at all
    have loc : IsLocal (D.special (B.prime J)) d (factorTestProduct N φ (k₁.map (.map (pr ∘ ·) id)) (D.special (B.prime J)) s) := by
      convert Far.Prime.IsWord.isLocal (d := d) (Z := D.special (B.prime J)) (show Far.Prime.IsWord _ (k₁.map fun x => (pr ∘ x.1, weightAt N (x.2 • φ) 1 s)) from
        List.forall_mem_map.2 fun x m => ⟨special x (by simp [split, m]), _, short ..⟩)
      funext T χ; simp [Far.Prime.word, factorTestProduct, List.foldr_map]
    filter_upwards [all, clip, eventually_true, eventually_theories_of_rich (deg.box_le J pos), (special π mem).comm (short π.2 s) loc, eventually_theories_of_rich (Space.eventually_div (D.fibre_div J)),
      eventually_countable_forall.2 fun ψ : 𝒯 => eventually_theories_of_rich ((Space.eventually_div (D.band_mem_div ψ.2)).and (Space.eventually_inf (D.fibre_div J) (D.band_mem_div ψ.2)))] with T all clip true le comm fibre band nef dom a χ M g x σ test thick dens sol light on near
    rw [Set.forall_mem_insert, Set.forall_mem_image] at nef
    have bounded {l} (sub : l ⊆ k) : T.IsTest (T.LiesOn (D.special (B.prime J))) ((E * (R * 2 ^ j.natAbs) ^ q) ^ l.length * a) (factorTestProduct N φ (l.map (.map (pr ∘ ·) id)) (D.special (B.prime J)) s T χ) := by
      induction l with
      | nil => simpa [factorTestProduct] using test.mono (by simp)
      | cons π l i =>
        obtain ⟨m, sub⟩ := List.cons_subset.1 sub
        exact (all π m R one (nef.2 m) (i sub)).of_le (by rw [List.length_cons, pow_succ', mul_assoc (E * _)])
    obtain ⟨t, small, same⟩ := clip R one nef.1 (bounded (l := k₁ ++ k₂) (by simp [split]))
    have x0 : 0 ≤ x := light.elim fun b l => le_of_multiples (b := b) fun n => by simpa using (T.mass_nonneg _).trans (l n)
    have := test.2
    rw [len] at small
    refine (grows sol (c := ε / (A * 2 ^ (q * m)) ^ j.natAbs * (R ^ e * ((E * (R * 2 ^ j.natAbs) ^ q) ^ m * a)) * r * |growth c| / A' * x) (fun z near => ?_) σ near).trans_eq
      (by simp only [mul_pow, ← pow_mul]; field_simp; ring)
    refine density_le (r := 1 / 32) deg.supply dens.1 (by positivity) (by simp) fun ψ i w => ?_
    have e₁ : T.Eff (D.fibre J) := ⟨fibre, D.fibre_nonneg J⟩; have e₂ : T.Eff (D.band ψ) := ⟨(band ⟨ψ, i⟩).1, D.bandFunctionNonneg i⟩
    have box : T.LiesOn (D.special (B.prime J)) (D.box T M J ψ) := ((band ⟨ψ, i⟩).2 _ ((thick_liesOn _).cone e₂ (liesOn_cone e₁ M)) (liesOn_cone e₂ _)).of_isBelow (D.meet deg.supply J i)
    have eq : factorTestProduct N φ (k.map (.map (pr ∘ ·) id)) (D.special (B.prime J)) s T χ (D.box T M J ψ) = t _ := .trans
      (by simpa [split, factorTestProduct] using (comm (bounded (l := k₂) (by simp [split])) _ box).symm) (same _ box ((thick_liesOn F).cone e₂ ((thick_liesOn F).cone e₁ (on F rfl))))
    have : 0 ≤ ∫ y, ψ y := MeasureTheory.integral_nonneg w.1.1
    grw [← dens.eq J trivial ψ i s ⟨w.1, fun z => abs_lt.2 (by constructor <;> linarith only [abs_lt.1 (w.near z), abs_le.1 near])⟩, eq,
      le ψ i (sum true) small le_rfl dom light thick, (costs true).1, ← le_abs_self (growth c)]
    exact le_of_eq (by ring)
  have cover (i : ℕ) := solid.exists_covers (factors π mem).2.1.family (good := fun F => ∃ j : ℤ, Clipped (D.special (B.prime J)) F G' d e
      (fun T => test (pr ∘ π.1) T (weightAt N (π.2 • φ) 1 (j * log 2)) (D.special (B.prime J))) (1 / (i + 1) / (A * 2 ^ (q * m)) ^ j.natAbs)) (fun ψ ε p => by
    obtain ⟨F, le, k⟩ := parts ψ (A * 2 ^ (q * m)) (one_le_mul_of_one_le_of_one_le A1 (one_le_pow₀ one_le_two)) (min ε (1 / (i + 1))) (by positivity)
    refine ⟨F, fun p => (le p).trans (by grw [min_le_left]; exact (Grand.Limit.majorant_pos p).le), fun i => ?_⟩
    obtain ⟨div, V, m, j, clip⟩ := k i
    exact ⟨div, V, m, j, clip.mono (by simp +contextual [le_of_lt]) (by grw [min_le_right])⟩) (Nat.one_div_pos_of_nat (n := i))
  choose L cover each using cover
  choose! j clip using each
  refine ⟨L, cover, ?_⟩
  filter_upwards [eventually_countable_forall.2 fun x : ℕ × ℕ => (L x.1).finite_toSet.eventually_all.2 fun F m => full deg rule
    (obeys (R := x.2 + 1) _ (by positivity) (by simp) (clip x.1 F m)) (by positivity) (by positivity) (forall_eq.2 ((cover _).1 F m).1), polars_mem (Space.mem_div (Y := convex P) cG'),
    k.finite_toSet.eventually_all.2 fun π m => polars_mem (Space.mem_div (Y := convex P) ((factors π m).1 cG))] with H full m₁ m₂ x x0 a a0
  have dom {G} (m : G ∈ Deg H) : ∀ᶠ R : ℕ in atTop, G ∈ Deg H ∧ IsConvex ((R + 1 : ℝ) • x • H.1 - G) :=
    (((tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop).atTop_mul_const x0).eventually ((Transport.IsAmple.polar (A := X.self.all.rich H)).eventually ⟨G, m⟩)).mono
      fun R k => ⟨m, by rw [smul_smul]; exact k.2⟩
  obtain ⟨R, d₁, d₂⟩ := ((dom m₁).and (k.finite_toSet.eventually_all.2 fun π m => dom (m₂ π m))).exists
  filter_upwards [((tendsto_one_div_add_atTop_nhds_zero_nat.mul_const (A * (R + 1) ^ e * (E * (R + 1) ^ q) ^ m * r * |growth c|)).const_mul κ).eventually_le_const (u := a) (by simpa)]
    with i le F m Y W _ _ _ E h am has thick on τ admits
  exact (full (i, R) F m _ (Set.forall_mem_insert.2 ⟨d₁, Set.forall_mem_image.2 d₂⟩) am has thick on τ admits).trans (mul_le_mul_of_nonneg_right le (Transport.size_nonneg ..))

end FormsAsCovers.Summit.Strong
