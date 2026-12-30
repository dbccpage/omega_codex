import Gln.GaussianModel.FormsAsCovers.MainTheorem.Fibres.Refinement.Subquotient.EvenModule

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace FormsAsCovers.Summit.Fibres.Finer.FibreRefinement
open GaussianFoundations.Laurent QuaternionForms RamanujanBound Ram Grand.Variety Grand.GradedComplexes Filter Topology Products Products.Rough Prime.Yoneda Finset
open Grand.Limit (Divisors IsConvex)
open Free (act)
open Model.Over (Flat)
variable {P P' A' F K : Type} [OpField F] [Divisors P] [Divisors P'] [Ring A'] [Ring K] [Algebra ℚ K] [BigLength K] {d d' : ℕ} {X : Summit.Model P d} {Y : X.Over} {H : (convex P).Convex}
  {J : Site ↪ Site} {a b o Φ z z' : Deg H} {e ε l l' : ℝ} {E : Y.Sheaf H} {L : Flat fun _ => E.M} [Consts Y.C F] {S : Exchange Y.C F} {T : NearSectionPair H S} {near} {Z ρ}
  {F' : Tests.Filtration (convex P') d' A'} {w w' : P' → ℝ} {O : Finer.Over (Y.all.deg H)} {V : GrMod O.deg (GenericFibreTheory.Rational.Spaces K)} {y y' : Deg H}
  (Q : Subquotient L J near) (α : Acts F' w w' O (Y.all.cox H) y y') (φ : O.B' →+* ℕ → Y.flat.Fn)
local notation "𝐭" => twists Φ z z'
namespace Subquotient.Feeds
variable {Q α φ} (f : Q.Feeds z z' l l' α φ) (mod : Q.IsModule O φ V)
include f
include mod
variable (t : Q.IsTrue a o T Z ρ) (slant : Slant X Φ.1 z.1 z'.1 e)
include t slant
variable (legs : AreLegs z z' T) {j : eqns F' w w'} (fibre : degrees j = (1, 0) ∧ zeros j ⊓ w = 0)
include legs fibre

omit fibre in
set_option maxHeartbeats 1600000 in
theorem eventually_areEven (inside : IsInside (b - a)) (R : ℕ) (pos : 0 < ε) : ∀ᶠ κ : ℕ in atTop, ∀ j : eqns F' w w', degrees j = (1, 0) ∧ zeros j ⊓ w = 0 →
    ∀ s ≥ κ * l', ∀ v ∈ Set.Icc 0 (R * s), ∀ p ≥ (1 : ℝ), ∀ E : eqns F' w w',
    (4 * d' + 3) * (degrees E).2 ≤ κ → (∀ p, w p = 0 → 0 < w' p → zeros E p = 0) →
      IsEven (α.form E) (α.form j) V (b + o + 𝐭 (v, p, s + κ * l' + 1)) y y' (ε * κ) (O.cox (Y.all.cox H)).form := by
  obtain ⟨⟨⟨l0, l1⟩, ey, ey'⟩, x, dx, apart⟩ := And.intro f.legs f.fibre
  obtain ⟨k, cross⟩ := f.cross x z' (by simp [dx]) (by simpa [dx] using apart)
  have good := t.good inside; have one : 𝐭 (0, 0, 1) = z' := by simp [twists]
  have z0 : 0 ≤ z'.1 := one ▸ IsTrue.nonneg slant (by simp [Prod.le_def]) rfl
  have deg (E) := (α.form_g (W := E)).trans (f.plane_eq (Φ := Φ) _)
  have slope (N m) := (t.exists_area slant legs inside N m).imp fun _ k => eventually_forall_ge_atTop.2
    ((k.hasSlope (t.bends slant legs good m (by simp))).real (ε := ε / (8 * l * l')) (t.bends slant legs good m (by simp)) (t.rises slant legs good m) R (by positivity))
  obtain ⟨⟨r₁, first⟩, r₂, second⟩ := And.intro (slope Q.tors (by simp)) (slope Q.gen (by simp))
  have top := tendsto_natCast_atTop_atTop.atTop_mul_const l1; have large (x : ℝ) := tendsto_natCast_atTop_atTop.eventually_ge_atTop x
  filter_upwards [top.eventually (first.and (second.and (eventually_forall_ge_atTop.2 (t.eventually_steps (ε := ε / (4 * l)) slant legs inside (by rw [one, map_zero]; exact cross) R
    (by positivity))))), large ((4 * d' + 3) * (4 * d' + 2) / l'), large (2 * (ε / l' + 2 * l * (|r₁| + |r₂|) + 1) / ε)]
  rintro κ ⟨first, second, steps⟩ big₁ big₂ j fibre s late v ⟨v0, wall⟩ p p1 E small zero
  obtain ⟨⟨θ, θ'⟩, dE, θ0 : 0 ≤ θ, θ1 : 0 ≤ θ'⟩ : ∃ θ, degrees E = θ ∧ 0 ≤ θ := ⟨_, rfl, degrees_nonneg E⟩
  rw [dE] at small
  have s0 : 0 ≤ s := late.trans' (by positivity); have p0 : 0 ≤ p - 1 := sub_nonneg.2 p1
  have up {c} (x y : ℝ) (a : 0 ≤ x) (k : 0 ≤ y) (e : c = b + o + 𝐭 (v, x, y)) : c ∈ Q.good := e ▸ Q.up good (slant.isConvex ⟨v0, a, k⟩)
  have mem {t} (t0 : 0 ≤ t) : κ * l' ≤ s + t ∧ v ∈ Set.Icc 0 (R * (s + t)) := ⟨by linarith, v0, wall.trans (by gcongr; linarith)⟩
  refine ⟨fun _ => rfl, fun {u x} ⟨(a : 0 ≤ u.1), (b : 0 ≤ u.2)⟩ m => ?_, ⟨θ' * l' * (r₁ - r₂) * l, fun u u0 => ?_⟩, fun u u0 => ?_, fun u ⟨(x : 0 ≤ u.1), (y : 0 ≤ u.2)⟩ => ?_⟩
  · obtain ⟨E, rfl⟩ : ∃ E, α.form E = x := m.elim (⟨E, ·.symm⟩) fun ⟨n, e⟩ => ⟨n • j, (AddChar.map_nsmul_eq_pow ..).trans e⟩
    exact f.len_le mod t slant E (up (p + u.1 * l) (s + κ * l' + 1 + u.2 * l') (by positivity) (by positivity) (by rw [f.plane_eq (Φ := Φ)]; ext; simp [twists]; ring))
  · have m := mem (t := κ * l' + 1 + u * l') (by positivity)
    have len {c} (x y : ℝ) (a : 0 ≤ x) (k : 0 ≤ y) (e : c = b + o + 𝐭 (v, x, y)) : RamanujanBound.len (V.obj c) = colength Φ z z' Q.tors (b + o) (v, x, y) - colength Φ z z' Q.gen (b + o) (v, x, y) := by
      have g := up x y a k e; subst e
      rw [mod.len_eq g, colength, colength, Q.tors_eq (Q.round g), Q.gen_eq g, ex_of_le (t.le _), ex_of_le le_top, ex_of_le le_top]; ring
    filter_upwards [(tendsto_atTop_add_const_left _ p (tendsto_id.atTop_mul_const l0)).eventually ((first _ m.1 v m.2 (θ * l) (by positivity) (θ' * l') (by positivity)).and
      (second _ m.1 v m.2 (θ * l) (by positivity) (θ' * l') (by positivity))), eventually_ge_atTop 0, (tendsto_id.atTop_mul_const l0).eventually_ge_atTop p,
        eventually_ge_atTop |θ' * l' * (r₁ - r₂) * p|] with q ⟨x, y⟩ q0 (more : p ≤ q * l) rest
    rw [len (p + q * l + θ * l) (s + (κ * l' + 1 + u * l') + θ' * l') (by positivity) (by positivity) (by rw [deg, dE, f.plane_eq (Φ := Φ)]; ext; simp [twists]; ring),
      len (p + q * l) (s + (κ * l' + 1 + u * l')) (by positivity) (by positivity) (by rw [f.plane_eq (Φ := Φ)]; ext; simp [twists]; ring)]
    have sum : (ε / (8 * l * l') * (θ' * l' + 2) * 2 + |r₁| + |r₂|) * (p + q * l) + q ≤ ε * κ * q := by
      grw [more, show θ' ≤ κ by nlinarith [d'.cast_nonneg (α := ℝ)]]
      refine le_of_eq_of_le (b := (ε / l' + 2 * l * (|r₁| + |r₂|) + 1) * q + ε * κ * q / 2) (by field_simp; ring) ?_
      nlinarith [(div_le_iff₀ pos).1 big₂]
    rw [id, abs_le] at x y; rw [abs_le] at rest ⊢; constructor <;> linarith only [x.1, x.2, y.1, y.2, rest.1, rest.2, sum]
  · obtain ⟨U, dU, zU, eU⟩ := α.exists_pole (g := (0, l'⁻¹)) ⟨le_rfl, (inv_pos.2 l1).le⟩
    obtain ⟨Z, dZ, -, eZ⟩ := α.exists_pole (g := (1, 0)) ⟨zero_le_one, le_rfl⟩
    rw [f.plane_eq (Φ := Φ), zero_mul, inv_mul_cancel₀ l1.ne', one] at eU; rw [show plane y y' (1, 0) = y by simp] at eZ
    obtain ⟨δ, δ0, ceil⟩ : ∃ δ ≥ (0 : ℝ), ⌈u * l'⌉₊ = u * l' + 1 + θ' * l' - δ :=
      ⟨_, sub_nonneg.2 (le_add_of_le_of_nonneg (Nat.ceil_lt_add_one (by positivity)).le (by positivity)), (sub_sub_cancel ..).symm⟩
    have row (q) (i : ℕ) : b + o + 𝐭 (v, p, s + κ * l' + 1) + plane y y' (q, u) + (α.form E).g - ⌈u * l'⌉₊ • z' + (i + 1) • z' =
        b + o + 𝐭 (v, p + θ * l + q * l, s + (1 + δ) + i) + κ • (α.form x).g := by
      rw [deg, deg, dE, dx, f.plane_eq (Φ := Φ), ← Nat.cast_smul_eq_nsmul ℝ ⌈_⌉₊, ceil]; ext; simp [twists]; ring
    refine ⟨α.form x ^ κ, (O.cox (Y.all.cox H)).form z', ⌈u * l'⌉₊, by rw [ey', smul_smul, ← Tests.Cox.form_smul _ z0]; exact form_dvd z0 (by positivity) (Nat.le_ceil _), ?_, ?_⟩
    · filter_upwards [large ((4 * d' + 2) * θ)] with p le
      simp only [← eU, ← eZ, ← AddChar.map_nsmul_eq_pow, ← AddChar.map_add_eq_mul]
      refine α.mem_three (le_antisymm (fun q => ?_) (le_inf (le_inf (zeros_nonneg _) (zeros_nonneg _)) (zeros_nonneg _))) ?_
      · obtain k | k := min_eq_iff.1 (congrFun fibre.2 q)
        · exact inf_le_of_right_le (by simp [k.1])
        obtain a | a := le_or_gt (w' q) 0
        exacts [inf_le_of_left_le (inf_le_of_right_le (by simpa [zU] using mul_nonpos_of_nonneg_of_nonpos (inv_pos.2 l1).le a)), inf_le_of_left_le (inf_le_of_left_le (zero q k.1 a).le)]
      simp only [map_add, map_nsmul, dE, dU, dZ, dx, fibre.1, Prod.smul_mk, Prod.mk_add_mk, Prod.mk_le_mk, nsmul_eq_mul]; push_cast
      rw [div_eq_mul_inv] at big₁
      exact ⟨by linarith, by nlinarith [d'.cast_nonneg (α := ℝ)]⟩
    simp only [Tests.Cox.form_g, row, pow_g, add_sub_cancel_right]
    refine ⟨?_, fun q q0 i => by
      convert f.isFast mod t slant legs fibre (up (p - 1 + θ * l + q * l) (s + (1 + δ) + i) (by positivity) (by positivity) rfl) using 1; ext; simp [twists]; ring⟩
    have m (i : ℕ) := mem (t := 1 + δ + (i + 1) * l') (by positivity)
    filter_upwards [(tendsto_atTop_add_const_left _ (p + θ * l) (tendsto_id.atTop_mul_const l0)).eventually ((range κ).eventually_all.2 fun i _ => steps _ (m i).1 v (m i).2 ⌈u * l'⌉₊),
      (tendsto_id.atTop_mul_const l0).eventually_ge_atTop (p + θ * l), eventually_ge_atTop 0] with q le (more : _ ≤ q * l) q0
    refine (sum_le_sum fun (i : ℕ) _ => le_of_eq_of_le ?_ (Q.joint_pow cross.1 z0 (b + o + 𝐭 (v, p + θ * l + q * l, s + (1 + δ) + i)) κ)).trans ?_
    · rw [← AddChar.map_nsmul_eq_pow, f.joint_eq mod _ z0, AddChar.map_nsmul_eq_pow, show (α.form x ^ κ).x = (α.form x).x ^ κ from rfl, map_pow, pow_g, Pi.pow_apply]
      rw [AddChar.map_nsmul_eq_pow, pow_g, add_sub_cancel_right, deg, dx]
      exact ⟨up (p + θ * l + q * l) (s + 1 + δ + i + κ * l') (by positivity) (by positivity) (by ext; simp [twists]; ring), up _ _ (by positivity) (by positivity) rfl,
        up (p + θ * l + q * l) (s + δ + i + κ * l') (by positivity) (by positivity) (by ext; simp [twists]; ring)⟩
    rw [sum_comm]
    refine (sum_le_card_nsmul _ _ _ fun i m => le_of_eq_of_le (sum_congr rfl fun _ _ => by rw [one]; exact congrArg _ (by rw [deg, dx]; ext; simp [twists]; ring)) (le i m)).trans ?_
    grw [card_range, nsmul_eq_mul, more, id]; exact le_of_eq (by field_simp; ring)
  convert f.isFast mod t slant legs fibre (up (p - 1 + u.1 * l) (s + κ * l' + 1 + u.2 * l') (by positivity) (by positivity) rfl) using 1
  rw [f.plane_eq (Φ := Φ)]; ext; simp [twists]; ring

end Subquotient.Feeds
end FormsAsCovers.Summit.Fibres.Finer.FibreRefinement
