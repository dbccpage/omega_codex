import Gln.GaussianModel.FormsAsCovers.MainTheorem.Fibres.Refinement.Subquotient.LegsAtInfinity
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Fibres.Refinement.ConstantSlopes

set_option backward.isDefEq.respectTransparency false

noncomputable section
namespace FormsAsCovers.Summit.Fibres.Finer.FibreRefinement
open GaussianFoundations.Laurent QuaternionForms RamanujanBound Ram Grand.Variety Grand.GradedComplexes Filter Topology Products Products.Rough Prime.Yoneda Finset
open Grand.Limit (Divisors IsConvex)
open Free (act)
open Model.Over (Flat)

theorem HasSlope.real {f r} {ε : ℝ} (h : HasSlope f r) (k : Bends f (0, 1, 0)) (mono : Rises f) (R : ℕ) (pos : 0 < ε) : ∀ᶠ s : ℝ in atTop, ∀ w ∈ Set.Icc 0 (R * s), ∀ a ≥ (0 : ℝ), ∀ b ≥ (0 : ℝ),
    ∀ᶠ p : ℝ in atTop, |f (w, p + a, s + b) - f (w, p, s) - b * (r * p)| ≤ (ε * (b + 2) + |r|) * p := by
  filter_upwards [h.many R pos, eventually_ge_atTop 0] with s l s0 w m a a0 b b0
  filter_upwards [l w m ⌊b⌋₊, l w m ⌈b⌉₊, eventually_ge_atTop 0, (tendsto_id.const_mul_atTop pos).eventually_ge_atTop ((⌈a⌉₊ + 1) * (f (w, 1, s + ⌈b⌉₊) - f (w, 0, s + ⌈b⌉₊)))]
    with p x y p0 (big : _ ≤ ε * p)
  have h₁ := @mono (w, p, s + ⌊b⌋₊) (w, p + a, s + b) ⟨m.1, p0, by dsimp; positivity⟩ ⟨le_rfl, by simpa, by simpa using Nat.floor_le b0⟩ rfl
  have h₂ := @mono (w, p + a, s + b) (w, p + a, s + ⌈b⌉₊) ⟨m.1, add_nonneg p0 a0, add_nonneg s0 b0⟩ ⟨le_rfl, le_rfl, by simpa using Nat.le_ceil b⟩ rfl
  have h₃ := k.bounded (s := s + ⌈b⌉₊) mono m.1 p0 (by positivity) a0
  have key {n : ℝ} (l : |n - b| ≤ 1) : |(n - b) * (r * p)| ≤ |r| * p ∧ n * (ε * p) ≤ (b + 1) * (ε * p) :=
    ⟨by grw [abs_mul, l, abs_mul, abs_of_nonneg p0, one_mul], by gcongr; linarith [le_of_abs_le l]⟩
  have u := key (Nat.abs_floor_sub_le b0); have v := key (Nat.abs_ceil_sub_le b0)
  rw [abs_le] at x y u v ⊢; constructor <;> linarith [mul_nonneg pos.le p0]

variable {P P' A' F K : Type} [OpField F] [Divisors P] [Divisors P'] [Ring A'] [Ring K] [Algebra ℚ K] [BigLength K] {d d' : ℕ} {X : Summit.Model P d} {Y : X.Over} {H : (convex P).Convex}
  {J : Site ↪ Site} {a b o Φ z z' : Deg H} {e ε l l' : ℝ} {E : Y.Sheaf H} {L : Flat fun _ => E.M} [Consts Y.C F] {S : Exchange Y.C F} {T : NearSectionPair H S} {near} {Z ρ}
  {F' : Tests.Filtration (convex P') d' A'} {w w' : P' → ℝ} {O : Finer.Over (Y.all.deg H)} {V : GrMod O.deg (GenericFibreTheory.Rational.Spaces K)} {y y' : Deg H}
  (Q : Subquotient L J near) (α : Acts F' w w' O (Y.all.cox H) y y') (φ : O.B' →+* ℕ → Y.flat.Fn)

local notation "𝐭" => twists Φ z z'

variable (z z' l l') in
structure Subquotient.Feeds : Prop where
  legs : (0 < l ∧ 0 < l') ∧ y = l • z ∧ y' = l' • z'
  left : ∀ g : Deg H, ∀ s ∈ Y.all.sec g, φ (O.hom (Y.all.of g s)) = fun _ => left Y J s
  right (E : eqns F' w w') : letI g := (α.form E).g; ∃ y ∈ near g, (φ (α.form E).x = fun _ => y) ∧ IsUnit y ∧ ∀ b ∈ Q.good, (Q.K (b + g)).comap (act L b _ y) ≤ Q.K b
  cross (E : eqns F' w w') (h : Deg H) : (degrees E, h) ∈ [((1, 0), z), ((0, 1), z')] → zeros E ⊓ plane w w' (degrees E) = 0 →
    ∃ k, Crosses J near (α.form E).g (φ (α.form E).x 0) h 0 k
  nonneg (E : eqns F' w w') : 0 ≤ (α.form E).g.1
  fibre : ∃ E : eqns F' w w', degrees E = (0, 1) ∧ zeros E ⊓ w' = 0

theorem form_dvd {s t : ℝ} (pos : 0 ≤ z.1) (s0 : 0 ≤ s) (le : s ≤ t) : (O.cox (Y.all.cox H)).form (s • z) ∣ (O.cox (Y.all.cox H)).form (t • z) :=
  ⟨_, (congrArg _ (by module : t • z = s • z + (t - s) • z)).trans (Tests.Cox.form_add _ (smul_nonneg s0 pos) (smul_nonneg (sub_nonneg.2 le) pos))⟩

namespace Subquotient.Feeds
variable {Q α φ} (f : Q.Feeds z z' l l' α φ) (mod : Q.IsModule O φ V)
include f

theorem pole {g : Deg H} (pos : 0 ≤ g.1) : φ ((O.cox (Y.all.cox H)).form g).x = fun _ => 1 :=
  (congrArg φ (ite_eq_left pos)).trans ((f.left g 1 (Y.all.one pos)).trans (by rw [map_one]))

include mod

theorem joint_eq (E) {h : Deg H} (pos : 0 ≤ h.1) (good : b ∈ Q.good ∧ b - (α.form E).g ∈ Q.good ∧ b - h ∈ Q.good) :
    Finer.joint (α.form E) ((O.cox (Y.all.cox H)).form h) V b = Q.joint (α.form E).g (φ (α.form E).x 0) h b := by
  obtain ⟨y, m, e, -⟩ := f.right E
  exact e ▸ mod.joint_eq good.1 (Fin.forall_fin_two.2 good.2) (Fin.forall_fin_two.2 ⟨⟨(α.form E).mem, m, e⟩, ((O.cox _).form h).mem, Q.one pos, f.pole pos⟩)

variable (t : Q.IsTrue a o T Z ρ) (slant : Slant X Φ.1 z.1 z'.1 e)
include t slant

omit mod t slant in
theorem plane_eq (u) : plane y y' u = 𝐭 (0, u.1 * l, u.2 * l') := by
  obtain ⟨-, rfl, rfl⟩ := f.legs
  rw [plane_apply, smul_smul, smul_smul]; simp [twists]

theorem len_le (E) (good : b ∈ Q.good) : RamanujanBound.len (V.obj b) ≤ RamanujanBound.rank (V.act b (b + (α.form E).g) (α.form E).x) := by
  obtain ⟨y, m, e, -, inj⟩ := f.right E
  have up := Q.up good (slant.isConvex (u := (0, (degrees E).1 * l, (degrees E).2 * l')) ⟨le_rfl, mul_nonneg (degrees_nonneg E).1 f.legs.1.1.le, mul_nonneg (degrees_nonneg E).2 f.legs.1.2.le⟩)
  rw [← f.plane_eq, ← α.form_g] at up
  rw [mod.len_eq good, ← mrank_unit (fun _ => b) (fun _ => b + (α.form E).g) fun _ _ => (α.form E).x,
    mod.rank (s := fun _ _ => y) (fun _ => good) (fun _ => up) fun _ _ => by rw [add_sub_cancel_left]; exact ⟨(α.form E).mem, m, e⟩, Subquotient.rank, ex_row, iSup_const, ex_map]
  exact ex_mono le_rfl (inj b good)

variable (legs : AreLegs z z' T) {j : eqns F' w w'} (fibre : degrees j = (1, 0) ∧ zeros j ⊓ w = 0)
include legs fibre

theorem isFast (good : b ∈ Q.good) : IsFast (α.form j) V (b + z) ((O.cox (Y.all.cox H)).form y) := fun ε pos => by
  obtain ⟨⟨l0, -⟩, ey, -⟩ := f.legs
  obtain ⟨k, cross⟩ := f.cross j z (by simp [fibre]) (by simpa [fibre.1] using fibre.2)
  have deg : (α.form j).g = 𝐭 (0, l, 0) := by rw [α.form_g, fibre.1, f.plane_eq (Φ := Φ), one_mul, zero_mul]
  have one : 𝐭 (0, 1, 0) = z := by simp [twists]
  have z0 : 0 ≤ z.1 := one ▸ IsTrue.nonneg slant (by simp [Prod.le_def]) rfl
  filter_upwards [t.eventually_fast slant legs l0 good (by rw [← deg, one, map_zero]; exact cross) pos] with p le n
  have up {c} (x) (p : 0 ≤ x) (e : c = b + 𝐭 (0, x, 0)) : c ∈ Q.good := e ▸ Q.up good (slant.isConvex ⟨le_rfl, p, le_rfl⟩)
  have δ0 := sub_nonneg.2 (Nat.ceil_lt_add_one (a := n * l) (by positivity)).le
  refine ⟨(O.cox (Y.all.cox H)).form (⌈n * l⌉₊ • z), by
    rw [ey, ← Tests.Cox.form_smul _ (smul_nonneg l0.le z0), smul_smul, ← Nat.cast_smul_eq_nsmul ℝ]; exact form_dvd z0 (by positivity) (Nat.le_ceil _), ?_⟩
  have pow : (α.form (p • j)).g = p • 𝐭 (0, l, 0) := by rw [AddChar.map_nsmul_eq_pow, pow_g, deg]
  rw [show b + z + n • ((O.cox (Y.all.cox H)).form y).g + p • (α.form j).g = b + 𝐭 (0, n * l + 1 - ⌈n * l⌉₊, 0) + ⌈n * l⌉₊ • z + p • 𝐭 (0, l, 0) by
    rw [deg, Tests.Cox.form_g, ey]; ext; simp [twists]; ring, ← AddChar.map_nsmul_eq_pow, f.joint_eq mod _ (nsmul_nonneg z0 _)
      ⟨up (n * l + 1 + p * l) (by positivity) (by ext; simp [twists]; ring), up (n * l + 1) (by positivity) (by rw [pow]; ext; simp [twists]; ring),
        up (_ + p * l) (add_nonneg δ0 (by positivity)) (by ext; simp [twists]; ring)⟩, pow, AddChar.map_nsmul_eq_pow, show (α.form j ^ p).x = (α.form j).x ^ p from rfl, map_pow]
  simpa only [one] using! le ⌈n * l⌉₊ _ δ0

set_option maxHeartbeats 800000 in
theorem eventually_isEven (inside : IsInside (b - a)) (R : ℕ) (pos : 0 < ε) : ∀ᶠ κ : ℕ in atTop, ∀ s ≥ κ * l', ∀ v ∈ Set.Icc 0 (R * s), ∀ p ≥ (1 : ℝ), ∀ E : eqns F' w w',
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
  rintro κ ⟨first, second, steps⟩ big₁ big₂ s late v ⟨v0, wall⟩ p p1 E small zero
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
