import Gln.GaussianModel.FormsAsCovers.MainTheorem.Products.Spans.StandardCondition
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Products.Spans.MatrixBundles
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Products.Spans.BoundedSteps
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Products.Spans.MatrixCone
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Products.Spans.ProductLengths

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace FormsAsCovers.Summit.Products.Spans
open CategoryTheory Limits RamanujanBound RamanujanBound.Axes RamanujanBound.Descent FormsAsCovers.Hall.Angles.Regular FormsAsCovers.Hall.Angles FormsAsCovers.GenericFibreTheory.Rational Filter Fintype Topology Real
open MvPolynomial (aeval)
variable {r L q l : ℕ} {μ : Type} [Fintype μ]

structure Ground (r : ℕ) where
  {G B S : Type}
  [group : AddCommGroup G]
  [decide : DecidableEq G]
  [ring : Ring B]
  [like : SetLike S B]
  [sub : AddSubgroupClass S B]
  {𝒜 : G → S}
  [graded : GradedRing 𝒜]
  {C : AddSubmonoid G}
  z : Coords 𝒜 C r
  R : Type
  [values : Ring R]

attribute [instance] Ground.group Ground.decide Ground.ring Ground.like Ground.sub Ground.graded Ground.values

abbrev Ground.Mod (g : Ground r) := GrMod g.𝒜 (ModuleCat.{0} g.R)

def AtLevel {A : Type} [CommRing A] (q : ℕ) (x : Var r → A) (z : Fin (r + 1) → A) : Prop := ∀ (v : Var r) (t : ℕ), t = v.1.1 * q → x v = z v.2 ^ t

def fine : Filter ℕ := .map Nat.factorial atTop

theorem eventually_nat {a : ℚ} (p : 0 < a) : ∀ᶠ q : ℕ in fine, ∃ t : ℕ, t = a * q := eventually_map.2 <| (eventually_ge_atTop a.den).mono fun n l => by
  obtain ⟨k, e⟩ := Nat.dvd_factorial a.pos l
  have h := a.mul_den_eq_num
  lift a.num to ℕ using (Rat.num_pos.2 p).le with m
  exact ⟨m * k, by simp [e, ← mul_assoc, h]⟩

theorem eventually_level (f : MvPolynomial (Var r) ℤ) : ∀ᶠ q in fine, ∀ (A : Type) [CommRing A] (x : _ → A) z, AtLevel q x z → aeval x f = aeval z (level q f) := by
  induction f using MvPolynomial.induction_on with
  | C => simp
  | add _ _ a b => filter_upwards [a, b] with _ a b A _ x z h; simp [a A x z h, b A x z h]
  | mul_X _ v a => filter_upwards [a, eventually_nat v.1.2] with _ a ⟨t, e⟩ A _ x z h; simp [a A x z h, level_X e, h v t e]

theorem realises_cone (g : Ground r) [BigLength g.R] {𝔸 : Axes g.𝒜 r} {e : Divisible 𝔸} (k : Choice e) {F : g.Mod ⥤ g.Mod} [F.Additive] {j η} {t : ℕ} {α β : Type} [Fintype α]
    [Fintype β] {x : Arrow (freeRingMonomialData r).𝒞} (u : x.left ≅ copies r α 0) (v : x.right ≅ copies r β η) (q0 : 0 < q) (eq : t = η * q) (deg : g.z.h = e.deg q⁻¹)
    (h : ∀ {a b : g.G} (y : (⟨α, fun _ => ⟨a⟩⟩ : Mat_ (GenericFibreTheory.Rational.Deg g.𝒜)) ⟶ ⟨β, fun _ => ⟨b⟩⟩), a = 0 → b = t • g.z.h →
      (∀ i j, (y i j).1 = aeval k.x (entries (u.inv ≫ x.hom ≫ v.hom) j i)) → Realises 𝔸 F j fun X => cone (((onMod 𝔸 g.R).map y).app X)) :
    Realises 𝔸 F j ((k.action g.R).cone · x) := by
  specialize h (a := e.deg (1 * 0)) (b := e.deg (1 * η)) (k.functor.mapMat_.map (u.inv ≫ x.hom ≫ v.hom) :) (by simp) (by rw [deg, ← map_nsmul]; simp [eq, q0.ne']) fun _ _ => rfl
  exact ⟨fun {X _} i => ⟨(isFin _).ι.mapIso (coneCongr (f := ((k.action g.R).on X).map x.hom) (f' := ((k.action g.R).on X).map (u.inv ≫ x.hom ≫ v.hom))
    (((k.action g.R).on X).mapIso u) (((k.action g.R).on X).mapIso v) (by simp)).symm ≪≫ (h.iso i).some⟩⟩

def width (r L : ℕ) := (r + 1) ^ 2 * (r * L + 1) + 1

theorem weights_step_fair {d} {n t : ℕ} {s : ℝ} (fits : (seeds r L).Fits d) (L2 : 2 ≤ L) (eq : t = d.η * q) (q0 : 0 < q) (hs : |s| = 1) (pos : 0 ≤ s * (d.b - d.a)) :
    (Weights.step (-s * (n * d.a)) (s * (n * d.b)) t).HasBoundedMoments₂ q L (n * (d.η * d.b)) := by
  obtain ⟨⟨η0, -⟩, f₁, f₂, f₃⟩ := And.intro d.pos fits
  rify at η0 f₁ f₂ f₃ eq L2
  have total : -s * (n * d.a) + s * (n * d.b) = |(d.q : ℝ)| * (n * (d.η * d.b)) := by
    have := abs_of_nonneg pos
    rw [abs_mul, hs, show |(d.b - d.a : ℝ)| = |(d.q : ℝ)| * (d.η * d.b) by rw [← abs_of_nonneg (a := (d.η * d.b : ℝ)) (by positivity), ← abs_mul, d.eq]; congr 1; ring] at this
    linear_combination -n * this
  refine ⟨by positivity, fun j => ?_, by rw [Weights.sum_step, mul_one, mul_one, total, ← mul_assoc (L : ℝ)]; grw [← f₂, one_mul]⟩
  obtain _ | j := j
  · simp only [Weights.sum_step, pow_zero, mul_one, total]; rw [abs_of_nonneg (by positivity)]; grw [f₃, one_mul]
  rw [Weights.sum_step, eq, mul_div_cancel_right₀ _ (by positivity), Nat.cast_zero, zero_div, zero_pow j.succ_ne_zero, mul_zero, zero_add, mul_assoc, abs_mul, hs,
    abs_of_nonneg (by positivity), pow_succ]
  grw [pow_le_one₀ η0.le f₁ (n := j), ← one_le_two.trans L2, ← one_le_two.trans L2]; simp [mul_assoc, mul_comm (d.b : ℝ)]

theorem exists_step {d n} {x : Arrow (freeRingMonomialData r).𝒞} (L2 : 2 ≤ L) (fits : (seeds r L).Fits d) (h : (seeds r L).P d n x.hom) :
    ∀ᶠ q in fine, ∃ (μ : Type) (_ : Fintype μ) (c : _ → _ → Matrix μ μ _) (j : ℤ) (φ : Weights), φ.HasBoundedMoments₂ q L (n * (d.η * d.b)) ∧
      φ.sum (fun _ => 1) ≤ card μ ∧      card μ ≤ (r + 1) * L * (n * (d.η * d.b)) ∧ (∀ i j, Forms (2 * (width r L * q)) (c i j)) ∧
      ∀ g : Ground r, ∃ (F : g.Mod ⥤ g.Mod) (_ : F.Additive), Nonempty (Local g.z F (width r L * q) c) ∧ (∀ [BigLength g.R], Counts g.z F (width r L * q) φ) ∧
        ∀ [BigLength g.R] {𝔸 : Axes g.𝒜 r} {e : Divisible 𝔸} (k : Choice e), g.z.NoZero 𝔸 → g.z.h = e.deg q⁻¹ → AtLevel q k.x g.z.x →
          Realises 𝔸 F j ((k.action g.R).cone · x) := by
  classical
  obtain ⟨α, β, _, _, u, v, a, b, h⟩ := h
  obtain ⟨η0, -⟩ := d.pos
  filter_upwards [eventually_nat η0, eventually_all.2 fun i => eventually_all.2 fun j => eventually_level (entries (u.inv ≫ x.hom ≫ v.hom) j i),
    show ∀ᶠ q in fine, 0 < q from eventually_map.2 (.of_forall Nat.factorial_pos)] with q ht ev q0
  obtain ⟨t, eq⟩ := ht
  specialize h q t eq
  have deep : (⌊r * L / d.η⌋₊ + 1) * t ≤ (r * L + 1) * q := by
    qify; grw [Nat.floor_le (by positivity), eq, ← mul_assoc, add_one_mul, div_mul_cancel₀ _ η0.ne', fits.1]
  generalize ⌊r * L / d.η⌋₊ = k at *
  have l₀ : t ≤ q := by qify; grw [eq, fits.1, one_mul]
  have l₁ : t ≤ (r + 1) ^ 2 * (k + 1) * t := Nat.le_mul_of_pos_left _ (by positivity)
  have l₂ : (r + 1) * (k + 1) * t ≤ (r + 1) ^ 2 * (k + 1) * t := by gcongr; exact Nat.le_self_pow two_ne_zero _
  have l₃ : (r + 1) ^ 2 * (k + 1) * t + t ≤ width r L * q := by grw [mul_assoc, deep, l₀, width]; linarith
  have size : |(card α - card β : ℚ)| * (r + 1) ≤ (r + 1) * L * (n * (d.η * d.b)) := by
    have : (d.a : ℚ) = (1 - d.η * d.q) * d.b := mod_cast d.eq
    rw [show (card α - card β : ℚ) = -d.q * (n * (d.η * d.b)) by simp [a, b, this]; ring, abs_mul, abs_neg, abs_of_nonneg (a := (n : ℚ) * _) (by positivity)]
    grw [fits.2.2]; linarith
  obtain l | l := le_or_gt d.b d.a
  · obtain ⟨μ, _, le, ⟨P⟩⟩ := (h.1 l).splitting (A := width r L * q) (E' := width r L * q) l₁ (by omega) (by omega)
    refine ⟨μ, ‹_›, _, 1, .step (card α) (-card β) t, by simpa [a, b] using weights_step_fair (n := n) (s := -1) fits L2 eq q0 (by simp) (by simpa using l),
      by rw [Weights.sum_step]; rify at le; nlinarith only [le, r.cast_nonneg (α := ℝ), (card μ).cast_nonneg (α := ℝ)],
      by grw [← size, ← le_abs_self]; qify at le; linarith, fun _ _ => ((P.hb _).mul (P.hs _)).cast, fun g =>
      ⟨_, inferInstance, ⟨P.ker g.R g.z (mul_pos (Nat.succ_pos _) q0)⟩, P.counts_ker (mul_pos (Nat.succ_pos _) q0), fun k no e lev => realises_cone g k u v q0 eq e fun y a b c => ?_⟩⟩
    exact P.realises_ker y a b (fun i j => (c i j).trans (ev i j _ _ _ lev)) no
  obtain ⟨A, hA⟩ := Nat.exists_eq_add_of_le' (Nat.le_of_add_left_le l₃)
  obtain ⟨μ, _, le, ⟨P⟩⟩ := (h.2 l).splitting (A := A) (E' := A + 2 * t) l₁ (by omega) (by omega)
  rw [hA]
  refine ⟨μ, ‹_›, _, 0, .step (-card α) (card β) t, by simpa [a, b] using weights_step_fair (n := n) (s := 1) fits L2 eq q0 (by simp) (by simpa using l.le),
    by rw [Weights.sum_step]; rify at le; nlinarith only [le, r.cast_nonneg (α := ℝ), (card μ).cast_nonneg (α := ℝ)],
    by grw [← size, ← neg_le_abs]; qify at le; linarith, fun _ _ => ((P.hs _).transpose.mul (P.hb _).transpose).cast, fun g =>
    ⟨_, inferInstance, ⟨P.coker g.R g.z⟩, P.counts_coker, fun k no e lev => realises_cone g k u v q0 eq e fun y a b c => ?_⟩⟩
  exact P.realises_coker y a b (fun i j => (c i j).trans (ev i j _ _ _ lev)) no

theorem Seeds.Made.exists_local {V N} (h : (seeds r L).Made l V N) (L2 : 2 ≤ L) :
    ∀ᶠ q in fine, ∃ (μ : Type) (_ : Fintype μ) (c : _ → _ → Matrix μ μ _) (j : ℤ) (φ : Weights), φ.HasBoundedMoments₂ q (2 * L ^ l) N ∧ φ.sum (fun _ => 1) ≤ card μ ∧
      card μ ≤ ((r + 1) * L) ^ l * N ∧ (∀ i j, Forms (2 * (l * width r L * q)) (c i j)) ∧
      ∀ g : Ground r, ∃ (F : g.Mod ⥤ g.Mod) (_ : F.Additive), Nonempty (Local g.z F (l * width r L * q) c) ∧ (∀ [BigLength g.R], Counts g.z F (l * width r L * q) φ) ∧
        ∀ [BigLength g.R] {𝔸 : Axes g.𝒜 r} {e : Divisible 𝔸} (k : Choice e), g.z.NoZero 𝔸 → g.z.h = e.deg q⁻¹ → AtLevel q k.x g.z.x →
          Realises 𝔸 F j ((k.action g.R).apply V) := by
  induction h with
  | nil => exact .of_forall fun q => ⟨Unit, inferInstance, fun _ _ => 1, 0, .one,
      ⟨by simp, fun j => by cases j <;> simp, by simp⟩, by simp, by simp, fun _ _ => Forms.one.cast, fun g =>
      ⟨𝟭 _, inferInstance, by rw [zero_mul, zero_mul]; exact ⟨.id⟩, .id, fun _ _ _ _ => ⟨fun e => ⟨e ≪≫ ((shiftFunctorZero _ ℤ).app _).symm⟩⟩⟩⟩
  | @cons l V N d n x _ fits h ih =>
  filter_upwards [exists_step L2 fits h, ih] with q ⟨μ, _, c, j, φ, fair, big, le, forms, h⟩ ⟨ν, _, c', j', ψ, obj77, big', le', forms', h'⟩
  rw [show (l + 1) * width r L * q = width r L * q + l * width r L * q by ring]
  refine ⟨ν × μ, inferInstance, fun i j => .kronecker (c' i j) (c i j), j' + j, φ.comp ψ,
    by simpa only [mul_assoc, pow_succ] using fair.comp obj77 (mod_cast L2) (le_mul_of_one_le_right zero_le_two (one_le_pow₀ (mod_cast one_le_two.trans L2))),
    by rw [card_prod, Nat.cast_mul, Weights.sum_comp]; exact le_trans (by simp [Weights.sum, Finset.sum_mul]) (mul_le_mul big' big
      (nonneg_of_mul_nonneg_right (fair.1.trans fair.3) (by positivity)) (by simp)),
    ?_, fun i j a b => by rw [mul_add, add_comm (2 * _)]; exact (forms' i j _ _).mul (forms i j _ _), fun g => ?_⟩
  · replace le : (card μ : ℝ) ≤ (r + 1) * L * (n * (d.η * d.b)) := mod_cast le
    rw [card_prod, Nat.cast_mul]; exact (mul_le_mul le' le (by simp) (le_trans (by simp) le')).trans_eq (by ring)
  obtain ⟨⟨F, _, ⟨a⟩, u, h⟩, F', _, ⟨b⟩, v, h'⟩ := And.intro (h g) (h' g)
  refine ⟨F ⋙ F', inferInstance, ⟨a.comp b forms⟩, u.comp a v, fun {_ 𝔸 _} k no e lev => ⟨fun {X K} i => ?_⟩⟩
  obtain ⟨i⟩ := (h k no e lev).iso i
  obtain ⟨i⟩ := (h' k no e lev).iso (X := ((k.action g.R).cone X x)⟦-j⟧) (FinPart.shiftIso .. ≪≫ (shiftFunctor _ _).mapIso i ≪≫ shiftShiftNeg ..)
  exact ⟨(isFin _).ι.mapIso (((k.action g.R).congr V (shiftNegShift ((k.action g.R).cone X x) j).symm).some ≪≫ ((k.action g.R).shift V _ j).some) ≪≫ FinPart.shiftIso .. ≪≫
    (shiftFunctor _ _).mapIso i ≪≫ (shiftAdd ..).symm⟩

theorem exists_lens [NeZero r] (moment : ∀ s : Scale r, 0 < ∑ n, (s.coef n).im * n.1) : ∃ K > 0, ∃ κ > 0, ∃ (C C' : ℝ) (w : ℕ), 0 < w ∧ ∀ ε > 0,
    ∃ q > 0, ∃ N > 0, ∃ (μ : Type) (_ : Fintype μ) (c : _ → _ → Matrix μ μ _) (φ : Weights), φ.HasBoundedMoments₂ q C' (κ * N) ∧ φ.sum (fun _ => 1) ≤ card μ ∧
      card μ ≤ C * N ∧ (∀ i j, Forms (2 * (w * q)) (c i j)) ∧
      ∀ g : Ground r, ∃ (F : g.Mod ⥤ g.Mod) (_ : F.Additive), Nonempty (Local g.z F (w * q) c) ∧ (∀ [BigLength g.R], Counts g.z F (w * q) φ) ∧
        ∀ [BigLength g.R] [Algebra ℚ g.R] {𝔸 : Axes g.𝒜 r} (l : Ordinary.Levels 𝔸), l.g = 1 → g.z.NoZero 𝔸 → g.z.h = l.deg (q : ℚ)⁻¹ →
          ∃ (_ : Derives 𝔸 𝔸 F) (τ : Stability (l.divisible.setting g.R one_pos).D) (j : ℤ), Regular.Good τ (Ordinary.ideal r) K ∧
            (∀ X : 𝔸.Mod g.R, isFin _ ((derive 𝔸 𝔸 F).obj X.obj)) ∧ Ordinary.Computes τ 0 ε fun X : 𝔸.Mod g.R => (((derive 𝔸 𝔸 F).obj X.obj).hl 0 j).toReal / N := by
  obtain ⟨K₀, K0, ref⟩ := Ordinary.exists_reference r
  have m : |(-0 : ℝ)| < π / 2 := by simpa using pi_pos
  obtain ⟨L, L2, big⟩ := ((eventually_ge_atTop 2).and <| tendsto_natCast_atTop_atTop.eventually <| (Set.finite_Iio (4 * (r + 1))).eventually_all.2 fun k _ =>
    letI x := |((Ordinary.exists_turned_roots r m).choose.γ k 1).re|; (eventually_ge_atTop (x + 1)).and (eventually_ge_atTop (2 / x))).exists
  have L1 : 1 ≤ L := by omega
  have inv : (L : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (mod_cast L1)
  have fits : (seeds r L).Covers r m (L : ℝ)⁻¹ := fun d ⟨a, k, lt, b⟩ => by
    generalize (Ordinary.exists_turned_roots r m).choose = R at *
    obtain ⟨u, v⟩ := big k lt
    rw [div_le_iff₀ (abs_pos.2 fun z => R.ne k 1 (Complex.ext z (R.one k)))] at v
    replace b := abs_lt.1 ((abs_abs_sub_abs_le_abs_sub ..).trans_lt b)
    have := mul_inv_cancel₀ (show (L : ℝ) ≠ 0 by positivity)
    refine ⟨?_, ?_, ?_⟩ <;> rify <;> nlinarith [L.cast_nonneg (α := ℝ)]
  refine ⟨K₀, K0, _, weight_pos (r := r) m, ((r + 1) * L) ^ (4 * (r + 1)) * weight r m, 2 * L ^ (4 * (r + 1)), 4 * (r + 1) * width r L, by unfold width; positivity, fun ε pos => ?_⟩
  obtain ⟨δ, δ0, main⟩ := ((seeds r L).exists_computes m (by positivity) fits pos K0).exists_gt
  obtain ⟨e, e0, le⟩ := exists_pos_rat_lt δ0
  obtain ⟨δ', p', ref⟩ := ref δ δ0
  obtain ⟨z, near, adm, K, Kp, W, W0, base⟩ := exists_base moment (lt_min δ0 p') {e} (by simpa)
  obtain ⟨ξ, ξ0, _, ref⟩ := ref z (lt_min_iff.1 near).2 K Kp
  obtain ⟨V, N, N0, made, main⟩ := main e ((abs_of_pos (mod_cast e0)).trans_le le.le) (fun _ => z) (fun _ => (lt_min_iff.1 near).1) (fun _ => adm) K Kp ξ ξ0 W W0
  obtain ⟨q, μ, _, c, j, φ, fair, large, size, forms, h⟩ := (eventually_map.1 (made.exists_local L2)).exists
  have q0 := q.factorial_pos
  generalize q.factorial = q at *
  refine ⟨q, q0, N, N0, μ, ‹_›, c, φ, fair, large, by rwa [mul_assoc], forms, fun g => ?_⟩
  obtain ⟨F, _, loc, counts, h⟩ := h g
  refine ⟨F, ‹_›, loc, counts, fun {_ _ 𝔸} l one no deg => ?_⟩
  have this (a : {a : ℚ // 0 < a}) : ∃ x : _ → Subring.center g.B, (∀ i, (x i).1 ∈ g.𝒜 (l.deg a)) ∧ 𝔸.NoZero (.range fun i => (x i).1) ∧ ∀ t : ℕ, t = a.1 * q → ∀ i, x i = g.z.x i ^ t := by
    by_cases! k : ∀ t : ℕ, t ≠ a.1 * q; exact (l.divisible.sections a a.2).imp fun _ h => ⟨h.1, h.2, fun t e => (k t e).elim⟩
    obtain ⟨t, e⟩ := k
    exact ⟨(g.z.x · ^ t), fun i => by simpa [deg, ← map_nsmul, e, q0.ne'] using g.z.pow_mem i t, fun j =>
      Summit.Model.pow_mem_trans (fun i y => (Subring.mem_center_iff.1 (g.z.x i).2 y).symm) (𝔸.central j) (no j) fun i => ⟨t, Ideal.subset_span ⟨i, rfl⟩⟩,
      fun _ k _ => by rw [Nat.cast_injective (k.trans e.symm)]⟩
  choose x mem no' lev using this
  let k : Choice l.divisible := ⟨fun v => x v.1 v.2, fun _ => mem .., no'⟩
  replace h := h k no deg fun v t e => lev v.1 t e v.2
  have _ : Derives 𝔸 𝔸 F := (derives_iff ..).2 fun K o => Large.isZero_iff.2 fun a i => by
    obtain ⟨e⟩ := h.iso (X := ⟨_, (isFin _).prop_of_isZero o⟩) (.refl _)
    simpa using Large.isZero_iff.1 ((FinPart.isZero_iff.1 ((k.action g.R).isZero V (FinPart.isZero_iff.2 o))).of_iso e.symm) a (i - j)
  have iso (X : 𝔸.Mod g.R) : ((k.action g.R).apply V X).obj ≅ ((derive 𝔸 𝔸 F).obj X.obj)⟦j⟧ :=
    (h.iso X.obj.complexIso).some ≪≫ (shiftFunctor _ _).mapIso ((model 𝔸 𝔸 F).on X.obj.complexIso).symm
  obtain ⟨σ, good, sees⟩ := base l one g.R
  obtain ⟨τ, good', -, turns⟩ := ref _ σ good
  refine ⟨‹_›, τ, j, good', fun X => (isFin _).prop_of_iso (FinPart.shiftIso .. ≪≫ (shiftFunctor _ _).mapIso (iso X) ≪≫ shiftShiftNeg ..)
    (((k.action g.R).apply V X)⟦-j⟧).2, ?_⟩
  convert main _ (k.action g.R) _ σ τ true (Ordinary.hasKoszul _ _) (Ordinary.isLength_h₀ _) good (sees e (by simp)) good' turns using 3 with X
  rw [Ordinary.h₀, Large.cohomologyLength_congr₂ (iso X), Large.cohomologyLength_shift₂, zero_add]

end FormsAsCovers.Summit.Products.Spans
