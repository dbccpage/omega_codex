import Gln.GaussianModel.RankTwo.Multipliers.IdealMultipliers.Ideals
import Gln.GaussianModel.RankTwo.Multipliers.Nagata.NefProperty
import Gln.GaussianModel.RankTwo.TameSystems.Limit.UniformlyTameTerms
import Gln.GaussianModel.RankTwo.Multipliers.Balls.ErrorRules
import Gln.GaussianModel.RankTwo.Multipliers.Balls.SmallBall.Main

noncomputable section
namespace RankTwoForms.Label
open GaussianFoundations GaussianFoundations.Galois Maass Lin.Sub Surf SubsystemClass Algebraicity₂ Finset Filter Topology

variable {K N : Ground} {O : Origin K} {B : Ball} {u : ℕ → ℕ} {q : ℕ} {θ ε η Λ : ℝ} {Y : Type} [Finite Y]

theorem fixed_map (f : K.Hom N) {X} (x : K.S.Fixed X) : N.S.Fixed ((Fun.map f.emb).sysMap X) := by simpa using (f.change.ideal x.ideal).whole

theorem rational_pow {X} (x : K.S.Fixed X) (t : Tendsto u (hyperfilter ℕ) atTop) : (K.S.V.family.scale u).Rational fun n => X ^ u n :=
  (x.converges_pow (t := 1) t (tendsto_const_nhds.congr' ((t.eventually_gt_atTop 0).mono fun _ _ => (div_self (by positivity)).symm))).2.rational

variable (O B u) in
def HasSections (l : Fin q → ℕ) (θ : ℝ) (W : ℕ → Sys (Fun K.k)) : Prop := ∃ Z : ℕ → SubsystemClass (Fun (K.upow (tower q)).k), (K.upow _).OverSub Z ∧
  (∀ᶠ n in hyperfilter ℕ, (Z n).whole = (Fun.map (K.diag _).emb).sysMap (W n) ∧ 1 - θ ≤ (Z n).share) ∧ ∀ j, O.error (K.centres q j) B (l j • u) Z ≤ θ

theorem HasSections.exists_ideal {l : Fin q → ℕ} {W} (h : HasSections O B u l θ W) (f : ∀ᶠ n in hyperfilter ℕ, K.S.Fixed (W n)) :
    ∃ Z : ℕ → SubsystemClass (Fun (K.upow (tower q)).k), (∀ᶠ n in hyperfilter ℕ, (K.upow _).S.Ideal (Z n) ∧ (Z n).whole = (Fun.map (K.diag _).emb).sysMap (W n)) ∧
      ∀ j, O.error (K.centres q j) B (l j • u) Z ≤ 2 * θ := by
  obtain ⟨X, x, w, e⟩ := h
  obtain ⟨Z, z⟩ := ((x.and (w.and f)).mono fun n h => Label.exists_ideal (S := (K.upow _).S) ⟨h.1, h.2.1.1 ▸ fixed_map (K.diag _) h.2.2⟩).choice
  refine ⟨Z, by filter_upwards [z, w] with n z w using ⟨z.1, z.2.1.trans w.1⟩, fun j => ?_⟩
  have := le_of_tendsto_of_tendsto (O.tendsto_error (K.centres q j) B (l j • u) (X := Z) (z.mono fun _ h => h.1.isOver))
    ((O.tendsto_error (K.centres q j) B (l j • u) x).add_const θ) (by filter_upwards [z, w] with n z w using (z.2.2 _).trans (by linarith))
  linarith [e j]

theorem tendsto_smul_top {m : ℕ} (t : Tendsto u (hyperfilter ℕ) atTop) (p : 0 < m) : Tendsto (m • u) (hyperfilter ℕ) atTop :=
  tendsto_atTop_mono (fun _ => Nat.le_mul_of_pos_left _ p) t

theorem eventually_multiplied (h : O.Small B) (t : Tendsto u (hyperfilter ℕ) atTop) (i : K.Hom N) (s : Y → Fin q → ℕ) (one : ∀ y j, s y j ≤ 1) (y₀ : Y)
    {l p : ℕ} {W : ℕ → Sys (Fun N.k)} {C : ℝ} (l0 : 0 < l) (p0 : 0 < p) (θ0 : 0 ≤ θ) (e : 0 < ε) (r : (N.S.V.family.scale u).Rational W)
    (z : ∀ y, HasSections (O.map i) B u (fun j => l + s y j * p) (θ ^ 2) W)
    (w : ∀ᶠ n in hyperfilter ℕ, N.S.Fixed (W n) ∧ ‖N.S.cls (W n)‖ ≤ C * u n ∧ ∃ X μ, 1 ≤ μ ∧ μ ≤ Λ ∧
      letI V := (N.upow (tower q)).S.V; Absorbs V.const V.field η μ X ((Fun.map (N.diag _).emb).sysMap (W n))) :
    ∀ᶠ n in hyperfilter ℕ, ∃ A, Products A (fun j => O.ideal (K.centres q j) B (p * u n)) s ∧ Nonempty (Multiplied (i.upow _) A y₀ η Λ fun y =>
      A.cls (i.upow _) A.whole + (N.diag _).cl (N.S.cls (W n)) + (u n : ℝ) • ((2 * θ * √(O.weight B) * (q * (l + 2 * p)) + ε) • (1, 0) -
        (i.upow _).cl (∑ j, (l + s y₀ j * p + s y j * p : ℝ) • O.divisor (K.centres q j) B))) := by
  choose Z z err using fun y => (z y).exists_ideal (w.mono fun _ h => h.1)
  let I (n j) := O.ideal (K.centres q j) B (p * u n)
  obtain ⟨T, twisted⟩ := (((eventually_all.2 z).and w).mono fun n ⟨z, _, _, X, μ, lo, hi, x⟩ => exists_comm.1 <|
    exists_twisted (I := I n) (Z := (Z · n)) (i.upow _) s one y₀ (fun _ => O.isIdeal ..) (fun y => (z y).1) (fun y => (z y).2) x lo hi).choice
  have o (y) : (N.upow (tower q)).OverSub (T · y) := twisted.mono fun _ ⟨_, h⟩ => (h.2.2 y).1.isOver
  have oZ (y) : (N.upow (tower q)).OverSub (Z y) := (z y).mono fun _ h => h.1.isOver
  have oI (n j) := ((i.upow _).change.ideal (O.isIdeal (K.centres q j) B (p * u n))).isOver
  have prod (y y' j) : (O.map i).error (N.centres q j) B ((l + s y j * p + s y' j * p) • u) (fun n => Z y n * (i.upow _).subsystemClassMap (I n j) ^ s y' j) ≤ 2 * θ ^ 2 := by
    obtain c | c := Nat.le_one_iff_eq_zero_or_eq_one.1 (one y' j)
    · simpa only [c, zero_mul, add_zero, pow_zero, mul_one] using err y j
    rw [c, one_mul, add_smul]
    simp only [pow_one]
    refine ((h.map i).error_mul_le _ (tendsto_smul_top t (by omega)) (tendsto_smul_top t p0) (oZ y) (.of_forall (oI · j))).trans (max_le (err y j) ?_)
    rw [← O.error_restrict _ _ _ _ (.of_forall (oI · j)), ← Ground.centres_push, h.error_push _ (tendsto_smul_top t p0) _ (.of_forall fun _ => (O.isIdeal ..).isOver)]
    exact (h.error_ideal _ (tendsto_smul_top t p0)).trans_le (by positivity)
  let E := (O.map i).prod B.members
  have f : N.S.Fixed E := Origin.fixed_prod ..
  have whole (y) : ∀ᶠ n in hyperfilter ℕ, (T n y).whole = (Fun.map (N.diag _).emb).sysMap (W n * (E ^ u n) ^ (p * q)) := by
    filter_upwards [twisted] with n ⟨_, h⟩
    have this (j) : (Fun.map (i.upow (tower q)).emb).sysMap (I n j).whole = (Fun.map (N.diag _).emb).sysMap E ^ (p * u n) := by
      rw [← whole_eq_of_le (O.hamming_le_ideal ..), ← SitedFieldEmbedding.whole_subsystemMap, ← Origin.ham_map_centres, Origin.whole_hamming₃]; rfl
    simp only [(h.2.2 y).2.1, map_prod, this, prod_const, card_fin, map_mul, map_pow, ← pow_mul]
    ring_nf
  have key (y) := (h.map i).sum_divisor_le (f := N.diag _) (z := N.centres q) (m := fun j => l + s y₀ j * p + s y j * p) (X := (T · y)) (θ := 2 * θ) t (fun _ => rfl)
    (fun a b n => ((h.map i).dot_divisor_centres a b).trans (by simp [n])) ⟨o y, _, r.mul ((rational_pow f t).pow (p * q)), whole y⟩
    ⟨C + p * q * ‖N.S.cls E‖, by
      filter_upwards [whole y, w] with n a w
      have g := w.1.mul ((f.pow (u n)).pow (p * q))
      refine a ▸ ⟨fixed_map (N.diag _) g, ?_⟩
      grw [Balls.cls_map (N.diag _) g, norm_cl (N.diag _), cls_mul w.1 ((f.pow _).pow _), cls_pow (f.pow _), cls_pow f, norm_add_le, w.2.1]
      simp [norm_smul]
      linarith⟩ (by positivity) (fun j _ => by
      have lim (y y') := (O.map i).tendsto_error (N.centres q j) B ((l + s y j * p + s y' j * p) • u) ((oZ y).mono fun n h => h.mul ((oI n j).pow (s y' j)))
      have := le_of_tendsto_of_tendsto ((O.map i).tendsto_error (N.centres q j) B ((l + s y₀ j * p + s y j * p) • u) (o y)) ((lim y y₀).add (lim y₀ y))
        (twisted.mono fun _ ⟨_, h⟩ => by rw [add_right_comm l (s y j * p)]; exact (h.2.2 y).2.2 j _)
      linarith [prod y y₀ j, prod y₀ y j])
    (tendsto_const_nhds.congr' (twisted.mono fun _ ⟨_, h⟩ => (h.2.2 y).1.share.symm)) e
  filter_upwards [twisted, eventually_all.2 key, w] with n ⟨A, a, ⟨m⟩, k⟩ key w
  refine ⟨A, a, ⟨m.mono fun y => ?_⟩⟩
  have sum : ∑ j, ((l + s y₀ j * p + s y j * p : ℕ) : ℝ) ≤ q * (l + 2 * p) := by
    grw [one, one]; simp; linarith
  have c : (N.upow _).S.cls (T n y).whole = (N.diag _).cl (N.S.cls (W n)) + A.cls (i.upow _) A.whole := by
    rw [(k y).2.1, ← a.whole, Ideals.cls, cls_mul (fixed_map _ w.1) (fixed_map _ A.fixed), Balls.cls_map _ w.1, Balls.cls_map _ A.fixed]
  refine ((key y).add (((N.upow _).S.nef_rulings zero_le_one).smul (mul_nonneg (show 0 ≤ 2 * θ * √(O.weight B) * u n by positivity) (sub_nonneg.2 sum))).nonneg).congr ?_
  simp only [c, h.proper.weight_map, h.divisor_centres, map_sum, map_smul]
  push_cast
  module

end RankTwoForms.Label
