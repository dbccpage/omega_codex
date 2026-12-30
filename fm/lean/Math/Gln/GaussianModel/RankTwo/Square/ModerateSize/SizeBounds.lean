import Gln.GaussianModel.RankTwo.Square.ModerateSize.GenericLeg
import Gln.GaussianModel.RankTwo.Square.ModerateSize.Defs

noncomputable section
namespace RankTwoForms.Square
open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Integers GaussianFoundations.Places Moderate Lin.Sub Filter Topology Set Real

attribute [local irreducible] drift taylor

variable {L : Lin} [World L] [Sheaves L] [Places L] {ι κ : Type} [Finite ι] [Finite κ] {Θ : Integers.Theta L} {Q : Square Θ} [Q.Crossings]
  {P P' : SubField L} {A B : Posn → L.Sub ι} {X U : L.Sub ι} {ε η H G ℓ h : ℝ} {t : Posn} {F : Q.Factor}

namespace Sized

theorem pos (a : Q.Sized P ε H A) : 0 < H := one_pos.trans_le a.one_le

theorem nonneg (a : Q.Sized P ε H A) : 0 ≤ ε := dist_nonneg.trans (a.dist_le (s := (log H, 0)) (t := (log H, 0)) (le_exp_log H) (by simpa using a.pos.le))

theorem of_ht (a : Q.IsFn P A) (c : Continuous A) (o : 1 ≤ H) (k : ∀ t, P (A t) ∧ Bdl (A t) ∧ ht (A t) ≤ H / 2 + H / 2 * exp t.1)
    (d : ∀ {s t : Posn}, H ≤ exp t.1 → ‖s - t‖ ≤ H⁻¹ → dist (A s) (A t) ≤ ε) (r : ∀ {t : Posn}, H ≤ exp t.1 → Q.drift H⁻¹ A t ≤ ε) : Q.Sized P ε H A :=
  ⟨a, (BoundedAtBothEndsCost.of_ht k).mono (by linarith) (by linarith), c, o, fun {t} l =>
    ⟨A t, (k t).1, (k t).2.1, d l (by simpa using zero_le_one.trans o), (k t).2.2.trans (by nlinarith)⟩, d, r⟩

protected theorem perm (a : Q.Sized P ε H A) (l : Θ.field ≤ P) (g) : Q.Sized P ε H fun t => perm g (A t) :=
  ⟨a.isFn.perm g, a.costs.perm g, (perm g).continuous.comp a.continuous, a.one_le, fun h => (a.low h).perm g,
    fun h k => by simpa using a.dist_le h k, fun h => (drift_perm ..).trans_le (a.drift_le h)⟩

theorem field (a : Q.Sized P ε H A) (l : P ≤ P') : Q.Sized P' ε H A :=
  { a with isFn := a.isFn.mono l, costs := a.costs.field l, low := fun h => (a.low h).field l }

theorem toTop (a : Q.Sized P ε H A) : Q.Sized ⊤ ε H A := a.field le_top

variable [Q.Taylor]

theorem mono (a : Q.Sized P ε H A) (e : ε ≤ η) (l : H ≤ G) : Q.Sized P η G A :=
  have i := inv_anti₀ a.pos l
  ⟨a.isFn, a.costs.mono l l, a.continuous, a.one_le.trans l, fun h => (a.low (l.trans h)).mono e (by gcongr),
    fun h k => (a.dist_le (l.trans h) (k.trans i)).trans e,
    fun h => ((drift_mono a.isFn (inv_pos.2 (a.pos.trans_le l)) i _).trans (a.drift_le (l.trans h))).trans e⟩

theorem const (l : Θ.field ≤ P) (m : P X) (b : Bdl X) (h : ht X ≤ H) (o : 1 ≤ H) : Q.Sized P 0 H fun _ => X :=
  ⟨.const m, (BoundedAtBothEndsCost.const m b).mono h (by linarith), continuous_const, o, fun k => (low_self m b).mono le_rfl (by nlinarith), by simp,
    fun _ => le_of_tendsto' (lim_drift (isFn_const X) (by positivity) _) (by simp)⟩

theorem prod {B : Posn → L.Sub κ} (a : Q.Sized P ε H A) (b : Q.Sized P η G B) (l : Θ.field ≤ P) : Q.Sized P (ε + η) (H + G) fun t => (A t).prod (B t) := by
  have := a.pos; have := b.pos
  have a' := a.mono le_rfl (G := H + G) (by linarith); have b' := b.mono le_rfl (G := H + G) (by linarith)
  refine ⟨a.isFn.prod b.isFn, a.costs.prod b.costs, by have := a.continuous; have := b.continuous; fun_prop, a'.one_le, fun {t} h => ?_, fun h k => ?_, fun h => ?_⟩
  · rw [add_mul]; exact ((a.low (t := t) (by linarith)).comap .fst).inf ((b.low (t := t) (by linarith)).comap .snd)
  · grw [dist_prod, a'.dist_le h k, b'.dist_le h k]
  · grw [drift_prod a.isFn (by positivity) b.isFn, a'.drift_le h, b'.drift_le h]

theorem op (a : Q.Sized P ε H A) {f : L.Sub ι → L.Sub κ} (N : L.Sub ι) (fn : Q.IsFn P fun t => f (A t)) (lip : ∀ X Y, dist (f X) (f Y) ≤ dist X Y)
    (low : ∀ {η h X}, Low P η h X → Low P η h (f X)) (l : H ≤ G) (e : 0 ≤ η) (gen : ∀ t : Posn, G ≤ exp t.1 → |exc (A t) N - genericExcess A fun _ => N| ≤ η)
    (k : ∀ x θ, ∃ g : _ → _, (∀ X Y, dist (g X) (g Y) ≤ dist X Y) ∧
      ∀ X, dist (Q.red x θ (f X)) (g (Q.red x θ X)) = exc X N - exc (Q.red x θ X) (Q.red x θ N)) : Q.Sized P (2 * ε + η) G fun t => f (A t) := by
  have b := a.mono (η := 2 * ε + η) (by linarith [a.nonneg]) l
  refine ⟨fn, fun η e => (b.costs η e).imp (·.mono fun _ => low) (·.mono fun _ => low), (LipschitzWith.mk_one lip).continuous.comp a.continuous, b.one_le,
    fun h => low (b.low h), fun h k => (lip ..).trans (b.dist_le h k), fun {t} h => ?_⟩
  have p := inv_pos.2 b.pos
  have := le_of_tendsto_of_tendsto' (lim_drift fn p t) ((((lim_genericExcess a.isFn (isFn_const N) t).add_const (exc (A t) N))).add
    (((lim_drift a.isFn p t).sub (lim_const Q (mul_pos p (exp_pos t.1)) (A t) N)).const_mul 2)) fun x => by
    obtain ⟨g, i, j⟩ := k x (G⁻¹ * exp t.1)
    generalize Q.red x (G⁻¹ * exp t.1) = r, A (t + x.1.frob) = Y at *
    grw [dist_triangle4 _ (g (r Y)) (g (r (A t))), j, dist_comm _ (r (f _)), j, i]
    linarith [excess_triangle₄ (r (A t)) (r Y) (r N), excess_le_dist₂ (r (A t)) (r Y), dist_comm (r Y) (r (A t))]
  linarith [(a.mono le_rfl l).drift_le h, abs_le.1 (gen t h)]

variable [Q.Kernels] [Q.FarImages]

theorem jets_le (a : Q.Sized P ε H A) (o : ∀ t, On F.sitesᶜ (A t)) (u : F.Follows η U A) (late : H ≤ exp t.1) (l : ℓ ∈ Ioc 0 (volOf H⁻¹)) (p : h ∈ Ioc 0 H⁻¹) (two : 2 ≤ H) :
    F.jets (strip t ℓ h) U (A t) ≤ η + 2 * ε := by
  have := a.continuous; have := continuous_drift a.isFn p.1 this
  have side := (sideOf_le_iff (p.1.le.trans p.2)).2 l.2
  grw [jets_le_mean a.isFn a.continuous o (o t) u ⟨l.1, side.trans (inv_anti₀ two_pos two)⟩ p.1,
    mean_mono (g := fun _ => 2 * ε) l.1 t fun σ m => ?_, mean_const l.1]
  grw [drift_mono a.isFn p.1 p.2, a.drift_le (late.trans (exp_le_exp.2 m.1)), excess_le_dist₂, a.dist_le late (m.2.trans side), two_mul]

variable (Q) [Q.Interpolation]

theorem generic : ∃ C : ℕ, ∀ {ι : Type} [Finite ι] {A B : Posn → L.Sub ι} {ε H} {t : Posn}, Q.Sized ⊤ ε H A → Q.Sized ⊤ ε H B → Nat.card ι + 2 ≤ H → H⁻¹ ≤ ε →
    H ^ C ≤ exp t.1 → |exc (A t) (B t) - genericExcess A B| ≤ C * ε := by
  obtain ⟨C, k⟩ := Moderate.generic (Q := Q)
  refine ⟨(boxDim + 1) * C + 3, fun {ι _ A B ε H t} a b card small late => ?_⟩
  have o := a.one_le; have p := inv_pos.2 a.pos
  have e : H ≤ exp t.1 := (le_self_pow₀ o (by simp)).trans late
  have big : H ≤ H ^ boxDim := le_self_pow₀ o (by simp)
  have a' := a.mono le_rfl big; have b' := b.mono le_rfl big; have q := inv_pos.2 a'.pos
  have side := sideOf_le_inv o le_rfl le_rfl
  have i := k ι A B _ H⁻¹ _ t a.isFn b.isFn a'.costs b'.costs a.continuous b.continuous p (inv_mul_le_one_of_le₀ card a.pos.le) q (side.trans (inv_anti₀ two_pos (le_trans (by simp) card)))
    (by simp) (by grw [← late, div_inv_eq_mul, ← pow_succ, ← pow_mul]; exact pow_le_pow_right₀ o (Nat.le_add_right ..))
  generalize H ^ boxDim = G at *
  have ka := a.continuous; have kb := b.continuous; have := continuous_drift a.isFn q ka; have := continuous_drift b.isFn q kb
  rw [integral_eq_mean q, integral_eq_mean q, mul_left_comm, ← mul_add, mul_le_mul_iff_right₀ q] at i
  have u := mean_mono (f := fun σ => Q.drift G⁻¹ A σ + Q.drift G⁻¹ B σ) (g := fun _ => ε + ε) q t fun σ m => by
    have l := e.trans (exp_le_exp.2 m.1)
    grw [drift_mono a.isFn q (inv_anti₀ a.pos big), drift_mono b.isFn q (inv_anti₀ a.pos big), a.drift_le l, b.drift_le l]
  have v := mean_mono (f := fun _ => |exc (A t) (B t) - genericExcess A B| - 2 * ε) (g := fun σ => |exc (A σ) (B σ) - genericExcess A B|) q t fun σ m => by
    have d := m.2.trans side
    grw [abs_sub_le _ (exc (A σ) (B σ)), abs_sub_comm, abs_excess_sub_le₅, a.dist_le e d, b.dist_le e d]; linarith
  grw [u, ← v, mean_const q, mean_const q] at i; have := a.nonneg
  have := mul_le_mul_of_nonneg_right two_le_boxDim (show 0 ≤ C * ε by positivity); generalize boxDim = D at this; push_cast; linarith [show 0 ≤ C * ε by positivity]

theorem closed : ∃ C : ℕ, ∀ {ι κ : Type} [Finite ι] [Finite κ] {P} {A : Posn → L.Sub ι} {ε H}, Θ.field ≤ P → Q.Sized P ε H A → Nat.card ι + 2 ≤ H → H⁻¹ ≤ ε →
    (∀ f : Mat ι κ, Q.Sized P (C * ε) (H ^ C) fun t => (A t).map f) ∧ ∀ f : Mat κ ι, Q.Sized P (C * ε) (H ^ C) fun t => (A t).comap f := by
  obtain ⟨C, k⟩ := generic Q
  refine ⟨2 + C, fun {ι κ _ _ P A ε H} l a card small => ?_⟩
  have o := a.one_le; have := a.nonneg
  have gen {N : L.Sub ι} (n : Neutral N) (t : Posn) (h : H ^ (2 + C) ≤ exp t.1) :=
    k a.toTop ((const le_top (by simp) n.1 (by linarith [n.2]) o).mono a.nonneg le_rfl) card small (le_trans (by gcongr; omega) h)
  push_cast; rw [add_mul]
  refine ⟨fun f => a.op (ker f) (a.isFn.map f) (dist_map_le f) (·.map f) (le_self_pow₀ o (by simp)) (by positivity) (gen (Class.comap _ (Class.bot _)))
    fun x θ => ⟨_, dist_map_le f, fun X => ?_⟩, fun f => a.op (.map f ⊤) (a.isFn.comap f) (dist_comap_le f) (·.comap f) (le_self_pow₀ o (by simp))
    (by positivity) (gen (by in_class)) fun x θ => ⟨_, dist_comap_le f, fun X => ?_⟩⟩
  · rw [dist_comm, dist_of_le (Lax.map_le ..), Spec.rk_eq, exc_ker_eq_rk_map, Lin.Sub.ker, Motives.redAt_comap _ (Class.bot _), Lax.map_bot, ← exc_ker_eq_rk_map (Q.red x θ X)]
  · rw [dist_of_le (Lax.comap_le ..), Spec.rk_eq, rk_comap, rk_comap, excess_swap₂ X, excess_swap₂ _ (Q.red x θ X), Spec.rk_eq, Spec.rk_eq,
      Motives.redAt_map _ (Class.top _), Lax.map_top]; ring

theorem agrees : ∃ C : ℕ, ∀ {ι : Type} [Finite ι] {A B : Posn → L.Sub ι} {ε h}, Q.Sized ⊤ ε (exp h) A → Q.Sized ⊤ ε (exp h) B → Nat.card ι + 2 ≤ exp h →
    (exp h)⁻¹ ≤ ε → Q.Save (exp h ^ C) (Q.Agrees (12 * ε) h (h + 1) A B) := by
  obtain ⟨C, k⟩ := save_mean Q
  refine (exists_pow fun H => (5 * H * (3 * H)) ^ boxDim * ((H * H ^ 3 + 1) * ((3 * H) ^ boxDim) ^ C)).imp fun D hD ι _ A B ε h a b card small => ?_
  have z : 0 ≤ h := one_le_exp_iff.1 a.one_le
  have lt := add_one_le_exp h
  generalize e : exp h = H at *
  have o := a.one_le; have p := inv_pos.2 a.pos; have p1 := inv_le_one_of_one_le₀ o
  have side := sideOf_le_inv (H := 3 * H) (by linarith) le_rfl le_rfl
  have big : 3 * H ≤ (3 * H) ^ boxDim := le_self_pow₀ (by linarith) (by simp)
  replace hD := hD H (le_trans (by simp) card)
  generalize (3 * H) ^ boxDim = G at side big hD
  have le : H ≤ G := by linarith
  have pG := a.pos.trans_le le; have q := inv_pos.2 pG; have ge := inv_anti₀ a.pos le
  obtain ⟨s, cs, ms, ns⟩ := Posn.exists_net (R := h + 1) (δ := (3 * H)⁻¹) (by linarith) (by positivity) (inv_le_one_of_one_le₀ (by linarith))
  obtain ⟨u, cu, mu, nu⟩ := exists_net (R := H - H⁻¹) (M := H ^ 3) (by linarith) (by positivity) H⁻¹
  rw [add_sub_cancel] at mu nu
  refine (Save.all fun ξ i => Save.all fun θ j => k (ξ := ξ) a.isFn b.isFn (a.costs.mono le le) (b.costs.mono le le) a.continuous b.continuous (card.trans le)
    (Icc_subset_Icc ge le (mu θ j)) ⟨le_rfl, side.trans (inv_anti₀ two_pos (by linarith))⟩ (by grw [ms ξ i, exp_add, e, exp_one_lt_three]; linarith)).mono
    (le_trans (by grw [cs, div_inv_eq_mul, lt, cu, sub_le_self _ p.le]) hD) fun x r k σ late θ pθ hσ hθ => ?_
  rw [abs_le] at hθ
  obtain ⟨ξ, i, near⟩ := ns (σ - x.1.frob) (hσ.trans (by simp))
  have close (y) (m : y ∈ nearBox ξ G⁻¹) : ‖y + x.1.frob - σ‖ ≤ H⁻¹ := by
    grw [← sub_sub_eq_add_sub, norm_sub_le_norm_sub_add_norm_sub _ ξ, m.2, side, ← dist_eq_norm', near, mul_inv]; linarith
  obtain ⟨τ, j, lo, hi⟩ := nu θ ⟨by rw [← e, ← exp_neg, ← le_log_iff_exp_le pθ]; exact hθ.1, e ▸ (log_le_iff_le_exp pθ).1 hθ.2⟩
  have pτ := p.trans_le (mu τ j).1
  have depth (x) (X Y : L.Sub ι) : Q.reductionRankModulo x θ X Y - Q.reductionRankModulo x τ X Y ∈ Icc 0 H⁻¹ := ⟨sub_nonneg.2 (Q.reductionRankModulo_mono_depth _ _ lo), by
    grw [Q.reductionRankModulo_le_add_depth X Y pτ.le pθ, add_sub_cancel_left, abs_of_nonneg (by linarith), show θ - τ ≤ (H ^ 3)⁻¹ by linarith, ← (mu τ j).1.trans lo,
      excess_le_rk₂, rk_le_card, show Nat.card ι ≤ H by linarith]
    · field_simp; rfl
    all_goals simp⟩
  have v := isClosed_Icc.mem_of_tendsto ((lim_reductionRankModulo a.isFn b.isFn pθ (σ - x.1.frob)).sub (lim_reductionRankModulo a.isFn b.isFn pτ (σ - x.1.frob))) (.of_forall fun _ => depth ..)
  have w := abs_mean_sub (g := fun y => Q.reductionRankModulo x τ (A (y + x.1.frob)) (B (y + x.1.frob)) - Q.taylor τ y A B) (ξ := ξ) (ε := ε + ε + (ε + ε))
    (c := Q.reductionRankModulo x τ (A σ) (B σ) - Q.taylor τ (σ - x.1.frob) A B) q
    (.fun_sub (by have := a.continuous; have := b.continuous; fun_prop) (continuous_taylor a.isFn b.isFn pτ)) fun y m => by
    have d {s t : Posn} (e : s - t = y + x.1.frob - σ) (l : h ≤ t.1) : dist (A s) (A t) + dist (B s) (B t) ≤ ε + ε :=
      have l := ‹exp h = H› ▸ exp_le_exp.2 l
      have d : ‖s - t‖ ≤ H⁻¹ := e ▸ close y m
      add_le_add (a.dist_le l d) (b.dist_le l d)
    grw [sub_sub_sub_comm, abs_sub, Q.abs_reductionRankModulo_sub_le, d rfl (by linarith), abs_taylor_sub a.isFn b.isFn a.isFn b.isFn pτ
      ((Posn.eventually_ge_atTop (2 * h)).mono fun s _ => d (by abel) (show _ ≤ σ.1 - log x.1 + s.1 by linarith [abs_le.1 hσ]))]
  have := continuous_drift a.isFn q a.continuous; have := continuous_drift b.isFn q b.continuous
  have d := (mean_mono (f := fun y => Q.drift G⁻¹ A (y + x.1.frob) + Q.drift G⁻¹ B (y + x.1.frob)) (g := fun _ => ε + ε) q ξ fun y m => by
    have l : H ≤ exp (y + x.1.frob).1 := e ▸ exp_le_exp.2 (by linarith [abs_le.1 ((Posn.abs_fst_le _).trans (close y m)), Prod.fst_sub (y + x.1.frob) σ])
    grw [drift_mono a.isFn q ge, drift_mono b.isFn q ge, a.drift_le l, b.drift_le l]).trans_eq (mean_const q)
  have := k ξ i τ j; have y := depth x (A σ) (B σ)
  simp only [abs_le, mem_Icc] at this v w y ⊢; constructor <;> linarith

end Sized
end RankTwoForms.Square
