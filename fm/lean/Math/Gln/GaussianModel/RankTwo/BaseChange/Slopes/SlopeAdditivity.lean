import Gln.GaussianModel.RankTwo.BaseChange.Slopes.Height
import Gln.GaussianModel.MaassForms.Curve.Slopes.LeastSlopes

noncomputable section
namespace RankTwoForms.Slopes
open GaussianFoundations GaussianFoundations.Galois Maass Lin.Sub Filter Topology

variable {Ω : Lin} [Tensor Ω] {ι κ : Type} [Finite ι] [Finite κ] {k : SubField Ω} {X Y Y' : Ω.Sub ι} {Z Z' S : Ω.Sub κ} {K : Ω.Sub Unit}
  {a b c v w ε : ℝ} {R : Set Site}

section
variable [Degrees Ω]

theorem ht_sup_le_of_ge (h : IsSubbundlePair Y' Y) (g : SlopesGe 0 Y' Y a) (x : Bdl X) (l : Y' ≤ X) : ht (X ⊔ Y) + a * (rk (X ⊔ Y) - rk X) ≤ ht X := by
  linear_combination slopesGe_zero.1 g _ (Bdl.inf x h.2) (le_inf l h.le) inf_le_right + ht_sup_add_inf x h.2 + a * rk_sup_add_inf X Y

theorem subquotient_bot_of_bdl (b : Bdl Y) : IsSubbundlePair ⊥ Y := ⟨Class.bot _, b, bot_le⟩

theorem subquotient_tensor (h : IsSubbundlePair Y' Y) (z : Bdl Z) : IsSubbundlePair (Y'.tens Z) (Y.tens Z) := ⟨Bdl.tens h.1 z, Bdl.tens h.2 z, by gcongr; exact h.le⟩

variable [Complete Ω]

theorem slopesGe_of_approx (y : Bdl Y) (H : ∀ ε > 0, ∃ M' M, IsSubbundlePair M' M ∧ M' ≤ Y' ∧ M ≤ Y ∧ rk Y - rk M ≤ c * ε ∧ SlopesGe 0 M' M (a - ε)) :
    SlopesGe 0 Y' Y a := slopesGe_zero.2 fun X x lo hi => le_of_forall_pos_le_add fun ε e => by
  obtain ⟨w, w₁, w₂⟩ := (((tendsto_h1 (subquotient_bot_of_bdl y)).eventually_le_const (half_pos e)).and (eventually_ge_atTop (-a))).exists
  obtain ⟨δ, d, d₁⟩ := exists_small (small (ε := ε / 2) (· * ((w + a) * c + (rk Y - rk X))))
  obtain ⟨M', M, s, l', l, r, g⟩ := H δ d
  have p : 0 ≤ w + a := by linarith
  linear_combination ht_sup_le_of_ge s g x (l'.trans lo) + le_h1 (subquotient_bot_of_bdl y) (Bdl.sup x s.2) bot_le (sup_le hi l) w + w₁ + d₁ +
    (w + a) * (r + rk_mono (le_sup_right (a := X) (b := M))) + δ * rk_mono (sup_le hi l)

theorem exists_bounded [Invariant Ω] (h : IsSubbundlePair Y' Y) (g : SlopesGe 0 Y' Y a) (o' : On R Y') (o : On R Y) (e : 0 < ε) : ∃ M' M b, IsSubbundlePair M' M ∧ M' ≤ Y' ∧ M ≤ Y ∧
    On R M' ∧ On R M ∧ rk Y - rk M ≤ ε ∧ SlopesGe 0 ⊥ M' b ∧ SlopesGe 0 M' M (a - ε) := by
  have s := subquotient_bot_of_bdl h.1
  have e' : 0 < ε * ε / 2 := by positivity
  obtain ⟨w, w₁, w₂⟩ := (((tendsto_h1 s).eventually_le_const e').and (eventually_ge_atTop (-a))).exists
  obtain ⟨b, b₁⟩ := ((((continuous_rk.tendsto _).comp (tendsto_step_atBot s)).const_sub (rk Y')).const_mul (w + a) |>.eventually_le_const
    (u := ε * ε / 2) (by simpa using e')).exists
  have q : IsSubbundlePair (step ⊥ Y' b) Y := (subquotient_step_right s b).trans h
  have oM := on_step s (Class.bot _) o' b
  refine ⟨_, _, b, subquotient_left_step q (a - ε), step_le s b, step_le q _, oM, on_step q oM o _, le_of_mul_le_mul_left ?_ e, slopesGe_step s b, slopesGe_step q _⟩
  have p : 0 ≤ w + a := by linarith
  have m := bundle_step q (a - ε)
  dsimp at b₁
  linear_combination ht_step_le_right q (a - ε) + slopesGe_zero.1 g _ (Bdl.sup m h.1) le_sup_right (sup_le (step_le q _) h.le) + ht_sup_add_inf m h.1 +
    le_h1 s (Bdl.inf m h.1) bot_le inf_le_right w + w₁ + b₁ + (w + a) * rk_mono (le_inf (le_step q (a - ε)) (step_le s b)) +
    a * rk_sup_add_inf (step (step ⊥ Y' b) Y (a - ε)) Y'

namespace Frames.Computes
variable [Plenty k] {𝓐 : Frames k ⊤} (H : 𝓐.Computes)
include H

theorem ge_const (h : IsSubbundlePair Y' Y) (g : SlopesGe 0 Y' Y a) (s : k S) (i' : Indep Y' S) (i : Indep Y S) : SlopesGe 0 (Y'.tens S) (Y.tens S) a := by
  have := Fintype.ofFinite κ
  have q : IsSubbundlePair (Y'.right κ) (Y.right κ) := ⟨Bdl.right h.1, Bdl.right h.2, by gcongr; exact h.le⟩
  have right : SlopesGe 0 (Y'.right κ) (Y.right κ) a := by
    have e := h0_sub_h1 (Y'.right κ) (Y.right κ) (-a)
    rw [ht_right h.1, ht_right h.2, rk_right, rk_right, show h0 (Y'.right κ) (Y.right κ) (-a) = _ from h0_pi (fun _ => h) _, g.h0_eq h (by simp)] at e
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Nat.card_eq_fintype_card] at e
    exact (slopesGe_iff q).2 (by linarith)
  have eq (Y : Ω.Sub ι) : (Y.right κ).reindex (.prodComm κ ι) = Y.left κ := by ext; simp
  have al := alike_reindex (.prodComm κ ι) q
  rw [eq, eq] at al
  obtain ⟨E, e, j, c, -⟩ := exists_compl k (show Indep (Y'.prod Y) S by indep).symm
  have fill {Y : Ω.Sub ι} (i : Indep Y S) (j : Indep Y E) : Y.left κ ≤ Y.tens S ⊔ E.right ι := by
    have := tens_sup i j
    rw [c.sup_eq_top] at this
    exact (le_of_eq (by simp [tens])).trans (this.trans_le (sup_le_sup_left inf_le_right _))
  refine slopesGe_zero.2 fun X x lo hi => ?_
  have n := H.neutral (Class.right (κ := ι) _ e)
  have := ht_sup_le_of_ge al.target (al.ge right) (Bdl.sup x n.1)
    ((fill i' (by simpa using Class.map (Apart E) (f := .fst) j.symm |> Indep.of_apart)).trans (sup_le_sup_right lo _))
  rw [show X ⊔ E.right ι ⊔ Y.left κ = Y.tens S ⊔ E.right ι from (sup_le (sup_le_sup_right hi _)
    (fill i (by simpa using Class.map (Apart E) (f := .snd) j.symm |> Indep.of_apart))).antisymm
    (sup_le (le_sup_of_le_right inf_le_left) (le_sup_of_le_left le_sup_right))] at this
  have z : E.right ι ⊓ S.right ι = ⊥ := by simp [← right_inf, c.symm.inf_eq_bot]
  have r {X : Ω.Sub (ι × κ)} (l : X ≤ Y.tens S) : rk (X ⊔ E.right ι) = rk X + rk (E.right ι) := by
    rw [← rk_sup_add_inf, inf_comm, le_bot_iff.1 ((inf_le_inf_left _ (l.trans inf_le_right)).trans z.le), rk_bot, add_zero]
  have back := ht_inf_neutral (Bdl.sup (Bdl.tens h.2 (H.neutral s).1) n.1) (H.neutral (Class.right (κ := ι) _ s))
  rw [sup_inf_assoc_of_le (x := Y.tens S) _ inf_le_right, z, sup_bot_eq] at back
  rw [r hi, r le_rfl] at this
  linarith [ht_sup_neutral x n]

theorem ge_sub_of_bounded (h : IsSubbundlePair Y' Y) (z : Bdl Z) (o' : On R Y') (o : On R Y) (oZ : On Rᶜ Z) (g₀ : SlopesGe 0 ⊥ Y' b) (g : SlopesGe 0 Y' Y a)
    (g' : SlopesGe 0 ⊥ Z (-v)) (v0 : 0 < v) : SlopesGe 0 (Y'.tens Z) (Y.tens Z) (a - v) := slopesGe_zero.2 fun X bX lo hi => by
  refine le_of_forall_pos_le_add fun ε e => ?_
  obtain ⟨δ, d, d₁⟩ := exists_small (small (ε := ε) (· * (rk (Y.tens Z) - rk X + 4)))
  obtain ⟨n, big⟩ := ((H.tendsto_ht (Bdl.tens h.2 z)).eventually_const_le (sub_lt_self _ d)).exists
  have n0 : (0 : ℝ) ≤ n := n.cast_nonneg
  have x0 := add_pos v0 d
  obtain ⟨y, y0, hy⟩ : ∃ y : ℝ, 0 < y ∧ y = |a| + |b| + |a - b| + (v + δ + n + (n + 1)) := ⟨_, by positivity, rfl⟩
  obtain ⟨θ, θ0, θ₁⟩ := exists_small (small (ε := δ) (y * Nat.card ι * ·))
  have := 𝓐.neBot x0
  obtain ⟨T, sub, cT, oT⟩ := On.exists_countable (Class.prod _ o' o)
  replace oZ := On.mono oZ (compl_le_compl sub)
  replace o' : On T Y' := by simpa using Class.map _ (f := .fst) oT
  replace o : On T Y := by simpa using Class.map _ (f := .snd) oT
  obtain ⟨P, ⟨S, s, gen⟩, oP, iX, iN, up, down⟩ := ((H.generates z g' v0 (lt_add_of_pos_right v d) θ0).and <| (𝓐.off _ cT).and <| (𝓐.indep _ X).and <|
    (𝓐.indep _ (Y.tens Z)).and <| ((𝓐.tendsto_twist y0.le x0 y0 X).eventually_le_const (lt_add_of_pos_right _ d)).and <|
    (𝓐.tendsto_twist n0 x0 n.cast_add_one_pos (Y.tens Z)).eventually_const_le (sub_lt_self _ d)).exists
  have r0 := P.r_pos
  obtain ⟨S, s, oS, gen⟩ : ∃ S, k S ∧ On Tᶜ S ∧ dist (S ⊔ P.A.pow κ) (Z ⊔ P.A.pow κ) ≤ θ * P.r := by
    obtain ⟨σ, fix, off⟩ := exists_perm_off_family cT (X := ![Z, P.A.pow κ]) (Fin.forall_fin_two.2 ⟨oZ, Class.pow _ oP⟩) fun _ : Unit => S
    rw [← (perm σ).dist_eq, Hom.map_sup, Hom.map_sup, show perm σ Z = Z from fix 0, show perm σ (P.A.pow κ) = P.A.pow κ from fix 1] at gen
    exact ⟨_, k.perm_mem σ s, off (), gen⟩
  have near {Y : Ω.Sub ι} (o : On T Y) (B) : dist (B ⊔ Y.tens S) (X ⊔ Y.tens Z ⊔ P.A.pow _) ≤ dist B (X ⊔ P.A.pow _) + Nat.card ι * (θ * P.r) := by
    have eq {S : Ω.Sub κ} (s : On Tᶜ S) : X ⊔ P.A.pow _ ⊔ Y.tens (S ⊔ P.A.pow κ) = X ⊔ P.A.pow _ ⊔ Y.tens S := by
      have : Y.tens (P.A.pow κ) ≤ P.A.pow _ := fun x m => by simp_all
      rw [tens_sup (On.indep_compl o s) (On.indep_compl o (Class.pow _ oP))]; order
    have := dist_sup_sup (X ⊔ P.A.pow _) (Y.tens (S ⊔ P.A.pow κ)) (X ⊔ P.A.pow _) (Y.tens (Z ⊔ P.A.pow κ))
    rw [eq oS, eq oZ, dist_self, zero_add, dist_tens_right (On.indep_compl o (by in_class)) (On.indep_compl o (by in_class))] at this
    rw [sup_right_comm X]
    have p := rk_nonneg Y
    grw [dist_triangle _ (X ⊔ P.A.pow _ ⊔ Y.tens S), this, gen, dist_sup_sup B, dist_self, add_zero, rk_le_card]
  obtain ⟨B, bB, best⟩ := H.exists_tilt (add_nonneg x0.le y0.le) y0 (X ⊔ P.A.pow _)
  have bS := (H.neutral s).1
  have q := subquotient_tensor h bS
  have p₀ := ht_sup_le_of_ge (subquotient_tensor (subquotient_bot_of_bdl h.1) bS) (H.ge_const (subquotient_bot_of_bdl h.1) g₀ s .bot_left (On.indep_compl o' oS)) bB (by simp)
  have p₁ := ht_sup_le_of_ge q (H.ge_const h g s (On.indep_compl o' oS) (On.indep_compl o oS)) (Bdl.sup bB q.1) le_sup_right
  have n₀ := near o' B; have n₁ := near o B
  rw [sup_assoc, sup_of_le_right q.le] at p₁
  rw [sup_of_le_left lo] at n₀
  rw [sup_of_le_right hi] at n₁
  have p₂ := (𝓐.gauge (add_nonneg x0.le n0) n.cast_add_one_pos).le_dist (by positivity) (by positivity) (B ⊔ Y.tens S) (Y.tens Z ⊔ P.A.pow _)
  have p₃ := H.tilt_le (Bdl.sup bB q.2) (add_nonneg x0.le n0) n.cast_add_one_pos
  have err (c : ℝ) (M N : Ω.Sub (ι × κ)) : |c * (rk M - rk N)| ≤ |c| * dist M N := by rw [abs_mul]; gcongr; exact abs_rk_sub_le ..
  rw [div_le_iff₀ r0] at up
  rw [le_div_iff₀ r0] at down
  have e0 : 0 ≤ Nat.card ι * (θ * P.r) := by positivity
  have D0 := exc_nonneg B (X ⊔ P.A.pow _)
  refine le_of_mul_le_mul_left ?_ r0
  linear_combination p₀ + p₁ + p₂ + p₃ + best + up + down + (v + δ) * D0 + y * dist_eq_excess_add_excess B (X ⊔ P.A.pow _) +
    (abs_le.1 (err a (B ⊔ Y.tens S) (Y.tens Z ⊔ P.A.pow _))).1 + (abs_le.1 (err (a - b) (B ⊔ Y'.tens S) (X ⊔ P.A.pow _))).2 +
    (abs_le.1 (err b B (X ⊔ P.A.pow _))).2 + |a - b| * n₀ + (|a| + (v + δ + n + (n + 1))) * n₁ + |b| * e0 + a * (P.corank iN - P.corank iX) -
    (dist B (X ⊔ P.A.pow _) + Nat.card ι * (θ * P.r)) * hy + P.r * (θ₁ + d₁ + big + H.tilt_le bX y0.le (add_pos x0 y0) +
      𝓐.tilt_mono n0 n.cast_add_one_pos le_rfl (le_add_of_nonneg_left x0.le) (Y.tens Z))

theorem exists_knife (w0 : 0 < w) (e : 0 < ε) : ∃ K : Ω.Sub Unit, Bdl K ∧ SlopesGe 0 ⊥ K (-(w + ε)) ∧ 1 - ε ≤ rk K ∧ w - ε ≤ ht K := by
  obtain ⟨δ, d, d₁, d₂⟩ := exists_small ((small (ε := ε) (· * (ε + 4))).and (small (ε := ε) (· * (3 * ε + 4 * (w + ε / 2)))))
  obtain ⟨D, D0, l, _, h⟩ := 𝓐.knife w0 (mul_pos d e)
  have ev {u y} (a : D ≤ u) (b : w < y) : ∀ᶠ K in l, 1 - δ * ε ≤ rk K ∧ |𝓐.tilt u y K - w| ≤ δ * ε :=
    (h y b (y + u) (by linarith) 1 one_pos).mono fun K ⟨_, r, c⟩ => ⟨r, by
      have := 𝓐.neBot (w0.trans b)
      simpa using le_of_tendsto (((𝓐.cost_tendsto_corank_add_tilt (D0.trans a) (w0.trans b) K).sub_const (y * (1 - rk K))).sub_const w).abs (c.mono fun _ => And.left)⟩
  obtain ⟨K, ⟨r, lo⟩, -, hi⟩ := ((ev le_rfl (lt_add_of_pos_right w (half_pos e))).and (ev (u := 2 * D) (by linarith) (lt_add_of_pos_right w e))).exists
  obtain ⟨X, x, best⟩ := H.exists_tilt (u := 2 * D) (by positivity) (add_pos w0 e) K
  have le := H.le_add x D0 (add_pos w0 (half_pos e)) K
  have p := exc_nonneg X K; have q := exc_nonneg K X
  have both : D * exc X K + ε / 2 * exc K X ≤ 2 * δ * ε := by linarith [(abs_le.1 lo).1, (abs_le.1 hi).2]
  have r' : exc K X ≤ 4 * δ := le_of_mul_le_mul_left (by linear_combination 2 * (both + D * p)) e
  refine ⟨X, x, slopesGe_zero.2 fun B b _ l => ?_, by linarith [rk_le_rk_add_excess K X],
    by linear_combination le + (abs_le.1 lo).1 + both + ε / 2 * q + (w + ε / 2) * r' + d₂⟩
  linear_combination best + H.le_add (u := 2 * D) b (by positivity) (add_pos w0 e) K + 2 * D * excess_mono₃ l (le_refl K) +
    (w + ε) * (excess_triangle₄ K X B + excess_of_ge₂ l)

variable [Invariant Ω]

theorem exists_knife_off (c : R.Countable) (w0 : 0 < w) (e : 0 < ε) :
    ∃ K : Ω.Sub Unit, Bdl K ∧ On Rᶜ K ∧ SlopesGe 0 ⊥ K (-(w + ε)) ∧ 1 - ε ≤ rk K ∧ w - ε ≤ ht K := by
  obtain ⟨K, b, g, r, h⟩ := H.exists_knife w0 e
  obtain ⟨σ, o⟩ := exists_on_compl c K
  exact ⟨_, (subbundle_perm_iff σ).2 b, o, by simpa using (alike_perm σ (subquotient_bot_of_bdl b)).ge g, by rwa [Emb.rk_eq], by rwa [ht_perm σ b]⟩

theorem ge_sub (h : IsSubbundlePair Y' Y) (z : Bdl Z) (o' : On R Y') (o : On R Y) (oZ : On Rᶜ Z) (g : SlopesGe 0 Y' Y a) (g' : SlopesGe 0 ⊥ Z (-v)) (v0 : 0 < v) :
    SlopesGe 0 (Y'.tens Z) (Y.tens Z) (a - v) := slopesGe_of_approx (c := rk Z) (Bdl.tens h.2 z) fun ε e => by
  obtain ⟨M', M, b, s, l', l, p', p, r, g₀, g⟩ := exists_bounded h g o' o e
  refine ⟨_, _, subquotient_tensor s z, by gcongr, by gcongr, ?_, sub_right_comm a ε v ▸ H.ge_sub_of_bounded s z p' p oZ g₀ g g' v0⟩
  rw [Tensor.rk_tens o oZ, Tensor.rk_tens p oZ]
  linear_combination mul_le_mul_of_nonneg_left r (rk_nonneg Z)

theorem ge_pow (h : IsSubbundlePair Y' Y) (z : Bdl K) (o' : On R Y') (o : On R Y) (oK : On Rᶜ K) (g : SlopesGe 0 Y' Y a) (g' : SlopesGe 0 ⊥ K (-v)) (v0 : 0 < v) :
    SlopesGe 0 (Y' ⊓ K.pow ι) (Y ⊓ K.pow ι) (a - v) := by
  convert (alike_reindex (.prodPUnit ι) (subquotient_tensor h z)).ge (H.ge_sub h z o' o oK g g' v0) using 1 <;> ext <;> simp

theorem le_ht_inf (y : Bdl Y) (z : Bdl K) (o : On R Y) (oK : On Rᶜ K) (g : SlopesGe 0 ⊥ K (-v)) (v0 : 0 < v) :
    rk K * ht Y + Nat.card ι * ht K - v * rk K * (Nat.card ι - rk Y) ≤ ht (Y ⊓ K.pow ι) := by
  have s : IsSubbundlePair Y ⊤ := ⟨y, Class.top _, le_top⟩
  have key {A B : Ω.Sub ι} {t} (h : IsSubbundlePair A B) (a : On R A) (b : On R B) (ge : SlopesGe 0 A B t) :
      (rk K * t + -v * rk K) * (rk B - rk A) ≤ -ht (B ⊓ K.pow ι) - -ht (A ⊓ K.pow ι) := by
    have := slopesGe_zero.1 (H.ge_pow h z a b oK ge g v0) _ (Bdl.inf h.1 (Bdl.pow z)) le_rfl (inf_le_inf_right _ h.le)
    rw [rk_inf_pow (On.indep_compl a oK), rk_inf_pow (On.indep_compl b oK)] at this
    linarith
  have := le_of_tendsto' ((((tendsto_h0 s).comp tendsto_neg_atTop_atBot).const_sub (deg 0 ⊤ - deg 0 Y)).const_mul (rk K) |>.add_const _) fun c =>
    Maass.Slopes.sum_steps (S := hn 0) (A := fun X => Bdl X ∧ On R X) (φ := fun X => -ht (X ⊓ K.pow ι)) (K := -v * rk K) (s := c) s ⟨y, o⟩
      (fun t => ⟨bundle_step s t, on_step s o (Class.top _) t⟩) (rk_nonneg K) (fun A B t _ p _ => key ⟨p.1.1, p.2.1, p.le⟩ p.1.2 p.2.2)
      fun ε e => ⟨v * rk K, fun X x l => by
        linarith [key ⟨x.1, Class.top _, l⟩ x.2 (Class.top _) (slopesGe_top X)]⟩
  simp only [deg_zero, ht_top, rk_top, top_inf_eq, ht_pow z] at this
  linarith

theorem ge_cut (h : IsSubbundlePair Y' Y) (z : Bdl K) (o' : On R Y') (o : On R Y) (oK : On Rᶜ K) (g₀ : SlopesGe 0 ⊥ Y' b) (g : SlopesGe 0 Y' Y a)
    (g' : SlopesGe 0 ⊥ K (-v)) (v0 : 0 < v) (l : a - v ≤ b) : SlopesGe 0 ⊥ (Y' ⊔ Y ⊓ K.pow ι) (-(v - a)) := by
  have q : IsSubbundlePair (Y' ⊓ K.pow ι) (Y ⊓ K.pow ι) := ⟨Bdl.inf h.1 (Bdl.pow z), Bdl.inf h.2 (Bdl.pow z), inf_le_inf_right _ h.le⟩
  have s : IsSubbundlePair Y' (Y' ⊔ Y ⊓ K.pow ι) := ⟨h.1, Bdl.sup h.1 q.2, le_sup_left⟩
  rw [neg_sub]
  exact (g₀.mono l).trans ((slopesGe_iff s).2 ((h1_le_of_sup q s inf_le_left (sup_comm ..) _).trans
    ((slopesGe_iff q).1 (H.ge_pow h z o' o oK g g' v0)))) (subquotient_bot_of_bdl h.1) s

theorem ge_tens_of_bounded (h : IsSubbundlePair Y' Y) (h' : IsSubbundlePair Z' Z) (o' : On R Y') (o : On R Y) (p' : On Rᶜ Z') (p : On Rᶜ Z) (g : SlopesGe 0 Y' Y a)
    (g₀ : SlopesGe 0 ⊥ Z' b) (g' : SlopesGe 0 Z' Z c) : SlopesGe 0 (Y'.tens Z ⊔ Y.tens Z') (Y.tens Z) (a + c) := slopesGe_zero.2 fun X x lo hi => by
  refine le_of_forall_pos_le_add fun ε e => ?_
  obtain ⟨δ, d, d₁⟩ := exists_small (small (ε := ε) (· * (ht (Y.tens Z) + 2 * (Nat.card (ι × κ) - rk X))))
  obtain ⟨w, w0, w₁, w₂, w₃⟩ := ((eventually_gt_atTop 0).and <| (eventually_ge_atTop (c - b)).and <| (eventually_ge_atTop c).and (eventually_ge_atTop (a + c))).exists
  obtain ⟨T, cT, tX, tY', tY, tZ', tZ⟩ := Site.exists_large ((eventually_on X).and <| (eventually_on Y').and <| (eventually_on Y).and <|
    (eventually_on Z').and (eventually_on Z))
  obtain ⟨K, bK, oK, gK, rK, hK⟩ := H.exists_knife_off cT w0 d
  have v0 := add_pos w0 d
  have bZ := Bdl.sup h'.1 (Bdl.inf h'.2 (Bdl.pow bK))
  have sub : Z' ⊔ Z ⊓ K.pow κ ≤ Z := sup_le h'.le inf_le_left
  have main := ht_sup_le_of_ge (subquotient_tensor h bZ) (H.ge_sub h bZ (On.inter o' tY') (On.inter o tY)
    (Set.compl_inter .. ▸ Class.sup _ (On.inl p') (Class.inf _ (On.inl p) (Class.pow _ (On.inr oK)))) g
    (H.ge_cut h' bK tZ' tZ oK g₀ g' gK v0 (by linarith)) (by linarith)) x (le_trans (le_sup_of_le_left (by gcongr)) lo)
  rw [tens_sup (On.indep_compl o p') ((On.indep_compl o p).inf_right (On.indep_compl tY (Class.pow _ oK))), ← sup_assoc,
    sup_of_le_left (le_sup_right.trans lo), show Y.tens (Z ⊓ K.pow κ) = Y.tens Z ⊓ K.pow _ by ext; simp [forall_and, and_assoc]] at main
  have bN := Bdl.tens h.2 h'.2; have tN := Class.tens _ tY tZ
  generalize Y.tens Z = N at *
  have s := ht_sup_add_inf (Bdl.sup x (Bdl.inf bN (Bdl.pow bK))) (Bdl.pow bK)
  rw [sup_assoc, sup_of_le_right (inf_le_right (a := N)), ht_pow bK,
    show (X ⊔ N ⊓ K.pow _) ⊓ K.pow _ = N ⊓ K.pow _ from (inf_le_inf_right _ (sup_le hi inf_le_left)).antisymm (le_inf le_sup_right inf_le_right)] at s
  rw [rk_sup_inf_pow (On.indep_compl tN oK) (On.indep_compl tX oK) hi] at main
  have h4 := le_of_tendsto_of_tendsto' ((H.tendsto_ht bK).const_mul _) (H.tendsto_ht (Bdl.sup x (Bdl.pow bK)))
    fun n => (𝓐.gauge_nth n).le_right (On.indep_compl tX oK)
  have := ht_nonneg bN; have := sub_nonneg.2 (rk_le_card X); have := sub_nonneg.2 (rk_le_card N); have := sub_nonneg.2 (rk_mono hi)
  have : 0 ≤ w + δ - (a + c) := by linarith
  linear_combination main + s + h4 + H.le_ht_inf bN bK tN oK gK v0 + d₁ + ht N * rK + (Nat.card (ι × κ) - rk X) * hK +
    ((w + δ) * (Nat.card (ι × κ) - rk N) + (w + δ - (a + c)) * (rk N - rk X)) * rk_le_one K

theorem ge_tens (h : IsSubbundlePair Y' Y) (h' : IsSubbundlePair Z' Z) (o' : On R Y') (o : On R Y) (p' : On Rᶜ Z') (p : On Rᶜ Z) (g : SlopesGe 0 Y' Y a)
    (g' : SlopesGe 0 Z' Z c) : SlopesGe 0 (Y'.tens Z ⊔ Y.tens Z') (Y.tens Z) (a + c) := slopesGe_of_approx (c := rk Y) (Bdl.tens h.2 h'.2) fun ε e => by
  obtain ⟨M', M, b, s, l', l, q', q, r, g₀, g'⟩ := exists_bounded h' g' p' p e
  refine ⟨_, _, ⟨Bdl.sup (Bdl.tens h.1 s.2) (Bdl.tens h.2 s.1), Bdl.tens h.2 s.2, sup_le (subquotient_tensor h s.2).le (by gcongr; exact s.le)⟩, by gcongr, by gcongr, ?_,
    add_sub_assoc a c ε ▸ H.ge_tens_of_bounded h s o' o q' q g g₀ g'⟩
  rw [Tensor.rk_tens o p, Tensor.rk_tens o q]
  linear_combination mul_le_mul_of_nonneg_left r (rk_nonneg Y)

theorem product (R : Set Site) : HarderNarasimhanLattice.Product (hn 0) (hn 0) (hn 0) (fun X : Ω.Sub ι => Bdl X ∧ On R X) (fun Y : Ω.Sub κ => Bdl Y ∧ On Rᶜ Y) fun X Y => X.tens Y := by
  have side {ι} [Finite ι] {R} {X' X : Ω.Sub ι} (h : HarderNarasimhanLattice.Pair (fun X => Bdl X ∧ On R X) X' X) : IsSubbundlePair X' X ∧ ∀ t, Bdl (step X' X t) ∧ On R (step X' X t) :=
    have q : IsSubbundlePair X' X := ⟨h.1.1, h.2.1, h.le⟩
    ⟨q, fun t => ⟨bundle_step q t, on_step q h.1.2 h.2.2 t⟩⟩
  refine Maass.Slopes.Lower.product ⟨side, side, tens_inf_tens, fun x y => ⟨Bdl.tens x.1 y.1, Tensor.rk_tens x.2 y.2⟩,
    fun h h' => H.ge_tens (side h).1 (side h').1 h.1.2 h.2.2 h'.1.2 h'.2.2⟩ ⟨by simp, by simp, bot_le⟩ ⟨by simp, by simp, bot_le⟩ (deg_bot _) (deg_bot _) (deg_bot _) ?_
  simp [show (⊤ : Ω.Sub ι).tens (⊤ : Ω.Sub κ) = ⊤ by ext; simp]

end Frames.Computes
end

variable [Complete Ω] [Plenty k] (𝓐 : Frames k ⊤) (dense : ∀ (ι : Type) [Finite ι], Dense {X : Ω.Sub ι | 𝓐.finiteHeightClass X})

@[reducible] def Frames.world : World Ω :=
  letI := 𝓐.degrees dense
  have H : 𝓐.Computes := 𝓐.height_le_iff
  have z (D : Ω.Div) : D = 0 := Subtype.ext (funext fun p : Empty => p.elim)
  haveI := Computes.invariant H z
  { exists_packing ι _ _ := (Plenty.rich.packings ι).imp fun _ h => ⟨h.1, Computes.neutral H h.2⟩
    deg_tens {ι κ _ _} _ _ R _ _ o o' x y := ((Computes.product (ι := ι) (κ := κ) H R).apply ⟨x, o⟩ ⟨y, o'⟩).2.2
    slopes_tens {ι κ _ _} _ _ R _ _ _ _ o' o p' p x' x y' y l l' :=
      have P := Computes.product (ι := ι) (κ := κ) H R
      ⟨P.degree ⟨⟨x', o'⟩, ⟨x, o⟩, l⟩ ⟨⟨y', p'⟩, ⟨y, p⟩, l'⟩, fun a b => P.le a b ⟨⟨x', o'⟩, ⟨x, o⟩, l⟩ ⟨⟨y', p'⟩, ⟨y, p⟩, l'⟩⟩ }

end RankTwoForms.Slopes
