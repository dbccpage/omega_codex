import Gln.GaussianModel.SteinbergForms.Canonical.Descent.BalancedLattice
import Gln.GaussianModel.SteinbergForms.Canonical.Descent.RationalSections

noncomputable section
namespace SteinbergForms.Canonical
open GaussianFoundations GaussianFoundations.Galois Maass RankTwoForms ValuedField Lin.Sub

variable {K : Lin} [Tensor K] [ValuedField K] {P κ : Type} [Finite κ] {U V R : Set Site} {s θ Θ D γ ε e c μ ν : ℝ} {M N J I : K.Mod κ}

def layer (s : ℝ) (M J : K.Mod κ) : ℝ := len M (J ⊔ twist s M)

theorem layer_nonneg : 0 ≤ layer s M J := len_nonneg ..

theorem layer_le_gens (p : 0 ≤ s) : layer s M J ≤ s * gens M J := (len_le_mul_gens p le_sup_right).trans (by grw [gens_anti M le_sup_left])

theorem gens_le_layer (p : 0 ≤ s) (w : M ≲ J) : s * gens (twist s M) J ≤ layer s M J := by
  have e := len_eq_of_le_left (twist_le M p) J w
  obtain ⟨t, z, k⟩ := w.exists_pos
  have a := antitone_gens M J
  rw [len_eq_integral_gens (t := s + t) (by positivity) (by grw [← twist_twist, twist_le _ p, k]), len_eq_integral_gens (Y := twist s M) z.le (by grw [twist_le M p, k]),
    ← intervalIntegral.integral_add_adjacent_intervals (b := s) a.intervalIntegrable a.intervalIntegrable, sup_comm] at e
  simp only [twist_twist, intervalIntegral.integral_comp_add_right fun r => gens (twist r M) J, zero_add, add_comm t, add_left_inj] at e
  simpa [layer, e] using intervalIntegral.integral_mono_on (μ := MeasureTheory.volume) p intervalIntegrable_const a.intervalIntegrable fun _ h => a h.2

theorem layer_anti (l : J ≤ I) : layer s M I ≤ layer s M J := len_mono_right M (by gcongr) ⟨s, le_sup_right⟩

theorem layer_le_len (w : M ≲ J) : layer s M J ≤ len M J := len_mono_right M le_sup_left w

theorem layer_mono (p : 0 ≤ s) (l : M ≤ N) (w : N ≲ J) : layer s M J ≤ layer s N J := by
  rw [layer, layer, top_eq_socle p w, top_eq_socle p (l.trans_within w)]; exact len_mono_left (by gcongr) _ (inf_le_left.trans_within w)

theorem layer_triangle (p : 0 ≤ s) (w : M ⊔ N ≲ J) : layer s M J ≤ layer s M (N ⊔ J) + layer s N J := by
  grw [layer_mono p le_sup_left w, layer, len_sup_eq _ _ _ ⟨s, le_sup_right⟩, Hom.map_sup]
  exact add_le_add (len_mono_right _ (by order) ⟨s, le_sup_right⟩) (len_mono_right _ (by order) ⟨s, le_sup_right⟩)

theorem layer_mul (p : 0 ≤ s) (w : M ≲ J) : ∀ m : ℕ, layer (m * s) M J ≤ m * layer s M J
  | 0 => by rw [layer, len_of_le (by simp)]; simp
  | m + 1 => by
    have a := len_triangle M (J ⊔ twist (m * s) M) (J ⊔ twist s (twist (m * s) M)) ⟨_, le_sup_right⟩ (sup_within_iff.2 ⟨le_sup_left.within, ⟨s, le_sup_right⟩⟩)
    rw [sup_comm J (twist (m * s) M), len_sup_of_le le_sup_left, sup_comm (twist (m * s) M), ← layer, ← layer, twist_twist, add_comm s, ← layer] at a
    grw [layer_mul p w m, layer_mono p (twist_le M (by positivity)) w] at a
    simpa [add_mul] using a

theorem bdd_layer (p : 0 ≤ s) (M J : P → K.Mod κ) : Bdd fun y => layer s (M y) (J y) :=
  .of_mem (b := s * Nat.card κ) fun _ => ⟨layer_nonneg, by grw [layer_le_gens p, gens_le_rk, rk_le_card]⟩

theorem layer_le_sup {B : K.Sub κ} {W Z : K.Sub Unit} (p : 0 < s) (l : M ≤ (lat W).pow κ) (oB : On U B) (oW : On Uᶜ W) (oZ : On Uᶜ Z) :
    layer s M (ball D ⊔ sub B) ≤ len M (ball D ⊔ sub (B ⊔ Z.pow κ)) + exc ⊤ B * (s * rk W - len (lat W) (ball s ⊔ sub Z)) := by
  have i : M ≤ ball 0 := by grw [l, lat_le_ball, ball_pow]
  have e {Z : K.Sub Unit} (o : On Uᶜ Z) : len (lat W • ball (D - s) ⊔ sub B) (ball D ⊔ sub (B ⊔ Z.pow κ)) = len (lat W) (ball s ⊔ sub Z) * exc ⊤ B := by
    rw [len_sup_of_le (le_sup_of_le_right (sub.mono le_sup_left))]; simpa using len_smul_target_left oB o (lat W) (ball s) (ball (D - s))
  have k : M ⊓ twist (-s) (ball D ⊔ sub B) ≤ lat W • ball (D - s) ⊔ sub B := by
    grw [l, lat_le_sub W, inf_comm, ← lat_smul, Hom.map_sup, smul_sup_eq, twist_ball, neg_add_eq_sub]
    exact sup_le_sup_left ((smul_le_self (lat_le_ball _)).trans (by simp)) _
  have z := e (Class.bot _)
  simp only [pow_bot, Lax.map_bot, sup_bot_eq, len_lat_ball _ p.le] at z
  have a := len_le_add_lost k (sup_le_sup_left (sub.mono (le_sup_left : B ≤ B ⊔ Z.pow κ)) (ball D))
    (sup_within_iff.2 ⟨torsion (smul_le_self (lat_le_ball _)) le_sup_left, le_sup_right.within⟩)
  rw [z, e oZ, ← top_eq_socle p.le (torsion i le_sup_left), ← layer] at a
  linarith [len_mono_left (inf_le_left : M ⊓ twist (-s) (ball D ⊔ sub B) ≤ M) (ball D ⊔ sub (B ⊔ Z.pow κ))]

variable {w : Weight P} [w.IsMean]

namespace Optimal
variable {lo hi : K.Mod κ} {J : P → K.Mod κ} (h : Optimal w c ε lo hi J N) (p : 0 ≤ s) (pc : 0 ≤ c)
include h p pc

omit [w.IsMean] in
theorem layer_above (l : M ≤ hi) : layer s M N ≤ c * (w fun y => layer s M (J y)) + ε := by
  have v := l.trans_within h.within
  have k := inf_le_of_left_le (b := twist (-s) N) l
  grw [layer, top_eq_socle p (v.trans_le h.mem.1), h.above k]; gcongr _ * ?_ + _
  refine w.mono (fun y => le_trans ?_ (layer_mono p (inf_le_left (b := twist (-s) N)) (v.trans_le (h.le y)))) (h.bdd k) (bdd_layer p _ _)
  exact len_mono_right _ (sup_le le_sup_right (by grw [inf_le_right]; simp)) ⟨s, le_sup_right⟩

omit [w.IsMean] in
theorem layer_below (G) {B : P → K.Sub κ} (b : ∀ y, sub (B y) ≤ J y) : c * (w fun y => layer s N (J y)) ≤ s * (exc ⊤ G + c * w fun y => exc G (B y)) + ε := by
  have v := h.mem.2.trans_within h.within
  have l : twist s N ⊔ sub G ⊓ N ⊔ lo ≤ N := sup_le (sup_le (twist_le N p) inf_le_right) h.mem.1
  have m := h.max _ ⟨le_sup_right, l.trans h.mem.2⟩
  have a₁ := len_eq_of_le_left l lo v
  have a₂ := (len_mono_right N (le_sup_left (a := twist s N ⊔ sub G ⊓ N) (b := lo)) ⟨s, le_sup_left⟩).trans_eq
    (by rw [← sup_inf_assoc_of_le _ (twist_le N p), len_inf_of_le le_rfl]) |>.trans (len_sub_le N (twist s N) G ⊤ p le_rfl)
  have b₁ := bdd_layer p (fun _ => N) J; have b₂ := h.bdd (J' := J) (l.trans h.mem.2); have b₃ := h.bdd (J' := J) h.mem.2
  have a₃ := w.mono (f := fun y => layer s N (J y) + len (twist s N ⊔ sub G ⊓ N ⊔ lo) (J y)) (g := fun y => len N (J y) + s * exc G (B y)) fun y => by
    have x := len_sub_le (sub G ⊓ N) (J y ⊔ twist s N) (B y) G p (le_sup_of_le_right ((twist s).mono inf_le_right))
    rw [sup_eq_left.2 (le_sup_of_le_left (b y)), len_of_le (Z := _ ⊔ sub G) (le_sup_of_le_right inf_le_left)] at x
    rw [layer, len_eq_of_le_left (inf_le_right (a := sub G)) _ ⟨s, le_sup_right⟩, len_eq_of_le_left l (J y) (v.trans_le (h.le y)),
      show twist s N ⊔ sub G ⊓ N ⊔ lo ⊔ J y = sub G ⊓ N ⊔ (J y ⊔ twist s N) by have := h.le y; order]
    linarith
  rw [Weight.map_add, Weight.map_add, Weight.const_mul] at a₃
  rw [sup_right_idem] at a₁; rw [Lax.map_top, sup_top_eq, len_of_le le_top] at a₂
  unfold score at m; linear_combination m + a₁ + a₂ + c * a₃

end Optimal

namespace Balanced
variable {Q Γ : K.Sub Unit} {A Z : P → K.Sub Unit}

omit [w.IsMean] in
theorem mono {e'} (h : Balanced w U Q A μ Θ e) (p : 0 < θ) (l : θ ≤ Θ) (k : e * Θ ≤ e' * θ) : Balanced w U Q A μ θ e' :=
  let ⟨a, b, c, d⟩ := h.pos
  { h with
    pos := ⟨a, p, c, nonneg_of_mul_nonneg_left (k.trans' (by positivity)) p⟩
    le S i := by
      have j := i.trans (lat_le_ball _)
      have x := h.le _ ((twist_le S (sub_nonneg.2 l)).trans i)
      have e X : len (twist (Θ - θ) S) (ball Θ ⊔ sub X) = len S (ball θ ⊔ sub X) := by rw [← len_twist (Θ - θ) S _]; simp
      have z := e ⊥
      simp only [Lax.map_bot, sup_bot_eq] at z; simp only [e, z] at x; grw [x, k] }

theorem exists_layer (h : Balanced w U Q A μ s e) (cV : V.Countable) (d : Disjoint U V) (oZ : ∀ y, On V (Z y)) (z : ∀ y, exc ⊤ (Z y) = ν) (box : ∀ᶠ y in w.ae, Γ ≤ A y ⊔ Z y)
    (pν : 0 < ν) (cR : R.Countable) (oΓ : On (V ∪ U) Γ) (r : exc Q Γ ≤ (1 + γ ^ 2) * ν * rk Q) (g : 0 < γ) (g₁ : γ ≤ 1) (half : 2 * ν ≤ 1) (l : e ≤ γ ^ 2)
    (dR : Disjoint R (U ∪ V)) {S : K.Mod κ} (i : S ≤ ball 0) (o : Lies Uᶜ S) {B : P → K.Sub κ} (oB : ∀ y, On R (B y)) (rB : (w fun y => max (exc ⊤ (B y) - 1) 0) ≤ γ)
    (deep : s ≤ Θ ∧ D ≤ Θ) : ∃ (W : K.Sub Unit) (M : _), On (R ∪ U)ᶜ W ∧ rk W = (1 + γ) * ν ∧ M ≤ (lat (Q ⊓ W)).pow κ ∧
      layer s (lat Q • S) (M ⊔ (ball Θ ⊔ sub (Γ.pow κ))) ≤ γ * s * rk Q * (3 * rk (span S) + ν) ∧
      (w fun y => layer s M (ball D ⊔ sub (B y ⊔ (A y).pow κ))) ≤ μ * (w fun y => len S (ball D ⊔ sub (B y ⊔ (Z y).pow κ))) + 8 * γ * s * μ * ν := by
  obtain ⟨pμ, ps, pQ, pe⟩ := h.pos
  have oA := h.on; have oQ := h.on_space
  obtain ⟨ε, pε, small⟩ := exists_pos_mul_lt (show 0 < γ * s * rk Q * ν by positivity) (Nat.card κ)
  obtain ⟨W, Y, T, -, dT, oW, rW, oY, le, co, b, cok⟩ := h.exists_deep_ratio cV d oZ z box pν deep.1 (cR.union h.countable) oΓ r g g₁ half l pε
  set J : K.Mod κ := ball Θ ⊔ sub (Γ.pow κ) with eJ
  have iY := le.trans (lat_le_ball _)
  refine ⟨W, (lat (Q ⊓ W)).pow κ ⊓ (S ⊔ J), by sites, rW, inf_le_left, ?_, ?_⟩
  · have x : Y • S ≤ S := smul_le_self iY
    have wJ {N : K.Mod κ} (n : N ≤ S) {M} : N ≲ M ⊔ J := torsion (n.trans i) (le_sup_of_le_right le_sup_left)
    have u := len_smul_left (lat Q) (Y ⊔ twist s (lat Q)) S
    conv_lhs at u => rw [sup_smul_eq, twist_smul, ← layer]
    rw [frk_eq_rk_of_within_ball S, twist_lat, inf_comm, ← sup_inf_assoc_of_le _ (le.trans (lat_le_sub _)), len_inf_of_le (lat_le_sub _)] at u
    have v : len (Y • S) ((lat (Q ⊓ W)).pow κ ⊓ (S ⊔ J) ⊔ J) ≤ Nat.card κ * ε := by
      rw [inf_comm, inf_sup_assoc_of_le _ le_sup_right, inf_comm, len_inf_of_le (le_sup_of_le_left x)]
      refine (len_mono_left (smul_le_pow i) _ ((pow_mono iY).trans_within (by rw [eJ]; simp; within))).trans ?_
      rw [eJ, Lax.map_pow, ← ball_pow, ← pow_sup, ← pow_sup, len_pow (w := iY.trans_within (by within))]; gcongr
    grw [layer_triangle ps.le (wJ (sup_le (smul_le_self (lat_le_ball Q)) x)), layer_le_len (wJ x), v, layer_anti le_sup_left, u]
    nlinarith [rk_nonneg (span S)]
  have B₁ : Bdd fun y => len S (ball D ⊔ sub (B y ⊔ (Z y).pow κ)) := bdd_len D
  have B₂ : Bdd fun y => len (ball 0) (lat W ⊔ ball s ⊔ sub (A y) ⊔ sub (Z y)) := bdd_len s
  refine (w.mono_ae (g := fun y => μ * len S (ball D ⊔ sub (B y ⊔ (Z y).pow κ)) + γ * s * μ * ν + len (ball 0) (lat W ⊔ ball s ⊔ sub (A y) ⊔ sub (Z y)) +
    2 * s * μ * ν * max (exc ⊤ (B y) - 1) 0) (box.mono fun y x => ?_) (bdd_layer ps.le _ _)).trans (by simp only [Weight.map_add, Weight.const_mul, mean_const]; grw [rB]; linarith)
  have a₁ := layer_le_sup (U := R ∪ U) (D := D) (M := (lat (Q ⊓ W)).pow κ ⊓ (S ⊔ J)) (B := B y ⊔ (A y).pow κ) (Z := Z y) ps
    (inf_le_of_left_le (pow_mono (lat_mono inf_le_right))) (by sites) (by sites) (by sites)
  have a₂ : len ((lat (Q ⊓ W)).pow κ ⊓ (S ⊔ J)) (ball D ⊔ sub (B y ⊔ (A y).pow κ ⊔ (Z y).pow κ)) ≤ μ * len S (ball D ⊔ sub (B y ⊔ (Z y).pow κ)) := by
    rw [← h.exc_eq y, ← len_sup_pow (U := Uᶜ) S _ (A y) (by sites), ← len_sup S, sup_right_comm (B y), Hom.map_sup _ (_ ⊔ _), ← sup_assoc (ball D)]
    refine len_mono_left (inf_le_of_right_le (sup_le_sup_left ?_ _)) _
    grw [eJ, ← deep.2, x, pow_sup]; simp only [Hom.map_sup]; order
  have a₃ := len_eq_of_le_left (lat_le_ball W) (ball s ⊔ sub (Z y))
  have a₄ := len_sup_pow (U := ∅) (ball 0 : K.Mod Unit) (ball s) (Z y) (by simp [on_univ])
  have a₅ := len_sup_pow (U := Uᶜ) (ball 0) (lat W ⊔ ball s ⊔ sub (Z y)) (A y) (by sites)
  have a₆ : exc ⊤ (B y ⊔ (A y).pow κ) = exc ⊤ (B y) * μ := by
    rw [← h.exc_eq y, excess_of_ge₂ (le_top (a := A y))]; simpa using excess_sup_pow₂ (X := ⊤) (X' := B y) (Q := A y) (by sites) (by sites)
  simp only [pow_unit, z, h.exc_eq, len_ball_ball ps.le, Nat.card_unique, Nat.cast_one, ← sup_assoc, sup_right_comm _ (sub (Z y))] at a₃ a₄ a₅
  have lo := sub_nonneg.2 ((len_mono_right (lat W) (le_sup_left (a := ball s) (b := sub (Z y)))).trans_eq (len_lat_ball _ ps.le))
  have m := le_max_right (exc ⊤ (B y) - 1) 0
  rw [a₆] at a₁
  have hi : s * rk W - len (lat W) (ball s ⊔ sub (Z y)) ≤ 2 * s * ν := by linear_combination s * rW + s * ν * g₁ + len_nonneg (lat W) (ball s ⊔ sub (Z y))
  linear_combination a₁ + a₂ + μ * (mul_le_mul (le_max_left ..) hi lo m + s * rW + a₃ - a₄) - a₅

end Balanced
end SteinbergForms.Canonical
