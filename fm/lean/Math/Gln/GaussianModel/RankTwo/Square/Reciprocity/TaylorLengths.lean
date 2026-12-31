import Gln.GaussianModel.RankTwo.Square.Reciprocity.CongruentSubspaces
import Gln.GaussianModel.RankTwo.Square.Reciprocity.ImageLength

noncomputable section
namespace RankTwoForms.Square.Mirror
open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Integers GaussianFoundations.Places Lin.Sub Filter Set Real
open GaussianFoundations.Motives
open GaussianFoundations.Sheaf (box mem_box box_eq_pi box_mono)

variable {L : Lin} {ι κ α : Type} [Finite ι] [Finite κ]

theorem excess_add_map_le [Ranked L] {g : Mat ι κ} {N : L.Sub ι} (l : N ≤ ker g) (Y : L.Sub ι) (Φ : L.Sub Unit) :
    exc N (Φ.pow ι) + exc (Y.map g) (Φ.pow κ) ≤ exc Y (Φ.pow ι) + exc N (Y ⊔ Φ.pow ι) := by
  have := excess_mono₃ (le_refl Y) (sup_le (l.trans (comap_mono g bot_le)) (pow_le_comap Φ g))
  rw [excess_eq_rank_sub_rank_inf₂, Reduction.rk_inf_comap] at this; simp only [exc, sup_left_comm N] at this ⊢; linarith

theorem map_prod_add (f : Mat ι κ) (X : L.Sub ι) (Z : L.Sub κ) : (X.prod Z).map (f.comp .fst + .snd) = X.map f ⊔ Z := by
  ext; simp [Lin.Sub.mem_sup, (Equiv.sumArrowEquivProdArrow ι κ L.M).exists_congr_left, and_assoc]

theorem excess_map_pow_le [Ranked L] (g : Mat ι κ) (X Y : L.Sub ι) (Φ : L.Sub Unit) :
    exc (X.map g) (Φ.pow κ) ≤ exc X (Y ⊔ Φ.pow ι) + exc (Y.map g) (Φ.pow κ) := by
  grw [excess_triangle₄ _ ((Y ⊔ Φ.pow ι).map g), excess_map_le₃, Lin.Sub.map_sup, excess_sup_le₂, map_le_iff.2 (pow_le_comap Φ g)]; simp

variable [World L] [Sheaves L] [Places L] {Θ : Integers.Theta L} (Q : Square Θ) [Q.Crossings]

def lenIn (x : PrimePlace L) (t : κ → ℝ) (f : Mat ι κ) (X : L.Sub ι) : ℝ := length x.2 (fun k => t k * Q.unit x) f X / Q.unit x

@[fun_prop] theorem bdd_lenIn (t : κ → ℝ) (f : Mat ι κ) (X : PrimePlace L → L.Sub ι) : Bdd fun x => lenIn Q x t f (X x) := by
  obtain ⟨C, p, h⟩ := (Bdd.of_finite t).exists_pos
  refine ⟨Nat.card κ * C, fun x => ?_⟩
  have u : 0 ≤ Q.unit x := Crossings.unit_nonneg x
  simp only [lenIn, abs_div, abs_of_nonneg u]; refine div_le_of_le_mul₀ u (by positivity) ?_
  simpa [mul_assoc] using abs_length_sub_le (v := x.2) (t := fun k => t k * Q.unit x) (t' := 0) (a := C * Q.unit x) f (X x) fun k => by
    grw [← h k]; simp [abs_of_nonneg u]

structure Setting extends Random Q where
  F : Q.Factor
  (ε ℓ θ h : ℝ)
  N : ℕ
  scales : F.Scales ε 0 ℓ θ h N
  shallow : 2 * δ ≤ h

namespace Setting
variable {Q} (S : Setting Q) {P : Class L} {x : PrimePlace L}

def m : ℝ := S.ℓ * S.h / S.F.width

theorem m_pos : 0 < S.m := div_pos (mul_pos S.scales.long S.scales.pos) S.F.width_pos

abbrev K (ξ : Posn) (τ : ℝ) : L.Sub Unit := S.F.K (strip ξ S.ℓ τ)

abbrev jets (ξ : Posn) (X : L.Sub ι) : ℝ := S.F.jets (strip ξ S.ℓ S.θ) X ⊥

theorem jets_eq (ξ) (X : L.Sub ι) : S.jets ξ X = S.F.width / (S.ℓ * S.θ) * exc X ((S.K ξ S.θ).pow ι) := by
  rw [jets, Factor.jets, mass_strip S.scales.long.le, bot_sup_eq]; ring

theorem rk_kernel_eq_one_sub (t) : rk (S.K t S.h) = 1 - S.m := by
  rw [m, ← mass_strip (ξ := t) S.scales.long.le, ← S.F.corank_kernel_eq_mass_div_width (profile_strip S.scales.pos.le) (by simpa using S.scales.mass_add_mass_strip_le_width)]; simp

theorem excess_off_support {v a} {Y : (Loc (L := L) v a).Sub ι} (o : On S.F.sitesᶜ Y) (t) : exc Y ((redAt v a (S.K t S.h)).pow ι) = S.m * rk Y := by
  rw [excess_eq_rank_sub_rank_inf₂, rk_inf_pow_redAt o (by simp), rk_kernel_eq_one_sub]; ring

theorem block (r : Q.Regular x) {s t ξ : Posn} {b} {n : ℤ} (z : n ≠ 0) (e : t = s + n • x.1.frob) (min : min s.1 t.1 = ξ.1) (p : 0 ≤ ξ.1) {X : L.Sub ι}
    {Y : (Loc x.2 (S.θ * exp ξ.1 * Q.unit x)).Sub ι} (o : On S.F.sitesᶜ Y) (k : (S.K s S.θ).pow ι ≤ X) (g : Mat ι κ) (l : rk Y ≤ S.jets s X + b) (q : 0 ≤ b) :
    |rk (Y.map g) - S.jets s (X.map g)| ≤ b + (exc (redAt _ _ X) (Y ⊔ (redAt _ _ (S.K t S.h)).pow ι) + Q.loss x S.δ X (ker g)) / S.m +
      4 * (Nat.card ι + Nat.card κ) * S.ε + S.F.layerLoss x S.δ 0 (strip s S.ℓ S.θ) S.N (X.map g) + S.F.layerLoss x S.δ 0 (strip s S.ℓ S.θ) S.N (X ⊓ ker g) := by
  have pos := S.m_pos
  have thick := S.scales.thick
  have d : 2 * S.δ ≤ S.h * exp ξ.1 := S.shallow.trans (le_mul_of_one_le_right S.scales.pos.le (one_le_exp p))
  have far {μ : Type} [Finite μ] (U : L.Sub μ) : S.jets s U ≤ exc (Q.red x (S.θ * exp ξ.1) U) ((redAt _ _ (S.K t S.h)).pow μ) / S.m +
      4 * Nat.card μ * S.ε + S.F.layerLoss x S.δ 0 (strip s S.ℓ S.θ) S.N U ∧ 0 ≤ Nat.card μ * S.ε ∧ 0 ≤ S.F.layerLoss x S.δ 0 (strip s S.ℓ S.θ) S.N U := by
    have := S.scales.far_image (U := U) r.pos e z (min ▸ d) (by simp)
    rw [min, r.reductionRankModulo_eq (by positivity), zero_add, Factor.jetsOver_zero, Lax.map_pow, ← inv_div, ← div_eq_inv_mul] at this
    exact ⟨this, by positivity [S.scales.ε_pos], mul_nonneg (div_nonneg S.F.width_pos.le (profile_strip thick.le).mass_nonneg) (Finset.sum_nonneg (by simp))⟩
  obtain ⟨h₁, _, _⟩ := far (X.map g)
  obtain ⟨h₂, _, _⟩ := far (X ⊓ ker g)
  have h₃ : S.jets s X = S.jets s (X.map g) + S.jets s (X ⊓ ker g) := by
    rw [jets, jets, ← S.F.jets_comap g X (Class.bot _)]
    simp only [Factor.jets, excess_eq_rank_sub_rank_inf₂, bot_sup_eq, ← inf_sup_assoc_of_le _ k, inf_eq_right.2 k]
    linear_combination S.F.width / mass (strip s S.ℓ S.θ) * rk_sup_add_inf (X ⊓ ker g) ((S.K s S.θ).pow ι)
  have h₄ : exc (Q.red x (S.θ * exp ξ.1) (X.map g)) ((redAt _ _ X).map g) ≤ Q.loss x S.δ X (ker g) := by
    grw [← Q.loss_anti X _ (θ' := S.θ * exp ξ.1) (by nlinarith [S.scales.two_le, S.pos, exp_pos ξ.1])]
    rw [loss, r.reductionRankModulo_eq (by positivity), excess_of_ge₂ (Lax.map_le ..), redAt_comap _ Neutral.bot]; simp only [excess_eq_rank_sub_rank_inf₂, Spec.rk_eq, Lax.map_bot]
    linarith [rk_exact g X, rk_exact g (Q.red x (S.θ * exp ξ.1) X), (Q.red x (S.θ * exp ξ.1)).rk_eq X]
  have h₅ := excess_add_map_le (N := Q.red x (S.θ * exp ξ.1) (X ⊓ ker g)) (g := g) (by simpa using Lax.le_comap _ (inf_le_right (a := X) (b := ker g))) Y (redAt _ _ (S.K t S.h))
  grw [excess_triangle₄ _ ((redAt _ _ X).map g), h₄, excess_map_pow_le g _ Y, S.excess_off_support (Class.map _ o)] at h₁
  rw [S.excess_off_support o, S.excess_off_support (Class.map _ o), ← le_sub_iff_add_le] at h₅
  grw [h₅, excess_mono₃ ((redAt _ _).mono (inf_le_left (a := X))) le_rfl] at h₂
  simp only [add_div, sub_div, mul_div_cancel_left₀ _ pos.ne'] at h₁ h₂ ⊢
  have := div_nonneg (Q.loss_nonneg x S.δ X (ker g)) pos.le
  rw [abs_le]; constructor <;> linarith

variable (σ : PrimePlace L → PartialRankEmbedding P L) (ξ : Posn) (t : PrimePlace L → Posn) (c e : ℝ)

structure Side : Prop where
  nonneg : 0 ≤ ξ.1
  moves (x : _) : ∃ (s : Posn) (n : ℤ), n ≠ 0 ∧ t x = s + n • x.1.frob ∧ min s.1 (t x).1 = ξ.1 ∧ ∀ τ ≥ 0, σ x (S.K ξ τ) = S.K s τ
  mem (τ) : P (S.K ξ τ)
  small : ∀ τ ∈ Icc 0 S.θ, S.Small σ (c * S.m) (S.K ξ τ)

structure Carries (J : L.Sub ι) (A : PrimePlace L → L.Sub ι) : Prop where
  small : S.Small σ (c * S.m) J
  le : (S.K ξ S.θ).pow ι ≤ J
  off (x : _) : On S.F.sitesᶜ (A x)
  rk_le (x : _) : rk (A x) ≤ S.jets ξ J + e
  near : S.w (fun x => Q.reductionRankModulo x (S.θ * exp ξ.1) (σ x J) (A x ⊔ (S.K (t x) S.h).pow ι)) ≤ e * S.m

variable {S σ ξ t c e}

theorem Side.layers (s : S.Side σ ξ t c) {U : L.Sub ι} {n} (l : Nat.card ι * c ≤ n) (u : S.Small σ (2 * (n * S.m)) U) :
    ∃ b, Bdd b ∧ S.w b ≤ 14 * S.N * n ∧ ∀ x y, (∀ τ ≥ 0, σ x (S.K ξ τ) = S.K y τ) → S.F.layerLoss x S.δ 0 (strip y S.ℓ S.θ) S.N (σ x U) ≤ b x := by
  have := S.m_pos; have := S.scales.thick; have := S.scales.long; have := S.scales.pos; have := S.F.width_pos
  have k {j : ℝ} (p : 0 ≤ j) (q : j ≤ S.N) : S.Small σ (n * S.m) ((S.K ξ (j / S.N * S.θ)).pow ι) :=
    ((s.small _ ⟨by positivity, by grw [q, div_self_le_one, one_mul]⟩).pow ι).mono (by grw [← l, mul_assoc])
  refine ⟨fun x => S.m⁻¹ * ∑ j ∈ .range S.N, Q.loss x S.δ (σ x (U ⊓ (S.K ξ (j / S.N * S.θ)).pow ι)) (σ x ((S.K ξ ((j + 1) / S.N * S.θ)).pow ι)),
    by fun_prop, ?_, fun x y h => mul_le_mul ?_ (Finset.sum_le_sum fun j _ => ?_) (Finset.sum_nonneg (by simp)) (by positivity)⟩
  · expand_mean
    grw [Finset.sum_le_sum (s := .range S.N) fun j m => (u.inf (k j.cast_nonneg (mod_cast (Finset.mem_range.1 m).le))).loss
      (k (j := j + 1) (by positivity) (mod_cast Finset.mem_range.1 m))]
    apply le_of_eq; simp; field_simp; ring
  · rw [m, inv_div, mass_strip S.scales.long.le]; gcongr; linarith [S.scales.two_le]
  · rw [(σ x).map_inf u.1 (P.pow (s.mem _)), (σ x).map_pow (s.mem _), (σ x).map_pow (s.mem _), h _ (by positivity), h _ (by positivity)]; simp

theorem red_K_le (r : Q.Regular x) {s t : Posn} {τ} {n : ℤ} (e : t = s + n • x.1.frob) (min : min s.1 t.1 = ξ.1) (p : τ ∈ Icc 0 S.θ) :
    Q.red x (S.θ * exp ξ.1) (S.K s (τ + S.h)) ≤ twistAt _ _ (τ * exp ξ.1 * Q.unit x) ⊔ redAt _ _ (S.K t S.h) := by
  have := r.pos; have := S.scales.thick
  obtain rfl | q := p.1.eq_or_lt
  · rw [twistAt_eq_top (by positivity) (by simp)]; simp
  have h := S.F.reductionRankModulo_strips (ℓ := S.ℓ) r.pos e .zero S.scales.pos.le (le_add_of_nonneg_left p.1)
  rw [add_sub_cancel_right, min, r.reductionRankModulo_eq (by positivity)] at h
  simpa [sup_comm] using (lower_le_iff (v := x.2) (Z := Q.red x (S.θ * exp ξ.1) (S.K s (τ + S.h))) (Z' := redAt _ _ (S.K t S.h))
    (.lower (b := τ * exp ξ.1 * Q.unit x) (by positivity) (by grw [p.2]))).1 (by simpa using h)

theorem Carries.length {J : L.Sub ι} {A} (j : S.Carries σ ξ t c e J A) (s : S.Side σ ξ t c) (f : Mat ι κ) {τ : κ → ℝ} (p : ∀ k, τ k ∈ Icc 0 (S.θ - S.h)) :
    S.w (fun x => |lenIn Q x (fun k => τ k * exp ξ.1) f (A x) / (S.θ * exp ξ.1) + (∑ᶠ k, (1 - τ k / S.θ) - S.jets ξ (J.map f ⊔ box fun k => S.K ξ (τ k + S.h)))|) ≤
      2 * e + (Nat.card ι + Nat.card κ + 1) * (9 * S.ε + (28 * S.N + 2) * c) := by
  have := Fintype.ofFinite κ
  have pos := S.m_pos; have thick := S.scales.thick; have thin := S.scales.pos; have long := S.scales.long; have := S.scales.ε_pos
  have c0 : 0 ≤ c := nonneg_of_mul_nonneg_left j.small.nonneg pos
  have e0 : 0 ≤ e := nonneg_of_mul_nonneg_left ((S.w.nonneg (by simp)).trans j.near) pos
  have q k : τ k + S.h ∈ Icc 0 S.θ := by constructor <;> linarith [(p k).1, (p k).2]
  have q' k : τ k ∈ Icc 0 S.θ := ⟨(p k).1, by linarith [(p k).2]⟩
  set n : ℝ := Nat.card ι + Nat.card κ + 1 with hn
  have i0 : 0 ≤ Nat.card ι * c := by positivity
  have E := Random.Small.box fun k => s.small _ (q k)
  have X := (j.small.prod E).mono (c' := n * c * S.m) (by rw [hn]; nlinarith)
  let g : Mat (ι ⊕ κ) κ := f.comp .fst + .snd
  have Z : S.Small σ 0 (ker g) := ⟨by in_class, by in_class, by simp [Neutral.ht_eq (Neutral.comap Neutral.bot)], by simp [P.bot]⟩
  obtain ⟨b₁, _, w₁, l₁⟩ := s.layers (by rw [hn]; linarith) (X.map g)
  obtain ⟨b₂, _, w₂, l₂⟩ := s.layers (n := n * c) (by rw [hn, Nat.card_sum]; push_cast; linarith) ((X.inf Z).mono (by simp))
  refine (S.mono (g := fun x => e + Nat.card κ * S.ε + (Q.reductionRankModulo x (S.θ * exp ξ.1) (σ x J) (A x ⊔ (S.K (t x) S.h).pow ι) +
    Q.loss x S.δ (σ x (J.prod (box fun k => S.K ξ (τ k + S.h)))) (σ x (ker g))) / S.m + 4 * (Nat.card (ι ⊕ κ) + Nat.card κ) * S.ε + b₁ x + b₂ x) fun x r => ?_).trans ?_
  swap
  · expand_mean; grw [w₁, w₂, j.near, X.loss Z, Nat.card_sum]; push_cast; rw [hn]; field_simp
    linarith [show 0 ≤ S.m * (5 * Nat.card ι + 9) * S.ε by positivity]
  obtain ⟨y, k, z, cross, min, move⟩ := s.moves x
  have u := r.pos
  have a : 0 < S.θ * exp ξ.1 * Q.unit x := by positivity
  have same {μ : Type} [Finite μ] {U : L.Sub μ} (m : P U) : S.jets y (σ x U) = S.jets ξ U := by
    rw [jets_eq, jets_eq, ← move _ thick.le, ← (σ x).map_pow (s.mem _), (σ x).exc_apply_apply m (P.pow (s.mem _))]
  have le : (S.K ξ S.θ).pow κ ≤ box fun k => S.K ξ (τ k + S.h) :=
    fun _ h => mem_box.2 fun k => S.F.K_anti (profile_strip (q k).1) (by profile) (strip_mono (q k).2) (mem_pow.1 h k)
  let B : (Loc x.2 (S.θ * exp ξ.1 * Q.unit x)).Sub κ := box fun k => twistAt _ _ (τ k * exp ξ.1 * Q.unit x)
  have deep k : τ k * exp ξ.1 * Q.unit x ∈ Icc 0 (S.θ * exp ξ.1 * Q.unit x) := ⟨by positivity [(p k).1], by grw [(q' k).2]⟩
  have rB : rk B = ∑ k, (1 - τ k / S.θ) := by
    simp only [B, box_eq_pi, rk_reindex, rk_pi, rk_twistAt _ (deep _).1 (deep _).2]; congr! 2; field_simp
  have rE : rk B ≤ S.jets ξ (box fun k => S.K ξ (τ k + S.h)) + Nat.card κ * S.ε := by
    rw [rB, jets_eq, show exc _ ((S.K ξ S.θ).pow κ) = ∑ k, exc (S.K ξ (τ k + S.h)) (S.K ξ S.θ) by rw [← excess_pi₂, ← excess_reindex _ _ (.prodPUnit κ), ← box_eq_pi, ← box_eq_pi]; rfl]
    rw [Nat.card_eq_fintype_card, ← Finset.card_univ, ← nsmul_eq_mul, ← Finset.sum_const, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun k _ => ?_
    have := S.F.width_mul_excess_kernel_add (profile_strip (ξ := ξ) (ℓ := S.ℓ) (q k).1) (profile_strip (ξ := ξ) (ℓ := S.ℓ) (sub_nonneg.2 (q k).2)) (by
      simpa [mass_strip long.le, ← mul_add] using S.scales.wide_strip (ξ := ξ))
    rw [← strip_add, add_sub_cancel, mass_strip long.le] at this
    rw [div_mul_eq_mul_div, this]; field_simp; linarith [S.scales.thin]
  have h := S.block r z cross min s.nonneg (X := σ x (J.prod (box fun k => S.K ξ (τ k + S.h)))) (Y := (redAt _ _ (A x)).prod B) (b := e + Nat.card κ * S.ε)
    (Class.prod _ (on_redAt (j.off x)) (Class.inter _ fun _ => Class.comap _ on_twistAt))
    (by rw [← move _ thick.le, ← (σ x).map_pow (s.mem _)]; exact (σ x).mono (P.pow (s.mem _)) X.1 (by grw [← j.le, ← le]; intro; simp)) g
    (by rw [same X.1, jets, ← Lin.Sub.prod_bot, Factor.jets_prod, rk_prod, Spec.rk_eq]; linarith [j.rk_le x]) (by positivity)
  have kσ : σ x (ker g) = ker g := by simp [P.bot]
  rw [← (σ x).map_map g X.1, same (P.map X.1), ← kσ, ← (σ x).map_inf X.1 Z.1] at h
  grw [l₁ x y move, l₂ x y move] at h
  refine le_trans (le_of_eq ?_) (h.trans ?_)
  · rw [map_prod_add, map_prod_add, lenIn, length_eq _ _ a deep, exc, finsum_eq_sum_of_fintype, ← rB]; congr 1; simp only [B]; field_simp; ring
  gcongr
  rw [(σ x).map_prod j.small.1 E.1, Lax.map_prod, Lin.Sub.pow_sum, ← Lin.Sub.prod_sup, excess_prod₂, r.reductionRankModulo_eq (by positivity)]
  refine (add_le_add (excess_mono₃ le_rfl ?_) (excess_eq_zero₂.2 ?_).le).trans (add_zero _).le
  · rw [redAt_sup_iff.2 (by simpa using redAt_inf_pow (S.F.indep_K (j.off x) _)), Lax.map_pow]
  · rw [box_eq_pi, (σ x).map_reindex _ (P.pi fun _ => s.mem _), (σ x).map_pi fun _ => s.mem _, ← box_eq_pi, Lax.map_box]
    simp only [move _ (q _).1]
    grw [box_mono fun k => red_K_le r cross min (q' k), box_eq_pi, pi_sup, reindex_sup, ← box_eq_pi, ← box_eq_pi]; rfl

end Setting
end RankTwoForms.Square.Mirror
