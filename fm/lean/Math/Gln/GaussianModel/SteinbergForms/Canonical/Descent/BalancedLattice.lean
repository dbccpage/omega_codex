import Gln.GaussianModel.SteinbergForms.Canonical.Descent.Maps

noncomputable section
namespace SteinbergForms.Canonical
open GaussianFoundations GaussianFoundations.Galois Maass RankTwoForms ValuedField Lin.Sub

variable {K : Lin} [Tensor K] [ValuedField K] {P ι κ : Type} [Finite ι] [Finite κ] {U V : Set Site} {θ γ ε e μ ν : ℝ}

theorem len_sup_pow (M I : K.Mod ι) (A : K.Sub Unit) (a : On Uᶜ A) (m : Lies U M := by sites) (i : Lies U I := by sites) (w : M ≲ I := by within) :
    len M (I ⊔ sub (A.pow ι)) = exc ⊤ A * len M I := by
  simpa using len_smul_target_right (A := ⊥) (Class.bot _) a (ball 0) M I (by within) (by simpa)

theorem len_inf_pow_le (M I : K.Mod ι) (W A : K.Sub Unit) (a : On Uᶜ A) (o : On Uᶜ W := by sites) (m : Lies U M := by sites) (i : Lies U I := by sites)
    (w : M ≲ I := by within) : len (M ⊓ (sub W).pow ι) (I ⊔ sub (A.pow ι)) ≤ exc W A * len M I := by
  have h := len_smul_target_right (A := ⊥) (Class.bot _) a (lat W) M I (by within) (by simpa)
  rw [lat_smul, lat_smul] at h
  refine (len_mono_right _ (sup_le_sup_right (inf_le_left (b := (sub W).pow ι)) _) ?_).trans_eq (by simpa using h)
  rw [← lat_smul, ← lat_smul]; exact (Within.smul .rfl w).trans_le le_sup_left

theorem bdd_len {M Z : P → K.Mod ι} (θ : ℝ) (m : ∀ y, M y ≤ ball 0 := by intros; first | assumption | simp) (z : ∀ y, ball θ ≤ Z y := by intros; order) :
    Bdd fun y => len (M y) (Z y) := bdd_len_of_twist θ fun y => ((twist θ).mono (m y)).trans (by simpa using z y)

theorem top_eq_socle {M J : K.Mod ι} (p : 0 ≤ θ) (w : M ≲ J) : len M (J ⊔ twist θ M) = len (M ⊓ twist (-θ) J) J := by
  have a := len_eq_of_le_left (twist_le M p) J w
  have b := len_twist θ M (twist (-θ) J) (w.trans (within_twist ..))
  rw [len_eq_of_le_right M (le_twist J (neg_nonpos.2 p)) w, sup_comm] at a
  rw [twist_twist, add_neg_cancel, twist_zero] at b; linarith

theorem len_root_le {Q : K.Sub ι} {Y Θ} (l : Y ≤ lat Q) (p : 0 < θ) (k : θ ≤ Θ) (Γ) :
    len (lat Q ⊓ twist (-θ) Y) (ball Θ ⊔ sub Γ) + len Y (ball θ ⊔ sub Γ) ≤ len Y (ball Θ ⊔ sub Γ) + θ * exc Q Γ := by
  have i := l.trans (lat_le_ball _)
  have a := len_eq_of_le_left (twist_le (lat Q ⊓ twist (-θ) Y) p.le) (ball Θ ⊔ sub Γ)
  have b := len_sub_le (lat Q ⊓ twist (-θ) Y) (twist θ (lat Q ⊓ twist (-θ) Y) ⊔ ball Θ) Γ Q p.le le_sup_left
  have c := len_eq_of_le_right Y (sup_le_sup_right (ball_le_ball k) (sub Γ))
  have d := len_mono_left (show twist θ (lat Q ⊓ twist (-θ) Y) ≤ Y ⊓ (ball θ ⊔ sub Γ) by
    rw [Hom.map_inf, twist_twist, add_neg_cancel, twist_zero, twist_lat]; order) (ball Θ ⊔ sub Γ)
  rw [len_of_le (le_sup_of_le_right (inf_le_of_left_le (lat_le_sub Q))), sup_assoc] at b; linarith

structure Balanced (w : Weight P) (U : Set Site) (Q : K.Sub Unit) (A : P → K.Sub Unit) (μ θ e : ℝ) : Prop where
  countable : U.Countable
  pos : 0 < μ ∧ 0 < θ ∧ 0 < rk Q ∧ 0 ≤ e
  on_space : On U Q
  on (y) : On U (A y)
  exc_eq (y) : exc ⊤ (A y) = μ
  onto (y) : ball 0 ≤ lat Q ⊔ sub (A y)
  le : ∀ S ≤ lat Q, len S (ball θ) ≤ rk Q / μ * (w fun y => len S (ball θ ⊔ sub (A y))) + e * θ * rk Q

namespace Balanced
variable {w : Weight P} [w.IsMean] {Q Γ : K.Sub Unit} {A Z : P → K.Sub Unit} (h : Balanced w U Q A μ θ e) (cV : V.Countable) (d : Disjoint U V)
  (oZ : ∀ y, On V (Z y)) (z : ∀ y, exc ⊤ (Z y) = ν) (box : ∀ᶠ y in w.ae, Γ ≤ A y ⊔ Z y) (pν : 0 < ν)
include h d oZ z box pν

theorem le_len {Y} (l : Y ≤ lat Q) (o : Lies U Y) : ν * (len Y (ball θ) - e * θ * rk Q) ≤ len Y (ball θ ⊔ sub Γ) := by
  obtain ⟨pμ, pθ, pQ, -⟩ := h.pos
  have oA := h.on
  have i := l.trans (lat_le_ball _)
  have k := w.mul_lenHull_le_of_lenShare (Z := ball 0) (M := Y) (B := fun y => ball θ ⊔ sub (A y)) (C := fun y => ball θ ⊔ sub (A y) ⊔ sub (Z y)) (y := ν) (ε := 0)
    h.countable (rk Q / μ) (by simp) fun J j _ => by
      have e y := len_sup_pow (U := U) J (ball θ ⊔ sub (A y)) (Z y) (by sites)
      simp_all [Weight.lenShare]
  have a : len Y (ball θ) - e * θ * rk Q ≤ w.lenHull (rk Q / μ) Y fun y => ball θ ⊔ sub (A y) := w.le_lenHull fun J j v => by
    have := h.le J (j.trans l); have := len_triangle Y J (ball θ); unfold Weight.lenShare; linarith
  have b := w.lenHull_le_inf (rk Q / μ) Y (fun y => ball θ ⊔ sub (A y) ⊔ sub (Z y)) (ball θ ⊔ sub Γ)
  rw [Weight.lenShare, w.congr_ae (g := fun _ => 0) (box.mono fun y b => len_of_le (by grw [b, Hom.map_sup]; order)) (bdd_len θ fun _ => inf_le_of_left_le i)] at b
  simp only [ball_smul, twist_zero] at k; simp at b
  nlinarith

include cV

theorem exists_deep_ratio {Θ} (deep : θ ≤ Θ)
    {R : Set Site} (cR : R.Countable) (oΓ : On (V ∪ U) Γ) (r : exc Q Γ ≤ (1 + γ ^ 2) * ν * rk Q) (g : 0 < γ) (g₁ : γ ≤ 1) (s : 2 * ν ≤ 1) (l : e ≤ γ ^ 2)
    (p : 0 < ε) : ∃ (W : K.Sub Unit) (Y : _) (T : Set Site), T.Countable ∧ Disjoint R T ∧ On (V ∪ T) W ∧ rk W = (1 + γ) * ν ∧ Lies U Y ∧ Y ≤ lat Q ∧
      len (lat Q) (Y ⊔ ball θ) ≤ 3 * γ * θ * rk Q ∧ len Y (lat (Q ⊓ W) ⊔ (ball Θ ⊔ sub Γ)) ≤ ε ∧
        (w fun y => len (ball 0) (lat W ⊔ ball θ ⊔ sub (A y) ⊔ sub (Z y))) ≤ 5 * γ * θ * μ * ν := by
  obtain ⟨pμ, pθ, pQ, pe⟩ := h.pos
  have oA := h.on; have oQ := h.on_space
  obtain ⟨δ, pδ, δ₁, δ₂, δ₃⟩ : ∃ δ > 0, δ ≤ ε ∧ δ ≤ γ ^ 2 * θ * ν * rk Q ∧ δ ≤ γ * θ * μ * ν := ⟨_, by positivity, min_le_left .., le_min_iff.1 (min_le_right ..)⟩
  obtain ⟨G, T, Y, sec, dR, oX, oJ, m, -, b⟩ := IsPencil.exists_hall (S := ball 0) (X := lat Q) (J := ball Θ ⊔ sub Γ) (r := (1 + γ) * ν)
    ⟨cV, by simp; within, by sites, by sites⟩ cR (by simp; nlinarith) pδ
  have oY : Lies U Y := m.lies (by sites) (by sites)
  have oG := sec.on_sites
  have le := m.le; have wi := m.within
  have oY' : Lies Tᶜ Y := m.lies oX (by rwa [Set.union_eq_right.2 sec.disjoint.subset_compl_right])
  have i := le.trans (lat_le_ball _)
  have GQ : G • lat Q ≤ lat (Q ⊓ span G) := le_inf (by simpa [and_comm] using le_sub_span (G • lat Q)) ((smul_le_self sec.le).trans (lat_le_ball _))
  have a := m.eq.trans_le (IsPencil.hallLen_le (Y := lat Q ⊓ twist (-θ) Y) ⟨cV, by simp; within, by sites, by sites⟩ _ inf_le_left (within_inf_iff.2 ⟨.rfl, wi.trans (within_twist ..)⟩))
  simp only [ball_smul, twist_zero] at a b
  replace b := (len_mono_right Y (sup_le_sup_right ((smul_le_right le).trans GQ) (ball Θ ⊔ sub Γ))).trans b
  have t := len_root_le le pθ deep Γ
  have mo := len_eq_of_le_right (lat Q) (le_twist Y (neg_nonpos.2 pθ.le)) wi
  rw [← top_eq_socle pθ.le wi, twist_lat, inf_comm (sub Q), ← sup_inf_assoc_of_le _ (le.trans (lat_le_sub _)), len_inf_of_le (lat_le_sub _)] at mo
  rw [len_inf] at a
  have k := h.le_len d oZ z box pν le oY
  have sp := len_eq_of_le_left le (ball θ)
  rw [len_lat_ball Q pθ.le] at sp
  have co : len (lat Q) (Y ⊔ ball θ) ≤ 3 * γ * θ * rk Q := le_of_mul_le_mul_left (by
    linear_combination a + t + θ * r + k + ν * sp - (1 + γ) * ν * mo + pδ.le + δ₂ + θ * ν * rk Q * l) (mul_pos g pν)
  refine ⟨span G, Y, T, sec.countable, dR, by sites, sec.rk_eq, oY, le, co, b.trans δ₁, ?_⟩
  have B : Bdd fun y => len Y (ball θ ⊔ sub (A y)) := bdd_len θ
  have j : μ * (1 - 4 * γ) * θ ≤ w fun y => len Y (ball θ ⊔ sub (A y)) := le_of_mul_le_mul_left (by
    rw [← mul_assoc, ← mul_assoc, div_mul_cancel₀ _ pμ.ne']
    linear_combination h.le Y le + sp + co + θ * rk Q * l + γ * θ * rk Q * g₁) (div_pos pQ pμ)
  refine (w.mono_ae (g := fun y => ν * (θ * μ - len Y (ball θ ⊔ sub (A y))) + δ) (box.mono fun y x => ?_) (bdd_len θ)).trans (by simp; nlinarith)
  have u := len_sup_pow (U := U) (ball 0) (Y ⊔ (ball θ ⊔ sub (A y))) (Z y) (by sites)
  have v := len_eq_of_le_left i (ball θ ⊔ sub (A y))
  have f := len_sup_pow (U := ∅) (ball 0 : K.Mod Unit) (ball θ) (A y) (by simp [on_univ])
  simp only [pow_unit, z, h.exc_eq, len_ball_ball pθ.le, Nat.card_unique] at u f
  set W := span G
  have c := len_eq_of_le_left i (lat W ⊔ ball θ ⊔ sub (A y) ⊔ sub (Z y))
  have c₁ := len_mono_right (ball 0) (show Y ⊔ (ball θ ⊔ sub (A y)) ⊔ sub (Z y) ≤ Y ⊔ (lat W ⊔ ball θ ⊔ sub (A y) ⊔ sub (Z y)) by order)
  have c₂ := len_mono_right Y (show lat (Q ⊓ span G) ⊔ (ball Θ ⊔ sub Γ) ≤ lat W ⊔ ball θ ⊔ sub (A y) ⊔ sub (Z y) by grw [← deep, x, inf_le_right, Hom.map_sup]; order)
  push_cast at f
  linear_combination c + c₁ + c₂ + b + u - ν * v + ν * f

theorem exists_ratio {R : Set Site} (cR : R.Countable) (oΓ : On (V ∪ U) Γ) (r : exc Q Γ ≤ (1 + γ ^ 2) * ν * rk Q) (g : 0 < γ) (g₁ : γ ≤ 1) (s : 2 * ν ≤ 1) (l : e ≤ γ ^ 2)
    (p : 0 < ε) : ∃ (W : K.Sub Unit) (Y : _) (T : Set Site), T.Countable ∧ Disjoint R T ∧ On (V ∪ T) W ∧ rk W = (1 + γ) * ν ∧ Lies U Y ∧ Y ≤ lat Q ∧
      len (lat Q) (Y ⊔ ball θ) ≤ 3 * γ * θ * rk Q ∧ len Y (lat (Q ⊓ W) ⊔ (ball θ ⊔ sub Γ)) ≤ ε ∧
        (w fun y => len (ball 0) (lat W ⊔ ball θ ⊔ sub (A y) ⊔ sub (Z y))) ≤ 5 * γ * θ * μ * ν := h.exists_deep_ratio cV d oZ z box pν le_rfl cR oΓ r g g₁ s l p

theorem exists_absorb {R : Set Site} (cR : R.Countable) (oΓ : On (V ∪ U) Γ) (r : exc Q Γ ≤ (1 + γ ^ 2) * ν * rk Q) (g : 0 < γ) (g₁ : γ ≤ 1) (s : 2 * ν ≤ 1) (l : e ≤ γ ^ 2)
    (dR : Disjoint R (U ∪ V)) {S : K.Mod κ} (i : S ≤ ball 0) (o : Lies Uᶜ S) : ∃ (W : K.Sub Unit) (M : _), On (R ∪ U)ᶜ W ∧ rk W = (1 + γ) * ν ∧ M ≤ (lat (Q ⊓ W)).pow κ ∧
      len (lat Q • S) (M ⊔ (ball θ ⊔ sub (Γ.pow κ))) ≤ γ * θ * rk Q * (3 * rk (span S) + ν) ∧
      ∀ (t : P → K.Map κ Unit) (I : P → K.Mod Unit), (∀ y, (t y).act (ball 0) ≤ ball 0 ∧ On R (t y).graph ∧ ball θ ≤ I y ∧ Lies R (I y)) →
        (w fun y => len ((t y).act M) (I y ⊔ sub (A y))) ≤ μ * (w fun y => len S ((t y).submodulePreimage (I y) ⊔ sub ((Z y).pow κ))) + 6 * γ * θ * μ * ν := by
  obtain ⟨pμ, pθ, pQ, pe⟩ := h.pos
  have oA := h.on; have oQ := h.on_space
  obtain ⟨ε, pε, small⟩ := exists_pos_mul_lt (show 0 < γ * θ * rk Q * ν by positivity) (Nat.card κ)
  obtain ⟨W, Y, T, -, dT, oW, rW, oY, le, co, b, cok⟩ := h.exists_ratio cV d oZ z box pν (cR.union h.countable) oΓ r g g₁ s l pε
  set J : K.Mod κ := ball θ ⊔ sub (Γ.pow κ) with eJ
  refine ⟨W, (lat (Q ⊓ W)).pow κ ⊓ (S ⊔ J), by sites, rW, inf_le_left, ?_, fun t I k => ?_⟩
  · set Y' := Y ⊔ twist θ (lat Q) with eY
    have le' : Y' ≤ lat Q := sup_le le (twist_le _ pθ.le)
    have oY' : Lies U Y' := by sites
    have wY : lat Q ≲ Y' := by rw [eY]; within
    have x : Y' • S ≤ S := smul_le_self (le'.trans (lat_le_ball _))
    have wS : S ≲ J := by rw [eJ]; within
    have u := len_smul_left (lat Q) Y' S
    rw [eq_len, len_twist_self S zero_le_one, show len (lat Q) Y' = len (lat Q) (Y ⊔ ball θ) by
      rw [eY, twist_lat, inf_comm, ← sup_inf_assoc_of_le _ (le.trans (lat_le_sub _)), len_inf_of_le (lat_le_sub _)]] at u
    have v : len (Y' • S) ((lat (Q ⊓ W)).pow κ ⊓ (S ⊔ J) ⊔ J) ≤ Nat.card κ * ε := by
      rw [inf_comm, inf_sup_assoc_of_le _ le_sup_right, inf_comm, len_inf_of_le (le_sup_of_le_left x)]
      refine (len_mono_left (smul_le_pow i) _ ((pow_mono (le'.trans (lat_le_ball _))).trans_within (by rw [eJ]; simp; within))).trans ?_
      rw [eJ, Lax.map_pow, ← ball_pow, ← pow_sup, ← pow_sup, len_pow (w := (le'.trans (lat_le_ball _)).trans_within (by within)), eY, len_sup_of_le (by rw [twist_lat]; order)]; gcongr
    have := len_triangle (lat Q • S) (Y' • S) ((lat (Q ⊓ W)).pow κ ⊓ (S ⊔ J) ⊔ J) (wY.smul .rfl)
    nlinarith [rk_nonneg (span S)]
  set M := (lat (Q ⊓ W)).pow κ ⊓ (S ⊔ J)
  have pw y {X : K.Sub Unit} (x : On Rᶜ X) : (t y).act (sub (X.pow κ)) ≤ sub X := by have := (k y).2.1; simpa using act_pow_le (t y) X
  have iM y : (t y).act M ≤ lat W := le_inf ((act_mono _ (inf_le_of_left_le (by rw [Lax.map_pow]; exact pow_mono ((lat_le_sub _).trans (sub.mono inf_le_right))))).trans
    (pw y (by sites))) ((act_mono _ (inf_le_of_left_le (by simpa using pow_mono (κ := κ) (lat_le_ball (Q ⊓ W))))).trans (k y).1)
  have tθ y : (t y).act (ball θ) ≤ I y := le_trans (by simpa [← act_twist] using (twist θ).mono (k y).1) (k y).2.2.1
  have B₁ : Bdd fun y => len S ((t y).submodulePreimage (I y) ⊔ sub ((Z y).pow κ)) := bdd_len θ (fun _ => i) fun y => le_sup_of_le_left (act_le_iff.1 (tθ y))
  have B₂ : Bdd fun y => len (ball 0) (lat W ⊔ ball θ ⊔ sub (A y) ⊔ sub (Z y)) := bdd_len θ
  refine (w.mono_ae (g := fun y => μ * len S ((t y).submodulePreimage (I y) ⊔ sub ((Z y).pow κ)) + γ * θ * μ * ν + len (ball 0) (lat W ⊔ ball θ ⊔ sub (A y) ⊔ sub (Z y)))
    (box.mono fun y x => ?_) (bdd_len θ (fun y => (iM y).trans (lat_le_ball _)) fun y => le_sup_of_le_left (k y).2.2.1)).trans (by simp only [Lax.map_pow] at B₁; simp; linarith)
  obtain ⟨int, ot, lI, oI⟩ := k y
  have wI : ball 0 ≲ I y := Within.trans_le (by simp) lI
  have wS : S ≲ (t y).submodulePreimage (I y) := i.trans_within (Within.trans_le (by simp) (act_le_iff.1 (tθ y)))
  have iS := (act_mono (t y) i).trans int
  have a₁ := len_le_add_lost (iM y) (le_sup_left : I y ⊔ sub (A y) ≤ _ ⊔ sub (Z y))
  have a₂ := len_inf_pow_le (U := R) (ball 0) (I y) W (A y) (by sites)
  have a₃ := len_eq_of_le_left (lat_le_ball W) (I y ⊔ sub (A y) ⊔ sub (Z y))
  have a₄ := len_sup_pow (U := Vᶜ) (ball 0) (I y ⊔ sub (A y)) (Z y) (by sites)
  have a₅ := len_sup_pow (U := R) (ball 0) (I y) (A y) (by sites)
  have a₆ := len_mono_right (ball 0) (show lat W ⊔ ball θ ⊔ sub (A y) ⊔ sub (Z y) ≤ lat W ⊔ (I y ⊔ sub (A y) ⊔ sub (Z y)) by order)
  have a₇ := len_mono_right (ball 0) lI
  have a₈ := len_sup_pow (U := Uᶜ) ((t y).act S) (I y ⊔ sub (Z y)) (A y) (by sites)
  have a₉ : len ((t y).act M) (I y ⊔ sub (A y) ⊔ sub (Z y)) ≤ len ((t y).act S) (I y ⊔ sub (Z y) ⊔ sub (A y)) := by
    rw [sup_right_comm, ← len_sup ((t y).act S)]
    refine len_mono_left ((act_mono _ inf_le_right).trans ?_) _
    grw [act_sup, eJ, act_sup, tθ, pw y (by sites), x, Hom.map_sup]; order
  have a₀ : len ((t y).act S) (I y ⊔ sub (Z y)) ≤ len S ((t y).submodulePreimage (I y) ⊔ sub ((Z y).pow κ)) := by
    rw [len_image (t y) S (I y ⊔ sub (Z y))]; exact len_mono_right _ (sup_le (preact_mono _ le_sup_left) (act_le_iff.1 (le_sup_of_le_right (pw y (by sites)))))
  have eW : exc W (A y) = (1 + γ) * ν * μ := by
    rw [← h.exc_eq y, ← rW, excess_of_ge₂ le_top]; simpa using exc_pow_eq_rk_mul_one_sub (X := W) (Q := A y) (by sites)
  simp only [pow_unit, z, h.exc_eq, eW, len_ball_ball pθ.le, Nat.card_unique, Nat.cast_one] at a₂ a₄ a₅ a₇ a₈
  rw [inf_comm] at a₂; change len (lat W) _ ≤ _ at a₂
  linear_combination a₁ + a₂ + a₃ - a₄ - ν * a₅ + a₆ + γ * ν * μ * a₇ + a₈ + a₉ + μ * a₀

end Balanced
end SteinbergForms.Canonical
