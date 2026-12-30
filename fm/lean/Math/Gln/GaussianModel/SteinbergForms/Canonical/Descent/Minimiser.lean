import Gln.GaussianModel.SteinbergForms.Canonical.Descent.Congruences

noncomputable section
namespace SteinbergForms.Canonical
open GaussianFoundations GaussianFoundations.Galois Maass RankTwoForms ValuedField Lin.Sub Filter Filling Cover.Lengths

variable {K : Lin} [Tensor K] [ValuedField K] {U V R : Set Site} {θ γ γ' ε e μ ν k c v : ℝ} {Q Γ : K.Sub Unit}

section
theorem exists_section {P : Type} {w : Weight P} [w.IsMean] (A : P → K.Sub Unit) [w.IsMeanExchangeable A] {X : K.Mod Unit} (cU : U.Countable) (cR : R.Countable) (d : Disjoint R U)
    (o : ∀ y, On U (A y)) (x : Lies Rᶜ X) (i : X ≤ ball 0) (lo : 0 ≤ v) (hi : v ≤ rk (span X)) (l : ∀ y, exc (span X) (A y) ≤ v) (pθ : 0 < θ) (p : 0 < ε) :
    ∃ G, Lies Rᶜ G ∧ X ⊓ sub (span G) = G ∧ rk (span G) = v ∧ (w fun y => len X (G ⊔ (ball θ ⊔ sub (A y)))) ≤ θ * ε := by
  obtain ⟨T, s, cT, t⟩ := Lies.exists_countable x
  obtain ⟨G, Q, β, sec, dQ, B, -, b, h⟩ := exists_isSection_mean (X := X) w A (fun y => On.inl (o y)) (cU.union cT) cR hi p
  refine ⟨G, by have := sec.on_sites; sites, sec.saturated, sec.rk_eq, (w.mono (g := (θ * β ·)) (fun y => ?_) (bdd_len θ)).trans (by simp; gcongr)⟩
  refine le_trans (len_mono_right X (by gcongr; simpa using (twist θ).mono i)) ((h y θ pθ.le).trans_eq ?_)
  simp [l]

end

variable [SteinbergRankThree.Datum] {n : ℕ} [n.AtLeastTwo] {Y : Fibre n K} {κ : Type} [Fintype κ] {E : Filling.Divisor n} {A Z : Y.Pt → K.Sub Unit} {A' Z' : K.Sub Unit}
  {X : K.Sub (Fin (Y.dim E))} {X' : K.Mod (Fin (Y.dim E))} [Y.gauss.mean.IsMeanExchangeable A]

namespace Balanced
variable (h : Balanced Y.gauss.mean U Q A μ θ e)
include h

omit [n.AtLeastTwo] [Y.gauss.mean.IsMeanExchangeable A] in
theorem excess_space₂ (y) : exc Q (A y) = μ := by
  rw [← h.exc_eq y, exc, exc, top_sup_eq, show Q ⊔ A y = ⊤ by simpa using span.mono (h.onto y)]

omit [n.AtLeastTwo] [Y.gauss.mean.IsMeanExchangeable A] in
theorem le_rk : μ ≤ rk Q := by simpa using Y.gauss.mean.mono fun y => (h.excess_space₂ y).ge.trans (excess_le_rk₂ ..)

variable (a : Reads Y A A') (dY : Disjoint Y.sites U) (x : X ≤ Y.gauss.jets E) (oX : On Y.sites X) (l : X' ≤ lat X) (wX : lat X ≲ X') (oX' : Lies Y.sites X')
  (few : len ((lat X).right Unit) ((ball θ ⊔ sub A').left _) ≤ θ * μ * (1 + γ') * rk X) (g' : 0 < γ')
include a dY x oX l wX oX' few g'

theorem fill {C : K.Sub Unit} {S} (oC : On (Y.sites ∪ U)ᶜ C) (oS : Lies Y.sitesᶜ S) (lo : twist θ (lat (Q ⊓ C)) ≤ S) (hi : S ≤ lat (Q ⊓ C)) (p : 0 < ε) :
    len (lat (Q ⊓ C) ⊡ lat X) (S ⊡ X' ⊔ (ball θ ⊔ sub A').left _) ≤
      μ * (rk C * len (lat X) X' + rk (Y.frame E) * (len (lat (Q ⊓ C)) S / rk Q + θ * (γ' * rk C + e + ε))) := by
  obtain ⟨pμ, pθ, pQ, pe⟩ := h.pos
  have oA := h.on; have oQ := h.on_space; have oA' := a.on h.countable oA
  have pC := rk_nonneg C; have pE := rk_nonneg (Y.frame E)
  have sp : span S = Q ⊓ C := le_antisymm (by simpa using span.mono hi) (by simpa using span.mono lo)
  have r : rk (Q ⊓ C) = rk Q * rk C := by simpa using rk_inf_pow (X := Q) (Q := C) (by sites)
  have i := hi.trans (lat_le_ball _)
  obtain ⟨G, oG, sat, rG, cok⟩ := exists_section (w := Y.gauss.mean) (v := μ * rk C) A h.countable Y.countable dY oA oS i (by positivity) (by grw [sp, r, h.le_rk])
    (fun y => by
      rw [sp, ← h.excess_space₂ y, ← excess_inf_pow₃ (X := Q) (X' := A y) (Q := C) (by sites) (by sites), pow_unit]; exact excess_mono₃ le_rfl inf_le_left) pθ (mul_pos pμ p)
  have le : G ≤ S := sat ▸ inf_le_left
  have iG := le.trans i
  set J := (ball θ ⊔ sub A').left (Fin (Y.dim E))
  have wJ {M} (m : M ≤ ball 0) : M ≲ J := within_left m le_sup_left
  have top := wJ (product_le_ball (lat_le_ball (Q ⊓ C)) (lat_le_ball X))
  have a₁ := len_eq_of_le_left (product_mono hi l) J top
  have a₂ : len (lat (Q ⊓ C) ⊡ lat X) J ≤ rk C * (θ * μ * (1 + γ') * rk X) := by
    rw [← pow_unit (Q := C), ← lat_smul_lat, lat_smul_product C _ _ oC, len_lat_smul C _ J oC (by sites) (by unfold J; sites) (wJ (product_le_ball (lat_le_ball Q) (lat_le_ball X))),
      pow_unit]
    gcongr; exact (len_mono_left (by simpa using product_mono_left (Z := lat X) (lat_le_ball Q)) J (wJ (by grw [lat_le_ball, ball_right]))).trans few
  have a₃ := len_triangle (G ⊡ lat X) (G ⊡ X') J (wX.imp fun t k => by rw [← product_twist]; exact product_mono_right k) (wJ (product_le_ball iG (l.trans (lat_le_ball X))))
  rw [len_product_right G (lat X) X', frk_eq_rk_of_within_ball G, rG] at a₃
  have a₄ := len_mono_left (product_mono_left (Z := X') le) J ((product_mono hi l).trans_within top)
  have a₅ := Sees.ball.len_product_le (a.sees θ) pθ (lat_mono x) iG
  have b := len_product_left G (ball θ) (lat X)
  rw [frk_eq_rk_of_within_ball (lat X), span_lat, product_lat (Y := ball θ), tens, len_inf_of_le (by rw [product_lat]; exact inf_le_right)] at b
  have c y : len (G ⊓ (ball θ ⊔ sub (A y))) (ball θ ⊔ ball θ) = len G (ball θ) - len S (ball θ ⊔ sub (A y)) + len S (G ⊔ (ball θ ⊔ sub (A y))) := by
    rw [sup_idem, len_eq_of_le_right G (le_sup_left : ball θ ≤ _ ⊔ sub (A y)), len_eq_of_le_left le (ball θ ⊔ sub (A y))]; ring
  have B₁ : Bdd fun y => len S (ball θ ⊔ sub (A y)) := bdd_len θ
  have B₂ : Bdd fun y => len S (G ⊔ (ball θ ⊔ sub (A y))) := bdd_len θ
  simp only [c, b] at a₅
  rw [Weight.map_add, Weight.map_sub, mean_const] at a₅
  have a₆ : len G (ball θ) ≤ θ * (μ * rk C) := (len_le_mul_gens pθ.le (by simpa using (twist θ).mono iG)).trans (by grw [gens_le_rk, rG])
  have a₇ : μ * (θ * rk C - len (lat (Q ⊓ C)) S / rk Q - e * θ) ≤ Y.gauss.mean fun y => len S (ball θ ⊔ sub (A y)) := by
    have t := len_triangle (lat (Q ⊓ C)) S (ball θ)
    grw [len_lat_ball _ pθ.le, r, h.le S (hi.trans (lat_mono inf_le_left))] at t
    field_simp at t ⊢; linarith
  have a₈ := (rk_mono x).trans_eq (Y.gauss.rk_jets E)
  have a₉ := mul_nonneg (sub_nonneg.2 a₆) (sub_nonneg.2 a₈)
  linear_combination -a₁ + a₂ + a₃ + a₄ + a₅ + rk (Y.frame E) * (a₇ + cok) + a₉ + θ * μ * γ' * rk C * a₈

set_option maxHeartbeats 600000 in
theorem dominate {B B' S N} {t : Y.Pt → K.Map κ Unit} {I : Y.Pt → K.Mod Unit} (b : Reads Y B (B' : K.Sub κ)) (z : Reads Y Z Z') (cV : V.Countable) (cR : R.Countable)
    (d : Disjoint U V) (dR : Disjoint R (U ∪ V)) (sR : Y.sites ⊆ R) (oZ : ∀ y, On V (Z y)) (oB : ∀ y, On R (B y)) (oΓ : On (V ∪ U) Γ)
    (oS : Lies (Y.sites ∪ U)ᶜ S) (oN : Lies (R \ Y.sites ∪ U) N) (rZ : ∀ y, exc ⊤ (Z y) = ν) (box : ∀ᶠ y in Y.gauss.mean.ae, Γ ≤ A y ⊔ Z y) (pν : 0 < ν)
    (r : exc Q Γ ≤ (1 + γ ^ 2) * ν * rk Q) (g : 0 < γ) (g₁ : γ ≤ 1) (s : 2 * ν ≤ 1 ∧ k * ν ≤ 1) (e₁ : e ≤ γ ^ 2) (e₂ : e ≤ γ * ν) (iS : S ≤ ball 0) (iN : N ≤ ball 0) (wN : (lat Q).pow κ ≲ N)
    (rS : rk (span S) ≤ k * ν) (ht : ∀ y, (t y).act (ball 0) ≤ ball 0 ∧ On R (t y).graph ∧ ball θ ≤ I y ∧ Lies R (I y))
    (ins : (Y.gauss.mean fun y => len S ((t y).submodulePreimage (I y) ⊔ sub ((Z y).pow κ))) ≤ γ * θ * ν) (pc : 0 ≤ c)
    (opt : ∀ W, On (R ∪ U)ᶜ W → rk W ≤ 2 * ν → ∀ M ≤ (lat (Q ⊓ W)).pow κ, len M N ≤ rk Q * (c / μ * (Y.gauss.mean fun y => len ((t y).act M) (I y ⊔ sub (A y))) + γ * θ * ν)) :
    μ * len (S ⊡ lat X) ((ball θ ⊔ sub (B' ⊔ Z'.pow κ)).left _) ≤
      ν * ((1 + γ) * len (N ⊡ X') ((ball θ ⊔ sub (B' ⊔ A'.pow κ)).left _) + μ * (k * len (lat X) X' + θ * rk (Y.frame E) * (γ' * k + γ * (3 * k + 7 * c + 5)))) := by
  obtain ⟨pμ, pθ, pQ, pe⟩ := h.pos
  have oA := h.on; have oQ := h.on_space; have oA' := a.on h.countable oA; have oB' := b.on cR oB; have oZ' := z.on cV oZ
  have pE := rk_nonneg (Y.frame E); have iX := l.trans (lat_le_ball X)
  obtain ⟨W, M, oW, rW, iM, near, out⟩ := h.exists_absorb cV d oZ rZ box pν cR oΓ r g g₁ s.1 e₁ dR iS (by sites)
  have far := opt W oW (by grw [rW, g₁, one_add_one_eq_two]) M iM
  grw [out t I ht, ins] at far
  obtain ⟨f, C, of, oC, rC, f₁, f₂⟩ := exists_basis Unit iS.within (by simpa using rS.trans s.2) (Y.countable.union h.countable) oS
  have fi := f₂.trans_le iS
  have im : f.act (lat (Q ⊓ C)) = lat Q • S := by rw [← f₁, ← act_times (U := U) f (lat C) (lat Q) (by sites), lat_smul_lat, pow_unit, inf_comm]
  set H : K.Mod κ := lat W • N ⊔ (ball θ ⊔ sub (Γ.pow κ)) with eH
  set J : K.Mod κ := ball θ ⊔ sub (B' ⊔ Z'.pow κ ⊔ A'.pow κ) with eJ
  have bH : ball θ ≤ H := by order
  have bJ : ball θ ≤ J := le_sup_left
  have oH : Lies Y.sitesᶜ H := by rw [eH]; sites
  have oF : Lies Y.sitesᶜ (f.submodulePreimage H) := lies_preact
  have iQ : lat Q • S ≤ ball 0 := (smul_le_self (lat_le_ball _)).trans iS
  have iW : lat W • N ≤ ball 0 := (smul_le_self (lat_le_ball _)).trans iN
  have co : len (lat (Q ⊓ C)) (lat (Q ⊓ C) ⊓ f.submodulePreimage H) / rk Q ≤ γ * θ * ν * (3 * k + 7 * c + 2) := by
    have i : M ≤ ball 0 := by grw [iM, lat_le_ball, ball_pow]
    have w : lat Q • S ⊔ M ≲ H := torsion (sup_le iQ i) bH
    rw [len_self_inf, ← len_image f _ H (im ▸ le_sup_left.trans_within w), im, div_le_iff₀ pQ]
    have u := (len_mono_left le_sup_left H w).trans_eq (len_sup_eq _ _ _ w)
    have x := len_mono_right (lat Q • S) (show M ⊔ (ball θ ⊔ sub (Γ.pow κ)) ≤ M ⊔ H by order)
    have y : len M H ≤ len M N := by
      have m : M ≤ (sub W).pow κ := iM.trans (pow_mono ((lat_mono inf_le_right).trans (lat_le_sub W)))
      rw [← len_inf_of_le (Z := N) m, ← lat_smul]; exact len_mono_right M le_sup_left (by rw [lat_smul]; exact within_inf_iff.2 ⟨wN.mono (iM.trans (by gcongr; simp)) le_rfl, m.within⟩)
    field_simp at far
    linear_combination u + x + y + far + near + 3 * γ * θ * rk Q * rS
  have fill := h.fill a dY x oX l wX oX' few g' (S := lat (Q ⊓ C) ⊓ f.submodulePreimage H) oC (by sites)
    (le_inf (twist_le _ pθ.le) (le_trans (by simp [twist_lat]) (act_le_iff.1 ((act_ball_le fi θ).trans bH)))) inf_le_left (mul_pos g pν)
  have pl := len_nonneg (lat X) X'
  grw [co, rC, rS, e₂] at fill
  have Γ' : Γ ≤ A' ⊔ Z' := (Reads.const (Y := Y) (X := Γ) (by sites)).le_of_tendsto (a.sup z) (tendsto_nhds_of_eventually_eq (box.mono fun _ => excess_eq_zero₂.2))
  have a₁ : len ((lat Q • S) ⊡ lat X) ((lat W • N) ⊡ X' ⊔ J.left _) ≤ len (lat (Q ⊓ C) ⊡ lat X) ((lat (Q ⊓ C) ⊓ f.submodulePreimage H) ⊡ X' ⊔ (ball θ ⊔ sub A').left _) := by
    have w := (within_left (product_le_ball iQ (lat_le_ball X)) bJ).trans_le (le_sup_right (a := (lat W • N) ⊡ X'))
    rw [← im, ← act_product (U := Y.sites) f _ _ (by sites)] at w ⊢
    rw [len_image _ _ _ w]
    refine len_mono_right _ (act_le_iff.1 ?_) ((within_left (product_le_ball (lat_le_ball _) (lat_le_ball X)) le_sup_left).trans_le le_sup_right)
    rw [act_sup, act_left, act_product f _ _ oX']
    refine sup_le ((product_mono_left (Y' := H) (act_le_iff.2 inf_le_right)).trans ?_) (le_sup_of_le_right (left_mono ?_))
    · rw [eH, sup_product]; refine sup_le_sup_left ((product_mono_right iX).trans ?_) _
      rw [product_ball, twist_zero, eJ]; gcongr; grw [Γ', pow_sup]; order
    · grw [act_sup, act_ball_le fi, show f.act (sub A') ≤ sub (A'.pow κ) by simpa using act_pow_le f A', eJ]; gcongr; exact le_sup_right
  have w : (lat Q • S) ⊡ lat X ⊔ (lat W • N) ⊡ X' ≲ J.left _ := within_left (sup_le (product_le_ball iQ (lat_le_ball X)) (product_le_ball iW iX)) bJ
  have a₂ := (len_mono_left le_sup_left _ w).trans_eq (len_sup_eq _ _ _ w)
  have a₃ := len_mono_right ((lat W • N) ⊡ X') (left_mono (show ball θ ⊔ sub (B' ⊔ A'.pow κ) ≤ J by rw [eJ]; gcongr; simp))
    (within_left (product_le_ball iW iX) le_sup_left)
  conv_rhs at a₃ => rw [lat_smul_product W N X' oW, len_lat_smul W (N ⊡ X') _ oW (by sites) (by sites) (within_left (product_le_ball iN iX) le_sup_left), rW]
  obtain ⟨T, sT, cT, oT⟩ := Lies.exists_countable oS
  obtain ⟨δ, pδ, small⟩ := exists_pos_mul_lt (show 0 < γ * μ * ν by positivity) (Fintype.card κ)
  obtain ⟨G, oG, sat, rG, cok⟩ := exists_section (w := Y.gauss.mean) (X := lat Q) A h.countable ((cR.union cV).union cT) (by sites) oA (by sites) (lat_le_ball _) pμ.le
    (by simpa using h.le_rk) (by simp [h.excess_space₂]) pθ pδ
  have a₄ := le_len_basis (U := (R ∪ V ∪ T)ᶜ) (W := span G) a (b.sup z.pow) pθ (lat_mono x) iS (by sites) (by sites) (by sites) (by simp [rG, h.exc_eq]) (by sites) (by sites)
  have le : span G ≤ Q := by simpa using span.mono (sat.ge.trans inf_le_left)
  have eG : lat (span G) = G := by rwa [lat, inf_right_comm, ← Hom.map_inf, inf_eq_right.2 le] at sat
  have a₅ := len_mono_left (product_mono_left (Z := lat X) (smul_le_left (Y := S) (lat_mono le))) (J.left _) (le_sup_left.trans_within w)
  have c y : len (ball 0) (G ⊔ (ball θ ⊔ sub (A y))) = len (lat Q) (G ⊔ (ball θ ⊔ sub (A y))) := by
    rw [len_eq_of_le_left (lat_le_ball Q) _, len_of_le ((h.onto y).trans (by order)), zero_add]
  simp only [eG, c, rG] at a₄ a₅
  linear_combination a₁ + a₂ + a₃ + a₄ + a₅ + fill + rk (Y.frame E) * ((Fintype.card κ : ℝ) * cok + θ * small.le)

end Balanced
end SteinbergForms.Canonical
