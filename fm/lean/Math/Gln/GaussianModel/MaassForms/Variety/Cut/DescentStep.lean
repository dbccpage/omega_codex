import Gln.GaussianModel.MaassForms.Variety.Cut.Rulings
import Gln.GaussianModel.MaassForms.Variety.Cut.DescentInOneField

namespace Maass.Varieties
open GaussianFoundations GaussianFoundations.Galois Filter Topology Finset Real
open scoped Nat
noncomputable section
set_option linter.unusedSectionVars false

variable {I : Type} {Ω : I → Lin} [∀ n, Tensor (Ω n)] [∀ n, Complete (Ω n)] {ι : Type} [Fintype ι] {𝓕 : Varieties Ω ι}
  {Y V K R C : ∀ n, Sys (Ω n)} {j : I → ℕ} {i : ι} {s : Finset ι} {δ Λ Λ' u ζ σ Δ τ D q : ℝ}

private theorem over_congr (y : 𝓕.Over Y) (e : ∀ᶠ n in 𝓕.𝒰, K n = Y n) : 𝓕.Over K := (e.and y).mono fun _ h => h.1 ▸ h.2

variable [DecidableEq ι]

theorem cls_le_of_exact {N A B C : ∀ n, (Ω n).Sub Unit} {η : I → ℝ} (t : 𝓕.Timed V j τ) (v : 𝓕.Box V (Pi.single i D))
    (x : 𝓕.Over fun n => sys (N n) (A n)) (y : 𝓕.Rational fun n => sys (N n) (B n)) (e : Tendsto η 𝓕.𝒰 (𝓝 0))
    (cut : ∀ᶠ n in 𝓕.𝒰, ∃ J : Fin (j n) → _, Knife (𝓕.const n) (V n) J ∧ Maass.IsCut (𝓕.const n) J (η n * exc (N n) (A n)) (C n) (N n) (A n))
    (exact : Tendsto (fun n => exc (C n) (A n) / exc (N n) (A n)) 𝓕.𝒰 (𝓝 (exp (-τ)))) (ab : ∀ n, A n ≤ B n) (cb : ∀ n, C n ≤ B n)
    (share : Tendsto (fun n => exc (N n) (B n) / exc (N n) (A n)) 𝓕.𝒰 (𝓝 σ)) (s0 : 0 < σ) : 𝓕.cls V ≤ 𝓕.cls fun n => sys (N n) (B n) := by
  refine le_of_forall_le_add 𝓕.rulings fun w w0 => ?_
  obtain ⟨T, width, o⟩ := exists_pad (a := fun _ => w) t.over.pow fun _ => w0
  obtain ⟨j', t'⟩ := exists_timed t.over t.thin zero_le_one
  have fill : 𝓕.Over fun n => (V n).fill (𝓕.const n) := Eventually.mono t.over fun n => Cut.over_fill (𝓕.term n).rich (𝓕.term n).le
  have has := ((T.isPad_mul v (by simpa using o 1)).hasCut_exact t' v.even (fun r => by simpa [mul_assoc, pow_succ'] using o (r + 1))
    (by simpa using T.width_pos i)).incl t'
    ((incl_of_zero (Eventually.mono t.over fun n v => Cut.incl_fill (𝓕.term n).rich v.source)).mul_left T.over) (T.over.mul fill)
  suffices h : _ by
    simpa [cls_mul y T.rational, T.box.cls_eq, width, rulings, smul_sum] using cls_le_of_poisson zero_le_one .one (y.mul T.rational) v.even.rational h
  intro m ε ε0
  let Φ (n) (M : Sys (Ω n)) (Λ : ℝ) := exp (-1) * ∑ r ∈ range m, (1 : ℝ) ^ r / r ! * (V n ^ r * M).hull (𝓕.const n) Λ
  have bound {n M Λ} (v : (V n).Over (𝓕.const n) (𝓕.field n)) (o : Sys.Over M (𝓕.const n) ⊤) (l : 0 ≤ Λ) : Φ n M Λ ≤ Λ := calc
    _ ≤ exp (-1) * ∑ r ∈ range m, (1 : ℝ) ^ r / r ! * Λ := by unfold Φ; gcongr with r; exact ((v.pow r).top.mul o).hull_le l
    _ ≤ Λ := by grw [← sum_mul, sum_le_exp_of_nonneg zero_le_one, ← mul_assoc, ← exp_add]; simp
  obtain ⟨δ, d0, small⟩ := Degree.exists_small (· * τ) (b := ε * σ) (by simpa using mul_pos ε0 s0)
  have all : ∀ᶠ n in 𝓕.𝒰, ∀ P Q : Sys (Ω n), P.Over (𝓕.const n) (𝓕.field n) → Q.Over (𝓕.const n) (𝓕.field n) →
      Cut.IsQuot Q (P * (V n).fill (𝓕.const n)) → δ * (P * V n).rank ≤ Q.rank →
        ∀ M : Sys (Ω n), M.Over (𝓕.const n) ⊤ → ∀ Λ, 0 ≤ Λ → Φ n M Λ ≤ (Q * T.sys n * M).hull (𝓕.const n) Λ + δ * Λ := by
    by_contra n
    obtain ⟨P, n⟩ := skolem.1 ((Ultrafilter.eventually_not.2 n).mono fun _ => not_forall.1)
    obtain ⟨Q, n⟩ := skolem.1 (n.mono fun _ => not_forall.1)
    simp only [Classical.not_imp, eventually_and] at n
    obtain ⟨p, q, quot, big, n⟩ := n
    have := HasCut.quot (θ := 0) (by simpa only [sub_zero, one_mul] using has.mul_right p) t' (Over.mul q T.over) d0 <| by
      filter_upwards [quot, big, t.over] with n q b v
      refine ⟨by convert q.mul_right (T.sys n) using 1 <;> simp only [Pi.mul_apply]; ac_rfl, ?_⟩
      simp only [Pi.mul_apply, Sys.rank_mul, Cut.rank_fill (𝓕.term n).rich v.source] at b ⊢
      linarith [mul_le_mul_of_nonneg_left b (T.sys n).rank_nonneg]
    obtain ⟨C, c⟩ := (this.mono (by simp)).exact t'
    obtain ⟨n, no, h, c, v⟩ := (n.and ((c.poisson_const t' m δ d0).and ((c.over_left (exp_pos _)).and t.over))).exists
    refine no fun M o Λ l => le_trans ?_ (h M o Λ l)
    unfold Φ
    gcongr _ * ∑ r ∈ _, _ * ?_ with r
    exact mul_rotate (C n) .. ▸ Sys.hull_le_mul (𝓕.term n).rich ((v.pow r).top.mul o).source c l
  have lim := (((t.time.const_mul δ).add (((e.sub exact).div t.tendsto_pow (exp_ne_zero _)).add_const 1))).eventually_lt (share.const_mul ε)
    (by simpa [neg_div] using small)
  filter_upwards [all, cut, lim, x, y.over, t.over, fill, T.over, t.tendsto_pow.eventually_const_lt (exp_pos _)]
    with n all ⟨J, b, c⟩ lim x y v f t pow M o Λ l
  rw [Sys.over_sys] at x y
  obtain ⟨g, -, p, q⟩ := Cut.chain c b (𝓕.term n).le (fun l => (Sys.over_sys.1 (b.copy l ▸ f)).2.1) (t.top.mul o) l d0.le (bound v o l)
    (fun P Q p q h => by
      have := q.pos
      obtain le | le := le_total (δ * (P * V n).rank) Q.rank
      · have r : Q.rank ≤ (P * V n).rank := by
          obtain ⟨N, A, B, l, rfl, e⟩ := h
          rw [Sys.rank_mul, ← Cut.rank_fill (𝓕.term n).rich v.source, ← Sys.rank_mul, ← e]
          simpa using excess_mono₃ (le_refl N) l
        rw [← mul_assoc Q]
        linear_combination Q.rank * all P Q p q h le M o Λ l + δ * Λ * r
      · linear_combination Λ * le + Q.rank * (bound v o l + Sys.hull_nonneg (X := Q * (T.sys n * M)) (k := 𝓕.const n) l))
    x.1 x.2.1 y.2.1 (ab n) (cb n)
  rw [Fintype.card_fin] at p q
  have x0 := x.2.2
  have r : δ * (j n * (V n).rank) * exc (N n) (A n) + g ≤ ε * exc (N n) (B n) := by
    simp only [Pi.div_apply] at lim
    field_simp at lim
    exact le_of_mul_le_mul_left (by linarith) pow
  simp only [Pi.one_apply, one_mul, Pi.mul_apply, mul_assoc (sys _ _)]
  exact le_of_mul_le_mul_left (show _ * Φ n M Λ ≤ _ by linear_combination q + Λ * r) y.2.2

theorem exists_cls_add_smul_le {f : I → ℝ} (t : 𝓕.Timed V j τ) (v : 𝓕.Box V (Pi.single i D)) (y : 𝓕.Rational Y) (k : 𝓕.Rational K) (r : 𝓕.Rational R)
    (c : 𝓕.IsCut V j (exp (-τ)) C R) (h : ∀ᶠ n in 𝓕.𝒰, Cut.Misses (𝓕.const n) (V n) (j n) (f n) (K n) (Y n)) (lim : Tendsto f 𝓕.𝒰 (𝓝 σ))
    (s0 : 0 < σ) (share : Tendsto (fun n => (K n).rank / (Y n).rank) 𝓕.𝒰 (𝓝 q)) (s : Finset ι) : ∃ X, 𝓕.Rational X ∧
      (∀ u, 0 ≤ u → u - 𝓕.hullOver s X u ≤ q * (u - 𝓕.hullOver s K u) + (u - 𝓕.hullOver s Y u) + τ * u) ∧
      𝓕.cls X + σ • 𝓕.cls V ≤ 𝓕.cls Y + (1 - q) • 𝓕.cls R := by
  obtain ⟨η, -, e, cut⟩ := exists_slow_pos c.cut
  replace h := (h.and (cut.and r.over)).mono fun n ⟨h, c, r⟩ => h _ _ _ r.source c
  obtain ⟨N, h⟩ := skolem.1 h
  obtain ⟨A, h⟩ := skolem.1 h
  obtain ⟨P, h⟩ := skolem.1 h
  obtain ⟨E, h⟩ := skolem.1 h
  simp only [eventually_and] at h
  obtain ⟨cut, kp, pn, eN, eP, eE, miss⟩ := h
  have x : 𝓕.Rational fun n => sys (N n) (A n) := (r.mul y).congr (eN.mono fun _ => .symm)
  have pos := Eventually.mono x.over fun _ x => (Sys.over_sys.1 x).2.2
  have w : ∀ᶠ n in 𝓕.𝒰, 𝓕.const n (P n ⊔ E n) ∧ P n ⊔ E n ≤ N n := by
    filter_upwards [cut, kp, pn] with n ⟨_, _, c⟩ k l using ⟨Class.sup _ k c.const, sup_le l c.le⟩
  obtain ⟨b, sW⟩ : ∃ b, Tendsto (fun n => exc (P n ⊔ E n) (A n) / exc (N n) (A n)) 𝓕.𝒰 (𝓝 b) := ⟨_, 𝓕.tendsto_lim (a := 0) (b := 1) <|
    w.mono fun n w => ⟨div_nonneg (by simp) (by simp), div_le_one_of_le₀ (excess_mono₃ w.2 le_rfl) (by simp)⟩⟩
  have sP : Tendsto (fun n => exc (P n) (A n) / exc (N n) (A n)) 𝓕.𝒰 (𝓝 q) := share.congr' <| by
    filter_upwards [eN, eP, r.over] with n a b r using by simp only [← Sys.rank_sys, a, b, Sys.rank_mul, mul_div_mul_left _ _ r.pos.ne']
  have sE : Tendsto (fun n => exc (E n) (A n) / exc (N n) (A n)) 𝓕.𝒰 (𝓝 (exp (-τ))) := (c.mul_right y.over).share.congr' <| by
    filter_upwards [eN, eE] with n a b using by simp only [← Sys.rank_sys, a, b, Pi.mul_apply]
  have sQ : Tendsto (fun n => exc (N n) (A n ⊔ (P n ⊔ E n)) / exc (N n) (A n)) 𝓕.𝒰 (𝓝 (1 - b)) := (sW.const_sub 1).congr' <| by
    filter_upwards [w, pos] with n w p using by rw [Cut.excess_sup_of_le₄ w.2, one_sub_div p.ne']
  have sZ : Tendsto (fun n => exc (E n) (A n ⊔ P n) / exc (N n) (A n)) 𝓕.𝒰 (𝓝 (b - q)) := (sW.sub sP).congr fun n => by
    rw [sup_comm, Hulls.excess_sup_eq_add₅]; ring
  have ratio {f g : I → ℝ} {a b} (h : Tendsto (fun n => f n / exc (N n) (A n)) 𝓕.𝒰 (𝓝 a)) (h' : Tendsto (fun n => g n / exc (N n) (A n)) 𝓕.𝒰 (𝓝 b))
      (z : 0 < b) : Tendsto (fun n => f n / g n) 𝓕.𝒰 (𝓝 (a / b)) := (h.div h' z.ne').congr' (pos.mono fun n p => div_div_div_cancel_right₀ p.ne' ..)
  have q0 : 0 ≤ q := ge_of_tendsto' sP fun _ => div_nonneg (by simp) (by simp)
  have z0 : 0 ≤ b - q := ge_of_tendsto' sZ fun _ => div_nonneg (by simp) (by simp)
  have lo : exp (-τ) ≤ b := le_of_tendsto_of_tendsto' sE sW fun _ => div_le_div_of_nonneg_right (excess_mono₃ le_sup_right le_rfl) (by simp)
  have b0 := (exp_pos _).trans_le lo
  have hi : σ - 0 ≤ 1 - b := le_of_tendsto_of_tendsto (lim.sub e) sQ (by filter_upwards [miss, pos] with n m p using (le_div_iff₀ p).2 m)
  rw [sub_zero] at hi
  have t0 := s0.trans_le hi
  have ⟨rW, rQ, _⟩ := x.pieces w sW
  have last := cls_le_of_exact t v x.over (rQ (by linarith)) e cut sE (by simp) (fun _ => le_sup_of_le_right le_sup_right) sQ t0
  have sub := kp.mono fun n k => And.intro k (le_sup_left (a := P n) (b := E n))
  obtain ⟨Z, z, cls, hull⟩ : ∃ Z, 𝓕.Rational Z ∧ 𝓕.cls Z ≤ (𝓕.cls fun n => sys (P n ⊔ E n) (A n ⊔ P n)) ∧
      ∀ u, 0 ≤ u → (b - q) * (u - 𝓕.hullOver s Z u) ≤ u - 𝓕.hullOver s Y u := by
    obtain z | z := z0.eq_or_lt
    · exact ⟨1, .one, by simpa using (Nef.cls _).nonneg, fun u l => by simpa [← z] using price_hullOver_le_of_nonneg y.over l⟩
    have m := ((rW b0).pieces sub (ratio sP sW b0)).2.1 ((div_lt_one b0).2 (by linarith))
    have o := over_congr ((c.over_left (exp_pos _)).mul y.over) eE
    have same (n) : exc (P n ⊔ E n) (A n ⊔ P n) = exc (E n) (A n ⊔ P n) := by unfold exc; congr 2; ac_rfl
    have oz : 𝓕.Over fun n => sys (E n) (A n ⊔ P n) := by
      filter_upwards [m.over, o] with n m o
      simp only [Sys.over_sys, same] at m o ⊢
      exact ⟨o.1, m.2⟩
    have i : 𝓕.Incl (fun n => sys (E n) (A n ⊔ P n)) fun n => sys (P n ⊔ E n) (A n ⊔ P n) :=
      incl_of_zero (.of_forall fun n => Sys.incl_sys le_sup_right (by simp) (by simp [same]))
    refine ⟨_, i.rational oz m, i.cls_le oz m, fun u l => le_trans ?_
      ((hullOver_quotient (s := s) o (kp.mono fun n k => (𝓕.term n).le k) (ratio sZ sE (exp_pos _)) l).trans ?_)⟩
    · exact mul_le_mul_of_nonneg_right (le_div_self z0 (exp_pos _) (by simpa using t.nonneg)) (sub_nonneg.2 (price_hullOver_le_of_nonneg oz l))
    · rw [hullOver_congr (Y := Y * C) (eE.mono fun _ e => e.trans (mul_comm ..))]
      exact sub_le_sub_left (hullOver_le_mul y.over (c.over_left (exp_pos _)) l) _
  have all : ∀ a, 𝓕.Rational (![K, Z, 1] a) := by simp [Fin.forall_fin_succ, k, z]
  obtain ⟨X, mix⟩ := skolem.1 <| (eventually_all.2 fun a => (all a).over).mono fun n o =>
    Sys.exists_isMix (p := ![q, b - q, 1 - b]) (𝓕.term n).packings (fun a => (o a).pos) (by simp only [Fin.forall_fin_succ]; exact ⟨q0, z0, t0.le, by simp⟩)
      (by simp [Fin.sum_univ_three])
  refine ⟨X, (Rational.mix all mix tendsto_const_nhds).1, fun u l => ?_, ?_⟩
  · rw [hullOver_mix (fun a => (all a).over) mix tendsto_const_nhds l, Fin.sum_univ_three]
    simp only [Matrix.cons_val]
    linear_combination hull u l + (1 - b) * hullOver_nonneg (𝓕 := 𝓕) (s := s) .one l + u * (lo + add_one_le_exp (-τ))
  have one := cls_pieces x w sW
  have two := smul_le_smul_of_nonneg_left (cls_pieces (rW b0) sub (ratio sP sW b0)) b0.le
  rw [cls_congr (Y := R * Y) eN, cls_mul r y] at one
  rw [cls_congr (Y := R * K) eP, cls_mul r k, smul_add, smul_smul, smul_smul, mul_one_sub, mul_div_cancel₀ _ b0.ne'] at two
  rw [cls_mix all mix tendsto_const_nhds, Fin.sum_univ_three, ← sub_nonneg]
  convert sub_nonneg.2 (add_le_add (add_le_add one two) (add_le_add (smul_le_smul_of_nonneg_left cls z0) (smul_le_smul hi last s0.le (Nef.cls _).nonneg))) using 1
  simp only [Matrix.cons_val, cls_one]
  module

theorem exists_vanishing {κ : I → ℝ} (y : 𝓕.Over Y) (v : 𝓕.Box V (Pi.single i D)) (p : ∀ n, 0 < κ n) (D0 : 0 < D) (l' : 0 ≤ Λ') (l : Λ' < Λ)
    (s0 : 0 < σ) (d0 : 0 < δ) (low : 𝓕.hullIn (Y * V) κ (D * Λ) < 𝓕.hullIn (Y * V) κ (D * Λ') + (1 - σ) * (D * Λ - D * Λ')) :
    ∃ (b q : ℝ) (j : _) (f : I → ℝ) (K : ∀ n, Sys (Ω n)), σ ≤ b ∧ q ∈ Set.Icc 0 1 ∧ 𝓕.Timed V j (δ / (b * D)) ∧
      Tendsto f 𝓕.𝒰 (𝓝 ((1 - exp (-(δ / (b * D)))) * b)) ∧ Tendsto (fun n => (K n).rank / (Y n).rank) 𝓕.𝒰 (𝓝 q) ∧
      (∀ᶠ n in 𝓕.𝒰, Cut.Misses (𝓕.const n) (V n) (j n) (f n) (K n) (Y n)) ∧
      ∀ c > δ * Λ, ∀ᶠ n in 𝓕.𝒰, (K n).IsSub (𝓕.const n) (Y n) ∧ (Y n).size - (K n).size ≤ c * κ n * (Y n).rank := by
  have l0 := l'.trans l.le
  have T {Λ} (l : 0 ≤ Λ) := tendsto_hullIn (y.mul v.even.over) p (mul_nonneg D0.le l)
  obtain ⟨s, h⟩ := skolem.1 <| (((T l0).eventually_lt ((T l').add_const _) low).and (y.and v.even.over)).mono fun n ⟨h, y, v⟩ =>
    have := p n
    Cut.exists_misses (σ := σ) (Λ := D * Λ' * κ n) (Λ' := D * Λ * κ n) (𝓕.term n).rich v y (by positivity) (by gcongr)
      (by rw [← sub_lt_iff_lt_add', ← sub_div, div_lt_iff₀ this, Pi.mul_apply] at h; linarith)
  obtain ⟨mem, h⟩ := eventually_and.1 h
  have lim := 𝓕.tendsto_lim mem
  have le := (𝓕.lim_mem mem).1
  generalize 𝓕.lim s = b at lim le
  have b0 := s0.trans_le le
  obtain ⟨j, t⟩ := exists_timed (τ := δ / (b * D)) v.even.over (v.even.thin (by simp [D0.ne'])) (by positivity)
  obtain ⟨K, h⟩ := skolem.1 (h.mono fun n h => h (j n))
  have q : ∀ᶠ n in 𝓕.𝒰, (K n).rank / (Y n).rank ∈ Set.Icc 0 1 :=
    h.mono fun n h => ⟨div_nonneg (K n).rank_nonneg (Y n).rank_nonneg, div_le_one_of_le₀ h.1.rank_le (Y n).rank_nonneg⟩
  refine ⟨b, _, j, _, K, le, 𝓕.lim_mem q, t, (t.tendsto_pow.const_sub 1).mul lim, 𝓕.tendsto_lim q, h.mono fun _ h => h.2.2, fun c lt => ?_⟩
  filter_upwards [h, ((t.time.mul lim).mul_const (D * Λ)).eventually_le_const (lt_of_eq_of_lt (by field_simp) lt)] with n h le
  have := p n
  have := (Y n).rank_nonneg
  exact ⟨h.1, by linear_combination h.2.1 + κ n * (Y n).rank * le⟩

private theorem rational_sub (y : 𝓕.Rational Y) (s : ∀ᶠ n in 𝓕.𝒰, (K n).IsSub (𝓕.const n) (Y n))
    (t : Tendsto (fun n => (K n).rank / (Y n).rank) 𝓕.𝒰 (𝓝 q)) (p : 0 < q) : 𝓕.Rational K :=
  (y.of_share (half_pos p) (by filter_upwards [s, y.over, t.eventually_const_le (half_lt_self p)] with n s y l using ⟨s, (le_div_iff₀ y.pos).1 l⟩)).1

theorem exists_step (m : i ∈ s) (y : 𝓕.Rational Y) (deficit : u - 𝓕.hullOver s Y u < ζ) (l' : 0 ≤ Λ') (l : Λ' < Λ) (s0 : 0 < σ)
    (low : 𝓕.hullOver (s.erase i) Y Λ < 𝓕.hullOver (s.erase i) Y Λ' + (1 - σ) * (Λ - Λ')) (d0 : 0 < δ) (du : Δ < u) (small : δ * Λ + ζ < σ * Δ)
    (u0 : 0 ≤ u := by positivity) :
    ∃ (X : _) (a : ι → ℝ), 𝓕.Rational X ∧ u - Δ - 𝓕.hullOver s X (u - Δ) ≤ 2 * ζ ∧ u - 𝓕.hullOver s X u ≤ δ * Λ + 2 * ζ ∧
      (∀ j, 0 ≤ a j) ∧ (∀ j ∈ s, a j = 0) ∧
      𝓕.cls X + ((1 - (δ * Λ + ζ) / (σ * Δ)) * δ) • 𝓕.ruling i ≤ 𝓕.cls Y + ζ • 𝓕.rulings + ∑ j, a j • 𝓕.ruling j := by
  have l0 := l'.trans l.le
  have z0 : 0 < ζ := by linarith [price_hullOver_le_of_nonneg (s := s) y.over u0]
  have z4 : 0 < ζ / 4 := by positivity
  have Δ0 : 0 < Δ := pos_of_mul_pos_right (small.trans' (by positivity)) s0.le
  have s1 : σ ≤ 1 := le_of_mul_le_mul_right (by linarith [hullOver_mono (s := s.erase i) y.over l' l.le]) (sub_pos.2 l)
  have cΔ := small.trans_le (mul_le_of_le_one_left Δ0.le s1)
  obtain ⟨ε, e, low⟩ := Degree.exists_small (𝓕.hullOver (s.erase i) Y Λ + ·) ((add_zero _).trans_lt low)
  have short (c : ℝ) {b : ℝ} (p : 0 < b) := (((tendsto_id.const_mul_atTop s0).const_div_atTop δ).mul_const c).eventually_le_const (u := b) (by simpa)
  obtain ⟨D, D0, big, t₁, t₂, t₃⟩ := ((eventually_gt_atTop 0).and ((eventually_hullOver_le m y.over l0 e).and
    ((short 1 one_pos).and ((short u (sub_pos.2 deficit)).and (short δ z4))))).exists
  obtain ⟨V, v⟩ := 𝓕.exists_axis i D0.le
  have yv := y.over.mul v.even.over
  obtain ⟨T, free, late⟩ := ((eventually_width_le_of_mem s z4).and ((tendsto_hullOver s yv (mul_nonneg D0.le l0)).eventually_lt
    ((tendsto_hullOver s yv (mul_nonneg D0.le l')).add_const ((1 - σ) * (D * Λ - D * Λ')))
    (by linear_combination big V v + D * low + mul_hullOver_erase_le m y.over v l'))).exists
  rw [← mul_assoc] at late
  have ty := T.rational.mul y
  obtain ⟨b, q, j, f, Y₁, sb, ⟨q0, q1⟩, t, lim, share, miss, sub⟩ := exists_vanishing ty.over v (T.unit_pos s) D0 l' l s0 d0 late
  replace sub := sub _ (lt_add_of_pos_right _ (sub_pos.2 deficit))
  have h₁ := T.hullOver_le_sub y.over u0 sub share
  replace q0 : 0 < q := q0.lt_of_ne (by rintro rfl; linarith)
  have y₁ := rational_sub ty (sub.mono fun _ h => h.1) share q0
  have b0 := s0.trans_le sb
  obtain ⟨τ, eτ⟩ : ∃ τ, δ / (b * D) = τ := ⟨_, rfl⟩
  have τ0 : 0 < τ := by rw [← eτ]; positivity
  have τ1 : τ ≤ δ / (σ * id D) := by rw [← eτ, id]; gcongr
  grw [← τ1] at t₁ t₂ t₃
  rw [eτ] at t lim
  have ud := sub_nonneg.2 du.le
  obtain ⟨S, free', highIterateCombination_smul⟩ := ((eventually_width_le_of_mem s z4).and ((tendsto_hullOver s y₁.over ud).eventually_le_const (lt_add_of_pos_right _ z4))).exists
  obtain ⟨K, p, min⟩ := S.exists_minimises s y₁.over ud
  have h₂ := min.deficit_le y₁.over ud
  have h₃ : p * q * (u - 𝓕.hullOver s K u) + Δ * (1 - p * q) ≤ δ * Λ + ζ := by
    linear_combination h₁ + q * min.deficit_add_le y₁.over ud u0 + mul_nonneg ud (sub_nonneg.2 q1)
  have p0 : 0 < p := (ge_of_tendsto' min.share fun _ => div_nonneg (Sys.rank_nonneg _) (Sys.rank_nonneg _)).lt_of_ne (by rintro rfl; linarith)
  have p1 : p ≤ 1 := le_of_tendsto min.share (min.isSub.mono fun n h => div_le_one_of_le₀ h.rank_le (Sys.rank_nonneg _))
  have pq := sub_nonneg.2 ((mul_le_of_le_one_left q0.le p1).trans q1)
  have k := rational_sub (S.rational.mul y₁) min.isSub min.share p0
  obtain ⟨R, width, o⟩ := exists_pad (a := fun l => ζ / 4 + if l = i then τ * D else 0) t.over.pow fun _ => by positivity
  obtain ⟨C, c⟩ := (R.isPad.hasCut_exact t v.even o (by simpa [width])).exact t
  obtain ⟨X, x, hull, cls⟩ := exists_cls_add_smul_le t v (S.rational.mul ty) k R.rational c
    (by filter_upwards [miss, S.over, min.isSub] with n h s using h.sub s.source) lim (mul_pos (by simpa) b0)
    ((min.share.mul share).congr' (by
      filter_upwards [y₁.over] with n y; simp only [Pi.mul_apply, Sys.rank_mul]; field_simp [y.pos.ne'])) s
  have more {u} (l : 0 ≤ u) : 𝓕.hullOver s Y u ≤ 𝓕.hullOver s (S.sys * (T.sys * Y)) u :=
    mul_rotate' Y .. ▸ hullOver_le_mul y.over (S.over.mul T.over) l
  refine ⟨X, fun l => if l ∈ s then 0 else S.width l + T.width l, x, ?_, ?_, fun l => by have := S.width_pos l; have := T.width_pos l; positivity,
    by simp +contextual, ?_⟩
  · linear_combination hull _ ud + q * (h₂ + highIterateCombination_smul) + ζ / 4 * q1 + hullOver_le_add (s := s) y.over ud (sub_le_self _ Δ0.le) + more ud + t₂ + τ * Δ0 + 3 * z4
  · linear_combination hull u u0 + h₃ + Δ * pq + more u0 + t₂
  have gain : δ - ζ / 4 ≤ (1 - exp (-τ)) * b * D := by
    have := (abs_le.1 (abs_exp_sub_one_sub_id_le (x := -τ) (abs_le.2 ⟨by linarith, by linarith⟩))).2
    linear_combination b * D * this + t₃ + (1 - τ) * (div_eq_iff (by positivity)).1 eτ
  have loss : (1 - p * q) * (τ * D) ≤ (δ * Λ + ζ) / (σ * Δ) * δ := calc
    _ ≤ (δ * Λ + ζ) / Δ * (δ / (σ * id D) * D) := by
      gcongr; exact (le_div_iff₀ Δ0).2 (by linear_combination h₃ + p * q * price_hullOver_le_of_nonneg (s := s) k.over u0)
    _ = _ := by rw [id]; field_simp
  have single (a : ℝ) : a • 𝓕.ruling i = ∑ l, (if l = i then a else 0) • 𝓕.ruling l := by simp
  rw [cls_mul S.rational ty, cls_mul T.rational y, S.box.cls_eq, T.box.cls_eq, R.box.cls_eq, v.even.cls_axis, smul_smul, single, smul_sum] at cls
  have := sum_le_sum (s := univ) fun l _ => smul_le_smul_of_nonneg_right
    (show (if l = i then (1 - (δ * Λ + ζ) / (σ * Δ)) * δ else 0) + S.width l + T.width l + (1 - p * q) * R.width l ≤
      (if l = i then (1 - exp (-τ)) * b * D else 0) + ζ + if l ∈ s then 0 else S.width l + T.width l by
      have a : S.width l + T.width l ≤ ζ / 2 + if l ∈ s then 0 else S.width l + T.width l := by
        split; exacts [by linarith only [free l ‹_›, free' l ‹_›], by linarith only [z0]]
      simp only [width]
      split <;> linarith only [a, gain, loss, mul_pos (mul_pos p0 q0) z0, z0])
    (𝓕.nef_ruling l).nonneg
  simp only [add_smul, sum_add_distrib, mul_smul] at this
  rw [single, rulings, smul_sum, ← sub_nonneg]
  convert sub_nonneg.2 (add_le_add cls this) using 1
  abel

end
end Maass.Varieties
