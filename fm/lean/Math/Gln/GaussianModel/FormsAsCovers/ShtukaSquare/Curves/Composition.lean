import Gln.GaussianModel.FormsAsCovers.ShtukaSquare.Curves.Jets
noncomputable section
namespace FormsAsCovers.Blur.Curves
open Grand GaussianFoundations GaussianFoundations.Laurent GaussianFoundations.Galois QuaternionForms Set Filter Topology MeasureTheory
open Maass (Profile)
open scoped Pointwise
variable {E : Type} [VField E] {η ε r M : ℝ} [P : Fact (0 < η)] {e t I Λ Λ' : E} {n : ℕ} [NeZero n] {α α' α'' : Profile (FarGroup n)} {W : ℝ} {B U : Set (V n)}

structure Cells (B U : Set (V n)) (s : Finset ℕ) (x : ℕ → V n) : Prop where
  compact : IsCompact U
  sep : (s : Set ℕ).Pairwise fun i j => x i - x j ∉ U - U
  sub : ∀ i ∈ s, ∀ u ∈ U, x i + u ∈ B

omit [NeZero n] in
theorem Cells.mono {s s' x} (c : Cells B U s x) (l : s' ⊆ s) : Cells B U s' x := ⟨c.compact, c.sep.mono l, fun i m => c.sub i (l m)⟩

theorem apart_pi {ι γ : Type} [Finite ι] [MulAction 𝔖 γ] {p : ι → E} {z : γ} (o : e ⫫ z) (h : ∀ i, p i ⫫ z) : p ⫫ z := by
  classical
  have := Fintype.ofFinite ι
  have all (s : Finset ι) : ∃ S, (∀ i ∈ s, Lies S (p i)) ∧ Lies Sᶜ z := by
    induction s using Finset.induction with
    | empty => exact o.imp fun _ h => ⟨by simp, h.2⟩
    | insert i s _ ih =>
      obtain ⟨S, a, b⟩ := ih; obtain ⟨T, c, d⟩ := h i
      exact ⟨S ∪ T, (s.forall_mem_insert ..).2 ⟨c.mono (by simp), fun j m => (a j m).mono (by simp)⟩, by simpa using b.inter d⟩
  exact (all .univ).imp fun _ h => ⟨lies_pi.2 (by simpa using h.1), h.2⟩

namespace Jets
variable {J : Jets E α W} {J' : Jets E α' W} {J'' : Jets E α'' W}

theorem Full.cells {s x} {p : ℕ → E} (h : J.Full η (1 / 4) M B) (hM : 0 ≤ M) (c : Cells B U s x) (he : IsProj e) (re : ran e = J.N) (it : 0 ≤ v t) (iI : 0 ≤ v I)
    (et : e * t = t) (te : t * e = t) (large : 3 / 4 * ‖e‖ ≤ size η t) (hp : ∀ i, IsProj (p i) ∧ 0 < ‖p i‖ ∧ p i ⫫ (J.K, e, t)) (w)
    (small : ∀ i ∈ s, ∀ u ∈ U, J.share η (t * p i * I) (w + x i + u) ≤ ‖p i‖ / 32)
    (cheap : ∀ i ∈ s, ‖p i‖ * ‖e‖ - size η (p i * e * I) ≤ ‖p i‖ * ‖e‖ / (256 * s.card)) : s.card * (volume.real U / 2) ≤ M := by
  obtain rfl | ne := s.eq_empty_or_nonempty
  · simpa
  obtain z | vol := (measureReal_nonneg (μ := volume) (s := U)).eq_or_lt
  · simpa [← z]
  have card : (0 : ℝ) < s.card := by simpa
  have pe : 0 < ‖e‖ := by simpa [← re] using J.N_pos
  have le (a : E) : ran (t * a) ≤ J.N ⊓ ⊤ := by rw [inf_top_eq, ← re, ← et, mul_assoc]; exact ran_mul_le ..
  have int (a i) : IntegrableOn (fun u => J.share η (t * a) (w + x i + u)) U := Continuous.continuousOn (by fun_prop) |>.integrableOn_compact c.compact
  have const (r : ℝ) : IntegrableOn (fun _ => r) U := integrableOn_const c.compact.measure_ne_top
  let f (a : E) (i) := ∫ u in U, J.share η (t * a) (w + x i + u)
  have f0 (a) : 0 ≤ ∑ i ∈ s, f a i := Finset.sum_nonneg fun _ _ => integral_nonneg fun _ => J.share_nonneg ..
  obtain ⟨L, pL, eL⟩ : ∃ L > 0, L * ‖e‖ = 8 * (s.card * volume.real U) := ⟨_, by positivity, div_mul_cancel₀ _ pe.ne'⟩
  obtain ⟨ε, ⟨ε₁, ε₂⟩, (q : 0 < ε)⟩ := ((((eventually_le_nhds (mul_pos card vol)).and ((eventually_all_finset s).2 fun i _ =>
    eventually_le_nhds (mul_pos (hp i).2.1 (div_pos vol (by norm_num : (0 : ℝ) < 32))))).filter_mono nhdsWithin_le_nhds).and (self_mem_nhdsWithin (s := Ioi 0))).exists
  obtain ⟨a, ia, oa, min⟩ : ∃ a : E, 0 ≤ v a ∧ (∀ i ∈ s, p i ⫫ a) ∧ ∀ b, 0 ≤ v b → ∑ i ∈ s, f a i + L * (1 - size η a) ≤ ∑ i ∈ s, f b i + L * (1 - size η b) + ε := by
    obtain ⟨a, ia, min⟩ := exists_nearly_min (s := {a : E | 0 ≤ v a}) (i := 1) int_one (fun a => ∑ i ∈ s, f a i + L * (1 - size η a))
      (fun a _ => add_nonneg (f0 a) (mul_nonneg pL.le (sub_nonneg.2 (size_le_one a)))) q
    obtain ⟨g, fix, o⟩ := (show (fun i : s => p i) ⫫ (J.K, e, t) from apart_pi (hp 0).2.2 fun i => (hp i).2.2).symm.exists_copy a
    have same (y : V n) : J.share η (t * g • a) y = J.share η (t * a) y := by
      rw [share, share, ← length_smul g (a := t * a), smul_mul', show g • t = t from congrArg (·.2.2) fix, show perm g (J.K y) = J.K y from congrArg (·.1 y) fix]
    exact ⟨g • a, int_smul g ia, fun i m => o.symm.apply ⟨i, m⟩, by simpa only [f, same, size_smul, mem_ofPred] using min⟩
  have big : ‖e‖ / 2 ≤ size η (t * a) := by
    have one : ∑ i ∈ s, f 1 i ≤ s.card * volume.real U := by
      simpa using s.sum_le_card_nsmul (f 1) _ fun i _ => integral_mono (int 1 i) (const _) fun _ => J.share_le (Class.top _) (le 1) _
    have m := min 1 int_one
    rw [size_one] at m
    have : 1 - size η a ≤ ‖e‖ / 4 := le_of_mul_le_mul_left (by linarith [f0 a]) pL
    linarith [le_size_mul (η := η) it ia]
  refine ((h ⊤ _ (Class.top _) ⟨v_mul_nonneg it ia, le a⟩).sub (S' := {y | J.share η (t * a) y < 1 / 4}) fun y l => mem_ofPred.2 ((mem_ofPred.1 l).trans_le ?_)).card_le
    hM c.compact.measurableSet s x w c.sep c.sub fun i m => ?_
  · rw [← re, rk_ran, le_sub_iff_add_le, le_div_iff₀ pe]; simp; linarith
  have low : f a i ≤ volume.real U / 8 := by
    obtain ⟨hp, pos, o⟩ := hp i
    obtain ⟨oK, oe, ot⟩ := by simpa only [apart_prod] using o
    obtain ⟨k, ik, lk, drop⟩ := exists_impose (η := η) ia iI he hp oe (oa i m) (div_pos q pL)
    have mono (j) : 0 ≤ f a j - f (a * k) j := sub_nonneg.2 <| integral_mono (int ..) (int ..) fun u => by
      obtain ⟨q, h⟩ := exists_projAlong (J.K (w + x j + u))
      simp only [share, length_eq h, ← mul_assoc]; exact div_le_div_of_nonneg_right (size_mul_le_left ik _) J.unit_pos.le
    have one := Finset.single_le_sum (fun j _ => mono j) m
    have two := setIntegral_mono_on (int (a * k) i) ((const (‖p i‖ / 32)).add ((int a i).const_mul (1 - ‖p i‖))) c.compact.measurableSet fun u j => by
      obtain ⟨q, h, oq⟩ := exists_projAlong_apart (oK.symm.apply (w + x i + u))
      have d := div_le_div_of_nonneg_right (drop (q * t) (v_mul_nonneg h.int it) (by apart) (by rw [mul_assoc, te])) J.unit_pos.le
      have s := small i m u j
      simp only [Pi.add_apply, share, length_eq h, mul_assoc] at d s ⊢
      linear_combination d + s
    rw [integral_add' (const _) ((int a i).const_mul _), integral_const_mul, setIntegral_const, smul_eq_mul] at two
    rw [Finset.sum_sub_distrib] at one
    rw [oe.rank_mul] at lk
    have cost : L * (‖p i‖ * ‖e‖ / (256 * s.card)) = ‖p i‖ * volume.real U / 32 := by field_simp; linear_combination 32 * eL
    refine le_of_mul_le_mul_left ?_ pos
    change f (a * k) i ≤ _ + _ * f a i at two
    linear_combination one + two + min (a * k) (v_mul_nonneg ia ik) + L * (le_size_mul (η := η) ia ik + lk + cheap i m) + cost + mul_div_cancel₀ ε pL.ne' + 2 * ε₂ i m
  have markov := mul_meas_ge_le_integral_of_nonneg (.of_forall fun _ => J.share_nonneg ..) (int a i) (1 / 4)
  rw [measureReal_restrict_apply' c.compact.measurableSet] at markov
  have cover := measureReal_union_le (μ := volume) ({u | 1 / 4 ≤ J.share η (t * a) (w + x i + u)} ∩ U) {u ∈ U | J.share η (t * a) (w + x i + u) < 1 / 4}
  rw [show _ ∪ _ = U by ext u; simp only [mem_union, mem_inter_iff, mem_ofPred]; grind] at cover
  exact ENNReal.ofReal_le_of_le_toReal (show _ ≤ volume.real {u ∈ U | J.share η (t * a) (w + x i + u) < 1 / 4} by linarith [markov.trans low])

set_option maxHeartbeats 800000 in
theorem Full.compose (h : J.Full η (1 / 4) M B) (hM : 0 ≤ M) (l : J.Large J' η r Λ) (l' : J.Large J'' η r Λ') (d : Disjoint J'.frame.sites J''.frame.sites)
    (o : Lies J''.frame.sitesᶜ Λ) (o' : Lies J'.frame.sitesᶜ Λ') (pr : 0 < r) :
    ∃ I, IsLattice (J'.N ⊓ J''.N ⊓ J.N) I ∧ (1 - 9 * r ^ 2) * (rk J'.N * rk J''.N * rk J.N) ≤ size η I ∧ ∀ s x w (b b' : ℕ → V n), Cells B U s x →
      (∀ i ∈ s, ∀ u ∈ U, J.share₂ J' η Λ (w + x i + u) (b i) + J.share₂ J'' η Λ' (w + x i + u) (b' i) ≤ 1 / 32) →
      (∀ i ∈ s, rk J.N - J'.share₂ J'' η I (b i) (b' i) ≤ rk J.N / (256 * s.card)) → s.card * (volume.real U / 2) ≤ M := by
  have lies {α : Profile (FarGroup n)} (J : Jets E α W) : Lies J.frame.sites (J.N, J.K) := lies_prod.2 ⟨on_iff_lies.1 J.on_N, J.lies_K⟩
  have a₁ := (lies J).apart (lies J') l.disjoint
  have a₂ := (lies J).apart (lies J'') l'.disjoint
  have a₃ := (lies J').apart (lies J'') d
  have a₄ : (J''.N, J''.K) ⫫ Λ := ⟨_, lies J'', o⟩
  have a₅ : (J'.N, J'.K) ⫫ Λ' := ⟨_, lies J', o'⟩
  simp only [prod_apart, apart_prod] at a₁ a₂ a₃ a₄ a₅
  obtain ⟨⟨_, _⟩, _, k₁⟩ := a₁; obtain ⟨⟨_, _⟩, _, k₂⟩ := a₂; obtain ⟨⟨_, _⟩, _, k₃⟩ := a₃; obtain ⟨_, _⟩ := a₄; obtain ⟨_, _⟩ := a₅
  obtain ⟨e, ⟨ie, ee, re⟩, oe⟩ := exists_int_idem_apart (X := J.N) (z := (J'.N, J'.K, J''.N, J''.K)) (by apart)
  obtain ⟨_, _, _, _⟩ := by simpa only [apart_prod] using oe
  obtain ⟨f, ⟨jf, ff, rf⟩, of⟩ := exists_int_idem_apart (X := J'.N) (z := (e, J.K, J''.N, J''.K, Λ')) (by apart)
  obtain ⟨fe, _, _, _, _⟩ := by simpa only [apart_prod] using of
  obtain ⟨g, ⟨ig, gg, rg⟩, og⟩ := exists_int_idem_apart (X := J''.N) (z := (e, J.K, f, J'.K, Λ)) (by apart)
  obtain ⟨ge, _, gf, _, _⟩ := by simpa only [apart_prod] using og
  have he : IsProj e := ⟨ie, ee⟩; have hf : IsProj f := ⟨jf, ff⟩; have hg : IsProj g := ⟨ig, gg⟩
  have pe : 0 < ‖e‖ := by simpa [← re] using J.N_pos
  have pf : 0 < ‖f‖ := by simpa [← rf] using J'.N_pos
  have pg : 0 < ‖g‖ := by simpa [← rg] using J''.N_pos
  have pad {α' : Profile (FarGroup n)} {J' : Jets E α' W} {f Λ : E} {z : E × (V n → (lin E).Sub Unit)} (l : J.Large J' η r Λ) (hf : IsProj f) (rf : ran f = J'.N) (fe : f ⫫ e)
      (o : (f * e, Λ) ⫫ z) : ∃ a, 0 ≤ v a ∧ a ⫫ z ∧ Λ ∣ᵥ f * e * a ∧ 1 - size η a ≤ r * (‖e‖ * ‖f‖) := by
    obtain ⟨a, ia, da, la⟩ := (hf.mul he fe).exists_pad (η := η) l.int
    rw [(ran_le_idem (hf.mul he fe).idem).1 (by rw [ran_mul fe, re, rf, inf_comm]; exact l.le)] at da la
    obtain ⟨σ, fix, oa⟩ := o.exists_copy a
    obtain ⟨f₁, f₂⟩ : σ • (f * e) = f * e ∧ σ • Λ = Λ := Prod.ext_iff.1 fix
    have big : _ ≤ size η Λ := l.large
    rw [← re, ← rf, rk_ran, rk_ran] at big
    exact ⟨σ • a, int_smul σ ia, oa, by simpa only [smul_mul' σ _ a, f₁, f₂] using da.smul σ, by rw [size_smul, la, fe.rank_mul]; linarith⟩
  obtain ⟨a, ia, oa, da, la⟩ := pad (z := (g, J''.K)) l hf rf fe (by apart)
  obtain ⟨b, ib, ob, db, lb⟩ := pad (z := (f, J'.K)) l' hg rg ge (by apart)
  obtain ⟨ε, q, ε₁, ε₂⟩ : ∃ ε > 0, ε ≤ r * (‖e‖ * ‖g‖) ∧ ε ≤ r ^ 2 * (‖f‖ * ‖g‖ * ‖e‖) / 3 := ⟨_, by positivity, min_le_left .., min_le_right ..⟩
  obtain ⟨t, c, y, y', it, ic, iy, iy', ot, et, te, congr, lt, lc⟩ : ∃ t c y y' : E, 0 ≤ v t ∧ 0 ≤ v c ∧ 0 ≤ v y ∧ 0 ≤ v y' ∧ t ⫫ ((f, J'.K), g, J''.K) ∧ e * t = t ∧ t * e = t ∧
      size η (t * c - e * (a * y + b * y')) ≤ 0 ∧ 3 / 4 * ‖e‖ ≤ size η t ∧ 1 - size η c ≤ 9 * r ^ 2 * (‖f‖ * ‖g‖ * ‖e‖) := by
    have pos : 0 < 8 * r * ‖g‖ := by positivity
    obtain ⟨t, c, y, y', it, ic, iy, iy', ot, ot', congr, lt, lc⟩ := exists_compose (η := η) ia ib oa ob (by apart) pos q
    obtain ⟨w, iw, ow, sq⟩ : ∃ w, Within 0 0 w ∧ w ⫫ ((f, J'.K), g, J''.K) ∧ e * t * w * e = e * t * w := by
      obtain ⟨w, iw, sq⟩ := Weight.exists_square ee ie t
      obtain ⟨σ, fix, ow⟩ := ((show e ⫫ ((f, J'.K), g, J''.K) by apart).prod (apart_prod.2 ⟨ot, ot'⟩)).exists_copy w
      obtain ⟨f₁, f₂⟩ : σ • e = e ∧ σ • t = t := Prod.ext_iff.1 fix
      exact ⟨_, iw.smul σ, ow, by simpa only [smul_mul', f₁, f₂] using congrArg (σ • ·) sq⟩
    obtain ⟨u, wu, uw, iu⟩ := Valued.Basic.exists_int_inv iw
    have i : 0 ≤ v w := (within_iff_rks.1 iw).1
    have := apart_prod.2 ⟨ot, ot'⟩
    refine ⟨e * t * w, u * c, y, y', by integral, by integral, iy, iy', by apart, by simp [← mul_assoc, ee], sq, ?_, ?_, ?_⟩
    · rw [mul_assoc, ← mul_assoc w, wu, one_mul, mul_assoc, ← mul_sub]; exact (size_mul_le_right ie _).trans congr
    · have k := size_mul_le_left (η := η) iu (e * t * w)
      have : 1 - size η t ≤ ‖e‖ / 4 := le_of_mul_le_mul_left (by linarith) pos
      rw [mul_assoc, wu, mul_one] at k; linarith [le_size_mul (η := η) ie it, he.size (η := η)]
    have k := size_mul_le_right (η := η) i (u * c)
    rw [← mul_assoc, wu, one_mul] at k; linear_combination k + lc + 8 * r * ‖g‖ * la + 3 * ε₂
  obtain ⟨⟨tf, _⟩, tg, _⟩ := by simpa only [apart_prod] using ot
  have fge : f * g ⫫ e := by apart
  have all := (hf.mul hg gf.symm).mul he fge
  simp only [← re, ← rf, ← rg, rk_ran]
  refine ⟨f * g * e * c, ⟨by integral, by rw [← ran_mul gf.symm, ← ran_mul fge]; exact ran_mul_le ..⟩, ?_, fun s x w u u' cells small cheap => ?_⟩
  · have := le_size_mul (η := η) all.int ic
    rw [all.size, fge.rank_mul, gf.symm.rank_mul] at this; linarith
  have value (u u') : ∃ p : E, IsProj p ∧ ‖p‖ = J'.unit * J''.unit ∧ p ⫫ (J.K, e, t) ∧ size η (p * e * c) = length η (J'.K u ⊔ J''.K u') (f * g * e * c) ∧
      ∀ z, length η (J.K z) (t * p * c) ≤ J''.unit * length η (J.K z ⊔ J'.K u) Λ + J'.unit * length η (J.K z ⊔ J''.K u') Λ' := by
    have along {X : (lin E).Sub Unit} {γ : Type} [MulAction 𝔖 γ] {z : γ} (o : X ⫫ z) : ∃ p, ProjAlong X p ∧ p ⫫ z :=
      have ⟨e, ⟨i, j, r⟩, o⟩ := exists_int_idem_apart o; ⟨_, r ▸ projAlong_one_sub i j, o.of fun g f => by simp [smul_sub, f]⟩
    obtain ⟨p, hp, op⟩ := along ((show J'.K ⫫ (J.K, e, t, g, J''.K, Λ') by apart).apply u)
    obtain ⟨_, _, _, _, _, _⟩ := by simpa only [apart_prod] using op
    obtain ⟨p', hp', op'⟩ := along ((show J''.K ⫫ (J.K, e, t, f, p, Λ) by apart).apply u')
    obtain ⟨_, _, _, p'f, p'p, _⟩ := by simpa only [apart_prod] using op'
    obtain ⟨h₁, r₁⟩ := hf.quot hp (rf ▸ J'.K_le u)
    obtain ⟨h₂, r₂⟩ := hg.quot hp' (rg ▸ J''.K_le u')
    rw [rk_K, ← rf, rk_ran, sub_sub_cancel] at r₁
    rw [rk_K, ← rg, rk_ran, sub_sub_cancel] at r₂
    have both : p * f ⫫ p' * g := by apart
    refine ⟨_, h₁.mul h₂ both, by rw [both.rank_mul, r₁, r₂], by apart, ?_, fun z => ?_⟩
    · rw [length_eq (hp.mul hp' p'p.symm.commute)]; simp only [mul_assoc, p'f.commute.left_comm]
    obtain ⟨q, hq, oq⟩ := along ((show J.K ⫫ (p, f, p', g) by apart).apply z)
    obtain ⟨qp, _, qp', _⟩ := by simpa only [apart_prod] using oq
    have term {m p f a Λ y : E} (hm : IsProj m) (da : Λ ∣ᵥ f * e * a) (iy : 0 ≤ v y) (_ : m ⫫ p) (o : m ⫫ q) (_ : m ⫫ Λ) :
        size η (q * (m * (p * f)) * (e * (a * y))) ≤ ‖m‖ * size η (q * p * Λ) := by
      obtain ⟨k, ik, ek⟩ := da
      rw [← hm.size_mul (by apart), show q * (m * (p * f)) * (e * (a * y)) = m * (q * p * Λ) * (k * y) by
        simpa only [mul_assoc, o.commute.left_comm] using congrArg (m * q * p * · * y) ek]
      exact size_mul_le_left (by integral) _
    rw [length_eq hq, length_eq (hq.mul hp qp.commute), length_eq (hq.mul hp' qp'.commute), (show t ⫫ p * f * (p' * g) by apart).commute.eq, mul_assoc _ t, ← mul_assoc, ← r₁, ← r₂]
    grw [size_le_of_congr congr (v_mul_nonneg hq.int (h₁.mul h₂ both).int), mul_add, mul_add, size_add_le, term h₁ db iy' (by apart) (by apart) (by apart),
      both.commute.eq, term h₂ da iy (by apart) (by apart) (by apart)]
  choose p hp rp op sp lp using fun i => value (u i) (u' i)
  have := J.unit_pos; have := J'.unit_pos; have := J''.unit_pos
  refine h.cells hM cells he re it ic et te lt (fun i => ⟨hp i, by rw [rp]; positivity, op i⟩) w (fun i m z j => ?_) fun i m => ?_
  · grw [share, lp, rp, div_eq_mul_one_div _ (32 : ℝ), ← small i m z j]
    simp only [share₂]; apply le_of_eq; field
  grw [sp, rp, mul_div_assoc, ← cheap i m]
  simp only [share₂]; apply le_of_eq; field

end Jets
end FormsAsCovers.Blur.Curves
