import Gln.GaussianModel.RankTwo.Multipliers.Nagata.ConditionCount
import Gln.GaussianModel.SteinbergRankThree.Descent.Tower.Construction.Balls.SmallBalls.Main
import Gln.GaussianModel.SteinbergRankThree.Descent.Tower.Construction.Nagata.HammingIdeal
import Gln.GaussianModel.SteinbergRankThree.Descent.Tower.Construction.Nagata.SubsystemInclusion

namespace RankTwoForms.Nagata
open GaussianFoundations GaussianFoundations.Galois Maass Filter Topology SubsystemClass Varieties

variable {K L : Ground} {O : Origin₃ K} {B : Ball} {u : ℕ → ℕ} {κ : ℕ → ℝ} {a : Fin 2 → ℝ} {c δ : ℝ} (h : O.Small B) (z : Centre K L) (top : Tendsto u 𝒩 atTop)

local notation "𝓖" => fam L u
local notation "𝖵" => fun n => SubsystemClass.whole (O.ham z B (u n))
local notation "𝖨" => fun n => SubsystemClass.sub (O.ham z B (u n))

theorem whole_eq₃ : 𝖵 = up z.toHom fun n => O.prod B.members ^ u n := by ext; simp [up_apply]

include top

theorem hasTerms_whole₃ : HasTerms ((𝓖).cls 𝖵) fun _ => z.cl (K.S.cls (O.prod B.members)) := by
  simpa only [Origin₃.whole_hamming₄, cls_map _ (O.fixed_prod _)] using hasTerms_pow top (fixed_map z.toHom (O.fixed_prod B.members))

theorem rational_whole₃ : (𝓖).Rational 𝖵 := whole_eq₃ z ▸ rational_up _ (rational_pow top (O.fixed_prod _))

include h

theorem hasTerms_divisor₃ : HasTerms ((𝓖).cls 𝖵 - (𝓖).cls 𝖨) fun _ => O.divisor z B := by
  simpa only [Origin₃.rest, sub_sub_cancel] using (hasTerms_whole₃ (O := O) (B := B) z top).sub (h.proper.hasTerms_sub z top)

section
variable {P : ℕ → Sys (Fun L.k)} {I D H A : ℕ → (Fun L.k).Sub Unit}

theorem of_multiple₃ (p : (𝓖).Rational P) (e : ∀ᶠ n in 𝒩, subsystemClassMk (I n) (H n) (A n) = full (P n) * O.ham z B (u n)) : (𝓖).IsSubsystem H A I 1 ∧
    (𝓖).Rational (fun n => sys (H n) (A n)) ∧ (𝓖).cls (fun n => sys (H n) (A n)) = (𝓖).cls P + (𝓖).cls 𝖵 ∧ (𝓖).cls (fun n => sys (I n) (A n)) = (𝓖).cls P + (𝓖).cls 𝖨 := by
  have w : ∀ᶠ n in 𝒩, (P * 𝖵) n = sys (H n) (A n) := e.mono fun n e => by simpa using congr(($e).whole).symm
  refine ⟨isSubsystem u ((e.and p.over).mono fun n ⟨e, p⟩ => by simpa only [e] using! (over_full.2 p).mul (O.fixed_hamming z B (u n)).isOver)
    (((h.proper.tendsto_share z).comp top).congr' ((e.and p.over).mono fun n ⟨e, p⟩ => ?_)), (p.mul (rational_whole₃ z top)).of_eventuallyEq w,
    (cls_congr w).symm.trans (cls_mul p (rational_whole₃ z top)),
    (cls_congr (e.mono fun n e => by simpa using congr(($e).sub))).trans (cls_mul p (h.proper.converges_hamming z top).rational)⟩
  simp [e, share_mul, share.eq_1 (full _), p.pos.ne']

theorem schwarz₃ {T Q : ℕ → Sys (Fun L.k)} (t : (𝓖).IsPad T κ a) (q : Null u Q) (e : ∀ᶠ n in 𝒩, subsystemClassMk (I n) (H n) (A n) = full ((T * Q) n) * O.ham z B (u n))
    (d : (𝓖).IsSubsystem H A D 1) (l : ∀ᶠ n in 𝒩, I n ≤ D n) (err : O.error z B u (fun n => subsystemClassMk (D n) (H n) (A n)) ≤ δ)
    (thin : (𝓖).vol ((𝓖).cls T + (𝓖).cls 𝖵) ≤ (𝓖).vol ((𝓖).cls 𝖵) + δ) (few : ∀ᶠ n in 𝒩, rk (H n) - rk (D n) ≤ c * κ n * exc (H n) (A n)) :
    O.weight B ≤ c + (2 + 4 * O.weight B) * δ := by
  have rt := t.box.even.rational
  have rv := rational_whole₃ (O := O) (B := B) z top
  obtain ⟨i, r, ch, ci⟩ := of_multiple₃ h z top (rt.mul q.1) e
  rw [cls_mul rt q.1, q.cls, add_zero] at ch ci
  have rd := d.rational r one_pos
  have inc := incl_sys l rd.over (A' := A) (by simp) ((div_one (1 : ℝ) ▸ i.share.div d.share one_ne_zero).congr'
    (r.over.mono fun n o => div_div_div_cancel_right₀ (Sys.over_sys.1 o).2.2.ne' ..))
  have oi := (i.rational r one_pos).over
  have lo := inc.cls_le oi rd
  have hi := (d.incl r.over).cls_le rd.over r
  have div := h.le_dot_div z top (overSub r.over d) (by simpa using r) (by simpa using d.share)
  simp only [whole_subsystemClassMk, sub_subsystemClassMk, ch, ci] at div lo hi
  have tv := hasTerms_whole₃ (O := O) (B := B) z top
  have te := hasTerms_divisor₃ h z top
  have μ := h.weight_pos
  have ve := (tv.dot_eq top te).trans ((h.isGeneric z).orthogonal _)
  have ee := (te.dot_eq top te).trans (h.dot_divisor z)
  have oe := (HasTerms.rulings.dot_eq top te).trans (by simp [h.divisor_fst] : _ = (0 : ℝ))
  have ti := h.proper.hasTerms_sub z top
  have half := (h.proper.divisor_le z).dot (h.proper.nef_rest z)
  rw [← ti.dot_eq top (te.smul 2), ← ti.dot_eq top tv] at half
  have line : (𝓖).Line 𝖵 := by simpa using (fixed_map z.toHom (O.fixed_prod B.members)).fixed_line top (tendsto_self top)
  have full {Λ} (p : 0 ≤ Λ) : min ((𝓖).vol ((𝓖).cls 𝖨)) Λ ≤ (𝓖).hull (fun n => sys (D n) (A n)) Λ := by
    have := h.proper.le_hull_sub z top (α := 0) .one (by simpa using (HasTerms.rulings (K := L) (u := u)).smul 0) p
    rw [zero_add, one_mul, ← ti.vol_eq top] at this
    refine this.trans (((inc.covers oi rd.over).trans fun ε p => ?_).hull_le rd.over (h.proper.over_sub z top) p)
    filter_upwards [covers_mul (h.proper.over_sub z top) (rt.mul q.1).over ε p, e] with n c e
    rwa [← sub_subsystemClassMk _ (H n), e, SubsystemClass.sub_mul, sub_full, mul_comm]
  have many {Λ} (p : 0 ≤ Λ) : min ((𝓖).vol ((𝓖).cls 𝖵)) Λ ≤ 1 * (𝓖).hull (fun n => sys (D n) (A n)) Λ + c := by
    have w : ∀ᶠ n in 𝒩, T n * (𝖵 * Q) n = sys (H n) (A n) := e.mono fun n e => by simpa [mul_assoc, mul_comm (Q n)] using congr(($e).whole).symm
    rw [← line.hull_eq p]
    refine ((covers_mul rv.over q.1.over).hull_le (rv.mul q.1).over rv.over p).trans
      (t.hull_le_sub (rv.mul q.1).over p ?_ (d.share.congr' (w.mono fun n w => by simp only [w, Sys.rank_sys])))
    filter_upwards [w, few, d.const, d.le] with n w few c l
    exact w ▸ ⟨⟨_, _, _, c, l, rfl, rfl⟩, by simpa only [Sys.size_sys, Sys.rank_sys]⟩
  have bog {Λ Λ'} (p : 0 < Λ) (l : Λ ≤ Λ') := hull_sub_le rd p l
  have price {Λ} (p : 0 ≤ Λ) := price_hull_le_parameter₂ rd.over p
  rw [volume_eq_vol (.cls _)] at bog
  have nv := Nef.cls (𝓕 := 𝓖) 𝖵
  have nt := Nef.cls (𝓕 := 𝓖) T
  generalize (𝓖).cls 𝖵 = v, (𝓖).cls 𝖨 = i, (𝓖).cls T = t, (𝓖).cls (fun n => sys (D n) (A n)) = d, (𝓖).hull (fun n => sys (D n) (A n)) = f at *
  have hodge := two_mul_dot_self_le (d - (t + i))
  have v₁ := nv.dot_mono lo
  have v₂ := (nt.add nv).dot_mono hi
  rw [show (𝓖).dot (𝓖).rulings (d - (t + i)) = 0 by
    have a := (𝓖).nef_rulings.dot_mono lo; have b := (𝓖).nef_rulings.dot_mono hi; simp only [map_add, map_sub] at a b oe ⊢; linarith] at hodge
  obtain ⟨a, b, c⟩ : (𝓖).vol v = (𝓖).vol i + O.weight B ∧ O.weight B ≤ (𝓖).vol i ∧ (𝓖).vol d - (𝓖).vol i ≤ (1 + 2 * O.weight B) * δ := by
    simp only [vol_eq_dot, map_add, map_sub, map_smul, LinearMap.add_apply, LinearMap.sub_apply, smul_eq_mul] at hodge v₁ v₂ thin div ve ee half ⊢
    refine ⟨?_, ?_, ?_⟩ <;> linarith [dot_comm v i, dot_comm v t, dot_comm v d, dot_comm i t, dot_comm i d, dot_comm t d, mul_le_mul_of_nonneg_right err μ.le]
  have p := μ.trans_le b
  have δ0 := (O.error_nonneg z B u (overSub r.over ‹_›)).trans err
  have bog := bog p (Λ' := (𝓖).vol v) (by linarith) ((price p.le).antisymm (by simpa using full p.le))
  have many := min_self ((𝓖).vol v) ▸ many (Λ := (𝓖).vol v) (by linarith)
  grw [c, show (𝓖).vol v / (𝓖).vol i ≤ 2 by rw [div_le_iff₀ p]; linarith] at bog
  exacts [by linarith, by rw [a]; positivity]

end

theorem exists_ideals₃ {T R Y} (t : (𝓖).IsPad (up z.toHom T) κ a) (rt : (fam K u).Rational T) (r : (fam K u).Rational R) (incl : (fam K u).Incl (fun n => O.prod B.members ^ u n) R) (p : 0 < δ)
    (y : ∀ᶠ n in 𝒩, (Y n : SubsystemClass _).Over L.S.V.const L.S.V.field ∧ up z.toHom (T * R) n = (Y n).whole ∧ colength (Y n) ≤ (O.weight B + δ) * κ n)
    (err : O.error z B u Y ≤ δ) (thin : (𝓖).vol ((𝓖).cls (up z.toHom T) + (𝓖).cls 𝖵) ≤ (𝓖).vol ((𝓖).cls 𝖵) + δ) :
    ∃ S Z, (𝓖).Rational S ∧ (𝓖).Rational Z ∧ (𝓖).cls S ≤ (𝓖).cls (up z.toHom (T * R)) ∧ (𝓖).cls Z ≤ (𝓖).cls (up z.toHom (T * R)) ∧
      (𝓖).cls S + (𝓖).cls 𝖨 ≤ (𝓖).cls Z + (𝓖).cls 𝖵 ∧ (1 - δ) * (2 * O.weight B) ≤ (𝓖).dot ((𝓖).cls 𝖨) ((𝓖).cls (up z.toHom (T * R)) - (𝓖).cls Z) ∧
      ∀ Λ ≥ 0, (𝓖).hull (up z.toHom R) Λ ≤ (𝓖).hull S Λ + (5 + 4 * O.weight B) * δ := by
  obtain ⟨Q, H, A, N, A', m, q, g, e⟩ : ∃ (Q : ℕ → Sys (Fun L.k)) (H A N A' : ℕ → (Fun L.k).Sub Unit), Move H A N A' ∧ Null u Q ∧ O.error z B u (fun n => subsystemClassMk (H n) (N n) (A' n)) = 1 ∧
      ∀ᶠ n in 𝒩, sys (H n) (A n) = (full ((up z.toHom T * Q) n) * O.ham z B (u n)).whole ∧ sys (N n) (A' n) = up z.toHom (T * R) n := by
    obtain ⟨Q, H, A, N, A', m, q, e⟩ := exists_move (incl.mul_left rt.over) (rt.mul (rational_pow top (O.fixed_prod _))).over (rt.mul r).over
    refine ⟨_, _, _, _, _, m.map z.toHom, q.up z.toHom, ?_, e.mono fun n e => ?_⟩
    · have := h.tendsto_share z top (overSub m.second (m.ideal u)) ((rt.mul r).of_eventuallyEq (e.mono fun n e => by simp [e.2]))
      simp only [share_subsys, SitedFieldEmbedding.subsystemMap_subsys] at this
      exact tendsto_nhds_unique this m.share
    · simp only [← SitedFieldEmbedding.sysMap_sys, e]; simp [up_apply, mul_right_comm]
  obtain ⟨I, ei⟩ := (e.mono fun n e => exists_part e.1).choice
  obtain ⟨C, ec⟩ := ((e.and y).mono fun n ⟨e, y⟩ => exists_part (e.2.trans y.2.1)).choice
  have rp := (rational_up z.toHom rt).mul q.1
  obtain ⟨i, -, ch, ci⟩ := of_multiple₃ h z top rp ei
  have oc : L.OverSub fun n => subsystemClassMk (C n) (N n) (A' n) := (ec.and y).mono fun n h => by simpa only [h.1] using h.2.1
  obtain ⟨σ, c⟩ := exists_isSubsystem (𝓕 := 𝓖) (oc.mono fun _ h => (over_subsystemClassMk.1 h).1) (oc.mono fun _ h => (over_subsystemClassMk.1 h).2.1) A'
  have rn := (rational_up z.toHom (rt.mul r)).of_eventuallyEq (e.mono fun _ e => e.2.symm)
  have sz := (m.isSubsystem i).sup c
  have ss := sz.sup (m.ideal u)
  have l : ∀ᶠ n in 𝒩, I n ≤ (I n ⊔ C n) ⊓ H n := i.le.mono fun _ => le_inf le_sup_left
  have d := i.mono ((sz.const.and (m.ideal u).const).mono fun _ h => Class.inf _ h.1 h.2) l (.of_forall fun _ => inf_le_right)
  have ez : O.error z B u (fun n => subsystemClassMk (I n ⊔ C n) (N n) (A' n)) ≤ δ := by
    grw [O.error_sup_le z B u (overSub m.second (m.isSubsystem i)) oc, m.error_le₃ O z B u i, O.error_congr z B u ec, O.error_congr z B u ei, err]
    simpa [mul_comm (full _), O.error_mul_full z B u (.of_forall fun _ => (O.fixed_hamming ..).isOver) rp.over, -Pi.mul_apply] using (h.error_hamming z top le_rfl one_pos).le
  rw [← cls_congr (𝓕 := 𝓖) (e.mono fun _ e => e.2)]
  refine ⟨_, _, ss.rational rn one_pos, sz.rational rn one_pos, (ss.incl rn.over).cls_le (ss.rational rn one_pos).over rn,
    (sz.incl rn.over).cls_le (sz.rational rn one_pos).over rn, ?_, ?_, fun Λ l0 => ?_⟩
  · have := rn.cls_sup_le sz (m.ideal u) (m.isSubsystem i) l
    rwa [one_smul, one_smul, ← m.cls_eq i one_pos rn, ← m.cls_eq (Over.isSubsystem m.first) one_pos rn, ch, ci, add_left_comm, add_left_comm _ ((𝓖).cls (_ * Q)),
      add_le_add_iff_left] at this
  · have := h.le_dot_div z top (overSub rn.over sz) (by simpa using rn) (by simpa using sz.share)
    simp only [whole_subsystemClassMk, sub_subsystemClassMk] at this
    exact (mul_le_mul_of_nonneg_right (sub_le_sub_left ez 1) (by linarith [h.weight_pos])).trans this
  let b := O.weight B - (3 + 4 * O.weight B) * δ
  have many := Ultrafilter.eventually_not.2 fun few =>
    (schwarz₃ (c := b) h z top t q ei d l ((m.error_eq₃ O z B u d g).trans_le <|
      (O.error_mono z B u (overSub rn.over (m.isSubsystem d)) (overSub rn.over sz) (.of_forall fun _ => subsystemClassMk_le inf_le_left)).trans ez) thin few).not_gt (by linarith)
  have w : ∀ᶠ n in 𝒩, up z.toHom T n * up z.toHom R n = sys (N n) (A' n) := e.mono fun n e => by simp [e.2]
  refine (t.hull_le_sub (rational_up _ r).over l0 ?_ (ss.share.congr' (w.mono fun n w => ?_))).trans_eq (by rw [one_mul])
  swap; · simp only [w, Sys.rank_sys]
  filter_upwards [w, many, ss.const, ss.le, y, ec, m.second, (m.ratio.const_mul b).eventually_const_le (sub_lt_self _ p)] with n w many c l y ec o ratio
  refine w ▸ ⟨⟨_, _, _, c, l, rfl, rfl⟩, ?_⟩
  have few := y.2.2
  have o := (Sys.over_sys.1 o).2.2
  rw [← ec, colength_subsystemClassMk, div_le_iff₀ o] at few
  rw [mul_div, le_div_iff₀ o] at ratio
  simp only [Sys.size_sys, Sys.rank_sys, Pi.sup_apply, b] at many ratio ⊢
  linarith [rk_sup_add_inf (I n ⊔ C n) (H n), rk_mono (le_sup_right (a := I n) (b := C n)), mul_le_mul_of_nonneg_left ratio (t.unit_pos n).le]

end RankTwoForms.Nagata
