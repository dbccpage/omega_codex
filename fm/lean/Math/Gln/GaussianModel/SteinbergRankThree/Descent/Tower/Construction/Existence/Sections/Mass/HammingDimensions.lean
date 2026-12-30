import Gln.GaussianModel.RankTwo.HybridCorrelationCriterion.Tower.Sections.Mass.HammingDimensions
import Gln.GaussianModel.SteinbergRankThree.Descent.Tower.Construction.Jets.IdealSectionCount
import Gln.GaussianModel.SteinbergRankThree.Descent.Tower.Construction.Nagata.SchwarzLemma
import Gln.GaussianModel.SteinbergRankThree.Descent.Tower.Construction.Existence.Sections.Factor.Defs

namespace RankTwoForms.Hybrid.RescaledLength
open GaussianFoundations GaussianFoundations.Galois Maass Varieties Filter Topology SubsystemClass Nagata
variable {K L : Ground} {O : Origin₃ K} {B : Ball} {u : ℕ → ℕ} {τ p : ℝ} {κ : ℕ → ℝ} {R t : ℕ}

variable (O B) in
noncomputable def area₃ (k τ : ℝ) : ℝ := letI α := τ • (1, 0) + k • K.S.cls (O.prod B.members); Surf.dot α α / 2

theorem exists_dims₃ (h : O.Small B) (z : Centre K L) (top : Tendsto u 𝒩 atTop) (R : ℕ) (p : 0 < τ) :
    ∃ T κ, (fam L u).IsPad T κ (fun _ => τ) ∧ (fam L u).Swallows T κ ∧ (∀ i, (T i).Over L.S.V.const L.S.V.field) ∧
      letI P (i) := full (T i * (Fun.map z.emb).sysMap (O.prod B.members) ^ u i)
      Dim L.S.V.const κ P (area₃ O B 1 τ) ∧ ∀ t ≤ R, Dim L.S.V.const κ
        (fun i => (z.vanishing (O.prod B.members)).hamming (u i) ⌈B.radius * (t / (R + 1)) * u i⌉₊ * P i) (area₃ O B 2 τ - weights₃ O B R t) := by
  let V := up z.toHom (O.power B.members u)
  have v : (fam L u).Line V := by obtain ⟨e, q⟩ := exists_changes z.toHom u; simpa only [q] using (O.line_power top B.members).map e
  have hv : HasTerms ((fam L u).cls V) fun _ => z.cl (K.S.cls (O.prod B.members)) := by simpa only [whole_eq₃] using! hasTerms_whole₃ (O := O) (B := B) z top
  have small (t : Fin R) := h.mono (le_ballAtStep t.2.le)
  obtain ⟨T, κ, pad, w, o, c⟩ := exists_frame (X := Sum.elim (V ^ · : ℕ → _) fun t : Fin R => V * O.hammingBallSystem z (rung B R t) u)
    (Sum.rec (fun k => (v.pow k).over) fun t => v.over.mul ((small t).rational_hammingBallSystem z top).over) p
  have line := pad.box.line
  have pos {X} (x : (fam L u).Rational X) : 0 < (fam L u).vol ((fam L u).cls (T * X)) := by
    refine (pow_pos p 2).trans_le ?_
    rw [← pad.box.cls_cube.2, ← volume_eq_vol (.cls _), ← volume_eq_vol (.cls _)]
    exact volume_mono (.cls _) (.cls _) (by simpa [cls_mul line.rational x] using (Nef.cls X).nonneg)
  let α (k : ℕ) := τ • (1, 0) + (k : ℝ) • K.S.cls (O.prod B.members)
  have terms (k : ℕ) : HasTerms ((fam L u).cls (T * V ^ k)) fun _ => z.cl (α k) := by
    rw [cls_mul line.rational (v.pow k).rational, cls_pow v.rational, pad.box.cls_cube.1]
    simpa only [α, map_add, map_smul, show z.cl (1, 0) = (1, 0) from Prod.ext rfl (map_zero z.prim)] using (HasTerms.rulings.smul τ).add (hv.smul k)
  have whole (k : ℕ) : Dim L.S.V.const κ (fun i => full ((T * V ^ k) i)) (area₃ O B k τ) := by
    have l := line.mul (v.pow k)
    have e : _ = area₃ O B k τ := ((terms k).vol_eq top).trans (by rw [Surf.IsChange.dot_cl]; rfl)
    have p := e ▸ pos (v.pow k).rational
    exact dim_of_flat (l.over.mono fun _ => over_full.2) (tendsto_const_nhds.congr' (l.over.mono fun i o => by simpa [SubsystemClass.share] using (div_self o.pos.ne').symm))
      (fun _ => sub_full _) pad.unit_pos l.rational e p (by rw [l.hull_eq p.le, e, min_self]) (c (.inl k))
  refine ⟨T, κ, pad, w, o, by simpa [V, up_apply] using whole 1, ?_⟩
  rintro (_ | t) l
  · have e (X : SubsystemClass (Fun L.k)) (m) : X.hamming m 0 = full (X.whole ^ m) := by rw [← whole_hamming X m 0]; simp [SubsystemClass.hamming]
    convert whole 2 using 2
    · simp only [Nat.cast_zero, zero_div, mul_zero, zero_mul, Nat.ceil_zero, e, ← full_mul]; simp [V, up_apply, sq]; ac_rfl
    · simp [weights₃]
  have s := small ⟨t, l⟩
  have r := s.rational_hammingBallSystem z top
  have x := line.mul v
  have e : (fam L u).vol ((fam L u).cls (T * V * O.hammingBallSystem z (rung B R t) u)) = area₃ O B 2 τ - weights₃ O B R (t + 1) := by
    have := ((terms 2).sub (s.hasTerms_drop z top)).vol_eq top
    rw [s.dot_sub_sq] at this
    convert this using 2
    · rw [sq, ← mul_assoc, cls_mul x.rational r, cls_mul x.rational v.rational, Origin₃.drop]; change _ = _ - ((fam L u).cls V - (fam L u).cls _); abel
    · simp only [area₃, α, weights₃, Nat.cast_ofNat]; ring
  have p := pos (v.rational.mul r)
  rw [← mul_assoc, e] at p
  have := dim_of_flat (Y := fun i => O.ham z (rung B R t) (u i) * full ((T * V) i)) (x.over.mono fun _ o => (O.fixed_hamming ..).isOver.mul (over_full.2 o))
    (((s.proper.tendsto_share z).comp top).congr' (x.over.mono fun i o => by beta_reduce; rw [share_mul, SubsystemClass.share.eq_1 (full _), sub_full, whole_full, div_self o.pos.ne', mul_one]; rfl))
    (fun _ => by rw [SubsystemClass.sub_mul, sub_full, mul_comm]; rfl) pad.unit_pos (x.rational.mul r) e p
    (by simpa only [e, min_self] using s.min_le_hull z top x p.le) (mul_assoc T .. ▸ c (.inr ⟨t, l⟩))
  simpa [Origin₃.ham, V, up_apply] using this

end RankTwoForms.Hybrid.RescaledLength
