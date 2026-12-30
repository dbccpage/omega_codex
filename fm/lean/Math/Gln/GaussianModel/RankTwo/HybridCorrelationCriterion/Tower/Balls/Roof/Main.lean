import Gln.GaussianModel.RankTwo.HybridCorrelationCriterion.Tower.Balls.Roof.ExactRoofs

namespace RankTwoForms.Hybrid.Origins
open GaussianFoundations GaussianFoundations.Galois Maass Multi Filter Topology BallRoof
variable {A : Multi} {n l : ℕ} [NeZero n] {O : Origins A} {u : ℕ → ℕ} {s : Finset (Fin n)} {B : Ball} {ξ : NS (A.scaled u n)}

variable (O s B l ξ) in
structure IsRoof (v : ℕ → ℕ) (X R : ℕ → Sys (MultiSurfaceFunctions n A.k)) : Prop where
  pos (i) : 0 < v i
  top : Tendsto v (hyperfilter ℕ) atTop
  rational : (A.scaled v n).Rational X
  rational_roof : (A.scaled v n).Rational R
  incl : (A.scaled v n).Incl X R
  incl_whole : (A.scaled v n).Incl (fun i => (∏ j ∈ s, (Fun.value A.k j).sysMap ((O.of j).prod B.members)) ^ (l * v i)) R
  cls_eq : NS.cls (A.scaled v n) R = NS.cls (A.scaled v n) X
  degree (i) : NS.degree i (NS.cls (A.scaled v n) X) = NS.degree i ξ
  fixed (i) : A.Fixed (X i)
  terms : Tendsto (fun i => (v i : ℝ)⁻¹ • NS.mk (A.line u (X i))) (hyperfilter ℕ) (𝓝 ξ)
  vol (a b c : ℝ) : ((A.diag _).ns (NS.cls (A.scaled v n) X) + a • (A.diag _).ns (O.whole v s B) - b • O.ball v s B + c • NS.H _).vol =
    ((A.diag _).ns ξ + a • (A.diag _).ns (O.whole u s B) - b • O.ball u s B + c • NS.H _).vol
  flat {T w} {Λ : ℝ} (a b c : ℕ) : letI 𝓕 := (A.gen n).scaled v n; 𝓕.Box T w → 0 ≤ Λ →
    letI W (i) := T i * ((A.diag _).sys (X i) ^ a * (O.ham s B (l * v i)).whole ^ b * (O.ham s B (l * v i)).sub ^ c)
    min (NS.cls 𝓕 W).vol Λ ≤ 𝓕.hull W Λ

theorem _root_.RankTwoForms.Hybrid.BallRoof.le_hull_of_le {K J Y} {Λ : ℝ} : letI 𝓕 := A.scaled u n; IsIdeal 𝓕 K → IsIdeal 𝓕 J → (∀ i, K i ≤ J i) →
    (NS.cls 𝓕 fun i => (K i).sub) = (NS.cls 𝓕 fun i => (J i).sub) → 𝓕.Rational Y → ∀ m : ℕ, 0 ≤ Λ →
    letI P (W) := min (NS.cls 𝓕 (Y * W ^ m)).vol Λ ≤ 𝓕.hull (Y * W ^ m) Λ; (P fun i => (K i).sub) → P fun i => (J i).sub := by
  intro k j le e y m l h
  have c : (A.scaled u n).Covers (fun i => (J i).sub) fun i => (K i).sub := fun ε p => by
    filter_upwards [k.isOver, j.isOver, (k.share ▸ k.tendsto).eventually_const_le (sub_lt_self 1 p)] with i a b c
    exact (SubsystemClass.Blocks.covers_of_le a b (le i)).mono (by linarith)
  simp only [NS.cls_mul y (k.sub.pow m), NS.cls_mul y (j.sub.pow m), NS.cls_pow k.sub, NS.cls_pow j.sub, e] at h ⊢
  exact h.trans (((c.pow j.sub.over k.sub.over m).mul_left y.over).hull_le (y.mul (j.sub.pow m)).over (y.mul (k.sub.pow m)).over l)

theorem Small.exists_isRoof (h : O.Small B) (ne : s.Nonempty) (pos : ∀ i, 0 < u i) (top : Tendsto u (hyperfilter ℕ) atTop) (p : 0 < l)
    (x : Steady ξ) (o : ∀ j ∉ s, ∀ i, NS.degree (j, i) ξ = 0)
    (big : 2 * s.card * l * Cyc.deg (A.scaled u n) (ξ ^ (2 * s.card - 1) * O.whole u s B * ∏ j ∈ sᶜ, A.pt u j) <
      Cyc.deg (A.scaled u n) (ξ ^ (2 * s.card) * ∏ j ∈ sᶜ, A.pt u j)) : ∃ v X R, O.IsRoof l s B ξ v X R := by
  have f (j : Fin n) := (O.of j).fixed_prod B.members
  have z (s : Finset (Fin n)) : letI Z := ∏ j ∈ s, (Fun.value A.k j).sysMap ((O.of j).prod B.members); A.Fixed Z ∧ NS.mk (A.line u Z) = O.whole u s B := by
    induction s using Finset.induction with
    | empty => exact ⟨Varieties.Rational.one, by simp [whole, line, ← Pi.one_def]⟩
    | insert j s m ih =>
      rw [Finset.prod_insert m, whole, Finset.sum_insert m, ← whole, ← ih.2, pullback_cls pos (f j)]
      exact ⟨(fixed_value (f j)).mul ih.1, by simpa only [line, mul_pow] using! NS.cls_mul (rational_line (fixed_value (f j)) u) (rational_line ih.1 u)⟩
  have e := (NS.cls_pow (rational_line (z s).1 u) l).trans (congrArg _ (z s).2)
  simp only [Pi.pow_def, pow_right_comm _ (u _)] at e
  obtain ⟨k, ⟨X, R, ⟨x, cx⟩, ⟨r, iv, ix, cr⟩, fixed, t⟩, ⟨pos', top'⟩, vol, deg⟩ := ((frequently_mem_roof_of_steady (Z := _ ^ l) pos top x o ((z s).1.pow l)
    (fun j m i => (congrArg _ e).trans (by simp [whole, degree_pullback pos top _ (Surf.nef_cls _), m]))
    (by rw [show NS.mk (A.line u _) = _ from e]; simpa [mul_assoc] using big)).and_eventually
    ((slow_unit pos top).and ((vol_up pos top h ne ξ).and (degree_up pos ξ)))).exists
  have J := h.isIdeal_hamming₂ ne pos' top' p
  have x' := ((A.diag (Fun.tuples n)).arrow (u * k) n).rational x
  obtain ⟨j, ⟨pos'', top''⟩, vol', deg', a, b, ix, iv, ⟨K, div⟩, flat⟩ := ((slow_unit pos' top').and <| (vol_up pos' top' h ne (up k ξ)).and <| (degree_up pos' (up k ξ)).and <|
    (up_cls pos' x).and <| (up_cls pos' r).and <| (ix.slow x.over r.over).and <| (iv.slow ((((z s).1.pow l).over.pows u).pows k) r.over).and <|
    (BallRoof.divisor_pow pos' top' h ne p).and <| eventually_countable_forall.2 fun q : ℕ × ℕ × ℕ =>
      Varieties.hull_slow_box (((x'.pow q.1).mul (J.whole.pow q.2.1)).mul (J.sub.pow q.2.2))).exists
  rw [cx] at a; rw [cr] at b
  refine ⟨_, _, _, pos'', top'', a.1, b.1, ix, by simpa only [Pi.mul_apply, Pi.pow_apply, pow_mul] using! iv, b.2.trans a.2.symm, fun i => by rw [a.2, deg', deg],
    fun i => (fixed i).pow _, t.congr fun i => ?_, fun _ _ _ => by rw [a.2, vol', vol], fun {T w Λ} α β γ box l0 => ?_⟩
  · have := NS.cls_pow (rational_line (fixed i) u) (j i)
    have q : 0 < j i := Nat.pos_of_mul_pos_left (pos'' i)
    simp only [Pi.pow_def, pow_right_comm _ (u _)] at this
    rw [show NS.mk (A.line u (X i ^ j i)) = _ from this, smul_smul]; congr 1; simp only [Pi.mul_apply]; push_cast; field_simp
  have J' := h.isIdeal_hamming₂ ne pos'' top'' p
  have le (i) : O.ham s B (l * (u * k) i) ^ j i ≤ O.ham s B (l * (u * k * j) i) := (hamming_pow_le_mul ..).trans_eq (by rw [mul_assoc]; rfl)
  simp only [K.divisor_eq, J'.divisor_eq, SubsystemClass.whole_eq_of_le (le _), sub_right_inj] at div
  have y := box.even.rational.mul (((((A.diag (Fun.tuples n)).arrow _ n).rational a.1).pow α).mul (J'.whole.pow β))
  have := le_hull_of_le K J' le div y γ l0 <| by
    beta_reduce
    convert (flat (α, β, γ) T w 1 Λ (by rwa [Varieties.scale_scale _ pos' fun i => Nat.pos_of_mul_pos_left (pos'' i)]) l0).ge using 0
    rw [Varieties.scale_scale _ pos' fun i => Nat.pos_of_mul_pos_left (pos'' i), NS.vol_mk]
    refine iff_of_eq (congrArg (fun W => min (((A.gen n).scaled (u * k * j) n).vol (Varieties.cls _ W)) Λ ≤ ((A.gen n).scaled (u * k * j) n).hull W Λ) (funext fun i => ?_))
    have := SubsystemClass.whole_eq_of_le (le i)
    simp only [Pi.mul_apply, Pi.pow_apply] at this ⊢
    simp only [← this, SubsystemClass.whole_pow, SubsystemClass.sub_pow, Hom.sys, map_pow, pow_one, mul_pow, pow_right_comm _ (j i)]
    rw [mul_assoc, mul_comm]
  beta_reduce at this
  rwa [mul_assoc T] at this

end RankTwoForms.Hybrid.Origins
