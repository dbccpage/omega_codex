import Gln.GaussianModel.RankTwo.TameSystems.Norm.Tails

namespace Maass.Varieties
open GaussianFoundations GaussianFoundations.Galois Filter Topology Norms
noncomputable section

variable {I : Type} {Ω : I → Lin} [∀ n, Tensor (Ω n)] {𝓕 : Varieties Ω (Fin 2)}
  {X Y : ∀ n, Sys (Ω n)} {N A N' A' : ∀ n, (Ω n).Sub Unit} {i : Fin 2} {u v w m q w' m' q' : ℝ} {ρ ρ' : I → ℝ} {S : I → Set Site}
  {B B' C C' D D' : ∀ n, ((𝓕.term n).height i).L.Sub Unit}

variable (𝓕 i) in
structure SlopeLimit (B C : ∀ n, ((𝓕.term n).height i).L.Sub Unit) (ρ : I → ℝ) (w m q : ℝ) : Prop where
  pos : ∀ᶠ n in 𝓕.𝒰, 0 < ρ n
  sq : ∀ᶠ n in 𝓕.𝒰, Sq (B n) (C n)
  mass : Tendsto (fun n => (rk (C n) - rk (B n)) / ρ n) 𝓕.𝒰 (𝓝 w)
  first : Tendsto (fun n => (ht (B n) - ht (C n)) / ρ n / 𝓕.unit n) 𝓕.𝒰 (𝓝 m)
  second : Tendsto (fun n => sqs (B n) (C n) / ρ n / 𝓕.unit n ^ 2) 𝓕.𝒰 (𝓝 q)

theorem SlopeLimit.adds (x : 𝓕.SlopeLimit i B C ρ w m q) (y : 𝓕.SlopeLimit i B' C' ρ' w' m' q')
    (h : ∀ᶠ n in 𝓕.𝒰, Adds (B n) (C n) (B' n) (C' n) (D n) (D' n)) :
    𝓕.SlopeLimit i D D' (fun n => ρ n * ρ' n) (w * w') (w' * m + w * m') (w' * q + 2 * (m * m') + w * q') := by
  refine ⟨?_, ?_, (x.mass.mul y.mass).congr' ?_, ((y.mass.mul x.first).add (x.mass.mul y.first)).congr' ?_,
    (((y.mass.mul x.second).add ((x.first.mul y.first).const_mul 2)).add (x.mass.mul y.second)).congr' ?_⟩ <;>
    filter_upwards [x.pos, y.pos, x.sq, y.sq, h] with n p p' a b h <;> obtain ⟨c, d, e⟩ := a.adds b h
  exacts [mul_pos p p', c, by rw [d]; ring, by rw [h.ht_eq]; ring, by rw [e]; ring]

theorem SlopeLimit.moments {f : ℝ → ℝ} (x : 𝓕.SlopeLimit i B C ρ w m q)
    (h : ∀ u, 0 ≤ u → ∀ c < f u, ∀ᶠ n in 𝓕.𝒰, c < h0 (B n) (C n) (-(u * 𝓕.unit n)) / ρ n / 𝓕.unit n) : Moments f w m q := by
  intro y a b c y0 a0 p p' δ d k
  refine le_of_tendsto_of_tendsto (tendsto_riemannSum (F := fun n u => min (f u) (h0 (B n) (C n) (-(u * 𝓕.unit n)) / ρ n / 𝓕.unit n)) d.le fun u l =>
    tendsto_order.2 ⟨fun c g => (h u (y0.trans l) c g).mono fun _ => lt_min g, fun c g => .of_forall fun _ => min_lt_of_left_lt g⟩)
    (((x.second.const_mul a).add (x.first.const_mul b)).add (x.mass.const_mul c)) ?_
  filter_upwards [x.pos, x.sq] with n r s
  refine (riemannSum_mono y0 d.le fun u _ => (min_le_right ..).trans_eq (div_right_comm ..)).trans ?_
  grw [riemannSum_div, s.moments (𝓕.unit_pos n) y a b c y0 a0 p p' δ d k]
  exact le_of_eq (by ring)

theorem IsBest.exists_tendsto_sqs_cond (b : 𝓕.IsBest N A i B) (s) (h : Above (𝓕.sideTail s (fun n => sys (N n) (A n)) i) 0 q) : ∃ q' ≤ q,
    Tendsto (fun n => sqs (cond s (B n) ⊥) (cond s (((𝓕.term n).height i).emb (N n)) (B n)) / exc (N n) (A n) / 𝓕.unit n ^ 2) 𝓕.𝒰 (𝓝 q') :=
  have t := 𝓕.tendsto_lim ((b.squares s 1 one_pos).mono fun _ k => ⟨div_nonneg (div_nonneg (secondMoment_nonneg ..) (exc_nonneg ..)) (sq_nonneg _), k.2 q h⟩)
  ⟨_, le_of_forall_pos_le_add fun ε e => le_of_tendsto t ((b.squares s ε e).mono fun _ k => k.2 q h), t⟩

theorem IsBest.slopeLimit (b : 𝓕.IsBest N A i B) (x : 𝓕.Over fun n => sys (N n) (A n)) (h : Above (𝓕.upper (fun n => sys (N n) (A n)) i) 0 q) :
    ∃ q' ≤ q, 𝓕.SlopeLimit i B (fun n => ((𝓕.term n).height i).emb (N n)) (fun n => exc (N n) (A n)) 1 (𝓕.deg (fun n => sys (N n) (A n)) i) q' :=
  (b.exists_tendsto_sqs_cond true h).imp fun _ t => ⟨t.1, Eventually.mono x fun _ o => (Sys.over_sys.1 o).2.2, (b.squares true 1 one_pos).mono fun _ h => h.1, b.mass x,
    b.ht.congr' (Eventually.mono x fun n o => by simp [(((𝓕.term n).height i).neutral (Sys.over_sys.1 o).1).2]), t.2⟩

theorem Rational.moments (x : 𝓕.Rational X) (h : Above (𝓕.upper X i) 0 q) : Moments (𝓕.upper X i) 1 (𝓕.deg X i) q := by
  obtain ⟨N, A, rfl⟩ := exists_reps X
  obtain ⟨B, b⟩ := x.exists_isBest i
  obtain ⟨_, l, t⟩ := b.slopeLimit x.over h
  exact (t.moments fun u p c => b.eventually_lt (s := true) x p).mono l

theorem IsBest.mul (b : 𝓕.IsBest N A i B) (b' : 𝓕.IsBest N' A' i B') (x : 𝓕.Over fun n => sys (N n) (A n)) (y : 𝓕.Over fun n => sys (N' n) (A' n))
    (o : ∀ n, On (S n) (N n) ∧ On (S n) (A n) ∧ On (S n)ᶜ (N' n) ∧ On (S n)ᶜ (A' n)) : ∃ D, 𝓕.IsMove (fun n => N n ⊓ N' n) (fun n => A n ⊔ A' n) i D ∧
      ∀ᶠ n in 𝓕.𝒰, letI e := ((𝓕.term n).height i).emb; Adds (B n) (e (N n)) (B' n) (e (N' n)) (D n) (e (N n ⊓ N' n)) := by
  refine ⟨fun n => B n ⊓ ((𝓕.term n).height i).emb (N' n) ⊔ ((𝓕.term n).height i).emb (N n) ⊓ B' n,
    ⟨?_, squeeze_zero' (.of_forall fun _ => div_nonneg dist_nonneg (exc_nonneg ..)) ?_ (by simpa using (b.near.add b'.near).add (b.near.mul b'.near))⟩, ?_⟩
  all_goals
    filter_upwards [x, y, b.subq, b'.subq, b.sites, b'.sites] with n x y s s' p p'
    obtain ⟨c, a, r⟩ := Sys.over_sys.1 x
    obtain ⟨c', a', r'⟩ := Sys.over_sys.1 y
    obtain ⟨o₁, o₂, o₃, o₄⟩ := o n
    replace c := (𝓕.term n).le c; replace c' := (𝓕.term n).le c'
    specialize p _ o₁ o₂; specialize p' _ o₃ o₄
    have k := adds_inf s s' (On.indep_compl (Class.prod _ p (Height.on _ c o₁)) (Class.prod _ p' (Height.on _ c' o₃)))
    rw [((𝓕.term n).height i).emb.map_inf c c']
  · exact k.isSubbundlePair_tensor
  · have := Degree.dist_mul (Height.on _ c o₁) (Height.on _ a o₂) p (Height.on _ c' o₃) (Height.on _ a' o₄) p' s.3 s'.3
      (by rw [PartialRankEmbedding.exc_apply_apply _ c a]; exact (div_mul_cancel₀ _ r.ne').ge) (by rw [PartialRankEmbedding.exc_apply_apply _ c' a']; exact (div_mul_cancel₀ _ r'.ne').ge)
    rw [excess_inf_sup_of_on_compl₂ (Height.on _ c o₁) (Height.on _ a o₂) (Height.on _ c' o₃) (Height.on _ a' o₄), PartialRankEmbedding.exc_apply_apply _ c a, PartialRankEmbedding.exc_apply_apply _ c' a'] at this
    rwa [excess_inf_sup_of_on_compl₂ o₁ o₂ o₃ o₄, div_le_iff₀ (mul_pos r r'), ((𝓕.term n).height i).emb.map_sup a a']
  · exact k

theorem _root_.Maass.Norms.exists_pairs (X Y : ∀ n, Sys (Ω n)) : ∃ (N A N' A' : ∀ n, (Ω n).Sub Unit) (S : I → Set Site),
    (∀ n, On (S n) (N n) ∧ On (S n) (A n) ∧ On (S n)ᶜ (N' n) ∧ On (S n)ᶜ (A' n)) ∧ (fun n => sys (N n) (A n)) = X ∧ (fun n => sys (N' n) (A' n)) = Y ∧
      X * Y = fun n => sys (N n ⊓ N' n) (A n ⊔ A' n) := by
  choose N A N' A' S _ a b c d e f using fun n => Sys.exists_pair (X n) (Y n)
  exact ⟨N, A, N', A', S, fun n => ⟨a n, b n, c n, d n⟩, funext e, funext f, funext fun n => by rw [← sys_mul (a n) (b n) (c n) (d n), e, f]; rfl⟩

theorem Rational.moments_mul (x : 𝓕.Rational X) (y : 𝓕.Rational Y) (h : Above (𝓕.upper X i) 0 q) (k : Above (𝓕.upper Y i) 0 q') :
    Above (𝓕.upper (X * Y) i) 0 (q + 2 * (𝓕.deg X i * 𝓕.deg Y i) + q') := by
  have z := x.mul y
  obtain ⟨N, A, N', A', S, o, rfl, rfl, e⟩ := exists_pairs X Y
  rw [e] at z ⊢
  obtain ⟨B, b⟩ := x.exists_isBest i
  obtain ⟨B', b'⟩ := y.exists_isBest i
  obtain ⟨_, l, t⟩ := b.slopeLimit x.over h
  obtain ⟨_, l', t'⟩ := b'.slopeLimit y.over k
  obtain ⟨D, d, a⟩ := b.mul b' x.over y.over o
  refine ((t.adds t' a).moments fun u p c l => (d.eventually_lt (s := true) z p l).mono fun n h => ?_).above.mono (by linarith)
  rwa [excess_inf_sup_of_on_compl₂ (o n).1 (o n).2.1 (o n).2.2.1 (o n).2.2.2] at h

theorem Rational.upper_mul (x : 𝓕.Rational X) (y : 𝓕.Rational Y) (i) (p : 0 ≤ u) (q : 0 ≤ v) :
    𝓕.upper (X * Y) i (u + v) ≤ 𝓕.upper X i u + 𝓕.upper Y i v := by
  have z := x.mul y
  obtain ⟨N, A, N', A', S, o, rfl, rfl, e⟩ := exists_pairs X Y
  rw [e] at z ⊢
  obtain ⟨B, b⟩ := x.exists_isBest i
  obtain ⟨B', b'⟩ := y.exists_isBest i
  obtain ⟨D, d, a⟩ := b.mul b' x.over y.over o
  refine (d.sideTail_le z true (add_nonneg p q) (((b.tails true p).mul (b'.mass y.over)).add ((b'.tails true q).mul (b.mass x.over))) (a.mono fun n a => ?_)).trans_eq (by simp)
  have z := 𝓕.unit_pos n
  have r := exc_nonneg (N n ⊓ N' n) (A n ⊔ A' n)
  simp only [tailHt, cond]
  grw [a.h0_le_add (u * 𝓕.unit n), excess_inf_sup_of_on_compl₂ (o n).1 (o n).2.1 (o n).2.2.1 (o n).2.2.2, show u * 𝓕.unit n + -((u + v) * 𝓕.unit n) = -(v * 𝓕.unit n) by ring]
  exact le_of_eq (by ring)

theorem Rational.upper_inf (x : 𝓕.Rational fun n => sys (N n) (A n)) (y : 𝓕.Rational fun n => sys (N n) (A' n))
    (z : 𝓕.Rational fun n => sys (N n) (A n ⊓ A' n)) (i) (p : 0 ≤ u) :
    𝓕.upper (fun n => sys (N n) (A n ⊓ A' n)) i u ≤ 𝓕.upper (fun n => sys (N n) (A n)) i u + 𝓕.upper (fun n => sys (N n) (A' n)) i u := by
  obtain ⟨B, b⟩ := x.exists_isBest i
  obtain ⟨B', b'⟩ := y.exists_isBest i
  refine IsMove.sideTail_le (B := fun n => B n ⊓ B' n) ⟨?_, squeeze_zero' (.of_forall fun _ => div_nonneg dist_nonneg (exc_nonneg ..)) ?_
    (by simpa using b.near.add b'.near)⟩ z true p ((b.tails true p).add (b'.tails true p)) ?_
  all_goals
    filter_upwards [x.over, y.over, b.subq, b'.subq] with n x y s s'
    have le {a b c : ℝ} (h : c ≤ a + b) (p : 0 ≤ a) (q : 0 ≤ b) : c / exc (N n) (A n ⊓ A' n) ≤ a / exc (N n) (A n) + b / exc (N n) (A' n) :=
      (div_le_div_of_nonneg_right h (exc_nonneg ..)).trans ((add_div ..).trans_le (add_le_add
        (div_le_div_of_nonneg_left p (Sys.over_sys.1 x).2.2 (excess_mono₃ le_rfl inf_le_left)) (div_le_div_of_nonneg_left q (Sys.over_sys.1 y).2.2 (excess_mono₃ le_rfl inf_le_right))))
  · exact ⟨Bdl.inf s.1 s'.1, s.2, inf_le_left.trans s.3⟩
  · rw [((𝓕.term n).height i).emb.map_inf (Sys.over_sys.1 x).2.1 (Sys.over_sys.1 y).2.1, inf_inf_distrib_left]
    exact le (dist_inf_inf ..) dist_nonneg dist_nonneg
  · rw [← add_div]
    exact div_le_div_of_nonneg_right (le (by simpa [tailHt] using h0_inf_inf s s' _) (tailHt_nonneg s ..) (tailHt_nonneg s' ..)) (𝓕.unit_pos n).le

end
end Maass.Varieties
