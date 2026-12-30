import Gln.GaussianModel.RankTwo.TameSystems.GeneralSubspaces.Subspace
import Gln.GaussianModel.RankTwo.TameSystems.Sheaf.SpanOverField
import Gln.GaussianModel.MaassForms.Subsystems.Compactness.RankOneRescaling
import Gln.GaussianModel.MaassForms.Variety.Axiomatic.Limits.Defs

namespace Maass.General
open GaussianFoundations GaussianFoundations.Galois

variable {Ω : Lin} [Tensor Ω] [Complete Ω] {k F : SubField Ω} {X : Sys Ω}

theorem exists_top (h : k.Rich) (le : k ≤ F) (x : X.Over k F) :
    ∃ Y, F Y ∧ exc ⊤ Y = X.rank / X.size ∧ Varieties.Sheaf.Below k F (sys ⊤ Y) X ∧ Sys.Covers k 0 (sys ⊤ Y) X := by
  obtain ⟨E, A, rfl⟩ := X.exists_rep
  obtain ⟨e, a, w⟩ := Sys.over_sys.1 x
  obtain ⟨S, s, oE, oA⟩ := Sys.exists_sites E A
  have pos := w.trans_le (excess_le_rk₂ E A)
  obtain ⟨c, m, -⟩ := h.exists_cancel (Class.bot _) e (bot_lt_iff_ne_bot.2 (by rintro rfl; simp at pos)) s (Class.bot _) oE s
  have ⟨r, b⟩ := Varieties.Sheaf.below_down c s m e k.top a (Class.top _) (c.off_new oA)
  rw [inf_top_eq] at r b
  refine ⟨_, (m.mono le).down (Class.bot _) (F.inf (le e) a), by rwa [Sys.rank_sys, Sys.size_sys], b, fun M o Λ l => ?_⟩
  obtain ⟨P, Q, U, -, d, p, q, rfl⟩ := M.exists_off (s.union c.countable)
  replace p := On.compl p d; replace q := On.compl q d
  have off {Z : Ω.Sub Unit} (z : On (S ∪ c.new)ᶜ Z) : On c.newᶜ Z := On.mono z (by simp)
  have oK := Class.inf _ oE oA
  have oY : On (S ∪ c.new) (c.down (E ⊓ A)) := c.on_down_of_subset (On.inl oK) (by simp) (by simp)
  have := Ladder.Compact.rawHull_down h m (Class.bot _) l (k.inf e (Sys.over_sys.1 o).1) inf_le_left bot_le (Class.inf _ (c.off_new oE) (off p))
    (Class.sup _ (c.off_new oK) (off q))
  rw [c.down_sup_off (c.off_new oK) q (by simp [Fractions.pow_unit]), show c.down (E ⊓ P) = ⊤ ⊓ P by
    simpa [Fractions.pow_unit, inf_comm, c.down_off p] using c.down_inf_source P] at this
  rw [Sys.hull_mul_congr (A' := E ⊓ A) e o.source l (by simp), sys_mul (On.inl oE) (On.inl oK) p q, sys_mul (Class.top _) oY p q, Sys.hull_sys, Sys.hull_sys,
    excess_inf_sup_of_on_compl₂ (On.inl oE) (On.inl oK) p q, excess_inf_sup_of_on_compl₂ (Class.top _) oY p q, this, r, Hulls.excess_self_inf₃, rk_bot, sub_zero, zero_mul, add_zero]
  exact le_of_eq (by field_simp)

theorem exists_quarter (h : k.Rich) (le : k ≤ F) (x : X.Over k F) (size : X.size ≤ 4 * X.rank) : ∃ Y X' Z, F Y ∧ exc ⊤ Y = 1 / 4 ∧ X' * Z = sys ⊤ Y ∧
    X'.Over k F ∧ Z.Over k k ∧ Varieties.Sheaf.Below k F X' X ∧ Sys.Covers k 0 X' X := by
  obtain ⟨Y, y, r, b⟩ := exists_top h le x
  have x0 := x.pos
  have s0 := x0.trans_le X.rank_le_size
  obtain ⟨Q, q, -, -, e⟩ := h.exists_between (ι := Unit) (t := 1 - X.size / (4 * X.rank)) (Class.bot _) k.top bot_le
    (by simpa using div_le_one_of_le₀ size (by positivity)) (by simp; positivity)
  obtain ⟨g, S, oY, oQ⟩ := exists_indep Y Q
  replace e : exc ⊤ (perm g Q) = X.size / (4 * X.rank) := by simp [exc, e]
  replace q := k.perm_mem g q
  exact ⟨_, _, _, Class.sup _ y (le q), by rw [← top_inf_eq ⊤, excess_inf_sup_of_on_compl₂ (Class.top _) oY (Class.top _) oQ, r, e]; field_simp,
    by rw [sys_mul (Class.top _) oY (Class.top _) oQ, top_inf_eq], Sys.over_sys.2 ⟨k.top, y, by rw [r]; positivity⟩,
    Sys.over_sys.2 ⟨k.top, q, by rw [e]; positivity⟩, b⟩

end Maass.General

namespace Maass.Varieties
open GaussianFoundations GaussianFoundations.Galois Filter Topology
noncomputable section

variable {I : Type} {Ω : I → Lin} [∀ n, Tensor (Ω n)] [∀ n, Complete (Ω n)] {𝓕 : Varieties Ω (Fin 2)}
  {X Y : ∀ n, Sys (Ω n)} {N A U : ∀ n, (Ω n).Sub Unit} {ε : ℝ}

theorem deg_eq_of_length (x : 𝓕.Rational X) (y : 𝓕.Rational Y) (h : ‖𝓕.cls X - 𝓕.cls Y‖ = 0) (i) : 𝓕.deg X i = 𝓕.deg Y i := by
  simpa only [dot_ruling, sub_add_cancel, degree_cls x, degree_cls y] using dot_eq_of_length h (𝓕.ruling (i - 1))

theorem Rational.exists_quarter (x : 𝓕.Rational X) (size : ∀ᶠ n in 𝓕.𝒰, (X n).size ≤ 4 * (X n).rank) :
    ∃ Y, 𝓕.Subsheaf Y ∧ 𝓕.corank Y = 1 / 4 ∧ 𝓕.Covers X (quot Y) ∧ 𝓕.Covers (quot Y) X := by
  have := (size.and x.over).mono fun n h => General.exists_quarter (𝓕.term n).rich (𝓕.term n).le h.2 h.1
  simp only [skolem, eventually_and, Sheaf.Below] at this
  obtain ⟨Y, X', Z, f, r, e, o, z, ⟨c, tilt⟩, c'⟩ := this
  have z' : 𝓕.Over Z := z.mono fun n h => h.mono le_rfl (𝓕.term n).le
  have x' := (Over.rational (a := 𝓕.deg X) o fun i Λ => (le_of_tendsto_of_tendsto (Over.tendsto_tilt o i Λ.cast_nonneg) (x.over.tendsto_tilt i Λ.cast_nonneg)
    (tilt.mono fun n h => div_le_div_of_nonneg_right (h _ _ (𝓕.mul_unit_nonneg_for_price Λ.cast_nonneg n)) (𝓕.unit_pos n).le)).trans (x.tilt_le i Λ)).1
  have q := (z'.rational (a := 0) fun i Λ => z'.tilt_le Λ.cast_nonneg (z.mono fun n z => by
    have m := ((𝓕.term n).height i).neutral ((𝓕.const n).inf z.source z.kernel)
    simpa [Height.tilt] using div_nonpos_of_nonpos_of_nonneg ((tiltHt_le (𝓕.mul_unit_nonneg_for_price Λ.cast_nonneg n) m.1 _).trans_eq (by rw [m.2, dist_self]; simp)) z.pos.le)).1
  refine ⟨Y, ⟨f, fun _ => (x'.mul q).congr e⟩, (𝓕.lim_congr (r.mono fun n h => by simpa [exc] using h)).trans (𝓕.lim_const _), covers_of_zero ?_, covers_of_zero ?_⟩
  · filter_upwards [e, c, o, z] with n e c o z M m Λ l
    rw [quot, ← e, mul_right_comm, Sys.hull_mul_const (𝓕.term n).rich (o.top.mul m).source z l]
    exact c M m Λ l
  · filter_upwards [e, c', o, z] with n e c o z
    simpa [e] using (Sys.covers_mul (𝓕.term n).rich o z).trans c

theorem Rational.exists_subsheaf_ge (x : 𝓕.Rational fun n => sys (N n) (A n))
    (h : ∀ᶠ n in 𝓕.𝒰, 𝓕.const n (U n) ∧ U n ≤ N n ∧ rk (U n) ≤ 2 * exc (N n) (A n) ∧ exc (U n) (A n) = exc (N n) (A n)) :
    ∃ Y, 𝓕.Subsheaf Y ∧ 𝓕.corank Y = 1 / 4 ∧ 𝓕.Covers (fun n => sys (N n) (A n)) (quot Y) ∧
      ‖𝓕.cls (quot Y) - 𝓕.cls fun n => sys (N n) (A n)‖ = 0 ∧ 𝓕.Covers (quot Y) fun n => sys (U n) (A n) := by
  obtain ⟨V, v, size, e⟩ := x.exists_subspace
  have u : 𝓕.IsSubsystem N A U 1 := ⟨h.mono fun _ h => h.1, h.mono fun _ h => h.2.1, x.over.isSubsystem.share.congr' (h.mono fun _ h => by simp only [h.2.2.2])⟩
  have s := v.sup u
  have r := s.rational x one_pos
  have below {K} (k : 𝓕.IsSubsystem N A K 1) (l : K ≤ V ⊔ U) : 𝓕.Covers (fun n => sys ((V ⊔ U) n) (A n)) fun n => sys (K n) (A n) :=
    (IsSubsystem.incl ⟨k.const, .of_forall l, by
      simpa using (k.share.div s.share one_ne_zero).congr' (Eventually.mono x.over fun n h => div_div_div_cancel_right₀ (Sys.over_sys.1 h).2.2.ne' ..)⟩
        r.over).covers (k.rational x one_pos).over r.over
  obtain ⟨Y, y, q, a, b⟩ := r.exists_quarter (by
    filter_upwards [size, h] with n a b
    simp only [Sys.size_sys, Sys.rank_sys, Pi.sup_apply]
    linarith [a.1, a.2, b.2.2.1, rk_sup_add_inf (V n) (U n), rk_nonneg (V n ⊓ U n), excess_mono₃ (le_sup_left : V n ≤ V n ⊔ U n) (le_refl (A n))])
  have w := y.rational (by simp [q])
  replace a := ((s.incl x.over).covers r.over x.over).trans a
  exact ⟨Y, y, q, a, (NumLe.of_le (a.cls_le x w)).antisymm ((NumLe.of_length (by rwa [norm_sub_rev])).trans
    (.of_le ((b.trans (below v le_sup_left)).cls_le w (v.rational x one_pos)))), b.trans (below u le_sup_right)⟩

open Printed.Limits in
theorem exists_subsheaf (C : ℝ) {τ : ℝ} (t : 0 ≤ τ) (e : 0 < ε) : ∃ τ' ≥ 0, ∀ (I : Type) (Ω : I → Lin) [∀ n, Tensor (Ω n)] [∀ n, Complete (Ω n)]
    (𝓕 : Varieties Ω (Fin 2)) X, ∀ u > 0, 𝓕.Rational X → (∀ i, 𝓕.deg X i ≤ C * u) → ∃ Y, 𝓕.Subsheaf Y ∧ 𝓕.corank Y = 1 / 4 ∧ 𝓕.Covers X (quot Y) ∧
      ‖𝓕.cls (quot Y) - 𝓕.cls X‖ = 0 ∧ 𝓕.tail (quot Y) (τ' * u) ≤ 𝓕.tail X (τ * u) + ε * u := by
  by_contra! bad
  choose I Ω tensor complete 𝓖 X u pos x deg bad using fun j : ℕ => bad j j.cast_nonneg
  obtain ⟨N, A, rfl⟩ : ∃ N A : ∀ j n, (Ω j n).Sub Unit, X = fun j n => sys (N j n) (A j n) := ⟨_, _, funext₂ fun j n => (X j n).sys_source.symm⟩
  let S : Sequence Ω (Fin 2) := ⟨hyperfilter ℕ, 𝓖, u, pos⟩
  have limit {X : ∀ j n, Sys (Ω j n)} (h : ∀ᶠ j in S.𝒱, (𝓖 j).Rational (X j) ∧ ∀ i, (𝓖 j).deg (X j) i ≤ C * u j) : S.limit.Rational (glue X) :=
    (Sequence.rational_limit (S := S) (a := fun _ => C) (h.mono fun _ h => h.1) fun i δ d =>
      h.mono fun j h => (h.2 i).trans (mul_le_mul_of_nonneg_right (by linarith) (pos j).le)).1
  have r := limit (X := fun j n => sys (N j n) (A j n)) (.of_forall fun j => ⟨x j, deg j⟩)
  obtain ⟨U, sub, size, same⟩ := Rational.exists_subspace (𝓕 := S.limit) (N := fun p => N p.1 p.2) (A := fun p => A p.1 p.2) r
  have spec := (S.eventually_limit.1 (sub.const.and (sub.le.and size))).mono fun j h => (x j).exists_subsheaf_ge (U := fun n => U ⟨j, n⟩) h
  rw [skolem] at spec
  obtain ⟨Y, spec⟩ := spec
  have term : ∀ᶠ j in S.𝒱, (𝓖 j).Rational (quot (Y j)) ∧ ∀ i, (𝓖 j).deg (quot (Y j)) i = (𝓖 j).deg (fun n => sys (N j n) (A j n)) i :=
    spec.mono fun j h => have w := h.1.rational (by simp [h.2.1]); ⟨w, deg_eq_of_length w (x j) h.2.2.2.1⟩
  have y := limit (X := fun j => quot (Y j)) (term.mono fun j h => ⟨h.1, fun i => (h.2 i).trans_le (deg j i)⟩)
  have v : S.limit.Rational (glue fun j n => sys (U ⟨j, n⟩) (A j n)) := sub.rational r one_pos
  have big (i) : S.limit.tilt (glue fun j n => sys (N j n) (A j n)) i τ ≤ S.limit.deg (glue fun j => quot (Y j)) i := by
    have := degree_mono i ((Sequence.covers_limit (S := S) (X := fun j => quot (Y j)) (Y := fun j n => sys (U ⟨j, n⟩) (A j n))
      (spec.mono fun _ h => h.2.2.2.2)).cls_le y v)
    exact (r.over.tilt_le_of_nat (r.tilt_le i) t).trans
      ((deg_eq_of_length v r same i).ge.trans ((degree_cls v i).ge.trans (this.trans_eq (degree_cls y i))))
  obtain ⟨τ', t', near⟩ := ((eventually_ge_atTop 0).and (eventually_all.2 fun i =>
    (y.tendsto_deg i).eventually_const_lt ((sub_lt_self _ (half_pos e)).trans_le (big i)))).exists
  refine (eventually_const (f := (S.𝒱 : Filter ℕ))).1 ?_
  filter_upwards [spec, term, Nat.hyperfilter_le_atTop (tendsto_natCast_atTop_atTop.eventually_ge_atTop τ'), eventually_all.2 fun i =>
    ((Sequence.tendsto_tilt r.over i t).sub_const _).eventually_lt (Sequence.tendsto_tilt y.over i t') (near i)] with j ⟨a, b, c, d, _⟩ ⟨w, eq⟩ l near
  refine (bad j _ a b c d).not_ge ((w.over.tail_anti (mul_nonneg t' (pos j).le) (mul_le_mul_of_nonneg_right l (pos j).le)).trans ?_)
  simp only [S, div_sub' (pos j).ne', div_lt_div_iff_of_pos_right (pos j)] at near
  simp only [tail, eq, Fin.sum_univ_two]
  linarith [near 0, near 1]

end
end Maass.Varieties
