import Gln.GaussianModel.SteinbergRankThree.Frobenius.Lattices.Fibre

namespace SteinbergRankThree.Frobenius.Valuation
open GaussianFoundations GaussianFoundations.Galois Lin.Sub Maass Filter Topology RankTwoForms RankTwoForms.ValuedField
noncomputable section

variable [Datum] {Z : Flow} {K : Lin} [Tensor K] [Complete K] {W : Weil Z} {σ : Action Z K} {𝓕 : Functions W σ} {𝒞 : 𝓕.Classes} {x : Prime W}
  {η : Valuation 𝒞 x} {P X Y : η.Metric} {κ δ δ' : ℝ}

namespace Metric

theorem IsRed.le_hull_iff {V N A Λ} (r : X.IsRed V) (h : X.IsRepresentedBy₃ N A Λ) (p : 0 ≤ κ) : (1 - δ) * κ ≤ V.hull η.scales.res.range κ ↔
    ∀ Y ≤ Λ, κ * gens (η.scales.mod Λ) (η.scales.mod Y ⊔ sub (η.emb A)) ≤ gens Λ Y + δ * κ * X.rank := by
  have rank := r.rank_eq; have o := r.over
  obtain ⟨B, E, b, rfl, e⟩ := r.exists_basis h
  rw [Sys.rank_sys] at rank
  have k (Y) (l : Y ≤ Λ) : κ * gens (η.scales.mod Λ) (η.scales.mod Y ⊔ sub (η.emb A)) ≤ gens Λ Y + δ * κ * X.rank ↔
      (1 - δ) * κ * X.rank ≤ exc (red (η.incl E)) (η.scales.res (fib (b.down Y))) + κ * exc (η.scales.res (fib (b.down Y))) B := by
    have s : η.scales.res (fib (b.down Y)) ≤ red (η.incl E) := by grw [fib_le_red (b.down_le Y), η.scales.res_red]
    rw [gens_eq_excess_red_fib (η.scales.basis b), ValuedField.Basis.down_sup _ (by grw [l]; exact le_sub_span _), η.scales.down_basis,
      fib_sup (by grw [l]; simp), ValuedField.Basis.down_sub, fib_sub, IsScalingEmbedding.basis_rel, ← e, η.scales.fib_mod, sup_comm, Hulls.exc_sup_eq_sub_of_le s,
      gens_eq_excess_red_fib b, ← η.scales.res.toEmb.excess_hom_eq (X := red E), η.scales.res_red]
    have q {C} (l : C ≤ red (η.incl E)) : exc C (red (η.incl E) ⊓ B) = exc C B := by rw [excess_eq_rank_sub_rank_inf₂, excess_eq_rank_sub_rank_inf₂, ← inf_assoc, inf_eq_left.2 l]
    rw [q s, q le_rfl, rank]; constructor <;> intro <;> linarith
  rw [Sys.hull_sys, rank, le_div_iff₀ X.rank_pos]
  refine ⟨fun w Y l => (k Y l).2 (w.trans (rawHull_le p (SitedFieldEmbedding.range_self _ _))), fun w => le_unnormalisedHull_of_le (Sys.over_sys.1 o).1 p ?_⟩
  rintro _ ⟨C, -, rfl⟩ l
  obtain ⟨D, d, rfl⟩ := exists_red_le (F := C) (B := E) (by simpa [← η.scales.res_red] using l)
  have l : b.up (lat D) ≤ Λ := by grw [d, b.up_lat]
  simpa only [b.down_up, lat_inf_sub, inf_eq_left.2 d, fib_lat] using (k _ l).1 (w _ l)

theorem Wide.le (w : X.Wide κ δ) {N A Λ Y} (h : X.IsRepresentedBy₃ N A Λ) (l : Y ≤ Λ) :
    κ * gens (η.scales.mod Λ) (η.scales.mod Y ⊔ sub (η.emb A)) ≤ gens Λ Y + δ * κ * X.rank := by
  obtain ⟨_, _, _, k, w⟩ := w
  obtain ⟨g, rfl, rfl, rfl⟩ := h.exists_perm k
  rw [← gens_move g (η.scales.mod Λ)]
  simpa using w (move g Y) (by gcongr)

theorem IsRed.wide_iff {V} (r : X.IsRed V) (p : 0 ≤ κ) : X.Wide κ δ ↔ (1 - δ) * κ ≤ V.hull η.scales.res.range κ := by
  obtain ⟨N, A, Λ, h⟩ := X.exists_is
  rw [r.le_hull_iff h p]
  exact ⟨fun w _ => w.le h, fun w => ⟨N, A, Λ, h, w⟩⟩

theorem Wide.mul (h : P.Wide κ δ) (p : 0 < κ) (X : η.Metric) : (P * X).Wide κ δ := by
  obtain ⟨U, u⟩ := P.exists_isRed
  obtain ⟨V, v⟩ := X.exists_isRed
  exact ((u.mul v).wide_iff p.le).2 (((u.wide_iff p.le).1 h).trans (by simpa using (Sys.covers_mul η.scales.res.rich_range u.over v.over).hull_le p.le))

theorem Maps.relates {c U V} (h : Maps c δ X Y) (u : X.IsRed U) (v : Y.IsRed V) : Relates η.scales.res.range (c * X.rank) (δ * X.rank) U V := by
  obtain ⟨-, N, A, Λ, N', A', Λ', R, h, k, corank, near⟩ := h
  obtain ⟨B, E, b, s, e⟩ := u.exists_basis h
  obtain ⟨B', E', c, s', e'⟩ := v.exists_basis k
  obtain ⟨Q, q, l, small, near⟩ := exists_fibre η.scales b c near
  rw [← e, ← e'] at near
  refine ⟨_, _, _, _, Q, s, s', q, l, small.trans corank, (excess_mono₃ (fun _ m => ?_) inf_le_right).trans near⟩
  obtain ⟨y, m, r⟩ := mem_relPreimage.1 m
  exact mem_relPreimage.2 ⟨y, ⟨(rel_prod.1 (rel_le_iff.1 l _ _ r)).2, m⟩, r⟩

theorem Maps.refl (X : η.Metric) : Maps 0 0 X X :=
  let ⟨_, _, _, h⟩ := X.exists_is; ⟨rfl, _, _, _, _, _, _, relOfMat 1, h, h, by simp [gens_of_le], by simp⟩

protected def Enters (δ : ℝ) (X Y : η.Metric) : Prop := ∀ U V, X.IsRed U → Y.IsRed V →
  ∃ (Q : η.Metric) (T P : Sys η.Ω.Res), Q.IsRed T ∧ P.IsSub η.scales.res.range T ∧ EntersBy η.scales.res.range δ P U V

theorem Enters.mono (h : X.Enters δ Y) (l : δ ≤ δ') : X.Enters δ' Y := fun U V u v => let ⟨Q, T, P, q, s, e⟩ := h U V u v; ⟨Q, T, P, q, s, e.mono l⟩

theorem IsRed.enters {T B U V γ} (t : P.IsRed T) (u : X.IsRed U) (v : Y.IsRed V) (s : Sys.IsSub η.scales.res.range B T) (b : B.Over η.scales.res.range ⊤)
    (p : 0 < κ) (wide : (1 - δ) * κ ≤ B.hull η.scales.res.range κ) (lo : (1 - γ) * Y.rank ≤ B.rank * X.rank) (hi : B.rank * X.rank ≤ Y.rank)
    (h : Relates η.scales.res.range (δ * κ * Y.rank) (δ * Y.rank) (B * U) V) : X.Enters (4 * δ + γ) Y := fun U' V' u' v' => by
  rw [← u'.rank_eq, ← Sys.rank_mul, ← v'.rank_eq] at lo hi
  refine ⟨P, T, B, t, s, Relates.entersBy η.scales.res.rich_range ?_ b u'.over p wide lo hi⟩
  have i := (Maps.refl X).relates u' u
  rw [zero_mul] at i; rw [mul_comm B] at h ⊢
  simpa [v'.rank_eq] using ((i.mul b.source).trans h).trans ((Maps.refl Y).relates v v')

theorem Maps.enters_mul (h : Maps 0 δ X Y) (P : η.Metric) : (X * P).Enters (4 * δ) (Y * P) := by
  obtain ⟨T, t⟩ := P.exists_isRed
  obtain ⟨U, u⟩ := X.exists_isRed
  obtain ⟨V, v⟩ := Y.exists_isRed
  have r := h.relates u v
  have d : 0 ≤ δ := let ⟨_, _, _, _, _, _, _, _, _, _, l⟩ := r; nonneg_of_mul_nonneg_left ((exc_nonneg ..).trans l) X.rank_pos
  have := (Y * P).rank_pos
  rw [zero_mul] at r; rw [← add_zero (4 * δ)]
  refine IsRed.one.enters (B := 1) (u.mul t) (v.mul t) ⟨⊤, ⊤, ⊥, Class.top _, le_rfl, rfl, rfl⟩ .one one_pos (by simpa [Sys.hull_one]) (by simp [h.1]) (by simp [h.1]) ?_
  rw [one_mul]; exact (r.mul t.over.source).mono (by positivity) (by simp [h.1, t.rank_eq, mul_assoc])

theorem Enters.refl (p : 0 < δ) : X.Enters δ X := .mono (by simpa using (Maps.refl 1).enters_mul X) p.le

end Metric

end
end SteinbergRankThree.Frobenius.Valuation
