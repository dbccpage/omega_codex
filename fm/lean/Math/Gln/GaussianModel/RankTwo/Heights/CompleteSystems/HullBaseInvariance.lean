import Gln.GaussianModel.RankTwo.Heights.CompleteSystems.LatticeProductLength
import Gln.GaussianModel.RankTwo.Heights.CompleteSystems.Multiplicities

noncomputable section
namespace RankTwoForms.Heights.Complete
open GaussianFoundations GaussianFoundations.Galois Maass ValuedField Component Filter Topology

attribute [-instance] instSMulOfMul

variable {K : Lin} [Tensor K] [ValuedField K] {P : Type} {𝓢 : Surface K P} {X T : Frame K P} {V : Space K P} {Y : K.Mod Unit} {A l θ η η' ε Λ : ℝ} {τ : Kind}

theorem Frame.Stable.smul (h : T.Stable 𝓢 X l η Y) (v : V.Valid) (x : X.Valid) (t : T.Valid) (d : Disjoint X.sites T.sites)
    (dV : Disjoint V.sites (X.sites ∪ T.sites)) (y : Y ≤ X.lat) (o : Lies X.sites Y) (a : η ≤ η') (b : rk V.source * η ≤ V.rank * η') :
    T.Stable 𝓢 (V • X) l η' (V.lat * Y) := by
  obtain ⟨R, r, share, onto⟩ := h
  have n := t.smul x.1 d; have := v.lies; have := x.lies; have := t.lies; have oR : Lies (X.sites ∪ T.sites) R := r.on_sites
  have := x.κ_pos; have := t.κ_pos; have := t.rank_pos
  have pen : IsPencil T.sites T.lat Y R := ⟨t.countable, ((mul_comm ..).trans_le (Space.mul_le_lat x.1 t.1 d y le_rfl o t.lies)).trans_within r.within, t.lies, by sites⟩
  rw [Stable, toSpace_smul (V := V), mul_smul]
  refine ⟨V.lat * R, by rw [toSpace_smul, mul_comm V, mul_comm V.lat]; exact r.mul v dV.symm,
    (Space.share_mul_left v n.1 dV _ _ (Lies.compl oR dV) r.le.within).trans_le (share.trans a), ?_⟩
  rw [mul_eq_smul V.lat, mul_eq_smul V.lat, pen.hallLen_smul _ V.lat (l := by rw [κ_smul]; positivity), smul_comm, len_smul_right _ _ _ pen.within, fibreRank_lat, span_lat,
    toSpace_smul, Space.mul_rank, κ_smul, κ_smul]
  linarith [mul_le_mul_of_nonneg_left onto (rk_nonneg V.source), mul_le_mul_of_nonneg_right b n.unit_pos.le]

theorem Frame.Valid.exists_base (t : T.Valid) (x : X.Valid) (d : Disjoint X.sites T.sites) (o : Lies X.sites Y) {U : Set Site} (c : U.Countable) (l Λ : ℝ) :
    ∃ T' : Frame K P, T'.Valid ∧ T'.pair = T.pair ∧ Disjoint U T'.sites ∧ (X.toSpace • T').hull 𝓢 l Λ (Y * T'.lat) = (X.toSpace • T).hull 𝓢 l Λ (Y * T.lat) := by
  obtain ⟨g, fix, off⟩ := GaussianFoundations.exists_copy x.countable t.countable c d
  have := t.hasLim
  refine ⟨⟨⟨g '' T.sites, perm g T.source, fun z => perm g (T.kernel z), T.rank⟩, T.κ⟩,
    ⟨⟨t.countable.image g, On.image t.source_on g, fun z => On.image (t.kernel_on z) g, by simpa using t.rank_eq, t.rank_pos⟩, t.κ_pos⟩, by simp [pair, Space.toSample₂], off, ?_⟩
  refine congrArg (· / _) (Eq.trans ?_ (𝓢.g.lenHull_move g ..))
  simp [Space.vanish, Space.lat, vanish_def, Lies.fixed o fix, On.fixed x.source_on fix, On.fixed (x.kernel_on _) fix]

namespace Frames
variable (𝓕 : Frames 𝓢)

theorem stable (v : τ.Valid) (o : τ.k ≤ l) (e : 0 < ε) : ∃ η > 0, ∀ᶠ y in 𝓕.pairs τ.a τ.b,
    ∀ Y, y.1.Holds 𝓢 τ.m τ.k (𝓕.colength τ) η Y → Lies y.1.sites Y → y.2.Stable 𝓢 y.1 l ε Y := by
  obtain ⟨δ, δ0, low⟩ := 𝓕.colength_le v (half_pos e)
  obtain ⟨η, η0, hη⟩ := exists_pos_mul_lt (lt_min δ0 (half_pos e)) 2
  obtain ⟨η₁, η₂⟩ := lt_min_iff.1 hη
  obtain ⟨H, H0, hm, hl⟩ := exists_height τ.m l
  refine ⟨η, η0, ?_⟩
  filter_upwards [𝓕.eventually_base v.a v.b low, 𝓕.spans v.a v.b H0 η0, 𝓕.valid_pairs ..] with ⟨X, T⟩ low ⟨R, s⟩ ⟨x, t, d⟩ Y y oY
  dsimp only at *
  have n := t.smul x.1 d; have := x.κ_pos; have := t.κ_pos; have := t.rank_pos; have := t.lies; have := s.le; have := s.within
  have h := s.holds x t d y (by sites) hm (o.trans hl)
  have top := le_sup_left.trans h.le
  have pen : IsPencil T.sites T.lat Y R := ⟨t.countable, ((mul_comm ..).trans_le top).trans_within s.within, t.lies, by sites⟩
  refine ⟨R, ⟨n.1, s.le, s.within, s.lies⟩, by linarith [n.gauss_le 𝓢 τ.m l R, n.defect_mono 𝓢 (le_refl R) hm hl, s.defect],
    sub_le_iff_le_add.1 <| pen.le_hallLen fun J i w o => ?_⟩
  have le : J * T.lat ⊔ R ≤ Y * T.lat ⊔ R := sup_le_sup_right (by gcongr) R
  have a := len_add le h.le (by within); have b := len_add i y.le (y.within.trans w)
  have c : (X.toSpace • T).len (X.toSpace • T).lat (J * T.lat ⊔ R) - (X.toSpace • T).len (X.toSpace • T).lat (Y * T.lat ⊔ R) ≤ X.len X.lat J - X.len X.lat Y + ε := by
    linarith [s.len J (i.trans y.le) (y.within.trans w) o, low _ h.le h.within (h.defect.trans (by linarith)), y.len]
  simp only [Frame.len, ← a, ← b, ← sub_div, add_sub_cancel_left, div_le_iff₀ n.unit_pos] at c
  rw [len_sup_of_le le_sup_right, mul_comm Y, mul_comm J] at c
  rw [pen.len_eq i, add_sub_right_comm, add_le_add_iff_right, sub_le_iff_le_add]
  exact c.trans_eq (by have := x.rank_pos; simp only [κ_smul, toSpace_smul, Space.mul_rank]; field_simp)

variable [Counted 𝓢]

theorem ample (A0 : 0 < A) (l0 : 0 < l) (e : 0 < ε) : ∀ᶠ y in 𝓕.pairs A A, ∃ C, y.2.Ample 𝓢 y.1.toSpace A l (A * A) ε C := by
  have v : Kind.Valid ⟨A, A, 0, A⟩ := ⟨A0, A0, le_rfl, A0.le⟩
  have μ0 := mul_pos A0 A0
  have vol : A * A ≤ 𝓕.vol ⟨A, A, 0, A⟩ := by simpa [density] using 𝓕.le_vol v
  obtain ⟨δ, δ0, flat⟩ := 𝓕.eventually_complete.1 (𝓕.le_hull' v l0.le μ0 vol (mul_pos μ0 (half_pos e)))
  obtain ⟨η, η0, hη⟩ := exists_pos_mul_lt (lt_min δ0 (half_pos e)) 2
  obtain ⟨η₁, η₂⟩ := lt_min_iff.1 hη
  have H0 := add_pos A0 l0
  filter_upwards [𝓕.eventually_base A0 A0 flat, 𝓕.spans A0 A0 H0 η0, 𝓕.valid_pairs ..,
    𝓕.eventually_fst (𝓕.eventually_exists v ((𝓕.eventually_holds _ η0).and (𝓕.generates v l0.le (μ0.trans_le vol) e)))]
    with ⟨W, T⟩ flat ⟨R, s⟩ ⟨x, t, d⟩ ⟨C, o, ⟨_, h⟩, gen⟩
  dsimp only at *
  have c : W.IsFull C := ⟨x.1, h.le, h.within, o⟩
  have n := t.smul x.1 d; have z := c.mul t.1 d; have := s.le; have := s.within
  have exponent := (x.gauss_le 𝓢 _ _ C h.le.within).trans h.defect
  specialize flat _ ((s.holds x t d h (by sites) (fun _ => H0.le) (by linarith)).mono (by linarith))
  refine ⟨C, c, by linarith, gen, sub_le_comm.1 <| 𝓢.g.le_lenHull fun J i w => ?_⟩
  have top : C * T.lat ≤ (W.toSpace • T).lat := z.le
  have own := z.share_le_lenShare_div_rank_add 𝓢.g A l i
  rw [Space.share_mul_right x.1 t.1 d _ _ (by sites) h.le.within] at own
  have share : (W.toSpace • T).share 𝓢.g (fun _ => A + l) (J ⊔ R) - ε / 2 ≤ 𝓢.g.lenShare ((W.toSpace * T.toSpace).own (C * T.lat) l) J / (W.toSpace * T.toSpace).rank := by
    have := (n.share_sup_le 𝓢.g (fun _ => A + l) J R).trans (add_le_add own ((n.gauss_le 𝓢 _ _ R).trans s.defect)); linarith
  have cost := mul_le_mul_of_nonneg_left (flat.trans (n.hull_le 𝓢 _ _ _ (J ⊔ R) (by within) (by within) μ0.le)) n.unit_pos.le
  rw [mul_add, ← n.len_eq] at cost; rw [le_div_iff₀ z.rank_pos] at share; rw [z.lenShare_self_eq_mul_rank _ l0.le]
  simp only [κ_smul, toSpace_smul, Space.mul_rank] at cost share ⊢
  linarith only [cost, len_sup_right _ _ R w, mul_le_mul_of_nonneg_left share (mul_pos μ0 t.κ_pos).le]

theorem sharp (v : τ.Valid) (p : 0 ≤ θ) (Λ0 : 0 < Λ) (u : V.Valid) (pad : 𝓕.Pad V.toSample₂) (e : 0 < ε) : ∃ η > 0, ∀ᶠ y in 𝓕.pairs τ.a τ.b,
    Disjoint V.sites (y.1.sites ∪ y.2.sites) → ∀ Y, y.1.Holds 𝓢 τ.m τ.k (𝓕.colength τ) η Y → Lies y.1.sites Y →
      (V • y.1).hull 𝓢 (τ.k + θ) Λ (V.lat * Y) ≤ ((V • y.1).toSpace • y.2).hull 𝓢 (τ.k + θ) Λ (V.lat * Y * y.2.lat) + ε := by
  rcases (add_nonneg v.k p).eq_or_lt with l0 | l0
  · refine ⟨1, one_pos, (𝓕.valid_pairs ..).mono fun ⟨X, T⟩ ⟨x, t, d⟩ dV Y y o => ?_⟩
    have ⟨d₁, d₂⟩ := Set.disjoint_union_right.1 dV
    have b := x.smul u d₁; have n := t.smul b.1 (d₂.union_left d); have le := Space.mul_le_lat u x.1 d₁ le_rfl y.le u.lies o
    have top := Space.mul_le_lat b.1 t.1 (d₂.union_left d) le le_rfl (Lies.mul (Lies.inl u.lies) (Lies.inr o)) t.lies
    exact ((b.hull_le_share 𝓢 _ _ _ le.within Λ0.le).trans (mul_nonpos_of_nonneg_of_nonpos Λ0.le ((b.share_le _ le fun _ => l0.le).trans (by simp [← l0])))).trans <|
      add_nonneg (n.le_hull 𝓢 fun J i _ => add_nonneg (n.len_nonneg ..) (mul_nonneg Λ0.le (n.share_nonneg _ _ _ (i.trans top).within))) e.le
  have kl : τ.k ≤ τ.k + θ := le_add_of_nonneg_right p
  generalize τ.k + θ = l at *
  have ⟨pa, pb, _, _⟩ := v
  obtain ⟨η, η0, η1, main⟩ := hull_le_of_stable (𝓢 := 𝓢) l0 Λ0 e
  obtain ⟨δ, δ0, hδ⟩ := exists_pos_mul_lt (lt_min η0 (mul_pos u.rank_pos η0)) (1 + l)
  obtain ⟨δ₁, δ₂⟩ := lt_min_iff.1 hδ
  have lδ := mul_pos l0 δ0
  obtain ⟨η', η'0, stable⟩ := 𝓕.stable v kl δ0
  obtain ⟨D, total⟩ := 𝓕.hull_pad pad δ0
  obtain ⟨A, A0, AD, hA⟩ : ∃ A > 0, D ≤ A ∧ l * (1 + δ) * ((1 + τ.a * A⁻¹) * (1 + τ.b * A⁻¹)) < l + η :=
    ((eventually_gt_atTop 0).and <| (eventually_ge_atTop D).and <| tendsto_inv_atTop_zero.eventually <|
      ContinuousAt.eventually_lt (f := fun x => l * (1 + δ) * ((1 + τ.a * x) * (1 + τ.b * x))) (by fun_prop) continuousAt_const (by linarith)).exists
  have qa := add_pos A0 pa; have qb := add_pos A0 pb
  have big := (𝓕.keeps_gauss qa qb (t := 1 - √η) (A + l) ⟨sub_pos.2 ((Real.sqrt_lt' one_pos).2 (by linarith)), by simpa⟩ η0 u pad).and <|
    𝓕.eventually_base qa qb (tendsto_pair.eventually (total (A + τ.a) (by linarith) (A + τ.b) (by linarith)))
  refine ⟨η', η'0, 𝓕.eventually_pairs.2 ?_⟩
  filter_upwards [𝓕.eventually_pairs.1 stable, 𝓕.eventually_pairs.1 big, 𝓕.eventually_pairs.1 (𝓕.ample A0 l0 η0)] with ζ stable big ample
  have := 𝓕.neBot_frames A0 A0
  obtain ⟨W₀, w₀, ample, big⟩ := (eventually_valid.and <| (eventually_all ample).and <|
    tendsto_pair.eventually (eventually_curry_iff.1 ((𝓕.mul A0 A0 pa pb).eventually (eventually_copies.1 big)))).exists
  filter_upwards [stable, tendsto_pair.eventually big, eventually_valid] with X stable big x
  obtain ⟨W, w, dW, -, same⟩ := Space.exists_off (congrFun w₀.rank_toSample) w₀.rank_pos (u.countable.union x.countable)
  have ⟨d₁, d₂⟩ := Set.disjoint_union_left.1 dW
  filter_upwards [eventually_all stable, eventually_all (ample ⟨W, W₀.κ⟩ (Prod.ext same rfl) ⟨w, w₀.κ_pos⟩), eventually_valid,
    eventually_all (big (W • X) (Prod.ext ((Space.toSample_mul w x.1 d₂.symm).trans (congrArg (· * _) same)) rfl) (x.smul w d₂.symm))] with T₀ stable ample t₀ big d₀ dV Y y o
  have ⟨d₃, d₄⟩ := Set.disjoint_union_right.1 dV
  have b := x.smul u d₃; have o' : Lies (V • X).sites (V.lat * Y) := Lies.mul (Lies.inl u.lies) (Lies.inr o)
  obtain ⟨T, t, same, dT, eq⟩ := t₀.exists_base (𝓢 := 𝓢) b (d₄.union_left d₀) o' (w.countable.union b.countable) l Λ
  have ⟨d₅, d⟩ := Set.disjoint_union_left.1 dT; have ⟨d₆, d₇⟩ := Set.disjoint_union_left.1 d
  obtain ⟨C, c⟩ := ample T same t d₅
  obtain ⟨keeps, total⟩ := big T same t (d₅.union_left d₇)
  refine (main b t d c (dW.symm.union_right d₅) (mul_pos A0 A0) (Space.mul_le_lat u x.1 d₃ le_rfl y.le u.lies o) o'
    ((stable T same t d₇ Y y o).smul u x t d₇ (d₃.union_right d₆) y.le o (by linarith) ((mul_le_of_le_one_left δ0.le (rk_le_one _)).trans (by linarith)))
    (smul_comm V W X ▸ keeps (d₁.union_right d₃)) ?_).trans_eq (congrArg (· + ε) eq)
  have n := t.smul (x.smul w d₂.symm).1 (d₅.union_left d₇); have d₈ := (d₁.union_right d₃).union_right d₆
  have f := n.smul u d₈; have κ := t.κ_pos
  dsimp only [Frame.pair] at total
  rw [← Space.toSample_mul u n.1 d₈, ← toSpace_smul, f.mean_rank] at total
  rw [smul_comm W, toSpace_smul (V := V), mul_smul]
  refine (mul_le_mul_of_nonneg_left (le_trans (Samp.hull_mono _ _ (mul_le_mul_of_nonneg_right (by gcongr <;> linarith) κ.le)) total) l0.le).trans ?_
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (le_trans (le_of_eq (by field_simp)) (mul_le_mul_of_nonneg_right hA.le (mul_pos A0 A0).le)) f.unit_pos.le

end Frames
end RankTwoForms.Heights.Complete
