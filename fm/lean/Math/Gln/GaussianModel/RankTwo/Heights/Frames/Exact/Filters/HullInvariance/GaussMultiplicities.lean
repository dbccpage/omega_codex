import Gln.GaussianModel.RankTwo.Heights.Frames.Exact.Filters.HullInvariance.Basic
import Gln.GaussianModel.RankTwo.Heights.CompleteSystems.DivisionByUnit

noncomputable section
namespace RankTwoForms.Heights.ExactFrameFilter
open GaussianFoundations GaussianFoundations.Galois Maass ValuedField Component Filter Topology Heights.Complete Set

variable {K : Lin} [Tensor K] [ValuedField K] {P : Type} {𝓢 : Surface K P} {a b c θ η ξ ε μ : ℝ} {g g' : K.Sub Unit}

theorem le_len_unit {X Z : Frame K P} {J} (x : X.Valid) (z : Z.Valid) (d : Disjoint X.sites Z.sites) (u : X.IsUnit 𝓢 X.sites θ ε g)
    (b : Z.toSample₂.BalancedAt 𝓢.g θ ξ (c * Z.κ)) (i : J ≤ (X.toSpace • Z).lat) (w : (X.toSpace • Z).lat ≲ J) (p : 0 < θ) (q : 0 < c) :
    c * (θ - ε - (X.toSpace • Z).share 𝓢.g (fun _ => θ) J - θ * ξ) ≤ (X.toSpace • Z).len (lat g * Z.lat) J := by
  obtain ⟨L, l, h⟩ := w.exists_pos
  have := z.κ_pos; have := x.rank_pos; have := z.rank_pos; have := u.lies; have := x.lies; have := z.lies
  have le : lat g ⊔ twist L X.lat ≤ X.lat := sup_le u.lat_le (twist_le _ l.le)
  have k := Space.le_len_mul (m := fun _ => θ) x.1 z.1 d b (fun _ => ⟨p.le, le_rfl⟩) le (by within) (by sites) i w
  rw [sup_mul_eq .., twist_mul .., ← Frame.lat_smul x.1 z d, len_sup_of_le h] at k
  have s := (u.le_share x (e := fun _ => θ) (.inr rfl) (fun _ => ⟨p.le, le_rfl⟩) p.le).trans (x.share_mono 𝓢.g (le_sup_left (b := twist L X.lat)) fun _ => le_refl θ)
  grw [← s] at k
  rw [Frame.len, le_div_iff₀ (z.smul x.1 d).unit_pos]
  exact le_trans (le_of_eq (by simp; ring)) k

theorem balancedAt_of_units {B : Space K P} {X X' T : Frame K P} {R R'} (b : B.Valid) (x : X.Valid) (x' : X'.Valid) (t : T.Valid)
    (d : Disjoint X.sites X'.sites) (dB : Disjoint B.sites (X.sites ∪ X'.sites)) (dT : Disjoint (B.sites ∪ (X.sites ∪ X'.sites)) T.sites)
    (u : (B • X).IsUnit 𝓢 (B.sites ∪ X.sites) θ ε g) (u' : (B • X').IsUnit 𝓢 (B.sites ∪ X'.sites) θ ε g')
    (h : letI N := (B * X.toSpace * X'.toSpace) • T
      R ≤ N.lat ∧ N.lat ≲ R ∧ N.defect 𝓢 θ θ R ≤ ε ∧ N.len (lat g * (X'.lat * T.lat)) (lat g' * (X.lat * T.lat) ⊔ R) ≤ ε)
    (r : (X.toSpace * T.toSpace).IsRel 𝓢.g R' ξ μ) (s : X.toSpace.Spans T.toSpace ((X.toSpace * T.toSpace).zero θ R') (T.κ / X.κ) (ε * X.κ))
    (bal : (X'.toSample₂ * T.toSample₂).BalancedAt 𝓢.g θ ξ (c * T.κ)) (k : 2 * (c * (θ * ξ + ε) + ε) ≤ c * θ * η) (p : 0 < θ) (q : 0 < c) :
    X.toSample₂.BalancedAt 𝓢.g θ η (c * X.κ) := by
  have := x.κ_pos; have := x.rank_pos; have := t.κ_pos; have := t.rank_pos; have := t.lies; have := u'.lies
  refine x.balancedAt_of_le_len fun J j o v => ?_
  have d₁ : Disjoint X.sites T.sites := by sites
  have d₂ : Disjoint X'.sites T.sites := by sites
  have d₃ : Disjoint (B.sites ∪ X.sites) (X'.sites ∪ T.sites) := by sites
  have d₄ : Disjoint (B.sites ∪ X'.sites) (X.sites ∪ T.sites) := by sites
  obtain ⟨d₅, d₆⟩ := disjoint_union_right.1 dB
  have z := t.smul x.1 d₁; have z' := t.smul x'.1 d₂; have bx := x.smul b d₅; have bx' := x'.smul b d₆; have n := z.smul bx'.1 d₄
  have swap : (B • X).toSpace • X'.toSpace • T = (B • X').toSpace • X.toSpace • T := by simp only [toSpace_smul, smul_smul]; rw [mul_right_comm]
  rw [mul_smul, ← toSpace_smul, swap, ← Frame.lat_smul x'.1 t d₂, ← Frame.lat_smul x.1 t d₁] at h
  obtain ⟨i, w, small, near⟩ := h
  obtain ⟨Y, y, wY, oY, sh, ln⟩ : ∃ Y ≤ (X.toSpace • T).lat, (X.toSpace • T).lat ≲ Y ∧ Lies (X.sites ∪ T.sites) Y ∧
      (X.toSpace • T).share 𝓢.g (fun _ => θ) Y ≤ X.share 𝓢.g (fun _ => θ) J + θ * ξ ∧ (X.toSpace • T).len (X.toSpace • T).lat Y ≤ X.len X.lat J + ε := by
    have le := sup_le (Space.mul_le_lat x.1 t.1 d₁ j le_rfl o t.lies) (Space.zero_le _ θ R')
    refine ⟨_, le, ⟨θ, le_sup_of_le_right le_sup_right⟩, Class.sup _ (by sites) (r.lies θ), (r.valid.share_sup_le _ _ _ _ (.of_le le)).trans
      (add_le_add (Space.share_mul_right x.1 t.1 d₁ _ _ (by sites)).le (r.share_zero fun _ => le_rfl)), (div_le_iff₀ z.unit_pos).2 ((s J j ⟨θ, v⟩ o).trans_eq ?_)⟩
    simp only [Frame.len, κ_smul, toSpace_smul, Space.mul_rank]; field_simp
  have top : (B • X').lat * Y ≤ ((B • X').toSpace • X.toSpace • T).lat := Space.mul_le_lat bx'.1 z.1 d₄ le_rfl y bx'.lies oY
  have : lat g' * (X.toSpace • T).lat ≤ ((B • X').toSpace • X.toSpace • T).lat := Space.mul_le_lat bx'.1 z.1 d₄ u'.lat_le le_rfl u'.lies z.lies
  have : lat g * (X'.toSpace • T).lat ≤ ((B • X').toSpace • X.toSpace • T).lat := swap ▸ Space.mul_le_lat bx.1 z'.1 d₃ u.lat_le le_rfl u.lies z'.lies
  have low := le_len_unit (J := (B • X').lat * Y ⊔ R) (c := c) (ξ := ξ) bx z' d₃ u (by rwa [toSpace_smul, Space.toSample_mul x'.1 t.1 d₂])
  rw [swap] at low
  have share := (n.share_sup_le 𝓢.g (fun _ => θ) ((B • X').lat * Y) R).trans
    (add_le_add ((Space.share_mul_left bx'.1 z.1 d₄ _ _ (Lies.compl oY d₄) (.of_le y)).trans_le sh) ((n.gauss_le 𝓢 θ θ R).trans small))
  rw [← u'.len_mul bx' (Lies.compl z.lies d₄) (Lies.compl oY d₄) wY] at ln
  have : Lies (X.sites ∪ T.sites) (X.toSpace • T).lat := z.lies
  have : Lies (B.sites ∪ X'.sites) (B • X').lat := bx'.lies
  have up := (n.len_triangle (lat g * (X'.toSpace • T).lat) (lat g' * (X.toSpace • T).lat ⊔ R) ((B • X').lat * Y ⊔ R)).trans (add_le_add near (ln.trans' (by
    rw [Frame.len, len_sup_of_le le_sup_right]
    exact n.len_mono le_rfl (le_sup_of_le_left (by have := u'.lat_le; gcongr ?_ * _)) (Within.mul (.refl _) wY))))
  rw [x.len_eq, mul_assoc c, mul_comm c, mul_assoc (X.κ * _)]
  gcongr _ * ?_
  linarith [low (sup_le top i) (by within) p q, mul_le_mul_of_nonneg_left share q.le]

theorem Raw.HasUnits.thick {𝓡 : Raw 𝓢} (units : 𝓡.HasUnits) (pa : 0 < a) (pb : 0 < b) (p : 0 < θ) (e : 0 < η) :
    ∃ c > 0, ∀ᶠ X in 𝓡.frames a b, X.toSample₂.BalancedAt 𝓢.g θ η (c * X.κ) := by
  have ξ : 0 < η / 4 := by positivity
  obtain ⟨L, L0, h⟩ := 𝓡.balanced_gauss ξ
  obtain ⟨σ, s, l⟩ := exists_between (lt_min (lt_min pa pb) (div_pos p L0))
  rw [lt_min_iff, lt_min_iff, lt_div_iff₀' L0, ← sub_pos, ← sub_pos (a := b)] at l
  have c := mul_pos s s
  obtain ⟨ε, ε0, k⟩ := exists_pos_mul_lt (mul_pos (mul_pos c p) ξ) (σ * σ + 1)
  obtain ⟨ζ, z, h, spans, 𝒳, late, units⟩ := (eventually_mem_nhdsWithin.and <| (𝓡.eventually_base s s (fun Y κ => Y.BalancedAt 𝓢.g θ (η / 4) (σ * σ * κ))
    (h σ s θ l.2.le)).and <| (𝓡.spans pa pb p ξ ε0).and (units pa pb p ε0)).exists
  obtain ⟨Y, y, -, mem, -⟩ := 𝓡.exists_sees l.1.1 l.1.2 (𝓡.eventually_mul l.1.1 l.1.2 s s (fun Y κ => ∀ X : Frame K P, X.pair = (Y, κ) → X.Valid → X ∈ 𝒳)
    (by rw [sub_add_cancel, sub_add_cancel]; exact Complete.eventually_all late)) countable_empty
  obtain ⟨W, w, d, ⟨mem, h⟩, -⟩ := 𝓡.exists_sees s s (mem.and h) y.countable
  refine ⟨_, c, (spans.and (eventually_valid.and late)).mono fun X ⟨spans, x, m⟩ => ?_⟩
  obtain ⟨N, n, d', eq⟩ := exists_copy_iso (y.mul w.1 d) (.refl _) x.countable
  rw [Space.toSample_mul y.1 w.1 d] at eq
  have x' : Frame.Valid ⟨N, W.κ⟩ := ⟨n, w.κ_pos⟩
  obtain ⟨B, g, g', b, dB, u, u', link⟩ := units X m _ (mem ⟨N, W.κ⟩ (Prod.ext eq rfl) x') d' ∅ countable_empty
  obtain ⟨T, t, dT, ⟨h, spans, link⟩, -⟩ := 𝓡.exists_sees z z (h.and (spans.and link)) (b.countable.union (x.countable.union x'.countable))
  obtain ⟨⟨R, i, v, small, near, -⟩, R', r, sp⟩ := And.intro (link dT) (spans (by sites))
  have := t.κ_pos
  exact balancedAt_of_units b x x' t d' (by simpa using dB) dT u u' ⟨i, v, small, near⟩ (r _ (.inr rfl)) sp
    (by rw [eq, mul_rotate]; exact h.mul (y.hasRank _) (q := y.rank_pos.le)) (by linarith) p c

end RankTwoForms.Heights.ExactFrameFilter
