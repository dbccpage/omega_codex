import Gln.GaussianModel.RankTwo.Lift.FixedFrame.GeneralEquations

set_option maxHeartbeats 1000000
noncomputable section
namespace RankTwoForms.Lift.Fixed
open GaussianFoundations hiding Apart
open GaussianFoundations.Galois Maass ValuedField Heights Space

section
variable {K : Lin} [Tensor K] [ValuedField K] {P : Type} {v : Weight P} {F O C Q : Space K P} {R R' R₀ W : K.Sub Unit} {X : K.Mod Unit}
  {θ θ₀ τ μ μ' κ ρ Λ : ℝ}

variable [v.IsMean]

theorem le_hallLen (b : F.toSample₂.BalancedAt v θ (τ ^ 2) μ) (t : (F * C).Tight v R' θ (τ ^ 2) μ') (k : (O * C).toSample₂.BalancedAt v θ (2 * τ ^ 2) (ρ * μ'))
    (r : (F * O).IsRel v R (τ ^ 2) κ) (l : R ≤ (F * O).source) (f : F.Valid) (o : O.Valid) (c : C.Valid) (d : Disjoint F.sites O.sites)
    (d' : Disjoint (F.sites ∪ O.sites) C.sites) (p : 0 < θ ∧ 0 < τ ∧ τ ≤ 1 / 9 ∧ 0 < μ ∧ 0 < μ' ∧ 0 < ρ) :
    (1 - τ) * ρ * O.rank ≤ rk O.source ∧
      (1 - τ) * ρ * O.rank * (μ * F.rank * (θ - 8 * τ * θ)) ≤ hallLen O.sites O.lat ((1 - τ) * ρ * O.rank) F.lat (sub R ⊔ ball θ) := by
  obtain ⟨p, _, _, _, _, _⟩ := p
  have _ := f.rank_pos
  have _ := o.rank_pos
  have _ : 0 < 1 - τ := by linarith
  have y := isPencil (J := (F * O).zero θ R) f o d ⟨θ, le_sup_right⟩
  have a {Y} (h : IsHallMin O.sites O.lat ((1 - τ) * ρ * O.rank) F.lat ((F * O).zero θ R) Y) : F.part v θ Y ≤ 7 * τ * θ := by
    have := Sparse.share_le f o c d d' (fun _ => ⟨p.le, le_rfl⟩) ((F * O).zero_le θ R) (r.lies θ) (t.1.sparse t.2) k h
    exact le_of_mul_le_mul_left (by linarith [r.share_zero (m := fun _ => θ) fun _ => le_rfl]) ‹0 < τ›
  constructor
  · by_contra! h
    have := a (Y := F.lat) ⟨y, by positivity, le_rfl, by within, fun h _ => h, le_antisymm (y.le_hallLen fun Y i _ _ => by
      grw [len_self, y.len_eq i, ← h, len_mono_right _ le_sup_left (Within.smul (by within) ‹_›), len_smul_right O.lat F.lat Y]
      simp) (y.hallLen_le _ le_rfl)⟩
    rw [part, f.share_self v fun _ => p.le, Weight.const, Weight.IsMean.mass_eq] at this
    nlinarith
  obtain ⟨Y, h⟩ := y.exists_isHallMin ((1 - τ) * ρ * O.rank)
  have i {Y} (i : Y ≤ F.lat) (_ : Lies O.sitesᶜ Y) : O.lat • Y ≤ (F * O).lat := by rw [← mul_eq_smul, mul_comm, mul_lat]; exact inf_le_lat i O
  refine IsPencil.le_hallLen { countable := o.1, within := by within [i le_rfl (by sites)] } fun Z z _ s => ?_
  grw [← len_zero_eq (i z s) l p.le, ← y.hallLen_le ((1 - τ) * ρ * O.rank) z, ← h.eq, ← f.le_len (m := fun _ => θ) b (fun _ => ⟨p.le, le_rfl⟩) h.le h.within]
  refine le_add_of_le_of_nonneg ?_ (len_nonneg _ _)
  gcongr _ * (_ * ?_)
  rw [Weight.const, Weight.IsMean.mass_eq]
  nlinarith [a h, mul_pos p ‹0 < τ›]

def Faithful (F O : Space K P) (v : Weight P) (R W : K.Sub Unit) (θ Λ e : ℝ) : Prop :=
  ∀ X ≤ lat (F.source ⊓ W), len X (sub R ⊔ ball θ) / (F * O).rank ≤ (F * O).bulk v θ Λ X + e

theorem faithful (r : F.IsRel v R₀ (τ ^ 2) μ) (t : (F * O).Tight v R θ₀ (τ ^ 2) μ') (l : R ≤ (F * O).source) (o : O.Valid) (q : Q.IsConst)
    (w : W ≤ O.source) (d : Disjoint F.sites O.sites ∧ Disjoint (F * O).sites Q.sites ∧ On (F * Q).sitesᶜ W) (e : rk W = ρ * O.rank)
    (h : ρ * O.rank * (μ * F.rank * (θ₀ - 9 * τ * θ₀)) ≤ len (lat (F.source ⊓ W)) (sub R ⊔ ball θ₀))
    (p : θ₀ ≤ θ ∧ 0 < τ ∧ τ ≤ 1 / 9 ∧ 0 ≤ ρ * μ ∧ ρ * μ ≤ μ' ∧ μ' ≤ Λ) : Faithful F (O * Q) v R₀ (W ⊓ Q.source) θ Λ (10 * τ * θ * Λ) := by
  obtain ⟨⟨p, _, _, _, _, _⟩, ⟨_, _, _⟩, n, -, _⟩ := And.intro p (And.intro d t.pos)
  have _ := n.trans_le p
  have _ : 0 ≤ Λ := by linarith
  have f := r.valid
  have ⟨_, _, _⟩ := And.intro f.rank_pos (And.intro o.rank_pos q.1.rank_pos)
  have i : lat (F.source ⊓ W) ≤ (F * O).lat := ValuedField.lat_mono (inf_le_inf_left _ w)
  have s (A B : K.Sub Unit) : lat (A ⊓ B) = lat A ⊓ sub B := by simp [ValuedField.lat, inf_right_comm]
  have h₁ := t.len_le_bulk p i ‹_›
  replace h : ρ * μ * (θ - 9 * τ * θ) ≤ len (lat (F.source ⊓ W)) (sub R ⊔ ball θ) / (F * O).rank := by
    have k := v.shareAt_mono p le_rfl (by simp : lat (F.source ⊓ W) ≤ ball 0) fun _ => R
    simp only [Weight.shareAt, vanish_def, Weight.lenShare_const, Weight.IsMean.mass_eq, one_mul, twist_ball, add_zero, sup_comm _ (sub R)] at k
    grw [← h, le_div_iff₀ ‹_›] at k
    grw [← k, mul_rank]
    exact le_of_eq (by field_simp)
  grw [len_zero_eq i l (by positivity), ← h, ← t.valid.bulk_inf q v θ Λ i, ← s, inf_assoc] at h₁
  replace i : lat (F.source ⊓ (W ⊓ Q.source)) ≤ (F * O * Q).lat := by rw [← inf_assoc, s]; exact inf_le_lat i Q
  have m : (F * O * Q).Valid := by valid
  have z : F.zero θ R₀ ⊓ sub (W ⊓ Q.source) ≤ lat (F.source ⊓ (W ⊓ Q.source)) := by rw [s]; exact inf_le_inf_right _ (F.zero_le ..)
  have _ := r.lies θ
  have h₂ : (F * O * Q).part v θ (F.zero θ R₀ ⊓ sub (W ⊓ Q.source)) ≤ θ * τ ^ 2 := by
    grw [← r.share_zero (m := fun _ => θ) fun _ => le_rfl, ← part, ← part_inf F (O * Q) v θ (F.zero_le ..), ← mul_assoc]
    exact m.share_mono v (by grw [mul_source, w]) (fun _ => le_rfl) (.of_le (mul_assoc F O Q ▸ inf_le_lat (F.zero_le ..) _))
  have h₃ : len (lat (F.source ⊓ (W ⊓ Q.source))) (F.zero θ R₀ ⊓ sub (W ⊓ Q.source)) / (F * O * Q).rank ≤ ρ * μ * (θ + τ ^ 2 * θ) := by
    grw [s, len_inf_of_le inf_le_right, len_inf_sub F.lat (F.zero θ R₀) _, r.len_zero θ, rk_times W _, e, q.rk_source, mul_rank, mul_rank]
    exact le_of_eq (by field_simp)
  have u : lat (F.source ⊓ (W ⊓ Q.source)) ≲ F.zero θ R₀ ⊓ sub (W ⊓ Q.source) := by rw [s]; within
  have y : F.zero θ R₀ ⊓ sub (W ⊓ Q.source) ≤ sub R₀ ⊔ ball θ := inf_le_of_left_le (sup_le_sup inf_le_right (by simp [twist_lat]))
  rw [Faithful, ← mul_assoc F]
  generalize F.zero θ R₀ ⊓ sub (W ⊓ Q.source) = Z, lat (F.source ⊓ (W ⊓ Q.source)) = L, F * O * Q = N at *
  refine fun X x => sub_le_iff_le_add.1 (m.le_bulk fun J j _ => ?_)
  have _ := m.rank_pos
  have k := sup_le (j.trans x) z
  grw [m.bulk_le v θ Λ i (k.trans i), part, m.share_sup_le v (fun _ => θ) J Z, ← part, ← part, h₂] at h₁
  grw [len_mono_right X y, len_triangle X J Z, add_div]
  rw [len_eq_of_le_left (j.trans x) Z, add_div] at h₃
  have a : τ ^ 2 * θ * Λ ≤ τ / 9 * θ * Λ := by gcongr; nlinarith
  have b : ρ * μ ≤ Λ := by linarith
  linarith [mul_le_mul_of_nonneg_left b (by positivity : 0 ≤ (9 * τ + τ ^ 2) * θ), mul_le_mul_of_nonneg_left ‹μ' ≤ Λ› (by positivity : 0 ≤ τ ^ 2 * θ),
    show 0 ≤ τ * θ * Λ by positivity]

end

variable {Ω E : Lin} [Tensor Ω] [Complete Ω] [Tensor E] [Complete E] [IsRich E] {S : GenericSurface Ω} {j : SitedFieldEmbedding S.const.lin E} {𝓛 : Legs S j}

theorem exists_spectator {α : Type} [Finite α] {O : Form 𝓛} (o : O.Valid) (R : α → E.Sub Unit) {U : Set Site} {r ε : ℝ} (c : U.Countable) (lo : 0 ≤ r)
    (hi : r ≤ rk O.N) (e : 0 < ε) : ∃ (W : _) (Q : Set Site), Q.Countable ∧ Disjoint (O.sites ∪ U) Q ∧ 𝓛.neutral W ∧ On (O.sites ∪ Q) W ∧ W ≤ O.N ∧ rk W = r ∧
      ∀ u k N θ, On (O.sites ∪ Q)ᶜ N → 0 ≤ θ → hallLen O.sites (O.space u).lat r (lat N) (sub (𝓛.emb u (R k)) ⊔ ball θ) ≤
        len (lat (N ⊓ 𝓛.emb u W)) (sub (𝓛.emb u (R k)) ⊔ ball θ) + ε * θ := by
  obtain ⟨W, Q, q, d, n, _, i, rfl, h⟩ := exists_hall_uniform (K := 𝓛.K) 𝓛.neutral_isRich (fun _ _ _ _ => 𝓛.const_compatibility _) o.neutral o.source_on o.countable c lo hi e
    (ι := fun _ => Unit) (μ := fun _ => Unit ⊕ Unit) fun k => adder ⊥ (R k)
  refine ⟨W, Q, q, d, n, ‹_›, i, rfl, fun u k N θ _ p => ?_⟩
  rw [inf_comm, ← lat_mul_lat]
  refine h _ k (lat N) ((ball 0).prod (ball θ)) _ θ (isNeutral u) (by sites) (by sites) (by simp [relImage_adder]) p ?_
  rw [← mul_eq_smul, lat_mul_lat]
  simp [twist_lat, le_sup_of_le_right]

end RankTwoForms.Lift.Fixed
