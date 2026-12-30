import Gln.Reciprocity.FontaineMazur.FineMarks.Descent.LevelLowering

noncomputable section

open Set Function CatZeroCone EuclideanCone FontaineMazurTheory.Traces
open scoped NNReal

namespace FontaineMazurTheory.Fine.Descent

variable {P : Points} {Θ H A S S' : Type} [AddCommGroup Θ] [Finite Θ] [AddCommGroup H] [Finite H] [Finite A]
  [Nonempty A] [Finite S] [Nonempty S] [Finite S'] [Nonempty S'] {β : P.Pairing} [β.IsLocal]
  {Y Y' X X' : Box P Θ} {θ : Θ →+ Θ} {ι : H →+ Θ} {Z : Set Θ} {Λ : ℝ≥0} {ε η : ℝ}

theorem disagreement_prod_le_of_short {ξ ξ' : A → Θ × Θ} (margin : Margin Λ ε) (nonneg : 0 ≤ η) (le : η ≤ ε ^ 108)
    (card : Real.log (Nat.card A) ≤ Λ ^ 2) (b' : (Y.prod Y').BlindTopDigitInvariant β Λ η ξ') (b : (Y.prod Y').BlindTopDigitInvariant β Λ η ξ)
    (shears : Y.Shears Y' θ η) (short : Y.Short β Z η) (snd : ∀ a, (ξ' a).2 = (ξ a).2)
    (fst : ∀ a, (ξ' a).1 + θ (ξ a).2 - (ξ a).1 ∈ Z) : β.dis ((Y.prod Y').pt ξ') ((Y.prod Y').pt ξ) ≤ ε := by
  obtain ⟨c, mem, hc⟩ : ∃ c : A → Θ, (∀ a, c a ∈ Z) ∧ ∀ a, (ξ' a).1 = (ξ a).1 + c a - θ (ξ a).2 :=
    ⟨_, fst, fun a => by abel⟩
  let α : Θ × Θ → Θ × Θ := fun u => (u.1 - θ u.2, u.2)
  have inv : Invariant univ α :=
    invariant_id.congr ⟨α, fun u => (u.1 + θ u.2, u.2), fun u => by simp [α], fun u => by simp [α]⟩ fun _ => rfl
  have h1 := b'.disagreement_sq_le_displace b (margin.pow 3) (le.trans_eq (by ring)) card (b.rounds inv nonneg)
    (b.rounds invariant_id nonneg)
  let ζ : A → Θ × Θ := fun a => ξ a + (c a, 0)
  have h2 : dist ((Y.prod Y').pt (displace ξ' α)) ((Y.prod Y').pt (displace ζ id)) ≤ η := by
    let e : A × (Θ × Θ) ≃ (Θ × Θ) × A :=
      ⟨fun x => (ζ x.1 + x.2, x.1), fun x => (x.2, x.1 - ζ x.2), fun x => by simp, fun x => by simp⟩
    have := Box.disagreement_eq_of_joint_law (Y.prod Y') (Y.prod Y') P.innerPairing (η := displace ξ' α) (η' := displace ζ id)
      (ξ := α) (ξ' := Prod.map id id) e (fun x => by
        change _ = α (ζ x.1 + x.2)
        ext <;> simp [α, ζ, hc, snd]; abel) fun _ => rfl
    rw [Points.innerPairing_dis_eq_dist, Points.innerPairing_dis_eq_dist, Box.prod_pt] at this
    exact this.trans_le shears
  have h3 : β.dis ((Y.prod Y').pt (displace ζ id)) ((Y.prod Y').pt (displace ξ id)) ≤ η := by
    let e : A × (Θ × Θ) ≃ (Θ × A) × Θ := ⟨fun x => (((ξ x.1).1 + x.2.1, x.1), (ξ x.1).2 + x.2.2),
      fun x => (x.1.2, x.1.1 - (ξ x.1.2).1, x.2 - (ξ x.1.2).2), fun x => by simp, fun x => by simp⟩
    rw [← β.dis_relabel_relabel e, Y.relabel_prod Y' (η := displace ξ id) (fun x => id x.1) id e fun _ => rfl,
      Y.relabel_prod Y' (η := displace ζ id) (displace id c) id e fun x =>
        Prod.ext (add_right_comm _ _ _) (congrArg (· + x.2.2) (add_zero _)), β.dis_sum_sum_left, Y.pt_fst]
    exact short c mem
  have le := le.trans (margin.pow_le 108 3)
  have h4 := disagreement_sq_le_of_dist_le β (b'.displaced α).norm_le (b.top.norm_le (invariant_id.right ζ))
    (b.displaced id).norm_le (h2.trans le)
  have h5 := pow_le_pow_left₀ (β.inducedDist_nonneg _ _) (h3.trans le) 2
  refine le_of_sq_le_sq ?_ margin.pos.le
  linarith [margin.mul_pow_le 1 3 2, margin.mul_pow_le 0 3 2, margin.pow_le 6 3, sq_nonneg ε]

def both (ι : H →+ Θ) (θ : Θ →+ Θ) (d : S → Θ) (d' : S' → Θ) (x : (H × S') × (H × S)) : Θ × Θ :=
  (ι x.2.1 + θ (d x.2.2), ι x.1.1 + d' x.1.2 + d x.2.2)

theorem both_degenerates (margin : Margin (Λ + Λ) ε) (nonneg : 0 ≤ η) (le : η + η ≤ ε ^ 84)
    (card : Real.log (Nat.card ((H × S') × (H × S))) ≤ (Λ + Λ : ℝ≥0) ^ 2) (b : Y.BlindTopDigitInvariant β Λ η ι)
    (b' : Y'.BlindTopDigitInvariant β Λ η ι) (θ : Θ →+ Θ) (d : S → Θ) (d' : S' → Θ) :
    (Y.prod Y').BlindTopDigitInvariant β (Λ + Λ) (η + η) (both ι θ d d') ∧
    Over (Λ + Λ) (ε ^ 9) ((Y.prod Y').pt (both ι θ d d')) (Y'.pt (displace ι d')) (Y.pt (displace ι (θ ∘ d))) ∧
    β.pair (P.sum (P.neg _) 0) ((Y.prod Y').pt (both ι θ d d')) + P.mass (Y'.pt (displace ι d')) ≤ ε ^ 9 := by
  let ξ : H × H → Θ × Θ := fun x => (ι x.2, ι x.1)
  let D : S' × S → Θ × Θ := fun z => (θ (d z.2), d' z.1 + d z.2)
  let e := Equiv.prodProdProdComm H S' H S
  have eq (x) : both ι θ d d' x = displace ξ D (e x) := Prod.ext rfl (add_assoc _ _ _)
  have base : (Y.prod Y').BlindTopDigitInvariant β (Λ + Λ) (η + η) ξ := (b.prod b').congr (.prodComm H H) fun _ => rfl
  refine ⟨(base.displaced D).congr e eq, ?_, ?_⟩
  · have := (over_sum 0 (Y.pt (displace ι (θ ∘ d)))).coneAdd ((b'.displaced d').isOver fun x : H × S => d x.2)
    rw [zero_coneAdd, coneAdd_zero, ← Y.pt_snd] at this
    exact this.mono (by simp) (by linarith [margin.pow_le 84 9])
  have sees := base.sees_seed_le (margin.pow 21) (le.trans_eq (by ring)) (by rwa [← Nat.card_congr e]) D
  simp only [log_card_prod] at card
  have := Real.log_natCast_nonneg (Nat.card S)
  have := Real.log_natCast_nonneg (Nat.card S')
  have := Real.log_natCast_nonneg (Nat.card H)
  have h := (((base.isOver D).mono le_rfl (le.trans (margin.pow_le 84 21))).follows_of_le (β := β) (margin.pow 21)
    (by rw [log_card_prod]; linarith) sees (pow_pos margin.pos 10).le
    ((margin.mul_pow_le 2 21 20).trans_eq (by ring))).pair_sum_le (P.sum (P.neg H) 0) (P.sum (P.neg S') 0)
  have split : (Y.prod Y').pt ξ = P.sum (Y'.pt ι) (Y.pt ι) := (coneAdd_comm _ _).trans (Y'.prod_pt Y ι ι)
  rw [← P.relabel_prodProdProdComm, ← (Y.prod Y').relabel_eq e eq, β.pair_relabel, P.norm_relabel, split,
    P.sum_neg, P.sum_zero, P.norm_sum_zero] at h
  simp only [β.pair_sum, β.neg_pair, β.zero_pair, β.pair_zero] at h
  have small := norm_neg_le (P := P) (A := H × S') (Λ := Λ + Λ) (by rw [log_card_prod]; linarith)
  have mass := (b'.mass_le d').trans (mul_le_mul (by linarith [margin.pow_le 84 10] : η ≤ ε ^ 10)
    (add_le_add (norm_neg_le (Λ := Λ + Λ) (by linarith)) margin.one_le) (add_nonneg (norm_nonneg _) zero_le_one)
    (pow_pos margin.pos 10).le)
  linarith [mul_le_mul_of_nonneg_left small (pow_pos margin.pos 10).le, margin.mul_pow_le 1 10 9, pow_pos margin.pos 9]

theorem peel (margin : Margin (Λ + Λ) ε) (nonneg : 0 ≤ η) (le : η + η ≤ ε ^ 108)
    (card : Real.log (Nat.card ((H × S') × (H × S))) ≤ (Λ + Λ : ℝ≥0) ^ 2) (stable : MapsTo θ (range ι) (range ι))
    (y : Y.BlindTopDigitInvariant β Λ η ι) (y' : Y'.BlindTopDigitInvariant β Λ η ι) (x : X.BlindTopDigitInvariant β Λ η ι) (x' : X'.BlindTopDigitInvariant β Λ η ι)
    (shears : Y.Shears Y' θ η) (shears' : X.Shears X' θ η) (short : Y.Short P.innerPairing Z η)
    (short' : X.Short β Z η) (d : S → Θ) {d' : S' → Θ} (mem : ∀ z, θ (d' z) ∈ Z) :
    β.dis (Y'.pt (displace ι d')) (X'.pt (displace ι d')) ^ 2 +
        β.dis (Y.pt (displace ι (θ ∘ d))) (X.pt (displace ι (θ ∘ d))) ^ 2 ≤
      β.dis (Y.pt ι) (X.pt ι) ^ 2 +
        β.dis (Y'.pt (displace ι (displace d' d))) (X'.pt (displace ι (displace d' d))) ^ 2 + 17 * Λ * ε + ε := by
  choose k hk using fun f => stable (mem_range_self f)
  let e : (H × S') × (H × S) ≃ H × (H × (S' × S)) := ⟨fun x => (x.2.1 - k x.1.1, x.1.1, x.1.2, x.2.2),
    fun x => ((x.2.1, x.2.2.1), x.1 + k x.2.1, x.2.2.2), fun x => by simp, fun x => by simp⟩
  let ξ : (H × S') × (H × S) → Θ × Θ := fun x => (ι (x.2.1 - k x.1.1), ι x.1.1 + (d' x.1.2 + d x.2.2))
  have yξ := (y.prod (y'.displaced (displace d' d))).congr (η := ξ) e fun _ => rfl
  have xξ := (x.prod (x'.displaced (displace d' d))).congr (η := ξ) e fun _ => rfl
  have h0 := congrArg (· ^ 2) (β.dis_relabel_relabel e ((Y.prod Y').pt ξ) ((X.prod X').pt ξ))
  simp only [Box.relabel_prod _ _ (η := ξ) ι (displace ι (displace d' d)) e fun _ => rfl, β.dis_sum_sum_sq] at h0
  have le' := le.trans (margin.pow_le 108 84)
  obtain ⟨yb, yo, ye⟩ := both_degenerates margin nonneg le' card y y' θ d d'
  obtain ⟨xb, xo, xe⟩ := both_degenerates margin nonneg le' card x x' θ d d'
  have h1 := yo.sum_disagreement_sq_le xo margin (by
    rw [log_card_prod] at card; linarith [Real.log_natCast_nonneg (Nat.card (H × S))]) yb.norm_le xb.norm_le ye xe
  have snd (a) : (ξ a).2 = (both ι θ d d' a).2 := (add_assoc _ _ _).symm
  have fst (a) : (ξ a).1 + θ (both ι θ d d' a).2 - (both ι θ d d' a).1 ∈ Z := by
    convert mem a.1.2 using 1
    simp only [ξ, both, map_add, map_sub, hk]; abel
  have two : η ≤ η + η := by linarith
  have h2 := disagreement_prod_le_of_short margin (nonneg.trans two) le card yξ.inner yb.inner (le_trans shears two)
    (fun c hc => (short c hc).trans two) snd fst
  have h3 := disagreement_prod_le_of_short margin (nonneg.trans two) le card xξ xb (le_trans shears' two)
    (fun c hc => (short' c hc).trans two) snd fst
  rw [Points.innerPairing_dis_eq_dist, dist_comm] at h2
  have h4 := disagreement_sq_le_of_dist_le β yb.norm_le yξ.norm_le xb.norm_le h2
  have h5 := (abs_le.1 (abs_disagreement_sq_sub_le β xξ.norm_le xb.norm_le yξ.norm_le h3)).1
  push_cast at h4 h5
  linarith [mul_nonneg Λ.coe_nonneg margin.pos.le]

end FontaineMazurTheory.Fine.Descent
