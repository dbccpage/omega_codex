import Gln.GaussianModel.SteinbergRankThree.Picard.Minors.Diagonal.Germs
import Gln.GaussianModel.SteinbergRankThree.Picard.Nets.Relations.LineDifferences

noncomputable section

namespace SteinbergRankThree.Picard.Minors

open Half Lam Vertex Function Filter Relations
open Bundles (rpow_logb ell_rpow_strictMono)
open scoped NNReal

variable [Datum] {ι : Type} [Fintype ι] {R : ℕ} {ρ τ κ ρ' τ' : (ι → Hs) → ℝ≥0} {f : (ι → Hs) → ℝ}

def Dom (R : ℕ) (ρ τ : (ι → Hs) → ℝ≥0) : Prop := ∃ C, ∀ z ∈ region _ R, ρ z ≤ C * τ z

namespace Dom

theorem of_le (l : ∀ z, ρ z ≤ τ z) : Dom R ρ τ := ⟨1, by simp [l]⟩

theorem trans : Dom R ρ τ → Dom R τ κ → Dom R ρ κ := fun ⟨a, h⟩ ⟨b, k⟩ => ⟨a * b, fun z m => by grw [h z m, k z m, mul_assoc]⟩

theorem mul : Dom R ρ τ → Dom R ρ' τ' → Dom R (ρ * ρ') (τ * τ') := fun ⟨a, h⟩ ⟨b, k⟩ =>
  ⟨a * b, fun z m => (mul_le_mul' (h z m) (k z m)).trans (mul_mul_mul_comm ..).le⟩

theorem sup : Dom R ρ κ → Dom R τ κ → Dom R (ρ ⊔ τ) κ := fun ⟨a, h⟩ ⟨b, k⟩ => ⟨a ⊔ b, fun z m => (sup_le_sup (h z m) (k z m)).trans (max_mul ..).ge⟩

end Dom

theorem semiOn_sup : SemiOn R ρ → SemiOn R τ → SemiOn R (ρ ⊔ τ) := fun ⟨m, p, h⟩ ⟨n, q, k⟩ =>
  ⟨m * n, by positivity, ((h.pow n).sup (k.pow m)).congr fun z _ => by simp [← pow_mul, mul_comm n, (pow_left_mono (M := ℝ≥0) (m * n)).map_max]⟩

theorem semiOn_congr (h : SemiOn R ρ) (e : ∀ z ∈ region _ R, ρ z = τ z) : SemiOn R τ := h.imp fun _ => .imp_right (·.congr fun z m => by simp [e z m])

theorem dom_one (h : SemiOn R ρ) : Dom R ρ 1 := by
  obtain ⟨n, p, h⟩ := h
  obtain ⟨C, l⟩ := (domain_region ⊥ R).exists_le h
  exact ⟨1 ⊔ C, fun z m => by simpa using (le_total (ρ z) 1).imp_right fun o => (le_self_pow₀ o p.ne').trans (l z m)⟩

theorem one_dom (h : SemiOn R ρ) (p : ∀ z, 0 < ρ z) : Dom R 1 ρ := by
  obtain ⟨n, n0, h⟩ := h
  obtain ⟨c, q, l⟩ := (domain_region ⊥ R).exists_pos h fun z _ => pow_pos (p z) n
  refine ⟨c⁻¹ ⊔ 1, fun z m => ?_⟩
  rw [max_mul, le_sup_iff, one_mul, Pi.one_apply, one_le_inv_mul₀ q]
  exact (le_total (ρ z) 1).imp_left fun o => (l z m).trans (pow_le_of_le_one zero_le o n0.ne')

def Ratio (R : ℕ) (ρ : (ι → Hs) → ℝ≥0) : Prop := ∃ κ, SemiOn R κ ∧ (∀ z, 0 < κ z) ∧ SemiOn R (ρ * κ)

namespace Ratio

theorem of_nef (h : NefOn ⊥ (region _ R) ρ) : Ratio R ρ := ⟨1, NefOn.one.semiOn, by simp, by simpa using h.semiOn⟩

theorem congr (h : Ratio R ρ) (e : ∀ z ∈ region _ R, ρ z = τ z) : Ratio R τ :=
  h.imp fun _ h => ⟨h.1, h.2.1, semiOn_congr h.2.2 fun z m => by simp [e z m]⟩

theorem mul : Ratio R ρ → Ratio R τ → Ratio R (ρ * τ) := fun ⟨_, a, p, h⟩ ⟨_, b, q, k⟩ =>
  ⟨_, a.mul b, fun z => mul_pos (p z) (q z), by rw [mul_mul_mul_comm]; exact h.mul k⟩

theorem sup : Ratio R ρ → Ratio R τ → Ratio R (ρ ⊔ τ) := fun ⟨_, a, p, h⟩ ⟨_, b, q, k⟩ =>
  ⟨_, a.mul b, fun z => mul_pos (p z) (q z), semiOn_congr (semiOn_sup (h.mul b) (k.mul a)) fun z _ => by simp [max_mul]; congr 1 <;> ring⟩

theorem inv (h : Ratio R ρ) (p : ∀ z, 0 < ρ z) : Ratio R ρ⁻¹ :=
  let ⟨_, a, q, h⟩ := h; ⟨_, h, fun z => mul_pos (p z) (q z), semiOn_congr a fun z _ => by simp [(p z).ne']⟩

theorem rpow (h : Ratio R ρ) {c : ℚ} (n : 0 ≤ c) : Ratio R fun z => ρ z ^ (c : ℝ) := by
  lift c to ℚ≥0 using n
  have key {τ : (ι → Hs) → ℝ≥0} : SemiOn R τ → SemiOn R fun z => τ z ^ ((c : ℚ) : ℝ) := fun ⟨m, p, h⟩ =>
    ⟨c.den * m, by positivity, (h.pow c.num).congr fun z _ => by
      simp only [Pi.pow_apply, ← NNReal.rpow_natCast, ← NNReal.rpow_mul]; congr 1
      rw [Rat.cast_nnratCast, NNRat.cast_def]; push_cast; field_simp⟩
  obtain ⟨_, a, p, h⟩ := h
  exact ⟨_, key a, fun z => NNReal.rpow_pos (p z), semiOn_congr (key h) fun _ _ => NNReal.mul_rpow⟩

theorem dom (h : Ratio R ρ) : Dom R ρ 1 := by
  obtain ⟨_, a, p, h⟩ := h
  simpa using ((Dom.of_le fun z => le_refl (ρ z)).mul (one_dom a p)).trans (dom_one h)

end Ratio

theorem Trop.ratio (h : Trop f) (R) : Ratio R fun z => (ℓ : ℝ≥0) ^ f z := by
  obtain ⟨F, p, e⟩ := h R
  refine .congr (ρ := fun z => (ℓ : ℝ≥0) ^ F (pos ∘ z)) ?_ fun z m => by rw [e z m]
  have L (n : ℤ) := Ratio.of_nef (ι := ι) (Nef.ell n R)
  clear e
  induction p with
  | one => simpa using L 1
  | coord i u =>
    obtain ⟨S, h, e⟩ := exists_spread_eq u R
    have n : NefOn ⊥ (region Hs R) (spread u.pt) := ⟨S, fun θ m => (h θ m).choose_spec.isFn, e⟩
    refine ((L 0).sup ((L 1).mul ((Ratio.of_nef (n.comp (isFn_apply i) fun z m => mem_region_pi.1 m i)).inv fun _ => spread_pos ..))).congr fun z _ => ?_
    simp [hat, ell_rpow_strictMono.monotone.map_max, NNReal.rpow_sub ell_pos.ne', rpow_logb (spread_pos ..), div_eq_mul_inv]
  | smul c _ ih =>
    obtain n | n := le_total 0 c
    · exact (ih.rpow n).congr fun z _ => by rw [← NNReal.rpow_mul, mul_comm]
    · exact ((ih.inv fun _ => NNReal.rpow_pos ell_pos).rpow (neg_nonneg.2 n)).congr fun z _ => by
        rw [Pi.inv_apply, ← NNReal.rpow_neg, ← NNReal.rpow_mul, mul_comm, Rat.cast_neg, neg_mul_neg]
  | add _ _ a b => exact (a.mul b).congr fun z _ => (NNReal.rpow_add ell_pos.ne' ..).symm
  | sup _ _ a b => exact (a.sup b).congr fun z _ => ell_rpow_strictMono.monotone.map_max.symm

theorem Under.positive {μ ν : Lines ι} (h : Under μ ν) (p : Positive μ) : Positive ν := fun g z =>
  let ⟨_, _, a, _, h⟩ := h; pos_of_mul_pos_left (pos_of_below h (p.add a g z)) zero_le

namespace Germ

variable {o : Germ ι} {E : Lines ι}

theorem Has.div {c d} : o.Has E (ρ * τ) c → o.Has 0 τ d → o.Has E ρ (c - d) := fun ⟨_, _, p, q, a, b, x, h⟩ ⟨_, _, p', q', _, _, y, k⟩ =>
  ⟨_, _, p.add (q' rfl), fun e => (q e).add p', by simpa using a.add (.of_positive p' .zero), by simpa using b.add (.of_positive .zero p'),
    by simp [x, y]; ring, by filter_upwards [h, k] with g h k z m; simp [h z m, k z m]; ring⟩

theorem exists_has (h : ∀ R, ∀ᶠ g in o.𝒰, ∃ ρ, Set.EqOn ρ τ o.v.star ∧ Ratio R ρ ∧ Dom R ρ (E.1.ω g) ∧ Dom R (E.1.ω g) ρ) : ∃ c, o.Has E τ c := by
  obtain ⟨R₀, r⟩ := o.v.exists_region
  obtain ⟨R, ex⟩ := (exists_of_comparable (ι := ι) R₀).exists
  obtain ⟨Z, -, m, al, s⟩ := o.exists_piece ((Bundles.fine_alone (P := ι → Hs) (Γ := ι → Γ) (H := ι → G) R).and (E.1.step R).fine)
  obtain ⟨g₀, m₀, ρ, e, ⟨κ, a, p, b⟩, u, l⟩ := (Eventually.and m (h R)).exists
  have key {E : Lines ι} {ρ τ} (n : SemiOn R ρ) (e : ∀ g ∈ Z.Z, ∀ z ∈ region _ R, E.1.ω g z = τ z) : Dom R ρ τ → Dom R τ ρ → ∃ c, o.Has E ρ c := by
    rintro ⟨A, u⟩ ⟨B, l⟩
    obtain ⟨μ, a, ν, b, k, p, e⟩ := ex E E.2 (C := A ⊔ B) ⟨Z.measurable, Z.bounded, al⟩ n fun g i z j => by
      rw [e g i z j]; exact ⟨by grw [← le_sup_left, u z j], by grw [← le_sup_right, l z j]⟩
    have u : Under E ⟨μ, a⟩ := ⟨⟨ν, b⟩, 0, p, .zero, by simpa using k.2⟩
    exact ⟨_, ⟨μ, a⟩, ⟨ν, b⟩, p, fun e => u.positive (e ▸ .zero), ⟨0, ⟨ν, b⟩, .zero, p, by simpa using k.1⟩, u, rfl,
      Eventually.mono m fun g i z j => e g i z (r j)⟩
  obtain ⟨c, x⟩ := key (E := E) (τ := E.1.ω g₀) b (fun g i z j => congrFun (s g i g₀ m₀) ⟨z, j⟩) (by simpa using u.mul (dom_one a))
    (by simpa using l.mul (one_dom a p))
  obtain ⟨d, y⟩ := key (E := 0) a (fun _ _ _ _ => rfl) (dom_one a) (one_dom a p)
  exact ⟨_, (x.div y).congr e⟩

end Germ

end SteinbergRankThree.Picard.Minors
