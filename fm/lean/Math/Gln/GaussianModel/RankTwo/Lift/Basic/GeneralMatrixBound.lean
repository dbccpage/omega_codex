import Gln.GaussianModel.RankTwo.Lift.Basic.PetridisRuzsa
import Gln.GaussianModel.RankTwo.Lift.Basic.MatrixSolutions
import Gln.GaussianModel.RankTwo.Lift.TwistedBlockConstruction

noncomputable section

namespace RankTwoForms.Lift

open GaussianFoundations GaussianFoundations.Galois Maass Lin.Sub ValuedField

variable {K : Lin} [Tensor K] [ValuedField K] {P : Type} {𝒦 : Kit K P} {N V Q : Amb K P} {X Z B Γ : K.Mod Unit} {S T : Set Site} {i : Bool} {A w θ ρ : ℝ}

theorem Kit.dim_hall {c e Y} (𝒦 : Kit K P) (G : IsGeneral (𝒦.admissibleTestSubmodules V (S ∪ T)) S T Y Γ) (N : Amb K P) (θ X) (r : c * V.rank ≤ rk (span Γ))
    (h : ∀ Z ≤ X, Lies (S ∪ T)ᶜ Z → c * 𝒦.dim N θ Z ≤ 𝒦.dim (N * V) θ (Z * Y) + e) (k : 0 ≤ c := by degs) (n : 𝒦.Frame N := by amb)
    (v : V.Valid := by amb) (f : 𝒦.Frame (N * V) := by amb) (g : V.gen ≤ N.gen := by degs) (t : θ ∈ Set.Icc 0 𝒦.H := by degs)
    (s : V.sites ⊆ S := by sites) (d : Disjoint N.sites (S ∪ T) := by sites) (x : X ≤ N.source := by amb) (l : Y ≤ V.source := by amb)
    (o : Lies (S ∪ T)ᶜ X := by sites) (y : Lies S Y := by sites) : c * 𝒦.dim N θ X ≤ 𝒦.dim (N * V) θ (X * Γ) + e + 𝒦.η :=
  (n.price_lengthLeMulShare_of_mem_Icc θ).hall (f.price_lengthLeMulShare_of_mem_Icc θ) G X ⟨N, θ, n.late, d, f, x, rfl, .inl ⟨t, rfl⟩⟩ r h

namespace Kit.Data

theorem Solves.share_le (s : 𝒦.Solves N V Q θ X Z B) (n : (N * V).Valid := by amb) (z : Z ≤ (N * V).source := by amb) :
    (N * V).share 𝒦.w θ B ≤ (N * V).share 𝒦.w θ Z + 𝒦.η := by
  obtain ⟨R, r, e, l⟩ := s.sound
  linarith [(N * V).share_le_of_le_sup 𝒦.w θ l]

theorem Solves.le_dim (s : 𝒦.Solves N V Q θ X Z B) (m : Q.IsMatrix V ρ) (n : 𝒦.Frame N := by amb) (f : 𝒦.Frame (N * V) := by amb)
    (g : V.gen ≤ N.gen := by degs) (t : θ ∈ Set.Icc 0 𝒦.H := by degs) (d : Disjoint N.sites Q.sites := by sites) (x : X ≤ N.source := by amb)
    (o : Lies Q.sitesᶜ X := by sites) : 𝒦.dim N θ X ≤ 𝒦.dim (N * Q) θ B + 𝒦.dim (N * V) θ (X * V.source) / ρ + 2 * (𝒦.H ^ 2 * 𝒦.η) := by
  have := m.const; have := m.valid; have := m.subset; have := m.le; have := s.le
  have : X * Q.source ≤ (N * Q).source := by amb
  have a : 𝒦.length (N * Q) (X * Q.source ⊓ 𝒦.zero (N * V) θ) (B ⊔ 𝒦.zero (N * Q) θ) ≤ 𝒦.η := by
    grw [← s.complete]; gcongr; exacts [le_sup_right, t.2]
  linarith [𝒦.le_solutions m N θ X, 𝒦.dim_le_add (N * Q) θ (X * Q.source ⊓ 𝒦.zero (N * V) θ) B, 𝒦.η_le 2,
    div_le_div_of_nonneg_right (𝒦.dim_le_dim (N * V) θ (show X * Q.source ≤ X * V.source by gcongr)) m.pos.le]

namespace Cut

variable (G : 𝒦.Cut i A w)

theorem rod : 𝒦.Rod i A G.V := ⟨G.plain, G.gen, G.deg, G.deg'⟩

theorem size_le : G.V.size ≤ A + 9 := by rw [Amb.size, G.rod.tot]; gcongr; exact mod_cast G.count

theorem isMatrix (h : w ∈ Set.Icc 1 A := by degs) (s : A + 14 ≤ 𝒦.H := by degs) (e : 2 * (𝒦.H ^ 2 * 𝒦.η) ≤ 1 := by degs) : G.Q.IsMatrix G.V (A / w) := by
  have v := G.rod; have := G.size_le; have := v.valid.rank_pos
  refine G.sample.toIsGeneral.isMatrix (G.sample.rank.trans (min_eq_left (le_trans ?_ (𝒦.le_rk G.V)))) (div_pos (by degs) (by degs))
  gcongr
  linarith [v.tot, v.valid.vol_nonneg, div_le_self (a := A) (by degs) h.1]

theorem solutions_le (N : Amb K P) (θ X Z) (a : ℝ) (z : Z ≤ X * G.Γ) (k : N.deg i ≤ a ∧ w ≤ a := by amb) (h : w ∈ Set.Icc 1 A := by degs)
    (n : 𝒦.Late N := by amb) (g : N.gen ≤ 8 := by degs) (s : N.size + A + 14 ≤ 𝒦.H / 2 := by degs) (e : 2 * (𝒦.H ^ 2 * 𝒦.η) ≤ 1 := by degs)
    (t : θ ∈ Set.Icc 0 𝒦.H := by degs) (d : Disjoint N.sites G.Q.sites := by sites) (x : X ≤ N.source := by amb) (o : Lies G.Q.sitesᶜ X := by sites) :
    𝒦.dim (N * G.Q) θ Z ≤ (1 - w / a) * 𝒦.dim N θ X + 𝒦.dim (N * G.V) θ Z + 𝒦.loss N θ + 3 * (𝒦.H ^ 2 * 𝒦.η) := by
  have v := G.rod; have := G.size_le; have := v.valid.rank_pos; have m := G.isMatrix
  have p : 0 < w := by degs
  have q : 0 < a := by degs
  have r : 0 < A := by degs
  have l : A / a ≤ A / w := by gcongr; exact k.2
  have u := 𝒦.solutions_le m N θ X Z z ((one_le_div p).2 h.2)
  have H : A ≤ 𝒦.H ^ 2 := le_trans (by degs) (le_self_pow₀ 𝒦.one_le two_ne_zero)
  have b := 𝒦.dim_hall (c := A / a) (e := A / a * 𝒦.loss N θ) G.sample.toIsGeneral N θ X (le_trans (by gcongr ?_ * _) m.rank.ge) fun Y _ _ =>
    𝒦.dim_matching v N θ Y (A / a) (by grw [k.1, div_mul_cancel₀ _ q.ne']) ⟨by positivity, l.trans ((div_le_self r.le h.1).trans H)⟩
  have : w / a * (𝒦.dim N θ X - 𝒦.loss N θ) ≤ 𝒦.dim (N * G.V) θ (X * G.Q.source) / (A / w) + 𝒦.η / (A / w) := by
    rw [← add_div, le_div_iff₀' m.pos, ← mul_assoc, div_mul_div_cancel₀ p.ne', Amb.const_source]; linarith
  linarith [mul_le_of_le_one_left (𝒦.loss_nonneg N θ) ((div_le_one q).2 k.2), 𝒦.η_le 2, div_le_self 𝒦.η_pos.le ((one_le_div p).2 h.2)]

theorem dim_le_of_generalMatrix {F : Amb K P} {f} (r : 𝒦.Rod i f F) (N : Amb K P) (θ X) (k : N.deg i ≤ w := by degs) (h : w ∈ Set.Icc 1 A := by degs)
    (n : 𝒦.Late N := by amb) (g : N.gen ≤ 8 := by degs) (s : (N * F).size + A + 14 ≤ 𝒦.H / 2 := by degs) (e : 2 * (𝒦.H ^ 2 * 𝒦.η) ≤ 1 := by degs)
    (t : θ ∈ Set.Icc 0 𝒦.H := by degs) (d : Disjoint N.sites F.sites := by sites) (d' : Disjoint (N * F).sites G.Q.sites := by sites)
    (x : X ≤ (N * F * G.Q).source := by amb) : 𝒦.dim (N * F * G.Q) θ X ≤
      f * N.deg (!i) * (N * F * G.Q).share 𝒦.w θ X + 𝒦.dim (N * F * G.V) θ X + 𝒦.loss N θ + (A + 9) * (𝒦.H ^ 2 * 𝒦.η) := by
  have v := G.rod; have := G.size_le; have m := G.isMatrix; have q := m.const; have := m.le; have η := 𝒦.η_pos
  have f₁ : 𝒦.Frame (N * G.Q) := by amb
  have f₂ : 𝒦.Frame (N * G.V) := by amb
  have f₃ : 𝒦.Frame (N * G.Q * F) := by amb
  have f₄ : 𝒦.Frame (N * G.V * F) := by amb
  have p : 0 < w := by degs
  have j : (N * F * G.Q).source ≤ (N * F * G.V).source := by amb
  have e₁ := ((mul_right_comm N G.Q F ▸ f₃).price_lengthLeMulShare_of_mem_Icc θ).length_le_const ((mul_right_comm N G.V F ▸ f₄).price_lengthLeMulShare_of_mem_Icc θ) (𝒦.zero (N * F * G.Q) θ) m.rank
    ((one_le_div p).2 h.2)
  rw [𝒦.length_of_le _ le_rfl, ← dim_def] at e₁
  simp only [mul_right_comm N F] at x j e₁ ⊢
  obtain ⟨u, l, o, c, y, e₂⟩ := 𝒦.cut f₁.late r.plain (by degs) r.deg' (by sites) f₃ t x Set.countable_empty
  obtain ⟨U, _, rfl, _, c⟩ : ∃ U : Amb K P, U.IsConst ∧ U.source = u ∧ Disjoint (N * G.Q).sites U.sites ∧ U.rank = F.rank := by
    obtain ⟨S, _, a, b⟩ := Lies.exists_countable o
    exact ⟨_, Amb.isConst_const a b (l.trans r.valid.integral) (c ▸ r.valid.rank_pos), rfl, by sites, c⟩
  have e₃ := 𝒦.dim_modular (N * G.Q * F) θ X ((N * G.Q).source * U.source)
  have e₄ := 𝒦.share_le_dim (N * G.Q) F θ U.source
  obtain ⟨Z, e, z, z'⟩ : ∃ Z, (X ⊔ 𝒦.zero (N * G.Q * F) θ) ⊓ (N * G.Q).source * U.source = Z ∧ Z ≤ X ⊔ 𝒦.zero (N * G.Q * F) θ ∧
    Z ≤ (N * G.Q * U).source := ⟨_, rfl, inf_le_left, inf_le_right⟩
  rw [e] at e₃; clear e
  have e₅ := 𝒦.dim_le_const (N * G.Q) F U θ Z c
  have e₆ := G.solutions_le (N * U) θ (N * U).source Z w (z'.trans (congrArg Amb.source (mul_right_comm N G.Q U)).le)
  have e₇ := 𝒦.dim_const_le (N * G.V) F U θ Z c
  have b := (sup_le x (zero_le (𝒦 := 𝒦.toData) t.1)).trans j
  have e₈ := (𝒦.dim_le_dim _ θ z f₄.valid b).trans (𝒦.dim_sup_le _ θ _ _ f₄.valid b)
  have : 𝒦.loss (N * U) θ = 𝒦.loss N θ := by simp only [loss, ‹U.IsConst›.mul_vol, Amb.mul_tot, ‹U.IsConst›.tot, add_zero]
  simp only [mul_right_comm N U, div_self p.ne', this] at e₆
  rw [r.deg, Amb.mul_deg, q.deg, add_zero] at e₂
  rw [Amb.deficit_eq] at e₇
  linarith [mul_le_mul_of_nonneg_left y f₁.valid.vol_nonneg, mul_le_mul_of_nonneg_left y f₂.valid.vol_nonneg, mul_le_mul_of_nonneg_right f₁.vol_le η.le,
    mul_le_mul_of_nonneg_right f₂.vol_le η.le, 𝒦.η_le 2, mul_le_mul_of_nonneg_right (div_le_self (p.le.trans h.2) h.1) (η.le.trans (𝒦.η_le 2))]

theorem dim_le (N R : Amb K P) (θ X) (k : R.deg i ≤ w := by degs) (h : w ∈ Set.Icc 1 A := by degs) (n : 𝒦.Late N := by amb) (r : 𝒦.Plain R := by amb)
    (g : R.gen < N.gen ∧ N.gen ≤ 8 := by amb) (s : (N * R).size + A + 14 ≤ 𝒦.H / 2 := by degs) (e : 2 * (𝒦.H ^ 2 * 𝒦.η) ≤ 1 := by degs)
    (t : θ ∈ Set.Icc 0 𝒦.H := by degs) (d : Disjoint N.sites R.sites := by sites) (d' : Disjoint (N * R).sites G.Q.sites := by sites)
    (x : X ≤ (N * R * G.Q).source := by amb) : 𝒦.dim (N * R * G.Q) θ X ≤ N.deg i * (N * R).deg (!i) * (N * R * G.Q).share 𝒦.w θ X +
      𝒦.dim (N * R * G.V) θ X + 𝒦.loss (N * R) θ + (A + 9) * (𝒦.H ^ 2 * 𝒦.η) := by
  obtain ⟨M, F, m, f, z, _, rfl⟩ := n.exists_split i
  have v : (M * R).Valid := by amb
  have l : 𝒦.loss (M * R) θ ≤ 𝒦.loss (M * R * F) θ := by
    have := 𝒦.H_pos; have := t.1; have := v.deg_nonneg true; have := v.deg_nonneg false
    have := f.valid.deg_nonneg true; have := f.valid.deg_nonneg false
    simp only [loss, Amb.vol, Amb.tot, Amb.mul_deg (M * R)]; gcongr <;> linarith
  rw [mul_right_comm M F R] at x ⊢
  rw [Amb.mul_deg (M * R), f.deg', add_zero]
  linarith [G.dim_le_of_generalMatrix f (M * R) θ X]

end Cut

end Kit.Data

end RankTwoForms.Lift
