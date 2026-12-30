import Gln.GaussianModel.RankTwo.Lift.TwistedBlock.UnitDivisibleLattices
import Gln.GaussianModel.RankTwo.Lift.Basic.GeneralMatrixBound
import Gln.GaussianModel.RankTwo.Lift.Basic.Layers

noncomputable section

namespace RankTwoForms.Lift.Kit

open GaussianFoundations GaussianFoundations.Galois Maass Lin.Sub ValuedField

variable {K : Lin} [Tensor K] [ValuedField K] {P : Type} {𝒦 : Kit K P} {F B N L : Amb K P} {U : Set Site} {X Z R : K.Mod Unit}
  {Θ θ e m m' t σ s a ζ δ A d : ℝ} {j k : Bool} {κ : Bool → Bool}

theorem Scale.loss_le (h : 𝒦.Scale m) (N : Amb K P) (θ) (n : N.Valid := by amb) (size : N.size ≤ m ^ 6 := by degs)
    (hθ : θ ∈ Set.Icc 0 m := by degs) : 𝒦.loss N θ ≤ 1 / 2 := by
  have := h.large
  have a : 2 * θ * (N.deg true * N.deg false) * (N.tot + 1) ≤ 2 * m * (m ^ 6 * m ^ 6) * (m ^ 6 + m ^ 6) := by
    have := n.deg_nonneg true
    have := n.deg_nonneg false
    have := n.tot_nonneg
    have : 1 ≤ m ^ 6 := one_le_pow₀ (by linarith)
    gcongr <;> degs
  have : 2 * θ * N.vol * (N.tot + 1) / 𝒦.H ≤ 1 / 4 := by
    rw [div_le_iff₀ 𝒦.H_pos, Amb.vol]; linarith [h.mul_pow_le 19 20, h.pow_le_H 20, 𝒦.H_pos]
  rw [Data.loss]; linarith [h.tiny 4]

theorem Scale.room (h : 𝒦.Scale m) : 99 ≤ m ∧ m ≤ m ^ 5 ∧ 99 * m ^ 5 ≤ m ^ 6 ∧ 99 * m ^ 6 ≤ 𝒦.H :=
  ⟨h.large, le_self_pow₀ (by linarith [h.large]) (by norm_num), h.mul_pow_le 5 6, (h.mul_pow_le 6 7).trans (h.pow_le_H 7)⟩

theorem Scale.thin (h : 𝒦.Scale m) (hΘ : Θ ≤ m) (n : 𝒦.Late N) (g : N.gen = 2) (k) : 𝒦.Thin Θ m (N.deg k) 0 k N N where
  matrix := .refl n.valid
  mem := ⟨le_rfl, by positivity⟩
  dim_le {F θ Y} f _ _ _ _ := by
    have := h.room
    have : 𝒦.Late (F * N) := f.late
    have := 𝒦.dim_le_share (F * N) θ Y
    rw [Amb.vol_eq _ k, Amb.mul_deg F N k] at this
    linarith [h.tiny 0]

theorem Scale.thin_cut (h : 𝒦.Scale m) (hΘ : Θ ≤ m) (G : 𝒦.Cut k A d) (hd : d ∈ Set.Icc 1 A) (hA : A ≤ m) (n : 𝒦.Late N) (g : N.gen = 2)
    (l : 𝒦.Plain L) (g' : L.gen ≤ 1) (deg : L.deg k = d) (o : Disjoint N.sites L.sites) (o' : Disjoint (N * L).sites G.Q.sites) :
    𝒦.Thin Θ m (N.deg k) (𝒦.H ^ 2) k (N * L * G.Q) (N * L * G.V) := by
  have := h.room
  have e : 2 * (𝒦.H ^ 2 * 𝒦.η) ≤ 1 := by linarith [h.tiny 2]
  obtain ⟨q, v, sub, le, r⟩ := G.isMatrix
  refine ⟨⟨N * L, G.V, G.Q, by amb, v, q, o', sub, le, ?_, rfl, rfl⟩, ⟨by positivity, pow_le_pow_right₀ 𝒦.one_le (by norm_num)⟩,
    fun {F θ Y} f _ _ _ y => ?_⟩
  · rw [r, mul_div_cancel_right₀ _ v.rank_pos.ne']
    exact (div_le_self (by degs) hd.1).trans (by degs)
  have : 𝒦.Late (F * N) := f.late
  have := f.gen_le
  have := G.rod
  have := G.size_le
  simp only [← mul_assoc F] at y ⊢
  have key := G.dim_le (F * N) L θ Y
  have fr : 𝒦.Frame (F * N * L * G.V) := by amb
  have y' : Y ≤ (F * N * L * G.V).source := y.trans (by amb)
  have b := 𝒦.dim_le_share (F * N * L * G.V) θ Y
  have := (F * N * L * G.V).share_nonneg 𝒦.w θ Y
  grw [show (F * N * L * G.V).vol ≤ 𝒦.H ^ 2 by linarith [fr.vol_le]] at b
  have := 𝒦.η_pos
  grw [show A + 9 ≤ 𝒦.H by degs] at key
  rw [Amb.mul_deg F N k] at key
  rw [Amb.mul_deg _ G.Q, q.deg]
  linarith [h.tiny 0, h.tiny 3, h.loss_le (F * N * L) θ]

theorem Branch.fine (b : 𝒦.Branch Θ e m t j k B U X) (div : 𝒦.HasDivision) (h : 𝒦.Scale m) (hΘ : Θ ∈ Set.Icc 2 m) (he : e ∈ Set.Icc 0 1)
    (ht : t + F.deg k ∈ Set.Icc 0 m) (ha : a ∈ Set.Icc 1 m) (deg : (F * B).deg (!k) ≤ a) (late : 𝒦.Late B) (gen : B.gen = 2) (sub : B.sites ⊆ U)
    (c : U.Countable) (lies : Lies U X) (x : X ≤ B.source) (f : 𝒦.Outer F) (d : Disjoint F.sites U) (size : (F * B).size ≤ m)
    (z : 𝒦.Piece Θ σ s j (F * B) (F.source * X) R Z) :
    𝒦.dim (F * B) s Z ≤ a * (t + F.deg k) * (F * B).share 𝒦.w s Z + 4 * Θ * e * a + 3 := by
  obtain ⟨σ0, s0, σs, z, r, hR, l, off⟩ := z
  obtain ⟨m1, _, _, _⟩ := h.room
  have := f.plain
  have := f.gen_le
  have : 𝒦.Late (F * B) := f.late
  obtain ⟨S, _, _⟩ := exists_lies Z
  obtain ⟨T, _, _⟩ := exists_lies R
  obtain ⟨V, v, o, g, hV, hV'⟩ := 𝒦.exists_rod (!k) (a := m ^ 5) (S := F.sites ∪ U ∪ S ∪ T) (by degs) (by amb)
  have rod : 𝒦.Rod (!k) (m ^ 5) V := ⟨by amb, g, hV, hV'⟩
  rw [Bool.not_not] at hV'
  have a0 : 0 < a := by degs
  have low := 𝒦.dim_matching rod (F * B) s Z (m ^ 5 / a) (by grw [deg]; rw [div_mul_cancel₀ _ a0.ne'])
    ⟨by positivity, (div_le_self (by positivity) ha.1).trans ((h.pow_le_H 5).trans (le_self_pow₀ 𝒦.one_le two_ne_zero))⟩
  have piece : 𝒦.Piece Θ σ s j (V * F * B) ((V * F).source * X) (V.source * R) (V.source * Z) := by
    rw [mul_assoc, Amb.mul_source, mul_assoc]
    refine ⟨σ0, s0, σs, by amb, by amb, by rwa [V.share_source_mul _ (F * B) Θ R], ?_, by rwa [V.share_source_mul _ (F * B) s Z]⟩
    rw [← mul_sup_eq, ← mul_twist]; gcongr
  have up := b.coarse div h hΘ he.1 (by degs) c lies x (by rw [mul_comm]; exact f.mul) (by sites) (by degs) piece
  rw [mul_assoc V, V.share_source_mul _ (F * B) s Z, Amb.mul_deg V, Amb.mul_deg V, Amb.mul_tot V, hV, hV', zero_add, rod.tot, mul_comm V,
    mul_comm V.source] at up
  have u0 := (F * B).share_nonneg 𝒦.w s Z
  have u1 : (F * B).share 𝒦.w s Z ≤ m := ((F * B).share_le_depth 𝒦.w s Z).trans (by degs)
  have loss := h.loss_le (F * B) s
  have Θ0 : 0 ≤ Θ := by degs
  obtain ⟨t0, t1⟩ := ht
  obtain ⟨e0, e1⟩ := he
  have Θ1 := hΘ.2
  grw [deg, show (F * B).tot ≤ m by degs, show B.tot ≤ m by degs] at up
  generalize (F * B).share 𝒦.w s Z = u at *
  generalize t + F.deg k = t' at *
  have rest : t' * a * u + 4 * Θ * e * m + 2 * Θ ^ 2 * m + 99 * Θ ^ 3 ≤ m * m * m + 4 * m * 1 * m + 2 * m ^ 2 * m + 99 * m ^ 3 := by
    gcongr; exact ha.2
  have ρ : m ^ 4 ≤ m ^ 5 / a := by rw [le_div_iff₀ a0, pow_succ m 4]; gcongr; exact ha.2
  grw [loss] at low
  refine le_of_mul_le_mul_left (a := m ^ 5 / a) ?_ (by positivity)
  rw [show m ^ 5 / a * (a * t' * u + 4 * Θ * e * a + 3) = m ^ 5 * (t' * u + 4 * Θ * e) + 3 * (m ^ 5 / a) by field_simp]
  linarith only [low, up, rest, ρ, m1, h.mul_pow_le 1 2, h.mul_pow_le 2 3, h.mul_pow_le 3 4]

theorem narrow_of_branch (b : ∀ j, 𝒦.Branch Θ e m t j (κ j) B U X) (div : 𝒦.HasDivision) (h : 𝒦.Scale m) (hΘ : Θ ∈ Set.Icc 2 m)
    (he : e ∈ Set.Icc 0 1) (t0 : 0 ≤ t) (hζ : ζ ∈ Set.Icc m⁻¹ 1) (ea : 1 ≤ e * a) (hδ : 99 * Θ ^ 2 * e ≤ δ * ζ) (deg : ∀ i, B.deg i + 1 ≤ a)
    (size : m' + B.size + a + t + 11 ≤ m) (late : 𝒦.Late B) (gen : B.gen = 2) (sub : B.sites ⊆ U) (c : U.Countable) (lies : Lies U X)
    (x : X ≤ B.source) : 𝒦.Narrow Θ (t + ζ) a δ m' κ B U X := by
  intro F θ Y f d fs hθ y
  have := h.le_H
  have m1 := h.large
  have pl := f.plain
  have ζ0 : 0 < ζ := lt_of_lt_of_le (by positivity) hζ.1
  have a1 : 1 ≤ a := by degs [deg true]
  have fr : 𝒦.Frame (F * B) := Data.Late.frame f.late (by degs)
  have y' : Y ≤ (F * B).source := y.trans (by amb)
  obtain ⟨S, _, _⟩ := exists_lies Y
  obtain ⟨D, E, sep, o⟩ := 𝒦.exists_separator' ζ (F.sites ∪ U ∪ S) ⟨le_trans (by gcongr) hζ.1, by degs⟩
  have := sep.size
  have := sep.plain
  have := sep.gen
  have Θ0 : 0 ≤ Θ := by degs
  have e0 := he.1
  have f0 := (Data.Plain.valid pl).tot_nonneg
  have η0 := 𝒦.η_pos
  have μ0 (j) : 0 ≤ (a + F.deg (!κ j)) * (t + ζ + F.deg (κ j)) := mul_nonneg (by degs) (by degs)
  have μ1 (j) : (a + F.deg (!κ j)) * (t + ζ + F.deg (κ j)) * 𝒦.η ≤ 1 := by
    refine le_trans (mul_le_mul_of_nonneg_right ?_ η0.le) (h.error_le_one 2)
    rw [sq]; apply mul_le_mul <;> degs
  have key := sep.dim_le_of_layers (c := fun _ => 0) (e := 4 * Θ * e * (a + F.tot) + 4) (m := μ0) (F * B) θ Y fun j σ s Z σ0 hs σs z oz l => by
    have := sep.le j
    have := sep.lies j
    have off : (F * B * D).share (𝒦.page !j) s (Z * E j) ≤ 𝒦.η := by grw [(F * B).share_mul_le_right _ D s Z (E j), hs.2, sep.share j]
    have piece : 𝒦.Piece Θ σ s j (F * D * B) ((F * D).source * X) (((F * B).source ⊓ ValuedField.sub (𝒦.rel (F * B))) * D.source) (Z * E j) := by
      rw [mul_right_comm F, Amb.mul_source F D, mul_right_comm F.source]
      refine ⟨σ0, hs.1, by degs, by amb, by amb, ?_, ?_, off⟩
      · grw [(F * B).share_mul_source _ D Θ ((F * B).source ⊓ ValuedField.sub (𝒦.rel (F * B))), show Θ ≤ 𝒦.H by degs, 𝒦.share_rel fr]
      · rw [← sup_mul_eq, ← twist_mul]
        exact mul_le_mul_of_apart (l.trans (sup_le_sup_right y _)) (sep.le j)
    have key := (b j).fine (a := a + F.deg (!κ j)) div h hΘ he (by degs [sep.deg (κ j)]) (by degs) (by degs [sep.deg (!κ j), deg (!κ j)]) late gen
      sub c lies x f.mul (by sites) (by degs) piece
    rw [mul_right_comm F, Amb.mul_deg, sep.deg, add_comm _ ζ, ← add_assoc t, ← 𝒦.share_page_add_share_page_not j] at key
    have := μ0 j
    grw [off, (F * B).share_mul_le_left _ D s Z (E j)] at key
    have : 4 * Θ * e * (a + F.deg (!κ j)) ≤ 4 * Θ * e * (a + F.tot) := by gcongr; degs
    linarith [μ1 j]
  have u : 1 ≤ e * (a + F.tot) := ea.trans (by gcongr; linarith)
  have v : 2 * 1 ≤ Θ * (e * (a + F.tot)) := by gcongr; exact hΘ.1
  have w : 2 ≤ Θ / ζ := by rw [le_div_iff₀ ζ0]; linarith [hζ.2, hΘ.1]
  have δ' : 99 * Θ ^ 2 * e / ζ * (a + F.tot) ≤ δ * (a + F.tot) := by gcongr; rwa [div_le_iff₀ ζ0]
  have : (θ / ζ + 1) * (2 * (4 * Θ * e * (a + F.tot) + 4) + 2 * (𝒦.H ^ 2 * 𝒦.η)) ≤ (Θ / ζ + Θ / ζ) * (20 * (Θ * (e * (a + F.tot)))) := by
    gcongr ?_ * ?_
    · gcongr; exacts [hθ.2, by linarith]
    · linarith [h.tiny 2]
  rw [show 99 * Θ ^ 2 * e / ζ * (a + F.tot) = 99 * (Θ / ζ * (Θ * (e * (a + F.tot)))) by ring] at δ'
  simp only [Fintype.sum_bool] at key ⊢
  linarith only [key, this, δ', μ1 true, μ1 false, mul_le_mul w v (by norm_num) (by positivity)]

end RankTwoForms.Lift.Kit
