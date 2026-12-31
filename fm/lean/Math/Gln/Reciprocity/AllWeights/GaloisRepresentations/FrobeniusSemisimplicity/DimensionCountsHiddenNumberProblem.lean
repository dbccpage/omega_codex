import Gln.Reciprocity.AllWeights.GaloisRepresentations.FrobeniusSemisimplicity.JordanBlock
import Gln.Reciprocity.AllWeights.GaloisRepresentations.FrobeniusSemisimplicity.FiniteModuleOrders

noncomputable section

open NumberField Real Filter MeasureTheory Function FontaineMazurTheory.Boxes FontaineMazurTheory.Fine FontaineMazurTheory.Traces

namespace FontaineMazurTheory.Local.Transport

variable {B : Base} {S : Scale ℕ} {P : ℕ → Points} {β : ∀ k, (P k).Pairing} {E : Elements S β} {A C : ℕ → Type}
  [∀ k, AddCommGroup (A k)] [∀ k, Module B.Adic (A k)] {s ε : ℝ} {α : B.Adic} {Δ H D : Radii B} {j : ℕ → ℕ}

theorem small_of_nonpos_of_le {f : ℕ → ℝ} (N : ℕ) (h : ∀ k, N ≤ k → f k ≤ 0) : S.Small f := by
  refine (S.small_const (∑ i ∈ Finset.range N, |f i|)).mono fun k => ?_
  rcases lt_or_ge k N with lt | ge
  · exact (le_abs_self _).trans
      (Finset.single_le_sum (f := fun i => |f i|) (fun i _ => abs_nonneg _) (Finset.mem_range.2 lt))
  · exact (h k ge).trans (Finset.sum_nonneg fun i _ => abs_nonneg _)

theorem rank_map_end [S.Moderate A] (f : ∀ k, Module.End B.Adic (A k)) :
    E.rank (E.map fun k => (f k).toAddMonoidHom) = E.value fun k => log (Nat.card (LinearMap.range (f k))) := by
  have (k : ℕ) : Nat.card (f k).toAddMonoidHom.range = Nat.card (LinearMap.range (f k)) :=
    Nat.card_congr (Equiv.subtypeEquivRight fun x => AddMonoidHom.mem_range.trans LinearMap.mem_range.symm)
  rw [E.rank_map]
  simp only [this]

theorem map_end_smul (f : ∀ k, Module.End B.Adic (A k)) (a : ℕ → B.Adic) (x : E.El A) :
    E.map (fun k => (f k).toAddMonoidHom) (a • x) = a • E.map (fun k => (f k).toAddMonoidHom) x :=
  E.map_comm (f := fun k => DistribSMul.toAddMonoidHom (A k) (a k)) (g := fun k => (f k).toAddMonoidHom)
    (f' := fun k => (f k).toAddMonoidHom) (g' := fun k => DistribSMul.toAddMonoidHom (A k) (a k))
    (fun k y => (f k).map_smul (a k) y) x

theorem map_smul_end (f : ∀ k, Module.End B.Adic (A k)) (a : ℕ → B.Adic) (x : E.El A) :
    E.map (fun k => (a k • f k).toAddMonoidHom) x = a • E.map (fun k => (f k).toAddMonoidHom) x :=
  (E.map_map (f := fun k => (f k).toAddMonoidHom) (g := fun k => DistribSMul.toAddMonoidHom (A k) (a k))
    (fun k => (a k • f k).toAddMonoidHom) (fun _ _ => rfl) x).symm

theorem map_smul_one (a : ℕ → B.Adic) (x : E.El A) :
    E.map (fun k => (a k • (1 : Module.End B.Adic (A k))).toAddMonoidHom) x = a • x :=
  (smul_eq_map E a _ (fun _ _ => rfl) x).symm

theorem JordanBlock.pow_smul_eq_zero [∀ k, Finite (A k)] {Φ : ∀ k, Module.End B.Adic (A k)} {m n c : ℕ} (J : JordanBlock Φ α m n c)
    (k : ℕ) (θ : Module.End B.Adic (A k)) : B.gen ^ k • θ = 0 := by
  have h := J.small k k le_rfl
  rw [sub_self, mul_zero] at h
  have le : Nat.card (LinearMap.range (B.gen ^ k • (1 : Module.End B.Adic (A k)))) ≤ 1 := by
    by_contra lt
    exact absurd h (not_le.2 (Real.log_pos (by exact_mod_cast not_le.1 lt)))
  have := Finite.card_le_one_iff_subsingleton.1 le
  ext x
  exact congrArg Subtype.val (Subsingleton.elim
    (⟨_, LinearMap.mem_range_self _ (θ x)⟩ : LinearMap.range (B.gen ^ k • (1 : Module.End B.Adic (A k)))) 0)

namespace BoxSystem

variable (𝔅 : BoxSystem B E A s)

structure IsShrinkingHypothesis (σ : Shrinking α Δ H) (ε : ℝ) (D : Radii B) : Prop where
  pos : 0 < ε
  fits : Fits D
  fits_sub : Fits (D - ε • H)
  fits_add : Fits (D + ε • Δ)
  fits_room : Fits (D - ε • H + (σ.room * ε) • logs B.ϖ)
  room : σ.room * ε * B.unit + degree D ≤ B.unit
  good : 𝔅.Good D
  good_sub : 𝔅.Good (D - ε • H)
  good_room : 𝔅.Good (D - ε • H + (σ.room * ε) • logs B.ϖ)

variable {𝔅} {σ : Shrinking α Δ H} [S.Moderate A]

theorem IsShrinkingHypothesis.dim_le (t : 𝔅.IsShrinkingHypothesis σ ε D) (rate : HasRate S j ε) (L Y : AddSubgroup (E.El A)) [E.IsDef L] [E.IsDef Y]
    (stable : ∀ (c : ℕ → B.Adic), ∀ x ∈ L, c • x ∈ L) (le : Y ≤ L ⊓ 𝔅.box D) (moved : ∀ y ∈ Y, (fun k => α ^ j k) • y ∈ 𝔅.box (D + ε • Δ)) :
    E.dim Y ≤ E.dim (L ⊓ 𝔅.box (D - ε • H)) := by
  have e : D - ε • H + ε • H = D := sub_add_cancel _ _
  exact 𝔅.dim_le_of_shrinking (D := D - ε • H) σ rate t.fits_sub (by rw [e]; exact t.fits) (by rw [e]; exact t.fits_add)
    t.fits_room (by rw [e]; exact t.room) (by rw [e]; exact t.good) t.good_room L Y stable (by rw [e]; exact le)
    (by rw [e]; exact moved)

theorem dim_le_dim_inf_box_add_len (rate : HasRate S j ε) (L : AddSubgroup (E.El A)) [E.IsDef L] (stable : ∀ (c : ℕ → B.Adic), ∀ x ∈ L, c • x ∈ L)
    {m : ℝ} {b : ℕ} (fits : Fits (D + (b * ε) • H)) (tasks : ∀ i : ℕ, 0 < i → i ≤ b → 𝔅.IsShrinkingHypothesis σ ε (D + (i * ε) • H))
    (step : ∀ i : ℕ, 0 < i → i ≤ b → ∃ Y, E.IsDef Y ∧ Y ≤ L ⊓ 𝔅.box (D + (i * ε) • H) ∧
      (∀ y ∈ Y, (fun k => α ^ j k) • y ∈ 𝔅.box (D + (i * ε) • H + ε • Δ)) ∧
      E.dim (L ⊓ 𝔅.box (D + (i * ε) • H)) ≤ E.dim Y + len E (m * (ε * degree H))) :
    E.dim L ≤ E.dim (L ⊓ 𝔅.box D) + len E (m * (b * ε * degree H) + s * (B.unit - degree (D + (b * ε) • H))) := by
  have key : ∀ i : ℕ, i ≤ b →
      E.dim (L ⊓ 𝔅.box (D + (i * ε) • H)) ≤ E.dim (L ⊓ 𝔅.box D) + len E (m * (i * ε * degree H)) := by
    intro i
    induction i with
    | zero => simp
    | succ i ih =>
      intro le
      obtain ⟨Y, _, sub, moved, dim⟩ := step (i + 1) i.succ_pos le
      have h := (tasks (i + 1) i.succ_pos le).dim_le rate L Y stable sub moved
      have e : D + (((i + 1 : ℕ) : ℝ) * ε) • H - ε • H = D + (i * ε) • H := by
        rw [Nat.cast_succ, add_mul, one_mul, add_smul, ← add_assoc, add_sub_cancel_right]
      have e' : m * (((i + 1 : ℕ) : ℝ) * ε * degree H) = m * (i * ε * degree H) + m * (ε * degree H) := by
        push_cast; ring
      rw [e] at h
      rw [e', len_add]
      linarith [ih (by omega)]
  rw [len_add]
  linarith [key b le_rfl, 𝔅.dim_le_dim_inf fits L]

theorem IsShrinkingHypothesis.dim_add_rank_le [∀ k, AddCommGroup (C k)] [∀ k, Module B.Adic (C k)] [S.Moderate C]
    (t : 𝔅.IsShrinkingHypothesis σ ε D) (rate : HasRate S j ε) (θ : ∀ k, Module.End B.Adic (C k))
    (ω : E.El C →+ E.El A) [E.IsDefHom ω] (inj : Injective ω) (linear : ∀ (a : ℕ → B.Adic) x, ω (a • x) = a • ω x)
    (keeps : ∀ x, ω x ∈ 𝔅.box D → ω (E.map (fun k => (θ k).toAddMonoidHom) x) ∈ 𝔅.box D)
    (moved : ∀ x, ω x ∈ 𝔅.box D → (fun k => α ^ j k) • ω (E.map (fun k => (θ k).toAddMonoidHom) x) ∈ 𝔅.box (D + ε • Δ))
    (a a' : ℕ → B.Adic) (ha : ∀ x ∈ 𝔅.box D, a • x = 0 → x = 0) (ha' : ∀ x ∈ 𝔅.box (D - ε • H), a' • x = 0 → x = 0) :
    E.dim (ω.range ⊓ 𝔅.box D) + E.rank (E.map fun k => (a k • θ k).toAddMonoidHom) ≤
      E.rank (E.map fun k => (a k • (1 : Module.End B.Adic (C k))).toAddMonoidHom) +
        E.rank (E.map fun k => (a' k • θ k).toAddMonoidHom) := by
  have comm := map_end_smul (E := E) θ
  have hQ := map_smul_end (E := E) θ a
  have hQ' := map_smul_end (E := E) θ a'
  have hR := map_smul_one (E := E) (A := C) a
  have iΘ : E.IsDefHom (E.map fun k => (θ k).toAddMonoidHom) := inferInstance
  have iQ : E.IsDefHom (E.map fun k => (a k • θ k).toAddMonoidHom) := inferInstance
  have iQ' : E.IsDefHom (E.map fun k => (a' k • θ k).toAddMonoidHom) := inferInstance
  have iR : E.IsDefHom (E.map fun k => (a k • (1 : Module.End B.Adic (C k))).toAddMonoidHom) := inferInstance
  generalize (E.map fun k => (θ k).toAddMonoidHom) = Θ at *
  generalize (E.map fun k => (a k • θ k).toAddMonoidHom) = Q at *
  generalize (E.map fun k => (a' k • θ k).toAddMonoidHom) = Q' at *
  generalize (E.map fun k => (a k • (1 : Module.End B.Adic (C k))).toAddMonoidHom) = R at *
  have zero : ∀ x, ω x = 0 → x = 0 := (injective_iff_map_eq_zero ω).1 inj
  have h₀ := E.dim_comap (𝔅.box D) ω
  have h₀' := E.dim_nonneg ω.ker
  have h₁ := E.dim_map_add ((𝔅.box D).comap ω) Θ
  have h₂ : E.dim ((𝔅.box D).comap ω ⊓ Θ.ker) ≤ E.dim (R.range ⊓ Θ.ker) := by
    refine E.dim_le_of_injOn _ _ R (fun x hx => ⟨⟨x, rfl⟩, ?_⟩) fun x hx h => zero x (ha _ hx.1 ?_)
    · have : Θ x = 0 := hx.2
      show Θ (R x) = 0
      rw [hR, comm, this, smul_zero]
    · rw [← linear, ← hR, h, map_zero]
  have h₃ := E.dim_map_add R.range Θ
  have h₄ : E.dim Q.range ≤ E.dim (R.range.map Θ) := by
    refine E.dim_mono ?_
    rintro _ ⟨x, rfl⟩
    exact ⟨R x, ⟨x, rfl⟩, by rw [hR, comm, hQ]⟩
  have h₅ : E.dim (((𝔅.box D).comap ω).map Θ) ≤ E.dim (((𝔅.box D).comap ω).map (ω.comp Θ)) := by
    refine E.dim_le_of_injOn _ _ ω ?_ fun x _ => zero x
    rintro _ ⟨x, hx, rfl⟩
    exact ⟨x, hx, rfl⟩
  have h₆ := t.dim_le rate (ω.comp Θ).range (((𝔅.box D).comap ω).map (ω.comp Θ))
    (by
      rintro c _ ⟨x, rfl⟩
      exact ⟨c • x, by rw [AddMonoidHom.comp_apply, AddMonoidHom.comp_apply, comm, linear]⟩)
    (by
      rintro _ ⟨x, hx, rfl⟩
      exact ⟨⟨x, rfl⟩, keeps x hx⟩)
    (by
      rintro _ ⟨x, hx, rfl⟩
      exact moved x hx)
  have h₇ : E.dim ((ω.comp Θ).range ⊓ 𝔅.box (D - ε • H)) ≤ E.dim (Q'.range.map ω) := by
    refine E.dim_le_of_injOn _ _ (times E A a') ?_ fun x hx h => ha' x hx.2 h
    rintro _ ⟨⟨x, rfl⟩, -⟩
    exact ⟨Q' x, ⟨x, rfl⟩, by rw [hQ', linear]; rfl⟩
  have h₈ := E.dim_map_le Q'.range ω
  unfold Elements.rank
  linarith

theorem dim_le_of_jordanBlock [∀ k, AddCommGroup (C k)] [∀ k, Finite (C k)] [∀ k, Module B.Adic (C k)] [S.Moderate C]
    {Φ : ∀ k, Module.End B.Adic (C k)} {m n c : ℕ} (J : JordanBlock Φ α m n c) (t : 𝔅.IsShrinkingHypothesis σ ε ((1 / 2 : ℝ) • logs B.ϖ)) (rate : HasRate S j ε)
    (ω : E.El C →+ E.El A) [E.IsDefHom ω] (inj : Injective ω) (linear : ∀ (a : ℕ → B.Adic) x, ω (a • x) = a • ω x)
    (keeps : ∀ x, ω x ∈ 𝔅.box ((1 / 2 : ℝ) • logs B.ϖ) →
      ω (E.map (fun k => ((Φ k - α • 1) ^ (n + 1)).toAddMonoidHom) x) ∈ 𝔅.box ((1 / 2 : ℝ) • logs B.ϖ))
    (moved : ∀ x, ω x ∈ 𝔅.box ((1 / 2 : ℝ) • logs B.ϖ) →
      (fun k => α ^ j k) • ω (E.map (fun k => ((Φ k - α • 1) ^ (n + 1)).toAddMonoidHom) x) ∈ 𝔅.box ((1 / 2 : ℝ) • logs B.ϖ + ε • Δ)) :
    E.dim (ω.range ⊓ 𝔅.box ((1 / 2 : ℝ) • logs B.ϖ)) + len E (ε * degree H / B.unit * log 2) ≤ len E (m * B.unit / 2) := by
  have unit := B.unit_pos
  have two : 0 < log 2 := Real.log_pos one_lt_two
  have deg : degree ((1 / 2 : ℝ) • logs B.ϖ) = 1 / 2 * B.unit := by rw [map_smul, degree_logs_ϖ, smul_eq_mul]
  have deg' : degree ((1 / 2 : ℝ) • logs B.ϖ - ε • H) = 1 / 2 * B.unit - ε * degree H := by
    rw [map_sub, deg, map_smul, smul_eq_mul]
  have γ0 : 0 ≤ ε * degree H / B.unit := (div_pos (mul_pos t.pos σ.degree_pos) unit).le
  have γu : ε * degree H / B.unit * B.unit = ε * degree H := div_mul_cancel₀ _ unit.ne'
  have γ1 : ε * degree H / B.unit < 1 / 2 := by
    have := t.fits_sub.1
    rw [deg'] at this
    rw [div_lt_iff₀ unit]
    linarith
  generalize ε * degree H / B.unit = γ at γ0 γu γ1 ⊢
  have r₁ : HasRate S (fun k => ⌈(1 / 2 : ℝ) * k⌉₊) (1 / 2) := hasRate_ceil (by norm_num)
  have r₂ : HasRate S (fun k => ⌈(1 / 2 : ℝ) * k⌉₊ + ⌈γ * k⌉₊) (1 / 2 + γ) := r₁.add (hasRate_ceil γ0)
  have g₁ := t.good r₁ (by rw [deg]; linarith)
  have g₂ := t.good_sub r₂ (by rw [deg', add_mul, γu]; linarith)
  have main := t.dim_add_rank_le rate (fun k => (Φ k - α • 1) ^ (n + 1)) ω inj linear keeps moved
    (fun k => B.gen ^ ⌈(1 / 2 : ℝ) * k⌉₊) (fun k => B.gen ^ (⌈(1 / 2 : ℝ) * k⌉₊ + ⌈γ * k⌉₊)) g₁ g₂
  rw [rank_map_end, rank_map_end, rank_map_end] at main
  have b₁ : (E.value fun k => log (Nat.card (LinearMap.range (B.gen ^ ⌈(1 / 2 : ℝ) * k⌉₊ • (1 : Module.End B.Adic (C k)))))) ≤
      len E (m * B.unit / 2) := by
    refine E.value_mono fun k => ?_
    have k0 : (0 : ℝ) ≤ k := k.cast_nonneg
    refine (J.small k _ (Nat.ceil_le.2 (by linarith))).trans ?_
    have mu : (0 : ℝ) ≤ m * B.unit := by positivity
    have := mul_le_mul_of_nonneg_left (Nat.le_ceil ((1 / 2 : ℝ) * k)) mu
    linarith
  have b₂ : (E.value fun k => log (Nat.card (LinearMap.range
        (B.gen ^ (⌈(1 / 2 : ℝ) * k⌉₊ + ⌈γ * k⌉₊) • (Φ k - α • 1) ^ (n + 1))))) + len E (γ * log 2) ≤
      E.value fun k => log (Nat.card (LinearMap.range (B.gen ^ ⌈(1 / 2 : ℝ) * k⌉₊ • (Φ k - α • 1) ^ (n + 1)))) := by
    obtain ⟨N, hN⟩ := exists_nat_ge ((c + 2 : ℝ) / (1 / 2 - γ))
    rw [div_le_iff₀ (sub_pos.2 γ1)] at hN
    rw [len, ← E.value_add]
    refine E.value_le (small_of_nonpos_of_le N fun k hk => ?_)
    have k0 : (0 : ℝ) ≤ k := k.cast_nonneg
    have le : ⌈(1 / 2 : ℝ) * k⌉₊ + ⌈γ * k⌉₊ + c ≤ k := by
      have a₁ := Nat.ceil_lt_add_one (show 0 ≤ (1 / 2 : ℝ) * k by positivity)
      have a₂ := Nat.ceil_lt_add_one (mul_nonneg γ0 k0)
      have a₃ := mul_le_mul_of_nonneg_right (Nat.cast_le (α := ℝ).2 hk) (sub_pos.2 γ1).le
      rw [← Nat.cast_le (α := ℝ), Nat.cast_add, Nat.cast_add]
      linarith
    have h := ReciprocityAllWeights.FrobeniusSemisimplicity₂.log_card_add_le B.gen ((Φ k - α • 1) ^ (n + 1)) (J.pow_smul_eq_zero k _) (J.ne k _ le)
    have := mul_le_mul_of_nonneg_right (Nat.le_ceil (γ * k)) two.le
    linarith
  linarith

end BoxSystem

end FontaineMazurTheory.Local.Transport
