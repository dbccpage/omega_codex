import Gln.Results.Clauses.LieTheory.MaximalCompactSubgroups.Defs

set_option autoImplicit false

noncomputable section

open Matrix

namespace MainClauses.ArithmeticGeometry.SatoTateMaximalCompact.Good

variable {n : Type} [Fintype n] [DecidableEq n]

theorem mem_conj (g x : GL n ℂ) (H : Subgroup (GL n ℂ)) : x ∈ conj g H ↔ g⁻¹ * x * g ∈ H := by
  constructor
  · rintro ⟨y, hy, rfl⟩
    have : g⁻¹ * (g * y * g⁻¹) * g = y := by group
    change g⁻¹ * (g * y * g⁻¹) * g ∈ H
    rw [this]; exact hy
  · intro h
    refine ⟨_, h, ?_⟩
    change g * (g⁻¹ * x * g) * g⁻¹ = x
    group

theorem conj_mem (g : GL n ℂ) {x : GL n ℂ} {H : Subgroup (GL n ℂ)} (h : x ∈ H) : g * x * g⁻¹ ∈ conj g H := ⟨x, h, rfl⟩

theorem conj_inv_conj (g : GL n ℂ) (H : Subgroup (GL n ℂ)) : conj g⁻¹ (conj g H) = H := by
  ext x
  rw [mem_conj, mem_conj]
  have : g⁻¹ * (g⁻¹⁻¹ * x * g⁻¹) * g = x := by group
  rw [this]

theorem conj_self {g : GL n ℂ} {H : Subgroup (GL n ℂ)} (hg : g ∈ H) : conj g H = H := by
  ext x
  rw [mem_conj, H.mul_mem_cancel_right hg, H.mul_mem_cancel_left (H.inv_mem hg)]

theorem conj_mono (g : GL n ℂ) {H K : Subgroup (GL n ℂ)} (h : K ≤ H) : conj g K ≤ conj g H := Subgroup.map_mono h

theorem conj_compact (g : GL n ℂ) {K : Subgroup (GL n ℂ)} (h : IsCompact (K : Set (GL n ℂ))) :
    IsCompact (conj g K : Set (GL n ℂ)) := by
  have hc : Continuous fun x : GL n ℂ => g * x * g⁻¹ := (continuous_const.mul continuous_id).mul continuous_const
  exact h.image hc

theorem good_conj (hZ : St_Zar) (g : GL n ℂ) {H K : Subgroup (GL n ℂ)} (hK : IsGood H K) : IsGood (conj g H) (conj g K) where
  le := conj_mono g hK.le
  compact := conj_compact g hK.compact
  into C hC hc := by
    have h1 : conj g⁻¹ C ≤ H := conj_inv_conj g H ▸ conj_mono g⁻¹ hC
    obtain ⟨h, hh, hk⟩ := hK.into _ h1 (conj_compact g⁻¹ hc)
    refine ⟨_, conj_mem g hh, fun c hcC => ?_⟩
    have := conj_mem g (hk _ (conj_mem g⁻¹ hcC))
    convert this using 1
    group
  max C hC hc hle := by
    have h1 : conj g⁻¹ C ≤ H := conj_inv_conj g H ▸ conj_mono g⁻¹ hC
    have h2 : K ≤ conj g⁻¹ C := conj_inv_conj g K ▸ conj_mono g⁻¹ hle
    have h3 := hK.max _ h1 (conj_compact g⁻¹ hc) h2
    intro c hcC
    rw [mem_conj]
    have := h3 (conj_mem g⁻¹ hcC)
    rwa [inv_inv] at this
  fusion k hk h hh hm := by
    rw [mem_conj] at hk hh hm
    obtain ⟨u, hu, e⟩ := hK.fusion _ hk _ hh (by convert hm using 1; group)
    refine ⟨_, conj_mem g hu, ?_⟩
    calc h * k * h⁻¹ = g * (g⁻¹ * h * g * (g⁻¹ * k * g) * (g⁻¹ * h * g)⁻¹) * g⁻¹ := by group
      _ = _ := by rw [e]; group
  levi := by
    obtain ⟨σ, h1, h2, h3, h4⟩ := hK.levi
    let τ : Matrix n n ℂ →ₗ[ℂ] Matrix n n ℂ :=
      { toFun := fun x => g.val * σ (g⁻¹.val * x * g.val) * g⁻¹.val
        map_add' := fun x y => by simp only [mul_add, add_mul, map_add]
        map_smul' := fun c x => by simp only [mul_smul_comm, smul_mul_assoc, map_smul, RingHom.id_apply] }
    have hτ : ∀ x : GL n ℂ, τ x.val = g.val * σ (g⁻¹ * x * g).val * g⁻¹.val := fun _ => rfl
    have hc : ∀ z : Matrix n n ℂ, g⁻¹.val * (g.val * z) = z := fun z => Units.inv_mul_cancel_left g z
    refine ⟨τ, fun h hh => ?_, fun h hh h' hh' => ?_, fun k hk => ?_, fun h hh => ?_⟩
    · obtain ⟨l, hl, e⟩ := h1 _ ((mem_conj g h H).1 hh)
      exact ⟨_, hZ.mem_conj g K l hl, by rw [hτ, e]; rfl⟩
    · have e : g⁻¹ * (h * h') * g = (g⁻¹ * h * g) * (g⁻¹ * h' * g) := by group
      rw [← Units.val_mul, hτ, hτ, hτ, e, Units.val_mul, h2 _ ((mem_conj g h H).1 hh) _ ((mem_conj g h' H).1 hh')]
      simp only [mul_assoc (G := Matrix n n ℂ), hc]
    · rw [hτ, h3 _ ((mem_conj g k K).1 hk), ← Units.val_mul, ← Units.val_mul]
      congr 1
      group
    · rw [hτ, trace_mul_comm, hc, h4 _ ((mem_conj g h H).1 hh), Units.val_mul, Units.val_mul, trace_mul_comm,
        Units.mul_inv_cancel_left]

section Diag

variable {e x y : Matrix n n ℂ}

theorem up (hx : (1 - e) * x * e = 0) : e * (x * e) = x * e := by
  rw [mul_assoc, sub_mul, one_mul, sub_eq_zero] at hx
  exact hx.symm

theorem diag_eq (hx : e * (x * e) = x * e) : diag e x = x + x * e - e * x := by
  simp only [diag, mul_sub, sub_mul, mul_one, one_mul, mul_assoc, hx]
  abel

theorem diag_mul (he : e * e = e) (hx : e * (x * e) = x * e) (hy : e * (y * e) = y * e) : diag e (x * y) = diag e x * diag e y := by
  have he' : ∀ z, e * (e * z) = e * z := fun z => by rw [← mul_assoc, he]
  have hx' : ∀ z, e * (x * (e * z)) = x * (e * z) := fun z => by rw [← mul_assoc x, ← mul_assoc e, hx]
  have hxy : e * (x * (y * e)) = x * (y * e) := by rw [← hy, hx']
  rw [diag_eq hx, diag_eq hy, diag_eq (by rwa [mul_assoc])]
  simp only [mul_add, add_mul, mul_sub, sub_mul, mul_assoc, he', hx', hxy, hy]
  abel

theorem diag_one (he : e * e = e) : diag e 1 = 1 := by
  rw [diag_eq (by rw [one_mul, he])]
  simp

theorem diag_det (he : e * e = e) (hx : e * (x * e) = x * e) (hy : e * (y * e) = y * e) (h1 : x * y = 1) (h2 : y * x = 1) :
    (diag e x).det = x.det := by
  have he' : ∀ z, e * (e * z) = e * z := fun z => by rw [← mul_assoc, he]
  have hy' : ∀ z, e * (y * (e * z)) = y * (e * z) := fun z => by rw [← mul_assoc y, ← mul_assoc e, hy]
  have h1' : ∀ z, x * (y * z) = z := fun z => by rw [← mul_assoc, h1, one_mul]
  have h2' : ∀ z, y * (x * z) = z := fun z => by rw [← mul_assoc, h2, one_mul]
  have hd : diag e x * (1 + e * (y * e * x * (1 - e))) = x := by
    rw [diag_eq hx]
    simp only [mul_add, add_mul, mul_sub, sub_mul, mul_assoc, mul_one, he, he', hx, hy', h1', h2']
    abel
  have h0 : y * e * x * (1 - e) * e = 0 := by rw [mul_assoc, sub_mul, one_mul, he, sub_self, mul_zero]
  conv_rhs => rw [← hd]
  rw [det_mul, det_one_add_mul_comm, h0, add_zero, det_one, mul_one]

end Diag

def diagonalBlocksLinear (e : Matrix n n ℂ) : Matrix n n ℂ →ₗ[ℂ] Matrix n n ℂ where
  toFun := diag e
  map_add' x y := by simp only [diag, mul_add, add_mul]; abel
  map_smul' c x := by simp only [diag, mul_smul_comm, smul_mul_assoc, smul_add, RingHom.id_apply]

def diagHom {e : Matrix n n ℂ} {H : Subgroup (GL n ℂ)} (hu : IsUpper e H) : H →* Matrix n n ℂ where
  toFun h := diag e h.val.val
  map_one' := diag_one hu.1
  map_mul' a b := diag_mul hu.1 (up (hu.2 a a.2)) (up (hu.2 b b.2))

theorem exists_diag {e : Matrix n n ℂ} {H : Subgroup (GL n ℂ)} (hu : IsUpper e H) :
    ∃ H' : Subgroup (GL n ℂ), (∀ g, g ∈ H' ↔ ∃ h ∈ H, g.val = diag e h.val) ∧ subgroupMatrices H' = diag e '' subgroupMatrices H := by
  refine ⟨(diagHom hu).toHomUnits.range, fun g => ⟨?_, ?_⟩, Set.Subset.antisymm ?_ ?_⟩
  · rintro ⟨h, rfl⟩
    exact ⟨h, h.2, rfl⟩
  · rintro ⟨h, hh, e⟩
    exact ⟨⟨h, hh⟩, Units.ext e.symm⟩
  · rintro _ ⟨_, ⟨h, rfl⟩, rfl⟩
    exact ⟨_, ⟨h, h.2, rfl⟩, rfl⟩
  · rintro _ ⟨_, ⟨h, hh, rfl⟩, rfl⟩
    exact ⟨_, ⟨⟨h, hh⟩, rfl⟩, rfl⟩

theorem exists_good (hZ : St_Zar) (hM : MostowSelfAdjoint) (hA : St_SelfAdj) (hS : St_Split) (hI : St_Image) (hT : St_Step)
    (H : Subgroup (GL n ℂ)) (hH : IsAlg H) : ∃ K, IsGood H K := by
  induction hd : Module.finrank ℂ (Submodule.span ℂ (subgroupMatrices H)) using Nat.strong_induction_on generalizing H with
  | _ d ih =>
    by_cases hs : IsSemisimple (subgroupMatrices H)
    · obtain ⟨g, hg⟩ := hM n H hH hs
      obtain ⟨K, hK⟩ := hA n _ (hZ.alg_conj g H hH) hg
      have := good_conj hZ g⁻¹ hK
      rw [conj_inv_conj] at this
      exact ⟨_, this⟩
    · obtain ⟨e, hu, hlt⟩ := hS n H hs
      obtain ⟨H', h1, h2⟩ := exists_diag hu
      have hH' : IsAlg H' := hI n H H' (diagonalBlocksLinear e) hH h1 fun h hh =>
        diag_det hu.1 (up (hu.2 h hh)) (up (hu.2 h⁻¹ (H.inv_mem hh))) h.mul_inv h.inv_mul
      rw [← h2, hd] at hlt
      obtain ⟨K', hK'⟩ := ih _ hlt H' hH' rfl
      exact hT n H H' K' e hH hu h1 hK'

theorem good_conj_mem (hZ : St_Zar) {g : GL n ℂ} {H K : Subgroup (GL n ℂ)} (hg : g ∈ H) (hK : IsGood H K) : IsGood H (conj g K) := by
  have := good_conj hZ g hK
  rwa [conj_self hg] at this

theorem le_good (hZ : St_Zar) {H K C : Subgroup (GL n ℂ)} (hK : IsGood H K) (hC : C ≤ H) (hc : IsCompact (C : Set (GL n ℂ))) :
    ∃ g ∈ H, C ≤ conj g⁻¹ K ∧ IsGood H (conj g⁻¹ K) := by
  obtain ⟨g, hg, h⟩ := hK.into C hC hc
  refine ⟨g, hg, fun c hcC => ?_, good_conj_mem hZ (H.inv_mem hg) hK⟩
  rw [mem_conj, inv_inv]
  exact h c hcC

theorem main (hZ : St_Zar) {H K₀ : Subgroup (GL n ℂ)} (h₀ : IsGood H K₀) :
    (∀ C ≤ H, IsCompact (C : Set (GL n ℂ)) → ∃ K, C ≤ K ∧ IsGood H K) ∧
    (∀ K, Maximal (fun C : Subgroup (GL n ℂ) => (C : Set (GL n ℂ)) ⊆ H ∧ IsCompact (C : Set (GL n ℂ))) K ↔ IsGood H K) ∧
    ∀ K K', IsGood H K → IsGood H K' → ∃ g ∈ H, ∀ k, k ∈ K ↔ g * k * g⁻¹ ∈ K' := by
  refine ⟨fun C hC hc => ?_, fun K => ⟨fun hK => ?_, fun hK => ?_⟩, fun K K' hK hK' => ?_⟩
  · obtain ⟨g, -, h⟩ := le_good hZ h₀ hC hc
    exact ⟨_, h⟩
  · obtain ⟨g, -, h1, h2⟩ := le_good hZ h₀ (C := K) hK.1.1 hK.1.2
    rw [le_antisymm h1 (hK.2 ⟨h2.le, h2.compact⟩ h1)]
    exact h2
  · exact ⟨⟨hK.le, hK.compact⟩, fun C hC h => hK.max C hC.1 hC.2 h⟩
  · obtain ⟨g, hg, h1, h2⟩ := le_good hZ hK' hK.le hK.compact
    refine ⟨g, hg, fun k => ?_⟩
    rw [le_antisymm h1 (hK.max _ h2.le h2.compact h1), mem_conj, inv_inv]

end MainClauses.ArithmeticGeometry.SatoTateMaximalCompact.Good
