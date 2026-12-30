import Gln.Results.Clauses.AbelianVarieties.Statements.GaloisSteps

set_option autoImplicit false

noncomputable section
namespace MainClauses.AbelianCuspForms
open Matrix
open scoped Classical

namespace AIsotypic
variable {k : Type} [Field k] {N : ℕ}

theorem idempotent_factor (u : Matrix (Fin N) (Fin N) k) (hu : u * u = u) :
    ∃ (n : ℕ) (I : Matrix (Fin N) (Fin n) k) (L : Matrix (Fin n) (Fin N) k), L * I = 1 ∧ I * L = u := by
  let W := LinearMap.range (Matrix.toLin' u)
  let e : W ≃ₗ[k] (Fin (Module.finrank k W) → k) := (Module.finBasis k W).equivFun
  refine ⟨Module.finrank k W, LinearMap.toMatrix' (W.subtype ∘ₗ e.symm.toLinearMap),
    LinearMap.toMatrix' (e.toLinearMap ∘ₗ (Matrix.toLin' u).rangeRestrict), ?_, ?_⟩
  · rw [← LinearMap.toMatrix'_comp, ← LinearMap.toMatrix'_id]
    congr 1
    apply LinearMap.ext
    intro x
    have h : (Matrix.toLin' u).rangeRestrict ((e.symm x : W) : Fin N → k) = e.symm x := by
      obtain ⟨y, hy⟩ := (e.symm x).2
      apply Subtype.ext
      change Matrix.toLin' u _ = _
      rw [← hy, Matrix.toLin'_apply, Matrix.toLin'_apply, Matrix.mulVec_mulVec, hu]
    change e ((Matrix.toLin' u).rangeRestrict ((e.symm x : W) : Fin N → k)) = x
    rw [h, e.apply_symm_apply]
  · rw [← LinearMap.toMatrix'_comp]
    conv_rhs => rw [← LinearMap.toMatrix'_toLin' u]
    congr 1
    apply LinearMap.ext
    intro x
    change ((e.symm (e ((Matrix.toLin' u).rangeRestrict x)) : W) : Fin N → k) = _
    rw [e.symm_apply_apply]
    rfl

theorem exists_projection {G : Type} (r : G → GL (Fin N) k) (hr : Semisimple r) (V : Submodule k (Fin N → k)) (hV : Stable r V) :
    ∃ p : Matrix (Fin N) (Fin N) k, (∀ g, p * (r g).val = (r g).val * p) ∧ (∀ y, p *ᵥ y ∈ V) ∧ ∀ y ∈ V, p *ᵥ y = y := by
  obtain ⟨W, hW, hc⟩ := hr V hV
  let q : (Fin N → k) →ₗ[k] (Fin N → k) := V.subtype ∘ₗ V.projectionOnto W hc
  have hq : ∀ y, LinearMap.toMatrix' q *ᵥ y = q y := fun y => by
    rw [← Matrix.toLin'_apply, Matrix.toLin'_toMatrix']
  have h1 : ∀ y ∈ V, q y = y := fun y hy => by
    change ((V.projectionOnto W hc y : V) : Fin N → k) = y
    rw [show y = ((⟨y, hy⟩ : V) : Fin N → k) from rfl, Submodule.projectionOnto_apply_left]
  have h0 : ∀ y ∈ W, q y = 0 := fun y hy => by
    change ((V.projectionOnto W hc y : V) : Fin N → k) = 0
    rw [show y = ((⟨y, hy⟩ : W) : Fin N → k) from rfl, Submodule.projectionOnto_apply_right]
    rfl
  refine ⟨LinearMap.toMatrix' q, fun g => ?_, fun y => ?_, fun y hy => ?_⟩
  · apply Matrix.toLin'.injective
    apply LinearMap.ext
    intro y
    have hy : y ∈ V ⊔ W := by rw [hc.sup_eq_top]; trivial
    obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.1 hy
    rw [Matrix.toLin'_apply, Matrix.toLin'_apply, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hq, hq, Matrix.mulVec_add, map_add, map_add,
      h1 _ (hV g a ha), h0 _ (hW g b hb), h1 a ha, h0 b hb, add_zero, add_zero]
  · rw [hq]; exact (V.projectionOnto W hc y).2
  · rw [hq, h1 y hy]

theorem corner_scalar {d : ℕ} (u : Fin d → Fin d → Matrix (Fin N) (Fin N) k) (hu : ∀ a b c e, u a b * u c e = if b = c then u a e else 0) (o : Fin d)
    (x : Matrix (Fin N) (Fin N) k) (hx : x ∈ Submodule.span k (Set.range fun p : Fin d × Fin d => u p.1 p.2)) : ∃ c : k, u o o * x * u o o = c • u o o := by
  induction hx using Submodule.span_induction with
  | mem x h =>
    obtain ⟨⟨a, b⟩, rfl⟩ := h
    by_cases h1 : o = a
    · by_cases h2 : b = o
      · exact ⟨1, by simp [hu, h1, h2]⟩
      · exact ⟨0, by simp only [hu, ite_eq_left h1, ite_eq_right h2, zero_smul]⟩
    · exact ⟨0, by simp only [hu, ite_eq_right h1, zero_smul, zero_mul]⟩
  | zero => exact ⟨0, by simp⟩
  | add x y _ _ hx hy =>
    obtain ⟨c, hc⟩ := hx
    obtain ⟨c', hc'⟩ := hy
    exact ⟨c + c', by rw [mul_add, add_mul, hc, hc', add_smul]⟩
  | smul a x _ hx =>
    obtain ⟨c, hc⟩ := hx
    exact ⟨a * c, by rw [Matrix.mul_smul, Matrix.smul_mul, hc, smul_smul]⟩

end AIsotypic
open AIsotypic

theorem isotypic (h₁ : St_eigenspaces) (h₂ : St_matrix_units) : St_isotypic := by
  intro G E k _ _ _ _ _ _ N d D z ψ ρ hD hρ hcomm
  obtain ⟨hd, u, hu, huD, hpart, hspan⟩ := h₂ E k N d D z ψ hD
  have hdim := (h₁ E k N z).1 ψ
  let o : Fin d := ⟨0, hd⟩
  have hc : ∀ a b g, u a b * (ρ g).val = (ρ g).val * u a b := fun a b => (hcomm _).2 (huD a b)
  obtain ⟨n, I, L, hLI, hIL⟩ := idempotent_factor (u o o) (by rw [hu, ite_eq_left rfl])
  have huI : u o o * I = I := by rw [← hIL, Matrix.mul_assoc, hLI, Matrix.mul_one]
  have hIM : ∀ g, I * (L * (ρ g).val * I) = (ρ g).val * I := fun g => by
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hIL, hc, Matrix.mul_assoc, huI]
  let M : G →* Matrix (Fin n) (Fin n) k :=
    { toFun := fun g => L * (ρ g).val * I
      map_one' := by rw [map_one, Units.val_one, Matrix.mul_one, hLI]
      map_mul' := fun g h => by
        rw [Matrix.mul_assoc (L * (ρ g).val), hIM, map_mul, Units.val_mul]
        simp only [Matrix.mul_assoc] }
  let t : G →* GL (Fin n) k := M.toHomUnits
  have hIt : ∀ g, I * (t g).val = (ρ g).val * I := hIM
  have hIinj : ∀ x : Fin n → k, L *ᵥ (I *ᵥ x) = x := fun x => by rw [Matrix.mulVec_mulVec, hLI, Matrix.one_mulVec]
  let j : (Fin d → Fin n → k) →ₗ[k] (Fin N → k) := ∑ a, Matrix.toLin' (u a o * I) ∘ₗ LinearMap.proj a
  have hj : ∀ x, j x = ∑ a, (u a o * I) *ᵥ x a := fun x => by
    simp only [j, LinearMap.sum_apply, LinearMap.comp_apply, LinearMap.proj_apply, Matrix.toLin'_apply]
  have hinj : Function.Injective j := by
    rw [injective_iff_map_eq_zero]
    intro x hx
    funext b
    have h : u o b *ᵥ j x = I *ᵥ x b := by
      rw [hj, Matrix.mulVec_sum, Finset.sum_eq_single b]
      · rw [Matrix.mulVec_mulVec, ← Matrix.mul_assoc, hu, ite_eq_left rfl, huI]
      · intro a _ ha
        rw [Matrix.mulVec_mulVec, ← Matrix.mul_assoc, hu, ite_eq_right (Ne.symm ha), Matrix.zero_mul, Matrix.zero_mulVec]
      · intro h; exact absurd (Finset.mem_univ b) h
    rw [hx, Matrix.mulVec_zero] at h
    rw [← hIinj (x b), ← h, Matrix.mulVec_zero]
    rfl
  have heu : ∀ a b, (∑ c, u c c) * u a b = u a b := fun a b => by
    simp [Finset.sum_mul, hu]
  have hue : ∀ a b, u a b * (∑ c, u c c) = u a b := fun a b => by
    simp [Finset.mul_sum, hu]
  have hrange : LinearMap.range j = part z ψ := by
    ext y
    rw [hpart]
    constructor
    · rintro ⟨x, rfl⟩
      rw [hj, Matrix.mulVec_sum]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Matrix.mulVec_mulVec, ← Matrix.mul_assoc, heu]
    · intro hy
      refine ⟨fun a => (L * u o a) *ᵥ y, ?_⟩
      rw [hj]
      conv_rhs => rw [← hy, Matrix.sum_mulVec]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Matrix.mulVec_mulVec, Matrix.mul_assoc, ← Matrix.mul_assoc I, hIL, hu, ite_eq_left rfl, hu, ite_eq_left rfl]
  have hN : n * d * Module.finrank ℚ E = N := by
    rw [← hdim, ← hrange, LinearMap.finrank_range_of_inj hinj]
    simp [Module.finrank_pi_fintype, mul_comm]
  refine ⟨n, t, j, hd, ⟨?_, fun V hV => ?_⟩, hinj, fun g x => ?_, hrange, hN⟩
  · rcases Nat.eq_zero_or_pos n with h | h
    · have := hD.pos
      rw [← hN, h] at this
      simp at this
    · exact h
  ·
    have hV' : Stable ρ (V.map (Matrix.toLin' I)) := by
      rintro g _ ⟨x, hx, rfl⟩
      refine ⟨(t g).val *ᵥ x, hV g x hx, ?_⟩
      rw [Matrix.toLin'_apply, Matrix.toLin'_apply, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, hIt]
    obtain ⟨p, hp, hpV, hp1⟩ := exists_projection ρ hρ _ hV'
    have hep : (∑ c, u c c) * p ∈ Submodule.span k (Set.range fun p : Fin d × Fin d => u p.1 p.2) := by
      have hmem := (hcomm p).1 hp
      clear hp hpV hp1
      induction hmem using Submodule.span_induction with
      | mem x h =>
        obtain ⟨w, hw, rfl⟩ := h
        exact (hspan w hw).1
      | zero => rw [mul_zero]; exact Submodule.zero_mem _
      | add x y _ _ hx hy => rw [mul_add]; exact Submodule.add_mem _ hx hy
      | smul a x _ hx => rw [Matrix.mul_smul]; exact Submodule.smul_mem _ a hx
    obtain ⟨c, hcc⟩ := corner_scalar u hu o _ hep
    rw [← Matrix.mul_assoc, hue] at hcc
    have key : ∀ x : Fin n → k, ∃ w ∈ V, p *ᵥ (I *ᵥ x) = I *ᵥ w ∧ w = c • x := fun x => by
      obtain ⟨w, hw, hw'⟩ := hpV (I *ᵥ x)
      rw [Matrix.toLin'_apply] at hw'
      refine ⟨w, hw, hw'.symm, ?_⟩
      have h : (u o o * p * u o o) *ᵥ (I *ᵥ x) = I *ᵥ w := by
        rw [Matrix.mulVec_mulVec, Matrix.mul_assoc, huI, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, ← hw', Matrix.mulVec_mulVec, huI]
      rw [hcc, Matrix.smul_mulVec, Matrix.mulVec_mulVec, huI, ← Matrix.mulVec_smul] at h
      rw [← hIinj w, ← h, hIinj]
    by_cases h0 : c = 0
    · left
      rw [Submodule.eq_bot_iff]
      intro x hx
      obtain ⟨w, -, h1, h2⟩ := key x
      rw [hp1 _ ⟨x, hx, Matrix.toLin'_apply _ _⟩, h2, h0, zero_smul] at h1
      rw [← hIinj x, h1, hIinj]
    · right
      rw [Submodule.eq_top_iff']
      intro x
      obtain ⟨w, hw, -, h2⟩ := key x
      rw [h2] at hw
      exact (V.smul_mem_iff h0).1 hw
  · rw [hj, hj, Matrix.mulVec_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Matrix.mul_assoc, hIt, ← Matrix.mul_assoc, hc, Matrix.mul_assoc]

end MainClauses.AbelianCuspForms
