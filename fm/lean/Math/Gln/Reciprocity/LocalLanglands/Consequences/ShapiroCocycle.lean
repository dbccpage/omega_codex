import Gln.Reciprocity.LocalLanglands.Compatibility.Interface

open Matrix Topology

noncomputable section
namespace LocalLanglandsTheory.FunctorialityConsequences
variable {Z G : Type} [Group Z] [Group G] {gal : Z →* G} {Γ Δ : Subgroup G} {y : Γ ⧸ Δ.subgroupOf Γ → Z} {n : ℕ} {ρ : Z → Mat n}

def cosetRepresentativeCocycle (y : Γ ⧸ Δ.subgroupOf Γ → Z) (h : Γ.comap gal) (t : Γ ⧸ Δ.subgroupOf Γ) : Z := (y t)⁻¹ * h * y ((gal.subgroupComap Γ h)⁻¹ • t)

theorem cosetCocycle_one₄ (t : Γ ⧸ Δ.subgroupOf Γ) : cosetRepresentativeCocycle y (1 : Γ.comap gal) t = 1 := by simp [cosetRepresentativeCocycle]

theorem cosetCocycle_mul₃ (h h' : Γ.comap gal) (t : Γ ⧸ Δ.subgroupOf Γ) : cosetRepresentativeCocycle y (h * h') t = cosetRepresentativeCocycle y h t * cosetRepresentativeCocycle y h' ((gal.subgroupComap Γ h)⁻¹ • t) := by
  simp only [cosetRepresentativeCocycle, map_mul, _root_.mul_inv_rev, mul_smul, Subgroup.coe_mul]
  group

theorem fix_iff (g a b : Γ) : g⁻¹ • (a : Γ ⧸ Δ.subgroupOf Γ) = (b : Γ ⧸ Δ.subgroupOf Γ) ↔ (a : G)⁻¹ * g * b ∈ Δ := by
  rw [MulAction.Quotient.smul_coe, QuotientGroup.eq, Subgroup.mem_subgroupOf]
  simp

theorem key (hy : ∀ t, gal (y t) = t.out) (h : Γ.comap gal) (t t' : Γ ⧸ Δ.subgroupOf Γ) :
    gal ((y t)⁻¹ * h * y t') ∈ Δ ↔ (gal.subgroupComap Γ h)⁻¹ • t = t' := by
  have := fix_iff (Δ := Δ) (gal.subgroupComap Γ h) t.out t'.out
  rw [QuotientGroup.out_eq', QuotientGroup.out_eq'] at this
  rw [this, map_mul, map_mul, map_inv, hy, hy]
  rfl

theorem cosetCocycle_mem₂ (hy : ∀ t, gal (y t) = t.out) (h : Γ.comap gal) (t : Γ ⧸ Δ.subgroupOf Γ) : gal (cosetRepresentativeCocycle y h t) ∈ Δ := (key hy h t _).2 rfl

theorem trace_conj (h1 : ρ 1 = 1) (hm : ∀ g h, gal g ∈ Δ → gal h ∈ Δ → ρ (g * h) = ρ g * ρ h) {a b : Z} (ha : gal a ∈ Δ) (hb : gal b ∈ Δ) :
    (ρ (a * b * a⁻¹)).trace = (ρ b).trace := by
  have ha' : gal a⁻¹ ∈ Δ := by rw [map_inv]; exact Δ.inv_mem ha
  have hab : gal (a * b) ∈ Δ := by rw [map_mul]; exact Δ.mul_mem ha hb
  rw [hm _ _ hab ha', trace_mul_comm, ← hm _ _ ha' hab, inv_mul_cancel_left]

theorem trace_coc_eq_trace_conj (hy : ∀ t, gal (y t) = t.out) (h1 : ρ 1 = 1) (hm : ∀ g h, gal g ∈ Δ → gal h ∈ Δ → ρ (g * h) = ρ g * ρ h) (h : Γ.comap gal) (t : Γ) (z : Z)
    (hz : gal z = t) (ht : (t : G)⁻¹ * gal h * t ∈ Δ) : (ρ (cosetRepresentativeCocycle y h t)).trace = (ρ (z⁻¹ * h * z)).trace := by
  have e : (gal.subgroupComap Γ h)⁻¹ • (t : Γ ⧸ Δ.subgroupOf Γ) = t := (fix_iff _ t t).2 ht
  have ha : gal ((y t)⁻¹ * z) ∈ Δ := by
    rw [map_mul, map_inv, hy, hz]
    exact Subgroup.mem_subgroupOf.1 (QuotientGroup.eq.1 (QuotientGroup.out_eq' (t : Γ ⧸ Δ.subgroupOf Γ)))
  have hb : gal (z⁻¹ * h * z) ∈ Δ := by rw [map_mul, map_mul, map_inv, hz]; exact ht
  rw [← trace_conj h1 hm ha hb, cosetRepresentativeCocycle, e]
  congr 2
  group

theorem continuous_cosetCocycle [TopologicalSpace Z] [IsTopologicalGroup Z] (hy : ∀ t, gal (y t) = t.out) (ho : IsOpen {g | gal g ∈ Δ}) (t : Γ ⧸ Δ.subgroupOf Γ) :
    Continuous fun h : Γ.comap gal => cosetRepresentativeCocycle y h t := by
  refine continuous_iff_continuousAt.2 fun h₀ => ?_
  have c : Continuous fun h : Γ.comap gal => (y t)⁻¹ * (h : Z) * y ((gal.subgroupComap Γ h₀)⁻¹ • t) := by fun_prop
  refine c.continuousAt.congr ?_
  filter_upwards [(ho.preimage c).mem_nhds (cosetCocycle_mem₂ hy h₀ t)] with h hh
  rw [cosetRepresentativeCocycle, (key hy h t _).1 hh]

end LocalLanglandsTheory.FunctorialityConsequences
