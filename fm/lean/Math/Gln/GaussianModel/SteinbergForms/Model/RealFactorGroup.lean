import Gln.GaussianModel.SteinbergForms.Model.DoubleCosetMaps

namespace SteinbergForms
open Filter Topology

structure RealFactor (G : Type) [Group G] [TopologicalSpace G] where
  R : Type
  [group : Group R]
  [topology : TopologicalSpace R]
  [topologicalGroup : IsTopologicalGroup R]
  [t2 : T2Space R]
  [locallyCompact : LocallyCompactSpace R]
  incl : R →ₜ* G
  proj : G →ₜ* R
  proj_incl (r) : proj (incl r) = r
  conj_incl (g r) : g * incl r * g⁻¹ = incl (proj g * r * (proj g)⁻¹)
  U : Subgroup R
  compact : IsCompact (U : Set R)

namespace RealFactor
attribute [instance] group topology topologicalGroup t2 locallyCompact
attribute [simp] proj_incl
variable {G : Type} [Group G] [TopologicalSpace G] (ℛ : RealFactor G) {c : G}

theorem commute (h : ℛ.proj c = 1) (r) : Commute c (ℛ.incl r) := mul_inv_eq_iff_eq_mul.1 (by simpa [h] using ℛ.conj_incl c r)

theorem exists_eq (g) : ∃ c r, ℛ.proj c = 1 ∧ c * ℛ.incl r = g := ⟨g * (ℛ.incl (ℛ.proj g))⁻¹, ℛ.proj g, by simp⟩

abbrev rotations : Subgroup G := ℛ.U.map ℛ.incl.toMonoidHom

theorem isCompact_rotations : IsCompact (ℛ.rotations : Set G) := ℛ.compact.image (map_continuous ℛ.incl)

variable [IsTopologicalGroup G] (α : ℛ.R ≃ₜ* ℛ.R)

def extend : G ≃ₜ* G where
  toFun g := g * ℛ.incl ((ℛ.proj g)⁻¹ * α (ℛ.proj g))
  invFun g := g * ℛ.incl ((ℛ.proj g)⁻¹ * α.symm (ℛ.proj g))
  left_inv g := by simp [mul_assoc]
  right_inv g := by simp [mul_assoc]
  map_mul' g g' := by
    obtain ⟨c, r, p, rfl⟩ := ℛ.exists_eq g
    obtain ⟨c', r', q, rfl⟩ := ℛ.exists_eq g'
    simp [p, q, mul_assoc, ← (ℛ.commute q _).left_comm]
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

theorem extend_apply (g) : ℛ.extend α g = g * ℛ.incl ((ℛ.proj g)⁻¹ * α (ℛ.proj g)) := rfl
theorem extend_eq_self (h : ℛ.proj c = 1) : ℛ.extend α c = c := by simp [extend_apply, h]
@[simp] theorem extend_incl (r) : ℛ.extend α (ℛ.incl r) = ℛ.incl (α r) := by simp [extend_apply]

theorem keeps_extend (h : KeepsCosets ℛ.U α) : KeepsCosets ℛ.rotations (ℛ.extend α) := fun g => by
  obtain ⟨c, r, p, rfl⟩ := ℛ.exists_eq g
  obtain ⟨u, a, v, b, e⟩ := h r
  exact ⟨ℛ.incl u, ⟨u, a, rfl⟩, ℛ.incl v, ⟨v, b, rfl⟩, by simp [ℛ.extend_eq_self α p, e, mul_assoc, (ℛ.commute p u).left_comm]⟩

end RealFactor
end SteinbergForms
