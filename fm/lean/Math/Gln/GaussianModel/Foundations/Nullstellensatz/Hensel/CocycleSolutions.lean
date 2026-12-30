import Gln.GaussianModel.Foundations.Nullstellensatz.RoughLabels.Cocycle

namespace GaussianFoundations.Nullstellensatz.Hensel
open Galois Set Filter Topology Equiv

variable {K L : Lin} [Tensor K] [Complete K] [Tensor L] [Complete L] {Γ G : Type} [Group Γ] [TopologicalSpace Γ] [Group G] [MetricSpace G]
  [IsTopologicalGroup G] [MeasurableSpace G] [BorelSpace G] [CompactSpace G] {S : Set Site} {g : Perm Site}

def Acts (ρ : Action Γ L) (u : Label L G) (φ : Γ → G) : Prop := ∀ γ, u.image (ρ γ).toEmb = u.map (· * (φ γ)⁻¹)

omit [Complete L] in
theorem Acts.copy {ρ : Action Γ L} {u : Label L G} {φ} (h : Acts ρ u φ) (g) : Acts ρ (u.image (perm g)) φ := fun γ => by
  rw [Label.image_perm, h, Label.image_map]

theorem nonempty_closure (rich : Rich K) : Nonempty (Closure K) :=
  let ⟨L, _, _, j, h, _, ⟨Γ, _, _, _, _, _, ρ, f, e, _⟩, _⟩ := theorem_1 K rich
  ⟨⟨⟨L, j⟩, h, Γ, ρ, f, e⟩⟩

variable (C : Closure K)

theorem topHasPackingsAndExchange_fixed (rich : Rich K) : C.ρ.fixed.Rich := C.fixed ▸ rich.image C.j

theorem exists_galExt : ∃ E : GalExt C.ρ.fixed ⊤ C.Γ, ∀ {ι : Type} [Finite ι] (g) (X : C.Ω.Sub ι), E g X = C.ρ g X :=
  C.ρ.exists_galExt C.faithful (.id _) (by ext; simp) (by ext; simp)

theorem exists_acts (rich : Rich K) (φ : C.Γ →ₜ* G) : ∃ u, Acts C.ρ u φ := by
  obtain ⟨E, e⟩ := exists_galExt C
  have : CompactSpace φ.toMonoidHom.range := isCompact_iff_compactSpace.1 (isCompact_range φ.continuous)
  obtain ⟨F, E', -, k⟩ := (E.facts (topHasPackingsAndExchange_fixed C rich)).quotient φ.toMonoidHom.rangeRestrict (φ.continuous.subtype_mk _)
    φ.toMonoidHom.rangeRestrict_surjective
  obtain ⟨u, _, -, n⟩ := (Theory.out C.Ω).exists_normal E' (topHasPackingsAndExchange_fixed C rich) countable_empty
  refine ⟨u.map Subtype.val measurable_subtype_coe, fun γ => Label.ext fun V m => ?_⟩
  rw [Label.map_map, Label.image_apply, u.map_apply m, u.map_apply m]
  exact (e ..).symm.trans ((k γ (n.mem _)).symm.trans (n.normal _ (measurable_subtype_coe m)))

variable {C}

theorem Acts.exists_cocycle {u : Label C.Ω G} {φ} (h : Acts C.ρ u φ) (o : u.In (On S)) (n : S.Countable) (d : Disjoint S (g '' S)) :
    ∃ c : Label K G, c.IsCocycle S g ∧ u.Solves (c.image C.j.toEmb) S g := by
  have fix γ : (u * (u.image (perm g))⁻¹).image (C.ρ γ).toEmb = u * (u.image (perm g))⁻¹ := by
    obtain ⟨w, a, b⟩ := (o.commute (o.copy g) d).exists_joint
    rw [Label.image_mul, Label.image_inv, h, h.copy, ← b, ← a]; simp [mul_assoc]
  obtain ⟨c, e⟩ := Label.exists_image (u := u * (u.image (perm g))⁻¹) C.j.toEmb fun V =>
    C.j.range_apply.1 (C.fixed ▸ C.ρ.fixed_apply.2 fun γ => congrArg (· V) (fix γ))
  have s := (Label.solves_iff d).2 ⟨o, e.symm⟩
  exact ⟨c, .of_image _ (s.isCocycle n d), s⟩

variable (C) in
theorem exists_solution (rich : Rich K) {c : Label K G} (x : c.IsCocycle S g) :
    ∃ (u : Label C.Ω G) (φ : C.Γ →ₜ* G), u.Solves (c.image C.j.toEmb) S g ∧ Acts C.ρ u φ :=
  let ⟨u, _, s, _⟩ := theorem_C rich C.largest x
  let ⟨φ, k, h⟩ := s.exists_hom x.countable x.disjoint C.ρ (topHasPackingsAndExchange_fixed C rich).packings fun _ => C.fixed ▸ C.j.range_self _
  ⟨u, ⟨φ, k⟩, s, h⟩

def conj (φ : Γ →ₜ* G) (y : G) : Γ →ₜ* G := ⟨.mk' (fun γ => y⁻¹ * φ γ * y) (by simp [mul_assoc]), (continuous_const.mul φ.continuous).mul continuous_const⟩

omit [MeasurableSpace G] [BorelSpace G] [CompactSpace G] in
@[simp] theorem conj_apply (φ : Γ →ₜ* G) (y γ) : conj φ y γ = y⁻¹ * φ γ * y := rfl

omit [Complete L] in
theorem solves_extend {u c : Label L G} {S' g'} (s : u.Solves c S g) (m : Rough.Maps 1 S g S' g') : u.Solves c S' g' :=
  ⟨s.1.subset fun s k => (m s k).1, s.1.congr (g := g) (h := g') (fun s k => (m s k).2) ▸ s.2⟩

theorem exists_near {ι : Type} [Finite ι] (X : C.Ω.Sub ι) : ∃ γ Y, dist X (C.j Y) ≤ 2 * dist X (C.ρ γ X) := by
  obtain ⟨γ, -, max⟩ := isCompact_univ.exists_isMaxOn univ_nonempty ((continuous_const (y := X)).dist (C.ρ.continuous X)).continuousOn
  obtain ⟨Y, m, l⟩ := C.ρ.near_fixed (isMaxOn_univ_iff.1 max)
  obtain ⟨Y, rfl⟩ := C.j.range_apply.1 (C.fixed ▸ m)
  exact ⟨γ, Y, l⟩

end GaussianFoundations.Nullstellensatz.Hensel
