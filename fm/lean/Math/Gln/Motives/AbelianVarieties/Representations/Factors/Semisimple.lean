import Gln.Motives.AbelianVarieties.Weights.Representation.Semisimple
import Gln.Motives.AbelianVarieties.Weights.SatoTate.BaseChange

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace AutomorphicGLn.Factors
open Module Function Weights.Rep Representation

variable {k G V W : Type} [Field k] [Group G] [AddCommGroup V] [Module k V] [AddCommGroup W] [Module k W]
  {ρ : Representation k G V} {τ : Representation k G W}

def incl (A : Subrepresentation ρ) : A.toRepresentation.IntertwiningMap ρ := ⟨A.toSubmodule.subtype, fun _ => rfl⟩

theorem exists_retract (h : τ.IsSemisimpleRepresentation) {f : ρ.IntertwiningMap τ} (inj : Injective f) :
    ∃ g : τ.IntertwiningMap ρ, ∀ v, g (f v) = v := by
  have := (isSemisimpleRepresentation_iff_isSemisimpleModule_asModule τ).1 h
  obtain ⟨g, e⟩ := IsSemisimpleModule.extension_property (IntertwiningMap.equivLinearMapAsModule ρ τ f) inj .id
  exact ⟨(IntertwiningMap.equivLinearMapAsModule τ ρ).symm g, LinearMap.congr_fun e⟩

def equivOfIsCompl {A B : Subrepresentation ρ} (h : IsCompl A B) : (A.toRepresentation.prod B.toRepresentation).Equiv ρ :=
  .mk (Submodule.prodEquivOfIsCompl _ _ (.of_eq (congrArg Subrepresentation.toSubmodule h.inf_eq_bot)
    (congrArg Subrepresentation.toSubmodule h.sup_eq_top))) fun g => LinearMap.ext fun x => (map_add (ρ g) x.1.1 x.2.1).symm

theorem semisimple_twist (h : ρ.IsSemisimpleRepresentation) (φ : G →* k) : (twist ρ φ).IsSemisimpleRepresentation := by
  have e (A : Submodule k V) (g v) : twist ρ φ g v ∈ A ↔ ρ g v ∈ A := A.smul_mem_iff ((Group.isUnit g).map φ).ne_zero
  simpa only [AbelianMotives.ChevalleyTensorSemisimple.semisimple_iff, e] using h

theorem semisimple_of_subgroup [CharZero k] (N : Subgroup G) [N.FiniteIndex]
    (h : IsSemisimpleRepresentation (ρ.comp N.subtype)) : ρ.IsSemisimpleRepresentation := by
  have := Fintype.ofFinite (G ⧸ N)
  refine AbelianMotives.ChevalleyTensorSemisimple.semisimple_iff.2 fun A hA => ?_
  obtain ⟨r, hr⟩ := exists_retract h (f := incl (ρ := ρ.comp N.subtype) ⟨A, fun g => hA g⟩) Subtype.val_injective
  let F (g : G) : End k V := ρ g ∘ₗ A.subtype ∘ₗ r.toLinearMap ∘ₗ ρ g⁻¹
  have out (g : G) : F (g : G ⧸ N).out = F g := by
    obtain ⟨n, e⟩ := QuotientGroup.mk_out_eq_mul N g
    ext v
    have : (r (ρ n.1⁻¹ (ρ g⁻¹ v))).1 = ρ n.1⁻¹ (r (ρ g⁻¹ v)) := congrArg Subtype.val (r.isIntertwining _ _ n⁻¹ _)
    simp [F, e, this]
  let P : End k V := (Fintype.card (G ⧸ N) : k)⁻¹ • ∑ q : G ⧸ N, F q.out
  have proj : LinearMap.IsProj A P := by
    refine ⟨fun v => A.smul_mem _ ?_, fun v hv => ?_⟩
    · rw [LinearMap.sum_apply]; exact sum_mem fun q _ => hA _ _ (r _).2
    have fix (g : G) : F g v = v := (congrArg (ρ g ·.1) (hr ⟨ρ g⁻¹ v, hA _ _ hv⟩)).trans (by simp)
    simp [P, fix, ← Nat.cast_smul_eq_nsmul k]
  have comm (g v) : P (ρ g v) = ρ g (P v) := by
    simp only [P, LinearMap.smul_apply, LinearMap.sum_apply, map_smul, map_sum]
    refine congrArg _ (Fintype.sum_equiv (MulAction.toPerm g) _ _ fun q => ?_).symm
    obtain ⟨a, rfl⟩ := QuotientGroup.mk_surjective q
    change _ = F (↑(g * a) : G ⧸ N).out _
    rw [out, out]; simp [F]
  exact ⟨P.ker, fun g v (e : P v = 0) => by simp [comm, e], proj.isCompl⟩

variable [FiniteDimensional k V] [FiniteDimensional k W]

theorem semisimple_of_separates (h : ∀ v ≠ 0, ∃ (W : Type) (_ : AddCommGroup W) (_ : Module k W)
    (τ : Representation k G W) (f : ρ.IntertwiningMap τ), τ.IsSemisimpleRepresentation ∧ f v ≠ 0) :
    ρ.IsSemisimpleRepresentation := by
  have : IsArtinian (MonoidAlgebra k G) ρ.asModule := isArtinian_of_tower k inferInstance
  rw [isSemisimpleRepresentation_iff_isSemisimpleModule_asModule, IsArtinian.isSemisimpleModule_iff_jacobson, eq_bot_iff]
  intro v hv
  by_contra ne
  obtain ⟨W, _, _, τ, f, ss, n⟩ := h v ne
  have := (isSemisimpleRepresentation_iff_isSemisimpleModule_asModule τ).1 ss
  have := Module.le_comap_jacobson (IntertwiningMap.equivLinearMapAsModule ρ τ f) hv
  rw [IsSemisimpleModule.jacobson_eq_bot] at this
  exact n this

theorem eigs_equiv (e : ρ.Equiv τ) (g : G) : eigs (ρ g) = eigs (τ g) := by
  rw [eigs, ← e.toLinearEquiv.charpoly_conj, e.conj_apply_self]; rfl

theorem eigs_conj [IsAlgClosed k] [CharZero k] (g h : G) : eigs (ρ (h * g * h⁻¹)) = eigs (ρ g) :=
  eigs_eq fun j => by rw [conj_pow, char_conj, character_pow]

theorem eigs_prod (g : G) : eigs (ρ.prod τ g) = eigs (ρ g) + eigs (τ g) :=
  (congrArg _ (LinearMap.charpoly_prodMap (ρ g) (τ g))).trans
    (Polynomial.roots_mul ((ρ g).charpoly_monic.mul (τ g).charpoly_monic).ne_zero)

theorem mem_eigs {f : End k V} {z : k} : z ∈ eigs f ↔ ∃ v ≠ 0, f v = z • v := by
  rw [eigs, Polynomial.mem_roots f.charpoly_monic.ne_zero, ← End.hasEigenvalue_iff_isRoot_charpoly, End.hasEigenvalue_iff,
    Submodule.ne_bot_iff]
  simp [and_comm]

theorem eigs_subset {f : ρ.IntertwiningMap τ} (inj : Injective f) (g : G) : eigs (ρ g) ⊆ eigs (τ g) := fun z h => by
  obtain ⟨v, ne, e⟩ := mem_eigs.1 h
  exact mem_eigs.2 ⟨f v, (map_ne_zero_iff f inj).2 ne, by rw [← f.isIntertwining, e, map_smul]⟩

end AutomorphicGLn.Factors
