import Gln.GaussianModel.SteinbergRankThree.ConstantExtension.PrimeTransport
import Gln.GaussianModel.SteinbergRankThree.Shimura.DecompositionGroups.ArtinPullback
import Gln.GaussianModel.SteinbergRankThree.Shimura.WeilGroup.ThetaCodeGraph

namespace SteinbergRankThree.Constants
open GaussianFoundations GaussianFoundations.Integers Maass Filter
open GaussianFoundations.Ideles (Place)

variable {L : Lin} [World L] [Sheaves L] [Places L] [Integers.Large L] {Θ : Integers.Theta L} {Z Z' : Flow} {N : Cover Θ Z} {F : Type} [Field F]
  [NumberField F] {div : Place F → L.Div} {A : Artin Z F}

theorem eventually_arithmetic (factors : Legs.Factors Θ.primes div) (fields : RayClassTheory.HasNumberFields Θ) (codes : ∀ n ≠ 0, Nonempty (RayClassTheory.IdeleCode div n)) :
    ∀ᶠ N in Legs.covers Θ, ∀ A : Artin N.1 F, A.IsTrue N.2 div → Arithmetic N.2 A div := by
  obtain ⟨M, t⟩ := fields
  have (n : ℕ) : ∀ᶠ N in Legs.covers Θ, n ≠ 0 → ∃ C : RayClassTheory.IdeleCode div n, ∀ d, N.2.field (C.A d) := eventually_imp_distrib_left.2 fun z => by
    obtain ⟨C⟩ := codes n z
    obtain ⟨Y, q, B, l, e⟩ := C.exists_lieCode
    obtain ⟨θ, -, c⟩ := l.exists_isCode factors
    exact (Legs.eventually_fieldOf_le c).mono fun N h => ⟨C, fun d => e d ▸ h (fieldOf_self _ _)⟩
  filter_upwards [eventually_countable_forall.2 this, Legs.eventually_le_covers M] with N h le A true
  exact ⟨factors, ⟨M, t, le⟩, fun z => (h _ z).imp fun C m d => ⟨m d, fun _ _ r => true.theta C.isThetaCode m r d⟩⟩

theorem index_comap (f : Z' →ₜ* Z) (onto pos) : (A.comap f onto pos).group.index = A.group.index := by
  rw [← A.group.index_comap_of_surjective (f := f.1) onto]
  exact congrArg _ (Subgroup.ext fun z => (Artin.mem_group _).trans (A.mem_group (z := f z)).symm)

namespace Arithmetic
variable (h : Arithmetic N A div)
include h

omit [Integers.Large L] in
theorem hasNumberFields : RayClassTheory.HasNumberFields Θ := h.fields.imp fun _ => And.left

omit [Integers.Large L] in
theorem nonempty_code (n) (z : n ≠ 0) : Nonempty (RayClassTheory.IdeleCode div n) := (h.codes z).nonempty

theorem isTrue (index : A.group.index = Module.finrank ℚ F) : A.IsTrue N div := by
  have H : Weil.HasCodes div N := fun _ z => (h.codes z).imp fun _ m d => (m d).1
  have true := H.isTrue h.factors h.hasNumberFields
  have le : A.rel ≤ (H.artin h.factors h.hasNumberFields).rel := fun (z, c) r =>
    H.mem_rel _ _ (A.pos_eq r) fun _ n => (h.codes n).imp fun _ m => ⟨fun d => (m d).1, fun d => (m d).2 z c r⟩
  generalize H.artin h.factors h.hasNumberFields = B at true le
  have ge : B.group ≤ A.group := Subgroup.relIndex_eq_one.1 <| by
    have := Subgroup.relIndex_mul_index (show A.group ≤ B.group from Subgroup.map_mono le)
    rwa [index, true.index, Nat.mul_eq_right Module.finrank_pos.ne'] at this
  have eq : A.rel = B.rel := le.antisymm fun (z, c) r => by
    obtain ⟨d, s⟩ := A.mem_group.1 (ge (B.mem_group.2 ⟨c, r⟩))
    rwa [B.unique r (le s)]
  cases A; cases B; subst eq; exact true

end Arithmetic
end SteinbergRankThree.Constants
