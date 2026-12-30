import Gln.GaussianModel.RankTwo.Automorphic.HeckeCharacters.Main
import Gln.GaussianModel.RankTwo.Automorphic.Covers.CyclicExtension
import Gln.GaussianModel.RankTwo.Automorphic.Covers.WeilGroup.Main

noncomputable section
namespace Automorphic
open GaussianFoundations GaussianFoundations.Integers GaussianFoundations.Places Filter RayClassTheory
open GaussianFoundations.Ideles (DegOne)
open Maass.Legs (Selects)
variable {τ : Maass.Scale} {L : Lin} [World L] [Sheaves L] [Places L] [Integers.Large L] {W : Maass.AllFields τ L} (Γ : Ground W)
  {F : Type} [Field F] [NumberField F] (i : F →+* Motives.Qbar) {d : ℕ} {t : Place F → ℂ}

class HasTempered : Prop where
  out {F G : Type} [Field F] [NumberField F] [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [MeasurableSpace G] [BorelSpace G]
    (V : Weil F G) {f} : IsChar 2 f → ∃ A : Tempered F, ∀ v, ∀ k : ℕ, f (V.Fr v ^ k) = A.α v ^ k + A.β v ^ k

def IsTrace (Θ : Integers.Theta L) (div : Place F → L.Div) (d : ℕ) (t : Place F → ℂ) : Prop :=
  ∃ (Z : Flow) (N : Cover Θ Z) (P : RayClassTheory.Part div N) (f : P.S → ℂ), IsChar d f ∧ ∀ᶠ v in cofinite, f (P.Fr v) = t v.1

variable {Γ i} in
theorem IsTrace.hecke (h : IsTrace Γ.Θ (primeDiv W i) d t) (ψ : Hecke F) :
    IsTrace Γ.Θ (primeDiv W i) (d + 1) (t + fun v => ψ.χ v.asIdeal) ∧ IsTrace Γ.Θ (primeDiv W i) d (t * fun v => ψ.χ v.asIdeal) := by
  obtain ⟨Z, N, P, f, h, e⟩ := h
  obtain ⟨Z', N', P', r, χ, -, mem, fr, k, e'⟩ := exists_part_hecke P ψ
  let q : P'.S →* P.S := .mk' (fun s => ⟨r s, (mem _).1 s.2⟩) (by simp)
  have c := h.comp q (.subtype_mk (by fun_prop) _)
  have same (v) : q (P'.Fr v) = P.Fr v := Subtype.ext (fr v)
  exact ⟨⟨_, _, P', _, c.add k, (e.and e').mono fun v h => by simp [same, h]⟩,
    _, _, P', _, mul_one d ▸ c.mul k, (e.and e').mono fun v h => by simp [same, h]⟩

def traces [HasTempered] : Traces F where
  Rep := IsTrace Γ.Θ (primeDiv W i)
  congr := fun ⟨Z, N, P, f, h, e⟩ k => ⟨Z, N, P, f, h, (e.and (degOne_iff.1 k)).mono fun _ h => h.1.trans h.2⟩
  add ψ h := (h.hecke ψ).1
  mul ψ h := (h.hecke ψ).2
  hecke ψ := by
    obtain ⟨Z, N, ⟨P⟩⟩ := exists_part Γ i
    obtain ⟨_, _, P, _, χ, -, -, -, h⟩ := exists_part_hecke P ψ
    exact ⟨_, _, P, χ, h⟩
  unit := fun ⟨_, _, P, _, h, e⟩ => by
    obtain ⟨G, _, _, _, _, _, V, q, -, -, -, fr⟩ := exists_weil P
    refine (V.exists_matches (h.comp q.toMonoidHom q.continuous)).imp fun ψ m => degOne_iff.2 ?_
    filter_upwards [e, fr, Subtype.val_injective.tendsto_cofinite.eventually m.2] with v e c m using e.symm.trans ((h.eq_of_isConj c).symm.trans m)
  tempered := fun ⟨_, _, P, _, h, e⟩ => by
    obtain ⟨G, _, _, _, _, _, V, q, -, -, -, fr⟩ := exists_weil P
    refine (HasTempered.out V (h.comp q.toMonoidHom q.continuous)).imp fun A k => degOne_iff.2 ?_
    filter_upwards [e, fr] with v e c using e.symm.trans ((h.eq_of_isConj c).symm.trans (by simpa using k v 1))

end Automorphic
