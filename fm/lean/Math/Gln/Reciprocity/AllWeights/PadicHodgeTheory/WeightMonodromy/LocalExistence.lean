import Gln.Reciprocity.AllWeights.PadicHodgeTheory.WeightMonodromy.Defs
import Gln.Reciprocity.AllWeights.PadicHodgeTheory.WeightMonodromy.ExtendedMatrices
import Gln.Reciprocity.AllWeights.PadicHodgeTheory.WeightMonodromy.InducedFrame
import Gln.Reciprocity.FontaineMazur.Automorphy.CMFields.PlacesOverEll.Existence
import Gln.Reciprocity.FontaineMazur.Local.Monodromy.Purity

noncomputable section

open PeriodRingTheory Matrix Filter Topology FontaineMazurTheory.Local FontaineMazurTheory.Local.Parameters.AtEll FontaineMazurTheory.Automorphy.CMFields FontaineMazurTheory.Automorphy.CMFields.Above

namespace ReciprocityAllWeights.EtaleCohomologyOfVarieties

variable {ℓ : ℕ} [Fact ℓ.Prime]

namespace Exists

variable {n : Type} [Fintype n] [DecidableEq n]

open FontaineMazurTheory.Local.Parameters Summand in
theorem exists_isFontaine_of_frame {r : ℕ} (x : WeilDeligneTheory.Pt) (e : CharactersWithLocalConditions.Qb →+* PadicAlgCl ℓ) (mem_iff : ∀ z : CharactersWithLocalConditions.Zb, z ∈ x.P ↔ ‖e z‖ < 1)
    {M : CharactersWithLocalConditions.G → Matrix (Fin r) (Fin r) (PadicAlgCl ℓ)} {R : GalK ℚ_[ℓ] →* Matrix n n (PadicAlgCl ℓ)} (F : Frame R)
    {p : Matrix (Fin r) n (PadicAlgCl ℓ)} {s : Matrix n (Fin r) (PadicAlgCl ℓ)} (one : p * s = 1)
    (hp : ∀ g, Periods.restrict e g ∈ CharactersWithLocalConditions.Gal x.k → p * R g = M (Periods.restrict e g) * p)
    (hs : ∀ g, Periods.restrict e g ∈ CharactersWithLocalConditions.Gal x.k → s * M (Periods.restrict e g) = R g * s) : ∃ V, IsFontaine x M V := by
  have := x.max
  have mem : (ℓ : CharactersWithLocalConditions.Zb) ∈ x.P := by
    obtain ⟨I, -, inside, iff⟩ := exists_ideal e
    exact (mem_iff _).2 ((iff _).1 inside)
  obtain ⟨lift, near, lifts, isWeil⟩ : ∃ lift : x.W →* GalK ℚ_[ℓ], Continuous lift ∧ (∀ φ, Periods.restrict e (lift φ) = φ) ∧
      ∀ {j} {φ : x.W}, IsFrobeniusPow x.P ℓ j φ.val → IsWeil j (lift φ) := by
    let 𝔓 : PrimeAbove CharactersWithLocalConditions.Qb ⟨ℓ, Fact.out⟩ := ⟨x.P, x.max, mem⟩
    let E : AtEll.Embedding ℓ 𝔓 := ⟨e, rfl, mem_iff⟩
    have le : x.W ≤ 𝔓.group := fun _ m => (WeilDeligneTheory.weilGroup_le_loc m).1
    exact ⟨E.lift.toMonoidHom.comp (Subgroup.inclusion le), E.continuous_lift.comp (continuous_inclusion le),
      fun _ => E.restrict_lift _, fun h => E.isWeil h⟩
  obtain ⟨B, small⟩ := exists_small_basis F.nonempty_basis.some (x.k.fixingSubgroup_isOpen.preimage (continuous_restrict e))
    ((CharactersWithLocalConditions.Gal x.k).comap (Periods.restrict e)).one_mem
  obtain ⟨b, X, Y, YX, injective, range, operator⟩ := exists_basis B (M := fun g => M (Periods.restrict e g)) one
    (fun g m => hp g (small g m)) fun g m => hs g (small g m)
  obtain ⟨keeps, mono⟩ := operator (monodromy ℓ n) (monodromy ℓ (Fin r)) B.N (monodromy_push s) fun v => by
    simpa only [pow_one] using B.monodromy_combine v 1
  have action {j} {φ : x.W} (h : IsFrobeniusPow x.P ℓ j φ.val) := operator (weilAction R j (lift φ))
    (weilAction (fun g => M (Periods.restrict e g)) j (lift φ)) (B.mat j (lift φ))
    (weilAction_push (hs _ (by rw [lifts φ]; exact (WeilDeligneTheory.weilGroup_le_loc φ.2).2)) j) fun v => B.weilAction_combine v (isWeil h)
  have mul {S T : Matrix n n (PadicAlgCl ℓ)} (h : X * (Y * T * X) = T * X) : Y * S * X * (Y * T * X) = Y * (S * T) * X := by
    rw [Matrix.mul_assoc, h]; simp only [Matrix.mul_assoc]
  obtain ⟨V, same, eq⟩ := WeilGroup.exists_weilDeligne x mem (fun j φ => Y * B.mat j (lift φ) * X) (Y * B.N * X)
    (fun j φ h => by
      obtain ⟨D, pair, -⟩ := B.exists_dual (w := 0) (ρ' := Monodromy.dual R 1) (by simp) (isWeil h)
      have inverse : (D.mat j (lift φ))ᵀ * B.mat j (lift φ) = 1 := by simpa using congrArg transpose pair
      exact .of_mul_eq_one_right (Y * (D.mat j (lift φ))ᵀ * X) (by rw [mul (action h).1, inverse, Matrix.mul_one, YX]))
    (fun i j φ ψ h h' => by rw [mul (action h').1, map_mul, B.mat_mul (isWeil h) (isWeil h')])
    (fun j φ h => by rw [mul (action h).1, mul keeps, B.shifts (isWeil h), Matrix.mul_smul, Matrix.smul_mul])
    (((near.tendsto' 1 1 (map_one _)).eventually_mem B.H.mem_nhds_one).mono fun φ m => by rw [B.mat_of_mem m, Matrix.mul_one, YX])
  refine ⟨V, e, B.H.toOpenSubgroup, value ℓ, b, mem_iff, small, injective, range, same ▸ mono, fun φ g j k h => ?_⟩
  obtain rfl := restrict_injective e (k.trans (lifts φ).symm)
  exact eq j φ h ▸ (action h).2

end Exists

theorem existenceIsLocal : ExistenceIsLocal := by
  rintro k _ ℓ _ r ρ v ⟨e, mem_iff, ⟨F⟩⟩
  classical
  let H : Subgroup (GalK ℚ_[ℓ]) := (CharactersWithLocalConditions.Gal k).comap (Periods.restrict e)
  have isOpen : IsOpen (H : Set (GalK ℚ_[ℓ])) := k.fixingSubgroup_isOpen.preimage (continuous_restrict e)
  have := Subgroup.quotient_finite_of_isOpen H isOpen
  have := Fintype.ofFinite (GalK ℚ_[ℓ] ⧸ H)
  have global := isExtended_matrixOf ρ
  have h : IsExtended H fun g => matrixOf ρ (Periods.restrict e g) :=
    ⟨fun g no => global.zero _ no, by simpa only [map_one] using global.one, fun a ha b hb => by
      simpa only [map_mul] using global.mul _ ha _ hb⟩
  obtain ⟨F'⟩ := nonempty_frame_induced isOpen h F
  exact Exists.exists_isFontaine_of_frame (WeilDeligneTheory.ptV k v) e mem_iff F' (h.onto_mul_into 1) (fun g m => h.onto_mul_induced m)
    fun g m => Exists.into_one_mul h m

end ReciprocityAllWeights.EtaleCohomologyOfVarieties
