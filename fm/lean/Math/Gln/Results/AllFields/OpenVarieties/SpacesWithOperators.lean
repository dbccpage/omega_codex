import Gln.Results.AllFields.Constituents.Defs
import Gln.Results.AllFields.WeightFiltration.OperatorMatrices
import Gln.Results.Clauses.NumberFields.HasseWeilTransport.Main

set_option autoImplicit false

noncomputable section

open NumberField AlgebraicGeometry CategoryTheory

namespace MainClauses.ArithmeticGeometry.FiniteType.Along

open Mixed (OperatorSpace IsSeparatedOfFiniteType relative)

section

variable {G G' K : Type} [Group G] [Group G'] [Field K] (θ : G ≃* G')

def along (A : OperatorSpace G' K) : OperatorSpace G K := ⟨A.V, fun g => A.act (θ g)⟩

theorem exists_along (T : OperatorSpace G K) : ∃ T', along θ T' = T :=
  ⟨along θ.symm T, congrArg (OperatorSpace.mk T.V) (funext fun g => congrArg T.act (θ.symm_apply_apply g))⟩

theorem exists_comp {H : Type} [Group H] (R : G →* H) : ∃ ρ : G' →* H, ρ.comp θ.toMonoidHom = R :=
  ⟨R.comp θ.symm.toMonoidHom, MonoidHom.ext fun g => congrArg R (θ.symm_apply_apply g)⟩

theorem quotient_iff {A T : OperatorSpace G' K} {W W' : Submodule K A.V} : A.IsQuotient T W W' ↔ (along θ A).IsQuotient (along θ T) W W' :=
  exists_congr fun _ => and_congr_right' (and_congr_right' θ.surjective.forall)

theorem filtration_iff {A : OperatorSpace G' K} {P Q} (h : ∀ w T, P w T ↔ Q w (along θ T)) (W : ℤ → Submodule K A.V) : A.IsFiltration P W ↔ (along θ A).IsFiltration Q W :=
  and_congr_right' (and_congr_right' (forall_congr' fun w => ⟨fun ⟨T, q, p⟩ => ⟨_, (quotient_iff θ).1 q, (h w T).1 p⟩, fun ⟨T, q, p⟩ => by
    obtain ⟨T, rfl⟩ := exists_along θ T
    exact ⟨T, (quotient_iff θ).2 q, (h w T).2 p⟩⟩))

variable {ℓ r : ℕ} [Fact ℓ.Prime]

theorem matrix_iff {A : OperatorSpace G' ℚ_[ℓ]} {ρ : G' →* GL (Fin r) (PadicAlgCl ℓ)} : A.HasMatrix ρ ↔ (along θ A).HasMatrix (ρ.comp θ.toMonoidHom) :=
  exists_congr fun _ => θ.surjective.forall

variable {A B : OperatorSpace G ℚ_[ℓ]} {ρ : G →* GL (Fin r) (PadicAlgCl ℓ)}

theorem matrix_of_iso (h : A.Iso B) (m : A.HasMatrix ρ) : B.HasMatrix ρ := by
  obtain ⟨e, he⟩ := h
  obtain ⟨b, hb⟩ := m
  replace he (g x) : B.act g (e x) = e (A.act g x) := (he g x).symm
  refine ⟨b.map e, fun g => (hb g).trans (congrArg (Matrix.map · _) (Matrix.ext fun i j => ?_))⟩
  simp [LinearMap.toMatrix_apply, he]

theorem eq_one (m : A.HasMatrix ρ) {g : G} (h : A.act g = 1) : ρ g = 1 := by
  obtain ⟨b, hb⟩ := m
  refine Units.ext ((hb g).trans ?_)
  rw [h]
  exact Mixed.Gr.mat_id b

theorem continuous [TopologicalSpace G] [ContinuousInv G] (m : A.HasMatrix ρ) : (∃ (n : ℕ) (τ : G →* GL (Fin n) (PadicAlgCl ℓ)), A.HasMatrix τ ∧ Continuous τ) → Continuous ρ :=
  fun ⟨_, _, h, c⟩ => (Mixed.Gr.isImage ⟨⊤, ⊥, .id, Submodule.map_id _, top_inf_eq _, fun _ _ _ => ⟨trivial, rfl⟩⟩ h m).continuous c

end

variable {F : Type} [Field F] {k : CharactersWithLocalConditions.Fld} (σ : k ≃+* F) {X : Scheme.{0}} {f : X ⟶ Spec (.of F)}

theorem toModel (h : IsSeparatedOfFiniteType f) : IsSeparatedOfFiniteType (Field.toModel f σ) :=
  haveI := Field.Geometry.isIso σ
  haveI := h.1
  haveI := h.2.1
  haveI := h.2.2
  ⟨inferInstanceAs (IsSeparated (f ≫ UnitarySimilitudeShimura.spectrumMap₂ σ.toRingHom)), inferInstanceAs (LocallyOfFiniteType (f ≫ UnitarySimilitudeShimura.spectrumMap₂ σ.toRingHom)),
    inferInstanceAs (QuasiCompact (f ≫ UnitarySimilitudeShimura.spectrumMap₂ σ.toRingHom))⟩

variable {σ} in
theorem model_iso (move : St_Move) {θ} (t : Field.IsChart σ θ) (U : X.Opens) (ℓ : ℕ) [Fact ℓ.Prime] (i : ℕ) :
    (along θ (cohomology f U ℓ i)).Iso (relative (Field.toModel f σ) U ℓ i) := move F k σ θ t X f U ℓ i

end MainClauses.ArithmeticGeometry.FiniteType.Along
