import Gln.Reciprocity.FontaineMazur.Automorphy.NumberFields.Statement
import Gln.Reciprocity.FontaineMazur.Automorphy.CMFields.InfinitePlaces.BaseChange
import Gln.Reciprocity.FontaineMazur.Automorphy.Weights.TensorProduct

open NumberField Filter

namespace FontaineMazurTheory.Automorphy.EveryField

open Completion CMFields

theorem bind_map_sum {ι κ α : Type} [Fintype ι] [Fintype κ] (f : α → α → α) (A : ι → Multiset α) (B : κ → Multiset α) :
    ((∑ i, A i).bind fun a => (∑ j, B j).map (f a)) = ∑ i, ∑ j, (A i).bind fun a => (B j).map (f a) := by
  refine (map_sum (⟨⟨(·.bind _), rfl⟩, fun _ _ => Multiset.add_bind ..⟩ : Multiset α →+ Multiset α) A _).trans (Fintype.sum_congr _ _ fun i => ?_)
  exact map_sum (⟨⟨fun s => (A i).bind fun a => s.map (f a), by simp⟩, by simp⟩ : Multiset α →+ Multiset α) B _

section

variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]

def HasForms (Z : Completion.System F) (A : (F →+* ℂ) → Multiset ℂ) : Prop :=
  ∃ (ι : Type) (_ : Fintype ι) (f : ι → RamanujanSelberg.Form F) (Y : ι → Completion.System F) (B : ι → (F →+* ℂ) → Multiset ℂ),
    (∀ᶠ v in cofinite, Z v = ∑ i, Y i v) ∧ (∀ φ, A φ = ∑ i, B i φ) ∧ (∀ i, ∀ᶠ v in cofinite, RamanujanSelberg.Sat v (f i).φ (Y i v)) ∧
    ∀ i φ, RamanujanSelberg.HasInfinitesimalCharacter φ (f i).φ (B i φ)

namespace HasForms

variable {Z Z' : Completion.System F} {A A' : (F →+* ℂ) → Multiset ℂ}

theorem congr (h : HasForms Z A) (finite : ∀ᶠ v in cofinite, Z' v = Z v) (infinite : ∀ φ, A' φ = A φ) : HasForms Z' A' :=
  have ⟨ι, _, f, Y, B, eq, eq', rest⟩ := h
  ⟨ι, _, f, Y, B, EventuallyEq.trans finite eq, fun φ => (infinite φ).trans (eq' φ), rest⟩

theorem of_isobaric {S : RamanujanSelberg.RealIsobaricSum F} (unitary : S.Unitary) (sat : ∀ᶠ v in cofinite, S.HasIsobaricSatakeParameters v (Z v)) (inf : ∀ φ, S.HasIsobaricInfinitesimalCharacter φ (A φ)) : HasForms Z A := by
  obtain ⟨Y, hY⟩ := skolem.1 sat
  choose B hB eq using inf
  exact ⟨_, inferInstance, S.f, fun i v => Y v i, fun i φ => B φ i, hY.mono fun v k => by simp [k.2, unitary _], fun φ => by simp [eq, unitary _],
    fun i => hY.mono fun v k => k.1 i, fun i φ => hB φ i⟩

theorem sum {κ : Type} [Fintype κ] {Z : κ → Completion.System F} {A : κ → (F →+* ℂ) → Multiset ℂ} (h : ∀ k, HasForms (Z k) (A k)) :
    HasForms (fun v => ∑ k, Z k v) fun φ => ∑ k, A k φ := by
  choose ι _ f Y B eq eq' sat inf using h
  exact ⟨Σ k, ι k, inferInstance, fun i => f i.1 i.2, fun i => Y i.1 i.2, fun i => B i.1 i.2,
    (eventually_all.2 eq).mono fun v k => by simp only [k, Fintype.sum_sigma], fun φ => by simp only [eq', Fintype.sum_sigma],
    fun i => sat i.1 i.2, fun i => inf i.1 i.2⟩

theorem mul (h : HasForms Z A) (h' : HasForms Z' A') (tensor : SolubleTowers.TensorProductWithTemperedFactor F) (unit : ∀ᶠ v in cofinite, ∀ z ∈ Z v, ‖z‖ = 1) :
    HasForms (product Z Z') fun φ => Weights.sums (A φ) (A' φ) := by
  obtain ⟨ι, _, f, Y, B, finite, infinite, sat, inf⟩ := h
  obtain ⟨κ, _, f', Y', B', finite', infinite', sat', inf'⟩ := h'
  have each (i j) : HasForms (product (Y i) (Y' j)) fun φ => Weights.sums (B i φ) (B' j φ) := by
    obtain ⟨S, -, unitary, satS, isobaricInfChar⟩ := tensor (f i) (f' j) <| ((sat i).and (finite.and unit)).mono fun v ⟨k, eq, unit⟩ =>
      ⟨_, k, fun z mem => unit z (eq ▸ Multiset.mem_sum.2 ⟨i, Finset.mem_univ i, mem⟩)⟩
    exact of_isobaric unitary (((sat i).and (sat' j)).mono fun v k => satS v _ _ k.1 k.2) fun φ => isobaricInfChar φ _ _ (inf i φ) (inf' j φ)
  refine (sum fun i => sum (each i)).congr ((finite.and finite').mono fun v k => ?_) fun φ => ?_
  · rw [product, k.1, k.2]; exact bind_map_sum ..
  · rw [infinite, infinite']; exact bind_map_sum ..

theorem baseChange (h : HasForms Z A) (change : RamanujanSelberg.BaseChangeExists F E) : HasForms (baseChangeTo E Z) fun φ => A (φ.comp (algebraMap F E)) := by
  obtain ⟨ι, _, f, Y, B, finite, infinite, sat, inf⟩ := h
  have below {P : Place F → Prop} (h : ∀ᶠ v in cofinite, P v) : ∀ᶠ u : Place E in cofinite, P (u.under (𝓞 F)) :=
    (tendsto_residueChar.eventually (eventually_above h)).mono fun u k => k _ u.residueChar_under
  have each (i) : HasForms (baseChangeTo E (Y i)) fun φ => B i (φ.comp (algebraMap F E)) :=
    have ⟨_, _, unitary, satS, isobaricInfChar⟩ := change (f i)
    of_isobaric unitary ((below (sat i)).mono fun u => satS u _) fun φ => isobaricInfChar φ _ (inf i _)
  exact (sum each).congr ((below finite).mono fun u k => by rw [baseChangeTo, k]; exact map_finset_sum ..) fun φ => infinite _

end HasForms

end

variable {F : CharactersWithLocalConditions.Fld} [NumberField F] {Z : Completion.System F} {A : (F →+* ℂ) → Multiset ℂ}

theorem hasForms_of_hasSatake {π : AutomorphicRepresentationsGL.UC F} (h : ∀ᶠ v in cofinite, Equations.HasSatake v π.1.2 (Z v)) : HasForms Z π.1.2.inf := by
  obtain ⟨f, -, sat, inf⟩ := RamanujanSelberg.up F π
  exact ⟨Unit, inferInstance, fun _ => f, fun _ => Z, fun _ => π.1.2.inf, .of_forall fun _ => by simp, by simp,
    fun _ => h.mono fun v ⟨α, hecke, eq⟩ => by simpa only [(RamanujanSelberg.satakeLocalComponentProperties_holds F _ π.1.2 v).2.2.2 α hecke, eq] using sat v hecke.1, fun _ => inf⟩

theorem exists_cuspidal (f : RamanujanSelberg.Form F) :
    ∃ π : AutomorphicRepresentationsGL.UC F, (∀ v a, RamanujanSelberg.Sat v f.φ a → Equations.HasSatake v π.1.2 a) ∧ ∀ φ l, RamanujanSelberg.HasInfinitesimalCharacter φ f.φ l → π.1.2.inf φ = l := by
  obtain ⟨π, unit, link⟩ := RamanujanSelberg.down F f
  refine ⟨⟨⟨_, π⟩, f.pos, unit⟩, fun v a sat => ?_, link.2⟩
  obtain ⟨spherical, rfl⟩ := (RamanujanSelberg.linkedFormLocalComparison_holds RamanujanSelberg.hkL RamanujanSelberg.satakeLocalComponentProperties_holds F _ f.φ π v link).1 a sat
  obtain ⟨α, hecke⟩ := (RamanujanSelberg.satakeLocalComponentProperties_holds F _ π v).2.2.1.1 spherical
  exact ⟨α, hecke, ((RamanujanSelberg.satakeLocalComponentProperties_holds F _ π v).2.2.2 _ hecke).symm⟩

theorem HasForms.exists_areAttached {ℓ w : ℕ} [Fact ℓ.Prime] {σ : PadicAlgCl ℓ →+* ℂ} {τ : CharactersWithLocalConditions.G → PadicAlgCl ℓ} (h : HasForms Z A)
    (same : Matches σ w τ Z) : ∃ (n : ℕ) (π : Fin n → AutomorphicRepresentationsGL.UC F), AreAttached σ w τ π ∧ ∀ φ, A φ = ∑ i, (π i).1.2.inf φ := by
  obtain ⟨ι, _, f, Y, B, finite, infinite, sat, inf⟩ := h
  choose π satake character using fun i => exists_cuspidal (f i)
  have e := (Fintype.equivFin ι).symm
  exact ⟨_, fun i => π (e i), ⟨fun i => Y (e i), same.congr (finite.mono fun v k => k.trans (e.sum_comp (Y · v)).symm),
    fun i => (sat _).mono fun v => satake _ v _⟩, fun φ => (infinite φ).trans (Fintype.sum_equiv e _ _ fun i => character _ φ _ (inf _ φ)).symm⟩

end FontaineMazurTheory.Automorphy.EveryField
