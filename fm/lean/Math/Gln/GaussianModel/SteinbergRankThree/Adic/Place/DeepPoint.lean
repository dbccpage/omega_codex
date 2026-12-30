import Gln.GaussianModel.SteinbergRankThree.Adic.Place.ScalarExtension
import Gln.GaussianModel.SteinbergRankThree.Adic.Place.Padic
import Gln.GaussianModel.MaassForms.AdicConstants.Completion.Embedding

noncomputable section

namespace SteinbergRankThree.Place
open Filter GaussianFoundations.Galois Maass Maass.Adic Adic.Scalars Half
open GaussianFoundations hiding Admissible SizeLe
open GaussianFoundations.Motives (Qbar)
open scoped IntermediateField

variable {τ : Scale} {𝒱 : Ultrafilter ℕ} {L K : Lin} [World L] [Tensor K] (W : AllFields τ L)

theorem exists_numbers : ∃ s : Qbar →+* Scalars L, ∀ {F : Type} [Field F] [NumberField F] (j : F →+* Qbar) x, s (j x) = (W.wide j).scalars Admissible.const x := by
  have (c : Qbar) : NumberField ℚ⟮c⟯ := have := IntermediateField.adjoin.finiteDimensional (Algebra.IsIntegral.isIntegral (R := ℚ) c); {}
  obtain ⟨s, e⟩ : ∃ s : Qbar → Scalars L, ∀ {F : Type} [Field F] [NumberField F] (j : F →+* Qbar) x, s (j x) = (W.wide j).scalars Admissible.const x := by
    refine ⟨fun c => (W.wide (algebraMap ℚ⟮c⟯ Qbar)).scalars Admissible.const (IntermediateField.AdjoinSimple.gen ℚ c), fun {F} _ _ j x => Subtype.ext ?_⟩
    obtain ⟨f, e⟩ : ∃ f : ℚ⟮j x⟯ →+* F, j.comp f = algebraMap _ _ :=
      ⟨j.rangeRestrictFieldEquiv.symm.toRingHom.comp ((algebraMap ℚ⟮j x⟯ Qbar).codRestrict j.fieldRange fun y =>
        (IntermediateField.adjoin_simple_le_iff (K := j.toRatAlgHom.fieldRange)).2 ⟨x, rfl⟩ y.2), by ext; simp; rfl⟩
    have g : f (IntermediateField.AdjoinSimple.gen ℚ (j x)) = x := j.injective (RingHom.congr_fun e _)
    beta_reduce; rw [← e]
    exact (W.extends_wide j f _ (Admissible.const _)).symm.trans (congrArg (fun x => val ((W.wide j).scalars Admissible.const x)) g)
  refine ⟨.mk' ⟨⟨s, by simpa using e (Rat.castHom _) 1⟩, fun a b => ?_⟩ fun a b => ?_, e⟩ <;>
    obtain ⟨F, _, _, j, x, h⟩ := exists_field ![a, b] <;> obtain rfl : j (x 0) = a := h 0 <;> obtain rfl : j (x 1) = b := h 1
  · exact (congrArg s (j.map_mul ..).symm).trans (by simp only [e]; exact map_mul ..)
  · exact (congrArg s (j.map_add ..).symm).trans (by simp only [MonoidHom.coe_mk, OneHom.coe_mk, e]; exact map_add ..)

variable [Datum]

theorem hasSize_const {F : Type} [Field F] [NumberField F] (j : F →+* Qbar) (x : F) : HasSize W.rat ellSpot (val ((W.wide j).scalars Admissible.const x)) 0 :=
  ⟨(W.wide j).bdl_graph _ (Admissible.const x), 0, rfl, by simpa using! (W.wide j).deg_graph (.unit τ) (Admissible.const x) (SizeLe.const x)⟩

variable {W} {hat : Point (FieldUltrapower 𝒱 L) K} (deep : IsDeep W.rat hat)
include deep

theorem IsDeep.exists_numbers : ∃ s : Qbar →+* Scalars K, ∀ {F : Type} [Field F] [NumberField F] (j : F →+* Qbar) x,
    Reduces hat (fun _ => val ((W.wide j).scalars Admissible.const x)) (val (s (j x))) := by
  obtain ⟨s, e⟩ := Place.exists_numbers W
  have (c : Qbar) : ∃ g, Reduces hat (fun _ => val (s c)) g := by
    obtain ⟨F, _, _, j, x, h⟩ := exists_field fun _ : Unit => c
    rw [← h (), e]; exact deep.bounded (.of_forall fun _ => hasSize_const ..)
  choose g r using this
  refine ⟨Scalars.lift (.mk' ⟨⟨g, (r 1).unique (Reduces.one.congr (by simp))⟩, fun a b => (r _).unique (((r a).mul (r b)).congr (by simp))⟩
    fun a b => (r _).unique (((r a).add (r b)).congr (by simp))) fun c => ?_, fun j x => e j x ▸ r _⟩
  change On ∅ (g c).graph
  rw [← r c, ← ultralimit_graph]; exact hat.on (on_ultralimit (.of_forall fun _ => on_val _))

theorem IsDeep.exists_deep
    (sup : ∀ {α : Type} [Finite α] {X Y : L.Sub α}, Neutral X → Neutral Y → hat (udiag 𝒱 L (X ⊔ Y)) = hat (udiag 𝒱 L X) ⊔ hat (udiag 𝒱 L Y)) :
    ∃ (_ : AdicAction (τ.outer 𝒱) K) (D : Deep W 𝒱 K), D.hat = hat := by
  obtain ⟨𝒜, rational⟩ := deep.exists_padic
  obtain ⟨s, const⟩ := deep.exists_numbers
  let _ := (𝒜.scalars bounded_scalar).toAlgebra
  obtain ⟨e, num, selects⟩ := exists_embedding s
  obtain ⟨A, pure⟩ := Place.exists_extend 𝒜 e.toRingHom e.commutes
  refine ⟨A, ⟨deep.free, hat, sup, num, fun {F} _ _ j ι R a l h => ?_⟩, rfl⟩
  obtain ⟨𝕜, m⟩ : ∃ 𝕜 : Coef, ∀ x, num (j x) ∈ 𝕜 := by
    let b := Module.finBasis ℚ F
    refine (Coef.exists_subset (Set.finite_range fun t => num (j (b t)))).imp fun 𝕜 m x => ?_
    rw [← b.sum_repr x]; simp only [map_sum, Rat.smul_def, map_mul, map_ratCast]
    exact sum_mem fun t _ => mul_mem (SubfieldClass.ratCast_mem ..) (m ⟨t, rfl⟩)
  have eq {ι : τ.outer 𝒱 → Type} (R : Chart ι) {a : ∀ i, Matrix (ι i) (ι i) 𝕜.field} (h : Bounded a) :
      (adic K 𝕜).act (R.kernel a) = ordMap K R fun i => (a i).map (algebraMap 𝕜.field Cl) :=
    .symm <| (ite_eq_left (.of_bounded h)).trans (congrArg _ (R.kernel_map a (fun _ => algebraMap 𝕜.field Cl) fun _ => map_zero _))
  let f := (num.comp j).codRestrict 𝕜.field m
  have := reduces_of_rational (ℓ := ℓ) (f := f) (𝓜 := (W.wide j).toMatrices) (hat := hat) (𝓑 := adic K 𝕜) deep.free (fun R c a l h => ?_) R l h
  · rw [eq R (a := fun i => (a i).map f) h] at this
    rw [ultralimit_graph]; exact this
  rw [eq R (h.smul_map _)]
  refine (pure R (num (j c)) h).symm ▸ (?_ : Reduces hat _ (val (e (num (j c))) * _))
  rw [selects]
  refine ((const j c).mul (rational R h l (by simp [Near, BoundedBy, Real.exp_nonneg]))).congr fun m => ?_
  rw [levels, ← W.extends_rat j (algebraMap ℚ F) _ (l m)]; exact ((W.wide j).act_scalar_smul _ (Admissible.const c) ((l m).map _)).symm

end SteinbergRankThree.Place
