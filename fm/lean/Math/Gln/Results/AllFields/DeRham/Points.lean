import Gln.Results.AllFields.DeRham.PeriodSheafDefs
import Gln.Reciprocity.AllWeights.Schemes.IntegralModels.ProjectiveSpaceSmooth

set_option autoImplicit false

noncomputable section

open CategoryTheory AlgebraicGeometry Limits PadicHodge PerfectRingCohomology Function ReciprocityAllWeights.EtaleCohomologyOfVarieties ReciprocityAllWeights.EtaleCohomologyOfVarieties.DeRhamComparison

namespace MainClauses.ArithmeticGeometry.Mixed.Dr

variable {p : ℕ} [Fact p.Prime] {X Z : Scheme.{0}} {f : X ⟶ Spec (.of ℤ_[p])} {T : Set X} {i : Z ⟶ X}

theorem generic {A : Type} [CommRing A] {x : Spec (.of A) ⟶ X} {o : ℤ_[p] →+* A} (h : x ≫ f = Spec.map (CommRingCat.ofHom o))
    {q : PrimeSpectrum A} (hq : (p : A) ∉ q.asIdeal) : (p : ℤ_[p]) ∉ (f (x q)).asIdeal := by
  rw [← Scheme.Hom.comp_apply x f q, h]
  exact fun e => hq (map_natCast o p ▸ e)

theorem in_iff (ker : St_Kernel p) (h : Cuts f T i) (c : PerfectTestObject p) (x : (padicSchemePoints f).h.obj c) :
    GenericFibreMapsInto p T x.1 ↔ ∃ y : Spec (.of c.A) ⟶ Z, y ≫ i = x.1 := by
  have := h.1
  constructor
  · intro hx
    obtain ⟨𝔞, ha, hb⟩ := exists_ideal i x.1
    obtain ⟨y, hy⟩ := (hb c.A (RingHom.id _)).2 fun a m =>
      ker.reduced c a fun q hq => (ha q).1 ((h.2 _ (generic x.2 hq)).1 (hx q hq)) m
    exact ⟨y, by rwa [CommRingCat.ofHom_id, Spec.map_id, Category.id_comp] at hy⟩
  · rintro ⟨y, hy⟩ q hq
    exact (h.2 _ (generic x.2 hq)).2 ⟨y q, by rw [← hy]; exact (Scheme.Hom.comp_apply y i q).symm⟩

theorem points (p : ℕ) [Fact p.Prime] (ker : St_Kernel p) : St_Points p := by
  intro X Z f T i h
  have := h.1
  have ex (c : PerfectTestObject p) (x : (inside f T).pts.h.obj c) : ∃ y : (padicSchemePoints (i ≫ f)).h.obj c, y.1 ≫ i = x.1.1 := by
    obtain ⟨y, hy⟩ := (in_iff ker h c x.1).1 x.2
    exact ⟨⟨y, by rw [← Category.assoc, hy]; exact x.1.2⟩, hy⟩
  choose w hw using ex
  have ext (c : PerfectTestObject p) (y y' : (padicSchemePoints (i ≫ f)).h.obj c) (e : y.1 ≫ i = y'.1 ≫ i) : y = y' := Subtype.ext ((cancel_mono i).1 e)
  refine ⟨⟨⟨fun c => TypeCat.ofHom (w c), fun c c' u => ?_⟩, fun g c x => ext _ _ _ ((hw _ _).trans (hw c x).symm)⟩,
    fun c => ⟨fun x x' e => ?_, fun y => ?_⟩⟩
  · ext x
    refine ext c' _ _ ((hw _ _).trans ?_)
    exact (congrArg (fun s => Spec.map (CommRingCat.ofHom u.g) ≫ s) (hw c x).symm).trans (Category.assoc _ _ _).symm
  · exact Subtype.ext (Subtype.ext ((hw c x).symm.trans ((congrArg (fun s : (padicSchemePoints (i ≫ f)).h.obj c => s.1 ≫ i) e).trans (hw c x'))))
  · let x : (padicSchemePoints f).h.obj c := ⟨y.1 ≫ i, (Category.assoc _ _ _).trans y.2⟩
    exact ⟨⟨x, (in_iff ker h c x).2 ⟨y.1, rfl⟩⟩, ext c _ _ (hw _ _)⟩

end MainClauses.ArithmeticGeometry.Mixed.Dr
