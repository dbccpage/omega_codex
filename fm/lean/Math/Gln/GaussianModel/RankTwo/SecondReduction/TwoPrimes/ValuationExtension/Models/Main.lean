import Gln.GaussianModel.RankTwo.Descent.TowerBound
import Gln.GaussianModel.RankTwo.SecondReduction.TwoPrimes.ValuationExtension.Models.RetractedModel

noncomputable section
namespace RankTwoForms.Congruence.Join
open GaussianFoundations GaussianFoundations.Galois Maass Lin.Sub Descent
variable {Ω k k' k₁ k₂ k₃ K : Lin} [Tensor Ω] [Complete Ω] [Tensor k] [Tensor k'] [Tensor K] {S : GenericSurface Ω} {F R : Coeff S}

theorem exists_emb_of_comp (x : Point k k') (y : Point k' K) (f : SitedFieldEmbedding k K) (h : ∀ ⦃ι : Type⦄ [Finite ι] (X : k.Sub ι), y (x X) = f X) :
    ∃ f : SitedFieldEmbedding k k', x = f.toPoint :=
  ⟨x.toSitedFieldEmbedding fun _ _ X Y => by simpa only [h, ← Hom.map_sup, f.rk_eq] using y.rk_sup_le (x X) (x Y), Point.ext fun _ _ _ => by simp⟩

theorem exists_point_into (x : Point K k) (e : SitedFieldEmbedding k' k) (h : ∀ ⦃ι : Type⦄ [Finite ι] (X : K.Sub ι), ∃ Z, e Z = x X) : ∃ y : Point K k', x = e.toPoint.comp y := by
  choose y h using h
  have i {ι : Type} [Finite ι] {X Y : k'.Sub ι} (h : e X = e Y) : X = Y := (e.le_iff.1 h.le).antisymm (e.le_iff.1 h.ge)
  exact ⟨⟨⟨⟨(y ·), i (by simp [h]), i (by simp [h]), fun l => e.le_iff.1 (by simpa only [Hom.map_comap, h] using x.le_comap l)⟩,
    fun X => by simpa using congrArg rk (h X)⟩, fun g X => i (by simp only [e.map_perm, h, x.map_perm])⟩, Point.ext fun _ _ X => (h X).symm⟩

variable [Complete k] [IsRich k] [Complete k'] [IsRich k'] [Tensor k₁] [Complete k₁] [IsRich k₁] [Tensor k₂] [Complete k₂] [IsRich k₂]
  [Tensor k₃] [Complete k₃] [IsRich k₃] [ValuedField K]

theorem nonempty_at_retract [RetractionsFall] {v θ ψ} (W : DegreeOneModuleWithFarModel F v) (far : F.Hom R) {B : Shallow S} (x : R.Spec B.coeff) (x₁ : Point W.K.k k₁) (y : Point k₁ k)
    {e : SitedFieldEmbedding k' k} {T : Set Site} (s : Retraction e T) (x₂ : Point k' k₂) (x₃ : Point k₂ k₃) (x₄ : Point k₃ K) (deep : SitedFieldEmbedding R.k k₃) {σ : SitedFieldEmbedding B.K K}
    (scales : IsScalingEmbedding σ 1) (comm₁ : ∀ ⦃ι : Type⦄ [Finite ι] (X : F.k.Sub ι), ∃ Z, e Z = y (x₁ (W.far.emb X)) ∧ x₃ (x₂ Z) = deep (far.emb X))
    (comm₂ : ∀ ⦃ι : Type⦄ [Finite ι] (X : R.k.Sub ι), x₄ (deep X) = σ (x.point X)) {Y : Presented K S} (M : Y.Fibre (σ.comp B.f))
    (sites : W.Y.sites ⊆ Y.sites) (off : Disjoint Y.sites T) (top : W.Y.source = ⊤) (top' : Y.source = ⊤) (unit : Y.unit = W.Y.unit)
    {a : k₁.Sub (Unit ⊕ Unit)} {b : k₂.Sub (Unit ⊕ Unit)} (oa : On Y.sites a) (ob : On Y.sites b) (ia : GraphIso a ⊥ ⊤ ⊥ ⊤) (ib : GraphIso b ⊥ ⊤ ⊥ ⊤)
    (takes : ∀ J A δ, On Tᶜ J → On (Y.sites ∪ T)ᶜ A → W.M.Takes J A δ → M.Takes (x₄ (x₃ (b.relImage (x₂ (s (y (a.relImage (x₁ J)))))))) A δ)
    (spread : M.HasSpread θ) (degrees : M.HasDegrees (B.Q.map scales) (fun Λ => 1 - ψ Λ) (fun Λ => 1 + ψ Λ) (θ ^ 2)) : Nonempty (W.At far x ψ θ) := by
  obtain ⟨z, c⟩ := exists_point_into (y.comp (x₁.comp W.far.emb.toPoint)) e fun _ _ X => (comm₁ X).imp fun _ => And.left
  have h ⦃ι : Type⦄ [Finite ι] (X : F.k.Sub ι) : x₃ (x₂ (z X)) = deep.comp far.emb X := by
    obtain ⟨Z, p, q⟩ := comm₁ X
    replace p : e Z = e (z X) := p.trans congr($c X)
    rwa [← (e.le_iff.1 p.le).antisymm (e.le_iff.1 p.ge)]
  obtain ⟨f, rfl⟩ := exists_emb_of_comp z (x₃.comp x₂) _ h
  obtain ⟨f₁, c₁⟩ := exists_emb_of_comp (x₁.comp W.far.emb.toPoint) y (e.comp f) fun _ _ X => congr($c X)
  obtain ⟨f₂, c₂⟩ := exists_emb_of_comp (x₂.comp f.toPoint) x₃ _ h
  let hom {k : Lin} [Tensor k] [Complete k] [IsRich k] (f : SitedFieldEmbedding F.k k) : F.Hom ⟨k, f.comp F.f⟩ := ⟨f, rfl⟩
  let Z (A : Coeff S) (g : W.K.k.Sub Unit → A.k.Sub Unit) : Sections A := ⟨Y.sites, Y.countable, ⊤, Class.top _, fun J' A δ => ∃ J, W.M.Takes J A δ ∧ g J = J'⟩
  let Z' (A : Coeff S) (g : A.k.Sub Unit → K.Sub Unit) : Sections A := ⟨Y.sites, Y.countable, ⊤, Class.top _, fun J => M.Takes (g J)⟩
  have push {A A' : Coeff S} {g} (u : A.k.Sub Unit → A'.k.Sub Unit) (t : u ⊤ = ⊤) : (Z A g).MapsTo u (Z A' (u ∘ g)) :=
    ⟨le_rfl, t.symm, fun _ _ _ _ ⟨J, t, e⟩ => ⟨J, t, congrArg u e⟩⟩
  have pull {A A' : Coeff S} {g} (u : A.k.Sub Unit → A'.k.Sub Unit) (t : u ⊤ = ⊤) : (Z' A (g ∘ u)).MapsTo u (Z' A' g) := ⟨le_rfl, t.symm, fun _ _ _ _ => id⟩
  refine ⟨{
    R₁ := ⟨k₃, deep.comp R.f⟩, K₁ := K, scales, deep := ⟨deep, rfl⟩, x₂ := ⟨x₄, Point.ext fun _ _ X => (comm₂ _).trans congr(σ ($x.comm X))⟩
    Z := Z' _ (x₄ ·), Y₁ := Y, unit, M, spread, degrees, comm₂ := Coeff.Spec.ext (Point.ext fun _ _ _ => comm₂ _)
    maps := ⟨le_rfl, by simp [Z', top'], fun _ _ _ _ => id⟩, below := fun n ⟨X, m, l⟩ ε p => ?_ }⟩
  obtain ⟨β, _, le, op, d⟩ := TrueClasses.exists_opposite F.ground n p
  have m : W.M.sections.Below W.Y.pos (W.far.cl β) := ⟨X, m, l.trans (W.far.ground.change.cl_le_iff.2 le)⟩
  replace m := m.map (hom f₁) c₁ (Z' := Z _ (x₁ ·)) ⟨sites, by simp [Z, top], fun J _ _ _ t => ⟨J, t, rfl⟩⟩
  obtain ⟨X, m, l⟩ := (m.basis (Z' := Z _ _) oa ia (push _ ia.relImage_source)).map (hom (e.comp f)) (x := y) (by rw [c₁] at c; exact c) (push _ (by simp))
  refine ⟨β, le, d, .map (e := hom f₂) (.basis (Z := Z' _ _) (Z' := Z' _ _) (.map (e := hom f) ?_ (hom f₂) c₂ (pull _ (by simp))) ob ib (pull _ ib.relImage_source))
    _ (x := x₃) (c₂ ▸ Point.ext h) (pull _ (by simp))⟩
  have sym (J) {g : Equiv.Perm Site} (fix : ∀ s ∈ Y.sites, g s = s) : y (a.relImage (x₁ (perm g J))) = perm g (y (a.relImage (x₁ J))) := by
    rw [← y.map_perm, Hom.map_relImage, On.fixed oa fix, x₁.map_perm]
  let incl : Coeff.Hom ⟨k', f.comp F.f⟩ ⟨k, (e.comp f).comp F.f⟩ := ⟨e, rfl⟩
  replace op := (hom f).ground.change.nef op
  rw [map_sub, show ∀ a, (hom f).cl (a, 0) = (a, 0) by simp [Prod.ext_iff]] at op
  refine m.retract incl s (by rfl) off rfl rfl rfl ?_ (fun J A δ g t fix => ?_) ?_ op (incl.cl_comp (hom f) β ▸ l)
  · rintro _ A δ g ⟨J, t, rfl⟩ fix
    exact ⟨_, W.M.perm t fun s m => fix s (sites m), sym J fix⟩
  · simpa only [Z', Function.comp, ← Point.map_perm, Hom.map_relImage, On.fixed ob fix] using M.perm t fix
  rintro _ A δ j o ⟨J, t, rfl⟩
  obtain ⟨U, u, j', o'⟩ := Site.exists_large ((eventually_on (y (a.relImage (x₁ J)))).and (eventually_on A))
  obtain ⟨g, fix, new⟩ := Retraction.exists_spectators_off s.countable (Y.countable.union (u.mono (Set.sdiff_subset (t := T)))) (by sites) J
  have t := W.M.perm t fun s m => fix s (.inl (sites m))
  rw [On.fixed (X := A) (by sites) fix] at t
  have := takes _ _ _ new o t
  rwa [sym J fun s m => fix s (.inl m), On.fixed (On.inr (On.inter j' j)) fix] at this

end RankTwoForms.Congruence.Join
