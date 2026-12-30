import Gln.Results.AllFields.ProperCorrespondences.Statement
import Gln.Results.AllFields.ProperCorrespondences.RoofsLinearAlgebra

set_option autoImplicit false

noncomputable section

open NumberField AlgebraicGeometry CategoryTheory DirectSum ReciprocityAllWeights.EtaleCohomologyOfVarieties
open UnitarySimilitudeShimura (bc bcMap spectrumMap₂ galMap)
open CharactersWithLocalConditions (Qb)

namespace MainClauses.ArithmeticGeometry.ProperChow

open Chow (H adicCupProduct Hyper pull Total pullTotal)
open Proper (IsSmoothProper)

attribute [local irreducible] EtaleCohomologyTheory.W

namespace CorrespondenceRoofs

attribute [local irreducible] gysin Chow.gysin push pushTotal pullTotal Chow.totalPushPull form bcMap galMap

variable {k : CharactersWithLocalConditions.Fld} {X Y W : Variety k} {r s : ℤ}

theorem up_galois (C : Chart X) (ℓ : ℕ) [Fact ℓ.Prime] (g : Gal(Qb/k)) : C.up ℓ ∘ₗ X.galois ℓ g = C.Y.galois ℓ g ∘ₗ C.up ℓ :=
  pullTotal_square (X := X.bar) (Y := C.Y.bar) (UnitarySimilitudeShimura.ShimuraTowerCohomology.galMap_bcMap' _ C.π C.w)

theorem chart [NumberField k] (geo : St_Geo) (X : Variety k) : Nonempty (Chart X) := by
  obtain ⟨Y, π, hY, m⟩ := geo.cover k X.f X.d ((geo.pure _ _).2 X.smooth)
  exact ⟨⟨⟨Y, π ≫ X.f, X.d, hY⟩, π, rfl, rfl, m⟩⟩

theorem down_up (geo : St_Geo) (cal : St_Calc) (C : Chart X) (ℓ : ℕ) [Fact ℓ.Prime] (h : Hyper ℓ Qb) : C.down h ∘ₗ C.up ℓ = .id :=
  push_pull (X := X.bar) (Y := C.Y.bar) (cal ℓ h) (UnitarySimilitudeShimura.ShimuraTowerCohomology.bcMap_snd C.π C.w) ((geo.bc _ _).2 X.smooth) ((geo.bc _ _).1 ((geo.pure _ _).2 X.smooth)) C.dim
    ((geo.bc _ _).1 ((geo.pure _ _).1 (Chow.Category.isPure C.Y))) (geo.baseChangeModification C.π C.w C.modification)

theorem up_push [NumberField k] (geo : St_Geo) (cal : St_Calc) (alg : St_Alg) (mot : St_Motive) (C : Chart Y) (T : Chow.Variety k) (t : T.X ⟶ Y.X) (w : t ≫ Y.f = T.f)
    (deg : T.d + r = Y.d) : IsAlgebraic T C.Y r fun ℓ _ h => C.up ℓ ∘ₗ pushTotal (Y := Y.bar) (Z := T.bar) h T.d Y.d (Limits.pullback.snd Y.f _) (bcMap _ t w) :=
  (alg k).transpose (mot k Y C T t w) (by rw [C.dim, ← deg]; ring) fun ℓ _ h v u =>
    form_transpose (X := Y.bar) (Y := C.Y.bar) (Z := T.bar) (cal ℓ h) (UnitarySimilitudeShimura.ShimuraTowerCohomology.bcMap_snd C.π C.w) (UnitarySimilitudeShimura.ShimuraTowerCohomology.bcMap_snd t w) ((geo.bc _ _).2 Y.smooth) C.dim v u

theorem resolve [NumberField k] (geo : St_Geo) (cal : St_Calc) (c : Roof X Y r) : ∃ (T : Chow.Variety k) (a : T.X ⟶ X.X) (b : T.X ⟶ Y.X) (ha : a ≫ X.f = T.f) (hb : b ≫ Y.f = T.f),
    T.d + r = Y.d ∧ ∀ (ℓ : ℕ) [Fact ℓ.Prime] (h : Hyper ℓ Qb), c.act h =
      pushTotal (Y := Y.bar) (Z := T.bar) h T.d Y.d (Limits.pullback.snd Y.f _) (bcMap _ b hb) ∘ₗ pullTotal (X := X.bar) (Z := T.bar) ℓ (bcMap _ a ha) := by
  obtain ⟨T, π, hT, m⟩ := geo.cover k c.g c.e c.pure
  have ha : (π ≫ c.a) ≫ X.f = π ≫ c.g := by rw [CategoryTheory.Category.assoc, c.ha]
  have hb : (π ≫ c.b) ≫ Y.f = π ≫ c.g := by rw [CategoryTheory.Category.assoc, c.hb]
  refine ⟨⟨T, π ≫ c.g, c.e, hT⟩, π ≫ c.a, π ≫ c.b, ha, hb, c.degree, fun ℓ _ h => ?_⟩
  exact act_cover (X := X.bar) (Y := Y.bar) (Z := bc c.g (algebraMap k Qb)) (T := bc (π ≫ c.g) (algebraMap k Qb)) (cal ℓ h) (UnitarySimilitudeShimura.ShimuraTowerCohomology.bcMap_comp π c.a rfl c.ha ha)
    (UnitarySimilitudeShimura.ShimuraTowerCohomology.bcMap_comp π c.b rfl c.hb hb) (UnitarySimilitudeShimura.ShimuraTowerCohomology.bcMap_snd c.b c.hb) (UnitarySimilitudeShimura.ShimuraTowerCohomology.bcMap_snd π rfl) ((geo.bc _ _).2 Y.smooth) ((geo.bc _ _).1 c.pure)
    ((geo.bc _ _).1 ((geo.pure _ _).2 (smoothProper hT))) (geo.baseChangeModification π rfl m)

theorem algebraic [NumberField k] (geo : St_Geo) (cal : St_Calc) (alg : St_Alg) (mot : St_Motive) (C : Chart X) (C' : Chart Y) (c : Roof X Y r) :
    IsAlgebraic C.Y C'.Y r fun ℓ _ h => C'.up ℓ ∘ₗ c.act h ∘ₗ C.down h := by
  obtain ⟨T, a, b, ha, hb, deg, e⟩ := resolve geo cal c
  obtain ⟨p, hp⟩ := (alg k).comp (mot k X C T a ha) (up_push geo cal alg mot C' T b hb deg) (zero_add r).symm
  refine ⟨p, fun ℓ _ h => Eq.trans ?_ (hp ℓ h)⟩
  beta_reduce
  rw [e ℓ h, LinearMap.comp_assoc, LinearMap.comp_assoc]

def lift (geo : St_Geo) (C : Chart X) (C' : Chart Y) (z : Chow.Roof C.Y C'.Y r) : Roof X Y r :=
  ⟨z.Z, z.g, z.a ≫ C.π, z.b ≫ C'.π, by rw [CategoryTheory.Category.assoc, C.w, z.ha], by rw [CategoryTheory.Category.assoc, C'.w, z.hb], z.e, (geo.pure _ _).1 z.pure,
    by rw [← C'.dim]; exact z.degree⟩

theorem lift_act (geo : St_Geo) (cal : St_Calc) (C : Chart X) (C' : Chart Y) {ℓ : ℕ} [Fact ℓ.Prime] (h : Hyper ℓ Qb) (z : Chow.Roof C.Y C'.Y r) :
    (lift geo C C' z).act h = C'.down h ∘ₗ z.act h ∘ₗ C.up ℓ :=
  act_lift (X := X.bar) (Y := Y.bar) (Z := bc z.g (algebraMap k Qb)) (X' := C.Y.bar) (Y' := C'.Y.bar) (cal ℓ h) (UnitarySimilitudeShimura.ShimuraTowerCohomology.bcMap_comp z.a C.π z.ha C.w (lift geo C C' z).ha)
    (UnitarySimilitudeShimura.ShimuraTowerCohomology.bcMap_comp z.b C'.π z.hb C'.w (lift geo C C' z).hb) (UnitarySimilitudeShimura.ShimuraTowerCohomology.bcMap_snd C'.π C'.w) (UnitarySimilitudeShimura.ShimuraTowerCohomology.bcMap_snd z.b z.hb) ((geo.bc _ _).2 Y.smooth) C'.dim
    (Chow.Category.variety_bar C'.Y) (chow_fibre z.pure)

def toSpanCorrespondence (c : Correspondence X.d X.f) : Roof X X 0 := ⟨c.Z, c.g, c.a, c.b, c.ha, c.hb, X.d, c.pure, add_zero _⟩

theorem toSpanCorrespondence_act_comp_lof (geo : St_Geo) (cal : St_Calc) (c : Correspondence X.d X.f) {ℓ : ℕ} [Fact ℓ.Prime] (h : Hyper ℓ Qb) (i : ℕ) :
    (toSpanCorrespondence c).act h ∘ₗ lof ℚ_[ℓ] ℕ (H ℓ X.bar) i = lof ℚ_[ℓ] ℕ (H ℓ X.bar) i ∘ₗ c.act ℓ i := by
  unfold Roof.act Correspondence.act
  exact act_lof (X := X.bar) (Y := X.bar) (Z := bc c.g (algebraMap k Qb)) (cal ℓ h) ((geo.bc _ _).2 X.smooth) (bcMap _ c.a c.ha) (bcMap _ c.b c.hb) i

theorem up_lof (C : Chart X) (ℓ : ℕ) [Fact ℓ.Prime] (i : ℕ) :
    C.up ℓ ∘ₗ lof ℚ_[ℓ] ℕ (H ℓ X.bar) i = lof ℚ_[ℓ] ℕ (H ℓ C.Y.bar) i ∘ₗ pull (X := C.Y.bar) (Y := X.bar) (bcMap _ C.π C.w) i :=
  pullTotal_lof (X := X.bar) (Z := C.Y.bar) _ i

theorem down_lof (C : Chart X) {ℓ : ℕ} [Fact ℓ.Prime] (h : Hyper ℓ Qb) (i : ℕ) : C.down h ∘ₗ lof ℚ_[ℓ] ℕ (H ℓ C.Y.bar) i =
    lof ℚ_[ℓ] ℕ (H ℓ X.bar) i ∘ₗ push (Y := X.bar) (Z := C.Y.bar) h X.d X.d (Limits.pullback.snd X.f _) (bcMap _ C.π C.w) i i :=
  pushTotal_lof (Y := X.bar) (Z := C.Y.bar) _ _ i

theorem pull_galois (C : Chart X) (ℓ : ℕ) [Fact ℓ.Prime] (i : ℕ) (g : Gal(Qb/k)) : pull (X := C.Y.bar) (Y := X.bar) (bcMap _ C.π C.w) i ∘ₗ Projector.galois X.f ℓ i g =
    Projector.galois C.Y.f ℓ i g ∘ₗ pull (X := C.Y.bar) (Y := X.bar) (bcMap _ C.π C.w) i := by
  unfold Projector.galois
  exact pull_square (X := X.bar) (Y := C.Y.bar) (UnitarySimilitudeShimura.ShimuraTowerCohomology.galMap_bcMap' _ C.π C.w) i

attribute [local irreducible] Chart.up Chart.down Roof.act Chow.Roof.act Correspondence.act Chow.Correspondence.act Projector.galois Variety.galois Chow.Variety.galois

theorem degreewise [NumberField k] (geo : St_Geo) (cal : St_Calc) (alg : St_Alg) (mot : St_Motive) (c : Correspondence X.d X.f) (i : ℕ) :
    ∃ (T : Chow.Variety k) (p : Chow.Roof T T 0 →₀ ℚ), ∀ (ℓ : ℕ) [Fact ℓ.Prime], Module.Finite ℚ_[ℓ] (Projector.Cohomology T.f ℓ i) ∧
      ∃ (U : Projector.Cohomology X.f ℓ i →ₗ[ℚ_[ℓ]] Projector.Cohomology T.f ℓ i) (D : Projector.Cohomology T.f ℓ i →ₗ[ℚ_[ℓ]] Projector.Cohomology X.f ℓ i),
        (D ∘ₗ U = .id ∧ U ∘ₗ c.act ℓ i ∘ₗ D = p.sum fun z q => (q : ℚ_[ℓ]) • (Chow.Category.correspondence z).act ℓ i) ∧
        ∀ g, U ∘ₗ Projector.galois X.f ℓ i g = Projector.galois T.f ℓ i g ∘ₗ U := by
  obtain ⟨C⟩ := chart geo X
  obtain ⟨p, hp⟩ := algebraic geo cal alg mot C C (toSpanCorrespondence c)
  refine ⟨C.Y, p, fun ℓ _ => ⟨finite_degree (X := C.Y.bar) (Chow.Category.finite C.Y ℓ) i, ?_⟩⟩
  obtain ⟨h⟩ := (Chow.pushforward ℓ).2.1
  exact ⟨_, _, restrict (lof_injective X.bar i) (lof_injective C.Y.bar i) (up_lof C ℓ i) (down_lof C h i) (toSpanCorrespondence_act_comp_lof geo cal c h i) (down_up geo cal C ℓ h) p
    (fun z => z.act h) (fun z => (Chow.Category.correspondence z).act ℓ i) (fun z => Chow.Category.act_lof Chow.Leaves.push z h i) (hp ℓ h), pull_galois C ℓ i⟩

end CorrespondenceRoofs

open MainClauses.ArithmeticGeometry.ProperChow.CorrespondenceRoofs

attribute [local irreducible] gysin Chow.gysin push pushTotal pullTotal Chow.totalPushPull form bcMap galMap

theorem hasMotive (geo : St_Geo) (cal : St_Calc) (alg : St_Alg) (mot : St_Motive) : Motive := fun k _ X =>
  ⟨chart geo X, fun C => ⟨fun ℓ _ h => ⟨down_up geo cal C ℓ h, up_galois C ℓ⟩, mot k X C C.Y C.π C.w, fun _ C' _ c => algebraic geo cal alg mot C C' c⟩⟩

attribute [local irreducible] Chart.up Chart.down Roof.act Chow.Roof.act Correspondence.act Chow.Correspondence.act Projector.galois Variety.galois Chow.Variety.galois

theorem roofs (geo : St_Geo) (cal : St_Calc) (alg : St_Alg) (mot : St_Motive) : Roofs := by
  intro k _ X Y r c
  obtain ⟨C⟩ := chart geo X
  obtain ⟨C'⟩ := chart geo Y
  have hc := algebraic geo cal alg mot C C' c
  refine ⟨fun ℓ _ h g => ?_, fun W s c' => ?_⟩
  · obtain ⟨p, hp⟩ := hc
    exact descend_twist (down_up geo cal C ℓ h) (down_up geo cal C' ℓ h) (up_galois C ℓ g) (up_galois C' ℓ g)
      (sum_twist p (fun z => z.act h) (fun z => (Chow.roofs k C.Y C'.Y r z).1 ℓ h g) (hp ℓ h))
  · obtain ⟨C''⟩ := chart geo W
    obtain ⟨p, hp⟩ := (alg k).comp hc (algebraic geo cal alg mot C' C'' c') rfl
    exact ⟨p.mapDomain (lift geo C C''), fun ℓ _ h => (descend_comp (down_up geo cal C ℓ h) (down_up geo cal C' ℓ h) (down_up geo cal C'' ℓ h) (hp ℓ h)).trans
      (sum_map p (lift geo C C'') (fun z => z.act h) (fun z => z.act h) (lift_act geo cal C C'' h))⟩

theorem traces (geo : St_Geo) (cal : St_Calc) (alg : St_Alg) (mot : St_Motive) : Traces := by
  intro k _ X f d hf c i
  obtain ⟨T, p, hp⟩ := degreewise (X := ⟨X, f, d, hf⟩) geo cal alg mot c i
  have chow (z : Chow.Roof T T 0) := Chow.result.2.2.2.2.1 k T.X T.f T.d T.variety (Chow.Category.correspondence z) i
  constructor
  · choose a ha using fun z => (chow z).1
    refine ⟨p.sum fun z q => q * a z, fun ℓ _ => ?_⟩
    obtain ⟨fin, U, D, ⟨one, e⟩, hg⟩ := hp ℓ
    exact ⟨finite_of fin one, fun g => commute_of one e (hg g) fun z => (ha z ℓ).2.1 g, trace_one fin one e fun z => (ha z ℓ).2.2⟩
  · filter_upwards [(Filter.eventually_all_finset p.support).2 fun z _ => (chow z).2] with v hv 𝔓 max lies g frob r
    choose! a ha using fun z hz => hv z hz 𝔓 max lies g frob r
    refine ⟨p.sum fun z q => q * a z, fun ℓ _ hℓ => ?_⟩
    obtain ⟨fin, U, D, ⟨one, e⟩, hg⟩ := hp ℓ
    exact trace_pow fin one e (hg g⁻¹) r fun z hz => ha z hz ℓ hℓ

end MainClauses.ArithmeticGeometry.ProperChow
