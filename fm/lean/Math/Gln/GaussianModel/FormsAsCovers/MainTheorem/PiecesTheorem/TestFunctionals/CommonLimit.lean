import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.TestFunctionals.NaturalTestLimits
import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.TestFunctionals.PartialMaps
import Mathlib.Algebra.Category.ModuleCat.Biproducts
import Mathlib.CategoryTheory.Preadditive.Mat

set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
noncomputable section
namespace FormsAsCovers.Summit.Generic
open CategoryTheory Limits RamanujanBound RamanujanBound.Axes FormsAsCovers.Language Transport Filter Topology Finset GenericFibreTheory.Rational Robustness.Ranks
open FormsAsCovers.Tests.Limit (Lim big Tends)
open Language.Thick (coh)
open Transport.Frame (rowModuleFunctor)
open scoped NNReal ENNReal
variable {G B S : Type} [AddCommGroup G] [DecidableEq G] [Ring B] [SetLike S B] [AddSubgroupClass S B] {𝒜 : G → S} [GradedRing 𝒜]

structure Degrees (𝒜 : G → S) (W : Set G) : Type 1 where
  g : W

variable {W : Set G}

instance : Category (Degrees 𝒜 W) where
  Hom a b := 𝒜 (b.g - a.g)
  id _ := ⟨1, by rw [sub_self]; exact SetLike.one_mem_graded 𝒜⟩
  comp f g := ⟨g * f, mul_mem_sub f.2 g.2⟩
  id_comp _ := Subtype.ext (mul_one _)
  comp_id _ := Subtype.ext (one_mul _)
  assoc _ _ _ := Subtype.ext (mul_assoc ..).symm

instance : Preadditive (Degrees 𝒜 W) where
  homGroup a b := inferInstanceAs (AddCommGroup (𝒜 (b.g - a.g)))
  add_comp _ _ _ _ _ _ := Subtype.ext (mul_add ..)
  comp_add _ _ _ _ _ _ := Subtype.ext (add_mul ..)

variable (W) in
def diagram {C : Type*} [Category C] [Preadditive C] (M : GrMod 𝒜 C) : Degrees 𝒜 W ⥤ C where
  obj a := M.obj a.g
  map f := M.act _ _ (Subtype.val f)
  map_id _ := M.act_one _
  map_comp f g := act_comp M (Subtype.prop f) ..

instance {C : Type*} [Category C] [Preadditive C] (M : GrMod 𝒜 C) : (diagram W M).Additive := ⟨fun {a b} f g => (M.act a.g b.g).map_add (Subtype.val f) (Subtype.val g)⟩

theorem Casts.of_iso {R : Type} [Ring R] [BigLength R] {V V' M M' : GrMod 𝒜 (ModuleCat.{0} R)} {κ h K η} (x : Casts V M' κ h K η) (y : Casts V' M κ h K η)
    (ν : diagram (window κ h K) V ≅ diagram _ V') : Casts V M κ h K η := by
  obtain ⟨f, near⟩ := y.near
  obtain ⟨g, iso⟩ : ∃ g : Shadow V V' (window κ h K), ∀ a, IsIso (g.app a) :=
    ⟨⟨fun a => ν.hom.app ⟨a⟩, fun a b x m => ν.hom.naturality (X := ⟨a⟩) (Y := ⟨b⟩) ⟨x, m⟩⟩, fun a => (ν.app ⟨a⟩).isIso_hom⟩
  exact ⟨x.finite, g.comp f, fun n m => le_of_eq_of_le (by simp only [error, Shadow.comp, imageLength_epi_comp, objectLength_congr (asIso (g.app (rung m)))]) (near n m)⟩

def diagramMap {C D : Type*} [Category C] [Preadditive C] [Category D] [Preadditive D] (M : GrMod 𝒜 C) (F : C ⥤ D) [F.Additive] : diagram W (M.map F) ≅ diagram W M ⋙ F := .refl _

theorem erank_matrix {R α β : Type} [Ring R] [BigLength R] [Fintype α] [Fintype β] (M : GrMod 𝒜 (ModuleCat.{0} R)) (a : α → G) (b : β → G) (s : α → β → B) :
    erank (biproduct.matrix fun i j => M.act (a i) (b j) (s i j)) = Grand.ParametrisedFamilies.gauge R (matrix M a b s).range ⊥ := by
  rw [← imageLength_comp_mono _ (ModuleCat.biproductIsoPi _).hom, ← imageLength_epi_comp (ModuleCat.biproductIsoPi _).inv, erank_gauge]
  congr 2
  refine LinearMap.ext fun v => funext fun j => ?_
  have : (ModuleCat.biproductIsoPi (M.obj <| a ·)).inv ≫ biproduct.matrix (fun i j => M.act (a i) (b j) (s i j)) ≫ biproduct.π _ j =
      ∑ i, ModuleCat.ofHom (LinearMap.proj i) ≫ M.act (a i) (b j) (s i j) := by
    simp only [biproduct.matrix_π, biproduct.desc_eq, Preadditive.comp_sum, ← Category.assoc, ModuleCat.biproductIsoPi_inv_comp_π]
  exact congr($this v).trans (by simp [matrix])

variable [Module ℝ G] {r a b N K : ℕ} [NeZero r] {𝔸 : Axes 𝒜 r} {A : Rich 𝔸} {κ : Kind 𝒜} {h : G} {C η : ℝ} {I : Type} {U : Ultrafilter I} {ω : ℝ → ℝ} {t : Test 𝔸}

section
variable {R : I → Type} [∀ i, Ring (R i)] [∀ i, Algebra ℚ (R i)] [∀ i, BigLength (R i)] {c : I → ℝ≥0} {M V : ∀ i, GrMod 𝒜 (Spaces (R i))} {e : I → ℝ}

variable (U c M) in
def AreBounded : Prop := ∀ a, ∃ m : ℝ, ∀ᶠ i in U, c i * len ((M i).obj a) ≤ m

theorem eventually_nearCommonModule (bM : AreBounded U c M) (bV : AreBounded U c V) (k : ∀ i, NearCommonModule κ h K (M i) (V i) (e i)) (le : ∀ i, c i * e i ≤ η) :
    ∀ᶠ L in big R U c, ∀ (m : Measures L M) (v : Measures L V), NearCommonModule κ h K m.mod v.mod η := by
  choose Z u v k using k
  filter_upwards [eventually_measures (U := U) (c := c) (M := fun i => image (biprod.lift (u i) (v i))) fun a => let ⟨_, x⟩ := bM a; let ⟨_, y⟩ := bV a
    ⟨_, (x.and y).mono fun i l => le_trans (by grw [len_image_obj, rank_le_tgt, len_sum, mul_add]) (add_le_add l.1 l.2)⟩] with L z m w
  refine ⟨z.mod, z.map m fun _ => image.ι _ ≫ biprod.fst, z.map w fun _ => image.ι _ ≫ biprod.snd, fun n o => ?_⟩
  have inv {M} (m : Measures L M) (l : ∀ i, κ.Inverts (M i) (n • h)) : κ.Inverts m.mod (n • h) := fun y o => isoError_eq_zero_iff.1 <|
    tendsto_nhds_unique (m.tendsto_loss ..) (by simp [fun i => isoError_eq_zero_iff.2 (l i y o)])
  have err {i W} (p : M i ⊞ V i ⟶ W) (l : isoError ((biprod.lift (u i) (v i) ≫ p).app (n • h)) ≤ e i) : c i * isoError ((image.ι (biprod.lift (u i) (v i)) ≫ p).app (n • h)) ≤ η := by
    refine le_trans (mul_le_mul_of_nonneg_left (le_trans ?_ l) (c i).2) (le i)
    grw [isoError_eq, isoError_eq, len_image_obj, rank_le_src ((biprod.lift (u i) (v i)).app _)]
    gcongr; rw [← image.fac_assoc (biprod.lift (u i) (v i)) p, GrMod.comp_app]; exact rank_comp_le_right ..
  replace k (i) := k i n o
  exact ⟨⟨inv z fun i => inverts_image _ _ (k i).1.1 (k i).1.2.1 (k i).1.2.2, inv m (k · |>.1.2.1), inv w (k · |>.1.2.2)⟩,
    le_of_tendsto' (z.tendsto_error ..) fun i => err _ (by rw [biprod.lift_fst]; exact (k i).2.1),
    le_of_tendsto' (z.tendsto_error ..) fun i => err _ (by rw [biprod.lift_snd]; exact (k i).2.2)⟩

open Tests.Limit in
theorem exists_tends (E : ∀ i, 𝔸.Large (R i)) : ∃ X : ∀ L : Lim R U c, 𝔸.Large L.S, Tends E X := by
  obtain ⟨P, u, l, iso⟩ := exists_isLocal (𝔸 := 𝔸) ((HomotopyCategory.quotient ..).obj (piComplex fun i => (E i).cx))
  exact ⟨_, IsLocal.tends l fun i => ((E i).complexIso ≪≫ asIso ((Tests.Limit.value 𝔸 (Tests.Limit.ev R i)).map u)).symm⟩

end

open Tests.Limit (piMod)

theorem casts_limit {R : I → Type} [∀ i, Ring (R i)] [∀ i, BigLength (R i)] {c : I → ℝ≥0} {L : Lim R U c} {V : ∀ i, GrMod 𝒜 (ModuleCat.{0} (R i))} {M : ∀ i, GrMod 𝒜 (Spaces (R i))}
    {e : I → ℝ} (m : Measures L M)
    (v : ∀ a ∈ window κ h K, Sees L ((piMod V).obj a)) (k : ∀ i, Casts (V i) ((rowModuleFunctor _ 𝒜).obj (M i)) κ h K (e i)) (le : ∀ i, c i * (e i : ℝ) ≤ η) :
    Casts ((piMod V).map L.Φ) ((family M).map L.Φ) κ h K η := by
  choose f near using fun i => (k i).near
  refine ⟨(v _ · |>.finite), ⟨fun a => L.Φ.map (X := (piMod V).obj a) (Y := (family M).obj a) (f · |>.app a), fun a b _ m =>
    (L.Φ.map_comp ..).symm.trans (.trans (congrArg _ (funext fun i => (f i).comm a b m)) (L.Φ.map_comp ..))⟩, fun n o => ?_⟩
  have len {X} (s : Sees L X) : Tendsto (fun i => c i * (elen (X i)).toReal) U (𝓝 (elen (L.Φ.obj X)).toReal) := by simpa [imageLength_of_epi] using s.tendsto (𝟙 _)
  exact le_of_tendsto' (((len (v _ (rung o).2)).add (len (m (n • h)))).sub (((m (n • h)).tendsto (X := (piMod V).obj (n • h)) (f · |>.app (rung o))).const_mul 2)) fun i =>
    le_of_eq_of_le (by rw [error, mul_sub, mul_add, mul_left_comm]; rfl) ((mul_le_mul_of_nonneg_left (near i n o) (c i).2).trans (le i))

theorem onto_limit {R : I → Type} [∀ i, Ring (R i)] [∀ i, BigLength (R i)] {c : I → ℝ≥0} (L : Lim R U c) {V : ∀ i, GrMod 𝒜 (ModuleCat.{0} (R i))} (k : ∀ i, IsOnto (V i) κ h K) :
    IsOnto ((piMod V).map L.Φ) κ h K := fun n o y u =>
  have := L.Φ.preservesFiniteColimits_of_preservesHomology
  have : Epi ((piMod V).act (n • h - y.g) (n • h) y.x) := ⟨fun _ _ e => funext fun i => (k i n o y u).1 _ _ (congrFun e i)⟩
  L.Φ.map_epi _

variable {R : Bool → I → Type} [∀ k i, Ring (R k i)] [∀ k i, Algebra ℚ (R k i)] [∀ k i, BigLength (R k i)] {c : Bool → I → ℝ≥0} {M : ∀ k i, GrMod 𝒜 (Spaces (R k i))}
  {V : ∀ k i, GrMod 𝒜 (ModuleCat.{0} (R k i))}

variable (W U c V) in
structure Alike : Prop where
  bounded (k : Bool) : ∀ a ∈ W, ∃ m : ℝ≥0, ∀ᶠ i in U, c k i * elen ((V k i).obj a) ≤ m
  same {α β : Type} [Fintype α] [Fintype β] (a : α → W) (b : β → W) (s : α → β → B) : (∀ i j, s i j ∈ 𝒜 (b j - a i)) →
    ∃ x ≠ ∞, ∀ k, Tendsto (fun i => c k i * Grand.ParametrisedFamilies.gauge _ (matrix (V k i) (a ·) (b ·) s).range ⊥) U (𝓝 x)

set_option maxHeartbeats 800000 in
theorem Alike.exists_common [HasStandard 𝔸] (alike : Alike (window κ h K) U c V) {σ : ∀ k i, Stability (𝔸.Mod (R k i))} {Q : ∀ k i, 𝔸.Mod (R k i)} {e e' : Bool → I → ℝ}
    (p : IsNatural A κ h t) (w : ∀ k i, IsWindow A h a b N C (σ k i)) (am : IsAmple A h) (one : 1 ≤ C) (small : κ.Small A ((80 * C)⁻¹ • h)) (pos : 0 ≤ η)
    (bounded : ∀ k, AreBounded U (c k) (M k)) (onto : ∀ i, IsOnto (V false i) κ h K)
    (cast : ∀ k i, Casts (V k i) ((rowModuleFunctor _ 𝒜).obj (M k i)) κ h K (e' k i)) (le' : ∀ k i, c k i * e' k i ≤ η) (near : ∀ k i, IsNear κ h K (M k i) (Q k i) (e k i))
    (le : ∀ k i, c k i * e k i ≤ η) (n : ∀ k i, (σ k i).Between (-(1 / 5)) (1 / 5) (Q k i)) (u : ∀ k, AreUnder κ h (c k) (Q k) ω) (lim : Tendsto ω (𝓝[>] 0) (𝓝 0)) :
    ∃ (T : Type) (_ : Ring T) (_ : Algebra ℚ T) (_ : BigLength T) (V : GrMod 𝒜 (Spaces T)), ∀ k, ∃ E : 𝔸.Mod T,
      IsNear κ h K V E (3 * η) ∧ κ.Under h ω E ∧ Tendsto (fun i => c k i * t (Q k i)) U (𝓝 (t E)) := by
  choose X tends using fun k => exists_tends (U := U) (c := c k) fun i => (Q k i).obj
  let F (k) : Mat_ (Degrees 𝒜 (window κ h K)) ⥤ Tests.Limit.Fam (R k) := .pi' fun i => Mat_.lift (diagram _ (V k i))
  have _ (k : Bool) : (F k).Additive := ⟨funext fun i => (Mat_.lift (diagram _ (V k i))).map_add⟩
  have j (k) : Mat_.embedding _ ⋙ F k ≅ diagram _ (piMod (V k)) :=
    have e (i) := Mat_.embeddingLiftIso (diagram (window κ h K) (V k i))
    NatIso.ofComponents (fun a => Pi.isoMk fun i => (e i).app a) fun f => funext fun i => (e i).hom.naturality f
  obtain ⟨T, _, _, _, Φ, _, _, all, iso, nat⟩ := Tests.Limit.exists_lims (U := U) (c := c) F (fun a : window κ h K => (Mat_.embedding _).obj ⟨a⟩) (fun {X Y} f =>
    let ⟨x, fin, t⟩ := alike.same (X.X · |>.g) (Y.X · |>.g) (fun i j => Subtype.val (f i j)) fun i j => Subtype.prop (f i j)
    ⟨x, fin, fun k => (t k).congr fun i => congrArg _ (erank_matrix ..).symm⟩) fun k =>
    (p.tendsto (w k) am one small (tends k) (near k · |>.has) (n k) (u k) lim).and <| (eventually_coh (tends k) 0).and <| ((u k).measures am 0).and <|
      (Diagonal.PartialClassEmbedding.eventually_sees (piMod (V k)).obj).and <| (eventually_measures (bounded k)).and (eventually_nearCommonModule (bounded k) ((u k).bounded am 0) (near k · |>.roof) (le k))
  choose card len limit rows mQ sees mM roof using all
  refine ⟨T, ‹_›, ‹_›, ‹_›, (mM false).mod, fun k => ?_⟩
  obtain ⟨fin, l, t⟩ := limit k
  have casts (k) := casts_limit (mM k) (fun a m => ⟨sees k a, alike.bounded k a m⟩) (cast k) (le' k)
  have inv (k n m) := (roof k (mM k) (mQ k)).choose_spec.choose_spec.choose_spec n m |>.1.2.1
  have : Casts ((piMod (V false)).map (Φ false)) ((family (M k)).map (Φ k)) κ h K η := by
    cases k
    · exact casts false
    have μ : (Mat_.embedding _ ⋙ F true) ⋙ Φ true ≅ (Mat_.embedding _ ⋙ F false) ⋙ Φ false := NatIso.ofComponents (fun a => iso a.g) fun {a b} f => nat a.g b.g _
    exact (casts false).of_iso (casts true) (diagramMap _ (Φ false) ≪≫ Functor.isoWhiskerRight (j false).symm (Φ false) ≪≫ μ.symm ≪≫
      Functor.isoWhiskerRight (j true) (Φ true) ≪≫ (diagramMap _ (Φ true)).symm)
  exact ⟨_, ⟨l.has, (((casts false).nearCommonModule_of_casts this (onto_limit ⟨T, Φ false, card false, len false⟩ onto) (mM false · |>.finite) (mM k · |>.finite) fun n m => ⟨inv false n m, inv k n m⟩).trans
    ((roof k (mM k) (mQ k)).iso (rows k fin (mQ k)).some.symm)).mono (by linarith),
    fun n m => le_of_tendsto' (l.irreg _) fun i => by grw [(near k i).irreg n m, le]; linarith⟩, fun θ m => l.gauge (u k θ m), t⟩

end FormsAsCovers.Summit.Generic
