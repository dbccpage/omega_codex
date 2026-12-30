import Gln.GaussianModel.FormsAsCovers.SheafTests.Complexes.Limit.GluingCategories
import Mathlib.Algebra.Category.ModuleCat.Images

noncomputable section
namespace FormsAsCovers.Tests.Limit
open CategoryTheory Limits RamanujanBound RamanujanBound.Enlarge Filter Topology Cardinal
open scoped ENNReal NNReal ModuleCat.Algebra

section
variable (R : Type) [Ring R] (κ : Cardinal.{0})

theorem exists_models : ∃ (ι : Type) (X : ι → ModuleCat.{0} R), ∀ Y : ModuleCat.{0} R, #Y ≤ κ → ∃ k, Nonempty (X k ≅ Y) := by
  induction κ using Cardinal.inductionOn with | _ T =>
  refine ⟨Σ (s : Set T) (_ : AddCommGroup s), Module R s, fun ⟨s, _, _⟩ => .of R s, fun Y ⟨f⟩ => ?_⟩
  let e := (Equiv.ofInjective f f.2).symm
  let _ := e.addCommGroup
  let _ := e.addEquiv.module R
  exact ⟨⟨Set.range f, ‹_›, ‹_›⟩, ⟨(e.addEquiv.linearEquiv R).toModuleIso⟩⟩

theorem exists_receiver {ι : Type} (X : ι → ModuleCat.{0} R) : ∃ E : ModuleCat.{0} R, Module.Injective R E ∧ ∀ k, ∃ f : X k →ₗ[R] E, Function.Injective f := by
  classical
  obtain ⟨E, i, a, b, -⟩ := exists_hull R (∀ k, X k)
  exact ⟨E, a, fun k => ⟨i ∘ₗ .single R (X ·) k, b.comp (Pi.single_injective (M := (X ·)) k)⟩⟩

theorem exists_copresent : ∃ N : ModuleCat.{0} R, Injective N ∧ ∀ Y : ModuleCat.{0} R, #Y ≤ κ → ∃ (i : Y ⟶ N) (l : N ⟶ N), Mono i ∧ Function.Exact i l := by
  obtain ⟨ι, X, h⟩ := exists_models R κ
  obtain ⟨E, a, f⟩ := exists_receiver R X
  obtain ⟨F, _, g⟩ := exists_receiver R fun K : Submodule R E => .of R (E ⧸ K)
  have : Module.Injective R (E × (ℕ → F)) := ⟨fun _ _ _ _ _ _ f m g => let ⟨u, a⟩ := a.out f m (.fst _ _ _ ∘ₗ g)
    let ⟨v, b⟩ := Module.Injective.out (Q := ℕ → F) f m (.snd _ _ _ ∘ₗ g); ⟨u.prod v, fun x => Prod.ext (a x) (b x)⟩⟩
  refine ⟨.of R (E × (ℕ → F)), Module.injective_object_of_injective_module .., fun Y l => ?_⟩
  obtain ⟨i, m⟩ : ∃ i : Y →ₗ[R] E, Function.Injective i :=
    let ⟨k, ⟨e⟩⟩ := h Y l; let ⟨i, m⟩ := f k; ⟨i ∘ₗ e.inv.hom, m.comp e.symm.toLinearEquiv.injective⟩
  obtain ⟨q, n⟩ := g i.range
  refine ⟨ModuleCat.ofHom (i.prod 0), ModuleCat.ofHom (.prod 0 (.pi fun n => n.casesOn (q ∘ₗ i.range.mkQ ∘ₗ .fst R E _) fun n => .proj n ∘ₗ .snd R E (ℕ → F))),
    (ModuleCat.mono_iff_injective _).2 fun _ _ e => m (congrArg Prod.fst e), fun ⟨x, s⟩ => ?_⟩
  simp [funext_iff]
  rw [← Nat.and_forall_add_one]
  simp [map_eq_zero_iff q n]
  simp [eq_comm]

end

variable {I : Type} (R : I → Type) [∀ i, Ring (R i)]

abbrev Fam : Type 1 := ∀ i, ModuleCat.{0} (R i)

abbrev ev (i : I) : Fam R ⥤ ModuleCat.{0} (R i) := Pi.eval _ i

theorem exact_of_ev {T : ShortComplex (Fam R)} (h : ∀ i, (T.map (ev R i)).Exact) : T.Exact := T.exact_iff_isZero_homology.2 <|
  (IsZero.iff_id_eq_zero _).2 <| funext fun i => (((T.map _).exact_iff_isZero_homology.1 (h i)).of_iso (T.mapHomologyIso (ev R i)).symm).eq_of_src ..

variable [∀ i, BigLength (R i)] (U : Ultrafilter I) (c : I → ℝ≥0)

structure Lim where
  S : Type
  [ring : Ring S]
  [algebra : Algebra ℚ S]
  [big : BigLength S]
  Φ : Fam R ⥤ ModuleCat.{0} S
  [additive : Φ.Additive]
  [exact : Φ.PreservesHomology]
  κ : Cardinal.{0}
  tendsto {X : Fam R} {b : ℝ≥0∞} : (∀ i, #(X i) ≤ κ) → b ≠ ∞ → (∀ᶠ i in U, c i * elen (X i) ≤ b) → Tendsto (fun i => c i * elen (X i)) U (𝓝 (elen (Φ.obj X)))

attribute [instance] Lim.ring Lim.algebra Lim.big Lim.additive Lim.exact

def big : Filter (Lim R U c) := atTop.comap Lim.κ

theorem tendsto_lim (f : I → ℝ≥0∞) : Tendsto f U (𝓝 (U.map f).lim) := (U.map f).le_nhds_lim

abbrev famLength : ELength (Fam R) where
  ℓ X := (U.map fun i => c i * elen (X i)).lim
  ℓ_zero {X} z := tendsto_nhds_unique (tendsto_lim ..) (by simp [fun i => elength_zero (M := X i) ((ev R i).map_isZero z)])
  ℓ_add t := tendsto_nhds_unique (tendsto_lim ..) <| ((tendsto_lim ..).add (tendsto_lim ..)).congr fun i =>
    (mul_add ..).symm.trans (congrArg _ (elength_add _ (t.map_of_exact (ev R i))).symm)

variable [ELength (Fam R)] {κ : Cardinal.{0}}

def bounded (κ : Cardinal.{0}) : ObjectProperty (Fam R) := fun X => ℓ X ≠ ∞ ∧ ∀ i, #(X i) ≤ κ

omit [∀ i, BigLength (R i)]

theorem bounded_serre (h : ℵ₀ ≤ κ) : (bounded R κ).IsSerreClass where
  exists_zero := ⟨_, isZero_zero _, by simp [ℓ_zero (isZero_zero _)], fun i =>
    (le_one_iff_subsingleton.2 (ModuleCat.subsingleton_of_isZero ((ev R i).map_isZero (isZero_zero _)))).trans (one_le_aleph0.trans h)⟩
  prop_of_mono f _ q := ⟨ne_top_of_le_ne_top q.1 (le_self_add.trans (add_cor f).le), fun i =>
    (mk_le_of_injective ((ModuleCat.mono_iff_injective ((ev R i).map f)).1 inferInstance)).trans (q.2 i)⟩
  prop_of_epi f _ q := ⟨ne_top_of_le_ne_top q.1 (le_of_epi f), fun i =>
    (mk_le_of_surjective ((ModuleCat.epi_iff_surjective ((ev R i).map f)).1 inferInstance)).trans (q.2 i)⟩
  prop_X₂_of_shortExact {T} t a b := ⟨by simp [ℓ_add t, a.1, b.1], fun i => by
    have t := t.map_of_exact (ev R i)
    choose s e using t.moduleCat_surjective_g
    refine (mk_le_of_surjective (f := fun p : T.X₁ i × T.X₃ i => (T.map (ev R i)).f p.1 + s p.2) fun x => ?_).trans (mul_le_of_le h (a.2 i) (b.2 i))
    obtain ⟨y, k⟩ := (ShortComplex.moduleCat_exact_iff _).1 t.exact (x - s ((T.map (ev R i)).g x)) (by rw [map_sub, e, sub_self])
    exact ⟨(y, _), eq_sub_iff_add_eq.1 k⟩⟩

theorem isBounded : IsBounded (bounded R κ) where
  finite := And.left
  small := by
    choose ι X h using fun i => exists_models (R i) κ
    refine ⟨∀ i, ι i, fun k i => X i (k i), fun Y q => ?_⟩
    choose k e using fun i => h i _ (q.2 i)
    exact ⟨k, ⟨fun i => (e i).some.hom, fun i => (e i).some.inv, funext fun i => (e i).some.3, funext fun i => (e i).some.4⟩⟩
  copresent := by
    choose N inj h using fun i => exists_copresent (R i) κ
    refine ⟨N, ⟨fun g f _ => ?_⟩, fun Y q => ?_⟩
    · choose u e using fun i => @Injective.factors _ _ _ (inj i) _ _ (g i) (f i) ((ev R i).map_mono f)
      exact ⟨u, funext e⟩
    choose j l m e using fun i => h i _ (q.2 i)
    exact ⟨j, l, funext fun i => ModuleCat.hom_ext (LinearMap.ext (e i).apply_apply_eq_zero), ⟨fun _ _ e => funext fun i => (m i).1 _ _ (congrFun e i)⟩,
      exact_of_ev R fun i => (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).2 (e i)⟩

end Limit

namespace Limit
open CategoryTheory Limits RamanujanBound RamanujanBound.Enlarge Filter Topology Cardinal
open scoped ENNReal NNReal ModuleCat.Algebra
variable {G I : Type} {P : Type 1} [Category.{0} P] [Preadditive P] [HasFiniteBiproducts P] {R : Bool → I → Type} [∀ k i, Ring (R k i)] [∀ k i, Algebra ℚ (R k i)]
  [∀ k i, BigLength (R k i)] {U : Ultrafilter I} {c : Bool → I → ℝ≥0} (F : ∀ k, P ⥤ Fam (R k)) [∀ k, (F k).Additive] (X : G → P)

theorem exists_lims (same : ∀ {A B} (f : A ⟶ B), ∃ x ≠ ∞, ∀ k, Tendsto (fun i => c k i * erank ((F k).map f i)) U (𝓝 x))
    {p : ∀ k, Lim (R k) U (c k) → Prop} (h : ∀ k, ∀ᶠ L in big .., p k L) :
    ∃ (S : Type) (_ : Ring S) (_ : Algebra ℚ S) (_ : BigLength S) (Φ : ∀ k, Fam (R k) ⥤ ModuleCat.{0} S) (_ : ∀ k, (Φ k).Additive) (_ : ∀ k, (Φ k).PreservesHomology),
      (∀ k, ∃ κ t, p k ⟨S, Φ k, κ, t⟩) ∧ ∃ e : ∀ a, (Φ true).obj ((F true).obj (X a)) ≅ (Φ false).obj ((F false).obj (X a)),
        ∀ a b (f : X a ⟶ X b), (Φ true).map ((F true).map f) ≫ (e b).hom = (e a).hom ≫ (Φ false).map ((F false).map f) := by
  obtain ⟨b, u⟩ := bddAbove_of_small (s := .range fun x : Bool × G × I => #((F x.1).obj (X x.2.1) x.2.2))
  obtain ⟨κ, inf, l, h⟩ := ((eventually_ge_atTop ℵ₀).and ((eventually_ge_atTop b).and (eventually_all.2 fun k => eventually_comap.1 (h k)))).exists
  let _ k := famLength (R k) U (c k)
  have _ k := bounded_serre (R k) inf
  choose x fin t using @same
  have im k {A B} (f : A ⟶ B) : ℓ (Abelian.image ((F k).map f)) = x f := tendsto_nhds_unique (tendsto_lim ..) <| (t f k).congr fun i =>
    congrArg _ (objectLength_congr (Abelian.PreservesImage.iso (ev (R k) i) ((F k).map f) ≪≫ Abelian.imageIsoImage _ ≪≫ ModuleCat.imageIsoRange _)).symm
  obtain ⟨S, ring, alg, big, Φ, add, ex, len, e⟩ := exists_common F X (fun k => bounded (R k) κ) (fun _ => isBounded _)
    (fun k a => ⟨(tendsto_nhds_unique (tendsto_lim ..) (by simpa using t (𝟙 (X a)) k)).trans_ne (fin _), fun i => (u ⟨(k, a, i), rfl⟩).trans l⟩) (by simp [im])
  refine ⟨S, ring, alg, big, Φ, add, ex, fun k => ⟨κ, fun {Y b} s f l => ?_, h k _ rfl⟩, e⟩
  rw [len k Y ⟨ne_top_of_le_ne_top f (le_of_tendsto (tendsto_lim ..) l), s⟩]
  apply tendsto_lim

end FormsAsCovers.Tests.Limit
