import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.TestFunctionals.Limit
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Diagonal.LatticeTests.FiniteRelations

set_option backward.isDefEq.respectTransparency false

noncomputable section
namespace FormsAsCovers.Summit.Fibres.Finer
open CategoryTheory RamanujanBound Filter Topology

variable {C : Type*} [Category C] [Abelian C] [Length C] (p : Set C) (D : Type*) [Category D] [Abelian D] [Length D]

structure Bounded where
  obj : ℕ → C
  mem (q : ℕ) : obj q ∈ p
  le : ∃ m, ∀ᶠ q in atTop, len (obj q) ≤ m

structure Ultra where
  obj : Bounded p → D
  map {X Y : Bounded p} : (∀ q, X.obj q ⟶ Y.obj q) →+ (obj X ⟶ obj Y)
  comp {X Y Z : Bounded p} (f : ∀ q, X.obj q ⟶ Y.obj q) (g : ∀ q, Y.obj q ⟶ Z.obj q) : map f ≫ map g = map fun q => f q ≫ g q
  id (X : Bounded p) : map (fun q => 𝟙 (X.obj q)) = 𝟙 _
  rank {X Y : Bounded p} (f : ∀ q, X.obj q ⟶ Y.obj q) : Tendsto (fun q => rank (f q)) (hyperfilter ℕ) (𝓝 (rank (map f)))

variable {p D} (U : Ultra p D)

abbrev steady {X : C} (m : X ∈ p) : Bounded p := ⟨fun _ => X, fun _ => m, _, .of_forall fun _ => le_rfl⟩

theorem Ultra.isIso {X Y : Bounded p} {f : ∀ q, X.obj q ⟶ Y.obj q} (h : Tendsto (fun q => isoError (f q)) atTop (𝓝 0)) : IsIso (U.map f) := by
  refine isoError_eq_zero_iff.1 (tendsto_nhds_unique ?_ (h.mono_left Nat.hyperfilter_le_atTop))
  simpa only [isoError_eq, U.id, rank_of_mono (𝟙 _)] using ((U.rank fun q => 𝟙 (X.obj q)).add (U.rank fun q => 𝟙 (Y.obj q))).sub ((U.rank f).const_mul 2)

variable {G 𝔽 : Type} [AddCommGroup G] [Module ℝ G] [Ring 𝔽]

variable (p) in
structure Rows (near : G → AddSubgroup 𝔽) (L : G) where
  obj : G → C
  small (a : G) : obj a ∈ p
  act (a b : G) : 𝔽 → (obj a ⟶ obj b)
  one (a : G) : act a a 1 = 𝟙 _
  add {a b : G} {s t : 𝔽} : s ∈ near (b - a) → t ∈ near (b - a) → act a b (s + t) = act a b s + act a b t
  mul {a b c : G} {s t : 𝔽} : s ∈ near (b - a) → t ∈ near (c - b) → act a b s ≫ act b c t = act a c (t * s)
  mem {θ : ℝ} : 0 ≤ θ → 1 ∈ near (θ • L)
  thick (a : G) : Tendsto (fun θ : ℝ => isoError (act a (a + θ • L) 1)) (𝓝[≥] 0) (𝓝 0)

namespace Rows
variable {near : G → AddSubgroup 𝔽} {L a b c : G} (M : Rows p near L) {s t : ℕ → 𝔽}

theorem tendsto (a) (ρ : ℕ) : Tendsto (fun q : ℕ => isoError (M.act a (a + (ρ / (q + 1) : ℝ) • L) 1)) atTop (𝓝 0) :=
  (M.thick a).comp (tendsto_nhdsWithin_iff.2 ⟨by simpa using! (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul (ρ : ℝ), .of_forall fun _ => Set.mem_Ici.2 (by positivity)⟩)

abbrev now (a : G) := steady (M.small a)

abbrev shiftedBoundedSequence (a : G) (ρ : ℕ) : Bounded p := ⟨fun q => M.obj (a + (ρ / (q + 1) : ℝ) • L), fun _ => M.small _, len (M.obj a) + 1,
  ((M.tendsto a ρ).eventually_le_const one_pos).mono fun q l => by rw [isoError_eq] at l; linarith [rank_le_src (M.act a (a + (ρ / (q + 1) : ℝ) • L) 1)]⟩

def up (a b : G) (s : ℕ → 𝔽) (ρ : ℕ) : U.obj (M.now a) ⟶ U.obj (M.shiftedBoundedSequence b ρ) := U.map fun q => M.act _ _ (s q)

instance (ρ) : IsIso (M.up U a a 1 ρ) := U.isIso (M.tendsto a ρ)

variable (near L) in
def HasVanishingExtraDegree (g : G) (s : ℕ → 𝔽) : Prop := ∀ᶠ ρ : ℕ in atTop, ∀ q : ℕ, s q ∈ near (g + (ρ / (q + 1) : ℝ) • L)

def Acts (s : ℕ → 𝔽) (f : U.obj (M.now a) ⟶ U.obj (M.now b)) : Prop := ∀ᶠ ρ in atTop, f ≫ M.up U b b 1 ρ = M.up U a b s ρ

variable {U M}

theorem comp_up {f ρ} (x : ∀ q : ℕ, s q ∈ near (b - a + ((ρ : ℕ) / (q + 1) : ℝ) • L)) (e : f ≫ M.up U b b 1 ρ = M.up U a b s ρ) (y : HasVanishingExtraDegree near L (c - b) t) :
    ∀ᶠ σ in atTop, f ≫ M.up U b c t σ = M.up U a c (t * s) σ := by
  rw [← map_add_atTop_eq_nat ρ]
  refine Eventually.mono (f := atTop) y fun σ y => ?_
  have key {a s} (x : ∀ q : ℕ, s q ∈ near (b - a + (ρ / (q + 1) : ℝ) • L)) :
      M.up U a c (t * s) (σ + ρ) = M.up U a b s ρ ≫ U.map (Y := M.shiftedBoundedSequence c (σ + ρ)) fun q => M.act _ _ (t q) :=
    ((U.comp ..).trans (congrArg _ (funext fun q => M.mul (by rw [add_sub_right_comm]; exact x q) (by convert y q using 2; module)))).symm
  change f ≫ M.up U b c t (σ + ρ) = M.up U a c _ (σ + ρ)
  rw [key x, ← e, Category.assoc, ← key fun _ => by simpa using M.mem (by positivity), mul_one]

theorem Acts.unique {f g : U.obj (M.now a) ⟶ U.obj (M.now b)} (x : M.Acts U s f) (y : M.Acts U s g) : f = g :=
  let ⟨ρ, x, y⟩ := (Eventually.and x y).exists; (cancel_mono (M.up U b b 1 ρ)).1 (x.trans y.symm)

variable (U M)

theorem exists_acts (x : HasVanishingExtraDegree near L (b - a) s) : ∃ f : U.obj (M.now a) ⟶ U.obj (M.now b), M.Acts U s f := by
  obtain ⟨ρ, x⟩ := Eventually.exists x
  exact ⟨M.up U a b s ρ ≫ inv (M.up U b b 1 ρ), by
    simpa only [one_mul] using! comp_up (t := 1) (c := b) x (by simp) (.of_forall fun _ _ => by simpa using M.mem (by positivity))⟩

theorem acts_const {s} (m : s ∈ near (b - a)) : M.Acts U (fun _ => s) (U.map (X := M.now a) (Y := M.now b) fun _ => M.act a b s) := .of_forall fun _ =>
  (U.comp ..).trans (congrArg _ (funext fun _ => (M.mul m (by simpa using M.mem (by positivity))).trans (congrArg _ (one_mul s))))

variable {B : Type} [DecidableEq G] [Ring B] {𝒜 : G → AddSubgroup B} [GradedRing 𝒜] {φ : B →+* ℕ → 𝔽} (h : ∀ g, ∀ x ∈ 𝒜 g, HasVanishingExtraDegree near L g (φ x))

def part (a b : G) (x : B) := (M.exists_acts U (h _ _ (DirectSum.decompose 𝒜 x (b - a)).2)).choose

theorem acts_part (a b x) : M.Acts U (φ (DirectSum.decompose 𝒜 x (b - a))) (M.part U h a b x) := (M.exists_acts U (h _ _ (DirectSum.decompose 𝒜 x (b - a)).2)).choose_spec

def action (a b : G) : B →+ (U.obj (M.now a) ⟶ U.obj (M.now b)) := .mk' (M.part U h a b) fun x y => (M.acts_part U h ..).unique <| by
  filter_upwards [M.acts_part U h a b x, M.acts_part U h a b y, h _ _ (DirectSum.decompose 𝒜 x (b - a)).2, h _ _ (DirectSum.decompose 𝒜 y (b - a)).2] with ρ e k i j
  simp only [← add_sub_right_comm] at i j
  rw [Preadditive.add_comp, e, k, DirectSum.decompose_add, DirectSum.add_apply, AddSubgroup.coe_add, map_add]
  exact (U.map.map_add ..).symm.trans (congrArg _ (funext fun q => (M.add (i q) (j q)).symm))

abbrev module : GrMod 𝒜 D where
  obj a := U.obj (M.now a)
  act := M.action U h
  act_of_ne {g a b x} m ne := ((M.acts_part U h a b x).unique (by
    simpa [DirectSum.decompose_of_mem_ne 𝒜 m (mt add_eq_of_eq_sub ne)] using! M.acts_part U h a b 0)).trans (M.action U h a b).map_zero
  act_one a := (M.acts_part U h a a 1).unique (.of_forall fun _ => by
    rw [DirectSum.decompose_of_mem_same 𝒜 (sub_self a ▸ SetLike.one_mem_graded 𝒜), map_one, Category.id_comp])
  act_mul {g a b x} c y m e := (M.acts_part U h a c _).unique <| by
    obtain rfl := eq_sub_of_add_eq e
    obtain ⟨ρ, i, e⟩ := (Eventually.and (h _ _ m) (DirectSum.decompose_of_mem_same 𝒜 m ▸ M.acts_part U h a b x :)).exists
    rw [← sub_add_sub_cancel c b a, DirectSum.coe_decompose_mul_add_of_right_mem 𝒜 m, map_mul]
    filter_upwards [M.acts_part U h b c y, comp_up i e (h _ _ (DirectSum.decompose 𝒜 y (c - b)).2)] with σ k e
    exact (Category.assoc ..).trans ((congrArg _ k).trans e)

theorem act_const {x s} (m : x ∈ 𝒜 (b - a)) (k : s ∈ near (b - a)) (e : φ x = fun _ => s) : (M.module U h).act a b x = U.map (X := M.now a) (Y := M.now b) fun _ => M.act a b s :=
  (M.acts_part U h a b x).unique (by rw [DirectSum.decompose_of_mem_same 𝒜 m, e]; exact M.acts_const U k)

end Rows

open GenericFibreTheory.Rational Tests.Limit Transport.Frame in
theorem exists_ultra {ι R : Type} [Ring R] [Algebra ℚ R] [BigLength R] (X : ι → GenericFibreTheory.Rational.Spaces R) :
    ∃ (S : Type) (_ : Ring S) (_ : Algebra ℚ S) (_ : BigLength S), Nonempty (Ultra (.range X) (GenericFibreTheory.Rational.Spaces S)) := by
  obtain ⟨L, h⟩ := (Diagonal.PartialClassEmbedding.eventually_sees (R := fun _ : ℕ => R) (U := hyperfilter ℕ) (c := 1) fun i _ => (points R).obj (X i).obj).exists
  let F (Y : Bounded (.range X)) : Fam fun _ : ℕ => R := fun q => (points R).obj (Y.obj q).obj
  have sees (Y) : Generic.Sees L (F Y) := ⟨fun q => by obtain ⟨i, e⟩ := Y.mem q; have := h i q; rwa [e] at this, Y.le.choose.toNNReal, Nat.hyperfilter_le_atTop <|
    Y.le.choose_spec.mono fun q l => (one_mul _).trans_le ((length_points_obj _).trans_le (ENNReal.ofReal_le_ofReal l))⟩
  let f {Y Z : Bounded (.range X)} (f : ∀ q, Y.obj q ⟶ Z.obj q) : F Y ⟶ F Z := fun q => (points R).map (f q).hom
  let Φ := L.Φ ⋙ toQuot L.S
  refine ⟨L.S, inferInstance, inferInstance, inferInstance, ⟨fun Y => ⟨Φ.obj (F Y), serreQuotientLength_obj.trans_ne (sees Y).finite⟩, .mk' (fun g => ObjectProperty.homMk (Φ.map (f g))) fun a b =>
    ObjectProperty.hom_ext _ ((congrArg Φ.map (funext fun _ => (points R).map_add)).trans (Φ.map_add (f := f a) (g := f b))),
    fun a b => ObjectProperty.hom_ext _ ((Φ.map_comp ..).symm.trans (congrArg Φ.map (funext fun _ => ((points R).map_comp ..).symm))),
    fun Y => ObjectProperty.hom_ext _ ((congrArg Φ.map (funext fun _ => (points R).map_id _)).trans (Φ.map_id (F Y))), fun {Y Z} g => ?_⟩⟩
  rw [Language.Thick.rank_eq_erank _ (L.Φ.map (f g)) (.refl _)]
  exact ((sees Z).tendsto _).congr fun q => by simp [f, erank_points, rank_nonneg]

end FormsAsCovers.Summit.Fibres.Finer
