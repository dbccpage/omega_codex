import Gln.GaussianModel.AllRanks.LefschetzLift.SheafOverModule
import Gln.GaussianModel.FormsAsCovers.SheafTests.Complexes.Limit.ModuleFamilyLimits

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace FormsAsCovers.Near.Lift
open CategoryTheory Limits RamanujanBound RamanujanBound.Enlarge Function GaussianFoundations.Laurent Tests.Limit Cardinal Submodule
open Grand.Lift (Carrier moduleProduct vec)
open scoped ModuleCat.Algebra
variable {R S T K : Type} [Ring R] [Ring S] [Ring T] [OpField K] {M N P : Type} [AddCommGroup M] [AddCommGroup N] [AddCommGroup P] [Module R M] [Module R N] [Module R P]

variable (R S) in
structure Carry where
  Φ : ModuleCat.{0} R ⥤ ModuleCat.{0} S
  [additive : Φ.Additive]
  exact {X : ShortComplex _} : X.Exact → (X.map Φ).Exact

namespace Carry
attribute [instance] additive
variable (c : Carry R S) {f g : M →ₗ[R] N} {X Y : Submodule R M}

abbrev comp (d : Carry S T) : Carry R T := ⟨c.Φ ⋙ d.Φ, fun h => d.exact (c.exact h)⟩

variable (M) in
abbrev obj : Type := c.Φ.obj (.of R M)

def up : (M →ₗ[R] N) →+ c.obj M →ₗ[S] c.obj N := .mk' (fun f => (c.Φ.map (ModuleCat.ofHom f)).hom) fun f g =>
  congrArg ModuleCat.Hom.hom (c.Φ.map_add (f := ModuleCat.ofHom f) (g := ModuleCat.ofHom g))

theorem up_up (f : M →ₗ[R] N) (g : N →ₗ[R] P) (x) : c.up g (c.up f x) = c.up (g ∘ₗ f) x :=
  congr(ModuleCat.Hom.hom $(c.Φ.map_comp (ModuleCat.ofHom f) (ModuleCat.ofHom g)) x).symm

@[simp] theorem up_id (x) : c.up (.id (M := M)) x = x := congr(ModuleCat.Hom.hom $(c.Φ.map_id (.of R M)) x)

def ring : Module.End R M →+* Module.End S (c.obj M) :=
  .mk' ⟨⟨c.up, LinearMap.ext c.up_id⟩, fun f g => LinearMap.ext fun x => (c.up_up g f x).symm⟩ c.up.map_add

theorem up_exact {g : N →ₗ[R] P} (h : Exact f g) : Exact (c.up f) (c.up g) := (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).1 <|
  c.exact (X := .moduleCatMk f g h.linearMap_comp_eq_zero) ((ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).2 h)

theorem injective (h : Function.Injective f) : Function.Injective (c.up f) := by simpa using c.up_exact ((LinearMap.exact_zero_iff_injective M f).2 h)

theorem surjective (h : Surjective f) : Surjective (c.up f) := by simpa using c.up_exact ((LinearMap.exact_zero_iff_surjective M f).2 h)

def sub (X : Submodule R M) : Submodule S (c.obj M) := (c.up X.subtype).range

theorem sub_range : c.sub f.range = (c.up f).range := by
  ext; simp only [sub, LinearMap.mem_range, (c.surjective f.surjective_rangeRestrict).exists, up_up]; rfl

theorem sub_map : c.sub (X.map f) = (c.sub X).map (c.up f) := by
  rw [← LinearMap.range_domRestrict, sub_range]; ext; simp [sub, up_up]; rfl

theorem sub_mono (l : X ≤ Y) : c.sub X ≤ c.sub Y := fun _ ⟨x, e⟩ => ⟨_, (c.up_up (inclusion l) _ x).trans e⟩

theorem up_mem {Y} (h : ∀ x ∈ X, f x ∈ Y) {x} (m : x ∈ c.sub X) : c.up f x ∈ c.sub Y := c.sub_mono (map_le_iff_le_comap.2 h) (c.sub_map.ge (mem_map_of_mem m))

theorem eq_on (h : ∀ x ∈ X, f x = g x) {x} : x ∈ c.sub X → c.up f x = c.up g x := by
  rintro ⟨x, rfl⟩; rw [up_up, up_up, LinearMap.ext (f := f ∘ₗ X.subtype) (g := g ∘ₗ X.subtype) fun x => h x x.2]

theorem sub_ker : c.sub (X ⊓ f.ker) = c.sub X ⊓ (c.up f).ker := by
  refine le_antisymm (le_inf (c.sub_mono inf_le_left) fun x m => (c.eq_on (g := 0) (fun _ => And.right) m).trans (by simp)) ?_
  rintro _ ⟨⟨x, rfl⟩, z⟩
  exact c.up_mem (f := X.subtype) (X := (f ∘ₗ X.subtype).ker) (Y := X ⊓ f.ker) (fun x m => ⟨x.2, m⟩) ((c.up_exact (f ∘ₗ X.subtype).exact_subtype_ker_map x).1 ((c.up_up ..).symm.trans z))

variable (M) in
def Keeps [BigLength R] [BigLength S] : Prop := moduleLength S (c.obj M) = moduleLength R M

end Carry

section
variable {I : Type} (R : I → Type) [∀ i, Ring (R i)] [∀ i, BigLength (R i)]

local instance sumLength : ELength (Fam R) where
  ℓ X := ∑' i, elen (X i)
  ℓ_zero {X} z := ENNReal.tsum_eq_zero.2 fun i => elength_zero ((ev R i).map_isZero z)
  ℓ_add t := (tsum_congr fun i => elength_add _ (t.map_of_exact (ev R i))).trans ENNReal.tsum_add

theorem exists_sums {G : Type} {P : Type 1} [Category.{0} P] [Preadditive P] [HasFiniteBiproducts P] {R : Bool → I → Type} [∀ k i, Ring (R k i)]
    [∀ k i, Algebra ℚ (R k i)] [∀ k i, BigLength (R k i)] (F : ∀ k, P ⥤ Fam (R k)) [∀ k, (F k).Additive] (X : G → P) (κ : Cardinal.{0})
    (same : ∀ {A B} (f : A ⟶ B) i, erank ((F true).map f i) = erank ((F false).map f i)) (fin : ∀ k a, ∑' i, elen ((F k).obj (X a) i) ≠ ⊤) :
    ∃ (S : Type) (_ : Ring S) (_ : Algebra ℚ S) (_ : BigLength S) (Φ : ∀ k, Fam (R k) ⥤ ModuleCat.{0} S) (_ : ∀ k, (Φ k).Additive), (∀ k, (Φ k).PreservesHomology) ∧
      (∀ k (Y : Fam _), (∀ i, #(Y i) ≤ κ) → ∑' i, elen (Y i) ≠ ⊤ → elen ((Φ k).obj Y) = ∑' i, elen (Y i)) ∧
      ∃ e : ∀ a, (Φ true).obj ((F true).obj (X a)) ≅ (Φ false).obj ((F false).obj (X a)),
        ∀ a b (f : X a ⟶ X b), (Φ true).map ((F true).map f) ≫ (e b).hom = (e a).hom ≫ (Φ false).map ((F false).map f) := by
  obtain ⟨μ, le⟩ := bddAbove_of_small (s := .range fun p : Bool × G × I => #((F p.1).obj (X p.2.1) p.2.2))
  have this k := bounded_serre (R k) (κ := ℵ₀ ⊔ (κ ⊔ μ)) le_sup_left
  obtain ⟨S, _, a, _, Φ, b, c, len, e⟩ := exists_common F X (fun k => bounded (R k) (ℵ₀ ⊔ (κ ⊔ μ))) (fun _ => isBounded _)
    (fun k a => ⟨fin k a, fun i => (le ⟨(k, a, i), rfl⟩).trans (by simp)⟩) fun f => tsum_congr fun i => by
      have this k : elen (Abelian.image ((F k).map f) i) = erank ((F k).map f i) :=
        moduleLength_congr (Abelian.PreservesImage.iso (ev _ i) ((F k).map f) ≪≫ Abelian.imageIsoImage _ ≪≫ ModuleCat.imageIsoRange _).toLinearEquiv
      exact (this true).trans ((same f i).trans (this false).symm)
  exact ⟨S, _, a, _, Φ, b, c, fun k Y l f => len k Y ⟨f, fun i => (l i).trans (by simp)⟩, e⟩

open ZeroObject in
theorem exists_joint [∀ i, Algebra ℚ (R i)] (κ : Cardinal.{0}) : ∃ (S : Type) (_ : Ring S) (_ : Algebra ℚ S) (_ : BigLength S), ∀ i, ∃ c : Carry (R i) S,
    ∀ (M : Type) [AddCommGroup M] [Module (R i) M], #M ≤ κ → moduleLength (R i) M ≠ ⊤ → c.Keeps M := by
  classical
  have := Abelian.hasFiniteBiproducts (C := Fam R)
  obtain ⟨S, _, a, _, Φ, _, ex, len, -⟩ := exists_sums (R := fun _ => R) (fun _ => 𝟭 _) Empty.elim κ (fun _ _ => rfl) nofun
  refine ⟨S, _, a, ‹_›, fun i => ?_⟩
  have this j : ∃ G : ModuleCat.{0} (R i) ⥤ ModuleCat.{0} (R j), ∃ _ : G.Additive, (∀ X : ShortComplex _, X.Exact → (X.map G).Exact) ∧
      ∀ X, #(G.obj X) ≤ #X ∧ elen (G.obj X) = if j = i then elen X else 0 := by
    obtain rfl | n := eq_or_ne j i
    · exact ⟨𝟭 _, inferInstance, fun _ => id, by simp⟩
    have z := ModuleCat.isZero_of_subsingleton (.of (R j) Unit)
    exact ⟨(Functor.const _).obj (.of _ Unit), ⟨z.eq_of_src ..⟩, fun _ _ => ShortComplex.exact_of_isZero_X₂ _ z, fun X =>
      ⟨mk_le_of_injective (f := fun _ : Unit => (0 : X)) fun _ _ _ => rfl, (elength_zero z).trans (ite_eq_right n).symm⟩⟩
  choose G add exact size using this
  have : (Functor.pi' G).Additive := ⟨funext fun j => (G j).map_add⟩
  refine ⟨⟨Functor.pi' G ⋙ Φ true, fun {X} h => (exact_of_ev R (T := X.map (Functor.pi' G)) fun j => exact j X h).map (Φ true)⟩, fun M _ _ l fin => ?_⟩
  have e : ∑' j, elen ((G j).obj (.of _ M)) = moduleLength (R i) M := (tsum_congr fun j => (size j _).2).trans (tsum_ite_eq ..)
  exact (len true _ (fun j => (size j _).1.trans l) (e.trans_ne fin)).trans e

end

variable [BigLength R] {I : Type}

local instance instPreadditiveForallMat_SingleObj : Preadditive (I → Mat_ (SingleObj K)) where
  homGroup X Y := inferInstanceAs (AddCommGroup (∀ i, X i ⟶ Y i))
  add_comp _ _ _ f g h := funext fun i => Preadditive.add_comp _ _ _ (f i) (g i) (h i)
  comp_add _ _ _ f g h := funext fun i => Preadditive.comp_add _ _ _ (f i) (g i) (h i)

variable (I K) in
abbrev Frees := ObjectProperty.FullSubcategory fun X : I → Mat_ (SingleObj K) => ∀ᶠ i in Filter.cofinite, IsZero (X i)

open ZeroObject ObjectProperty in
instance : HasFiniteBiproducts (Frees K I) := by
  have : HasZeroObject (Frees K I) :=
    ⟨⟨fun _ => 0, .of_forall fun _ => isZero_zero _⟩, (IsZero.iff_id_eq_zero _).2 (hom_ext _ (funext fun _ => (isZero_zero _).eq_of_src ..))⟩
  have := hasBinaryBiproducts_of_finite_biproducts (Mat_ (SingleObj K))
  have : HasBinaryBiproducts (Frees K I) := ⟨fun x y =>
    let b i := BinaryBiproduct.bicone (x.1 i) (y.1 i)
    hasBinaryBiproduct_of_total ⟨⟨(b · |>.pt), (x.2.and y.2).mono fun _ => (biprod_isZero_iff ..).2⟩, homMk (b · |>.fst), homMk (b · |>.snd), homMk (b · |>.inl),
      homMk (b · |>.inr), hom_ext _ (funext (b · |>.inl_fst)), hom_ext _ (funext (b · |>.inl_snd)), hom_ext _ (funext (b · |>.inr_fst)),
      hom_ext _ (funext (b · |>.inr_snd))⟩ (hom_ext _ (funext fun i => biprod.total (X := x.1 i) (Y := y.1 i)))⟩
  have := hasFiniteProducts_of_has_binary_and_terminal (C := Frees K I)
  exact .of_hasFiniteProducts

theorem mlen_pi_eq_sum {M : I → Type} [∀ i, AddCommGroup (M i)] [∀ i, Module R (M i)] (s : Finset I) (X : ∀ i, Submodule R (M i)) (h : ∀ i ∉ s, X i = ⊥) :
    moduleLength R (pi .univ X) = ∑ i ∈ s, moduleLength R (X i) := by
  classical
  induction s using Finset.induction generalizing X with
  | empty => rw [show X = fun _ => ⊥ from funext (by simpa using h), pi_univ_bot]; simp
  | insert i s n ih =>
    rw [← Grand.Lift.moduleLength_ker_add_map (LinearMap.proj i), Finset.sum_insert n, add_comm, show pi .univ X ⊓ _ = pi .univ (update X i ⊥) from ?_,
      ih _ fun j m => by by_cases e : j = i <;> aesop, show (pi .univ X).map (.proj i) = X i from
        le_antisymm (map_le_iff_le_comap.2 fun _ m => m i trivial) fun x m => ⟨_, le_comap_single_pi X m, by simp⟩]
    · exact congrArg _ (Finset.sum_congr rfl fun j m => by rw [update_of_ne (by grind)])
    · ext x; simp only [mem_inf, mem_pi, Set.mem_univ, true_implies, forall_update_iff X fun j (Y : Submodule R (M j)) => x j ∈ Y]
      exact ⟨fun h => ⟨h.2, fun j _ => h.1 j⟩, fun h => ⟨fun j => (eq_or_ne j i).elim (fun e => e ▸ bot_le (a := X i) h.1) (h.2 j), h.1⟩⟩

def matrixOn {ι κ : Type} [Fintype ι] (M : Carrier K R) (a : ι → κ → K) : (ι → M.V) →ₗ[R] κ → M.V := ∑ i, vec M.φ (a i) ∘ₗ .proj i

theorem matrixOn_apply {ι κ : Type} [Fintype ι] (M : Carrier K R) (a : ι → κ → K) (v k) : matrixOn M a v k = ∑ i, M.φ (a i k) (v i) := by simp [matrixOn]

theorem mlen_matrixOn_range_eq_mul {ι κ : Type} [Fintype ι] [Fintype κ] (M : Carrier K R) (a : ι → κ → K) :
    moduleLength R (matrixOn M a).range = moduleLength R M.V * QuaternionForms.Rk (span Kᵐᵒᵖ (.range a)) ⊥ := by
  classical
  rw [show (matrixOn M a).range = moduleProduct M.φ (span _ (.range a)) from le_antisymm ?_ (Grand.Lift.moduleProduct_span_le_iff.2 (Set.forall_mem_range.2 fun i v => ⟨Pi.single i v, ?_⟩))]
  · simpa using Grand.Lift.Seen.gauge_moduleProduct_bot (φ := M.φ) (F := .univ) (Grand.ParametrisedFamilies.gauge R) (by simpa using M.fin) (fun _ _ z => funext (by simpa using z))
      (fg_span (Set.finite_range a))
  · rintro _ ⟨v, rfl⟩; rw [matrixOn, LinearMap.sum_apply]; exact sum_mem fun i _ => Grand.Lift.vec_mem (subset_span (Set.mem_range_self i)) _
  · ext; rw [matrixOn_apply, Fintype.sum_eq_single i] <;> simp +contextual

abbrev diagram₀ (M : I → Carrier K R) : (I → Mat_ (SingleObj K)) ⥤ ModuleCat.{0} R where
  obj X := .of R (∀ i, (X i).ι → (M i).V)
  map f := ModuleCat.ofHom (.pi fun i => matrixOn (M i) (f i) ∘ₗ .proj i)
  map_id X := ModuleCat.hom_ext <| LinearMap.ext fun v => funext₂ fun i k => (matrixOn_apply ..).trans <|
    (Fintype.sum_eq_single k fun j n => congr((M i).φ $(Mat_.id_apply_of_ne (X i) j k n) _).trans (by simp)).trans
      (congr((M i).φ $(Mat_.id_apply_self (X i) k) _).trans congr($((M i).φ.map_one) _))
  map_comp {X Y Z} f g := ModuleCat.hom_ext <| LinearMap.ext fun v => funext₂ fun i k => by
    have this (a : (X i).ι → (Y i).ι → K) (b : _ → (Z i).ι → K) : matrixOn (M i) (fun j k => ∑ l, b l k * a j l) (v i) k = matrixOn _ b (matrixOn _ a (v i)) k := by
      simpa [matrixOn_apply] using Finset.sum_comm
    exact this (f i) (g i)

instance (M : I → Carrier K R) : (diagram₀ M).Additive := ⟨fun {X Y f g} => ModuleCat.hom_ext <| LinearMap.ext fun v => funext₂ fun i k =>
  (by simp [matrixOn_apply, Finset.sum_add_distrib] : ∀ a b : (X i).ι → (Y i).ι → K, matrixOn (M i) (a + b) (v i) k = matrixOn _ a (v i) k + matrixOn _ b (v i) k) (f i) (g i)⟩

abbrev diagram (M : I → Carrier K R) : Frees K I ⥤ ModuleCat.{0} R := ObjectProperty.ι _ ⋙ diagram₀ M

theorem erank_diagram (M : I → Carrier K R) {X Y} (f : X ⟶ Y) :
    erank ((diagram M).map f) = ∑ i ∈ (Filter.eventually_cofinite.1 X.2).toFinset, moduleLength R (matrixOn (M i) (f.hom i)).range := by
  refine .trans (moduleLength_congr (.ofEq _ _ ?_)) (mlen_pi_eq_sum _ _ fun i n => LinearMap.range_eq_bot.2 ?_)
  · exact le_antisymm (fun _ ⟨v, e⟩ i _ => ⟨v i, congrFun e i⟩) fun _ m => ⟨fun i => (m i trivial).choose, funext fun i => (m i trivial).choose_spec⟩
  · rw [IsZero.eq_of_src (by simpa using n) (f.hom i) 0]
    exact LinearMap.ext fun v => funext fun k => (matrixOn_apply ..).trans (Finset.sum_eq_zero fun j _ => congr($((M i).φ.map_zero) _))

theorem exists_glue {R : Bool → Type} [∀ k, Ring (R k)] [∀ k, Algebra ℚ (R k)] [∀ k, BigLength (R k)] (M : ∀ k, I → Carrier K (R k))
    (same : ∀ i, moduleLength (R true) (M true i).V = moduleLength (R false) (M false i).V) (κ : Cardinal.{0}) :
    ∃ (S : Type) (_ : Ring S) (_ : Algebra ℚ S) (_ : BigLength S) (c : ∀ k, Carry (R k) S),
      (∀ k (M : Type) [AddCommGroup M] [Module (R k) M], #M ≤ κ → moduleLength (R k) M ≠ ⊤ → (c k).Keeps M) ∧
      ∀ i, ∃ e : (c true).obj (M true i).V ≃ₗ[S] (c false).obj (M false i).V, ∀ x v, e ((c true).up ((M true i).φ x) v) = (c false).up ((M false i).φ x) (e v) := by
  classical
  let one k : ModuleCat.{0} (R k) ⥤ Fam fun _ : Unit => R k := Functor.pi' fun _ => 𝟭 _
  have _ k : (one k).Additive := ⟨rfl⟩
  let X i : Frees K I := ⟨fun j => ⟨PLift (i = j), fun _ => .star K⟩,
    (Filter.eventually_cofinite_ne i).mono fun _ n => (IsZero.iff_id_eq_zero _).2 (funext fun e => (n e.1.symm).elim)⟩
  let scalar i (x : K) : X i ⟶ X i := ObjectProperty.homMk fun _ _ _ => x
  have this k i : ∃ e : (M k i).V ≃ₗ[R k] (diagram (M k)).obj (X i), ∀ x, ((diagram (M k)).map (scalar i x)).hom ∘ₗ e = e ∘ₗ (M k i).φ x := by
    let e : (∀ j, PLift (i = j) → (M k j).V) ≃ₗ[R k] (M k i).V :=
      ⟨⟨⟨(· i ⟨rfl⟩), fun _ _ => rfl⟩, fun _ _ => rfl⟩, fun v _ h => h.1 ▸ v, fun _ => funext₂ (by rintro _ ⟨rfl⟩; rfl), fun _ => rfl⟩
    exact ⟨e.symm, fun x => LinearMap.ext fun v => e.injective ((matrixOn_apply ..).trans (Fintype.sum_subsingleton _ (PLift.up (rfl : i = i))))⟩
  choose d comm using this
  obtain ⟨S, _, a, big, Φ, _, ex, len, e, nat⟩ := exists_sums (fun k => diagram (M k) ⋙ one k) X κ
    (fun f _ => (erank_diagram _ f).trans (.trans (by simp only [mlen_matrixOn_range_eq_mul, same]) (erank_diagram _ f).symm))
    fun k i => (tsum_eq_single () nofun).trans_ne ((moduleLength_congr (d k i)).symm.trans_ne (M k i).fin)
  let c k : Carry (R k) S := ⟨one k ⋙ Φ k, fun {X} h => (exact_of_ev _ (T := X.map (one k)) fun _ => h).map (Φ k)⟩
  refine ⟨S, _, a, big, c, fun k M _ _ l fin => (len k ((one k).obj (.of _ M)) (fun _ => l)
    ((tsum_eq_single () nofun).trans_ne fin)).trans (tsum_eq_single () nofun), fun i => ?_⟩
  let u k := LinearEquiv.ofBijective ((c k).up (d k i).toLinearMap) ⟨(c k).injective (d k i).injective, (c k).surjective (d k i).surjective⟩
  have this k x v : (c k).up ((diagram (M k)).map (scalar i x)).hom (u k v) = u k ((c k).up ((M k i).φ x) v) :=
    ((c k).up_up ..).trans (congr((c k).up $(comm k i x) v).trans ((c k).up_up ..).symm)
  refine ⟨u true ≪≫ₗ (e i).toLinearEquiv ≪≫ₗ (u false).symm, fun x v => (u false).symm_apply_eq.2 ?_⟩
  exact (congrArg (e i).hom (this true x v).symm).trans (congr($(nat i i (scalar i x)) (u true v)).trans
    (.trans (congrArg ((c false).up ((diagram (M false)).map (scalar i x)).hom) ((u false).apply_symm_apply ((e i).hom (u true v))).symm) (this false x _)))

theorem exists_glue₂ [Algebra ℚ R] [Algebra ℚ T] [BigLength T] (M : I → Carrier K R) (N : I → Carrier K T) (same : ∀ i, moduleLength R (M i).V = moduleLength T (N i).V)
    (κ : Cardinal.{0}) : ∃ (S : Type) (_ : Ring S) (_ : Algebra ℚ S) (_ : BigLength S) (c : Carry R S) (d : Carry T S),
      (∀ (M : Type) [AddCommGroup M] [Module R M], #M ≤ κ → moduleLength R M ≠ ⊤ → c.Keeps M) ∧ (∀ (M : Type) [AddCommGroup M] [Module T M], #M ≤ κ → moduleLength T M ≠ ⊤ → d.Keeps M) ∧
      ∀ i, ∃ e : c.obj (M i).V ≃ₗ[S] d.obj (N i).V, ∀ x v, e (c.up ((M i).φ x) v) = d.up ((N i).φ x) (e v) := by
  obtain ⟨S, a, b, c, d, k, e⟩ := @exists_glue K _ I (fun k => k.rec T R) (fun k => k.rec ‹Ring T› ‹Ring R›) (fun k => k.rec ‹Algebra ℚ T› ‹Algebra ℚ R›)
    (fun k => k.rec ‹BigLength T› ‹BigLength R›) (fun k => k.rec N M) same κ
  exact ⟨S, a, b, c, d true, d false, k true, k false, e⟩

end FormsAsCovers.Near.Lift
