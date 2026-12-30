import Gln.GaussianModel.FormsAsCovers.HallTheorem.Gluing.Main
import Gln.GaussianModel.FormsAsCovers.NearClass.Lift.LengthIsomorphism
import Gln.GaussianModel.Ramanujan.LengthCategory.Freyd.SmallValues
import Mathlib.Algebra.Category.ModuleCat.Adjunctions
import Mathlib.CategoryTheory.Category.Quiv

set_option backward.isDefEq.respectTransparency false

noncomputable section

namespace FormsAsCovers.Summit.Near.Copy

open CategoryTheory Limits RamanujanBound FormsAsCovers.Hall Function Submodule
open Grand.Lift (Values moduleLength_ker_add_map)
open FormsAsCovers.Near.Lift (Carry)
open scoped ModuleCat.Algebra

structure Grows (W : Values) where
  next : Values
  sub : BoundedLatticeHom W.Sub next.Sub
  op : W.End →+* next.End
  len (X) : moduleLength next.R (sub X) = moduleLength W.R X
  map (f X) : (sub X).map (op f) = sub (X.map f)
  comap (f X) : (sub X).comap (op f) = sub (X.comap f)

variable {W : Values}

theorem Grows.len_top (g : Grows W) : moduleLength g.next.R g.next.V = moduleLength W.R W.V := by have := g.len ⊤; rw [TopHomClass.map_top] at this; simpa using this

theorem Grows.rel (g : Grows W) (X) : g.next.rel (g.sub X) = W.rel X := by rw [Values.rel, g.len, g.len_top]; rfl

abbrev Grows.trans (g : Grows W) (h : Grows g.next) : Grows W := ⟨h.next, h.sub.comp g.sub, h.op.comp g.op, fun _ => (h.len _).trans (g.len _),
  fun _ _ => (h.map ..).trans (congrArg _ (g.map ..)), fun _ _ => (h.comap ..).trans (congrArg _ (g.comap ..))⟩

variable {I : Type}

structure Along {R : Type} [Ring R] (M : I → ModuleCat.{0} R) (S : Type) [Ring S] where
  obj : I → ModuleCat.{0} S
  map (i j) : (M i →ₗ[R] M j) →+ obj i →ₗ[S] obj j
  id (i) : map i i .id = .id
  comp (i j k f g) : map j k g ∘ₗ map i j f = map i k (g ∘ₗ f)
  exact (i j k) {f : M i →ₗ[R] M j} {g : M j →ₗ[R] M k} : g.ker = f.range → (map j k g).ker = (map i j f).range

variable (W I) in
inductive Part | all | sub (X : W.Sub) | quot (X : W.Sub) | more (i : I)

@[reducible] def Part.obj (M : I → ModuleCat.{0} W.R) : Part W I → ModuleCat.{0} W.R
  | .all => .of _ W.V
  | .sub X => .of _ X
  | .quot X => .of _ (W.V ⧸ X)
  | .more i => M i

namespace Along

variable {M : I → ModuleCat.{0} W.R} {S : Type} [Ring S] (A : Along (Part.obj M) S) {X Y : W.Sub}

def sub (X : W.Sub) : Submodule S (A.obj .all) := (A.map .all (.quot X) X.mkQ).ker

theorem range_eq (i f) : (A.map i .all f).range = A.sub f.range := (A.exact i .all (.quot _) (ker_mkQ _)).symm

theorem range_sub (X) : (A.map (.sub X) .all X.subtype).range = A.sub X := by rw [range_eq, range_subtype]

theorem ker_eq (i f) : (A.map .all i f).ker = A.sub f.ker := (A.exact (.sub _) .all i (range_subtype _).symm).trans (A.range_sub _)

theorem sub_inf : A.sub (X ⊓ Y) = A.sub X ⊓ A.sub Y := by
  rw [← A.range_sub X, ← map_comap_eq, sub.eq_1 A Y, ← LinearMap.ker_comp, A.comp, A.exact (.sub (X ⊓ Y)) (.sub X) (.quot Y) (f := inclusion inf_le_left)
    (by simp [range_inclusion, LinearMap.ker_comp]), ← LinearMap.range_comp, A.comp]
  exact (A.range_sub _).symm

theorem sub_sup : A.sub (X ⊔ Y) = A.sub X ⊔ A.sub Y := by
  rw [← A.range_sub X, sub.eq_1 A Y, ← comap_map_eq, ← LinearMap.range_comp, A.comp, ← A.exact (.sub X) (.quot Y) (.quot (X ⊔ Y)) (g := mapQ _ _ .id le_sup_right)
    (by simp [ker_mapQ, LinearMap.range_comp]), ← LinearMap.ker_comp, A.comp]
  rfl

abbrev grows [Algebra ℚ S] [BigLength S] (len : ∀ X : W.Sub, moduleLength S (A.map (.sub X) .all X.subtype).range = moduleLength W.R X) : Grows W where
  next := ⟨S, A.obj .all, by
    have := len ⊤; rw [range_sub, show A.sub ⊤ = ⊤ by simpa using (A.ker_eq .all 0).symm] at this; simp at this; exact this ▸ W.pos⟩
  sub := ⟨⟨⟨A.sub, fun _ _ => A.sub_sup⟩, fun _ _ => A.sub_inf⟩, by simpa using (A.ker_eq .all 0).symm, by simpa using (A.range_eq .all 0).symm⟩
  op := .mk' ⟨⟨A.map .all .all, A.id _⟩, fun _ _ => (A.comp .all .all .all ..).symm⟩ (A.map .all .all).map_add
  len X := by have := len X; rwa [range_sub] at this
  map f X := show (A.sub X).map (A.map .all .all f) = A.sub _ by rw [← A.range_sub X, ← LinearMap.range_comp, A.comp, range_eq, LinearMap.range_comp, range_subtype]
  comap f X := show (A.sub X).comap (A.map .all .all f) = A.sub _ by rw [sub, ← LinearMap.ker_comp, A.comp, ker_eq, LinearMap.ker_comp, ker_mkQ]

end Along

def freeLift {Q : Type} {D : Type*} [SmallCategory Q] [Category D] [Preadditive D] [Linear ℚ D] (F : Q ⥤ D) : CategoryTheory.Free ℚ Q ⥤ D where
  obj := F.obj
  map f := Finsupp.linearCombination ℚ F.map f
  map_id _ := (Finsupp.linearCombination_single ..).trans ((one_smul ..).trans (F.map_id _))
  map_comp f g := by
    induction f using Finsupp.induction_linear with
    | zero => exact (congrArg _ zero_comp).trans ((map_zero _).trans (by rw [map_zero, zero_comp]))
    | add _ _ a b => rw [Preadditive.add_comp, map_add, map_add, a, b, Preadditive.add_comp]
    | single f r =>
      induction g using Finsupp.induction_linear with
      | zero => exact (congrArg _ comp_zero).trans ((map_zero _).trans (by rw [map_zero, comp_zero]))
      | add _ _ a b => rw [Preadditive.comp_add, map_add, map_add, a, b, Preadditive.comp_add]
      | single g s => rw [CategoryTheory.Free.single_comp_single]; simp only [Finsupp.linearCombination_single]; simp [mul_comm r s, mul_smul]

instance {Q : Type} {D : Type*} [SmallCategory Q] [Category D] [Preadditive D] [Linear ℚ D] (F : Q ⥤ D) : (freeLift F).Additive :=
  ⟨(Finsupp.linearCombination ℚ F.map).map_add ..⟩

theorem exists_modules {D : Type*} [Category D] [Abelian D] [SemiLength D] [Linear ℚ D] (O : I → D) (A : I → I → Type) (v : ∀ i j, A i j → (O i ⟶ O j)) :
    ∃ (S : Type) (_ : Ring S) (_ : Algebra ℚ S) (_ : BigLength S) (M : I → ModuleCat.{0} S) (m : ∀ i j, (O i ⟶ O j) → M i →ₗ[S] M j), (∀ i, m i i (𝟙 _) = .id) ∧
      (∀ i j f g, m i j (v i j f + v i j g) = m i j (v i j f) + m i j (v i j g)) ∧
      (∀ i j k f g, m j k (v j k g) ∘ₗ m i j (v i j f) = m i k (v i j f ≫ v j k g)) ∧
      (∀ i j k f g w, (ShortComplex.mk (v i j f) (v j k g) w).Exact → (m j k (v j k g)).ker = (m i j (v i j f)).range) ∧
      ∀ i j f, moduleLength S (m i j (v i j f)).range = .ofReal (RamanujanBound.rank (v i j f)) ∧ (Epi (v i j f) → (m i j (v i j f)).range = ⊤) := by
  let : Quiver I := ⟨A⟩
  let p : I ⥤q D := ⟨O, @v⟩
  let G := freeLift (Quiv.lift p)
  obtain ⟨C, Φ, _, _, same⟩ := exists_shrink ℚ G
  obtain ⟨L⟩ := nonempty_enlargement C
  have (i j : I) : ∃ m : (O i ⟶ O j) → (Φ.obj i ⟶ Φ.obj j), ∀ q, m (G.map (X := i) (Y := j) q) = Φ.map q := ⟨extend (G.map (X := i) (Y := j)) Φ.map 0,
    FactorsThrough.extend_apply (fun f g e => by rw [← sub_eq_zero, ← Φ.map_sub, ← RamanujanBound.rank_eq_zero_iff, same, G.map_sub, e, sub_self, RamanujanBound.rank_zero]) _⟩
  choose m e using this
  have (i j : I) (f) : ∃ q, v i j f = G.map (X := i) (Y := j) q := ⟨.single (Quiver.Hom.toPath f) 1, by
    exact ((Finsupp.linearCombination_single ℚ (v := (Quiv.lift p).map) 1 (Quiver.Hom.toPath (V := I) f)).trans ((one_smul ℚ _).trans (Category.id_comp (v i j f)))).symm⟩
  choose q k using this
  have comp (i j l f g) : m i j (v i j f) ≫ m j l (v j l g) = m i l (v i j f ≫ v j l g) := by rw [k, k, e, e, ← G.map_comp, e, Φ.map_comp]
  have rk (i j f) : RamanujanBound.rank (m i j (v i j f)) = RamanujanBound.rank (v i j f) := by rw [k, e, same]
  refine ⟨L.R, _, inferInstance, inferInstance, fun i => L.F.obj (Φ.obj i), fun i j f => (L.F.map (m i j f)).hom, fun i => ?_, fun i j f g => ?_, fun i j l f g => ?_,
    fun i j l f g w x => ?_, fun i j f => ⟨rk i j f ▸ L.erank_map _, fun _ => ?_⟩⟩ <;> dsimp only
  · rw [show 𝟙 (O i) = _ from (G.map_id i).symm, e, Φ.map_id, L.F.map_id]; rfl
  · rw [k, k, ← G.map_add, e, e, e, Φ.map_add, L.F.map_add]; rfl
  · rw [← comp, L.F.map_comp]; rfl
  · exact ((exact_of_len_le (S := .mk _ _ ((comp i j l f g).trans (by rw [w, ← G.map_zero i l, e, Φ.map_zero])))
      (by rw [rk, rk, same.len_obj]; exact (len_of_exact x).le)).map L.F).moduleCat_range_eq_ker.symm
  have : Epi (m i j (v i j f)) := (epi_iff_rank _).2 (by rw [rk, same.len_obj]; exact rank_of_epi _)
  exact (ModuleCat.epi_iff_range_eq_top _).1 (L.F.map_epi _)

theorem exists_kernels {P C : Type*} [Category.{0} P] [Preadditive P] [Linear ℚ P] [HasFiniteBiproducts P] [Category C] [Abelian C] [SemiLength C] [Linear ℚ C]
    (F : P ⥤ (BigLength.finite W.R).FullSubcategory) (H : P ⥤ C) [F.Additive] [H.Additive]
    (hall : ∀ {N V Z : P} (a : N ⟶ V) (b : N ⟶ Z), len (cokernel (subformula H a b)) ≤ len (cokernel (subformula F a b)))
    (X : I → P) (p : ∀ i, (F.obj (X i)).obj →ₗ[W.R] W.V) : ∃ (g : Grows W) (Z : I → g.next.Sub), (∀ i, Z i ≤ g.sub (p i).range) ∧ ∀ i j (f : X i ⟶ X j),
      (∀ y : W.End, y ∘ₗ p i = p j ∘ₗ (F.map f).hom.hom → (Z i).map (g.op y) ≤ Z j) ∧ (Function.Injective (p j) →
        (moduleLength g.next.R ↥(Z j ⊔ g.sub (p j ∘ₗ (F.map f).hom.hom).range)).toReal = len (F.obj (X j)) - len (H.obj (X j)) + RamanujanBound.rank (H.map f)) := by
  obtain ⟨g, generic⟩ := exists_generic ℚ F H
  let M (i) := (F.obj (X i)).obj
  let fin (a : Part W I) : (BigLength.finite W.R).FullSubcategory := ⟨a.obj M, by
    cases a; exacts [W.fin.lt_top, (W.fin_sub _).lt_top, (moduleLength_quotient_le _).trans_lt W.fin.lt_top, (F.obj _).2]⟩
  let O : Part W I ⊕ I → g.D := Sum.elim (g.J.obj <| fin ·) (g.J'.obj <| H.obj <| X ·)
  let up (a b : Part W I) : (a.obj M →ₗ[W.R] b.obj M) →+ (fin a ⟶ fin b) := .mk' (fun f => ObjectProperty.homMk (ModuleCat.ofHom f)) fun _ _ => rfl
  obtain ⟨S, _, _, _, Φ, m, one, add, comp, exact, rk⟩ := exists_modules O
    (Sum.elim (fun a => Sum.elim (fun b => a.obj M →ₗ[W.R] b.obj M) fun i => PLift (a = .more i)) fun i => Sum.elim (fun _ => Empty) fun j => X i ⟶ X j) fun
      | .inl a, .inl b, f => g.J.map (up a b f)
      | .inl _, .inr i, ⟨rfl⟩ => g.app (X i)
      | .inr _, .inr _, f => g.J'.map (H.map f)
  let A : Along (Part.obj M) S := ⟨fun a => Φ (.inl a), fun a b => .mk' (fun f => m (.inl a) (.inl b) (g.J.map (up a b f))) fun f k =>
      .trans (by rw [map_add, Functor.map_add]) (add (.inl a) (.inl b) f k), fun a => (congrArg (m (.inl a) (.inl a)) (g.J.map_id (fin a))).trans (one _),
    fun a b c f k => (comp (.inl a) (.inl b) (.inl c) f k).trans (congrArg (m (.inl a) (.inl c)) (g.J.map_comp (up a b f) (up b c k)).symm), fun a b c f k e => by
      have z : up a b f ≫ up b c k = 0 := ObjectProperty.hom_ext _ (ModuleCat.hom_ext (LinearMap.range_le_ker_iff.1 e.ge))
      have x : (ShortComplex.mk _ _ z).Exact := (BigLength.finite W.R).ι.reflects_exact_of_faithful _ ((ShortComplex.moduleCat_exact_iff_range_eq_ker _).2 e.symm)
      exact exact (.inl a) (.inl b) (.inl c) f k _ (x.map g.J.toFunctor)⟩
  let G := A.grows fun Y => (rk (.inl (.sub Y)) (.inl .all) Y.subtype).1.trans <| by
    change ENNReal.ofReal (RamanujanBound.rank (g.J.map (up (.sub Y) .all Y.subtype))) = _
    rw [RamanujanBound.rank_map, one_mul, BigLength.rank_eq]; exact (ENNReal.ofReal_toReal (W.fin_sub _)).trans (congrArg (fun Y : W.Sub => moduleLength W.R Y) Y.range_subtype)
  let π (i) : A.obj (.more i) →ₗ[S] _ := m (.inl (.more i)) (.inr i) (g.app (X i))
  have onto (i) : (π i).range = ⊤ := (rk (.inl (.more i)) (.inr i) ⟨rfl⟩).2 (generic.epi fun a b => hall a b)
  have nat (i j) (f : X i ⟶ X j) : π j ∘ₗ A.map (.more i) (.more j) (F.map f).hom.hom = m (.inr i) (.inr j) (g.J'.map (H.map f)) ∘ₗ π i :=
    (comp (.inl (.more i)) (.inl (.more j)) (.inr j) (F.map f).hom.hom ⟨rfl⟩).trans
      ((congrArg (m (.inl (.more i)) (.inr j)) (g.naturality f)).trans (comp (.inl (.more i)) (.inr i) (.inr j) ⟨rfl⟩ f).symm)
  refine ⟨G, fun i => (π i).ker.map (A.map (.more i) .all (p i)), fun i => LinearMap.map_le_range.trans (A.range_eq ..).le, fun i j f => ⟨fun y e => ?_, fun inj => ?_⟩⟩
  · change map (A.map .all .all y) _ ≤ _
    rw [← map_comp, A.comp, e, ← A.comp _ (.more j), map_comp]
    exact map_mono (map_le_iff_le_comap.2 (by rw [← LinearMap.ker_comp, nat]; exact LinearMap.ker_le_ker_comp ..))
  replace inj : Function.Injective (A.map (.more j) .all (p j)) := LinearMap.ker_eq_bot.1 <| by
    simpa using A.exact .all (.more j) .all (f := 0) (g := p j) (by simpa using LinearMap.ker_eq_bot.2 inj)
  change (moduleLength S ↥(_ ⊔ A.sub _)).toReal = _
  rw [← A.range_eq (.more i), ← A.comp _ (.more j), LinearMap.range_comp, ← Submodule.map_sup, ← moduleLength_congr (equivMapOfInjective _ inj _)]
  have x := moduleLength_ker_add_map (π j) ((π j).ker ⊔ (A.map (.more i) (.more j) (F.map f).hom.hom).range)
  have y := moduleLength_ker_add_map (π j) ⊤
  have z : moduleLength S (A.map (.more j) (.more j) .id).range = .ofReal (RamanujanBound.rank (g.J.map (𝟙 (F.obj (X j))))) := (rk (.inl (.more j)) (.inl (.more j)) LinearMap.id).1
  have : Epi (g.app (X j)) := generic.epi fun a b => hall a b
  rw [inf_of_le_right le_sup_left, Submodule.map_sup, LinearMap.le_ker_iff_map.1 le_rfl, bot_sup_eq, ← LinearMap.range_comp, nat,
    LinearMap.range_comp_of_range_eq_top _ (onto i), show _ = ENNReal.ofReal (RamanujanBound.rank (g.J'.map (H.map f))) from (rk (.inr i) (.inr j) f).1, RamanujanBound.rank_map, one_mul] at x
  rw [A.id, LinearMap.range_id, RamanujanBound.rank_map, RamanujanBound.rank_id] at z
  rw [top_inf_eq, Submodule.map_top, show moduleLength S (π j).range = .ofReal (RamanujanBound.rank (g.app (X j))) from (rk (.inl (.more j)) (.inr j) ⟨rfl⟩).1, rank_of_epi (g.app (X j))] at y
  replace y := y.trans z
  have fin := ne_top_of_le_ne_top ENNReal.ofReal_ne_top (le_self_add.trans y.le)
  replace y := congrArg ENNReal.toReal y
  simp only [← x, ENNReal.toReal_add fin ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal, len_nonneg, RamanujanBound.rank_nonneg, len_obj, one_mul] at y ⊢
  exact congrArg (· + _) (eq_sub_of_add_eq y)

end FormsAsCovers.Summit.Near.Copy
