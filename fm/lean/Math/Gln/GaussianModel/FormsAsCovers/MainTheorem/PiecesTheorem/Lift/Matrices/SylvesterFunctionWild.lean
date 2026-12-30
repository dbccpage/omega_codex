import Gln.GaussianModel.FormsAsCovers.MainTheorem.NearSheaf.FieldExtension.HallQuotient
import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.Lift.Sylvester
import Gln.GaussianModel.Ramanujan.LengthCategory.Operators

set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false

noncomputable section

namespace FormsAsCovers.Summit.Prime.Lift

open CategoryTheory Limits RamanujanBound FormsAsCovers.Hall Function Submodule
open FormsAsCovers.Summit.Far.Lift (IsSylvester len_formula)
open FormsAsCovers.Summit.Near.Copy (Grows exists_kernels)
open scoped ModuleCat.Algebra

variable {σ R V J : Type} [Ring R] [BigLength R] [AddCommGroup V] [Module R V]

variable (σ R) in
abbrev Mod := Ops σ (BigLength.finite R).FullSubcategory

namespace Mod

abbrev of (ω : σ → Module.End R V) (fin : moduleLength R V ≠ ⊤) : Mod σ R := ⟨⟨.of R V, fin.lt_top⟩, fun s => ObjectProperty.homMk (ModuleCat.ofHom (ω s))⟩

variable {X Y Z : Mod σ R}

abbrev op (X : Mod σ R) (s : σ) : Module.End R X.obj.obj := (X.e s).hom.hom

abbrev lin (f : X ⟶ Y) : X.obj.obj →ₗ[R] Y.obj.obj := f.f.hom.hom

theorem comm (f : X ⟶ Y) (s v) : lin f (op X s v) = op Y s (lin f v) := congr($(f.comm s).hom.hom v)

abbrev hom (X Y : Mod σ R) (f : X.obj.obj →ₗ[R] Y.obj.obj) (h : ∀ s v, f (op X s v) = op Y s (f v)) : X ⟶ Y :=
  ⟨ObjectProperty.homMk (ModuleCat.ofHom f), fun s => ObjectProperty.hom_ext _ (ModuleCat.hom_ext (LinearMap.ext (h s)))⟩

theorem ext {f g : X ⟶ Y} (h : ∀ v, lin f v = lin g v) : f = g := Ops.hom_ext (ObjectProperty.hom_ext _ (ModuleCat.hom_ext (LinearMap.ext h)))

theorem epi (f : X ⟶ Y) (h : Surjective (lin f)) : Epi f := ⟨fun _ _ e => ext (h.forall.2 fun v => congr(lin $e v))⟩

theorem lin_sum {ι : Type} [Fintype ι] (f : ι → (X ⟶ Y)) (v) : lin (∑ i, f i) v = ∑ i, lin (f i) v := map_sum (AddMonoidHom.mk' (fun f : X ⟶ Y => lin f v) fun _ _ => rfl) ..

def Keeps (X : Mod σ R) (U : Submodule R X.obj.obj) : Prop := ∀ s, U ≤ U.comap (op X s)

variable {U U' : Submodule R Y.obj.obj}

theorem keeps_range (f : X ⟶ Y) : Keeps Y (lin f).range := fun s _ ⟨v, e⟩ => e ▸ ⟨_, comm f s v⟩

theorem Keeps.comap (h : Keeps Y U) (f : X ⟶ Y) : Keeps X (U.comap (lin f)) := fun s v m => show lin f (op X s v) ∈ U from comm f s v ▸ h s m

theorem Keeps.sup (h : Keeps Y U) (k : Keeps Y U') : Keeps Y (U ⊔ U') := fun s => sup_le ((h s).trans (comap_mono le_sup_left)) ((k s).trans (comap_mono le_sup_right))

abbrev Keeps.quot (h : Keeps Y U) : Mod σ R := of (fun s => U.mapQ U _ (h s)) (ENNReal.add_ne_top.1 ((moduleLength_eq_add_quotient U).symm.trans_ne Y.obj.2.ne)).2

abbrev Keeps.sub (h : Keeps Y U) : Mod σ R := of (fun s => (op Y s).restrict (h s)) (ENNReal.add_ne_top.1 ((moduleLength_eq_add_quotient U).symm.trans_ne Y.obj.2.ne)).1

abbrev Keeps.π (h : Keeps Y U) : Y ⟶ h.quot := hom Y h.quot U.mkQ fun _ _ => rfl

abbrev Keeps.ι (h : Keeps Y U) : h.sub ⟶ Y := hom h.sub Y U.subtype fun _ _ => rfl

abbrev Keeps.map {T} (k : Keeps X T) (h : Keeps Y U) (f : X ⟶ Y) (l : T ≤ U.comap (lin f)) : k.quot ⟶ h.quot :=
  hom k.quot h.quot (T.mapQ U _ l) fun s => T.mkQ_surjective.forall.2 fun v => congrArg U.mkQ (comm f s v)

end Mod

open FormsAsCovers.Summit.Prime.Lift.Mod

attribute [local instance] Abelian.hasFiniteBiproducts

variable {c : Mod σ R → ℝ} {X Y Z : Mod σ R} {U : Submodule R Y.obj.obj}

open Classical in
def corank (c : Mod σ R → ℝ) (X : Mod σ R) (U : Submodule R X.obj.obj) : ℝ := if h : Mod.Keeps X U then c h.quot else 0

theorem Mod.Keeps.corank (h : Mod.Keeps Y U) : corank c Y U = c h.quot := by simp [Lift.corank, h]

variable (h : IsSylvester c)
include h

theorem le_of_ker (f : X ⟶ Y) (g : X ⟶ Z) (onto : Surjective (lin f)) (e : Epi g) (l : (lin f).ker ≤ (lin g).ker) : c Z ≤ c Y := by
  let u := (lin f).ker.liftQ _ l ∘ₗ ((lin f).quotKerEquivOfSurjective onto).symm.toLinearMap
  have k (v) : u (lin f v) = lin g v := by simp [u]
  exact h.mono (hom Y Z u fun s => onto.forall.2 fun v => by rw [← Mod.comm, k, k, Mod.comm]) (epi_of_epi_fac (f := f) (h := g) (Mod.ext k))

theorem corank_ker (f : Y ⟶ Z) (onto : Surjective (lin f)) (e : (lin f).ker = U) : corank c Y U = c Z :=
  have k : Mod.Keeps Y U := e ▸ Keeps.comap (U := ⊥) (fun _ => bot_le) f
  k.corank.trans ((le_of_ker h f k.π onto (Mod.epi _ U.mkQ_surjective) (e.trans U.ker_mkQ.symm).le).antisymm
    (le_of_ker h k.π f U.mkQ_surjective (Mod.epi _ onto) (e.trans U.ker_mkQ.symm).ge))

theorem corank_range (f : X ⟶ Y) : corank c Y (lin f).range = c (cokernel f) := by
  have k := keeps_range f
  have := Mod.epi k.π (mkQ_surjective _)
  refine k.corank.trans ((h.mono (cokernel.desc f k.π (Mod.ext fun v => (Quotient.mk_eq_zero _).2 ⟨v, rfl⟩)) inferInstance).antisymm
    (le_of_ker h k.π (cokernel.π f) (mkQ_surjective _) inferInstance ((ker_mkQ _).le.trans ?_)))
  rintro _ ⟨v, rfl⟩; exact congr(lin $(cokernel.condition f) v)

theorem corank_comap (f : X ⟶ Y) (onto : Surjective (lin f)) (k : Mod.Keeps Y U) : corank c X (U.comap (lin f)) = corank c Y U :=
  (corank_ker h (f ≫ k.π) (U.mkQ_surjective.comp onto) ((LinearMap.ker_comp (lin f) U.mkQ).trans (by rw [ker_mkQ]))).trans k.corank.symm

theorem corank_le (f : X ⟶ Y) (k : Mod.Keeps Y U) : corank c Y U ≤ corank c X (U.comap (lin f)) + corank c Y (U ⊔ (lin f).range) := by
  rw [k.corank, (k.comap f).corank]
  refine (h.le_add ((k.comap f).map k f le_rfl)).trans_eq (congrArg _ ?_)
  rw [← corank_range h, ← corank_comap h k.π U.mkQ_surjective (keeps_range _)]
  refine congrArg _ (.trans (congrArg (comap U.mkQ) ?_) (comap_map_mkQ ..))
  exact (range_liftQ ..).trans (LinearMap.range_comp ..)

section

variable {α β : Type} [Fintype α] [Fintype β] {P : α → Mod σ R} {Q : β → Mod σ R} (q : ∀ j, Y ⟶ Q j)

omit h in
theorem sum_ext {x y : (⨁ Q).obj.obj} : x = y ↔ ∀ j, lin (biproduct.π Q j) x = lin (biproduct.π Q j) y := ⟨fun e _ => e ▸ rfl, fun e =>
  have k (x) := (lin_sum _ x).symm.trans congr(lin $(biproduct.total (f := Q)) x)
  (k x).symm.trans (.trans (Finset.sum_congr rfl fun j _ => congrArg (lin (biproduct.ι Q j)) (e j)) (k y))⟩

omit h in
theorem lift_apply (j v) : lin (biproduct.π Q j) (lin (biproduct.lift q) v) = lin (q j) v := congr(lin $(biproduct.lift_π q j) v)

variable (onto : ∀ w : ∀ j, (Q j).obj.obj, ∃ v, ∀ j, lin (q j) v = w j)
include onto

omit h in
theorem lift_onto : Surjective (lin (biproduct.lift q)) := fun x => (onto fun j => lin (biproduct.π Q j) x).imp fun _ e => sum_ext.2 fun j => (lift_apply ..).trans (e j)

theorem corank_sum (e : ∀ v, v ∈ U ↔ ∀ j, lin (q j) v = 0) : corank c Y U = c (⨁ Q) :=
  corank_ker h _ (lift_onto q onto) (Submodule.ext fun v => sum_ext.trans (by simp only [e, lift_apply, LinearMap.map_zero]))

theorem corank_matrix (f : ∀ i j, P i ⟶ Q j) (e : ∀ v, v ∈ U ↔ ∃ w : ∀ i, (P i).obj.obj, ∀ j, ∑ i, lin (f i j) (w i) = lin (q j) v) :
    corank c Y U = c (cokernel (biproduct.matrix f)) := by
  rw [← corank_range h, ← corank_comap h _ (lift_onto q onto) (keeps_range _)]
  refine congrArg _ (Submodule.ext fun v => (e v).trans ⟨fun ⟨w, k⟩ => ⟨∑ i, lin (biproduct.ι P i) (w i), sum_ext.2 fun j => ?_⟩, fun ⟨x, k⟩ => ⟨fun i => lin (biproduct.π P i) x, fun j => ?_⟩⟩)
  · rw [lift_apply, ← k, map_sum, map_sum]
    exact Finset.sum_congr rfl fun i _ => congr(lin $(show biproduct.ι P i ≫ biproduct.matrix f ≫ biproduct.π Q j = f i j by simp) (w i))
  rw [← lift_apply, ← k]
  exact (lin_sum (fun i => biproduct.π P i ≫ f i j) x).symm.trans congr(lin $((biproduct.matrix_π f j).trans biproduct.desc_eq) x).symm

end

omit h in
theorem exists_natural {W : Grand.Lift.Values} {c : Mod σ W.R → ℝ} (h : IsSylvester c) (le : ∀ X, c X ≤ len X.obj) (ω : J → σ → W.End) :
    ∃ (g : Grows W) (Z : J → g.next.Sub), (∀ i j y, (∀ s, y * ω i s = ω j s * y) → (Z i).map (g.op y) ≤ Z j) ∧
      ∀ j (U : W.Sub), Mod.Keeps (.of (ω j) W.fin) U → g.next.rel (Z j ⊔ g.sub U) = 1 - corank c (.of (ω j) W.fin) U / (moduleLength W.R W.V).toReal := by
  obtain ⟨C, H, l⟩ := h.exists_lift
  have := l.additive
  let X (j) : Mod σ W.R := .of (ω j) W.fin
  obtain ⟨g, Z, -, key⟩ := exists_kernels (W := W) (Ops.forget σ _) H (fun a b => by
    have e {X Y : Mod σ W.R} (f : X ⟶ Y) : len (cokernel ((Ops.forget σ _).map f)) = len (cokernel f).obj := len_congr (PreservesCokernel.iso (Ops.forget σ _) f).symm
    rw [len_formula, len_formula, l.coker, l.coker, e, e]
    let π := cokernel.map (biprod.lift a b) b (𝟙 _) biprod.snd (by simp)
    have : Epi π := epi_of_epi_fac (f := cokernel.π _) (h := biprod.snd ≫ cokernel.π b) (cokernel.π_desc ..)
    have x := h.le_add (kernel.ι π)
    have y : len (cokernel (biprod.lift a b)).obj = len (kernel π).obj + len (cokernel b).obj := len_add _ ((Ops.shortExact_iff _).1 (shortExact_kernel π))
    rw [show c (cokernel (kernel.ι π)) = c (cokernel b) from h.coker (shortExact_kernel π).gIsCokernel] at x
    linarith [le (kernel π)])
    (Sum.elim X fun x : Σ j, {U // Mod.Keeps (X j) U} => x.2.2.sub) (Sum.rec (fun _ => .id) fun _ => 0)
  refine ⟨g, (Z <| .inl ·), fun i j y e => (key (.inl i) (.inl j) (hom (X i) (X j) y fun s v => congr($(e s) v))).1 y rfl, fun j U k => ?_⟩
  have e := (key (.inr ⟨j, U, k⟩) (.inl j) k.ι).2 injective_id
  rw [l.rank, l.len, ← corank_range h] at e
  change (moduleLength g.next.R ↥(Z (.inl j) ⊔ g.sub U.subtype.range)).toReal = (moduleLength W.R W.V).toReal - c (X j) + (c (X j) - corank c (X j) U.subtype.range) at e
  rw [range_subtype] at e
  rw [Grand.Lift.Values.rel, g.len_top, e, sub_add_sub_cancel, sub_div, div_self W.pos.ne']

end FormsAsCovers.Summit.Prime.Lift
