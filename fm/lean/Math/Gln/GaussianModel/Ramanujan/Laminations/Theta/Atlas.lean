import Gln.GaussianModel.Ramanujan.Laminations.Theta.Extension
import Gln.GaussianModel.Ramanujan.LengthCategory.ColouredSpaces
import Gln.GaussianModel.Ramanujan.Sheaf.Saturation

noncomputable section

namespace RamanujanBound.Variety.Covering

open CategoryTheory GrMod

variable {k K : Type} [Field k] [Field K] [Algebra k K] {X Y : Variety k} {Γ : Type} [Group Γ] (C : X.Covering Γ) {Ω : Type} [MeasurableSpace Ω]
  (𝒞 : Colours Ω) [MulAction Γ Ω] [𝒞.Invariant Γ] (f : Map Y X) (D : LenCat K)

structure ColChart where
  P : C.Patch
  S : Y.Sheaf (Coloured 𝒞 D)
  saturated : Y.SaturatedOn .univ (S.map (Coloured.forget 𝒞 D)).el
  kills (a b) : ∀ x ∈ P.J, (S.act a b (f.ring x)).f = 0
  scalar (b) (c : k) : (S.act b b (f.ring (algebraMap k X.A c))).f = algebraMap k K c • 𝟙 _

variable {C 𝒞 f D}

abbrev ColChart.M (c : C.ColChart 𝒞 f D) : Y.Sheaf D := c.S.map (Coloured.forget 𝒞 D)

def ColChart.IsMap (c c' : C.ColChart 𝒞 f D) (u : c.M ⟶ c'.M) : Prop :=
  ∃ γ : Γ, c'.P.T ≤ γ • c.P.T ∧ c.P.J ≤ c'.P.J ∧ ∀ b, (c.S.obj b).IsMap γ (c'.S.obj b) (u.app b)

theorem ColChart.isMap_id (c : C.ColChart 𝒞 f D) : c.IsMap c (𝟙 _) := ⟨1, by simp, le_rfl, fun _ _ => by simp⟩

variable (C 𝒞 f) in
structure Atlas (M : Y.Sheaf D) where
  ι : Type
  chart : ι → C.ColChart 𝒞 f D
  j (i : ι) : M ⟶ (chart i).M
  saturated : Y.SaturatedOn (C.comap f).Z M.el
  inj {D' : LenCat K} {w : ℝ} (T : LenFunctor K D D' w) (m) : (∀ i, ((mapCoefficientsFunctor _ T.toFunctor).map (j i)).el m = 0) → m = 0
  lift {D' : LenCat K} {w : ℝ} (T : LenFunctor K D D' w) (b : Y.G) (m : ∀ i, ((chart i).M.map T.toFunctor).el) :
    (∀ i, m i ∈ ((chart i).M.map T.toFunctor).el.deg b) →
    (∀ i i' u, (chart i).IsMap (chart i') u → j i ≫ u = j i' → ((mapCoefficientsFunctor _ T.toFunctor).map u).el (m i) = m i') →
      ∃ x, ∀ i, ((mapCoefficientsFunctor _ T.toFunctor).map (j i)).el x = m i

variable {M N : Y.Sheaf D}

inductive Atlas.Knows (𝔄 : C.Atlas 𝒞 f M) : ∀ c : C.ColChart 𝒞 f D, (M ⟶ c.M) → Prop
  | chart (i) : Knows 𝔄 (𝔄.chart i) (𝔄.j i)
  | comp {c c' j u} : Knows 𝔄 c j → c.IsMap c' u → Knows 𝔄 c' (j ≫ u)
  | zero {c} : Knows 𝔄 c 0
  | add {c j j'} : Knows 𝔄 c j → Knows 𝔄 c j' → Knows 𝔄 c (j + j')

def Atlas.IsHom (𝔄 : C.Atlas 𝒞 f M) (𝔅 : C.Atlas 𝒞 f N) (u : M ⟶ N) : Prop := ∀ i, 𝔄.Knows (𝔅.chart i) (u ≫ 𝔅.j i)

theorem smul_element_eq_zero {D : Type} [SmallCategory D] [Abelian D] {M : Y.Sheaf D} {y : Y.A} (h : ∀ a b, M.act a b y = 0) (m : M.el) : y • m = 0 := by
  induction m using mod_induction with
  | add _ _ a b => simp [a, b]
  | of a w =>
    refine M.el.mem_of_proj_mem (S := ⊥) fun b => ?_
    rw [M.el.proj_smul_right (of_mem ..), ← M.of_act _ (Y.O.proj_mem ..), Mod.proj_apply]
    have : M.act a b (Y.O.proj (b - a) y) = M.act a b y := by
      clear h
      induction y using Y.O.induction with
      | add _ _ a b => simp only [map_add, a, b]
      | mem g y m => rw [Y.O.proj_eq_ite m]; split; rfl; rw [M.act_of_ne m (by grind), map_zero]
    rw [← Mod.proj_apply, this, h]; simp

def ColChart.atlas [IsNoetherianRing Y.A] (c : C.ColChart 𝒞 f D) : C.Atlas 𝒞 f c.M := by
  refine ⟨Unit, fun _ => c, fun _ => 𝟙 _, ?_, fun T m h => by have := h (); rwa [CategoryTheory.Functor.map_id, Hom.el, modMap_id] at this,
    fun T _ m _ _ => ⟨m (), fun _ => by rw [CategoryTheory.Functor.map_id]; simp⟩⟩
  have out (y : Y.Point) (h : y ∉ (C.comap f).Z) : ∃ s : Y.Form, s.val ∉ y.ideal ∧ ∀ m : c.M.el, s.val • m = 0 := by
    obtain ⟨s, i, o⟩ := exists_form (I := c.P.J) (J := (f.pt y).ideal) fun l => h (f.le_pt.1 (c.P.T.mem_Z (c.P.base l).choose_spec))
    exact ⟨f.form s, mt (f.mem_pt s.mem).2 o, smul_element_eq_zero fun a b => c.kills a b _ i⟩
  refine ⟨fun h => c.saturated.eq_zero fun y _ => (em _).elim (h y) fun n => (out y n).imp fun _ e => ⟨e.1, e.2 _⟩, fun {ι} _ s m a e => ?_⟩
  obtain ⟨n, h⟩ := c.saturated.glue' (ι := ι ⊕ {s : Y.Form // ∀ m : c.M.el, s.val • m = 0}) (Sum.elim s (·.1)) (Sum.elim m 0)
    (fun y _ => (em _).elim (fun z => let ⟨i, h⟩ := a y z; ⟨.inl i, h⟩) fun n => let ⟨s, o, z⟩ := out y n; ⟨.inr ⟨s, z⟩, o⟩)
    (by rintro (i | ⟨i, z⟩) (j | ⟨j, z'⟩); exacts [e i j, by simp [z'], by simp [z], by simp])
  exact ⟨n, fun i => h (.inl i)⟩

end RamanujanBound.Variety.Covering
