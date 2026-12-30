import Gln.GaussianModel.Ramanujan.Cycles.Subquotients
import Gln.GaussianModel.Ramanujan.Variety.Points.Devissage

noncomputable section
namespace RamanujanBound.Variety
open Function CategoryTheory RamanujanBound.Variety.Mod
variable {k : Type} [CommRing k] {X : Variety k} {B : Type*} [AddCommGroup B] {U V W U' W' : X.Mod} {S : Set X.Point} {x y : X.Point}

theorem Mod.IsExt.refine (e : IsExt U V W) (e' : IsExt U' V W') : ∃ A B C D, IsExt A U B ∧ IsExt C W D ∧ IsExt A U' C ∧ IsExt B W' D := by
  obtain ⟨f, g, i, e, s⟩ := e
  obtain ⟨f', g', i', e', s'⟩ := e'
  have low {U U' W' : X.Mod} (f : U ⟶ V) (f' : U' ⟶ V) (g' : V ⟶ W') (i : Injective f) (e' : Exact f' g') (P : Submodule X.A V) [V.Homog P]
      (hP : P = f.hom.range ⊓ f'.hom.range) : IsExt (V.sub P) U (image (f ≫ g')) := by
    let j : P →ₗ[X.A] U := (LinearEquiv.ofInjective f.hom i).symm ∘ₗ Submodule.inclusion (hP ▸ inf_le_left)
    have hj (v : P) : f (j v) = v := LinearEquiv.ofInjective_symm_apply (h := i) ..
    refine ⟨⟨j, fun {d v} m => ?_⟩, ⟨(f ≫ g').hom.rangeRestrict, (f ≫ g').map_mem⟩, fun v w h => Subtype.ext ?_, fun u => ?_,
      LinearMap.surjective_rangeRestrict _⟩
    · rw [mem_iff_proj]; exact i (by rw [← proj_hom, hj]; exact V.proj_of_mem m)
    · rw [← hj, ← hj]; exact congrArg f h
    · refine Subtype.ext_iff.trans ((e' _).trans ⟨fun h => ⟨⟨f u, hP ▸ ⟨⟨u, rfl⟩, h⟩⟩, i (hj _)⟩, ?_⟩)
      rintro ⟨v, rfl⟩
      exact (hj v).symm ▸ (hP.le v.2).2
  have high {U W U' : X.Mod} (f : U ⟶ V) (g : V ⟶ W) (f' : U' ⟶ V) (e : Exact f g) (s : Surjective g) (P : Submodule X.A V) [V.Homog P]
      (hP : P = f.hom.range ⊔ f'.hom.range) : IsExt (image (f' ≫ g)) W (V.quot P) := by
    let j : W →ₗ[X.A] V ⧸ P := Submodule.factor (hP ▸ le_sup_left) ∘ₗ (Exact.linearEquivOfSurjective e s).symm.toLinearMap
    have hj (v : V) : j (g v) = P.mkQ v := by simp [j]
    refine ⟨W.incl _, ⟨j, fun {d w} m => ?_⟩, Subtype.val_injective, s.forall.2 fun v => ?_, P.mkQ_surjective.forall.2 fun v => ⟨_, hj v⟩⟩
    · obtain ⟨v, a, rfl⟩ := exists_preimage g m (s w)
      exact ⟨v, a, (hj v).symm⟩
    · have : P = (f' ≫ g).hom.range.comap g.hom := by
        rw [hP, hom_comp, LinearMap.range_comp, Submodule.comap_map_eq, LinearMap.exact_iff.1 e, sup_comm]
      change j (g v) = 0 ↔ _
      rw [hj, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero, this]; simp
  exact ⟨_, _, _, _, low f f' g' i e' _ rfl, high f g f' e s _ rfl, low f' f g i' e _ (inf_comm ..), high f' g' f e' s' _ (sup_comm ..)⟩

variable [IsNoetherianRing X.A]

theorem Mod.IsCoherentSupportedIn.exists_finite (o : V.IsCoherentSupportedIn S) : ∃ U W : X.Mod, IsExt U V W ∧ Module.Finite X.A U ∧ X.Null W := by
  obtain ⟨P, _, fg, n⟩ := o.1.exists_homog
  exact ⟨_, _, V.isExt_sub P, Module.Finite.iff_fg.2 fg, n⟩

@[elab_as_elim] theorem Mod.IsCoherentSupportedIn.induction {P : X.Mod → Prop} (o : V.IsCoherentSupportedIn S) (null : ∀ N : X.Mod, X.Null N → P N)
    (point : ∀ x ∈ X.supp V, ∀ g, P (x.sheaf.twist g)) (ext : ∀ U N W : X.Mod, N.IsCoherentSupportedIn S → IsExt U N W → P U → P W → P N) : P V := by
  obtain ⟨U, W, e, _, n⟩ := o.exists_finite
  have s := (o.self.left e).2
  refine ext _ _ _ o e (U.devissage (P := fun N => N.IsCoherentSupportedIn S → P N) (fun N _ n _ => null N n) (fun x m g _ => point x (s m) g) ?_ (o.left e)) (null _ n)
  intro K N Q _ _ _ f g i s e a b o
  have e : IsExt K N Q := ⟨f, g, i, e, s⟩
  exact ext _ _ _ o e (a (o.left e)) (b (o.right e))

theorem IsAdditive.mem {l : X.Mod → B} (h : IsAdditive S l) (hV : V.IsCoherentSupportedIn S) (H : AddSubgroup B)
    (gen : ∀ x ∈ X.supp V, ∀ g, l (x.sheaf.twist g) ∈ H) : l V ∈ H :=
  hV.induction (P := fun V => l V ∈ H) (fun _ n => h.null n ▸ zero_mem H) gen fun _ _ _ o e a b => h.ext o e ▸ add_mem a b

theorem IsAdditive.eq {l l' : X.Mod → B} (h : IsAdditive S l) (h' : IsAdditive S l') (hV : V.IsCoherentSupportedIn S)
    (gen : ∀ x ∈ X.supp V, ∀ g, l (x.sheaf.twist g) = l' (x.sheaf.twist g)) : l V = l' V :=
  sub_eq_zero.1 ((h.sub h').mem hV ⊥ fun x m g => sub_eq_zero.2 (gen x m g))

theorem Mod.Over.left (h : V.Over x) (e : IsExt U V W) : U.Over x := let ⟨f, _, i, _⟩ := e; h.of_injective f i
theorem Mod.Over.right (h : V.Over x) (e : IsExt U V W) : W.Over x := let ⟨_, g, _, _, s⟩ := e; h.of_surjective g s

namespace IsFamily
variable {l : X.Point → X.Mod → B} {a b : B}

inductive Value (S : Set X.Point) (l : X.Point → X.Mod → B) : X.Mod → B → Prop
  | null {V : X.Mod} : X.Null V → Value S l V 0
  | base {x : X.Point} {V : X.Mod} : x ∈ S → V.Over x → Value S l V (l x V)
  | ext {U V W : X.Mod} {a b : B} : IsExt U V W → Value S l U a → Value S l W b → Value S l V (a + b)

variable (h : IsFamily S l)
include h

theorem ext (m : x ∈ S) (o : V.Over x) (e : IsExt U V W) : l x V = l x U + l x W := let ⟨f, g, i, e, s⟩ := e; h.exact f g m o i e s

theorem eq_of_over (m : x ∈ S) (m' : y ∈ S) (o : V.Over x) (o' : V.Over y) : l x V = l y V := by
  refine o.on.induction (P := fun V => V.Over x → V.Over y → l x V = l y V) (fun N n o o' => ?_) (fun z s g _ _ => ?_)
    (fun U N W _ e a b o o' => ?_) o o'
  · rw [h.null m o n, h.null m' o' n]
  · rw [h.spec m (o.on.2 s) (z.over.twist g), h.spec m' (o'.on.2 s) (z.over.twist g)]
  · rw [h.ext m o e, h.ext m' o' e, a (o.left e) (o'.left e), b (o.right e) (o'.right e)]

theorem refine (v : Value S l V b) (e : IsExt U V W) : ∃ a c, Value S l U a ∧ Value S l W c ∧ b = a + c := by
  induction v generalizing U W with
  | null n => exact ⟨0, 0, .null ((IsCoherentSupportedIn.of_null n).left e).null, .null ((IsCoherentSupportedIn.of_null n).right e).null, by simp⟩
  | base m o => exact ⟨_, _, .base m (o.left e), .base m (o.right e), h.ext m o e⟩
  | ext e' _ _ p q =>
    obtain ⟨A, B, C, D, e1, e2, e3, e4⟩ := e.refine e'
    obtain ⟨a, c, ha, hc, rfl⟩ := p e3
    obtain ⟨b, d, hb, hd, rfl⟩ := q e4
    exact ⟨_, _, .ext e1 ha hb, .ext e2 hc hd, by abel⟩

theorem value_null (v : Value S l V b) (n : X.Null V) : b = 0 := by
  induction v with
  | null => rfl
  | base m o => exact h.null m o n
  | ext e _ _ p q => rw [p ((IsCoherentSupportedIn.of_null n).left e).null, q ((IsCoherentSupportedIn.of_null n).right e).null, add_zero]

theorem value_over (v : Value S l V b) (m : x ∈ S) (o : V.Over x) : b = l x V := by
  induction v with
  | null n => exact (h.null m o n).symm
  | base m' o' => exact h.eq_of_over m' m o' o
  | ext e _ _ p q => rw [p (o.left e), q (o.right e), h.ext m o e]

theorem value_unique (v : Value S l V a) (w : Value S l V b) : b = a := by
  induction v generalizing b with
  | null n => exact h.value_null w n
  | base m o => exact h.value_over w m o
  | ext e _ _ p q => obtain ⟨a, c, ha, hc, rfl⟩ := h.refine w e; rw [p ha, q hc]

theorem exists_additive : ∃ L, IsAdditive S L ∧ ∀ x ∈ S, ∀ V : X.Mod, V.Over x → L V = l x V := by
  have spec {V b} (v : Value S l V b) : Classical.epsilon (Value S l V) = b := h.value_unique v (Classical.epsilon_spec ⟨b, v⟩)
  have ex {V : X.Mod} (o : V.IsCoherentSupportedIn S) : Value S l V (Classical.epsilon (Value S l V)) := Classical.epsilon_spec <|
    o.induction (P := fun V => ∃ b, Value S l V b) (fun _ n => ⟨_, .null n⟩) (fun x m g => ⟨_, .base (o.2 m) (x.over.twist g)⟩)
      fun _ _ _ _ e ⟨_, a⟩ ⟨_, b⟩ => ⟨_, .ext e a b⟩
  exact ⟨fun V => Classical.epsilon (Value S l V), .of_ext (fun _ n => spec (.null n)) fun _ _ _ o e => spec (.ext e (ex (o.left e)) (ex (o.right e))),
    fun _ m _ o => spec (.base m o)⟩

end IsFamily
end RamanujanBound.Variety
