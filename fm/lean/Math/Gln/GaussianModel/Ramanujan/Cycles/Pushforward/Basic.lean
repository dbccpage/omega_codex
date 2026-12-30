import Gln.GaussianModel.Ramanujan.Cycles.Pushforward.RestrictScalars
import Gln.GaussianModel.Ramanujan.Cycles.ChernClass

noncomputable section
namespace RamanujanBound.Variety.Covering.Hom
open Function Test
variable {k : Type} [Field k] {X Y W : Variety k} {Γ M : Type} [Group Γ] [AddCommGroup M] [Module ℂ M] {C : X.Covering Γ} {D : Y.Covering Γ}
  {E : W.Covering Γ} {ρ : Representation ℂ Γ M} (f : D.Hom C) {c : X.Point → M} {V : Y.Mod} {N : X.Mod} {j : ℕ}

open Classical in
@[irreducible] def push : D.Test ρ →ₗ[ℂ] C.Test ρ := if _ : f.Onto then Test.extend fun c V => C.of ρ (f.pt.extend c 0) (f.direct V) else 0

def gysin (g : X.G) : D.Test ρ →ₗ[ℂ] C.Test ρ := todd g ∘ₗ f.push

theorem gysin_apply (g : X.G) (t : D.Test ρ) : f.gysin g t = todd g (f.push t) := rfl

variable [f.Onto]

theorem pt_mem_dom_iff {y : Y.Point} : f.pt y ∈ C.dom ρ c ↔ y ∈ D.dom ρ (c ∘ f.pt) := by
  refine ⟨fun ⟨z, e⟩ => ⟨f.mem_Z.2 z, fun _ l => f.move_eq (f.mem_Z.2 z) l ▸ e _ (f.pt_mono l)⟩, fun ⟨z, e⟩ => ⟨f.mem_Z.1 z, fun x l => ?_⟩⟩
  obtain ⟨w, l', rfl⟩ := Map.Onto.exists_of_le f.toMap l
  exact f.move_eq z l' ▸ e w l'

theorem on_direct (h : V.IsCoherentSupportedIn (D.dom ρ (c ∘ f.pt))) : (f.direct V).IsCoherentSupportedIn (C.dom ρ c) :=
  ⟨f.coherent_direct h.coherent, (f.supp_direct V).le.trans (Set.image_subset_iff.2 fun _ m => f.pt_mem_dom_iff.2 (h.supp m))⟩

variable [X.Projective] [Y.Projective] [W.Projective]

theorem push_of (h : V.IsCoherentSupportedIn (D.dom ρ (c ∘ f.pt))) : f.push (D.of ρ (c ∘ f.pt) V) = C.of ρ c (f.direct V) := by
  have i := Map.Onto.pt_injective f.toMap
  have o {c} {V : Y.Mod} (h : V.IsCoherentSupportedIn (D.dom ρ c)) : (f.direct V).IsCoherentSupportedIn (C.dom ρ (f.pt.extend c 0)) := f.on_direct (by rwa [extend_comp i])
  have r : D.IsRule ρ fun c V => C.of ρ (f.pt.extend c 0) (f.direct V) :=
    ⟨fun c => ⟨fun n => (isRule_of.additive _).null (f.null_direct n), fun u v h => (isRule_of.additive _).exact (f.directMap u) (f.directMap v) (o h)⟩,
      fun a b h h' e => isRule_of.linear a b (o h) (o h') (by simpa [f.supp_direct, i.extend_apply] using e)⟩
  rw [push, dite_eq_left ‹_›, r.extend_of h]
  exact of_congr (f.on_direct h) (by simp [Set.EqOn, f.supp_direct, i.extend_apply])

theorem push_of_bijective (h : V.IsCoherentSupportedIn (D.dom ρ (c ∘ f.pt))) (u : N →ₛₗ[f.ring] V) (b : Bijective u)
    (m : ∀ g, ∀ n ∈ N.deg g, u n ∈ V.deg (f.deg g)) : f.push (D.of ρ (c ∘ f.pt) V) = C.of ρ c N :=
  (f.push_of h).trans ((C.isAdditive_of ρ c).of_bijective ((f.on_direct h).of_injective (f.toDirect u m) b.1) (f.toDirect u m) b).symm

omit [X.Projective] in
@[elab_as_elim] theorem push_induction {P : D.Test ρ → Prop} (zero : P 0) (add : ∀ s t, P s → P t → P (s + t))
    (of : ∀ (c : X.Point → M) (V : Y.Mod) [Module.Finite Y.A V], V.IsCoherentSupportedIn (D.dom ρ (c ∘ f.pt)) → P (D.of ρ (c ∘ f.pt) V)) (t : D.Test ρ) : P t := by
  refine Test.induction zero add (fun c _ V _ o h => ?_) t
  obtain ⟨c, rfl⟩ := (Map.Onto.pt_injective f.toMap).surjective_comp_right c
  exact have := o.finite; of c V h

theorem push_id (t : C.Test ρ) : (Hom.id C).push t = t := by
  induction t using (Hom.id C).push_induction with
  | of c V h =>
    rw [(Hom.id C).push_of_bijective h (LinearMap.id (R := X.A)) bijective_id fun _ _ => id]
    simp [Function.comp_def]
  | _ => simp [*]

theorem push_comp (g : E.Hom D) [g.Onto] (t : E.Test ρ) : (f.comp g).push t = f.push (g.push t) := by
  induction t using (f.comp g).push_induction with
  | of c V h =>
    rw [push_of _ h]
    rw [show c ∘ (f.comp g).pt = (c ∘ f.pt) ∘ g.pt by ext; simp] at h ⊢
    rw [g.push_of h, f.push_of (g.on_direct h)]
    rfl
  | _ => simp [*]

theorem push_twist (g : X.G) (t : D.Test ρ) : f.push (twist (f.deg g) t) = twist g (f.push t) := by
  induction t using f.push_induction with
  | of c V h =>
    have h' : (V.twist (f.deg g)).IsCoherentSupportedIn _ := ⟨h.1, h.2⟩
    rw [twist_of h, f.push_of h, f.push_of h', twist_of (f.on_direct h)]
    exact (C.isAdditive_of ρ c).of_bijective (f.on_direct h') (f.directTwist V g).hom bijective_id
  | _ => simp [*]

theorem push_todd (g : X.G) (t : D.Test ρ) : f.push (todd (f.deg g) t) = todd g (f.push t) := map_todd _ (f.push_twist g) t
theorem push_chern (g : X.G) (t : D.Test ρ) : f.push (chern (f.deg g) t) = chern g (f.push t) := map_chern _ (f.push_twist g) t

theorem gysin_twist (d g : X.G) (t : D.Test ρ) : f.gysin d (twist (f.deg g) t) = twist g (f.gysin d t) := by
  rw [gysin_apply, push_twist]
  exact (map_todd _ (fun t => by simp only [← Module.End.mul_apply, ← twist_add, add_comm]) _).symm

theorem gysin_chern (d g : X.G) (t : D.Test ρ) : f.gysin d (chern (f.deg g) t) = chern g (f.gysin d t) := map_chern _ (f.gysin_twist d g) t

theorem push_quot {I : Ideal X.A} {J : Ideal Y.A} [X.Homog I] [Y.Homog J] (e : I = J.comap f.ring) (h : Y.zeros J ⊆ D.dom ρ (c ∘ f.pt)) :
    f.push (D.of ρ (c ∘ f.pt) (Y.O.quot J)) = C.of ρ c (X.O.quot I) := by
  subst e
  refine f.push_of_bijective (N := X.O.quot _) ⟨.of_finite, by simpa⟩ (Submodule.mapQ _ J f.ring.toSemilinearMap fun _ => id)
    ⟨Ideal.quotientMap_injective, Ideal.quotientMap_surjective (H := le_rfl) Map.Onto.surjective⟩ ?_
  rintro g _ ⟨a, ha, rfl⟩
  exact ⟨_, f.map_mem ha, rfl⟩

theorem push_gen (y : Y.Point) (m : M) : f.push (D.gen ρ y m) = C.gen ρ (f.pt y) m := by
  by_cases z : f.pt y ∈ C.Z
  · have d := mem_dom_spread (ρ := ρ) z m
    have d' := f.pt_mem_dom_iff.1 d
    simpa [of_sheaf d, of_sheaf d', spread_self z] using f.push_quot (Map.Onto.ideal_pt f.toMap y) fun _ l => isUpperSet_dom l d'
  · rw [gen_of_notMem z, gen_of_notMem (mt f.mem_Z.1 z), map_zero]

theorem push_mem_below {t : D.Test ρ} (h : t ∈ D.below ρ j) : f.push t ∈ C.below ρ j :=
  below_le (H := (C.below ρ j).comap f.push) (fun y _ l m => by simpa [push_gen] using gen_mem_below (by simpa) m) h

theorem gysin_mem_below (g : X.G) {t : D.Test ρ} (h : t ∈ D.below ρ j) : f.gysin g t ∈ C.below ρ j :=
  (Submodule.sub_mem_iff_left _ (f.push_mem_below h)).1 (todd_sub_mem g (below_mono j.le_succ (f.push_mem_below h)))

theorem exists_push (h : N.IsCoherentSupportedIn (C.dom ρ c)) (s : X.supp N ⊆ X.zeros (RingHom.ker f.ring)) (d : ∀ x ∈ X.supp N, x.dim < j) :
    ∃ t ∈ D.below ρ j, f.push t = C.of ρ c N := by
  refine (isRule_of.additive c).mem h ((D.below ρ j).map f.push).toAddSubgroup fun x m g => ?_
  obtain ⟨y, rfl⟩ := Map.Onto.exists_pt f.toMap (s m)
  have b : D.gen ρ y (c (f.pt y)) ∈ D.below ρ j := gen_mem_below (by simpa using d _ m) _
  refine ⟨_, twist_mem_below (f.deg g) b, ?_⟩
  rw [push_twist, push_gen, ← of_sheaf (h.supp m), twist_of ((Point.over _).on_dom (h.supp m))]

theorem map_below (s : C.Z ⊆ X.zeros (RingHom.ker f.ring)) : (D.below ρ j).map f.push = C.below ρ j := by
  refine le_antisymm (Submodule.map_le_iff_le_comap.2 fun _ => f.push_mem_below) (below_le fun x z l m => ?_)
  obtain ⟨y, rfl⟩ := Map.Onto.exists_pt f.toMap (s z)
  exact ⟨_, gen_mem_below (by simpa using l) m, f.push_gen y m⟩

end RamanujanBound.Variety.Covering.Hom
