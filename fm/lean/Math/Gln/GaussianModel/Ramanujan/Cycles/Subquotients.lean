import Gln.GaussianModel.Ramanujan.Cycles.AdditiveFunctions
import Gln.GaussianModel.Ramanujan.Variety.Points.LocalExactnessForms

noncomputable section
namespace RamanujanBound.Variety
open Function CategoryTheory
variable {k : Type} [CommRing k] {X : Variety k} {B B' : Type*} [AddCommGroup B] [AddCommGroup B'] {U V W : X.Mod} {S T : Set X.Point}
  {x y : X.Point} {ι : Type}

namespace Mod

def IsExt (U V W : X.Mod) : Prop := ∃ (f : U ⟶ V) (g : V ⟶ W), Injective f ∧ Exact f g ∧ Surjective g

theorem isExt_sub (V : X.Mod) (P : Submodule X.A V) [V.Homog P] : IsExt (V.sub P) V (V.quot P) :=
  ⟨V.incl P, V.toQuot P, Subtype.val_injective, LinearMap.exact_subtype_mkQ P, P.mkQ_surjective⟩

theorem isExt_ker (f : V ⟶ W) : IsExt (ker f) V (image f) :=
  ⟨V.incl _, ⟨f.hom.rangeRestrict, f.map_mem⟩, Subtype.val_injective, fun v => by simp [Subtype.ext_iff], f.hom.surjective_rangeRestrict⟩

section
variable {P Q R : Submodule X.A V} [V.Homog P] [V.Homog Q] [V.Homog R] {P' Q' : Submodule X.A W} [W.Homog P'] [W.Homog Q']

instance homog_comap_subtype' : (V.sub Q).Homog (P.comap Q.subtype) := 
  have (U : X.Mod) (f : U ⟶ V) : U.Homog (P.comap f.hom) := inferInstance
  this _ (V.incl Q)

abbrev layer (V : X.Mod) (Q P : Submodule X.A V) [V.Homog Q] [V.Homog P] : X.Mod := (V.sub Q).quot (P.comap Q.subtype)

variable (f : V ⟶ W) (hQ : ∀ v ∈ Q, f v ∈ Q') (hP : ∀ v ∈ Q, v ∈ P → f v ∈ P')

def layerMap : V.layer Q P ⟶ W.layer Q' P' :=
  ⟨Submodule.mapQ _ _ (f.hom.restrict hQ) fun v => hP v v.2, by rintro g _ ⟨v, h, rfl⟩; exact ⟨⟨f v, hQ _ v.2⟩, f.map_mem h, rfl⟩⟩

@[simp] theorem layerMap_mk (v : Q) : layerMap f hQ hP (Submodule.Quotient.mk v) = Submodule.Quotient.mk ⟨f v, hQ _ v.2⟩ := rfl

theorem layerMap_injective (h : ∀ v ∈ Q, f v ∈ P' → v ∈ P) : Injective (layerMap f hQ hP) := by
  refine (injective_iff_map_eq_zero _).2 fun v => ?_
  obtain ⟨v, rfl⟩ := Submodule.Quotient.mk_surjective _ v
  rw [layerMap_mk, Submodule.Quotient.mk_eq_zero, Submodule.Quotient.mk_eq_zero]; exact h v v.2

theorem layerMap_surjective (h : ∀ w ∈ Q', ∃ v ∈ Q, f v - w ∈ P') : Surjective (layerMap f hQ hP) := fun w => by
  obtain ⟨w, rfl⟩ := Submodule.Quotient.mk_surjective _ w
  obtain ⟨v, a, b⟩ := h w w.2
  exact ⟨Submodule.Quotient.mk ⟨v, a⟩, (Submodule.Quotient.eq _).2 b⟩

theorem isExt_layer (a : P ≤ Q) (b : Q ≤ R) : IsExt (V.layer Q P) (V.layer R P) (V.layer R Q) := by
  refine ⟨layerMap (𝟙 V) b fun _ _ => id, layerMap (𝟙 V) (fun _ => id) fun _ _ h => a h, layerMap_injective _ _ _ fun _ _ => id, fun v => ?_,
    layerMap_surjective _ _ _ fun w h => ⟨w, h, by simp⟩⟩
  refine ⟨fun h => ?_, ?_⟩
  · obtain ⟨v, rfl⟩ := Submodule.Quotient.mk_surjective _ v
    rw [layerMap_mk, Submodule.Quotient.mk_eq_zero] at h
    exact ⟨Submodule.Quotient.mk ⟨v, h⟩, rfl⟩
  · rintro ⟨v, rfl⟩
    obtain ⟨v, rfl⟩ := Submodule.Quotient.mk_surjective _ v
    exact (Submodule.Quotient.mk_eq_zero _).2 v.2

end

theorem Over.mono (h : V.Over y) (l : x ≤ y) : V.Over x := ⟨h.finite, fun a m => h.kills a (l m)⟩
theorem Over.twist (h : V.Over x) (g : X.G) : (V.twist g).Over x := ⟨h.finite, h.kills⟩

theorem Over.of_surjective (h : V.Over x) (f : V ⟶ W) (s : Surjective f) : W.Over x :=
  ⟨h.finite.of_surjective f.hom s, fun a m => s.forall.2 fun v => by rw [← map_smul, h.kills a m, map_zero]⟩

theorem Over.of_injective [IsNoetherianRing X.A] (h : V.Over x) (f : U ⟶ V) (i : Injective f) : U.Over x :=
  have := h.finite
  ⟨.of_injective f.hom i, fun a m v => i (by rw [map_smul, h.kills a m, map_zero])⟩

theorem Over.on (h : V.Over x) : V.IsCoherentSupportedIn (.Ici x) :=
  have := h.finite
  ⟨.of_finite, supp_subset_zeros fun a m => Module.mem_annihilator.2 (h.kills a m)⟩

theorem _root_.RamanujanBound.Variety.Point.over (x : X.Point) : x.sheaf.Over x :=
  ⟨inferInstance, fun a m v => by
    obtain ⟨v, rfl⟩ := Submodule.Quotient.mk_surjective _ v
    exact (Submodule.Quotient.mk_eq_zero _).2 (x.ideal.mul_mem_right v m)⟩

namespace IsCoherentSupportedIn

theorem mono (h : V.IsCoherentSupportedIn S) (l : S ⊆ T) : V.IsCoherentSupportedIn T := ⟨h.1, h.2.trans l⟩
theorem self (h : V.IsCoherentSupportedIn S) : V.IsCoherentSupportedIn (X.supp V) := ⟨h.1, subset_rfl⟩
theorem inter (h : V.IsCoherentSupportedIn S) (h' : V.IsCoherentSupportedIn T) : V.IsCoherentSupportedIn (S ∩ T) := ⟨h.1, Set.subset_inter h.2 h'.2⟩
theorem of_null (h : X.Null V) : V.IsCoherentSupportedIn S := ⟨h.coherent, by simp [h.supp_eq]⟩
theorem of_finite [Module.Finite X.A V] (h : X.supp V ⊆ S) : V.IsCoherentSupportedIn S := ⟨.of_finite, h⟩
theorem null (h : V.IsCoherentSupportedIn ∅) : X.Null V := V.null_iff.2 (Set.subset_empty_iff.1 h.2)
theorem twist (h : V.IsCoherentSupportedIn S) (g : X.G) : (V.twist g).IsCoherentSupportedIn S := ⟨h.1, h.2⟩
theorem prod (h : V.IsCoherentSupportedIn S) (h' : W.IsCoherentSupportedIn S) : (V.prod W).IsCoherentSupportedIn S := ⟨h.1.prod h'.1, supp_prod.le.trans (Set.union_subset h.2 h'.2)⟩

theorem pi [Finite ι] {V : ι → X.Mod} (h : ∀ i, (V i).IsCoherentSupportedIn S) : (Mod.pi V).IsCoherentSupportedIn S :=
  ⟨.pi fun i => (h i).1, (supp_pi (F := fun i => V i)).le.trans (Set.iUnion_subset fun i => (h i).2)⟩

theorem tensor (h : V.IsCoherentSupportedIn S) (h' : W.IsCoherentSupportedIn T) : (V.tensor W).IsCoherentSupportedIn (S ∩ T) := ⟨h.1.tensor h'.1, supp_tensor_subset.trans (Set.inter_subset_inter h.2 h'.2)⟩
theorem tensor_right (h : V.IsCoherentSupportedIn S) (h' : X.Coherent W) : (V.tensor W).IsCoherentSupportedIn S := (h.tensor ⟨h', subset_rfl⟩).mono Set.inter_subset_left

theorem of_surjOn (h : V.IsCoherentSupportedIn S) (f : V ⟶ W) (s : X.SurjOn .univ f.hom) : W.IsCoherentSupportedIn S :=
  ⟨coherent_of_surjOn f s h.1, fun _ m => h.2 (s.supp ⟨trivial, m⟩)⟩

theorem of_surjective (h : V.IsCoherentSupportedIn S) (f : V ⟶ W) (s : Surjective f) : W.IsCoherentSupportedIn S := h.of_surjOn f (.of_surjective s)
theorem quot (h : V.IsCoherentSupportedIn S) (P : Submodule X.A V) [V.Homog P] : (V.quot P).IsCoherentSupportedIn S := h.of_surjective (V.toQuot P) P.mkQ_surjective
theorem right (h : V.IsCoherentSupportedIn S) (e : IsExt U V W) : W.IsCoherentSupportedIn S := let ⟨_, g, _, _, s⟩ := e; h.of_surjective g s

variable [IsNoetherianRing X.A]

theorem of_injOn (h : V.IsCoherentSupportedIn S) (f : U ⟶ V) (i : X.InjOn .univ f.hom) : U.IsCoherentSupportedIn S := ⟨coherent_of_injOn f i h.1, fun _ m => h.2 (i.supp ⟨trivial, m⟩)⟩

theorem of_exactOn (h : U.IsCoherentSupportedIn S) (h' : W.IsCoherentSupportedIn S) (f : U ⟶ V) (g : V ⟶ W) (e : X.ExactOn .univ f.hom g.hom) : V.IsCoherentSupportedIn S :=
  ⟨coherent_of_exactOn f g e h.1 h'.1, fun _ m => (e.supp ⟨trivial, m⟩).elim (h.2 ·) (h'.2 ·)⟩

theorem of_injective (h : V.IsCoherentSupportedIn S) (f : U ⟶ V) (i : Injective f) : U.IsCoherentSupportedIn S := h.of_injOn f (.of_injective i)
theorem of_exact (h : U.IsCoherentSupportedIn S) (h' : W.IsCoherentSupportedIn S) (f : U ⟶ V) (g : V ⟶ W) (e : Exact f g) : V.IsCoherentSupportedIn S := h.of_exactOn h' f g (.of_exact e)
theorem sub (h : V.IsCoherentSupportedIn S) (P : Submodule X.A V) [V.Homog P] : (V.sub P).IsCoherentSupportedIn S := h.of_injective (V.incl P) Subtype.val_injective
theorem left (h : V.IsCoherentSupportedIn S) (e : IsExt U V W) : U.IsCoherentSupportedIn S := let ⟨f, _, i, _⟩ := e; h.of_injective f i
theorem middle (h : U.IsCoherentSupportedIn S) (h' : W.IsCoherentSupportedIn S) (e : IsExt U V W) : V.IsCoherentSupportedIn S := let ⟨f, g, _, e, _⟩ := e; h.of_exact h' f g e

end IsCoherentSupportedIn
end Mod

namespace IsAdditive
open RamanujanBound.Variety.Mod
variable {l l' : X.Mod → B}

theorem ext (h : IsAdditive S l) (o : V.IsCoherentSupportedIn S) (e : IsExt U V W) : l V = l U + l W := let ⟨f, g, i, e, s⟩ := e; h.exact f g o i e s

theorem of_ext (null : ∀ V : X.Mod, X.Null V → l V = 0) (ext : ∀ U V W : X.Mod, V.IsCoherentSupportedIn S → IsExt U V W → l V = l U + l W) : IsAdditive S l :=
  ⟨null _, fun f g o i e s => ext _ _ _ o ⟨f, g, i, e, s⟩⟩

theorem mono (h : IsAdditive S l) (s : T ⊆ S) : IsAdditive T l := ⟨h.null, fun f g o => h.exact f g (o.mono s)⟩
theorem zero : IsAdditive S fun _ : X.Mod => (0 : B) := ⟨by simp, by simp⟩

theorem add (h : IsAdditive S l) (h' : IsAdditive S l') : IsAdditive S fun V => l V + l' V :=
  of_ext (fun _ n => by simp [h.null n, h'.null n]) fun _ _ _ o e => by rw [h.ext o e, h'.ext o e]; abel

theorem map {F : Type*} [FunLike F B B'] [AddMonoidHomClass F B B'] (h : IsAdditive S l) (φ : F) : IsAdditive S fun V => φ (l V) :=
  of_ext (fun _ n => by simp [h.null n]) fun _ _ _ o e => by rw [h.ext o e, map_add]

theorem smul {R : Type*} [DistribSMul R B] (h : IsAdditive S l) (r : R) : IsAdditive S fun V => r • l V := h.map (DistribSMul.toAddMonoidHom B r)

theorem sub (h : IsAdditive S l) (h' : IsAdditive S l') : IsAdditive S fun V => l V - l' V := by
  simpa [sub_eq_add_neg] using h.add (h'.smul (-1 : ℤ))

theorem sum {ι : Type*} {t : Finset ι} {l : ι → X.Mod → B} (h : ∀ i ∈ t, IsAdditive S (l i)) : IsAdditive S fun V => ∑ i ∈ t, l i V :=
  of_ext (fun _ n => Finset.sum_eq_zero fun i m => (h i m).null n) fun _ _ _ o e => by
    rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun i m => (h i m).ext o e

theorem twist (h : IsAdditive S l) (d : X.G) : IsAdditive S fun V => l (V.twist d) :=
  ⟨fun {V} => h.null (V := V.twist d), fun {U V W} f g o =>
    h.exact (U := U.twist d) (V := V.twist d) (W := W.twist d) ⟨f.hom, f.map_mem⟩ ⟨g.hom, g.map_mem⟩ (o.twist d)⟩

variable (h : IsAdditive S l)
include h

theorem sub_add_quot (o : V.IsCoherentSupportedIn S) (P : Submodule X.A V) [V.Homog P] : l (V.sub P) + l (V.quot P) = l V := (h.ext o (V.isExt_sub P)).symm
theorem ker_add_image (o : V.IsCoherentSupportedIn S) (f : V ⟶ W) : l (ker f) + l (image f) = l V := (h.ext o (isExt_ker f)).symm

theorem ker_sub_coker (o : V.IsCoherentSupportedIn S) (o' : W.IsCoherentSupportedIn S) (f : V ⟶ W) : l (ker f) - l (coker f) = l V - l W := by
  rw [← h.ker_add_image o f, ← h.sub_add_quot o' f.hom.range]; abel

variable [IsNoetherianRing X.A]

theorem congr (e : ∀ V : X.Mod, V.IsCoherentSupportedIn S → l' V = l V) : IsAdditive S l' :=
  of_ext (fun V n => (e V (.of_null n)).trans (h.null n)) fun U V W o x => by rw [e V o, e U (o.left x), e W (o.right x), h.ext o x]

theorem of_isoOn (o : V.IsCoherentSupportedIn S) (f : V ⟶ W) (i : X.IsoOn .univ f.hom) : l V = l W := by
  have ⟨a, b⟩ := (isoOn_univ f).1 i
  rw [← sub_eq_zero, ← h.ker_sub_coker o (o.of_surjOn f i.surj) f, h.null (V := ker f) a, h.null (V := coker f) b, sub_self]

theorem of_bijective (o : V.IsCoherentSupportedIn S) (f : V ⟶ W) (i : Bijective f) : l V = l W := h.of_isoOn o f (.of_bijective i)

theorem twist_zero (o : V.IsCoherentSupportedIn S) : l (V.twist 0) = l V := h.of_bijective (o.twist 0) ⟨.id, by simp⟩ bijective_id

theorem twist_twist (o : V.IsCoherentSupportedIn S) (a b : X.G) : l ((V.twist a).twist b) = l (V.twist (b + a)) :=
  h.of_bijective ((o.twist a).twist b) ⟨.id, by simp [add_assoc]⟩ bijective_id

theorem prod (o : V.IsCoherentSupportedIn S) (o' : W.IsCoherentSupportedIn S) : l (V.prod W) = l V + l W :=
  h.exact (V := V.prod W) ⟨.inl .., fun m => ⟨m, zero_mem (W.deg _)⟩⟩ ⟨.snd .., And.right⟩ (o.prod o') LinearMap.inl_injective Exact.inl_snd
    LinearMap.snd_surjective

theorem sub_congr {P Q : Submodule X.A V} [V.Homog P] [V.Homog Q] (o : (V.sub P).IsCoherentSupportedIn S) (a : ∀ (x : X.Point), ∀ v ∈ P, ∃ r ∉ x.ideal, r • v ∈ Q)
    (b : ∀ (x : X.Point), ∀ v ∈ Q, ∃ r ∉ x.ideal, r • v ∈ P) : l (V.sub P) = l (V.sub Q) := by
  have key (R : Submodule X.A V) [V.Homog R] (le : P ⊓ Q ≤ R) (c : ∀ (x : X.Point), ∀ v ∈ R, ∃ r ∉ x.ideal, r • v ∈ P ⊓ Q) :
      ∃ f : V.sub (P ⊓ Q) ⟶ V.sub R, X.IsoOn .univ f.hom :=
    ⟨⟨Submodule.inclusion le, id⟩, .mk (.of_injective (Submodule.inclusion_injective le)) <| Variety.surjOn_iff.2 fun x _ v =>
      (c x v v.2).imp fun r m => ⟨m.1, ⟨_, m.2⟩, rfl⟩⟩
  obtain ⟨f, hf⟩ := key P inf_le_left fun x v m => (a x v m).imp fun r e => ⟨e.1, P.smul_mem r m, e.2⟩
  obtain ⟨g, hg⟩ := key Q inf_le_right fun x v m => (b x v m).imp fun r e => ⟨e.1, e.2, Q.smul_mem r m⟩
  have o := o.of_injOn f hf.inj
  rw [← h.of_isoOn o f hf, h.of_isoOn o g hg]

theorem image_add_image (o : V.IsCoherentSupportedIn S) (f : U ⟶ V) (g : V ⟶ W) (e : X.ExactOn .univ f.hom g.hom) : l (image f) + l (image g) = l V := by
  rw [← h.ker_add_image o g, image, h.sub_congr (P := f.hom.range) (Q := g.hom.ker) (o.sub _) _ fun x => (Point.exact_iff.1 (e x trivial)).2]
  rintro x _ ⟨v, rfl⟩
  simpa using (Point.exact_iff.1 (e x trivial)).1 v

theorem image_of_injOn (o : U.IsCoherentSupportedIn S) (f : U ⟶ V) (i : X.InjOn .univ f.hom) : l (image f) = l U := by
  rw [← h.ker_add_image o f, h.null (V := ker f) ((injOn_univ f).1 i), zero_add]

theorem image_of_surjOn (o : W.IsCoherentSupportedIn S) (g : V ⟶ W) (s : X.SurjOn .univ g.hom) : l (image g) = l W := by
  rw [← h.sub_add_quot o g.hom.range, h.null (V := coker g) ((surjOn_univ g).1 s), add_zero]

theorem of_exactOn (o : V.IsCoherentSupportedIn S) (f : U ⟶ V) (g : V ⟶ W) (i : X.InjOn .univ f.hom) (e : X.ExactOn .univ f.hom g.hom)
    (s : X.SurjOn .univ g.hom) : l V = l U + l W := by
  rw [← h.image_add_image o f g e, h.image_of_injOn (o.of_injOn f i) f i, h.image_of_surjOn (o.of_surjOn g s) g s]

theorem pi [Fintype ι] {V : ι → X.Mod} (o : ∀ i, (V i).IsCoherentSupportedIn S) : l (Mod.pi V) = ∑ i, l (V i) := by
  classical
  revert V
  refine Fintype.induction_empty_option (P := fun ι _ => ∀ {V : ι → X.Mod}, (∀ i, (V i).IsCoherentSupportedIn S) → l (Mod.pi V) = ∑ i, l (V i))
    (fun α β _ e ih V o => ?_) (fun _ => ?_) (fun α _ ih V o => ?_) ι
  · let _ := Fintype.ofEquiv β e.symm
    rw [← e.sum_comp, ← ih fun _ => o _]
    exact h.of_bijective (.pi o) ⟨.pi fun a => .proj (e a), fun m a _ => m _ trivial⟩ (Equiv.piCongrLeft (fun b => V b) e).symm.bijective
  · simpa using h.null .of_subsingleton
  · rw [Fintype.sum_option, ← ih fun _ => o _, ← h.prod (o _) (.pi fun _ => o _)]
    exact h.of_bijective (.pi o) ⟨(LinearEquiv.piOptionEquivProd X.A (M := fun i => V i)).toLinearMap,
      fun m => ⟨m _ trivial, fun a _ => m _ trivial⟩⟩ (LinearEquiv.bijective _)

end IsAdditive
end RamanujanBound.Variety
