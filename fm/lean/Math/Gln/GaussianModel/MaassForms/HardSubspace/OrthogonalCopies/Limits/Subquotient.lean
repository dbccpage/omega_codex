import Gln.GaussianModel.Foundations.ChargedBits.HiddenVariables
import Gln.GaussianModel.MaassForms.HardSubspace.OrthogonalCopies.Limits.Constants

noncomputable section
namespace Maass.HardSubspace₂
open GaussianFoundations GaussianFoundations.TestsBoundedBy Maass.First Lin.Sub
variable {L : Lin} {ι α : Type} [Finite ι] [Finite α]

namespace Piece
variable (S : Subquot L α)

structure Induces (a : AddMonoid.End (α → L.M)) (b : AddMonoid.End S.lin.M) : Prop where
  top : ∀ x ∈ S.top, a x ∈ S.top
  cls (t : S.top) : b (S.cls (fun _ : Unit => t) ()) = S.cls (fun _ : Unit => ⟨_, top _ t.2⟩) ()

def keeps : Subring (AddMonoid.End (α → L.M)) :=
  let k (X : L.Sub α) : Subring (AddMonoid.End (α → L.M)) :=
    { carrier := {a | ∀ x ∈ X, a x ∈ X}
      zero_mem' _ _ := zero_mem X
      one_mem' _ := id
      neg_mem' h x m := neg_mem (h x m)
      add_mem' h h' x m := add_mem (h x m) (h' x m)
      mul_mem' h h' x m := h _ (h' x m) }
  k S.top ⊓ k S.bot

theorem exists_endo : ∃ f : keeps S →+* AddMonoid.End S.lin.M, ∀ a, Induces S a.1 (f a) := by
  let c : S.top →+ S.lin.M := .mk' (fun t => S.cls (fun _ : Unit => t) ()) fun _ _ => rfl
  have sur : Function.Surjective c := fun u => let ⟨t, e⟩ := S.cls_surjective fun _ : Unit => u; ⟨t (), congrFun e ()⟩
  have zero (t) : c t = 0 ↔ t.1 ∈ S.bot := by
    show S.cls (fun _ : Unit => t) () = 0 ↔ _; simpa [funext_iff, Unique.forall_iff, Subquot.flat] using S.cls_eq_zero (t := fun _ : Unit => t)
  let r (a : keeps S) : S.top →+ S.top := .mk' (fun t => ⟨a.1 t, a.2.1 _ t.2⟩) fun _ _ => Subtype.ext (map_add a.1 ..)
  have k (a) : ∃ f : AddMonoid.End S.lin.M, ∀ t, f (c t) = c (r a t) :=
    ⟨c.liftOfSurjective sur ⟨c.comp (r a), fun t m => (zero _).2 (a.2.2 _ ((zero _).1 m))⟩, c.liftOfRightInverse_comp_apply _ _ _⟩
  choose f e using k
  refine ⟨.mk' ⟨⟨f, ?_⟩, fun a b => ?_⟩ fun a b => ?_, fun a => ⟨a.2.1, e a⟩⟩ <;> refine DFunLike.ext _ _ (sur.forall.2 fun t => ?_)
  · exact e 1 t
  · show f (a * b) _ = f a (f b _); simp only [e]; rfl
  · show f (a + b) _ = f a _ + f b _; simp only [e]; rfl

namespace Induces
variable {S} {a : AddMonoid.End (α → L.M)} {b : AddMonoid.End S.lin.M} (h : Induces S a b)
include h

theorem maps {X Y : L.Sub (ι × α)} (m : ∀ x ∈ X, (fun p => a (fun j => x (p.1, j)) p.2) ∈ Y) : ∀ x ∈ S.induce X, (fun i => b (x i)) ∈ S.induce Y := by
  rintro _ ⟨t, x, rfl⟩; exact ⟨fun i => ⟨_, h.top _ (t i).2⟩, m _ x, funext fun i => (h.cls (t i)).symm⟩

theorem isGraph {G : L.Sub ((Unit ⊕ Unit) × α)} (g : ∀ x, x ∈ G ↔ a (fun j => x (.inl (), j)) = fun j => x (.inr (), j)) : IsGraph (S.induce G) b := by
  refine fun x => ⟨?_, fun k => ?_⟩
  · rintro ⟨t, m, rfl⟩
    exact (h.cls (t _)).trans (congrArg (fun t => S.cls (fun _ : Unit => t) ()) (Subtype.ext ((g _).1 m)))
  obtain ⟨t, rfl⟩ := S.cls_surjective x
  refine ⟨Sum.elim (fun _ => t (.inl ())) fun _ => ⟨_, h.top _ (t (.inl ())).2⟩, (g _).2 rfl, ?_⟩
  ext (_ | _); exacts [rfl, (h.cls _).symm.trans k]

end Induces

def diag : AddMonoid.End L.M →+* AddMonoid.End (α → L.M) := .mk' ⟨⟨fun a => AddMonoidHom.compLeft a α, rfl⟩, fun _ _ => rfl⟩ fun _ _ => rfl

variable [Ranked L] [Degrees L] {S} (b : Neutral S.bot) (t : Neutral S.top)

abbrev toDeg : Deg (Degrees.divisors L) S.lin where
  Bd :=
    { Mem Y := Bdl (S.lift Y)
      top := by intros; simpa using Bdl.right t.1
      inf h h' := by simpa using Bdl.inf h h'
      map h := by simpa only [Subquot.lift_map] using Bdl.sup (Bdl.map h) (Bdl.right b.1)
      comap h := by simpa only [Subquot.lift_comap] using Bdl.inf (Bdl.comap h) (Bdl.right t.1) }
  dg {ι} _ E Y := (deg (fun p => E p.1) (S.lift Y) - deg (fun p => E p.1) (S.bot.right ι)) / S.size
  degree_bot₂ := by simp
  degreeUnit := by simp [(Neutral.right t).2, (Neutral.right b).2]
  degree_fibre {ι κ _ _ f D E X Z} i h h' := by
    have := deg_fibre (f := Subquot.mat α f) (D := fun p => D p.1) (E := fun p => E p.1)
      (fun p x z => by simpa using i p.1 _ fun k => z (k, p.2)) h h'
    rw [Subquot.lift_inf, Subquot.lift_sup, Subquot.lift_map, Subquot.lift_comap, sup_assoc, sup_eq_right.2 (S.le_lift Z),
      ← inf_assoc, inf_right_comm, inf_eq_left.2 (S.lift_le X)]
    have p := S.size_pos
    linear_combination this / S.size
  degreeAdd {ι _} D E X h := by
    rw [deg_add_const, deg_add_const, S.rk_lift, rk_right, ddeg]
    have := S.size_pos; field_simp; ring
  degree_local {ι _} F D E U V X u v d h := by
    have k {X : L.Sub (ι × α)} := Deg.ofDegrees.degree_local (X := X) (fun p => F p.1) (fun p => u p.1) (fun p => v p.1) d
    linear_combination (norm := (simp only [dg]; ring1)) (k h - k (Bdl.right b.1)) / S.size

theorem exact_toDeg [Complete L] : letI := toDeg b t; Exact S.lin := by
  let _ := toDeg b t
  have zero {ι : Type} [Finite ι] (Y : S.lin.Sub ι) : dg (fun _ => 0) Y = -ht (S.lift Y) / S.size := by
    show (deg (fun _ => 0) (S.lift Y) - deg (fun _ => 0) (S.bot.right ι)) / S.size = _; simp [(Neutral.right b).2]
  refine ⟨fun {_ _ Y} (h : Bdl (S.lift Y)) => ?_, fun {ι} _ c => ?_⟩
  · rw [zero, zero_mul]; exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.2 (ht_nonneg h)) S.size_pos.le
  convert (Degrees.closed (-(c * S.size))).preimage (S.continuous_lift (ι := ι)) using 1
  exact Set.ext fun Y => and_congr Iff.rfl (by rw [zero, le_div_iff₀ S.size_pos, le_neg])

include b t in
theorem dense_bundle_lift : Dense {X : S.lin.Sub ι | Bdl (S.lift X)} :=
  (Function.LeftInverse.surjective S.induce_lift).denseRange.dense_of_mapsTo S.continuous_induce (Degrees.dense (L := L)) fun X (h : Bdl X) =>
    show Bdl (S.lift (S.induce X)) by rw [S.lift_induce]; exact Bdl.sup (Bdl.inf h (Bdl.right t.1)) (Bdl.right b.1)

include b t in
theorem exists_degrees [Complete L] : ∃ (_ : Degrees S.lin) (e : L.Div →ₗ[ℝ] S.lin.Div), (∀ D E, e (D ⊓ E) = e D ⊓ e E) ∧ (∀ D, ddeg (e D) = ddeg D) ∧
    ∀ {ι : Type} [Finite ι] {Y : S.lin.Sub ι}, Bdl (S.lift Y) → Bdl Y ∧
      ∀ E : ι → L.Div, deg (fun i => e (E i)) Y = (deg (fun p => E p.1) (S.lift Y) - deg (fun p => E p.1) (S.bot.right ι)) / S.size := by
  let _ := toDeg b t
  have := exact_toDeg b t
  have dense {ι : Type} [Finite ι] : Dense {X : S.lin.Sub ι | Bd X} := dense_bundle_lift b t
  let _ : Sited S.lin := ⟨fun _ => .id _, fun _ => rfl, fun _ _ _ => rfl, fun _ => ⟨∅, by simp⟩⟩
  exact ⟨toDegrees (L := S.lin) @dense, .id, fun _ _ => rfl, fun _ => rfl, fun h => ⟨h, fun E => deg_eq_degree (L := S.lin) @dense E h⟩⟩

include b t in
theorem le_deg_graph {a D} {G : Graph L} (g : IsGraph G a) (k : a ∈ stabilizerSubring S.top) (f : Bdl G) (h : 0 ≤ deg (Sum.elim (fun _ => 0) fun _ => D) G) :
    deg (fun p => Sum.elim (fun _ => 0) (fun _ => D) p.1) (S.bot.right (Unit ⊕ Unit)) ≤
      deg (fun p => Sum.elim (fun _ => 0) (fun _ => D) p.1) (G.left α ⊓ S.top.right _ ⊔ S.bot.right _) := by
  have := Fintype.ofFinite α; have := b.1; have := t.1
  set E : (Unit ⊕ Unit) × α → L.Div := fun p => Sum.elim (fun _ => 0) (fun _ => D) p.1
  have i : (Mat.pull (.inl (), ·)).Integral E fun _ : α => 0 := .pull fun _ => le_rfl
  have h₀ : 0 ≤ deg E (G.left α) := by
    rw [deg, vol_left, ht_left f]; simpa [E, deg, mul_sub] using mul_nonneg (Nat.cast_nonneg (Fintype.card α)) h
  have h₁ := deg_fibre i (Bdl.left (κ := α) f) t.1
  rw [show G.left α ⊓ S.top.comap _ = G.left α ⊓ S.top.right _ from Lin.Sub.ext fun x => and_congr_right fun m =>
    ⟨fun x => mem_right.2 (by rintro (_ | _); exacts [by simpa using x, (funext fun j => (g _).1 (mem_left.1 m j)) ▸ k _ (by simpa using x)]), fun x => by simpa using mem_right.1 x (.inl ())⟩] at h₁
  have h₂ := deg_sup_add_inf E (X := G.left α ⊓ S.top.right _) (Y := S.bot.right _) (by in_class) (by in_class)
  have h₃ := deg_le_map i (X := G.left α ⊓ S.top.right _ ⊓ S.bot.right _) (by in_class) fun x m z => by
    have z j : x (.inl (), j) = 0 := by simpa using congrFun z j
    ext ⟨_ | _, j⟩; exacts [z j, ((g _).1 (mem_left.1 m.1.1 j)).symm.trans (by simp [z])]
  have n {X : L.Sub α} (h : Bdl X) : deg (fun _ => 0) X ≤ 0 := by simpa using ht_nonneg h
  have := n (X := (G.left α).map (.pull (.inl (), ·)) ⊔ S.top) (by in_class)
  have := h₃.trans (n (by in_class))
  rw [show deg (fun _ => 0) S.top = 0 by simp [t.2]] at h₁; linarith

end Piece

namespace Heights
open Piece
variable {K : Type} [Field K] [NumberField K] [Ranked L] [Complete L] [Degrees L]

theorem exists_subquot (H : Heights K L) (S : Subquot L α) (b : H.Const S.bot) (t : H.Const S.top) :
    ∃ (_ : Degrees S.lin) (H' : Heights K S.lin), ∀ {ι : Type} [Finite ι] {X : L.Sub (ι × α)}, H.Const X → H'.Const (S.induce X) := by
  obtain ⟨_, e, inf, dd, dg⟩ := exists_degrees b.neutral t.neutral
  obtain ⟨f, ind⟩ := exists_endo S
  obtain ⟨ρ, act⟩ := H.toKernels.exists_map (f.comp (diag.restrict ((keeps S).comap diag) _ fun _ => id)) fun g => ⟨t.keeps g, b.keeps g⟩
  have ind {I k} (g : Good I k) : Induces S (diag (H.act k)) (ρ.act k) := by rw [act g]; exact ind ⟨_, _⟩
  refine ⟨‹_›, ⟨⟨fun v => e (H.div v), fun v => ?_, fun v => (dd _).trans (H.divisorDegree_div v), fun n => ?_⟩, ρ, fun {I k D} g s => ?_⟩, fun {ι _ X} c => ?_⟩
  · simpa [H.div_nonneg] using inf 0 (H.div v)
  · rw [← inf, H.div_inf n, map_zero]
  · obtain ⟨G, gr, bd, h⟩ := H.act_morphism g s
    have ⟨b', d⟩ := dg (Y := S.induce (G.left α)) (by have := b.1; have := t.1; rw [S.lift_induce]; in_class)
    refine ⟨_, (ind g).isGraph fun x => mem_left.trans ((forall_congr' fun _ => gr _).trans funext_iff.symm), b', ?_⟩
    have := div_nonneg (sub_nonneg.2 (le_deg_graph b.neutral t.neutral gr (t.keeps g) bd h)) S.size_pos.le
    rw [← S.lift_induce, ← d] at this
    convert this using 2; funext i; cases i <;> simp [Finsupp.apply_linearCombination, Function.comp_def]
  · have n : Neutral (S.lift (S.induce X)) := by have := b.neutral; have := t.neutral; have := c.neutral; rw [S.lift_induce]; in_class
    exact ⟨(dg n.1).1, by simpa [n.2, (Neutral.right b.neutral).2] using (dg n.1).2 0, fun g => (ind g).maps (c.keeps g)⟩

omit [Complete L] in
theorem exists_action {H : Heights K L} {S : Subquot L α} [Degrees S.lin] {H' : Heights K S.lin}
    (c : ∀ {ι : Type} [Finite ι] {X : L.Sub (ι × α)}, H.Const X → H'.Const (S.induce X)) {G : Type} [Group G] (π : G →* Equiv.Perm α)
    (t : ∀ g, ∀ x ∈ S.top, x ∘ (π g).symm ∈ S.top) (b : ∀ g, ∀ x ∈ S.bot, x ∘ (π g).symm ∈ S.bot) :
    ∃ θ : G →* AddMonoid.End S.lin.M, ∀ g, θ g ∈ ends H'.consts ∧ ∀ {ι : Type} [Finite ι] {X Y : L.Sub (ι × α)},
      (∀ x ∈ X, (fun p => x (p.1, (π g).symm p.2)) ∈ Y) → ∀ x ∈ S.induce X, (fun i => θ g (x i)) ∈ S.induce Y := by
  obtain ⟨f, ind⟩ := exists_endo S
  let ρ : G →* keeps S := ⟨⟨fun g => ⟨AddMonoidHom.mk' (fun x : α → L.M => x ∘ (π g).symm) fun _ _ => rfl, t g, b g⟩,
    Subtype.ext (by simp only [_root_.map_one]; rfl)⟩, fun _ _ => Subtype.ext (by simp only [map_mul]; rfl)⟩
  refine ⟨f.toMonoidHom.comp ρ, fun g => ⟨⟨_, (ind (ρ g)).isGraph (G := ker (.pull (fun j => (.inl (), (π g).symm j)) - .pull (.inr (), ·))) fun x => ?_,
    c (H.consts.comap H.consts.bot)⟩, fun h => (ind (ρ g)).maps h⟩⟩
  simp [sub_eq_zero]; rfl

end Heights
end Maass.HardSubspace₂
