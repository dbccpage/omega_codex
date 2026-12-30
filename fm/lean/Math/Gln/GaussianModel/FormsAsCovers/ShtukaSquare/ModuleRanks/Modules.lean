import Gln.GaussianModel.FormsAsCovers.ShtukaSquare.ModuleRanks.Defs

noncomputable section
namespace FormsAsCovers.Blur.ModuleRanks
open GaussianFoundations GaussianFoundations.Laurent QuaternionForms Submodule
open scoped ENNReal NNReal
variable {𝔻 𝔼 R R' E Λ Ω : Type} [AddCommGroup 𝔻] [AddCommGroup 𝔼] [Ring R] [Ring R'] [Ring E] [Ring Λ] {𝓡 𝓡' : Graded 𝔻 R} {𝓢 : Graded 𝔼 R'}
  {F F' 𝔞 𝔟 : Set (𝔻 × R)} {a b c t : 𝔻} {s s' : R} {p : 𝔼 → 𝔻} {Φ : 𝔼 → 𝔼 → R' → R}

theorem mem_sup_of_le {V : Type} [AddCommGroup V] [Module Λ V] {A B A' B' : Submodule Λ V} {ξ} (m : ξ ∈ A ⊔ B) (a : A ≤ A') (b : B ≤ B') : ξ ∈ A' ⊔ B' := sup_le_sup a b m

namespace Graded

theorem le_iff : 𝓡 ≤ 𝓡' ↔ 𝓡.all ⊆ 𝓡'.all := ⟨fun h p m => h p.1 m, fun h a s m => @h (a, s) m⟩

theorem mem_of_le (h : 𝓡 ≤ 𝓡') (m : s ∈ 𝓡.sec a) : s ∈ 𝓡'.sec a := h a m

theorem one_mem' (𝓡 : Graded 𝔻 R) (a) : 1 ∈ 𝓡.sec (a - a) := sub_self a ▸ 𝓡.one_mem

theorem mul_mem' (h : s ∈ 𝓡.sec (c - b)) (k : s' ∈ 𝓡.sec (b - a)) : s * s' ∈ 𝓡.sec (c - a) := sub_add_sub_cancel c b a ▸ 𝓡.mul_mem h k

theorem mem_sub {p : 𝔻 × R} (h : p ∈ 𝓡.all) (t) : p.2 ∈ 𝓡.sec (t - (t - p.1)) := (sub_sub_cancel t p.1).symm ▸ h

theorem subset_closure : F ⊆ (closure F).all := fun _ m => AddSubgroup.mem_iInf.2 (·.2 m)

theorem closure_le : closure F ≤ 𝓡 ↔ F ⊆ 𝓡.all := ⟨fun h => subset_closure.trans (le_iff.1 h), fun h _ _ m => AddSubgroup.mem_iInf.1 m ⟨𝓡, h⟩⟩

@[gcongr] theorem closure_mono (h : F ⊆ F') : closure F ≤ closure F' := closure_le.2 (h.trans subset_closure)

theorem le_closure (h : 𝓡.all ⊆ F) : 𝓡 ≤ closure F := le_iff.2 (h.trans subset_closure)

theorem countable_closure [Countable 𝔻] (h : F.Countable) : (closure F).all.Countable := by
  let A := Subring.closure (Prod.snd '' F)
  have le : closure F ≤ ⟨fun _ => A.toAddSubgroup, A.one_mem, A.mul_mem⟩ := closure_le.2 fun p m => Subring.subset_closure ⟨p, m, rfl⟩
  have := (h.image Prod.snd).to_subtype
  have : Countable (FreeRing ↥(Prod.snd '' F)) := Cardinal.mk_le_aleph0_iff.1 (by simp)
  have : A ≤ (FreeRing.lift (Subtype.val : ↥(Prod.snd '' F) → R)).range := Subring.closure_le.2 fun s m => ⟨.of ⟨s, m⟩, by simp⟩
  exact (Set.countable_univ.prod (Set.countable_range (FreeRing.lift (Subtype.val : ↥(Prod.snd '' F) → R)))).mono fun p m => Set.mem_prod.2 ⟨Set.mem_univ _, this (le p.1 m)⟩

def comap (𝓡 : Graded 𝔻 R) (d : 𝔼 →+ 𝔻) (φ : R' →+* R) : Graded 𝔼 R' :=
  ⟨fun a => (𝓡.sec (d a)).comap φ, by simpa using 𝓡.one_mem, fun h k => by simpa using 𝓡.mul_mem h k⟩

structure Maps (𝓢 : Graded 𝔼 R') (𝓡 : Graded 𝔻 R) (p : 𝔼 → 𝔻) (Φ : 𝔼 → 𝔼 → R' → R) : Prop extends IsRep 𝓢 Φ where
  mem {a b : 𝔼} {s : R'} : s ∈ 𝓢.sec (b - a) → Φ a b s ∈ 𝓡.sec (p b - p a)

theorem maps_hom {H : Type} [FunLike H R' R] [RingHomClass H R' R] (φ : H) (h : ∀ {a b s}, s ∈ 𝓢.sec (b - a) → φ s ∈ 𝓡.sec (p b - p a)) :
    𝓢.Maps 𝓡 p fun _ _ => φ := ⟨⟨fun _ _ => map_add .., fun _ _ => map_mul ..⟩, h⟩

structure IsIdeal (𝓡 : Graded 𝔻 R) (𝔞 : Set (𝔻 × R)) : Prop where
  subset : 𝔞 ⊆ 𝓡.all
  mul {a : 𝔻} {s : R} {p : 𝔻 × R} : s ∈ 𝓡.sec a → p ∈ 𝔞 → ∃ q ∈ 𝔞, ∃ s' ∈ 𝓡.sec (a + p.1 - q.1), s * p.2 = q.2 * s'

theorem isIdeal_scalar (m : s ∈ 𝓡.sec a) (h : ∀ s', Commute s s') : 𝓡.IsIdeal {(a, s)} :=
  ⟨Set.singleton_subset_iff.2 m, by rintro b s' _ k rfl; exact ⟨_, rfl, s', by simpa, (h s').symm⟩⟩

end Graded

namespace IsRep
variable {π : 𝔻 → 𝔻 → R → E} (h : IsRep 𝓡 π)
include h

theorem mono (l : 𝓡' ≤ 𝓡) : IsRep 𝓡' π := ⟨fun x y => h.add (l _ x) (l _ y), fun x y => h.mul (l _ x) (l _ y)⟩

theorem zero (a b) : π a b 0 = 0 := by simpa using h.add (a := a) (b := b) (zero_mem _) (zero_mem _)

theorem map_sub (x : s ∈ 𝓡.sec (b - a)) (y : s' ∈ 𝓡.sec (b - a)) : π a b (s - s') = π a b s - π a b s' := by
  rw [eq_sub_iff_add_eq, ← h.add (sub_mem x y) y, sub_add_cancel]

theorem map_sum {ι : Type} (Z : Finset ι) {s : ι → R} (m : ∀ i, s i ∈ 𝓡.sec (b - a)) : π a b (∑ i ∈ Z, s i) = ∑ i ∈ Z, π a b (s i) := by
  induction Z using Finset.cons_induction with
  | empty => exact h.zero ..
  | cons i Z _ e => rw [Finset.sum_cons, Finset.sum_cons, h.add (m i) (sum_mem fun i _ => m i), e]

theorem one_mul (m : s ∈ 𝓡.sec (b - a)) : π b b 1 * π a b s = π a b s := by rw [← h.mul (𝓡.one_mem' b) m, _root_.one_mul]

theorem mul_one (m : s ∈ 𝓡.sec (b - a)) : π a b s * π a a 1 = π a b s := by rw [← h.mul m (𝓡.one_mem' a), _root_.mul_one]

theorem comp (k : 𝓢.Maps 𝓡 p Φ) : IsRep 𝓢 fun a b s => π (p a) (p b) (Φ a b s) :=
  ⟨fun x y => by rw [k.add x y, h.add (k.mem x) (k.mem y)], fun x y => by rw [k.mul x y, h.mul (k.mem x) (k.mem y)]⟩

theorem map (φ : E →+* R') : IsRep 𝓡 fun a b s => φ (π a b s) := ⟨fun x y => by rw [h.add x y, map_add], fun x y => by rw [h.mul x y, map_mul]⟩

end IsRep

theorem Graded.Maps.mono {𝓢' : Graded 𝔼 R'} (h : 𝓢.Maps 𝓡 p Φ) (l : 𝓢' ≤ 𝓢) (k : 𝓡 ≤ 𝓡') : 𝓢'.Maps 𝓡' p Φ := ⟨h.toIsRep.mono l, fun m => k _ (h.mem (l _ m))⟩

namespace SubquotientModule₂
variable {N N' N'' : SubquotientModule₂ 𝔻 R Λ} {A B : 𝔻 → Submodule Λ N.V} {G : Gauge Λ} {ξ : N.V} {f : 𝔻 → N.V →ₗ[Λ] N'.V}

theorem stable_top : N.Stable 𝓡 ⊤ := fun _ _ _ _ _ _ => trivial

theorem stable_bot : N.Stable 𝓡 ⊥ := by rintro _ _ _ _ _ (rfl : _ = _); simp

namespace Stable

theorem mono (h : N.Stable 𝓡 A) (l : 𝓡' ≤ 𝓡) : N.Stable 𝓡' A := fun _ _ _ m => h (l _ m)

theorem sup (h : N.Stable 𝓡 A) (k : N.Stable 𝓡 B) : N.Stable 𝓡 (A ⊔ B) := fun a b s m =>
  show A a ⊔ B a ≤ (A b ⊔ B b).comap (N.act a b s) from sup_le (fun _ x => mem_sup_left (h m _ x)) fun _ x => mem_sup_right (k m _ x)

theorem inf (h : N.Stable 𝓡 A) (k : N.Stable 𝓡 B) : N.Stable 𝓡 (A ⊓ B) := fun _ _ _ m _ x => ⟨h m _ x.1, k m _ x.2⟩

theorem iSup {ι : Sort*} {A : ι → 𝔻 → Submodule Λ N.V} (h : ∀ i, N.Stable 𝓡 (A i)) : N.Stable 𝓡 fun t => ⨆ i, A i t := fun a b s m =>
  show _ ≤ (⨆ i, A i b).comap (N.act a b s) from iSup_le fun i _ x => mem_iSup_of_mem i (h i m _ x)

theorem iInf {ι : Sort*} {A : ι → 𝔻 → Submodule Λ N.V} (h : ∀ i, N.Stable 𝓡 (A i)) : N.Stable 𝓡 fun t => ⨅ i, A i t :=
  fun _ _ _ m _ x => (mem_iInf _).2 fun i => h i m _ ((mem_iInf _).1 x i)

theorem pull (h : N.Stable 𝓡 A) (k : 𝓢.Maps 𝓡 p Φ) : (N.pull p Φ).Stable 𝓢 (A <| p ·) := fun _ _ _ m => h (k.mem m)

end Stable

theorem ideal_le_iff {W} : N.ideal 𝔞 A t ≤ W ↔ ∀ p ∈ 𝔞, ∀ ξ ∈ A (t - p.1), N.act (t - p.1) t p.2 ξ ∈ W := by
  simp only [ideal, iSup_le_iff, map_le_iff_le_comap]; rfl

theorem mem_ideal {p} (m : p ∈ 𝔞) (e : t - p.1 = a) (x : ξ ∈ A a) : N.act a t p.2 ξ ∈ N.ideal 𝔞 A t := by subst e; exact ideal_le_iff.1 le_rfl p m ξ x

@[gcongr] theorem ideal_mono (h : 𝔞 ⊆ 𝔟) (k : A ≤ B) : N.ideal 𝔞 A t ≤ N.ideal 𝔟 B t := ideal_le_iff.2 fun _ m _ x => mem_ideal (h m) rfl (k _ x)

@[simp] theorem ideal_singleton : N.ideal {(a, s)} A t = (A (t - a)).map (N.act (t - a) t s) := iSup_singleton

theorem ideal_union : N.ideal (𝔞 ∪ 𝔟) A t = N.ideal 𝔞 A t ⊔ N.ideal 𝔟 A t := iSup_union

theorem cut_prod : (N.prod N').cut 𝔞 = (N.cut 𝔞).prod (N'.cut 𝔞) := by
  have this (t) : (N.prod N').ideal 𝔞 (N.prod N').top t = (N.ideal 𝔞 N.top t).prod (N'.ideal 𝔞 N'.top t) := by
    simp only [ideal, LinearMap.prodMap_map_prod]; simp only [LinearMap.prod_eq_sup_map, Submodule.map_iSup, iSup_sup_eq]
  exact congrArg (SubquotientModule₂.mk _ _ _) (funext fun t => (congrArg _ (this t)).trans (prod_sup_prod ..))

theorem len_prod : (N.prod N').len G t = N.len G t + N'.len G t := by simp only [len, part, LinearMap.prodMap_map_prod, Gauge.prod]

theorem len_quot_le : (N.quot A).len G t ≤ N.len G t := G.anti_right le_sup_left

theorem len_sub_le (l : A ≤ N.top) : (N.sub A).len G t ≤ N.len G t := G.mono_left (map_mono (l t))

namespace Over
variable (h : N.Over 𝓡)
include h

theorem mono (l : 𝓡' ≤ 𝓡) : N.Over 𝓡' := ⟨h.toIsRep.mono l, h.top.mono l, h.bot.mono l⟩

theorem sub (k : N.Stable 𝓡 A) : (N.sub A).Over 𝓡 := ⟨h.1, k, h.bot⟩

theorem quot (k : N.Stable 𝓡 A) : (N.quot A).Over 𝓡 := ⟨h.1, h.top, h.bot.sup k⟩

theorem prod (k : N'.Over 𝓡) : (N.prod N').Over 𝓡 :=
  ⟨⟨fun x y => by simp only [h.add x y, k.add x y]; rfl, fun x y => by simp only [h.mul x y, k.mul x y]; rfl⟩,
    fun _ _ _ m _ x => ⟨h.top m _ x.1, k.top m _ x.2⟩, fun _ _ _ m _ x => ⟨h.bot m _ x.1, k.bot m _ x.2⟩⟩

theorem pull (k : 𝓢.Maps 𝓡 p Φ) : (N.pull p Φ).Over 𝓢 := ⟨h.comp k, h.top.pull k, h.bot.pull k⟩

theorem act_act (x : s ∈ 𝓡.sec (c - b)) (y : s' ∈ 𝓡.sec (b - a)) (ξ) : N.act b c s (N.act a b s' ξ) = N.act a c (s * s') ξ := congr($(h.mul x y) ξ).symm

theorem one_act (m : s ∈ 𝓡.sec (b - a)) (ξ) : N.act b b 1 (N.act a b s ξ) = N.act a b s ξ := congr($(h.one_mul m) ξ)

theorem act_one (m : s ∈ 𝓡.sec (b - a)) (ξ) : N.act a b s (N.act a a 1 ξ) = N.act a b s ξ := congr($(h.mul_one m) ξ)

theorem mem_part (m : s ∈ 𝓡.sec (b - a)) (x : ξ ∈ N.top a) : N.act a b s ξ ∈ N.part b := ⟨_, h.top m _ x, h.one_act m ξ⟩

theorem part_le : N.part t ≤ N.top t := map_le_iff_le_comap.2 (h.top (𝓡.one_mem' t))

theorem eq_of_part (x : ξ ∈ N.part t) : N.act t t 1 ξ = ξ := by obtain ⟨η, -, rfl⟩ := x; exact h.one_act (𝓡.one_mem' t) η

theorem ideal_le (k : 𝔞 ⊆ 𝓡.all) : N.ideal 𝔞 N.top t ≤ N.part t := ideal_le_iff.2 fun _ m _ => h.mem_part (Graded.mem_sub (k m) t)

theorem ideal (i : 𝓡.IsIdeal 𝔞) (k : N.Stable 𝓡 A) : N.Stable 𝓡 (N.ideal 𝔞 A) := fun a b s m =>
  show _ ≤ (N.ideal 𝔞 A b).comap (N.act a b s) from ideal_le_iff.2 fun p x ξ y => by
    obtain ⟨q, z, s', m', e⟩ := i.mul m x
    rw [show b - a + p.1 - q.1 = b - q.1 - (a - p.1) by abel] at m'
    rw [mem_comap, h.act_act m (Graded.mem_sub (i.subset x) a), e, ← h.act_act (Graded.mem_sub (i.subset z) b) m']
    exact mem_ideal z rfl (k m' _ y)

theorem cut (i : 𝓡.IsIdeal 𝔞) : (N.cut 𝔞).Over 𝓡 := h.quot (h.ideal i h.top)

theorem len_add (k : N.Stable 𝓡 A) (l : A ≤ N.top) (t) : (N.sub A).len G t + (N.quot A).len G t = N.len G t := by
  have e := G.sup_left ((N.sub A).part t) (N.part t) (N.bot t)
  rw [sup_eq_right.2 (show (N.sub A).part t ≤ N.part t from map_mono (l t))] at e
  refine (congrArg _ (le_antisymm (G.anti_right (sup_le (le_sup_of_le_right (h.sub k).part_le) le_sup_left)) ?_)).trans e.symm
  refine le_trans (G.anti_right ?_) (G.self_inf ..).le
  rintro ξ ⟨x, y⟩
  obtain ⟨u, i, v, j, e⟩ := mem_sup.1 y
  rw [← h.eq_of_part x, ← e, map_add, add_comm]
  exact add_mem_sup ⟨v, j, rfl⟩ (h.bot (𝓡.one_mem' t) _ i)

theorem mass_add (k : N.Stable 𝓡 A) (l : A ≤ N.top) (𝓓) : (N.sub A).mass G 𝓓 + (N.quot A).mass G 𝓓 = N.mass G 𝓓 := by
  simp only [mass, ← Finset.sum_add_distrib, h.len_add k l]

end Over

def range (N N' : SubquotientModule₂ 𝔻 R Λ) (f : 𝔻 → N.V →ₗ[Λ] N'.V) (t : 𝔻) : Submodule Λ N'.V := (N.top t).map (f t) ⊔ N'.bot t

namespace IsHom
variable (h : N.IsHom N' 𝓡 f)
include h

theorem mono (l : 𝓡' ≤ 𝓡) : N.IsHom N' 𝓡' f := ⟨h.src.mono l, h.tgt.mono l, h.top, h.bot, fun m => h.comm (l _ m)⟩

theorem act_mem (m : s ∈ 𝓡.sec (b - a)) {η} (y : η ∈ N.range N' f a) : N'.act a b s η ∈ ((N.top a).map (N.act a b s)).map (f b) ⊔ N'.bot b := by
  obtain ⟨_, ⟨ξ, x, rfl⟩, β, z, rfl⟩ := mem_sup.1 y
  exact mem_sup.2 ⟨_, ⟨_, ⟨ξ, x, rfl⟩, rfl⟩, _, sub_mem (h.tgt.bot m _ z) (h.comm m x), by rw [map_add]; abel⟩

theorem stable : N'.Stable 𝓡 (N.range N' f) := fun _ _ _ m _ y => mem_sup_of_le (h.act_mem m y) (map_mono (map_le_iff_le_comap.2 (h.src.top m))) le_rfl

theorem comap {A} (k : N'.Stable 𝓡 A) (l : N'.bot ≤ A) : N.Stable 𝓡 fun t => N.top t ⊓ (A t).comap (f t) := fun _ _ _ m _ x =>
  ⟨h.src.top m _ x.1, by simpa using add_mem (l _ (h.comm m x.1)) (k m _ x.2)⟩

theorem pull (k : 𝓢.Maps 𝓡 p Φ) : (N.pull p Φ).IsHom (N'.pull p Φ) 𝓢 (f <| p ·) := ⟨h.src.pull k, h.tgt.pull k, h.top, h.bot, fun m => h.comm (k.mem m)⟩

theorem onto_pull (k : 𝓢.Maps 𝓡 p Φ) (o : N.Onto N' f) : (N.pull p Φ).Onto (N'.pull p Φ) (f <| p ·) := by
  rintro t _ ⟨η, y, rfl⟩
  have m := k.mem (𝓢.one_mem' t)
  exact h.tgt.act_one m η ▸ h.stable m _ (o _ ⟨η, y, rfl⟩)

theorem into_pull (k : 𝓢.Maps 𝓡 p Φ) (i : N.Into N' f) : (N.pull p Φ).Into (N'.pull p Φ) (f <| p ·) := by
  rintro t _ ⟨ξ, x, rfl⟩; exact i _ _ (h.src.mem_part (k.mem (𝓢.one_mem' t)) x)

theorem ideal_le (k : 𝔞 ⊆ 𝓡.all) : N.ideal 𝔞 N.top t ≤ (N'.bot t ⊔ N'.ideal 𝔞 N'.top t).comap (f t) := ideal_le_iff.2 fun p i ξ x => by
  have m := Graded.mem_sub (k i) t
  obtain ⟨u, y, v, z, e⟩ := mem_sup.1 (h.top x)
  exact mem_sup.2 ⟨_, add_mem (h.comm m x) (h.tgt.bot m _ z), _, mem_ideal i rfl y, by rw [← e, map_add]; abel⟩

theorem le_ideal (k : 𝔞 ⊆ 𝓡.all) (o : N.Onto N' f) : N'.ideal 𝔞 N'.top t ≤ (N.ideal 𝔞 N.top t).map (f t) ⊔ N'.bot t := ideal_le_iff.2 fun _ i η y =>
  have m := Graded.mem_sub (k i) t
  h.tgt.act_one m η ▸ mem_sup_of_le (h.act_mem m (o _ ⟨η, y, rfl⟩)) (map_mono (map_le_iff_le_comap.2 fun _ => mem_ideal i rfl)) le_rfl

theorem cut (i : 𝓡.IsIdeal 𝔞) : (N.cut 𝔞).IsHom (N'.cut 𝔞) 𝓡 f := by
  refine ⟨h.src.cut i, h.tgt.cut i, fun x => mem_sup_of_le (h.top x) le_rfl le_sup_left, fun {t _} x w => ?_, fun m x => mem_sup_left (h.comm m x)⟩
  obtain ⟨u, y, v, z, rfl⟩ := mem_sup.1 w
  rw [map_add]
  exact add_mem (mem_sup_left (h.bot (((N.top t).add_mem_iff_left (h.src.part_le (h.src.ideal_le i.subset z))).1 x) y)) (h.ideal_le i.subset z)

theorem into_cut (k : 𝔞 ⊆ 𝓡.all) (o : N.Onto N' f) (i : N.Into N' f) : (N.cut 𝔞).Into (N'.cut 𝔞) f := fun t ξ x y => by
  obtain ⟨_, ⟨η, z, rfl⟩, β, w, e⟩ := mem_sup.1 (sup_le le_sup_right (h.le_ideal k o) y)
  exact mem_sup.2 ⟨_, i t _ (sub_mem x (h.src.ideal_le k z)) (by rwa [map_sub, ← e, add_sub_cancel_left]), η, z, sub_add_cancel ..⟩

end IsHom

theorem Onto.cut (o : N.Onto N' f) : (N.cut 𝔞).Onto (N'.cut 𝔞) f := fun t => (o t).trans (sup_le_sup_left le_sup_left _)

end SubquotientModule₂

variable {R : Type} [Sections R] {𝓡 𝓡' : Graded ℚ R} {F F' : Set (ℚ × R)} {N : SubquotientModule₂ ℚ R Λ} {G : Gauge Λ} {Y : Space R} {𝒢 𝒢' : Finset ℚ} {m m' : ℝ≥0}

theorem subset_generatedRing : F ⊆ (generatedRing F).all := Set.subset_union_left.trans Graded.subset_closure

theorem const_mem_generatedRing {c} (h : c ∈ consts R) : c ∈ (generatedRing F).sec 0 := Graded.subset_closure (a := (0, c)) (.inr ⟨rfl, h⟩)

@[gcongr] theorem generatedRing_mono (h : F ⊆ F') : generatedRing F ≤ generatedRing F' := Graded.closure_mono (Set.union_subset_union_left _ h)

theorem le_generatedRing (h : 𝓡.all ⊆ F) : 𝓡 ≤ generatedRing F := Graded.le_iff.2 (h.trans subset_generatedRing)

theorem generatedRing_le (h : F ⊆ 𝓡.all) (k : ∀ c ∈ consts R, c ∈ 𝓡.sec 0) : generatedRing F ≤ 𝓡 :=
  Graded.closure_le.2 (Set.union_subset h (Set.prod_subset_iff.2 fun _ e => e ▸ k))

theorem generatedRing_le_sections (h : F ⊆ (sections R).all) : generatedRing F ≤ sections R := generatedRing_le h fun _ m => by simpa [sections] using Sections.const_mem m

namespace SubquotientModule₂.Thick
variable (h : N.Thick 𝓡 G Y 𝒢 m)
include h

theorem mono (l : 𝓡' ≤ 𝓡) : N.Thick 𝓡' G Y 𝒢 m := ⟨h.toOver.mono l, fun _ _ _ _ t k => h.le t fun p i ω => l _ (k p i ω)⟩

theorem weaken (k : 𝒢 ⊆ 𝒢') (l : m ≤ m') : N.Thick 𝓡 G Y 𝒢' m' := ⟨h.1, fun _ _ _ _ t i => (h.le t i).trans (by gcongr)⟩

theorem quot {A} (k : N.Stable 𝓡 A) : (N.quot A).Thick 𝓡 G Y 𝒢 m :=
  ⟨h.toOver.quot k, fun _ _ _ _ t i => (G.anti_right (sup_le_sup_left (pi_mono fun _ _ => le_sup_left) _)).trans (h.le t i)⟩

end SubquotientModule₂.Thick
end FormsAsCovers.Blur.ModuleRanks
