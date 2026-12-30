import Gln.GaussianModel.SteinbergForms.Cycles.Paths

noncomputable section
namespace SteinbergForms.Cycle
open GaussianFoundations GaussianFoundations.Galois Lin.Sub Maass
open Lin.Map (mem_image mem_preimage image_le_iff)
variable {Ω : Lin} [Tensor Ω] [Complete Ω] {G : DimGroup} {P ι n n' n'' : Type} [MulAction G P] [Fintype ι] [Finite n] [Finite n'] [Finite n'']
  {S : Variety Ω G P} {F : S.Ground} {U : Set Site} {T : Stop Ω G P ι} {l : List (Stop Ω G P ι)}
set_option linter.unusedSectionVars false

theorem apply_mem {f : Ω.Map n n'} {X Y} (h : f.image X ≤ Y) {x} (m : x ∈ X) : f x ∈ Y := h (mem_image.2 ⟨x, m, rfl⟩)

theorem prod_inf_pow (X : Ω.Sub n) (Y : Ω.Sub n') (Q : Ω.Sub Unit) : X.prod Y ⊓ Q.pow _ = (X ⊓ Q.pow _).prod (Y ⊓ Q.pow _) := by ext; simp; tauto

theorem prod_sup_prod' (X X' : Ω.Sub n) (Y Y' : Ω.Sub n') : X.prod Y ⊔ X'.prod Y' = (X ⊔ X').prod (Y ⊔ Y') := by
  refine le_antisymm (sup_le (prod_le_prod.2 (by simp)) (prod_le_prod.2 (by simp))) fun x m => ?_
  obtain ⟨a, h, a', h', e⟩ := mem_sup.1 (mem_prod.1 m).1
  obtain ⟨b, k, b', k', f⟩ := mem_sup.1 (mem_prod.1 m).2
  exact mem_sup.2 ⟨Sum.elim a b, mem_prod.2 ⟨h, k⟩, Sum.elim a' b', mem_prod.2 ⟨h', k'⟩, funext (Sum.forall.2 ⟨congrFun e, congrFun f⟩)⟩

theorem mem_sup_image {f : Ω.Map n n'} {X R y} : y ∈ R ⊔ f.image X ↔ ∃ x ∈ X, y - f x ∈ R := mem_sup.trans
  ⟨fun ⟨_, r, _, m, e⟩ => (mem_image.1 m).imp fun _ h => ⟨h.1, by simpa [← e, h.2]⟩, fun ⟨x, m, r⟩ => ⟨_, r, _, mem_image.2 ⟨x, m, rfl⟩, by simp⟩⟩

theorem quotRank_le_add_of_exact {Z B : Ω.Sub n} {Z' B' : Ω.Sub n'} {Z'' B'' : Ω.Sub n''} (u : Ω.Map n' n) (v : Ω.Map n n'') (b : ∀ x ∈ B', u x ∈ B)
    (z : ∀ x ∈ Z, v x ∈ Z'') (h : ∀ x ∈ Z, v x ∈ B'' → ∃ y ∈ Z', x - u y ∈ B) : exc Z B ≤ exc Z' B' + exc Z'' B'' := by
  rw [add_comm]
  refine (excess_triangle₄ _ (Z ⊓ v.preimage B'') _).trans (add_le_add ?_ ?_)
  · grw [excess_inf_le₂, excess_self₃, zero_add, ← v.excess_preimage_le₄]; exact excess_mono₃ (fun x m => mem_preimage.2 (z x m)) le_rfl
  · grw [show Z ⊓ v.preimage B'' ≤ B ⊔ u.image Z' from fun x m => mem_sup_image.2 (h x m.1 (mem_preimage.1 m.2)), excess_sup_le₂, excess_self₃, zero_add,
      ← u.excess_image_le₄]
    exact excess_mono₃ le_rfl (image_le_iff.2 fun x m => mem_preimage.2 (b x m))

namespace Complex
variable {Y : Complex Ω G P ι n} {A : Complex Ω G P ι n'} {B : Complex Ω G P ι n''} {f : ℕ → Ω.Map n' n} {g : ℕ → Ω.Map n'' n'} {a : ℕ}

theorem mem_bounds {y} : y ∈ Y.bounds a ↔ ∃ x ∈ Y.top (a + 1), y - Y.d a x ∈ Y.rel a := mem_sup_image
theorem mem_cycles {y} : y ∈ Y.cycles (a + 1) ↔ y ∈ Y.top (a + 1) ∧ Y.d a y ∈ Y.rel a := by simp [cycles]
theorem cycles_le : ∀ a, Y.cycles a ≤ Y.top a | 0 => le_rfl | _ + 1 => inf_le_left

theorem cone_top (e : A.toStop = Y.toStop) : (Y.cone A f).top a = (Y.top a).prod (A.top (a - 1)) := by simp only [top, cone, prod_inf_pow, e]
theorem cone_rel : (Y.cone A f).rel a = (Y.rel a).prod (A.rel (a - 1)) := rfl
@[simp] theorem cone_d (y x) : (Y.cone A f).d a (Sum.elim y x) = Sum.elim (Y.d a y + f a x) (-A.d (a - 1) x) := by simp [cone]
@[simp] theorem _root_.SteinbergForms.Cycle.elim_mem {X : Ω.Sub n} {Z : Ω.Sub n'} {x z} : Sum.elim x z ∈ X.prod Z ↔ x ∈ X ∧ z ∈ Z := mem_prod
theorem _root_.SteinbergForms.Cycle.exists_elim (x : n ⊕ n' → Ω.M) : ∃ y z, x = Sum.elim y z := ⟨_, _, (Sum.elim_comp_inl_inr x).symm⟩

theorem cone_hang (e : A.toStop = Y.toStop) : (Y.cone A f).hang T = (Y.hang T).cone (A.hang T) f := by
  refine Complex.ext rfl rfl (funext fun a => cone_top e) (funext fun a => ?_) rfl
  simp only [hang_rel, cone_top e, cone_rel, prod_inf_pow, prod_sup_prod', e]; rfl

theorem cone_along (e : A.toStop = Y.toStop) : (Y.cone A f).along l = (Y.along l).cone (A.along l) f := by
  induction l generalizing Y A with
  | nil => rfl
  | cons T l i => rw [along_cons, cone_hang e, i (Y := Y.hang T) (A := A.hang T) rfl]; rfl

theorem mem_cone_cycles (e : A.toStop = Y.toStop) {y x} : Sum.elim y x ∈ (Y.cone A f).cycles (a + 2) ↔
    y ∈ Y.top (a + 2) ∧ x ∈ A.cycles (a + 1) ∧ Y.d (a + 1) y + f (a + 1) x ∈ Y.rel (a + 1) := by
  simp only [mem_cycles, cone_top e, cone_d, cone_rel, elim_mem, neg_mem_iff]; simp; tauto

theorem mem_cone_bounds (e : A.toStop = Y.toStop) {y x} : Sum.elim y x ∈ (Y.cone A f).bounds (a + 1) ↔
    ∃ z ∈ A.top (a + 1), y - f (a + 1) z ∈ Y.bounds (a + 1) ∧ x + A.d a z ∈ A.rel a := by
  simp only [mem_bounds]; constructor
  · rintro ⟨w, m, r⟩
    obtain ⟨u, z, rfl⟩ := exists_elim w
    simp only [cone_top e, cone_d, cone_rel, ← Sum.elim_sub_sub, elim_mem] at m r
    exact ⟨z, m.2, ⟨u, m.1, by convert r.1 using 1; abel⟩, by simpa using r.2⟩
  · rintro ⟨z, m, ⟨u, k, r⟩, s⟩
    refine ⟨Sum.elim u z, ?_⟩
    simp only [cone_top e, cone_d, cone_rel, ← Sum.elim_sub_sub, elim_mem]
    exact ⟨⟨k, m⟩, by convert r using 1; abel, by simpa⟩

theorem IsMap.cone (h : Y.IsMap A f F U) (y : Y.Valid F U) (z : A.Valid F U) (b : A.source 0 = ⊥) : (Y.cone A f).Valid F U := by
  refine ⟨fun a => ?_, fun a => Class.HasMap.pair (.copair (y.const a) (h.const a)) (.copair .zero (.neg (z.const _))),
    fun a => Class.HasMap.pair (.copair (y.on_d a) (h.on_f a)) (.copair .zero (.neg (show On (U \ Y.sites) _ from h.stop ▸ z.on_d _))), fun a => ?_, fun a => ?_, fun a => ?_⟩
  · have p := y.term a; have q := z.term (a - 1)
    exact ⟨p.mem, p.fits, ⟨F.const.prod p.const.1 q.const.1, F.const.prod p.const.2 q.const.2⟩, p.sites,
      Class.prod _ p.on_source (by have := q.on_source; simp only [term, h.stop] at this; exact this), Class.prod _ p.on_rel q.on_rel,
      (prod_le_prod.2 ⟨p.rel_le, q.rel_le⟩).trans (cone_top (f := f) h.stop).ge⟩
  all_goals simp only [image_le_iff]; intro w m; obtain ⟨u, x, rfl⟩ := exists_elim w; simp only [mem_preimage, cone_d]; refine elim_mem.2 ?_
  · have m := elim_mem.1 m
    refine ⟨add_mem (apply_mem (y.source a) m.1) (apply_mem (h.source a) m.2), neg_mem ?_⟩
    obtain _ | a := a
    exacts [by simp [show x = 0 by simpa [b] using m.2], apply_mem (z.source a) m.2]
  · have m := elim_mem.1 m
    refine ⟨add_mem (apply_mem (y.rel a) m.1) (apply_mem (h.rel a) m.2), neg_mem ?_⟩
    obtain _ | a := a
    exacts [by simp [mem_bot.1 (b.le ((z.term 0).rel_le m.2).1)], apply_mem (z.rel a) m.2]
  · rw [cone_top h.stop, elim_mem] at m
    refine ⟨?_, ?_⟩
    · convert add_mem (apply_mem (y.square a) (apply_mem le_rfl m.1)) (h.comm a x m.2) using 1; simp; abel
    obtain _ | a := a
    exacts [by simp [mem_bot.1 (b.le (apply_mem (z.top 0) m.2).1)], by simpa using apply_mem (z.square a) (apply_mem le_rfl m.2)]

theorem IsMap.comp (h : Y.IsMap A f F U) (k : A.IsMap B g F U) : Y.IsMap B (fun a => (f a).comp (g a)) F U :=
  ⟨k.stop.trans h.stop, fun a => Class.HasMap.comp (h.const a) (k.const a), fun a => Class.HasMap.comp (h.on_f a) (show On (U \ Y.sites) _ from h.stop ▸ k.on_f a),
    fun a => by grw [Lin.Map.image_comp, k.source, h.source], fun a => by grw [Lin.Map.image_comp, k.rel, h.rel],
    fun a x m => by simpa using add_mem (h.comm a _ (apply_mem (k.top _) m)) (apply_mem (h.rel a) (k.comm a x m))⟩

theorem homology_cone_le (e : A.toStop = Y.toStop) : (Y.cone A f).homology (a + 2) ≤ Y.homology (a + 2) + rk (A.top (a + 1)) := by
  rw [← excess_bot₂]
  refine quotRank_le_add_of_exact (.pair 1 0) (.ofMat .snd) (fun y m => (mem_cone_bounds (a := a + 1) (y := y) (x := 0) e).2 ⟨0, by simpa⟩ |> (by simpa using ·)) ?_ ?_
  all_goals intro w m; obtain ⟨y, x, rfl⟩ := exists_elim w; rw [mem_cone_cycles e] at m
  · simpa using cycles_le _ m.2.1
  · intro z
    obtain rfl : x = 0 := by simpa using z
    exact ⟨y, mem_cycles.2 ⟨m.1, by simpa using m.2.2⟩, by simp⟩

theorem homology_cone_comp (h : Y.IsMap A f F U) (k : A.IsMap B g F U) :
    (Y.cone B fun a => (f a).comp (g a)).homology (a + 3) ≤ (A.cone B g).homology (a + 3) + (Y.cone A f).homology (a + 3) := by
  have e := (h.comp k).stop
  have bounds {a x} (m : x ∈ A.bounds a) : f a x ∈ Y.bounds a := have ⟨z, t, r⟩ := mem_bounds.1 m
    mem_bounds.2 ⟨_, apply_mem (h.top _) t, by simpa using sub_mem (apply_mem (h.rel a) r) (h.comm a z t)⟩
  refine quotRank_le_add_of_exact ((f (a + 3)).prod 1) (.prod 1 (g (a + 2))) ?_ ?_ ?_ <;> intro w m <;> obtain ⟨y, x, rfl⟩ := exists_elim w <;>
    simp only [Lin.Map.prod_apply, Sum.elim_inl, Sum.elim_inr, Lin.Map.one_apply]
  · obtain ⟨z, t, r, s⟩ := (mem_cone_bounds k.stop).1 m
    exact (mem_cone_bounds e).2 ⟨z, t, by simpa using bounds r, s⟩
  all_goals obtain ⟨t, c, r⟩ := (mem_cone_cycles e).1 m; have c' := mem_cycles.1 c
  · exact (mem_cone_cycles h.stop).2 ⟨t, mem_cycles.2 ⟨apply_mem (k.top _) c'.1, by simpa using add_mem (k.comm _ x c'.1) (apply_mem (k.rel _) c'.2)⟩, r⟩
  · intro b
    obtain ⟨z, t, r, s⟩ := (mem_cone_bounds h.stop).1 b
    refine ⟨Sum.elim z x, (mem_cone_cycles k.stop).2 ⟨t, c, by rwa [add_comm (g _ _)] at s⟩, ?_⟩
    simp only [Sum.elim_inl, Sum.elim_inr, ← Sum.elim_sub_sub]
    exact (mem_cone_bounds e).2 ⟨0, by simpa⟩

end Complex
end SteinbergForms.Cycle
