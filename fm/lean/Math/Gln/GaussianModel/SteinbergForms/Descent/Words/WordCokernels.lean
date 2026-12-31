import Gln.GaussianModel.SteinbergForms.Descent.Words.Presentations
import Gln.GaussianModel.SteinbergForms.Descent.Words.WordGap

noncomputable section

namespace SteinbergForms.ModuleWords
open GaussianFoundations GaussianFoundations.Galois Lin.Sub Maass Descent
open Lin.Map (mem_image mem_preimage image_le_iff)
variable {Ω : Lin} [Tensor Ω] {I J n m : Type} [Fintype I] [DecidableEq I] [Fintype J] [Preorder J] [Finite n] [Finite m]
set_option linter.unusedSectionVars false

theorem image_inf_pow {f : Ω.Map n m} {X} {Q : Ω.Sub Unit} (i : Indep f.graph Q) (j : Indep X Q) : f.image (X ⊓ Q.pow n) = f.image X ⊓ Q.pow m := by
  have l {x} (h : x ∈ Q.pow n) : f x ∈ Q.pow m := by
    obtain ⟨v, ⟨a, b⟩, rfl⟩ := (map_inf_pow i .fst).ge ⟨f.graph_total.ge (mem_top (x := x)), h⟩
    exact (Mat.pull_app Sum.inl v ▸ Lin.Map.mem_graph.1 a) ▸ mem_pow.2 fun _ => mem_pow.1 b _
  refine le_antisymm (le_inf (f.image_mono inf_le_left) (image_le_iff.2 fun _ h => mem_preimage.2 (l h.2))) fun y ⟨a, b⟩ => ?_
  obtain ⟨x, p, rfl⟩ := mem_image.1 a
  obtain ⟨v, ⟨⟨a, b⟩, c⟩, e⟩ := (map_inf_pow (X := f.graph ⊓ X.comap .fst) (by sites) .snd).ge
    ⟨Lin.Sub.mem_map.2 ⟨Sum.elim x (f x), ⟨Lin.Map.mem_graph.2 rfl, by simpa⟩, by simp⟩, b⟩
  exact mem_image.2 ⟨_, ⟨b, app_mem_pow _ c⟩, by simpa [← e] using Lin.Map.mem_graph.1 a⟩

theorem image_inf {f : Ω.Map Unit Unit} {X Q : Ω.Sub Unit} (i : Indep f.graph Q) (j : Indep X Q) : f.image (X ⊓ Q) = f.image X ⊓ Q := by
  simpa only [pow_unit] using image_inf_pow i j

theorem image_le {f : Ω.Map Unit Unit} {Q : Ω.Sub Unit} (i : Indep f.graph Q) : f.image Q ≤ Q := by
  simpa using (image_inf (X := ⊤) i (by simp)).trans_le inf_le_right

theorem image_inf_le {f : Ω.Map n m} {X Y X' Y'} (a : f.image X ≤ X') (b : f.image Y ≤ Y') : f.image (X ⊓ Y) ≤ X' ⊓ Y' :=
  le_inf ((f.image_mono inf_le_left).trans a) ((f.image_mono inf_le_right).trans b)

theorem Acts.mul {q} {U V : Mod Ω I} (h : Acts q U) (k : Acts q V) : Acts q (U * V : Mod Ω I) :=
  ⟨⟨(U * V).top_anti, fun n => image_inf_le (h.top.image n) (k.top.image n)⟩, (U * V).rel_anti, fun n => (Lin.Map.image_sup ..).trans_le
    (sup_le_sup (image_inf_le (h.rel.image n) (k.top.image n)) (image_inf_le (h.top.image n) (k.rel.image n)))⟩

variable (Φ : Ω.Sub (Word I ⊕ Unit)) (q : I → Ω.Map Unit Unit) (s t : Set (List I)) (U : Mod Ω I) (F : Set (List I))

open Classical in
def wordRelations : Ω.Sub (Word I) := src U (F ∩ t) ⊓ nullSubspace U .univ ⊔ ((diff q).image (src U (F ∩ s))).map (keep (·.1 ∈ t))

def packed : Pair Ω := (pack Φ (src U (F ∩ t)), pack Φ (wordRelations q s t U F))

variable {Φ q s t U F} {K : Class Ω} {V : Mod Ω I}

theorem exists_diff (h : ∀ w ∈ F, ∀ a ∈ w, K.HasMap (q a)) : ∃ f : Ω.Map (Word I) (Word I), K.HasMap f ∧
    ∀ U : Mod Ω I, (diff q).image (src U (F ∩ s)) = f.image (src U (F ∩ s)) := by
  classical
  refine ⟨diff fun a => if K.HasMap (q a) then q a else 0, hasMap_diff fun a => by split; exacts [‹_›, .zero], fun U => ?_⟩
  ext y; simp only [mem_image]
  refine exists_congr fun x => and_congr_right fun m => Eq.congr_left (funext fun w => ?_)
  rw [← fill_val (diff q x), ← fill_val (diff _ x), fill_diff, fill_diff]
  refine congrArg _ (Finset.sum_congr rfl fun a _ => ?_)
  split; exacts [rfl, by simp [(mem_src.1 m).2 (a :: w) fun f => ‹¬_› (h _ f.1 a List.mem_cons_self)]]

theorem relations_mem₂ (h : ∀ w ∈ F, (U w.toFinset).In K ∧ ∀ a ∈ w, K.HasMap (q a)) :
    (∀ t, K (src U (F ∩ t))) ∧ K (src U (F ∩ t) ⊓ nullSubspace U .univ) ∧ K (wordRelations q s t U F) := by
  have a (t) : K (src U (F ∩ t)) := total_mem _ fun w => by split; exacts [(h w ‹_ ∧ _›.1).1.top, K.bot]
  have b : K (src U (F ∩ t) ⊓ nullSubspace U .univ) := by
    rw [src, nullSubspace, total_inf]; refine total_mem _ fun w => ?_
    by_cases m : w ∈ F ∩ t
    · rw [if_pos m, if_pos (Set.mem_univ _)]; exact K.inf (h w m.1).1.top (h w m.1).1.rel
    · rw [if_neg m, bot_inf_eq]; exact K.bot
  obtain ⟨f, k, e⟩ := exists_diff (s := s) (h · · |>.2)
  exact ⟨a, b, K.sup b (K.map (e U ▸ k.image (a s)))⟩

theorem packed_mem (p : K Φ) (h : ∀ w ∈ F, (U w.toFinset).In K ∧ ∀ a ∈ w, K.HasMap (q a)) : (packed Φ q s t U F).In K :=
  have k := relations_mem₂ (s := s) (t := t) h; ⟨K.pack p (k.1 t), K.pack p k.2.2⟩

theorem Acts.ties_le_src (h : Acts q U) {G} (l : ∀ u ∈ F, ∀ w, w.Sublist u → w ∈ G) : wordRelations q s t U F ≤ ModuleWords.src U (G ∩ t) :=
  sup_le (inf_le_left.trans (src_mono fun w => And.imp_left (l w · w (.refl _)))) <| map_le_iff.2 fun x m => by
    have := mem_total'.1 (h.src (F := F ∩ s) (fun u m w r _ => l u m.1 w r) m)
    exact Lin.Sub.mem_comap.2 (mem_total'.2 fun w => by have := this w; by_cases w.1 ∈ t <;> by_cases w.1 ∈ G <;> simp_all)

theorem src_eq_sup (U : Mod Ω I) (F t : Set (List I)) [DecidablePred (· ∈ F)] :
    src U (F ∩ t) = ({w | w.1 ∈ F} : Finset (Word I)).sup fun w => src U ({w.1} ∩ t) := by
  refine le_antisymm (fun x m => ?_) (Finset.sup_le fun w m => src_mono (Set.inter_subset_inter_left _ (by simpa using m)))
  rw [← Finset.univ_sum_single x]; refine sum_mem fun w _ => ?_
  have := mem_total'.1 m w
  by_cases a : w.1 ∈ F
  · refine Finset.le_sup (α := Ω.Sub (Word I)) (b := w) (by simpa) (mem_total'.2 fun v => ?_)
    obtain rfl | n := eq_or_ne v w; exacts [by convert this using 3; simp [a]; simp, by simp [n]]
  · simp [show x w = 0 by simpa [a] using this]

variable (p : IsPacking Φ) (u : ∀ t, (U t).In (Apart Φ)) (k : ∀ a, (Apart Φ).HasMap (q a))
include p u k

theorem packed_eq_sup : packed Φ q s t U .univ = Finset.univ.sup fun w : Word I => packed Φ q s t U {w.1} := by
  have i (F) := relations_mem₂ (s := s) (t := t) (F := F) fun w _ => ⟨u _, fun a _ => k a⟩
  have e {X : Word I → Ω.Sub (Word I)} (i : ∀ w, Indep (X w) Φ) (S : Finset _) : pack Φ (S.sup X) = S.sup fun w => pack Φ (X w) := by
    induction S using Finset.induction_on with
    | empty => exact p.packs.pack_bot
    | insert a S _ h => rw [Finset.sup_insert, p.packs.pack_sup (i a).base (Indep.base ((Apart Φ).finsetSup fun _ _ => i _)), h, Finset.sup_insert]
  let U' : Mod Ω I := ⟨fun t => ⟨(U t).rel, ⊥, bot_le⟩, U.rel_anti, antitone_const⟩
  have r (F) : src U F ⊓ nullSubspace U .univ = src U' F := by
    rw [src, nullSubspace, total_inf]; refine congrArg _ (funext fun w => ?_); by_cases w ∈ F <;> simp [*, U', Obj.le]
  have z (U : Mod Ω I) (t) := src_eq_sup U .univ t
  simp only [Set.mem_univ, Finset.filter_true] at z
  simp only [Pair.sup_eq, packed]; rw [← e fun _ => (i _).1 t, ← e fun _ => (i _).2.2, z]; congr 2
  simp only [wordRelations, r]; rw [z, z, Finset.apply_sup_eq_sup_comp _ (diff q).image_sup (diff q).image_bot, Finset.apply_sup_eq_sup_comp _ (Lin.Sub.map_sup _) (Lin.Sub.map_bot _)]
  exact Finset.sup_sup.symm

theorem dim_packed (h : Acts q U) : (packed Φ q s t U .univ).dim = (size U t - rank q U s t) / Nat.card (Word I) := by
  classical
  have i := relations_mem₂ (s := s) (t := t) (F := .univ) fun w _ => ⟨u _, fun a _ => k a⟩
  have l := le_sup_right.trans (h.ties_le_src (s := s) (t := t) (F := .univ) (G := .univ) (by simp))
  rw [Pair.dim, packed, p.excess_pack_eq_div_card (i.1 t) i.2.2, wordRelations, eq_sub_of_add_eq (exc_eq_exc_sup_add l _).symm, excess_map_eq₃, Set.univ_inter, Set.univ_inter]
  rw [Set.univ_inter, Set.univ_inter] at l
  congr 2 <;> refine excess_congr₃ (Lin.Sub.ext fun x => and_congr_right fun m => ?_)
  · exact ⟨fun a => nullSubspace_anti (Set.subset_univ _) a.2, fun a => ⟨m, mem_nullSubspace.2 fun w _ => by
      by_cases c : w ∈ t; exacts [mem_nullSubspace.1 a w c, (mem_src.1 m).2 w c ▸ zero_mem _]⟩⟩
  refine (and_iff_right (map_le_iff.1 l m)).trans (mem_total'.trans (.trans (forall_congr' fun w => ?_) mem_total'.symm))
  by_cases c : w.1 ∈ t <;> simp [c]

theorem packed_mul {R : Obj Ω} (e : ∀ w ∈ F, V w.toFinset = U w.toFinset * R) (r : R.In (Apart Φ))
    (i : ∀ w ∈ F, (U w.toFinset).In (Apart R.top) ∧ ∀ a ∈ w, (Apart R.top).HasMap (q a)) : packed Φ q s t V F = (packed Φ q s t U F).mul R.pair := by
  have j := relations_mem₂ (s := s) (t := t) (F := F) fun w _ => ⟨u _, fun a _ => k a⟩
  have ⟨x, y, _⟩ := relations_mem₂ (s := s) (t := t) i
  obtain ⟨f, z, d⟩ := exists_diff (s := s) (i · · |>.2)
  have a (t) : src V (F ∩ t) = src U (F ∩ t) ⊓ R.top.pow _ := by
    rw [src, src, ← total_const, total_inf]; refine congrArg _ (funext fun w => ?_); split; exacts [by rw [e w ‹_ ∧ _›.1]; rfl, by simp]
  have b : src V (F ∩ t) ⊓ nullSubspace V .univ = src U (F ∩ t) ⊓ nullSubspace U .univ ⊓ R.top.pow _ ⊔ src U (F ∩ t) ⊓ R.rel.pow _ := by
    simp only [src, nullSubspace, ← total_const, total_inf, total_sup, Set.mem_univ, ite_true]; refine congrArg _ (funext fun w => ?_); split
    exacts [by rw [inf_eq_right.2 (Obj.le _), inf_eq_right.2 (Obj.le _), e w ‹_ ∧ _›.1]; rfl, by simp]
  simp only [packed, Pair.mul, Obj.pair]
  rw [← pow_unit R.top, ← pow_unit R.rel, ← p.packs.pack_inf_pow (Indep.symm r.top), ← p.packs.pack_inf_pow (Indep.symm r.top),
    ← p.packs.pack_inf_pow (Indep.symm r.rel), ← p.packs.pack_sup (Indep.base ((Apart Φ).inf j.2.2 (Class.pow _ r.top)))
      (Indep.base ((Apart Φ).inf (j.1 t) (Class.pow _ r.rel))), wordRelations, wordRelations, d, d, b, a, a, image_inf_pow z (x s), map_inf_pow (z.image (x s)),
    sup_inf_pow y ((Apart _).map (z.image (x s))), sup_right_comm]

theorem isPres_packed {c : Finset I → J} {A : J → Set Site} (h : Acts q U) (anti : Antitone c) (m : K Φ ∧ (∀ t, (U t).In K) ∧ ∀ a, K.HasMap (q a))
    (o : ∀ t, On (A (c t))ᶜ Φ ∧ (U t).In (On (A (c t))ᶜ) ∧ ∀ a ∈ t, On (A (c t))ᶜ (q a).graph) :
    IsPres (fun w : Word I => packed Φ q s t U {w.1}) (fun w => c w.1.toFinset) A K := by
  classical
  have i (F) : Indep (src U F) Φ := src_mem (C := Apart Φ) (u · |>.top)
  refine ⟨fun w => packed_mem m.1 fun _ _ => ⟨m.2.1 _, fun a _ => m.2.2 a⟩, fun w => packed_mem (o _).1 ?_, ?_, fun w => ?_⟩
  · rintro _ rfl; exact ⟨(o _).2.1, fun a m => (o _).2.2 a (by simpa)⟩
  · have e := congr($(packed_eq_sup (s := s) (t := t) p u k).1); rw [Pair.sup_eq] at e
    rw [← show _ = Finset.sup .. from e]; simp only [packed, p.rk_pack (i _), ← Finset.sum_div]; gcongr
    simp [src, total, apply_ite rk, rk_bot, ite_and, Subtype.val_inj]
  refine (pack_mono (h.ties_le_src (G := {v | c w.1.toFinset ≤ c v.toFinset}) ?_)).trans ?_
  · rintro _ rfl v r; exact anti fun _ m => List.mem_toFinset.2 (r.subset (List.mem_toFinset.1 m))
  rw [src_eq_sup]
  refine (Finset.sup_induction (p := fun X => Indep X Φ ∧ pack Φ X ≤ _) (by simp [p.packs.pack_bot]) (fun X a Y b => ⟨a.1.sup_left b.1,
    (p.packs.pack_sup a.1.base b.1.base).trans_le (sup_le a.2 b.2)⟩) fun v m => ⟨i _, ?_⟩).2
  exact Finset.le_sup_of_le (b := v) (by simpa using m) le_rfl

theorem excess_packed (h : Acts q U) (w : Word I) : letI R (w : Word I) := pack Φ (src U ({w.1} ∩ t) ⊓ nullSubspace U .univ)
    exc (packed Φ q s t U {w.1}).2 (Finset.univ.sup R) + exc (packed Φ q s t U {w.1}).1 (R w) ≤ 2 * (U w.1.toFinset).dim := by
  classical
  have i (F) := relations_mem₂ (s := s) (t := t) (F := F) fun w _ => ⟨u _, fun a _ => k a⟩
  have z : src U ∅ = ⊥ := le_bot_iff.1 fun x m => funext fun w => by simpa using mem_total'.1 m w
  have e := congr($(packed_eq_sup (s := ∅) (t := t) p u k).2)
  simp only [Pair.sup_eq, packed, wordRelations, Set.inter_empty, z, Lin.Map.image_bot, Lin.Sub.map_bot, sup_bot_eq] at e
  have b (t) : exc (src U ({w.1} ∩ t)) (src U ({w.1} ∩ t) ⊓ nullSubspace U .univ) ≤ (U w.1.toFinset).dim := by
    rw [excess_congr₃ (inf_left_idem ..), src, nullSubspace, excess_total, Finset.sum_eq_single_of_mem w (by simp) fun v _ n => by simp [Subtype.val_inj, n, exc]]
    exact excess_mono₃ (by split <;> simp) (by simp)
  have c {x : ℝ} (p : 0 ≤ x) : x / Nat.card (Word I) ≤ x := div_nat_le_self_of_nonnneg p _
  simp only [packed]; rw [← e, p.excess_pack_eq_div_card (i _).2.2 (i _).2.1, p.excess_pack_eq_div_card ((i _).1 t) (i _).2.1, two_mul]
  refine add_le_add ((c (exc_nonneg ..)).trans ?_) ((c (exc_nonneg ..)).trans (b t))
  grw [wordRelations, excess_sup_le₂, excess_eq_zero₂.2 (inf_le_inf_right _ (src_mono (Set.inter_subset_inter_left _ (Set.subset_univ _)))), zero_add, ← b s,
    ← (diff q).excess_image_le₄ (src ..), ← excess_map_le₃ (keep (·.1 ∈ t)) ((diff q).image _)]
  refine excess_mono₃ le_rfl (le_inf (le_trans (by grw [inf_le_left]; exact le_sup_right) (h.ties_le_src (s := s) (F := {w.1}) (by simp))) ?_)
  refine map_le_iff.2 (image_le_iff.2 fun x m => mem_preimage.2 (Lin.Sub.mem_comap.2 (mem_total'.2 fun v => ?_)))
  by_cases a : v.1 ∈ t
  exacts [by simpa [a] using h.rel.mem (w := v.1) fun u _ => mem_nullSubspace.1 m.2 u trivial, by simp [a]]

end SteinbergForms.ModuleWords
