import Gln.GaussianModel.SteinbergForms.Descent.Words.CubeRanks

namespace SteinbergForms.ModuleWords
open Finset
variable {h s : ℕ}

abbrev Letter (h s : ℕ) := Fin h × Fin s ⊕ Fin h

structure LetterRoles.Standard (π : LetterRoles (Letter h s)) : Prop where
  coins : π.coins = Cube.coins _ _
  l : π.l = .ofFn .inr
  rainbow {f : List (Letter h s)} : π.Rainbow f → ∃ i : Fin h → Fin s, f = .ofFn (fun b => .inl (b, i b)) ++ .ofFn .inr

theorem exists_standard_plan (p : 0 < h) (d : ℕ) : ∃ (s : ℕ) (π : LetterRoles (Letter h s)), π.Standard ∧ π.d = d := by
  let L := (d + d + 1) * h + (h + 1); let X := (Fin (L + 2) ⊕ Bool) × Fin (d + d + 1)
  obtain ⟨s, ⟨e⟩⟩ := Finite.exists_equiv_fin X
  let bow (x : X) : List (Letter h s) := .ofFn fun b => .inl (b, e x)
  let R (x) := (List.finRange (d + d + 1)).flatMap (bow ⟨x, ·⟩)
  let tag : Letter h s → Option X := Sum.elim (e.symm ·.2) fun _ => none
  have one {x k} (m : k ∈ bow x) : tag k = some x ∧ k ∈ Cube.coins _ _ := by obtain ⟨b, rfl⟩ := List.mem_ofFn.1 m; simp [tag, Cube.coins]
  have two {x k} (m : k ∈ R x) : (tag k).map Prod.fst = some x ∧ k ∈ Cube.coins _ _ := by obtain ⟨r, -, m⟩ := List.mem_flatMap.1 m; simp [one m]
  have nd (x) : (R x).Nodup := List.nodup_flatMap.2 ⟨fun _ _ => List.nodup_ofFn.2 fun _ _ => by simp, (List.nodup_finRange _).imp fun {i j} (n : i ≠ j) k
    (a : k ∈ bow (x, i)) (b : k ∈ bow (x, j)) =>
    n (Prod.mk.inj (Option.some.inj ((one a).1.symm.trans (one b).1))).2⟩
  have len (x) : (R x).length = (d + d + 1) * h := by simp [R, bow]
  have long (x) : d + d < (R x).length := len x ▸ Nat.le_mul_of_pos_right _ p
  refine ⟨s, ⟨d, L, Cube.coins _ _, univ.biUnion fun x => (R (.inl x)).toFinset, (R (.inr true)).toFinset, .inl (⟨0, p⟩, e (.inr false, 0)), .ofFn .inr,
    ⟨(R <| .inl ·), fun k => ((tag k).map Prod.fst).elim 0 (Sum.elim id 0), fun _ => nd _, fun x k m => ⟨by rw [(two m).1]; rfl, by simpa using ⟨x, m⟩⟩, fun _ => long _⟩, _,
    ?_, fun k m => (two (List.mem_toFinset.1 m)).2, List.toFinset_card_of_nodup (nd _) ▸ long _, ?_, List.nodup_ofFn.2 Sum.inr_injective, by simp [Cube.coins],
    by simp [len, L], fun x c sub l => ?_⟩, ⟨rfl, rfl, id⟩, rfl⟩
  · simp only [insert_subset_iff, biUnion_subset, mem_sdiff, List.mem_toFinset]
    refine ⟨⟨by simp [Cube.coins], fun m => by simpa [tag] using (two m).1⟩, fun x _ k m => ?_⟩
    have := two (List.mem_toFinset.1 m); exact mem_sdiff.2 ⟨this.2, fun n => by simpa using this.1.symm.trans (two (List.mem_toFinset.1 n)).1⟩
  · simp only [mem_biUnion, List.mem_toFinset]; exact fun ⟨x, _, m⟩ => by simpa [tag] using (two m).1
  obtain ⟨_, m, n⟩ := exists_mem_notMem_of_card_lt_card (s := c.image tag) (t := univ.image fun r => some ((.inl x, r) : X))
    (card_image_le.trans_lt (by rw [card_image_of_injective _ fun _ _ e => (Prod.mk.inj (Option.some.inj e)).2]; simp; omega))
  obtain ⟨r, -, rfl⟩ := mem_image.1 m
  exact ⟨bow (.inl x, r) ++ .ofFn .inr, (List.sublist_flatten_of_mem (List.mem_map_of_mem (f := fun r => bow (.inl x, r)) (List.mem_finRange r))).append_right _,
    List.forall_mem_append.2 ⟨fun k a b => n (mem_image.2 ⟨k, b, (one a).1⟩), List.forall_mem_ofFn_iff.2 fun _ m => 
      (mem_map.1 (sub m)).elim fun _ h => Sum.inl_ne_inr h.2⟩, _, rfl⟩

def tail (T : Finset (Fin h)) : List (Letter h s) := ((List.finRange h).filter (· ∉ T)).map .inr

theorem tail_injective : (tail (h := h) (s := s)).Injective := fun _ _ e => ext fun k => by simpa [tail, not_iff_not] using congr(.inr k ∈ $e)

theorem length_tail (T : Finset (Fin h)) : (tail (s := s) T).length = h - #T := by
  rw [tail, List.length_map, ← List.toFinset_card_of_nodup ((List.nodup_finRange h).filter _)]; convert T.card_compl <;> simp [Finset.ext_iff]

variable {π : LetterRoles (Letter h s)} (p : π.Standard)
include p

theorem LetterRoles.Standard.range : Set.range tail = {t | t.Sublist π.l} := by
  ext t; simp only [p.l, List.ofFn_eq_map, List.sublist_map_iff]
  refine ⟨fun ⟨T, e⟩ => ⟨_, List.filter_sublist, e.symm⟩, fun ⟨l, r, e⟩ => ⟨l.toFinsetᶜ, e ▸ congrArg (List.map Sum.inr) (.symm ?_)⟩⟩
  exact ((show l.filter (· ∉ l.toFinsetᶜ) = l by simp) ▸ r.filter _).eq_of_length_le (((List.nodup_finRange h).filter _).subperm fun _ => by simp).length_le

theorem LetterRoles.Standard.compl {T w} (m : w ∈ words π.letters (π.j :: tail T) []) : w.toFinsetᶜ = w.toFinset.toLeftᶜ.disjSum T := by
  have n (k) : .inr k ∉ π.coins := by simp [p.coins, Cube.coins]
  ext (k | k) <;> simp
  refine ⟨not_imp_comm.1 fun n => m.2 (by simp [tail, n]), fun a b => (mem_of_words m b).elim (n k <| π.letters_subset ·) fun h => n k ?_⟩
  exact (show .inr k = π.j by simpa [tail, a] using h) ▸ π.j_mem

end SteinbergForms.ModuleWords
