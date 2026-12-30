import Gln.GaussianModel.SteinbergForms.Descent.DeFinetti.Diagrams

noncomputable section

namespace SteinbergForms.Descent
open GaussianFoundations GaussianFoundations.Galois Maass Finset Twigs Equiv
open Function (update update_apply update_self update_injective update_eq_iff comp comp_def Injective not_injective_iff)
open GaussianFoundations.Laurent (Op)

variable {K N : Lin} {J R ι β : Type} [Ring R] {q : ℕ} {S T Z : Set Site}

theorem fst_prod {R' : Type} [Ring R'] (x : Fin q → R × R') : (List.ofFn x).prod.1 = (List.ofFn (x · |>.1)).prod :=
  (map_list_prod (RingHom.fst R R') _).trans (congrArg _ (List.map_ofFn ..))

theorem snd_prod {R' : Type} [Ring R'] (x : Fin q → R × R') : (List.ofFn x).prod.2 = (List.ofFn (x · |>.2)).prod :=
  (map_list_prod (RingHom.snd R R') _).trans (congrArg _ (List.map_ofFn ..))

theorem arrows_succ (f : Fin (q + 1) → J → J → R) (w' w) : arrows f w' w = f 0 (w' 0) (w 0) * arrows (f ·.succ) (Fin.tail w') (Fin.tail w) := by simp [arrows, Fin.tail]

theorem commute_arrows {f : Fin q → J → J → R} {a w' w} (c : ∀ i, Commute a (f i (w' i) (w i))) : Commute a (arrows f w' w) :=
  .list_prod_right _ _ (List.forall_mem_ofFn_iff.2 c)

theorem mul_prod_ofFn {x : Fin q → R} {a : R} (i) (c : ∀ l ≠ i, Commute a (x l)) : a * (List.ofFn x).prod = (List.ofFn (update x i (a * x i))).prod := by
  induction q with | zero => exact i.elim0 | succ q ih
  cases i using Fin.cases with
  | zero => simp [mul_assoc]
  | succ i => simp [(c 0 i.succ_ne_zero.symm).left_comm, ih i fun l n => c l.succ (by simpa), i.succ_ne_zero.symm,
      Function.update_comp_eq_of_injective' x (Fin.succ_injective _)]

theorem sum_arrows [Fintype J] {f : Fin q → J → J → R} (h : ∀ i, ∑ v, f i v v = 1) : ∑ w, arrows f w w = 1 := by
  induction q with | zero => simp [arrows] | succ q ih
  simp [← (Fin.consEquiv fun _ => J).sum_comp, Fintype.sum_prod_type, arrows_succ, Fin.consEquiv, ← mul_sum, ih (h ·.succ), h]

theorem map_value {R' : Type} [Ring R'] [Fintype J] (φ : R →+* R') (f : J → J → R) (C) : φ (value f C) = value (φ <| f · ·) (C.map φ) := by simp [value]

theorem smul_value [Sited N] [Fintype J] (g : Perm Site) (f : J → J → Op N) (C) : g • value f C = value (g • f · ·) (C.map (g • ·)) :=
  map_value (MulSemiringAction.toRingHom _ _ g) f C

theorem op_map_smul [Sited K] [Sited N] (j : SitedFieldEmbedding K N) (g : Perm Site) (c : Op K) : (g • c).map j.toHom = g • c.map j.toHom := Op.graph_inj.1 (by simp)

theorem smul_congr [Sited N] {x : Op N} (o : On S x.graph) {g h : Perm Site} (e : ∀ s ∈ S, g s = h s) : g • x = h • x := by
  rw [← inv_smul_eq_iff, ← mul_smul]; exact smul_fixed o fun s m => by simp [e s m]

theorem exists_perm_places [Countable ι] [Countable β] {H : β → Perm Site} {g : ι → Perm Site} (t : T.Countable) (s : S.Countable)
    (a : Pairwise fun i l => Disjoint (H i '' T) (H l '' T)) (b : Pairwise fun i l => Disjoint (g i '' T) (g l '' T)) (π : β ↪ ι) :
    ∃ γ : Perm Site, (∀ b, ∀ x ∈ T, γ (H b x) = g (π b) x) ∧ ∀ y ∈ S, ∀ i, ∀ x ∈ T, g i x = γ y → ∃ b, π b = i ∧ H b x = y := by
  have inj {ι : Type} {g : ι → Perm Site} (d : Pairwise fun i l => Disjoint (g i '' T) (g l '' T)) (i l) (x y : T) : g i x = g l y ↔ i = l ∧ x = y := by
    by_cases e : i = l; exacts [by simp [e, Subtype.val_inj], by simpa [e] using (d e).ne_of_mem ⟨x, x.2, rfl⟩ ⟨y, y.2, rfl⟩]
  have := t.to_subtype
  obtain ⟨γ, e⟩ := Site.exists_perm (u := fun p : β × T => H p.1 p.2) (v := fun p => g (π p.1) p.2) (by simp [-Subtype.forall, inj a, inj b])
  obtain ⟨δ, f, d⟩ := exists_perm_disjoint (S := ⋃ b, g (π b) '' T) (Set.countable_iUnion fun _ => t.image _) (s.image γ)
    ((Set.countable_iUnion fun i => t.image (g i)).mono Set.sdiff_subset) Set.disjoint_sdiff_left
  have k b x (m : x ∈ T) : (δ * γ) (H b x) = g (π b) x := (congrArg δ (e (b, ⟨x, m⟩))).trans (f _ (Set.mem_iUnion_of_mem b ⟨x, m, rfl⟩))
  refine ⟨δ * γ, k, fun y m i x n eq => ?_⟩
  obtain ⟨c, z, u, v⟩ := Set.mem_iUnion.1 (of_not_not fun c => Set.disjoint_left.1 d ⟨Set.mem_iUnion_of_mem i ⟨x, n, rfl⟩, c⟩ ⟨_, ⟨y, m, rfl⟩, eq.symm⟩)
  obtain ⟨rfl, -⟩ := (inj b _ _ ⟨z, u⟩ ⟨x, n⟩).1 v
  exact ⟨c, rfl, (δ * γ).injective ((k c x n).trans eq)⟩

variable [Preorder J] [Fintype J] [DecidableEq J]

def acts [Sited K] (U : (Fin q → J) →o Set Site) (j : Op K →+* R) (f : Fin q → J → J → R) : Subsemiring (Matrix (Fin q → J) (Fin q → J) (Op K) × R) where
  carrier := {p | p.1 ∈ adm U ∧ ∀ w u, u ≤ w → p.2 * arrows f w u = ∑ w', arrows f w' u * j (p.1 w' w)}
  one_mem' := ⟨one_mem _, by simp [Matrix.one_apply]⟩
  zero_mem' := ⟨zero_mem _, by simp⟩
  add_mem' a b := ⟨add_mem a.1 b.1, fun w u l => by simp [add_mul, mul_add, sum_add_distrib, a.2 w u l, b.2 w u l]⟩
  mul_mem' a b := ⟨mul_mem a.1 b.1, fun w u l => by
    simp only [Prod.snd_mul, Prod.fst_mul, mul_assoc, b.2 w u l, Matrix.mul_apply, map_sum, mul_sum, map_mul]
    rw [sum_comm]; congr! 1 with v; by_cases k : w ≤ v
    exacts [by simp only [← mul_assoc, a.2 v u (l.trans k), sum_mul], by simp [(b.1 v w).1 k]]⟩

theorem mul_arrows {ρ : Fin q → Rep N J} (c : Pairwise fun i l => ∀ a b u v, Commute ((ρ i).f a b) ((ρ l).f u v)) (i) {v' v w u} (k : v ≤ v') (l : u ≤ w) :
    (ρ i).f v' v * arrows (fun i => (ρ i).f) w u = if w i = v then arrows (fun i => (ρ i).f) (update w i v') u else 0 := by
  rw [arrows, mul_prod_ofFn i fun l n => c n.symm ..]; split
  · subst v; unfold arrows; congr; funext x; by_cases e : x = i <;> simp [e, Rep.mul _ (l i) k]
  · exact List.prod_eq_zero (List.mem_ofFn.2 ⟨i, by simp [Rep.orth _ _ _ (Ne.symm ‹_›)]⟩)

variable [Tensor K] {L : Layout K J}

structure Pair (L : Layout K J) (Z : Set Site) where
  g : Bool → Perm Site
  C : Matrix (J × J) (J × J) (Op K)
  S : Set Site
  G : ℕ → Perm Site
  countable : S.Countable
  subset (b) : g b '' (Z ∪ (L.rest ∪ L.shared)) ⊆ S
  apart : Pairwise fun a b => Disjoint (g a '' (Z ∪ (L.rest ∪ L.shared))) (g b '' (Z ∪ (L.rest ∪ L.shared)))
  copies : Pairwise fun i l => Disjoint (G i '' S) (G l '' S)
  on_C (w' w) : On (S \ (g false '' (Z ∪ L.U w.1) ∪ g true '' (Z ∪ L.U w.2))) (C w' w).graph

theorem Layout.U_subset (v) : L.U v ⊆ L.rest ∪ L.shared := Set.union_subset_union_right _ (Set.subset_union_of_subset_right (Set.iUnion₂_subset_iUnion ..) _)

theorem Layout.on_shared (t v' v) : On L.shared (L.C t v' v).graph := On.mono (L.on_C t v' v) (Set.union_subset_union_right _ (Set.iUnion₂_subset_iUnion ..))

theorem Layout.countable_all : (L.rest ∪ L.shared).Countable := Set.union_assoc .. ▸ L.countable

theorem Layout.countable_shared : L.shared.Countable := L.countable_all.mono Set.subset_union_right

def Pair.eval [Sited N] (φ : Pair L Z) (j : SitedFieldEmbedding K N) (f f' : J → J → Op N) : Op N :=
  value (both (φ.g false • f · ·) (φ.g true • f' · ·)) (φ.C.map (·.map j.toHom))

structure Commuting [Sited N] (L : Layout K J) (j : SitedFieldEmbedding K N) (g : Fin q → Perm Site) (ρ : Fin q → Rep N J) : Prop where
  liesOn (i) : (ρ i).LiesOn L.U
  sum (i) : ∑ v, (ρ i).f v v = 1
  comm : Pairwise fun i l => ∀ a b u v, Commute (g i • (ρ i).f a b) (g l • (ρ l).f u v)
  scalar {c : Op K} {a : Op N} {S} : On Sᶜ c.graph → On S a.graph → Commute (c.map j.toHom) a

theorem Pair.exists_formula (φ : Pair L Z) (z : Z.Countable) {g : Fin q → Perm Site}
    (d : Pairwise fun i l => Disjoint (g i '' (Z ∪ (L.rest ∪ L.shared))) (g l '' (Z ∪ (L.rest ∪ L.shared)))) {k : ℕ} (π : Fin k × Bool ↪ Fin q) :
    ∃ C ∈ adm (Ω := K) (L.piU g ∅), ∀ {N : Lin} [Sited N] {j : SitedFieldEmbedding K N} {ρ}, Commuting L j g ρ →
      ‖value (arrows fun i w' w => g i • (ρ i).f w' w) (C.map (·.map j.toHom))‖ =
        ‖(List.ofFn fun t : Fin k => φ.G t • φ.eval j (ρ (π (t, false))).f (ρ (π (t, true))).f).prod‖ := by
  classical
  obtain ⟨γ, place, off⟩ := exists_perm_places (H := fun p : Fin k × Bool => φ.G p.1 * φ.g p.2) (z.union L.countable_all)
    (Set.countable_iUnion fun t => φ.countable.image (φ.G t)) (fun a b n => by
      simp only [Perm.coe_mul, Set.image_comp]; by_cases e : a.1 = b.1
      · rw [e, Set.disjoint_image_iff (Equiv.injective _)]; exact φ.apart fun k => n (Prod.ext e k)
      · exact (φ.copies (Fin.val_injective.ne e)).mono (Set.image_mono (φ.subset _)) (Set.image_mono (φ.subset _))) d π
  let c (t : Fin k) (v' v) := γ • φ.G t • φ.C v' v
  have on t v' (v : J × J) i u (a : i = π (t, false) → u = v.1) (b : i = π (t, true) → u = v.2) : On (g i '' L.U u)ᶜ (c t v' v).graph := by
    refine On.mono (on_smul (on_smul (φ.on_C v' v) _) _) ?_
    rintro _ ⟨_, ⟨y, ⟨m, n⟩, rfl⟩, rfl⟩ ⟨x, h, eq⟩
    obtain ⟨⟨s, o⟩, rfl, e⟩ := off _ (Set.mem_iUnion_of_mem t.1 ⟨y, m, rfl⟩) i x (.inr (L.U_subset u h)) eq
    obtain rfl : s = t := Fin.ext (φ.copies.eq (Set.not_disjoint_iff.2 ⟨_, ⟨_, φ.subset o ⟨x, .inr (L.U_subset u h), rfl⟩, e⟩, y, m, rfl⟩))
    replace e := (φ.G s).injective e
    cases o; exacts [n (.inl ⟨x, .inr (a rfl ▸ h), e⟩), n (.inr ⟨x, .inr (b rfl ▸ h), e⟩)]
  let M (t : Fin k) (v' v : J × J) : Matrix (Fin q → J) (Fin q → J) (Op K) := .of fun w' w =>
    if v ≤ v' ∧ w (π (t, false)) = v.1 ∧ w (π (t, true)) = v.2 ∧ w' = update (update w (π (t, true)) v'.2) (π (t, false)) v'.1 then c t v' v else 0
  have up {w u : Fin q → J} {i v} (l : u ≤ w) (k : w i ≤ v) : u ≤ update w i v := l.trans (le_update_self_iff.2 k)
  have mem t v' v : M t v' v ∈ adm (L.piU g ∅) := fun w' w => by
    simp only [M, Matrix.of_apply]; split; swap; simp
    obtain ⟨l, a, b, rfl⟩ := ‹_ ∧ _›
    refine ⟨fun n => (n (up (up le_rfl (b.trans_le l.2)) (by simpa [a] using l.1))).elim, ?_⟩
    simpa [Layout.piU] using inf_induction (s := univ) (p := (On · (c t v' v).graph)) (by simp) (fun _ a _ b => On.inter a b) fun i _ => on t v' v i (w i) (· ▸ a) (· ▸ b)
  refine ⟨(List.ofFn fun t => ∑ v', ∑ v, M t v' v).prod, list_prod_mem (List.forall_mem_ofFn_iff.2 fun t => sum_mem fun _ _ => sum_mem fun _ _ => mem t _ _),
    fun {N} _ j ρ h => ?_⟩
  let σ i := (ρ i).map (MulSemiringAction.toRingHom _ _ (g i))
  let ε := Op.mapHom j.toHom
  have comm : Pairwise fun i l => ∀ a b u v, Commute ((σ i).f a b) ((σ l).f u v) := h.comm
  have sc {c i a b} (o : On (g i '' L.U a)ᶜ c.graph) : Commute (ε c) ((σ i).f a b) := h.scalar o (on_smul (h.liesOn i a b) _)
  have key t v' v : (M t v' v, (σ (π (t, false))).f v'.1 v.1 * (σ (π (t, true))).f v'.2 v.2 * ε (c t v' v)) ∈ acts (L.piU g ∅) ε fun i => (σ i).f := by
    refine ⟨mem t v' v, fun w u l => ?_⟩
    by_cases k : v ≤ v'; swap
    · obtain n | n := not_and_or.1 k <;> simp [M, k, Rep.zero _ n]
    have zero {a : Op N} {i x} (e : a * (σ i).f x x = a) (o : On (g i '' L.U x)ᶜ (c t v' v).graph) (n : w i ≠ x) : a * ε (c t v' v) * arrows (fun i => (σ i).f) w u = 0 := by
      rw [← e, (sc o).symm.right_comm, mul_assoc, mul_arrows comm i le_rfl l]; simp [n]
    by_cases a : w (π (t, false)) = v.1; swap
    · exact (zero (by rw [(comm (by simp) ..).right_comm, Rep.mul_id]) (on t v' v _ _ (by simp) (by simp)) a).trans (by simp [M, a])
    by_cases b : w (π (t, true)) = v.2; swap
    · exact (zero (by rw [mul_assoc, Rep.mul_id]) (on t v' v _ _ (by simp) (by simp)) b).trans (by simp [M, b])
    dsimp only
    rw [mul_assoc, (commute_arrows fun i => sc (on t v' v i (w i) (· ▸ a) (· ▸ b))).eq, ← mul_assoc, mul_assoc (Rep.f ..), mul_arrows comm _ k.2 l, ite_eq_left b,
      mul_arrows comm _ k.1 (up l (b.trans_le k.2))]
    simp [M, k, a, b, apply_ite ε]
  have := (list_prod_mem (List.forall_mem_ofFn_iff.2 fun t => sum_mem (t := univ) fun v' _ => sum_mem (t := univ) fun v _ => key t v' v)).2
  rw [← op_norm_smul γ (List.prod _), ← mul_one (γ • _), ← sum_arrows (f := fun i => (σ i).f) fun i => by simp [σ, ← smul_sum, h.sum], mul_sum, value, sum_comm]
  congr! 2 with w
  convert (this w w le_rfl).symm using 2
  · simp only [fst_prod, Prod.fst_sum]; rfl
  have e t b x y : (σ (π (t, b))).f x y = γ • φ.G t • φ.g b • (ρ (π (t, b))).f x y := by
    simp only [← mul_smul]; exact smul_congr (h.liesOn _ x y) fun s m => (place (t, b) s (.inr (L.U_subset _ m))).symm
  simp [snd_prod, List.smul_prod', comp_def, Prod.snd_sum, e, Pair.eval, value, smul_sum, both, c, ε, op_map_smul]

end SteinbergForms.Descent
