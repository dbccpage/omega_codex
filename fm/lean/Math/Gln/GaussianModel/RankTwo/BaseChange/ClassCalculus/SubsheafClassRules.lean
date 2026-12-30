import Gln.GaussianModel.RankTwo.BaseChange.ClassCalculus.ChernClassIndependence

noncomputable section
namespace RankTwoForms.Surf
open GaussianFoundations GaussianFoundations.Galois Maass Lin.Sub

variable {k : Lin} [Tensor k] [Complete k] {S : Surf k} {ι κ : Type} [Finite ι] [Finite κ] {Y Y' W : (Fun k).Sub ι} {Z : (Fun k).Sub κ} {N A B Q : (Fun k).Sub Unit}

theorem poles_of_not (y : ¬S.V.Subsheaf Y) : S.poles Y = 0 := by simp [poles, y]

theorem poles_of_isEmpty [IsEmpty ι] (Y : (Fun k).Sub ι) : S.poles Y = 0 := by
  unfold poles; split
  next h => exact isEmptyElim h.2.choose_spec.1.nonempty.some
  rfl

theorem poles_eq_chern (A : (Fun k).Sub Unit) : S.poles A = S.chern A := by
  by_cases a : S.V.Subsheaf A
  · obtain ⟨Φ, p, c, i⟩ := S.V.exists_indep_packing Unit A
    simp [Chern.poles_eq p c a i, show pack Φ A = A by simpa using p.packs.pack_pow i.symm]
  · rw [poles_of_not a, chern_of_not a]

@[simp] theorem nef_poles (Y : (Fun k).Sub ι) : Nef (S.poles Y) := by
  unfold poles; split
  exacts [(nef_chern _).smul (Nat.cast_nonneg _), .zero]

theorem poles_fst (y : S.V.Subsheaf Y) (i) : (S.poles Y).1 i = ht ((S.V.height i).emb Y) := by
  cases isEmpty_or_nonempty ι
  · simp [poles_of_isEmpty, show Y = ⊥ from le_bot_iff.1 fun _ _ => mem_bot.2 (Subsingleton.elim ..)]
  obtain ⟨Φ, p, c, d⟩ := S.V.exists_indep_packing ι Y
  have key {A} (a : S.V.Subsheaf A) : (S.chern A).1 i = ht ((S.V.height i).emb A) := by
    obtain z | z := (exc_nonneg ⊤ A).eq_or_lt
    · simp [chern, top_unique (excess_eq_zero₂.1 z.symm)]
    · rw [chern_eq, Prod.smul_fst, Pi.smul_apply, (fixed_sys.2 ⟨S.V.const.top, a.1, z, by simpa⟩).cls_fst_sys, top_inf_eq]
      exact mul_div_cancel₀ _ z.ne'
  simp [Chern.poles_eq p c y d, key (Class.pack _ (subsheaf_const c) y), Change.ht_pack _ p c y.1 d (y.2 i)]

theorem poles_const (y : S.V.const Y) : S.poles Y = 0 := by
  unfold poles; split
  next h => rw [Chern.const (Class.pack _ h.2.choose_spec.2.1 y), smul_zero]
  rfl

@[simp] theorem poles_top : S.poles (⊤ : (Fun k).Sub ι) = 0 := poles_const S.V.const.top
@[simp] theorem poles_bot : S.poles (⊥ : (Fun k).Sub ι) = 0 := poles_const S.V.const.bot

@[simp] theorem poles_perm (g) (Y : (Fun k).Sub ι) : S.poles (perm g Y) = S.poles Y := by
  cases isEmpty_or_nonempty ι
  · simp [poles_of_isEmpty]
  by_cases y : S.V.Subsheaf Y
  · obtain ⟨Φ, p, c, i⟩ := S.V.exists_indep_packing ι Y
    rw [Chern.poles_eq p c y i, Chern.poles_eq (p.perm g) (by simpa) (by simpa) (i.perm g), ← Hom.map_pack, chern, chern, ← sys_perm g ⊤ (pack Φ Y), Emb.rk_eq, Lax.map_top]
  · simp [poles_of_not, y]

theorem poles_kernel (n : S.V.const N) (a : S.V.field A) : S.poles (N ⊓ A) = exc N A • S.cls (sys N A) := by rw [poles_eq_chern, Chern.kernel n a]

theorem poles_submodular (y : S.V.Subsheaf Y) (y' : S.V.Subsheaf Y') : S.poles (Y ⊔ Y') + S.poles (Y ⊓ Y') ≼ S.poles Y + S.poles Y' := by
  cases isEmpty_or_nonempty ι
  · simp [poles_of_isEmpty]
  obtain ⟨Φ, p, c, i⟩ := S.V.exists_indep_packing ι (Y.prod Y')
  have ⟨i, j⟩ := Change.indep_prod.1 i
  rw [Chern.poles_eq p c y i, Chern.poles_eq p c y' j, Chern.poles_eq p c (Class.sup _ y y') (i.sup_left j), Chern.poles_eq p c (Class.inf _ y y') (i.inf_left j),
    p.packs.pack_inf, p.packs.pack_sup i.base j.base, ← smul_add, ← smul_add]
  exact (Chern.submodular (Class.pack _ (subsheaf_const c) y) (Class.pack _ (subsheaf_const c) y')).smul (Nat.cast_nonneg _)

theorem poles_sup_le (y : S.V.Subsheaf Y) (y' : S.V.Subsheaf Y') : S.poles (Y ⊔ Y') ≼ S.poles Y + S.poles Y' := (poles_submodular y y').left (nef_poles _)

theorem poles_inf_le (y : S.V.Subsheaf Y) (y' : S.V.Subsheaf Y') : S.poles (Y ⊓ Y') ≼ S.poles Y + S.poles Y' := (poles_submodular y y').right (nef_poles _)

theorem poles_relImage {R : (Fun k).Sub (ι ⊕ κ)} (r : S.V.const R) (y : S.V.Subsheaf Y) : S.poles (R.relImage Y) ≼ S.poles Y := by
  cases isEmpty_or_nonempty ι
  · simp [show Y = ⊥ from le_bot_iff.1 fun _ _ => mem_bot.2 (Subsingleton.elim ..), poles_const (Class.relImage _ r (Class.bot _))]
  cases isEmpty_or_nonempty κ
  · exact poles_of_isEmpty (S := S) (R.relImage Y) ▸ (nef_poles Y).nonneg
  obtain ⟨Φ, p, c, i⟩ := S.V.exists_indep_packing ι Y
  obtain ⟨Ψ, q, d, j⟩ := S.V.exists_indep_packing κ (R.relImage Y)
  rw [Chern.poles_eq p c y i, Chern.poles_eq q d (Class.relImage _ (subsheaf_const r) y) j]
  exact Chern.smul_chern_le_smul_chern_for_cost fun _ h => h.pack_le ⟨R, r, rfl⟩ y p q c d i j

theorem poles_congr {R : (Fun k).Sub (ι ⊕ κ)} (r : S.V.const R) (e : R.relImage Y = Z) (e' : R.relPreimage Z = Y) : S.poles Y = S.poles Z := by
  by_cases y : S.V.Subsheaf Y
  · exact .symm (IsNefLe.antisymm (e ▸ poles_relImage r y) (by simpa [← e'] using poles_relImage (Class.relSymm _ r) (e ▸ Class.relImage _ (subsheaf_const r) y)))
  · rw [poles_of_not y, poles_of_not fun z => y (e' ▸ Class.relPreimage _ (subsheaf_const r) z)]

theorem poles_map_le (f : Mat ι κ) (y : S.V.Subsheaf Y) : S.poles (Y.map f) ≼ S.poles Y := by simpa using poles_relImage (Class.relOfMat (f := f) _) y

theorem poles_comap_le (f : Mat κ ι) (y : S.V.Subsheaf Y) : S.poles (Y.comap f) ≼ S.poles Y := by
  simpa using poles_relImage (Class.relSymm _ (Class.relOfMat (f := f) _)) y

theorem poles_comap (f : Mat κ ι) (g : Mat ι κ) (e : ∀ x : ι → (Fun k).M, f.app (g.app x) = x) (Y) : S.poles (comap f Y) = S.poles Y :=
  poles_congr (Class.relOfMat (f := f) _) (le_antisymm (by simp [map_le_iff]) fun x m => by simpa using ⟨g.app x, by simpa [e]⟩) (by simp)

@[simp] theorem poles_reindex (e : ι ≃ κ) (Y : (Fun k).Sub ι) : S.poles (Y.reindex e) = S.poles Y := poles_comap _ (.pull e.symm) (by simp) Y

theorem poles_exact (f : Mat ι κ) (y : S.V.Subsheaf Y) : S.poles (Y ⊓ ker f) + S.poles (Y.map f) ≼ S.poles Y := by
  have c : S.V.const (ker f) := by in_class
  have h := poles_map_le f (Class.sup _ y (subsheaf_const c))
  rw [← comap_map, (gc f).l_u_l_eq_l, comap_map] at h
  simpa [poles_const c, add_comm] using (h.add (.refl _)).trans (poles_submodular y (subsheaf_const c))

theorem poles_image_exact {f : (Fun k).Map ι κ} (c : S.V.const.HasMap f) (y : S.V.Subsheaf Y) : S.poles (Y ⊓ f.ker) + S.poles (f.image Y) ≼ S.poles Y := by
  have d : S.V.const f.ker := Class.relPreimage _ c (Class.bot _)
  have h : S.poles (f.image _) ≼ _ := poles_relImage c (Class.sup _ y (subsheaf_const d))
  rw [← f.preimage_image, f.gc.l_u_l_eq_l, f.preimage_image] at h
  simpa [poles_const d, add_comm] using (h.add (.refl _)).trans (poles_submodular y (subsheaf_const d))

theorem poles_image {f : (Fun k).Map ι κ} (c : S.V.const.HasMap f) (i : Function.Injective f) (Y) : S.poles (f.image Y) = S.poles Y :=
  .symm (poles_congr c rfl ((f.preimage_image Y).trans (by rw [f.injective_iff.1 i, sup_bot_eq])))

theorem poles_preimage {f : (Fun k).Map κ ι} (c : S.V.const.HasMap f) (s : Function.Surjective f) (Y) : S.poles (f.preimage Y) = S.poles Y :=
  poles_congr c ((f.image_preimage Y).trans (by rw [f.surjective_iff.1 s, top_inf_eq])) rfl

theorem poles_pack {Φ : (Fun k).Sub (ι ⊕ Unit)} (p : IsPacking Φ) (c : S.V.const Φ) (y : S.V.Subsheaf Y) (i : Indep Y Φ) : S.poles Y = (Nat.card ι : ℝ) • S.poles (pack Φ Y) := by
  rw [poles_eq_chern, Chern.poles_eq p c y i]

theorem poles_prod (y : S.V.Subsheaf Y) (z : S.V.Subsheaf Z) : S.poles (Y.prod Z) = S.poles Y + S.poles Z := by
  refine ((poles_inf_le (Class.comap _ y) (Class.comap _ z)).trans ((poles_comap_le _ y).add (poles_comap_le _ z))).antisymm
    (.trans (.add ?_ (.of_eq (congrArg _ ?_))) (poles_exact .snd (Class.prod _ y z)))
  · exact .trans (.of_eq (congrArg _ (by ext; simp [Pi.zero_def]))) (poles_comap_le .inl (by in_class))
  · ext x; rw [mem_map_snd]; simpa using fun _ => ⟨0, zero_mem _⟩

theorem poles_pi {J : Type} [Fintype J] {Y : J → (Fun k).Sub ι} (y : ∀ j, S.V.Subsheaf (Y j)) : S.poles (.pi Y) = ∑ j, S.poles (Y j) := by
  classical
  suffices ∀ s : Finset J, S.poles (.pi fun j => if j ∈ s then Y j else ⊥) = ∑ j ∈ s, S.poles (Y j) by simpa using this .univ
  intro s
  induction s using Finset.induction with
  | empty => simpa using poles_const (Class.pi _ fun _ => Class.bot _)
  | insert j s n ih =>
    have z (s : Finset J) : S.V.Subsheaf (.pi fun j => if j ∈ s then Y j else ⊥) := Class.pi _ fun j => by split; exacts [y j, Class.bot _]
    rw [Finset.sum_insert n, ← ih, add_comm]
    let f : Mat (J × ι) (J × ι) := .of fun x p => if p.1 = j then 0 else x p
    refine IsNefLe.antisymm (.trans (.trans (.of_eq (congrArg _ ?_)) (poles_inf_le (Class.comap _ (z s)) (Class.comap _ (y j))))
      ((poles_comap_le f (z s)).add (poles_comap_le (.pull (j, ·)) (y j)))) (.trans (.of_eq ?_) (poles_exact (.pull (j, ·)) (z _)))
    · ext x; simp only [mem_inf, mem_comap, mem_pi, f, Mat.of_app, Mat.pull_app]
      rw [← and_forall_ne j, and_comm]; refine and_congr (forall_congr' fun a => ?_) (by simp)
      by_cases e : a = j <;> simp [e]
    congr 2 <;> ext x
    · simp only [mem_inf, mem_pi]
      rw [← and_forall_ne j, ← and_forall_ne j (p := fun a => _ ∈ ite (a ∈ insert j s) _ _)]
      simp +contextual [n]; aesop
    · refine ⟨fun m => mem_map.2 ⟨fun p => if p.1 = j then x p.2 else 0, mem_pi.2 fun a => by by_cases e : a = j <;> simp [e, m], by simp⟩, fun m => ?_⟩
      obtain ⟨v, h, rfl⟩ := mem_map.1 m
      simpa using mem_pi.1 h j

theorem poles_sup_of_disjoint {W' : (Fun k).Sub ι} (y : S.V.Subsheaf Y) (y' : S.V.Subsheaf Y') (w : S.V.const W) (w' : S.V.const W') (l : Y ≤ W) (l' : Y' ≤ W') (d : Disjoint W W') :
    S.poles (Y ⊔ Y') = S.poles Y + S.poles Y' := by
  have s := Class.sup _ y y'
  have h := (poles_submodular s (subsheaf_const w))
  have g := poles_inf_le (Class.sup _ s (subsheaf_const w)) (subsheaf_const w')
  rw [sup_inf_assoc_of_le _ l, (d.mono_right l').symm.eq_bot, sup_bot_eq, poles_const w, add_zero, add_comm] at h
  rw [show (Y ⊔ Y' ⊔ W) ⊓ W' = Y' by rw [sup_right_comm, sup_of_le_right l, sup_comm, sup_inf_assoc_of_le _ l', d.eq_bot, sup_bot_eq], poles_const w', add_zero] at g
  exact (poles_sup_le y y').antisymm (((IsNefLe.refl _).add g).trans h)

theorem poles_inf_pow (y : S.V.Subsheaf Y) (q : S.V.const Q) (i : Indep Y Q) : S.poles (Y ⊓ Q.pow ι) = rk Q • S.poles Y := by
  cases isEmpty_or_nonempty ι
  · simp [poles_of_isEmpty]
  obtain ⟨Φ, p, c, j⟩ := S.V.exists_indep_packing ι (Y.prod Q)
  have ⟨a, b⟩ := Change.indep_prod.1 j
  rw [Chern.poles_eq p c y a, Chern.poles_eq p c (Class.inf _ y (Class.pow _ (subsheaf_const q))) (by sites), p.packs.pack_inf_pow b.symm, Cut.pow_unit,
    Chern.inf_const (Class.pack _ (subsheaf_const c) y) q (by sites), smul_comm]

theorem poles_packs {Ψ : (Fun k).Sub (ι ⊕ κ)} (p : Packs Ψ Q) (c : S.V.const Ψ) (q : S.V.const Q) (y : S.V.Subsheaf Y) (i : Indep Y Q) :
    S.poles (pack Ψ Y) = rk Q • S.poles Y :=
  (poles_congr c (by rw [relImage, inf_comm]; exact p.pack_inf_base Y) (by rw [relPreimage, inf_comm]; exact p.unpack_pack Y)).symm.trans (poles_inf_pow y q i)

theorem poles_inf_const (a : S.V.Subsheaf A) (q : S.V.const Q) (i : Indep A Q) : S.poles (A ⊓ Q) = rk Q • S.poles A := by
  simpa using poles_inf_pow a q i

theorem poles_tens_const (y : S.V.Subsheaf Y) (z : S.V.const Z) (i : Indep Y Z) : S.poles (Y.tens Z) = rk Z • S.poles Y := by
  cases isEmpty_or_nonempty κ
  · simp [poles_of_isEmpty, show Z = ⊥ from le_bot_iff.1 fun _ _ => mem_bot.2 (Subsingleton.elim ..)]
  obtain ⟨Φ, p, c, j⟩ := S.V.exists_indep_packing κ (Y.prod Z)
  have ⟨a, b⟩ := Change.indep_prod.1 j
  have h := poles_packs (p.along ι) (Class.packAlong _ c) (Class.packBase _ c) (Class.tens _ y (subsheaf_const z)) (.base (by sites))
  rw [p.pack_tens a, poles_inf_pow y (Class.pack _ c z) (by sites), p.rk_pack b, p.rk_base, div_eq_inv_mul, mul_smul] at h
  exact (smul_right_injective _ (inv_ne_zero (Nat.cast_ne_zero.2 Nat.card_pos.ne')) h).symm

theorem poles_const_tens (y : S.V.const Y) (z : S.V.Subsheaf Z) (i : Indep Y Z) : S.poles (Y.tens Z) = rk Y • S.poles Z := by
  rw [← poles_tens_const z y i.symm, ← poles_reindex (.prodComm ι κ)]; congr 1; ext; simp [and_comm]

theorem poles_mix {J : Type*} [Fintype J] {Q : Partition (Fun k) J} {Y : J → (Fun k).Sub ι} (q : Q.In S.V.const.toClass) (y : ∀ j, S.V.Subsheaf (Y j)) (o : ∀ j, Q.Off (Y j)) :
    S.poles (Q.mix Y) = ∑ j, rk (Q j) • S.poles (Y j) := by
  classical
  have z j := Class.inf _ (y j) (Class.pow (κ := ι) _ (subsheaf_const (q j)))
  unfold Partition.mix
  induction (Finset.univ : Finset J) using Finset.induction with
  | empty => simp
  | insert j s n ih =>
    have d : Disjoint (Q j) (s.sup Q) := by simpa using Q.disjoint_sup (Finset.disjoint_singleton_left.2 n)
    rw [Finset.sup_insert, Finset.sum_insert n, ← ih, ← poles_inf_pow (y j) (q j) (o j j)]
    exact poles_sup_of_disjoint (W' := (s.sup Q).pow ι) (z j) (Class.finsetSup _ fun j _ => z j) (Class.pow _ (q j)) (Class.pow _ (Class.finsetSup _ fun j _ => q j)) inf_le_right
      (Finset.sup_le fun j m => inf_le_of_right_le fun x h => mem_pow.2 fun i => Finset.le_sup (f := Q) m (mem_pow.1 h i))
      (disjoint_iff_inf_le.2 fun x h => mem_bot.2 (funext fun i => congrFun (mem_bot.1 (d.le_bot ⟨mem_pow.1 h.1 i, mem_pow.1 h.2 i⟩)) ()))

theorem poles_sup_of_indep (a : S.V.Subsheaf A) (b : S.V.Subsheaf B) (i : Indep A B) : S.poles (A ⊔ B) = (1 - rk B) • S.poles A + (1 - rk A) • S.poles B := by
  simp only [poles_eq_chern, Chern.sup a b i]

theorem poles_inf_of_indep (a : S.V.Subsheaf A) (b : S.V.Subsheaf B) (i : Indep A B) : S.poles (A ⊓ B) ≼ rk B • S.poles A + rk A • S.poles B :=
  (poles_submodular a b).congr (by rw [poles_sup_of_indep a b i]; module)

end RankTwoForms.Surf
