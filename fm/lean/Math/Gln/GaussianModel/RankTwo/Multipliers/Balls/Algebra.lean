import Gln.GaussianModel.RankTwo.Multipliers.Balls.Subsystems
import Gln.GaussianModel.RankTwo.GenericSurface.Basic

noncomputable section
namespace RankTwoForms.SubsystemClass
open GaussianFoundations GaussianFoundations.Galois Maass Lin.Sub Equiv Finset

variable {Ω Ω' Ω'' : Lin} [Tensor Ω] [Tensor Ω'] [Tensor Ω''] {S T : Set Site} {k F : SubField Ω} {C N A C' N' A' : Ω.Sub Unit} {α : Type*} (X Y : SubsystemClass Ω) (P Q : Sys Ω)

protected theorem mul_comm : X * Y = Y * X := by
  obtain ⟨C, N, A, C', N', A', S, -, c, n, a, c', n', a', rfl, rfl⟩ := exists_pair X Y
  rw [subsystemClassMk_mul c n a c' n' a', subsystemClassMk_mul c' n' a', inf_comm C, inf_comm N, sup_comm] <;> rwa [compl_compl]

protected theorem mul_one : X * 1 = X := by
  obtain ⟨C, N, A, rfl⟩ := X.exists_rep
  rw [one_def, subsystemClassMk_mul (S := .univ)] <;> simp

instance : CommMonoid (SubsystemClass Ω) where
  mul_comm := SubsystemClass.mul_comm
  mul_one := SubsystemClass.mul_one
  one_mul X := (SubsystemClass.mul_comm ..).trans X.mul_one
  mul_assoc X Y Z := by
    obtain ⟨C, N, A, S, s, -, c, n, a, rfl⟩ := X.exists_off Set.countable_empty
    obtain ⟨C', N', A', T, t, d, c', n', a', rfl⟩ := Y.exists_off s
    obtain ⟨D, M, B, U, -, e, _, _, _, rfl⟩ := Z.exists_off (s.union t)
    rw [subsystemClassMk_mul c n a, subsystemClassMk_mul c' n' a', subsystemClassMk_mul c n a, subsystemClassMk_mul (S := S ∪ T), inf_assoc, inf_assoc, sup_assoc] <;> sites

protected theorem add_comm : X + Y = Y + X := by
  obtain ⟨C, N, A, C', N', A', S, -, c, n, a, c', n', a', rfl, rfl⟩ := exists_pair X Y
  rw [subsystemClassMk_add c n a c' n' a', subsystemClassMk_add c' n' a']
  · ac_rfl
  all_goals rwa [compl_compl]

@[simp] theorem whole_one : (1 : SubsystemClass Ω).whole = 1 := whole_subsystemClassMk ..
@[simp] theorem sub_one : (1 : SubsystemClass Ω).sub = 1 := sub_subsystemClassMk ..

@[simp] theorem whole_mul : (X * Y).whole = X.whole * Y.whole := by
  obtain ⟨C, N, A, C', N', A', S, -, c, n, a, c', n', a', rfl, rfl⟩ := exists_pair X Y
  simp [subsystemClassMk_mul c n a c' n' a', sys_mul n a n' a']

@[simp] theorem sub_mul : (X * Y).sub = X.sub * Y.sub := by
  obtain ⟨C, N, A, C', N', A', S, -, c, n, a, c', n', a', rfl, rfl⟩ := exists_pair X Y
  simp [subsystemClassMk_mul c n a c' n' a', sys_mul c a c' a']

@[simp] theorem whole_add : (X + Y).whole = X.whole * Y.whole := by
  obtain ⟨C, N, A, C', N', A', S, -, c, n, a, c', n', a', rfl, rfl⟩ := exists_pair X Y
  simp [subsystemClassMk_add c n a c' n' a', sys_mul n a n' a']

@[simp] theorem whole_pow (n : ℕ) : (X ^ n).whole = X.whole ^ n := by induction n <;> simp [pow_succ, *]
@[simp] theorem sub_pow (n : ℕ) : (X ^ n).sub = X.sub ^ n := by induction n <;> simp [pow_succ, *]
@[simp] theorem whole_full : (full P).whole = P := by simp [full]
@[simp] theorem sub_full : (full P).sub = P := by simp [full]
@[simp] theorem share_mul : (X * Y).share = X.share * Y.share := by simp [share, mul_div_mul_comm]
@[simp] theorem share_pow (n : ℕ) : (X ^ n).share = X.share ^ n := by simp [share, div_pow]
@[simp] theorem full_one : full (1 : Sys Ω) = 1 := full_sys ..

theorem full_mul : full (P * Q) = full P * full Q := by
  obtain ⟨N, A, N', A', S, -, n, a, n', a', rfl, rfl⟩ := P.exists_pair Q
  simp [sys_mul n a n' a', subsystemClassMk_mul n n a n' n' a']

variable {X Y P}

theorem exists_off_of_le (h : X ≤ Y) (s : S.Countable) : ∃ (C C' N A : _) (T : Set Site), T.Countable ∧ Disjoint S T ∧ (On T C ∧ On T C' ∧ On T N ∧ On T A) ∧
    C ≤ C' ∧ subsystemClassMk C N A = X ∧ subsystemClassMk C' N A = Y := by
  obtain ⟨C, C', N, A, l, rfl, rfl⟩ := h
  obtain ⟨T, t, o⟩ := exists_on_family ![C, C', N, A]
  obtain ⟨g, d⟩ := Site.exists_disjoint t s
  exact ⟨perm g C, perm g C', perm g N, perm g A, _, t.image g, d, by simpa [Fin.forall_fin_succ] using o, by simpa⟩

theorem mul_add_le {X' Y' : SubsystemClass Ω} (h : X ≤ X') (h' : Y ≤ Y') : X * Y ≤ X' * Y' ∧ X + Y ≤ X' + Y' := by
  obtain ⟨C, D, N, A, S, s, -, ⟨c, d, n, a⟩, l, rfl, rfl⟩ := exists_off_of_le h Set.countable_empty
  obtain ⟨C', D', N', A', T, -, e, ⟨c', d', n', a'⟩, l', rfl, rfl⟩ := exists_off_of_le h' s
  rw [subsystemClassMk_mul c n a, subsystemClassMk_mul d n a, subsystemClassMk_add c n a, subsystemClassMk_add d n a]
  · constructor <;> gcongr
  all_goals exact On.compl ‹_› e

@[gcongr] protected theorem mul_le_mul {X' Y' : SubsystemClass Ω} (h : X ≤ X') (h' : Y ≤ Y') : X * Y ≤ X' * Y' := (mul_add_le h h').1
@[gcongr] protected theorem add_le_add {X' Y' : SubsystemClass Ω} (h : X ≤ X') (h' : Y ≤ Y') : X + Y ≤ X' + Y' := (mul_add_le h h').2

theorem whole_eq_of_le (h : X ≤ Y) : X.whole = Y.whole := by obtain ⟨C, C', N, A, l, rfl, rfl⟩ := h; simp

theorem share_mono (h : X ≤ Y) : X.share ≤ Y.share := by
  obtain ⟨C, C', N, A, l, rfl, rfl⟩ := h
  simpa using div_le_div_of_nonneg_right (excess_mono₃ l le_rfl) (exc_nonneg N A)

theorem share_nonneg (X : SubsystemClass Ω) : 0 ≤ X.share := div_nonneg (Sys.rank_nonneg _) (Sys.rank_nonneg _)

theorem Over.share_le_one (x : X.Over k F) : X.share ≤ 1 := div_le_one_of_le₀ (by simpa [sub, SubsystemClass.whole] using excess_mono₃ x.le le_rfl) (Sys.rank_nonneg _)

theorem Over.le_full (x : X.Over k F) : X ≤ full X.whole := ⟨_, _, _, _, x.le, X.subsystemClassMk_part, (full_sys ..).symm⟩

theorem kernel_quot (c : On S C) (n : On S N) (a : On S A) (c' : On Sᶜ C') (n' : On Sᶜ N') (a' : On Sᶜ A') (l : C ≤ N) (l' : C' ≤ N') :
    N ⊓ N' ⊓ (A ⊔ A' ⊔ (C ⊓ N' ⊔ N ⊓ C')) = N ⊓ N' ⊓ (A ⊔ C ⊔ (A' ⊔ C')) := by
  rw [← inf_sup_assoc_of_le _ (sup_le (inf_le_inf_right _ l) (inf_le_inf_left _ l')), kernel_inf_sup n a n' a', kernel_inf_sup n (by sites) n' (by sites),
    ← inf_sup_assoc_of_le _ l, ← inf_sup_assoc_of_le _ l', Indep.sup_inf (by sites) (by sites), Indep.inf_sup (by sites) (by sites)]
  ac_rfl

theorem Over.share_add (x : X.Over k F) (y : Y.Over k F) : (X + Y).share = 1 - (1 - X.share) * (1 - Y.share) := by
  obtain ⟨C, N, A, C', N', A', S, -, c, n, a, c', n', a', rfl, rfl⟩ := exists_pair X Y
  obtain ⟨-, l, -, -, p⟩ := over_subsystemClassMk.1 x
  obtain ⟨-, l', -, -, p'⟩ := over_subsystemClassMk.1 y
  have h := congr(exc (N ⊓ N') $(kernel_quot c n a c' n' a' l l'))
  rw [Hulls.excess_self_inf₃, Hulls.excess_self_inf₃, Hulls.exc_sup_eq_sub_of_le (sup_le (inf_le_inf_right _ l) (inf_le_inf_left _ l')), excess_inf_sup_of_on_compl₂ n a n' a',
    excess_inf_sup_of_on_compl₂ n (by sites) n' (by sites), Hulls.exc_sup_eq_sub_of_le l, Hulls.exc_sup_eq_sub_of_le l'] at h
  simp only [subsystemClassMk_add c n a c' n' a', share_subsys, excess_inf_sup_of_on_compl₂ n a n' a']
  field_simp
  linarith

@[simp] theorem over_full : (full P).Over k F ↔ P.Over k F := by obtain ⟨N, A, rfl⟩ := P.exists_rep; simp

theorem Over.mul (x : X.Over k F) (y : Y.Over k F) : (X * Y).Over k F := by
  obtain ⟨C, N, A, C', N', A', S, -, c, n, a, c', n', a', rfl, rfl⟩ := exists_pair X Y
  have w := x.whole.mul y.whole
  simp only [subsystemClassMk_mul c n a c' n' a', over_subsystemClassMk, whole_subsystemClassMk, sys_mul n a n' a', Sys.over_sys] at *
  exact ⟨k.inf x.1 y.1, inf_le_inf x.2.1 y.2.1, w⟩

theorem Over.add (x : X.Over k F) (y : Y.Over k F) : (X + Y).Over k F := by
  obtain ⟨C, N, A, C', N', A', S, -, c, n, a, c', n', a', rfl, rfl⟩ := exists_pair X Y
  have w := x.whole.mul y.whole
  simp only [subsystemClassMk_add c n a c' n' a', over_subsystemClassMk, whole_subsystemClassMk, sys_mul n a n' a', Sys.over_sys] at *
  exact ⟨Class.sup _ (k.inf x.1 y.2.2.1) (k.inf x.2.2.1 y.1), sup_le (inf_le_inf_right _ x.2.1) (inf_le_inf_left _ y.2.1), w⟩

theorem Over.pow (x : X.Over k F) (n : ℕ) : (X ^ n).Over k F := by
  induction n with
  | zero => rw [pow_zero, ← full_one, over_full]; exact .one
  | succ n h => rw [pow_succ]; exact h.mul x

theorem Over.of_le (x : (subsystemClassMk C N A).Over k F) (c : k C') (l : C' ≤ N) : (subsystemClassMk C' N A).Over k F := over_subsystemClassMk.2 ⟨c, l, (over_subsystemClassMk.1 x).2.2⟩

theorem Over.sup (x : (subsystemClassMk C N A).Over k F) (y : (subsystemClassMk C' N A).Over k F) : (subsystemClassMk (C ⊔ C') N A).Over k F :=
  x.of_le (Class.sup _ (over_subsystemClassMk.1 x).1 (over_subsystemClassMk.1 y).1) (by simp_all)

theorem Over.inf (x : (subsystemClassMk C N A).Over k F) (y : (subsystemClassMk C' N A).Over k F) : (subsystemClassMk (C ⊓ C') N A).Over k F :=
  x.of_le (k.inf (over_subsystemClassMk.1 x).1 (over_subsystemClassMk.1 y).1) (inf_le_of_left_le (by simp_all))

theorem hamming_card {g : α → Perm Site} (p : Copies S T g) (c : On T C) (n : On T N) (a : On T A) (s : Finset α) (r) : (subsystemClassMk C N A).hamming #s r =
    subsystemClassMk (s.inf (fun i => perm (g i) N) ⊓ atLeast s (fun i => perm (g i) C) r) (s.inf fun i => perm (g i) N) (s.sup fun i => perm (g i) A) := by
  unfold hamming
  obtain ⟨q, e₁, e₂, e₃⟩ := exists_perm C N A
  generalize_proofs _ w
  obtain ⟨U, p', u, c', n', a'⟩ := w.choose_spec
  generalize w.choose = g' at p'
  simp only [e₁, e₂, e₃, on_perm, ← perm_mul] at c' n' a' ⊢
  replace p' : Copies ∅ (q ⁻¹' U) fun i => g' i * q := ⟨by simp, by simp, by simpa only [Perm.coe_mul, Set.image_comp, q.image_preimage] using p'.pairwise⟩
  obtain ⟨m, e, rfl⟩ : ∃ (m : ℕ) (e : Fin m ↪ α), univ.map e = s :=
    ⟨#s, s.equivFin.symm.toEmbedding.trans (.subtype _), by simp [← Finset.map_map, attach_map_val]⟩
  obtain ⟨k, -, h⟩ := ((p'.comp (Fin.val_injective (n := m))).mono subset_rfl (Set.inter_subset_left (t := T))).exists_perm
    ((p.comp e.injective).mono (Set.empty_subset _) Set.inter_subset_right) Set.countable_empty ((u.preimage q.injective).mono Set.inter_subset_left)
  have h {X : Ω.Sub Unit} (x : On (q ⁻¹' U) X) (y : On T X) (i) := h (X := X) i (On.inr (On.inter x y))
  have : range m = univ.map (Fin.valEmbedding (n := m)) := by ext; simp
  rw [card_map, card_fin, this, atLeast_map, atLeast_map, inf_map, inf_map, sup_map, sup_map]
  exact subsystem_eq_iff.2 ⟨k, by simp [Function.comp_def, h n' n, h c' c, h a' a]⟩

theorem hamming_eq {g : ℕ → Perm Site} (p : Copies S T g) (c : On T C) (n : On T N) (a : On T A) (m r) : (subsystemClassMk C N A).hamming m r =
    subsystemClassMk ((range m).inf (fun i => perm (g i) N) ⊓ atLeast (range m) (fun i => perm (g i) C) r) ((range m).inf fun i => perm (g i) N)
      ((range m).sup fun i => perm (g i) A) := by
  rw [← hamming_card p c n a, card_range]

theorem sub_hamming (C N A : Ω.Sub Unit) (n r) : ((subsystemClassMk C N A).hamming n r).sub = RankTwoForms.hamming N C A n r := by
  obtain ⟨g, T, p, -, c, m, a⟩ := exists_copies_three C N A
  rw [hamming_eq p c m a, RankTwoForms.hamming_eq p m c a, sub_subsystemClassMk]

@[simp] theorem whole_hamming (X : SubsystemClass Ω) (n r) : (X.hamming n r).whole = X.whole ^ n := by
  obtain ⟨C, N, A, rfl⟩ := X.exists_rep
  obtain ⟨g, T, p, -, c, m, a⟩ := exists_copies_three C N A
  simp [hamming_eq p c m a, ← sys_pow_card p m a]

theorem hamming_anti (X : SubsystemClass Ω) (n) : Antitone (X.hamming n) := fun r s l => by
  obtain ⟨C, N, A, rfl⟩ := X.exists_rep
  obtain ⟨g, T, p, -, c, m, a⟩ := exists_copies_three C N A
  simp only [hamming_eq p c m a]
  exact subsystemClassMk_le (inf_le_inf_left _ (atLeast_antitone _ _ l))

theorem hamming_add (X : SubsystemClass Ω) (m n r s) : X.hamming m r * X.hamming n s ≤ X.hamming (m + n) (r + s) ∧
    X.hamming (m + n) (r + s - 1) ≤ X.hamming m r + X.hamming n s := by
  obtain ⟨C, N, A, rfl⟩ := X.exists_rep
  obtain ⟨g, T, p, -, c, o, a⟩ := exists_copies_three C N A
  obtain ⟨u, v, d, rfl, rfl⟩ : ∃ u v : Finset ℕ, Disjoint u v ∧ #u = m ∧ #v = n := ⟨range m, Ico m (m + n), by simp [disjoint_left]; omega⟩
  let S := ⋃ i ∈ u, g i '' T
  have x {Z : Ω.Sub Unit} (z : On T Z) (i) (h : i ∈ u) : On S (perm (g i) Z) := On.mono (On.image z _) (Set.subset_biUnion_of_mem (u := fun i => g i '' T) h)
  have y {Z : Ω.Sub Unit} (z : On T Z) (i) (h : i ∈ v) : On Sᶜ (perm (g i) Z) :=
    On.compl (On.image z _) (Set.disjoint_iUnion₂_left.2 fun j m => p.pairwise (d.forall_ne_finset m h))
  have n₁ := Class.finsetInf _ (x o); have a₁ := Class.finsetSup _ (x a); have c₁ := Class.atLeast (k := r) _ (x c)
  have n₂ := Class.finsetInf _ (y o); have a₂ := Class.finsetSup _ (y a); have c₂ := Class.atLeast (k := s) _ (y c)
  simp only [← card_union_of_disjoint d, hamming_card p c o a, inf_union, sup_union]
  rw [subsystemClassMk_mul (Class.inf _ n₁ c₁) n₁ a₁ (Class.inf _ n₂ c₂) n₂ a₂, subsystemClassMk_add (Class.inf _ n₁ c₁) n₁ a₁ (Class.inf _ n₂ c₂) n₂ a₂,
    ← kernel_inf_sup n₁ c₁ n₂ c₂, inf_inf_inf_comm]
  refine .symm ⟨subsystemClassMk_le (inf_le_inf_left _ (atLeast_le_iff.2 fun t l e => ?_)), ?_⟩
  · have := card_union_le (t ∩ u) (t ∩ v)
    rw [← inter_union_distrib_left, inter_eq_left.2 l] at this
    obtain h | h : r ≤ #(t ∩ u) ∨ s ≤ #(t ∩ v) := by omega
    exacts [le_sup_of_le_left ((inf_mono inter_subset_left).trans (inf_le_atLeast inter_subset_right h)),
      le_sup_of_le_right ((inf_mono inter_subset_left).trans (inf_le_atLeast inter_subset_right h))]
  refine subsystemClassMk_le (inf_le_inf_left _ ?_)
  have key {u : Finset ℕ} {Z W : Ω.Sub Unit} {r} (i : ∀ i ∈ u, Indep (perm (g i) C) Z) (h : ∀ t ⊆ u, #t = r → Z ⊓ (t.inf fun i => perm (g i) C) ≤ W) :
      atLeast u (fun i => perm (g i) C) r ⊓ Z ≤ W := by
    have e : Z.pow Unit = Z := by ext; simp
    rw [atLeast, ← e, finsetSup_inf_pow fun t m => .finsetInf fun j h => i j ((mem_powersetCard.1 m).1 h), e]
    simpa [inf_comm] using h
  refine key (fun i h => On.indep_compl (x c i h) (Class.atLeast _ (y c))) fun t l e =>
    key (fun i h => (On.indep_compl (Class.finsetInf _ fun j h => x c j (l h)) (y c i h)).symm) fun t' l' e' => ?_
  rw [← inf_union]
  exact inf_le_atLeast (union_subset_union l l') (by rw [card_union_of_disjoint (d.mono l l'), e, e'])

theorem hamming_mul_le (X : SubsystemClass Ω) (m n r s) : X.hamming m r * X.hamming n s ≤ X.hamming (m + n) (r + s) := (X.hamming_add m n r s).1

theorem hamming_le_add (X : SubsystemClass Ω) (m n) {r s t} (l : r + s ≤ t + 1) : X.hamming (m + n) t ≤ X.hamming m r + X.hamming n s :=
  (X.hamming_anti _ (by omega)).trans (X.hamming_add m n r s).2

theorem Over.hamming (x : X.Over k F) (n r) : (X.hamming n r).Over k F := by
  have w := x.whole.pow n
  rw [← whole_hamming X n r] at w
  obtain ⟨C, N, A, rfl⟩ := X.exists_rep
  obtain ⟨g, T, p, -, c, m, a⟩ := exists_copies_three C N A
  simp only [hamming_eq p c m a, over_subsystemClassMk, whole_subsystemClassMk, Sys.over_sys] at *
  exact ⟨k.inf w.1 (Class.atLeast _ fun _ _ => k.perm_mem _ x.1), inf_le_left, w⟩

end RankTwoForms.SubsystemClass

namespace GaussianFoundations.Galois.SitedFieldEmbedding
open Maass RankTwoForms SubsystemClass

variable {Ω Ω' Ω'' : Lin} [Tensor Ω] [Tensor Ω'] [Tensor Ω''] (σ : SitedFieldEmbedding Ω Ω') (X Y : SubsystemClass Ω)

def subsystemMap : SubsystemClass Ω →* SubsystemClass Ω' where
  toFun := SubsystemClass.map (σ.toPartialFieldEmb ⊤).toPPoint
  map_one' := by simp [one_def, map_subsystemClassMk]
  map_mul' X Y := by
    obtain ⟨C, N, A, C', N', A', S, -, c, n, a, c', n', a', rfl, rfl⟩ := exists_pair X Y
    simp [subsystemClassMk_mul (S := S), map_subsystemClassMk, *]

@[simp] theorem subsystemMap_subsys (C N A : Ω.Sub Unit) : σ.subsystemMap (subsystemClassMk C N A) = subsystemClassMk (σ C) (σ N) (σ A) := map_subsystemClassMk _ trivial trivial trivial

@[simp] theorem subsystemMap_add : σ.subsystemMap (X + Y) = σ.subsystemMap X + σ.subsystemMap Y := by
  obtain ⟨C, N, A, C', N', A', S, -, c, n, a, c', n', a', rfl, rfl⟩ := exists_pair X Y
  simp [subsystemClassMk_add (S := S), *]

@[simp] theorem subsystemMap_full (P : Sys Ω) : σ.subsystemMap (full P) = full (σ.sysMap P) := by obtain ⟨N, A, rfl⟩ := P.exists_rep; simp

@[simp] theorem subsystemMap_hamming (n r) : σ.subsystemMap (X.hamming n r) = (σ.subsystemMap X).hamming n r := by
  obtain ⟨C, N, A, rfl⟩ := X.exists_rep
  obtain ⟨g, T, p, -, c, m, a⟩ := exists_copies_three C N A
  simp [SubsystemClass.hamming_eq p, *]

@[simp] theorem whole_subsystemMap : (σ.subsystemMap X).whole = σ.sysMap X.whole := by obtain ⟨C, N, A, rfl⟩ := X.exists_rep; simp
@[simp] theorem sub_subsystemMap : (σ.subsystemMap X).sub = σ.sysMap X.sub := by obtain ⟨C, N, A, rfl⟩ := X.exists_rep; simp
@[simp] theorem share_subsystemMap : (σ.subsystemMap X).share = X.share := by simp [share]
theorem subsystemMap_comp (τ : SitedFieldEmbedding Ω' Ω'') : (τ.comp σ).subsystemMap X = τ.subsystemMap (σ.subsystemMap X) := by obtain ⟨C, N, A, rfl⟩ := X.exists_rep; simp

theorem subsystemMap_mono : Monotone σ.subsystemMap := by
  rintro _ _ ⟨C, C', N, A, l, rfl, rfl⟩
  simp only [subsystemMap_subsys]
  exact subsystemClassMk_le (by simpa)

end GaussianFoundations.Galois.SitedFieldEmbedding
