import Gln.GaussianModel.MaassForms.Variety.Systems
import Gln.GaussianModel.Foundations.Sites.Words

noncomputable section
namespace RankTwoForms
open GaussianFoundations GaussianFoundations.Galois Maass Lin.Sub Equiv Finset

variable {Ω Ω' : Lin} [Sited Ω] [Sited Ω'] {σ : Type*} {S T : Set Site} {N Z A : Ω.Sub Unit} {g : σ → Perm Site}

theorem prod_sys {T : σ → Set Site} {N A : σ → Ω.Sub Unit} (d : Pairwise fun i j => Disjoint (T i) (T j)) (n : ∀ i, On (T i) (N i))
    (a : ∀ i, On (T i) (A i)) (s : Finset σ) : ∏ i ∈ s, sys (N i) (A i) = sys (s.inf N) (s.sup A) := by
  induction s using Finset.cons_induction with
  | empty => rfl
  | cons i s h ih =>
    have off {X : σ → Ω.Sub Unit} (x : ∀ i, On (T i) (X i)) (j) (m : j ∈ s) : On (T i)ᶜ (X j) := On.compl (x j) (d fun e => h (e ▸ m))
    rw [prod_cons, ih, inf_cons, sup_cons, sys_mul (n i) (a i) (Class.finsetInf _ (off n)) (Class.finsetSup _ (off a))]

theorem sys_pow_card (c : Copies S T g) (n : On T N) (a : On T A) (s : Finset σ) :
    sys N A ^ #s = sys (s.inf fun i => perm (g i) N) (s.sup fun i => perm (g i) A) := by
  simp [← prod_sys c.pairwise (fun _ => On.image n _) fun _ => On.image a _]

theorem exists_copies_three (N Z A : Ω.Sub Unit) : ∃ (g : ℕ → Perm Site) (T : Set Site), Copies ∅ T g ∧ T.Countable ∧ On T N ∧ On T Z ∧ On T A := by
  obtain ⟨T, t, h⟩ := Site.exists_large ((eventually_on N).and ((eventually_on Z).and (eventually_on A)))
  obtain ⟨g, c, -⟩ := exists_copies ℕ Set.countable_empty t t (Set.empty_disjoint _)
  exact ⟨g, T, c, t, h⟩

@[irreducible] def hamming (N Z A : Ω.Sub Unit) (n r : ℕ) : Sys Ω :=
  letI g := (exists_copies_three N Z A).choose
  sys ((range n).inf (fun i => perm (g i) N) ⊓ atLeast (range n) (fun i => perm (g i) Z) r) ((range n).sup fun i => perm (g i) A)

theorem hamming_card (c : Copies S T g) (n : On T N) (z : On T Z) (a : On T A) (s : Finset σ) (r) :
    hamming N Z A #s r = sys (s.inf (fun i => perm (g i) N) ⊓ atLeast s (fun i => perm (g i) Z) r) (s.sup fun i => perm (g i) A) := by
  unfold hamming
  obtain ⟨U, c', u, n', z', a'⟩ := (exists_copies_three N Z A).choose_spec
  generalize (exists_copies_three N Z A).choose = g' at c'
  obtain ⟨m, e, rfl⟩ : ∃ (m : ℕ) (e : Fin m ↪ σ), univ.map e = s :=
    ⟨#s, s.equivFin.symm.toEmbedding.trans (.subtype _), by simp [← Finset.map_map, attach_map_val]⟩
  obtain ⟨k, -, h⟩ := ((c'.comp (Fin.val_injective (n := m))).mono subset_rfl (Set.inter_subset_left (t := T))).exists_perm
    ((c.comp e.injective).mono (Set.empty_subset _) Set.inter_subset_right) Set.countable_empty (u.mono Set.inter_subset_left)
  have h {X : Ω.Sub Unit} (x : On U X) (y : On T X) (i) := h (X := X) i (On.inr (On.inter x y))
  have : range m = univ.map (Fin.valEmbedding (n := m)) := by ext; simp
  rw [card_map, card_fin, this, atLeast_map, atLeast_map, inf_map, inf_map, sup_map, sup_map]
  exact sys_eq_iff.2 ⟨k, by simp [Function.comp_def, h n' n, h z' z, h a' a]⟩

theorem hamming_eq {g : ℕ → Perm Site} (c : Copies S T g) (n : On T N) (z : On T Z) (a : On T A) (m r) : hamming N Z A m r =
    sys ((range m).inf (fun i => perm (g i) N) ⊓ atLeast (range m) (fun i => perm (g i) Z) r) ((range m).sup fun i => perm (g i) A) := by
  rw [← hamming_card c n z a, card_range]

@[simp] theorem hamming_zero (N Z A : Ω.Sub Unit) (n) : hamming N Z A n 0 = sys N A ^ n := by
  obtain ⟨g, T, c, -, m, z, a⟩ := exists_copies_three N Z A
  simp [hamming_eq c m z a, ← sys_pow_card c m a]

theorem hamming_isSub {k : SubField Ω} (h : k N) (h' : k Z) (A n r) : (hamming N Z A n r).IsSub k (sys N A ^ n) := by
  obtain ⟨g, T, c, -, m, z, a⟩ := exists_copies_three N Z A
  exact ⟨_, _, _, k.inf (Class.finsetInf _ fun _ _ => k.perm_mem _ h) (Class.atLeast _ fun _ _ => k.perm_mem _ h'), inf_le_left, (hamming_eq c m z a n r).symm,
    by simp [← sys_pow_card c m a]⟩

@[simp] theorem hamming_perm (p) (N Z A : Ω.Sub Unit) (n r) : hamming (perm p N) (perm p Z) (perm p A) n r = hamming N Z A n r := by
  obtain ⟨g, T, c, -, m, z, a⟩ := exists_copies_three N Z A
  have c' : Copies ∅ (p '' T) fun i => g i * p⁻¹ := ⟨by simp, by simp, by simpa [Set.image_image] using c.pairwise⟩
  simp [hamming_eq c m z a, hamming_eq c' (On.image m p) (On.image z p) (On.image a p), perm_mul]

end RankTwoForms
