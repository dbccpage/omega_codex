import Gln.GaussianModel.RankTwo.Foundations.Cuts.Basic
import Gln.GaussianModel.RankTwo.Foundations.Cuts.RankDecay

namespace RankTwoForms.Samp
open GaussianFoundations GaussianFoundations.Galois Maass Hulls Equiv Finset
variable {K : Lin} [Tensor K] {P : Type} {α : Type*} {X Y L V : Samp K P} {w : Weight P} {e : P → ℝ} {t η s : ℝ}
  {N : K.Sub Unit} {A : P → K.Sub Unit} [HasLim A]

theorem cuts_inf {T : α → Set Site} {M J : α → K.Sub Unit} {B : α → P → K.Sub Unit} [∀ a, HasLim (B a)] (d : Pairwise fun a b => Disjoint (T a) (T b))
    (v : ∀ a, sampledSystem₂ (M a) (B a) = V) (m : ∀ a, On (T a) (M a)) (b : ∀ a z, On (T a) (B a z)) (n : ∀ a, On (T a)ᶜ N) (k : ∀ a z, On (T a)ᶜ (A z))
    (j : ∀ a b, a ≠ b → On (T a)ᶜ (J b)) (l : ∀ a, J a ≤ M a) (p : 0 < V.size) (u : Finset α) :
    Cuts V #u (fun z => V.size ^ #u / V.size * ∑ a ∈ u, exc (N ⊓ J a) (A z ⊔ B a z)) (sampledSystem₂ N A) (sampledSystem₂ (N ⊓ u.inf J) A) := by
  classical
  have spec (u : Finset α) {C D : K.Sub Unit} (h : ∀ a ∈ u, On (T a)ᶜ C ∧ On (T a)ᶜ D) : exc (C ⊓ u.inf M) D = V.size ^ #u * exc C D := by
    induction u using Finset.induction with
    | empty => simp
    | insert a u i ih =>
      rw [forall_mem_insert] at h
      have o : On (T a)ᶜ (C ⊓ u.inf M) := Class.inf _ h.1.1 (Class.finsetInf _ fun c r => On.compl (m c) (d (ne_of_mem_of_not_mem r i).symm))
      rw [inf_insert, inf_comm (M a), ← inf_assoc, excess_inf_indep (On.indep_compl (m a) o).symm (On.indep_compl (m a) h.1.2).symm, ih h.2,
        card_insert_of_notMem i, ← v a, size_sampled]
      ring
  induction u using Finset.induction with
  | empty => simpa using Cuts.refl V _
  | insert a u i ih =>
    have ne {c} (r : c ∈ u) := ne_of_mem_of_not_mem r i
    have s := step_sampled_excess_sup (S := (T a)ᶜ) (B := B a) (Class.inf _ (n a) (Class.finsetInf _ fun c r => j a c (ne r).symm)) (k a) (by simpa using m a)
      (by simpa using b a) (inf_le_inf_left _ (l a))
    rw [v] at s
    rw [card_insert_of_notMem i, inf_insert, inf_comm (J a), ← inf_assoc]
    refine ih.succ s (by fun_prop) fun z => ?_
    have le : u.inf J ≤ u.inf M := inf_mono_fun fun c _ => l c
    grw [le, inf_right_comm, spec u fun c r => ⟨Class.inf _ (n c) (j c a (ne r)), Class.sup _ (k c z) (On.compl (b a z) (d (ne r)))⟩, sum_insert i]
    apply le_of_eq; field_simp; ring

section
variable {S T : Set Site} {g : α → Perm Site} {M J : K.Sub Unit} {B : P → K.Sub Unit} [HasLim B] (h : Copies S T g) (n : On S N) (a : ∀ z, On S (A z))
  (m : On T M) (b : ∀ z, On T (B z)) (j : On (S ∪ T) J) (l : J ≤ M) (p : 0 < rk M) (u : Finset α)
include h n a m b j l p

theorem cuts_cut : Cuts (sampledSystem₂ M B) #u (fun z => rk M ^ #u / rk M * (#u * exc (N ⊓ J) (A z ⊔ B z))) (sampledSystem₂ N A) (sampledSystem₂ (cut g J u N) A) := by
  have e c z : exc (N ⊓ perm (g c) J) (A z ⊔ perm (g c) (B z)) = exc (N ⊓ J) (A z ⊔ B z) := by
    rw [← (perm (g c)).excess_hom_eq (N ⊓ J), Hom.map_inf, Hom.map_sup, On.fixed n (h.fix c), On.fixed (a z) (h.fix c)]
  simpa [e, cut_eq] using cuts_inf (V := sampledSystem₂ M B) (N := N) (A := A) (M := fun c => perm (g c) M) (J := fun c => perm (g c) J) (B := fun c z => perm (g c) (B z))
    h.pairwise (by simp) (fun _ => On.image m _) (fun _ z => On.image (b z) _) (fun c => On.compl n (h.shared c).symm)
    (fun c z => On.compl (a z) (h.shared c).symm) (fun c d i => On.compl (On.copy j (h.fix d)) ((h.shared c).symm.union_right (h.pairwise i)))
    (by simp [l]) (by simpa) u

theorem cutsTo_cut (w : Weight P) :
    (sampledSystem₂ N A).CutsTo w (sampledSystem₂ M B) (#u / rk M) (w.share (fun z => A z ⊔ B z) (N ⊓ J)) (sampledSystem₂ (cut g J u N) A) (rk M ^ #u) := by
  simpa using (cuts_cut h n a m b j l p u).cutsTo (w := w) (t := #u / rk M) (η := w.share (fun z => A z ⊔ B z) (N ⊓ J))
    (by rw [size_sampled, div_mul_cancel₀ _ p.ne']) (by simp only [size_sampled, w.const_mul, w.share_def]; apply le_of_eq; field_simp) (by simpa) (by simp)

end

theorem IsSub.exists_cutsTo (h : L.IsSub (X * V)) (w : Weight P) (t : ℝ) (t0 : 0 ≤ t := by positivity) (p : 0 < V.size := by positivity) :
    ∃ Y s, X.CutsTo w V t (w L.rank) Y s ∧ s * X.size - Y.size ≤ s * ((t + V.size⁻¹) * ((X * V).size - L.size)) := by
  obtain ⟨N, A, S, s, -, n, a, -, rfl⟩ := X.exists_off Set.countable_empty
  obtain ⟨M, B, T, c, d, m, b, -, rfl⟩ := V.exists_off s
  have := HasLim.of_on s a; have := HasLim.of_on c b
  rw [sampled_mul_of_disjoint d n a m b] at h ⊢
  obtain ⟨J, l, rfl⟩ := isSub_iff.1 h
  obtain ⟨U, u, d', j⟩ := exists_on_union S J
  obtain ⟨g, h, -⟩ := exists_spare ℕ s (c.union u) Set.countable_empty (d.union_right d')
  replace j : On (S ∪ (T ∪ U)) J := by sites
  rw [size_sampled] at p
  have k := cutsTo_cut h.toCopies n a (On.inl m) (fun z => On.inl (b z)) j (le_inf_iff.1 l).2 p (range ⌈t * rk M⌉₊) w
  have r := h.le_excess_cut (On.inl m) j n (Class.bot _) (le_inf_iff.1 l).2 p (range ⌈t * rk M⌉₊)
  rw [inf_of_le_right (le_inf_iff.1 l).1] at k
  refine ⟨_, _, k.mono (by simpa [le_div_iff₀ p] using Nat.le_ceil _) (by simp), ?_⟩
  have i : ⌈t * rk M⌉₊ / rk M ≤ t + (rk M)⁻¹ := by grw [(Nat.ceil_lt_add_one (by positivity)).le]; apply le_of_eq; field_simp
  simp only [size_sampled, excess_bot₂, ← excess_of_ge₂ l, card_range] at r ⊢
  have := exc_nonneg (N ⊓ M) J
  linear_combination r + rk M ^ ⌈t * rk M⌉₊ * exc (N ⊓ M) J * i

theorem Cuts.specialise {n : ℕ} (h : Cuts V n e (sampledSystem₂ N A) Y) : ∃ C ≤ N, sampledSystem₂ C A = Y ∧ ∀ {K' : Lin} [Tensor K'] (x : Galois.Point K K'),
    Cuts (V.map x) n e (sampledSystem₂ (x N) fun z => x (A z)) (sampledSystem₂ (x C) fun z => x (A z)) := by
  generalize eq : sampledSystem₂ N A = X at h
  induction h with
  | zero i d p =>
    obtain ⟨C, l, rfl⟩ := isSub_iff.1 (eq ▸ i)
    exact ⟨C, l, rfl, fun x => .zero (isSub_sampled_of_le (x.mono l)) d p⟩
  | succ _ s d le ih =>
    obtain ⟨C, l, rfl, k⟩ := ih eq
    obtain ⟨S, c, n, a⟩ := exists_common_sites C A
    obtain ⟨M, B, T, t, j, m, b, i, rfl⟩ := V.exists_off c
    have := HasLim.of_on t b
    replace m := On.compl m j; replace b z := On.compl (b z) j
    obtain ⟨D, l', -, r, rfl⟩ := s.exists_off n a m b Set.countable_empty (by simp) (by simp) (by simp) (by simp)
    refine ⟨D, l'.trans (inf_le_left.trans l), rfl, fun x => (k x).succ ?_ d (by simpa only [size_map] using le)⟩
    rw [map_sampled_of_le x i]
    refine (step_sampled_excess_sup (x.on n) (fun z => x.on (a z)) (x.on m) (fun z => x.on (b z)) ((x.mono l').trans (x.inf_le ..))).mono (fun z => ?_) s.bdd
    rw [← x.map_sup_of_indep (On.indep_compl (a z) (b z))]; exact (x.excess_spec_le ..).trans (r z)

theorem CutsTo.specialise (h : (sampledSystem₂ N A).CutsTo w V t η Y s) : ∃ C ≤ N, sampledSystem₂ C A = Y ∧ ∀ {K' : Lin} [Tensor K'] (x : Galois.Point K K'),
    (sampledSystem₂ (x N) fun z => x (A z)).CutsTo w (V.map x) t η (sampledSystem₂ (x C) fun z => x (A z)) s := by
  obtain ⟨p, o, Q, k, e, q, r, c, b⟩ := h
  obtain ⟨S, d, n, a⟩ := exists_common_sites N A
  obtain ⟨M, m, rfl⟩ := q.exists_off d
  simp only [sampledSystem_mul n a m fun _ => Class.bot _, sup_bot_eq] at c
  obtain ⟨C, l, rfl, c'⟩ := c.specialise
  refine ⟨C, l.trans inf_le_left, rfl, fun x => ⟨by simpa, o, _, k, e, isNonzeroSpace_sampled_bot (x M), by simpa using r, ?_, by simpa using b⟩⟩
  simp only [sampledSystem_mul (x.on n) (fun z => x.on (a z)) (x.on m) fun _ => Class.bot _, sup_bot_eq]
  exact (c' x).isSub (isSub_sampled_of_le (x.inf_le ..)) (.refl _)

end RankTwoForms.Samp
