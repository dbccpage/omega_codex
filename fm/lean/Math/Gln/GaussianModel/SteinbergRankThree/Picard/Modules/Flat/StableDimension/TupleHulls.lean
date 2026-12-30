import Gln.GaussianModel.SteinbergRankThree.Picard.Modules.Flat.StableDimension.Defs
import Gln.GaussianModel.SteinbergRankThree.GaussPoints.Multiplicity.Eigenvalues.Sections.Relations

namespace SteinbergRankThree.Hodge

open GaussianFoundations GaussianFoundations.Galois Lin.Sub Maass

variable {Ω : Lin} [Tensor Ω] {k F : SubField Ω} {ι β α : Type} [Finite ι] [Finite β] [Fintype α] {N N' A A' K : Ω.Sub ι} {U C : Ω.Sub β}
  {P B : Ω.Sub Unit} {S : Set Site} {Λ : ℝ} {f : Ω.Map ι β} {M : Sys Ω}

namespace Dims

theorem exists_beside (M : Sys Ω) (c : S.Countable) : ∃ P B, On Sᶜ P ∧ On Sᶜ B ∧ sys P B = M :=
  let ⟨P, B, _, _, _, _, _, e⟩ := M.exists_off c; ⟨P, B, by sites, by sites, e⟩

theorem le_image_inf_pow (o : On S f.graph) (n : On S N) (p : On Sᶜ P) : f.image N ⊓ P.pow β ≤ f.image (N ⊓ P.pow ι) := by
  rintro y ⟨h, m⟩
  obtain ⟨x, i, rfl⟩ := Lin.Map.mem_image.1 h
  have w : Sum.elim x (f x) ∈ N.comap .fst := by simpa using i
  obtain ⟨z, ⟨⟨g, a⟩, b⟩, e⟩ := (map_inf_pow (X := f.graph ⊓ N.comap .fst) (Q := P) (by sites) .snd).ge
    ⟨⟨Sum.elim x (f x), ⟨Lin.Map.mem_graph.2 rfl, w⟩, by simp⟩, m⟩
  exact Lin.Map.mem_image.2 ⟨fun i => z (.inl i), ⟨by simpa using a, mem_pow.2 fun i => mem_pow.1 b (.inl i)⟩, by
    have g := Lin.Map.mem_graph.1 g
    simp_all⟩

theorem rawHull_image_le (c : k f.graph) (l : 0 ≤ Λ) (n : U ≤ f.image N) (a : f.image A ≤ C) : rawHull k Λ U C ≤ rawHull k Λ N A :=
  le_rawHull fun K m => by
    grw [unnormalisedHull_mono l le_rfl n a, rawHull_le l (Class.HasMap.image (P := k.toClass) c m), f.excess_image_le₄, f.excess_image_le₄]

theorem rawHull_chain (c : k f.graph) (l : 0 ≤ Λ) (i : K ≤ N ⊓ f.ker) (n : U ≤ f.image N) (a : f.image A ≤ C) :
    rawHull k Λ K A + rawHull k Λ U C ≤ rawHull k Λ N A :=
  (add_le_add (unnormalisedHull_mono l le_rfl i le_rfl) (rawHull_image_le c l n (Lin.Map.image_le_iff.2 (sup_le (Lin.Map.image_le_iff.1 a)
    (f.preimage_mono bot_le))))).trans (unnormalisedHull_inf_add_quot (Class.HasMap.preimage (P := k.toClass) c k.bot) l N A)

theorem excess_pow_le_mul (n : On S N) (a : On S A) (p : On Sᶜ P) (b : On Sᶜ B) : exc (N ⊓ P.pow ι) (A ⊔ B.pow ι) ≤ exc N A * exc P B := by
  have e {ι : Type} [Finite ι] (X Y : Ω.Sub ι) : exc X Y = rk X - rk (X ⊓ Y) := by unfold exc; linarith [rk_sup_add_inf X Y]
  have h := rk_sup_add_inf (N ⊓ A ⊓ P.pow ι) (N ⊓ (P ⊓ B).pow ι)
  have l := rk_mono (show N ⊓ A ⊓ P.pow ι ⊔ N ⊓ (P ⊓ B).pow ι ≤ N ⊓ P.pow ι ⊓ (A ⊔ B.pow ι) by rw [pow_inf]; order)
  rw [show N ⊓ A ⊓ P.pow ι ⊓ (N ⊓ (P ⊓ B).pow ι) = N ⊓ A ⊓ (P ⊓ B).pow ι by rw [pow_inf]; order] at h
  iterate 3 rw [rk_inf_pow (by sites)] at h
  rw [e, e, e, rk_inf_pow ⟨S, n, p⟩]; linarith

end Dims

open Dims

theorem rawWith_eq (n : On S N) (a : On S A) (p : On Sᶜ P) (b : On Sᶜ B) :
    rawWith k Λ N A (sys P B) = rawHull k Λ (N ⊓ P.pow ι) (A ⊔ B.pow ι) / exc P B := by
  have h := Classical.epsilon_spec (p := fun q : Ω.Sub Unit × Ω.Sub Unit => sys q.1 q.2 = sys P B ∧ ∃ S, On S N ∧ On S A ∧ On Sᶜ q.1 ∧ On Sᶜ q.2)
    ⟨(P, B), rfl, S, n, a, p, b⟩
  rw [rawWith, Sys.rank_sys]; congr 1
  generalize Classical.epsilon (α := Ω.Sub Unit × Ω.Sub Unit) _ = q at h
  obtain ⟨P', B'⟩ := q
  obtain ⟨e, S', n', a', p', b'⟩ := h
  dsimp only at *
  obtain ⟨g, rfl, rfl⟩ := sys_eq_iff.1 e.symm
  rw [on_perm] at p' b'
  obtain ⟨T, l, t, o⟩ := On.exists_countable_family (S := S) (X := ![N, A]) (by simp [n, a])
  obtain ⟨T', l', t', o'⟩ := On.exists_countable_family (S := Sᶜ) (X := ![P, B]) (by simp [p, b])
  obtain ⟨u, x, y⟩ := Site.exists_glue₂ (S := T ∩ S') (T := T' ∩ g ⁻¹' S'ᶜ) (t.mono Set.inter_subset_left) (t'.mono Set.inter_subset_left) 1 g
    ((disjoint_compl_right.mono l l').mono Set.inter_subset_left Set.inter_subset_left)
    ((disjoint_compl_right (a := S')).mono (Set.image_subset_iff.2 Set.inter_subset_right) (Set.image_subset_iff.2 Set.inter_subset_right))
  simp only [Fin.forall_fin_two, Matrix.cons_val] at o o'
  rw [← unnormalisedHull_perm u Λ (N ⊓ P.pow ι)]
  simp [On.congr (On.inter o.1 n') x, On.congr (On.inter o.2 a') x, On.congr (On.inter o'.1 p') y, On.congr (On.inter o'.2 b') y]

theorem rawWith_mono (l : 0 ≤ Λ) (n : N' ≤ N) : rawWith k Λ N' A M ≤ rawWith k Λ N A M := by
  obtain ⟨S, c, o⟩ := exists_on_family ![N, N', A]
  obtain ⟨P, B, p, b, rfl⟩ := exists_beside M c
  rw [rawWith_eq (N := N) (A := A) (o 0) (o 2) p b, rawWith_eq (N := N') (A := A) (o 1) (o 2) p b]
  gcongr; exact exc_nonneg ..

theorem rawWith_inf (l : 0 ≤ Λ) (n : k N) (m : k M.source) : rawWith k Λ N (N ⊓ A) M = rawWith k Λ N A M := by
  obtain ⟨S, c, o⟩ := exists_on_family ![N, A]
  have x : On S N := o 0; have a : On S A := o 1; clear o
  obtain ⟨P, B, p, b, rfl⟩ := exists_beside M c
  rw [Sys.source_mem_sys] at m
  rw [rawWith_eq x a p b, rawWith_eq x (Class.inf _ x a) p b]
  have e : N ⊓ P.pow ι ⊓ (N ⊓ A ⊔ B.pow ι) = N ⊓ P.pow ι ⊓ (A ⊔ B.pow ι) := by rw [inf_sup_pow ⟨S, x, b⟩ ⟨S, a, b⟩]; order
  rw [unnormalisedHull_congr (k.inf n (k.pow m)) l e]

theorem rawWith_submodular (l : 0 ≤ Λ) : rawWith k Λ (N ⊔ N') A M + rawWith k Λ (N ⊓ N') A M ≤ rawWith k Λ N A M + rawWith k Λ N' A M := by
  obtain ⟨S, c, o⟩ := exists_on_family ![N, N', A]
  have n : On S N := o 0; have n' : On S N' := o 1; have a : On S A := o 2; clear o
  obtain ⟨P, B, p, b, rfl⟩ := exists_beside M c
  rw [rawWith_eq n a p b, rawWith_eq n' a p b, rawWith_eq (by sites) a p b, rawWith_eq (by sites) a p b, ← add_div, ← add_div,
    sup_inf_pow (by sites) (by sites), inf_inf_distrib_right]
  exact div_le_div_of_nonneg_right (by simpa only [sup_idem, inf_idem] using unnormalisedHull_submodular l _ (A ⊔ B.pow ι) _ (A ⊔ B.pow ι)) (exc_nonneg ..)

theorem rawWith_chain (c : k f.graph) (l : 0 ≤ Λ) (le : f.image A ≤ C) :
    rawWith k Λ (N ⊓ f.ker) A M + rawWith k Λ (f.image N) C M ≤ rawWith k Λ N A M := by
  obtain ⟨S, s, n, a, g, e⟩ : ∃ S : Set Site, S.Countable ∧ On S N ∧ On S A ∧ On S f.graph ∧ On S C := by
    obtain ⟨_, a, _⟩ := exists_on N; obtain ⟨_, b, _⟩ := exists_on A; obtain ⟨_, c, _⟩ := exists_on f.graph; obtain ⟨_, d, _⟩ := exists_on C
    exact ⟨_, (a.union b).union (c.union d), by sites, by sites, by sites, by sites⟩
  obtain ⟨P, B, p, b, rfl⟩ := exists_beside M s
  rw [rawWith_eq n a p b, rawWith_eq (Class.HasMap.image g n) e p b, rawWith_eq (Class.inf _ n (Class.HasMap.preimage g (Class.bot _))) a p b, ← add_div]
  exact div_le_div_of_nonneg_right (rawHull_chain c l (inf_right_comm ..).le (le_image_inf_pow g n p)
    ((f.image_sup ..).le.trans (sup_le_sup le (image_pow_le g b)))) (exc_nonneg ..)

theorem rawWith_chain' (c : k f.graph) (l : 0 ≤ Λ) (n : k N) (m : k M.source) (le : f.image (N ⊓ A) ≤ C) :
    rawWith k Λ (N ⊓ f.ker) A M + rawWith k Λ (f.image N) C M ≤ rawWith k Λ N A M := by
  have z : k (N ⊓ f.ker) := k.inf n (Class.HasMap.preimage (P := k.toClass) c k.bot)
  have h := rawWith_chain (N := N) (M := M) c l le
  rwa [rawWith_inf l n m, ← rawWith_inf l z m, ← inf_assoc, inf_eq_left.2 (inf_le_left (b := f.ker)), rawWith_inf l z m] at h

theorem rawWith_unit (N A : Ω.Sub Unit) (M : Sys Ω) : rawWith k Λ N A M = (sys N A * M).raw k Λ / M.rank := by
  obtain ⟨S, c, x, y⟩ := Sys.exists_sites N A
  obtain ⟨P, B, p, b, rfl⟩ := exists_beside M c
  simp [sys_mul x y p b, rawWith_eq x y p b]

theorem rawWith_mul (n : On S N) (a : On S A) (p : On Sᶜ P) (b : On Sᶜ B) (M : Sys Ω) :
    rawWith k Λ (N ⊓ P.pow ι) (A ⊔ B.pow ι) M / exc P B = rawWith k Λ N A (sys P B * M) := by
  obtain ⟨T, l, t, o⟩ := On.exists_countable_family (S := S) (X := ![N, A]) (by simp [n, a])
  obtain ⟨T', l', t', o'⟩ := On.exists_countable_family (S := Sᶜ) (X := ![P, B]) (by simp [p, b])
  replace n : On T N := o 0; replace a : On T A := o 1; replace p : On T' P := o' 0; replace b : On T' B := o' 1
  have d := disjoint_compl_right.mono l l'
  clear o o' l l'
  obtain ⟨Q, C, q, c, rfl⟩ := exists_beside M (t.union t')
  rw [rawWith_eq (by sites) (by sites) q c, sys_mul p b (by sites) (by sites), rawWith_eq n a (by sites) (by sites),
    excess_inf_sup_of_on_compl₂ p b (by sites) (by sites), div_div, mul_comm]
  simp [inf_assoc, sup_assoc, pow_inf, pow_sup]

variable [Complete Ω]

theorem Dims.rawHull_prod (l : 0 ≤ Λ) (n : k N) (u : k U) : rawHull k Λ (N.prod U) (A.prod C) = rawHull k Λ N A + rawHull k Λ U C := by
  have a := isMinimiser n l A; have b := isMinimiser u l C
  apply le_antisymm
  · grw [rawHull_le l (k.prod a.mem b.mem), excess_prod₂, excess_prod₂, a.eq, b.eq]; linarith
  grw [← rawHull_chain (f := .ofMat .snd) (K := N.prod ⊥) (U := U) (C := C) (N := N.prod U) (Class.HasMap.ofMat (P := k.toClass) _) l]
  · gcongr ?_ + _; exact rawHull_image_le (f := .ofMat .fst) (Class.HasMap.ofMat (P := k.toClass) _) l (by simp) (by simp)
  · intro x; simp +contextual
  all_goals simp

theorem Dims.rawHull_pi {N A : α → Ω.Sub ι} (l : 0 ≤ Λ) (n : ∀ a, k (N a)) : rawHull k Λ (.pi N) (.pi A) = ∑ a, rawHull k Λ (N a) (A a) := by
  classical
  have h (a) := isMinimiser (n a) l (A a)
  apply le_antisymm
  · grw [rawHull_le l (k.pi fun a => (h a).mem), excess_pi₂, excess_pi₂]; simp [(h _).eq, Finset.sum_add_distrib, Finset.mul_sum]
  suffices ∀ s : Finset α, ∑ a ∈ s, rawHull k Λ (N a) (A a) ≤ rawHull k Λ (.pi fun a => if a ∈ s then N a else ⊥) (.pi A) by simpa using this .univ
  refine Finset.induction (unnormalisedHull_nonneg l) fun a s m i => ?_
  grw [Finset.sum_insert m, i, add_comm]
  refine rawHull_chain (f := .ofMat (.pull (a, ·))) (Class.HasMap.ofMat (P := k.toClass) _) l (fun x h => ⟨mem_pi.2 fun b => ?_, ?_⟩) (fun x h => ?_) ?_
  · have := mem_pi.1 h b
    split_ifs at this <;> simp_all
  · simpa [m] using mem_pi.1 h a
  · refine Lin.Map.mem_image.2 ⟨fun p => if p.1 = a then x p.2 else 0, mem_pi.2 fun b => ?_, by ext; simp⟩
    by_cases e : b = a
    exacts [by simpa [e], by simpa [e] using zero_mem _]
  · exact Lin.Map.image_le_iff.2 fun x h => by simpa using mem_pi.1 h a

theorem rawWith_prod (l : 0 ≤ Λ) (kn : k N) (ku : k U) (m : k M.source) : rawWith k Λ (N.prod U) (A.prod C) M = rawWith k Λ N A M + rawWith k Λ U C M := by
  obtain ⟨S, s, n, a, u, c⟩ : ∃ S : Set Site, S.Countable ∧ On S N ∧ On S A ∧ On S U ∧ On S C := by
    obtain ⟨_, a, _⟩ := exists_on N; obtain ⟨_, b, _⟩ := exists_on A; obtain ⟨_, c, _⟩ := exists_on U; obtain ⟨_, d, _⟩ := exists_on C
    exact ⟨_, (a.union b).union (c.union d), by sites, by sites, by sites, by sites⟩
  obtain ⟨P, B, p, b, rfl⟩ := exists_beside M s
  rw [Sys.source_mem_sys] at m
  have e (P : Ω.Sub Unit) : P.pow (ι ⊕ β) = (P.pow ι).prod (P.pow β) := by ext; simp
  rw [rawWith_eq n a p b, rawWith_eq u c p b, rawWith_eq (by sites) (by sites) p b, ← add_div, ← rawHull_prod l (by in_class) (by in_class), e, e]
  simp [prod_inf, prod_sup]

theorem rawWith_pi {N A : α → Ω.Sub ι} (l : 0 ≤ Λ) (kn : ∀ a, k (N a)) (m : k M.source) :
    rawWith k Λ (.pi N) (.pi A) M = ∑ a, rawWith k Λ (N a) (A a) M := by
  obtain ⟨S, s, o⟩ := exists_on_family (Sum.elim N A)
  have n (a) : On S (N a) := o (.inl a); have a (a) : On S (A a) := o (.inr a)
  obtain ⟨P, B, p, b, rfl⟩ := exists_beside M s
  rw [Sys.source_mem_sys] at m
  have e (P : Ω.Sub Unit) : P.pow (α × ι) = .pi fun _ : α => P.pow ι := by ext; simp
  simp only [rawWith_eq (n _) (a _) p b]
  rw [rawWith_eq (Class.pi _ n) (Class.pi _ a) p b, ← Finset.sum_div, ← rawHull_pi l fun a => k.inf (kn a) (by in_class), e, e]
  simp [pi_inf, pi_sup]

variable (k F N A) in
structure Packed (X : Sys Ω) : Prop where
  source : k X.source
  kernel : F X.kernel
  rank : exc N A = Nat.card ι * X.rank
  hull {M : Sys Ω} {Λ : ℝ} : M.Over k ⊤ → 0 ≤ Λ → rawWith k Λ N A M = exc N A * (X * M).hull k Λ

theorem packed_sys {N A : Ω.Sub Unit} (n : k N) (a : F A) : Packed k F N A (sys N A) :=
  ⟨by simpa, by simpa, by simp, fun m l => by rw [Sys.excess_mul_hull_mul n m l, rawWith_unit]⟩

theorem exists_packed (r : k.Rich) (i : k ≤ F) (n' : k N') (n : k N) (a : F A) (le : N' ≤ N) :
    ∃ X' X, Packed k F N' A X' ∧ Packed k F N A X ∧ X'.IsSub k X := by
  cases isEmpty_or_nonempty ι
  · have z (N A : Ω.Sub ι) : N ≤ A := fun x _ => Subsingleton.elim 0 x ▸ zero_mem A
    have h (N : Ω.Sub ι) : Packed k F N A 1 := ⟨(Sys.Over.one (F := F)).source, (Sys.Over.one (k := k)).kernel, by simp [z], fun _ l => by
      rw [rawWith, le_bot_iff.1 (z (N ⊓ _) ⊥), unnormalisedHull_eq_zero k.bot l (z ..), excess_eq_zero₂.2 (z N A)]; simp⟩
    exact ⟨1, 1, h _, h _, .refl (h N).source⟩
  obtain ⟨S, c, o⟩ := exists_on_family ![N', N, A]
  obtain ⟨Φ, p, m, f⟩ : ∃ Φ : Ω.Sub (ι ⊕ Unit), IsPacking Φ ∧ k Φ ∧ On Sᶜ Φ := by
    obtain ⟨Φ, p, m⟩ := r.packings ι
    obtain ⟨g, -, o⟩ := exists_perm_off c (Class.top (ι := Unit) _) Φ
    exact ⟨_, p.perm g, k.perm_mem g m, o⟩
  obtain ⟨T, s, t, f⟩ := On.exists_countable f
  have y : On S A := o 2
  have h {N : Ω.Sub ι} (n : k N) (x : On S N) : Packed k F N A (sys (pack Φ N) (pack Φ A)) := by
    have e : exc N A = Nat.card ι * exc (pack Φ N) (pack Φ A) := by
      rw [p.excess_pack_eq_div_card (by sites) (by sites), mul_div_cancel₀ _ (by simpa using (Nat.card_pos (α := ι)).ne')]
    refine ⟨by simpa using k.pack m n, by simpa using F.pack (i m) a, by simpa, fun {M Λ} v l => ?_⟩
    obtain ⟨P, B, u, b, rfl⟩ := exists_beside M (c.union t)
    have := Sys.source_mem_sys.1 v.source
    rw [e, mul_assoc, Sys.excess_mul_hull_mul (k.pack m n) v l, sys_mul (by sites) (by sites) u b, rawWith_eq x y (by sites) (by sites),
      Gauss.Sections.rawHull_pack p m (by in_class) (by sites) (by sites) l, p.packs.pack_inf_pow (by sites), 
      p.packs.pack_sup (by unfold packBase; sites) (by unfold packBase; sites), p.packs.pack_pow (by sites)]
    simp [mul_div_assoc]
  exact ⟨_, _, h n' (o 0), h n (o 1), Sys.isSub_sys (k.pack m n') (by gcongr) _⟩

theorem le_rawHull_pow (r : k.Rich) (l : 0 ≤ Λ) (kn : k N) (kp : k P) (n : On S N) (a : On S A) (p : On Sᶜ P) (b : On Sᶜ B) :
    rawHull k Λ N A * exc P B ≤ rawHull k Λ (N ⊓ P.pow ι) (A ⊔ B.pow ι) := by
  obtain z | z := (exc_nonneg P B).eq_or_lt
  · simpa [← z] using unnormalisedHull_nonneg l
  obtain ⟨-, X, -, x, -⟩ := exists_packed (F := ⊤) (A := A) r le_top kn kn trivial le_rfl
  have o : (sys P B).Over k ⊤ := ⟨by simpa, trivial, by simpa⟩
  have e := x.hull .one l
  rw [Sys.one_def, rawWith_eq n a (Class.top _) (Class.bot _), ← Sys.one_def] at e
  grw [← le_div_iff₀ z, ← rawWith_eq n a p b, x.hull o l, ← Sys.hull_le_mul r x.source o l]
  exacts [by simpa using e.le, exc_nonneg ..]

end SteinbergRankThree.Hodge
