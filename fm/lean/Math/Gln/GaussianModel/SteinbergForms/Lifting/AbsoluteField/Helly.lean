import Gln.GaussianModel.SteinbergForms.Lifting.AbsoluteField.FiniteTests

noncomputable section

namespace SteinbergForms.Lifting.Field
open Topology Finset Nets IntegralOperators Scheme Filter CategoryTheory Limits RamanujanBound Degrees
open GaussianFoundations (Lin Tensor Site On rk exc)
open RankTwoForms (ValuedField)

structure Graded {α : Type} [Lattice α] (N : ℕ) (r : ℕ → α → Prop) : Prop where
  all {p : ℕ} (a : α) : N ≤ p → r p a
  inf {a b : α} : r 0 a → r 0 b → r 0 (a ⊔ b) → r 0 (a ⊓ b)
  sup {p : ℕ} {a b : α} : r 0 a → r 0 b → r (p + 1) (a ⊓ b) → r p (a ⊔ b)

theorem Graded.helly {α : Type} [DistribLattice α] {N r} (h : Graded N r) (s : Finset α) (base : ∀ t ⊆ s, ∀ z, #t ≤ N → r 0 (t.sup' z id)) :
    ∀ a ∈ latticeClosure (s : Set α), r 0 a := by
  classical
  induction s using Finset.strongInduction with | _ s ih
  replace ih t (l : t ⊂ s) := ih t l fun u k => base u (k.trans l.1)
  have mem {t u : Finset α} (l : t ⊆ u) z : t.sup' z id ∈ latticeClosure (u : Set α) :=
    isSublattice_latticeClosure.supClosed.finsetSup'_mem z fun _ m => subset_latticeClosure (l m)
  have key (u : Finset α) (z : u.Nonempty) : u ⊆ s → ∀ a p, N < p + #u →
      (∀ t ⊆ s, s \ u ⊆ t → ∀ b ∈ latticeClosure (t : Set α), a ⊓ b ∈ latticeClosure (t : Set α)) → r p (a ⊓ u.sup' z id) := by
    induction z using Finset.Nonempty.cons_induction with
    | singleton x => exact fun _ _ p l _ => h.all _ (by simpa using l)
    | cons x u n z k =>
      intro l a p lt c
      obtain ⟨xs, l⟩ := cons_subset.1 l
      obtain ⟨y, m⟩ := id z
      rw [sup'_cons z, inf_sup_left]
      refine h.sup (ih _ (erase_ssubset (l m)) _ (c _ (erase_subset ..) (by grind) _ (subset_latticeClosure (by grind))))
        (ih _ (erase_ssubset xs) _ (c _ (erase_subset ..) (by grind) _ (mem (by grind) z))) ?_
      rw [← inf_inf_distrib_left, ← inf_assoc]
      exact k l _ _ (by grind) fun t l le b m => inf_assoc a _ b ▸ c t l (by grind) _ (isSublattice_latticeClosure.infClosed (subset_latticeClosure (by grind)) m)
  have sup : ∀ a ∈ supClosure (s : Set α), r 0 a := by
    rintro _ ⟨t, z, l, rfl⟩
    obtain l | rfl := (coe_subset.1 l).ssubset_or_eq; exact ih t l _ (mem le_rfl z)
    refine (le_or_gt #t N).elim (base t le_rfl z) fun lt => inf_idem (t.sup' z id) ▸ key t z le_rfl _ 0 (by simpa) fun u l _ b m => ?_
    rwa [inf_eq_right.2 (latticeClosure_min (t := .Iic (t.sup' z id)) (fun _ m => le_sup' id (l m)) ⟨fun _ a _ => sup_le a, fun _ a _ _ => inf_le_of_left_le a⟩ m)]
  have inf (t : Finset α) (z : t.Nonempty) : ∀ f : α → α, (∀ a ∈ t, f a ∈ supClosure (s : Set α)) → r 0 (t.inf' z f) := by
    induction z using Finset.Nonempty.cons_induction with
    | singleton x => exact fun f m => sup _ (m x (by simp))
    | cons x t _ z k =>
      simp only [forall_mem_cons, inf'_cons z]
      exact fun f m => h.inf (sup _ m.1) (k f m.2) (inf'_sup_distrib_left z f _ ▸ k _ fun a n => supClosed_supClosure m.1 (m.2 a n))
  rw [← infClosure_supClosure]; rintro _ ⟨t, z, l, rfl⟩; exact inf t z id l

theorem Graded.helly_hom {α β : Type} [Lattice α] [Lattice β] {N r} (h : Graded N r) (f : LatticeHom α β) (congr : ∀ {p a b}, f a = f b → r p a → r p b)
    (s : Finset α) (L : Sublattice β) (sub : ∀ a ∈ s, f a ∈ L) (d : ∀ a ∈ L, ∀ b ∈ L, ∀ c ∈ L, a ⊓ (b ⊔ c) = a ⊓ b ⊔ a ⊓ c)
    (base : ∀ t ⊆ s, ∀ z, #t ≤ N → r 0 (t.sup' z id)) : ∀ a ∈ latticeClosure (s : Set α), r 0 a := by
  classical
  let M := (L.comap f).map f
  have le : M ≤ L := fun _ ⟨_, m, e⟩ => e ▸ m
  let _ : DistribLattice M := .ofInfSupLe fun a b c => (d a (le a.2) b (le b.2) c (le c.2)).le
  have g : Graded N fun p (b : M) => ∃ a, f a = b ∧ r p a := ⟨fun b l => b.2.imp fun a e => ⟨e.2, h.all a l⟩,
    fun ⟨_, e, a⟩ ⟨_, d, b⟩ ⟨_, k, c⟩ => ⟨_, by simp [e, d], h.inf a b (congr (by simp [e, d, k]) c)⟩,
    fun ⟨_, e, a⟩ ⟨_, d, b⟩ ⟨_, k, c⟩ => ⟨_, by simp [e, d], h.sup a b (congr (by simp [e, d, k]) c)⟩⟩
  let u (a : s) : M := ⟨f a, a, sub a a.2, rfl⟩
  have key := g.helly (univ.image u) fun t l z c => by
    obtain ⟨t, -, i, rfl⟩ := exists_subset_injOn_image_eq_of_surjOn (f := u) .univ t (by simpa [Set.SurjOn] using coe_subset.2 l)
    refine ⟨_, ?_, base (t.image (↑)) (by grind) (by simpa using z) (card_image_le.trans (card_image_of_injOn i ▸ c))⟩
    rw [map_finset_sup', ← Sublattice.subtype_apply, map_finset_sup']; simp; rfl
  intro a m
  obtain ⟨b, m, e⟩ := latticeClosure_min (t := f ⁻¹' (M.subtype '' latticeClosure (univ.image u : Finset M)))
    (fun a m => ⟨u ⟨a, m⟩, subset_latticeClosure (by simp), rfl⟩) ((isSublattice_latticeClosure.image _).preimage _) m
  exact (key b m).elim fun _ k => congr (k.1.trans e) k.2

theorem diff_comm {B J C : Type} [Ring B] [Algebra ℚ B] {A : Degrees B J} [SmallCategory C] [Abelian C] {M N : A.Mod C} (u : M ⟶ N) {n a} {x : Fin n → B}
    (h : A.IsChain a x) (j) : M.diff a x j ≫ biproduct.map (fun _ => u.app _) = biproduct.map (fun _ => u.app _) ≫ N.diff a x j := by
  obtain l | l := le_or_gt n j; exact (Koszul.isZero_face (by omega) _).eq_of_tgt ..
  ext; simp [Koszul.up_eq, Preadditive.sum_comp, Preadditive.comp_sum, fun i => u.comm (h.mem i l)]

theorem gap_le_add {B J C : Type} [Ring B] [Algebra ℚ B] {A : Degrees B J} [SmallCategory C] [Abelian C] [SemiLength C] {M N P : A.Mod C} {u : M ⟶ N} {v : N ⟶ P}
    (s : Mod.IsShort u v) {n a} {x : Fin n → B} (h : A.IsChain a x) (j) : gap (P.diff a x) j ≤ gap (N.diff a x) j + gap (M.diff a x) (j + 1) := by
  have comm {M N : A.Mod C} (u : M ⟶ N) := diff_comm u h
  have _ a : Mono (u.app a) := (s a).2.mono_f
  have _ a : Epi (v.app a) := (s a).2.epi_g
  have add j : len (⨁ fun _ : Koszul.Face n j => N.obj (a j)) = len (⨁ fun _ : Koszul.Face n j => M.obj (a j)) + len (⨁ fun _ : Koszul.Face n j => P.obj (a j)) := by
    simp [show len (N.obj (a j)) = _ from len_add _ (s (a j)).2]
  have cross j := rank_cross (N.diff_diff h j) (f := biproduct.map fun _ => u.app _) (g := biproduct.map fun _ => v.app _) (by ext; simp [(s _).1])
  simp only [← comm u, comm v, rank_comp_mono, rank_epi_comp, rank_of_epi (biproduct.map fun _ => v.app _)] at cross
  obtain _ | j := j <;> simp only [gap]
  exacts [by linarith [add 0, add 1, cross 0, rank_le_src (M.diff a x 0)], by linarith [add (j + 1), add (j + 1 + 1), cross j, cross (j + 1)]]

variable {n : ℕ} [NeZero n] {K : Lin} [Tensor K] [ValuedField K] {ι κ I : Type} {S T : Set Site} {𝒰 : Ultrafilter I} {x y z : ℝ}

theorem Action.Stable.isShort {B J : Type} [Ring B] [Algebra ℚ B] {A : Degrees B J} {σ : J → Type} [∀ a, Fintype (σ a)] {ρ : Action A σ (IntegralOperators K)} {P Q}
    (h : ρ.Stable P) (k : ρ.Stable Q) : Mod.IsShort (h.split k (generic K)) (h.join k (generic K)) := fun a => by
  have u := h.rank_join k (generic K) a
  have v := h.rank_split k (generic K) a
  rw [rk_compl_mul, rk_compl_mul, show exc ((P ⊔ Q) a) (P a) = exc (Q a) (P a) by simp [exc, sup_comm], sub_self, mul_zero] at u
  rw [rk_compl_mul, rk_compl_mul, show exc (P a) ((P ⊓ Q) a) = exc (P a) (Q a) by simp [GaussianFoundations.excess_eq_rank_sub_rank_inf₂], sub_self, mul_zero] at v
  exact ⟨congr($(h.split_join k _).app a), .mk' (exact_of_len_le (by dsimp only; rw [rank_of_mono]; linarith)) inferInstance
    ((epi_iff_rank _).2 ((rank_le_tgt _).antisymm (sub_nonpos.1 u)))⟩

namespace Factors
variable [Fintype ι] [DecidableEq ι] (R : Factors n K ι) (𝒰)

def submoduleSequences (I : Type) : Sublattice (I → Family K ι) := ⟨{P | ∀ i, R.Stable (P i)}, fun _ a _ b i => (a i).sup (b i), fun _ a _ b i => (a i).inf (b i)⟩

def Beyond (p : ℕ) (P : I → Family K ι) : Prop := ∀ (a : ι × Fin 2 → ℕ) k, ∀ j ≥ p,
  Tendsto (fun i => gap (((R.action.part (P i)).on (generic K)).diff (fun j => a + Pi.single k j) (R.nets.x k)) j) 𝒰 (𝓝 0)

variable {R 𝒰} {P Q : I → Family K ι}

theorem beyond_zero : R.Beyond 𝒰 0 P ↔ ∀ V, Tendsto (fun i => (R.action.part (P i)).defect V) 𝒰 (𝓝 0) := by
  refine ⟨fun h V => ?_, fun h a k j _ => squeeze_zero (fun _ => gap_nonneg (Mod.diff_diff _ (R.nets.isChain a k)) _) (fun _ => (Mod.gap_le' _ (R.nets.isChain a k) j).trans
    (homology_le_defect _ _ (mem_Iic.2 fun i => le_sup (f := a) (mem_univ i)) k)) (h (univ.sup a))⟩
  simp only [Action.defect, defect, Mod.homology_eq]
  iterate 3 apply tendsto_sum_zero; intro
  exact h _ _ _ (by simp)

theorem exists_has (s : ∀ i, R.Stable (P i)) (h : R.Beyond 𝒰 0 P) : ∃ x, R.Has 𝒰 P x := by
  obtain ⟨q⟩ := R.rat
  obtain ⟨D, E, deep, -⟩ := exists_deep R.nets (R.coords ·) q
  obtain ⟨V, k⟩ := exists_eventually (R.coords ·) q (isLong_total R.cuts)
  obtain ⟨c, b⟩ := Action.exists_bound R.nets K (R.coords ·) (totalBound n fun i => (R.get i).q)
  rw [beyond_zero] at h
  obtain ⟨x, -, t⟩ := (isCompact_closedBall (0 : ℝ) (totalBound n (fun i => (R.get i).q) * c + 2)).ultrafilter_le_nhds
    (𝒰.map fun i => (total R.cuts).number (R.action.part (P i)).depthRanks) <| tendsto_principal.2 <|
      (((h V).const_mul (2 * V : ℝ)).eventually_lt_const (u := 1) (by simp)).mono fun i lt => by
        obtain ⟨θ, e⟩ := (k (R.action.part (P i)) (R.small.restrict _) deep 1 one_pos).exists
        have := (total R.cuts).valid.abs_le (N := (R.action.part (P i)).on (E θ)) ((R.small.restrict _).tors (deep.torsion θ))
        grw [(b ..).1, deep.len_eq] at this
        rw [mem_closedBall_zero_iff, Real.norm_eq_abs, abs_le]; rw [abs_le] at this e; constructor <;> linarith
  exact ⟨x, s, fun _ => R.small.restrict _, h, t⟩

theorem beyond_congr {p} (s : ∀ i, R.Stable (P i)) (t : ∀ i, R.Stable (Q i)) (le : P ≤ Q) (near : ∀ a, Tendsto (fun i => exc (Q i a) (P i a)) 𝒰 (𝓝 0)) :
    R.Beyond 𝒰 p P ↔ R.Beyond 𝒰 p Q := forall₄_congr fun a k j _ => by
  have key {M N : I → R.nets.Mod (SteinbergRankThree.Picard.Slices.Subquot.Obj K)} (u : ∀ i, M i ⟶ N i) [∀ i, Mono (u i)] {a} {x : Fin n → _} (h : R.nets.degrees.IsChain a x)
      (e : ∀ a, Tendsto (fun i => len ((N i).obj a) - len ((M i).obj a)) 𝒰 (𝓝 0)) :
      Tendsto (fun i => gap ((N i).diff a x) j - gap ((M i).diff a x) j) 𝒰 (𝓝 0) := by
    have l j : Tendsto (fun i => len (⨁ fun _ : Koszul.Face n j => (N i).obj (a j)) - len (⨁ fun _ : Koszul.Face n j => (M i).obj (a j))) 𝒰 (𝓝 0) := by
      simp only [len_biproduct, ← sum_sub_distrib]; exact tendsto_sum_zero fun _ => e _
    have r j : Tendsto (fun i => rank ((N i).diff a x j) - rank ((M i).diff a x j)) 𝒰 (𝓝 0) := by
      have c i : rank ((M i).diff a x j) = rank (biproduct.map (fun _ => (u i).app _) ≫ (N i).diff a x j) := by
        rw [← rank_comp_mono _ (biproduct.map fun _ => (u i).app _), diff_comm _ h]
      refine squeeze_zero (fun i => sub_nonneg.2 ((c i).trans_le (rank_comp_le_right ..))) (fun i => ?_) (l j)
      have := rank_sylvester (biproduct.map fun _ => (u i).app _) ((N i).diff a x j)
      rw [rank_of_mono (biproduct.map _)] at this; linarith [c i]
    obtain _ | j := j <;> simp only [gap]
    · convert (l 0).sub (r 0) using 2 <;> ring
    convert ((l (j + 1)).sub (r j)).sub (r (j + 1)) using 2 <;> ring
  refine (tendsto_iff_of_dist (tendsto_zero_iff_norm_tendsto_zero.1 (key (fun i => (s i).action.incl (t i).action (generic K) (le i)) (R.nets.isChain a k) fun a =>
    squeeze_zero (fun i => sub_nonneg.2 (len_le_of_mono (((s i).action.incl (t i).action (generic K) (le i)).app a))) (fun i => ?_)
      (mul_zero (_ : ℝ) ▸ (near a).const_mul (Fintype.card (R.coords a) : ℝ))))).symm
  simpa only [rank_of_mono, rk_generic, range_proj, excess_of_le₂ (le i a)] using (s i).action.rank_incl (t i).action (generic K) (le i) a

theorem graded : Graded (n + 1) fun p (P : R.submoduleSequences I) => R.Beyond 𝒰 p P.1 where
  all P l a k j m := tendsto_const_nhds.congr fun i => (gap_nonneg (Mod.diff_diff _ (R.nets.isChain a k)) _).antisymm <| by
    obtain _ | j := j; omega
    rw [gap, len_of_isZero (Koszul.isZero_face (by omega) _)]; grw [← rank_nonneg, ← rank_nonneg]; simp
  inf {P Q} a b c := by
    obtain ⟨⟨x, a⟩, ⟨y, b⟩, z, c⟩ := And.intro (exists_has P.2 a) (And.intro (exists_has Q.2 b) (exists_has (P ⊔ Q).2 c))
    exact beyond_zero.2 ((a.inf_iff_sup (z := x + y - z) b).2 (by simpa using c)).out.defect
  sup {p P Q} a b c d k j l := by
    rw [beyond_zero] at a b
    refine squeeze_zero (fun _ => gap_nonneg (Mod.diff_diff _ (R.nets.isChain d k)) _) (fun i => ?_)
      (by simpa only [add_zero] using ((a (univ.sup d)).add (b (univ.sup d))).add (c d k (j + 1) (by omega)))
    exact (gap_le_add ((P.2 i).action.isShort (Q.2 i).action) (R.nets.isChain d k) j).trans (add_le_add ((Mod.gap_le' _ (R.nets.isChain d k) j).trans
      ((homology_le_defect _ _ (mem_Iic.2 fun i => le_sup (f := d) (mem_univ i)) k).trans
        (R.nets.defect_short _ (Mod.isShort_of (ShortComplex.Splitting.ofHasBinaryBiproduct _ _).shortExact)).2.1)) le_rfl)

end Factors
end SteinbergForms.Lifting.Field
