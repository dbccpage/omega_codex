import Gln.GaussianModel.SteinbergRankThree.Descent.Flat.Matrices.Average
import Gln.GaussianModel.SteinbergRankThree.Descent.Flat.Matrices.Pieces.Main
import Gln.GaussianModel.SteinbergRankThree.Descent.Flat.Matrices.SemistableExtensions
import Gln.GaussianModel.MaassForms.RichFields.UltraproductRepresentatives

namespace SteinbergRankThree.Descent.Matrices

open GaussianFoundations GaussianFoundations.Galois Maass Lin.Sub Equiv Filter Topology

variable {α ι κ : Type} [Finite α] [Finite ι] [Finite κ] {H R S P : Set Site}

structure Trial (H S P : Set Site) (g : α → Perm Site) (k : ι → Perm Site) : Prop where
  fix (i) : ∀ s ∈ H ∪ S, k i s = s
  copies : Copies H (S ∪ ⋃ i, k i '' P) g

section

variable {K F : Lin} [Tensor K] [Tensor F]

theorem rk_copies_copies (g : α → Perm Site) (k : ι → Perm Site) (X : F.Sub κ) (Y M) : rk (copies g (copies k X) ⊓ Y ⊓ pow _ M) =
    rk (copies (fun p : α × ι => g p.1 * k p.2) X ⊓ Y.reindex (prodAssoc ..).symm ⊓ pow _ M) := by
  rw [← rk_reindex (prodAssoc α ι κ).symm]; congr 1; ext; simp [copies, perm_mul]

variable [Complete K] [IsRich K] {e : SitedFieldEmbedding K F} {G : F.Sub κ} {a : ℝ}

theorem Inside.exists_average (h : Inside e S P a G) (s : S.Countable) (inf : S.Infinite) (p : P.Countable) (o : On (S ∪ P) G)
    {u : ℕ → Perm Site} (c : Copies P S u) (sub : ∀ l, u l '' S ⊆ R) (le : R ⊆ H) (off : Disjoint H S) (n : ℕ) [NeZero n] :
    ∃ (M : F.Sub Unit) (X : K.Sub κ), M ≠ ⊥ ∧ On R M ∧ On (R ∪ (S ∪ P)) X ∧ Stable P a 0 X ∧
      ∀ ⦃α ι : Type⦄ [Finite α] [Finite ι] ⦃g : α → _⦄ ⦃k : ι → _⦄ ⦃Y⦄, Trial H S P g k → Nat.card α ≤ n → On (⋃ a, g a '' S)ᶜ Y → On Hᶜ Y →
        (1 - (n : ℝ)⁻¹ * Nat.card α) ^ Nat.card α * (rk M * rk (copies g (copies k G) ⊓ Y)) ≤ rk (copies g (copies k (e X)) ⊓ Y ⊓ M.pow _) := by
  obtain ⟨M, X, ne, m, x, st, h⟩ := h
  have d := c.disjoint.symm
  obtain ⟨Q, unif, q⟩ : ∃ Q : Partition K (Fin n), (∀ l, rk (Q l) = (n : ℝ)⁻¹) ∧ Q.In (On S) := by
    obtain ⟨Q, unif, -⟩ := (rich_top (Ω := K)).packings.exists_uniform (Fin n) s
    obtain ⟨T, t, q⟩ := Q.exists_on
    obtain ⟨f, i⟩ := Set.countable_iff_exists_injOn.1 t
    obtain ⟨g, k⟩ := Site.exists_extend t ((Subtype.val_injective.comp inf.natEmbedding.injective).comp_injOn i)
    exact ⟨_, by simp [unif], (q.copy g).subset (Set.image_subset_iff.2 fun s h => by simp [k s h])⟩
  have x' (l) : On (u l '' S ∪ P) (perm (u l) X) := by simpa only [Set.image_union, Site.image_of_fix (c.fix l)] using On.image x (u l)
  refine ⟨Finset.univ.inf fun l : Fin n => perm (u l) M, Q.mix fun l => perm (u l) X,
    finsetInf_ne_bot (c.comp Fin.val_injective).pairwise (fun _ => On.image m _) (fun _ => by rwa [Ne, ← rk_eq_zero, Emb.rk_eq, rk_eq_zero]) _,
    Class.finsetInf _ fun l _ => On.mono (On.image m _) (sub l), (q.subset (by sites)).mix fun l => by sites [x' l, sub l], ?_, ?_⟩
  · simpa using Stable.mix p (q.subset d.subset_compl_right) (fun l : Fin n => q.off (by sites [x' l, sub l])) fun l => st.perm (c.fix l)
  intro α ι _ _ g k Y t few y y'
  have fix (i s) (h : s ∈ S) := t.fix i s (.inr h)
  have p' : (⋃ i, k i '' P).Countable := Set.countable_iUnion fun _ => p.image _
  have d' : Disjoint S (⋃ i, k i '' P) := Set.disjoint_iUnion_right.2 fun i =>
    Site.image_of_fix (fix i) ▸ Set.disjoint_image_of_injective (k i).injective d
  have on' {S} {X : F.Sub κ} (h : On (S ∪ P) X) (f : ∀ i, ∀ s ∈ S, k i s = s) : On (S ∪ ⋃ i, k i '' P) (copies k X) :=
    Class.pi _ fun i => On.mono (On.copy h (f i)) (Set.union_subset_union_right _ (Set.subset_iUnion (k · '' P) i))
  have eq : copies k (e (Q.mix fun l => perm (u l) X)) = (Q.image e.toEmb).mix fun l => copies k (e (perm (u l) X)) := by
    simp only [copies, Partition.mix_pi, Q.map_mix e.toEmb, (q.emb e).perm_mix (fix _)]
  refine eq ▸ rk_copies_mix (H := fun l : Fin n => u l '' S) (q.emb e) (by positivity) (by simpa using unif) d' t.copies.disjoint (fun l => (sub l).trans le)
    (c.comp Fin.val_injective).pairwise (on' o fix) (fun l => On.image m _) (fun l => on' (e.on (x' l)) fun i s h => t.fix i s (.inl (le (sub l h))))
    (fun l => ?_) t.copies (inv_mul_le_one_of_le₀ (mod_cast few) n.cast_nonneg) y y'
  obtain ⟨v, a, b⟩ := Site.exists_glue₂ s p' (u l) 1 d' (by simpa using t.copies.disjoint.mono ((sub l).trans le) Set.subset_union_right)
  convert Under.move (fun _ => h fix) s p' d' (g := v) b m (on' (e.on x) fix) using 1
  · rw [Set.image_congr a]
  · exact (On.congr m a).symm
  simp only [copies, Lax.map_pi, SitedFieldEmbedding.map_perm, ← perm_mul]
  refine congrArg _ (funext fun i => On.congr (e.on x) fun s h => h.elim (fun h => ?_) fun h => ?_)
  · simp [fix i s h, a s h, t.fix i _ (.inl (le (sub l ⟨s, h, rfl⟩)))]
  · simp [c.fix l s h, b _ (Set.mem_iUnion.2 ⟨i, s, h, rfl⟩)]

theorem Trial.one (d : Disjoint H (S ∪ P)) {g : α → Perm Site} (f : ∀ a, ∀ s ∈ H, g a s = s)
    (p : Pairwise fun a b => Disjoint (g a '' (S ∪ P)) (g b '' (S ∪ P))) : Trial H S P g fun _ : ι => 1 :=
  ⟨by simp, Copies.mono ⟨f, d, p⟩ le_rfl (Set.union_subset_union_right _ (by simp))⟩

end

variable {I : Type} {K F : I → Lin} [∀ i, Tensor (K i)] [∀ i, Complete (K i)] [∀ i, IsRich (K i)] [∀ i, Tensor (F i)] [∀ i, Complete (F i)]
  [∀ i, IsRich (F i)] {𝒰 : Ultrafilter I} [Unbounded (𝒰 : Filter I)] {e : ∀ i, SitedFieldEmbedding (K i) (F i)} {G : ∀ i, (F i).Sub κ}

theorem exists_alike (s : S.Countable) (inf : S.Infinite) (p : P.Countable) (d : Disjoint S P) (o : ∀ i, On (S ∪ P) (G i))
    (h : ∀ ε > 0, ∀ᶠ i in 𝒰, Inside (e i) S P (rk (ulim 𝒰 G) + ε) (G i)) (r : R.Countable) :
    ∃ (H : Set Site) (Z : ∀ i, (K i).Sub κ) (B : ∀ i, (F i).Sub κ), H.Countable ∧ Disjoint H (S ∪ P) ∧ Disjoint H R ∧
      (∀ i, On (H ∪ (S ∪ P)) (Z i)) ∧ (∀ i, On (H ∪ (S ∪ P)) (B i)) ∧
      (∀ δ > 0, ∀ᶠ i in 𝒰, Alike (e i) H δ (Z i) (B i) ∧ Stable P (rk (ulim 𝒰 G)) δ (Z i)) ∧
      ∀ ⦃α ι : Type⦄ [Finite α] [Finite ι] ⦃g : α → _⦄ ⦃k : ι → _⦄ ⦃Y⦄, Trial H S P g k → On (⋃ a, g a '' S)ᶜ Y → On Hᶜ Y →
        rk (copies g (copies k (ulim 𝒰 G)) ⊓ Y) ≤ rk (copies g (copies k (ulim 𝒰 B)) ⊓ Y) := by
  have := HasLim.of_on (s.union p) o
  obtain ⟨u, c, new⟩ := exists_copies ℕ p s ((s.union p).union r) d.symm
  obtain ⟨off, off'⟩ := Set.disjoint_union_right.1 (Set.disjoint_iUnion_right.2 new).symm
  have count : (⋃ l, u l '' S).Countable := Set.countable_iUnion fun _ => s.image _
  have room : ((⋃ l, u l '' S) \ ⋃ l : ℕ, u l.succ '' S).Infinite := (inf.image (u 0).injective.injOn).mono <|
    Set.subset_sdiff.2 ⟨Set.subset_iUnion (u · '' S) 0, Set.disjoint_iUnion_right.2 fun l => c.pairwise l.succ_ne_zero.symm⟩
  have le : ⋃ l : ℕ, u l.succ '' S ⊆ ⋃ l, u l '' S := Set.iUnion_subset fun _ => Set.subset_iUnion (u · '' S) _
  generalize ⋃ l, u l '' S = H at *
  have _ (i : I) : Nonempty {x : (K i).Sub κ × (F i).Sub κ // On (H ∪ (S ∪ P)) x.1 ∧ On (H ∪ (S ∪ P)) x.2} := ⟨⟨(⊤, ⊤), by simp⟩⟩
  have small (m : ℕ) : Tendsto (fun n : ℕ => (1 - (n : ℝ)⁻¹ * m) ^ m) atTop (𝓝 1) := by
    simpa using (((tendsto_inv_atTop_nhds_zero_nat (𝕜 := ℝ)).mul_const (m : ℝ)).const_sub 1).pow m
  obtain ⟨x, k⟩ := exists_diagonal_pos (l := (𝒰 : Filter I)) (A := fun i => {x : (K i).Sub κ × (F i).Sub κ // On (H ∪ (S ∪ P)) x.1 ∧ On (H ∪ (S ∪ P)) x.2})
    (p := fun δ i x => (Alike (e i) H δ x.1.1 x.1.2 ∧ Stable P (rk (ulim 𝒰 G)) δ x.1.1) ∧
      ∀ ⦃α ι : Type⦄ [Finite α] [Finite ι] ⦃g : α → _⦄ ⦃k : ι → _⦄ ⦃Y⦄, Trial H S P g k → Nat.card α ≤ δ⁻¹ → On (⋃ a, g a '' S)ᶜ Y → On Hᶜ Y →
        (1 - δ) * rk (copies g (copies k (G i)) ⊓ Y) ≤ rk (copies g (copies k x.1.2) ⊓ Y) + δ * Nat.card (α × ι)) (fun δ pos => by
      obtain ⟨ε, e0, pieces⟩ := exists_pieces κ (half_pos pos)
      obtain ⟨η, n0, l⟩ := exists_between (lt_min e0 (half_pos pos))
      rw [lt_min_iff] at l
      obtain ⟨n, ne, big, near, close⟩ := ((eventually_ge_atTop 1).and <| (eventually_ge_atTop ⌊δ⁻¹⌋₊).and <| (((small 1).mul_const (rk (ulim 𝒰 G))).eventually_const_lt
        (u := rk (ulim 𝒰 G) + η - ε) (by linarith)).and <| (Set.finite_Iic ⌊δ⁻¹⌋₊).eventually_all.2 fun m _ =>
          (small m).eventually_const_le (sub_lt_self 1 pos)).exists
      have : NeZero n := .of_pos ne
      filter_upwards [h η n0, ((tendsto_rk_ultralimit 𝒰 G).const_mul _).eventually_const_le near] with i h near
      obtain ⟨M, X, m0, m, x, st, test⟩ := h.exists_average s inf p (o i) (c.comp Nat.succ_injective) (Set.subset_iUnion (fun l : ℕ => u l.succ '' S)) le
        (off.mono_right Set.subset_union_left) n
      have m1 : 0 < rk M := (rk_nonneg _).lt_of_ne' (by simpa)
      obtain ⟨Z, B, z, b, al, st, up⟩ := pieces (e i) count le room (s.union p) off Set.subset_union_right m0 m x st (by
        have t := test (α := Unit) (ι := Unit) (g := fun _ => 1) (Y := ⊤) (.one off (by simp) Subsingleton.pairwise) (by simpa) (by simp) (by simp)
        rw [show _ ⊓ ⊤ ⊓ M.pow _ = ((e i X ⊓ M.pow κ).right Unit).right Unit by ext; simp [copies, Unique.forall_iff]] at t
        exact (mul_le_mul_of_nonneg_right near m1.le).trans (by simpa [copies, mul_assoc, mul_comm (rk M)] using t))
      refine ⟨⟨(Z, B), z, b⟩, ⟨fun _ _ _ _ f y => (al f y).trans (by gcongr; linarith), fun B b => (st b).trans (by nlinarith [rk_le_one B])⟩,
        fun α ι _ _ g k Y t few y y' => ?_⟩
      have v := rk_copies_copies g k B Y ⊤
      have w := (test t ((Nat.le_floor few).trans big) y y').trans ((rk_copies_copies ..).trans_le
        (up (fun a s h => by simp [t.fix _ s (.inl h), t.copies.fix _ s h]) (Class.reindex _ y')))
      simp only [pow_top, inf_top_eq] at v
      rw [mul_left_comm, mul_le_mul_iff_right₀ m1, ← v] at w
      exact (mul_le_mul_of_nonneg_right (close _ (Nat.le_floor few)) (rk_nonneg _)).trans (w.trans (by gcongr; linarith))) (by
      rintro ε δ i x pos l ⟨⟨al, st⟩, up⟩
      refine ⟨⟨fun _ _ _ _ f y => (al f y).trans (by gcongr), st.mono le_rfl l⟩, fun α ι _ _ g k Y t few y y' => ?_⟩
      exact le_trans (mul_le_mul_of_nonneg_right (by linarith) (rk_nonneg _)) ((up t (few.trans (by gcongr)) y y').trans (by gcongr)))
  have := HasLim.of_on (count.union (s.union p)) fun i => (x i).2.2
  refine ⟨H, _, _, count, off, off', fun i => (x i).2.1, fun i => (x i).2.2, fun δ pos => (k δ pos).mono fun _ h => h.1, fun α ι _ _ g j Y t y y' => ?_⟩
  obtain ⟨Y, _, q, rfl⟩ := exists_ultralimit_on (On.inter y y')
  have lim (X : ∀ i, (F i).Sub κ) [HasLim X] : Tendsto (fun i => rk (copies g (copies j (X i)) ⊓ Y i)) 𝒰 (𝓝 (rk (copies g (copies j (ulim 𝒰 X)) ⊓ ulim 𝒰 Y))) := by
    simpa [copies] using tendsto_rk_ultralimit 𝒰 fun i => (pi fun a => perm (g a) (pi fun b => perm (j b) (X i))) ⊓ Y i
  have z : Tendsto id (𝓝[>] (0 : ℝ)) (𝓝 0) := nhdsWithin_le_nhds
  simpa using le_of_tendsto_of_tendsto ((z.const_sub 1).mul_const (rk (copies g (copies j (ulim 𝒰 G)) ⊓ ulim 𝒰 Y)))
    ((z.mul_const (Nat.card (α × ι) : ℝ)).const_add (rk (copies g (copies j (ulim 𝒰 fun i => (x i).1.2)) ⊓ ulim 𝒰 Y))) (by
    filter_upwards [self_mem_nhdsWithin, tendsto_inv_nhdsGT_zero.eventually_ge_atTop (Nat.card α : ℝ)] with δ pos few
    exact le_of_tendsto_of_tendsto ((lim G).const_mul _) ((lim _).add_const _)
      ((k δ pos).mono fun i h => h.2 t few (On.mono (q i) Set.inter_subset_left) (On.mono (q i) Set.inter_subset_right)))

end SteinbergRankThree.Descent.Matrices
