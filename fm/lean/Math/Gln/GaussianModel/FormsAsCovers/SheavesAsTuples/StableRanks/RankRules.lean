import Gln.GaussianModel.FormsAsCovers.SheavesAsTuples.StableRanks.Main

noncomputable section

namespace FormsAsCovers.Tuples
open GaussianFoundations GaussianFoundations.Laurent Lin.Sub Filter Topology Function
open GaussianFoundations.Galois (SitedFieldEmbedding)
open Stable

variable {k L : Lin} [Tensor k] [Complete k] [Products k] [Tensor L] [Complete L] [Products L] {M M' N : Mod k} {j : SitedFieldEmbedding k L} {P P' : L.Sub Unit}
  {f f' : Op k} {S T : Set Site} {ε : ℝ}

namespace Stable

theorem rk_img_off {a : Op L} (o : On S P) (l : Lies Sᶜ a) : rk (img a P) = ‖a‖ * rk P := by
  have o' : On Sᶜᶜ P := by rwa [compl_compl]
  rw [← top_inf_eq P, img_inf l (Class.top _) o', Stable.rk_inf (on_img l (Class.top _)) o']; simp

theorem excess_inf_le_mul {I X I' X' Z : L.Sub Unit} (i : On S I) (x : On S X) (i' : On Sᶜ I') (x' : On Sᶜ X') (a : X ⊓ I' ≤ Z) (b : I ⊓ X' ≤ Z) :
    exc (I ⊓ I') Z ≤ exc I X * exc I' X' := by
  have := rk_mono (show I ⊓ X ⊓ I' ⊔ I ⊓ (I' ⊓ X') ≤ I ⊓ I' ⊓ Z by order)
  have e := rk_sup_add_inf (I ⊓ X ⊓ I') (I ⊓ (I' ⊓ X'))
  have u := Class.inf _ i x; have v := Class.inf _ i' x'
  rw [show I ⊓ X ⊓ I' ⊓ (I ⊓ (I' ⊓ X')) = I ⊓ X ⊓ (I' ⊓ X') by order, Stable.rk_inf u v, Stable.rk_inf u i', Stable.rk_inf i v] at e
  simp only [excess_eq_rank_sub_rank_inf₂, Stable.rk_inf i i']; linarith

theorem chain_mul {A : Set (Op L)} {X Y : ℕ → L.Sub Unit} {a b : Op L} (mx : Monotone X) (my : Monotone Y) (z : Y 0 = ⊥) (x : ∀ i, On S (X i))
    (y : ∀ i, On Sᶜ (Y i)) (keeps : ∀ i, ∀ c ∈ A, Keeps c (X i) ∧ Keeps c (Y i)) (ab : a * b ∈ A) (ma : a ∈ A) (mb : b ∈ A) (la : Lies S a) (lb : Lies Sᶜ b) (m n) :
    ∃ c, Chain A (fun Z => ∀ c ∈ A, Keeps c Z) (X 0 ⊓ Y n) (X m ⊓ Y n) c ∧ c (a * b) ≤ cost a X m * cost b Y n := by
  have K i l c (h : c ∈ A) := (keeps i c h).1.inf (keeps l c h).2
  induction m with
  | zero => exact ⟨0, .nil (K _ _) (by simp), by simp [cost]⟩
  | succ m ih =>
    obtain ⟨c, h, le⟩ := ih
    have h' := Chain.of_fun (A := A) (Q := fun Z => ∀ c ∈ A, Keeps c Z) (D := fun l => X m ⊓ Y n ⊔ X (m + 1) ⊓ Y l)
      (fun l c h => (K _ _ c h).sup (K _ _ c h)) (monotone_const.sup (monotone_const.inf my)) n
    rw [z, inf_bot_eq, sup_bot_eq, sup_eq_right.2 (inf_le_inf_right _ (mx m.le_succ))] at h'
    refine ⟨_, h.trans h', ?_⟩
    rw [cost.eq_1 a, Finset.sum_range_succ, add_mul]
    refine add_le_add le ((Finset.sum_le_sum fun l k => ?_).trans (Finset.mul_sum ..).ge)
    rw [img_sup]; refine (excess_sup_le₂ ..).trans ?_
    rw [excess_eq_zero₂.2 ((K _ _ _ ab).trans le_sup_left), zero_add, img_mul_inf la lb (x _) (y _)]
    refine excess_inf_le_mul (on_img la (x _)) (x _) (on_img lb (y _)) (y _)
      (le_sup_of_le_left (inf_le_inf_left _ ((keeps _ b mb).2.trans (my (Finset.mem_range.1 k))))) (le_sup_of_le_right (inf_le_inf_right _ (keeps _ a ma).1))

end Stable

namespace Mod

theorem copy_mem (m : f ∈ M.ring) {g : Laurent.Sym} (h : ∀ s ∈ M.sites, g s = s) : g • f ∈ M.ring := by
  obtain ⟨_, ⟨θ, rfl⟩, l, e⟩ := OpField.swaps g _ (fun _ => f) M.countable h
  rw [θ.eq_mul_inv_iff_mul_eq.2 (e 0).symm]
  exact mul_mem (mul_mem (M.mem_of_lies l) m) (M.mem_of_lies (l.of fun g e => Units.eq_inv_of_mul_eq_one_left (by
    rw [← e, ← smul_mul', θ.mul_inv, smul_one])))

namespace IsSub

theorem nonempty_grading (h : M.IsSub j P) : Nonempty (Grading (up j '' M.ring) P) :=
  (h.exists_fine (F := ∅) (by simp) one_pos Set.countable_empty).nonempty

theorem rank_copy (h : M.IsSub j P) (_ : f ∈ M.ring) (g : Laurent.Sym) : (M.copy g).rank j (perm g P) (g • f) = M.rank j P f := by
  have le {M M' : Mod k} {P} (h : M.IsSub j P) (g : Laurent.Sym) (m : ∀ a ∈ M'.ring, g⁻¹ • a ∈ M.ring) f :
      M'.rank j (perm g P) (g • f) ≤ M.rank j P f := by
    have := h.nonempty_grading
    refine le_ciInf fun G => (rank_le (G.moved g rfl fun l => Set.forall_mem_image.2 fun a k => ?_) _).trans ?_
    · simpa [map_smul] using (G.keeps_step (l := l) ⟨_, m a k, rfl⟩).smul g
    · rw [map_smul, G.gr_moved, rank_smul]
  exact (le h g (fun _ => mem_copy.1) f).antisymm (by simpa [← perm_mul] using le (M' := M) (h.copy g) g⁻¹ (by simp) (g • f))

theorem exists_pow (h : M.IsSub j P) (m : f ∈ M.ring) (c : T.Countable) (d : M.sites ⊆ Tᶜ) (l : Lies Tᶜ f) (n : ℕ) (pos : 0 < ε) :
    ∃ γ ∈ M.ring, Lies Tᶜ γ ∧ M.rank j P f ≤ rk (img (up j ((γ * f) ^ n)) P) + ε := by
  obtain ⟨D, N, a, s⟩ := exists_ladder (M := M) (F := {f}) (by simpa) pos
  obtain ⟨γ, k, b⟩ := s f (by simp) (n + N)
  obtain ⟨S, sub, s, l⟩ := l.exists_countable
  obtain ⟨g, fix, o⟩ := exists_copy (M.countable.union s) c γ
  refine ⟨g • γ, copy_mem k fun s m => fix s (.inl m), o.mono (by simp [d, sub]), (a.rank_le h m).trans ((a.cost_induced_grading_le_rank_image_add h m k b).trans ?_)⟩
  obtain ⟨_, sub, -, e⟩ := h.lies
  rw [← (perm g).rk_eq, ← img_smul, e g fun s m => fix s (.inl (sub m)), ← map_smul, smul_pow', smul_mul', l.fixed fun s m => fix s (.inr m)]

theorem rank_const (h : M.IsSub j P) (l : Lies M.sitesᶜ f) : M.rank j P f = ‖f‖ * rk P := by
  have m := M.mem_of_lies l
  have off {a} (l : Lies M.sitesᶜ a) : rk (img (up j a) P) = ‖a‖ * rk P := by simpa using rk_img_off h.lies ((up j).lies_iff.2 l)
  refine le_antisymm ?_ ?_
  · obtain ⟨G, n, e⟩ := exists_grading (A := up j '' M.ring) (P := P) (X := fun l => if l = 0 then ⊥ else P) (n := 1)
      (monotone_nat_of_le_succ fun l => by split <;> simp) rfl (by grind) fun l => Set.forall_mem_image.2 fun a m => by split; exacts [.bot, h.keeps m]
    simpa [G.norm_gr ⟨f, m, rfl⟩, n, e, off l] using rank_le G f
  obtain ⟨u, e⟩ := OpField.regular f
  obtain ⟨g, fix, o⟩ := l.exists_copy M.countable (Nominal.lies u)
  have e : f * g • u * f = f := by simpa [fix] using congrArg (g • ·) e
  have i : IsIdempotentElem (g • u * f) := by rw [IsIdempotentElem, mul_assoc, ← mul_assoc f, e]
  have := h.nonempty_grading
  refine le_ciInf fun G => le_trans ?_ (G.rk_mul_pow_le (fun _ => G.keeps_step ⟨_, M.mem_of_lies o, rfl⟩) ⟨f, m, rfl⟩ G.n.le_succ)
  rw [← map_mul, ← map_pow, i.pow_succ_eq, off ((lying _ _).mul_mem o l), rank_quasi_mul e]

theorem inf_of_ring (h : M.IsSub j P) (h' : M'.IsSub j P') : ∃ N : Mod k, N.ring = M.ring ⊓ M'.ring ∧ N.sites = M.sites ∪ M'.sites ∧ N.IsSub j (P ⊓ P') :=
  ⟨⟨_, M.countable.union M'.countable, _, fun l => Subring.mem_inf.2 ⟨M.mem_of_lies (l.mono (by simp)), M'.mem_of_lies (l.mono (by simp))⟩⟩, rfl, rfl,
    Class.inf _ (On.mono h.lies Set.subset_union_left) (On.mono h'.lies Set.subset_union_right), fun m => (h.keeps m.1).inf (h'.keeps m.2)⟩

theorem rank_mul (h : M.IsSub j P) (h' : M'.IsSub j P') (e : N.ring = M.ring ⊓ M'.ring) (s : M.sites ⊆ S) (s' : M'.sites ⊆ Sᶜ)
    (m : f ∈ M.ring) (m' : f' ∈ M'.ring) (l : Lies S f) (l' : Lies Sᶜ f') : N.rank j (P ⊓ P') (f * f') = M.rank j P f * M'.rank j P' f' := by
  have n : f ∈ N.ring := e ▸ ⟨m, M'.mem_of_lies (l.mono (Set.subset_compl_comm.1 s'))⟩
  have n' : f' ∈ N.ring := e ▸ ⟨M.mem_of_lies (l'.mono (Set.compl_subset_compl.2 s)), m'⟩
  have lim (c : ℝ) : Tendsto (fun ε => (M.rank j P f + c * ε) * (M'.rank j P' f' + c * ε)) (𝓝[>] 0) (𝓝 (M.rank j P f * M'.rank j P' f')) :=
    (Continuous.tendsto' (by fun_prop) _ _ (by simp)).mono_left nhdsWithin_le_nhds
  refine le_antisymm (ge_of_tendsto (lim 1) (eventually_nhdsWithin_of_forall fun ε pos => ?_)) ?_
  · obtain ⟨D, a, d, t⟩ := exists_ladder (M := M) (F := {f}) (by simpa) pos
    obtain ⟨D', a', d', t'⟩ := exists_ladder (M := M') (F := {f'}) (by simpa) pos
    obtain ⟨c, ch, le⟩ := chain_mul (S := S) (A := up j '' N.ring) (X := fun l => P ⊓ j (D l)) (Y := fun l => P' ⊓ j (D' l))
      (fun _ _ l => inf_le_inf_left _ (j.mono (d.mono l))) (fun _ _ l => inf_le_inf_left _ (j.mono (d'.mono l))) (by simp [d'.zero])
      (fun i => On.mono (Class.inf _ h.lies (by simpa using (d.good i).lies)) s) (fun i => On.mono (Class.inf _ h'.lies (by simpa using (d'.good i).lies)) s')
      (fun i => Set.forall_mem_image.2 fun a m => by
        rw [e] at m; exact ⟨(h.keeps m.1).inf (((d.good i).2 a m.1).up j), (h'.keeps m.2).inf (((d'.good i).2 a m.2).up j)⟩)
      ⟨_, mul_mem n n', map_mul ..⟩ ⟨f, n, rfl⟩ ⟨f', n', rfl⟩ (by simpa) (by simpa) a a'
    obtain ⟨X, b, mono, z, last, keeps, le'⟩ := ch.exists_fun
    obtain ⟨G, rfl, rfl⟩ := exists_grading (P := P ⊓ P') (n := b) mono (by simp [z, d.zero]) (by simpa [d.last, d'.last] using last) keeps
    refine (rank_le G _).trans ?_
    rw [G.cost_norm_gr_eq_of_mem ⟨_, mul_mem n n', rfl⟩, map_mul, one_mul]
    have p u (X : ℕ → L.Sub Unit) n : 0 ≤ cost u X n := Finset.sum_nonneg (by simp)
    exact (le' _ ⟨_, mul_mem n n', map_mul ..⟩).trans (le.trans
      (mul_le_mul_of_nonneg' (d.le_rank h m (t f (by simp))) (d'.le_rank h' m' (t' f' (by simp))) (p ..) ((p ..).trans (d.le_rank h m (t f (by simp))))))
  have : Nonempty (Grading (up j '' N.ring) (P ⊓ P')) := by obtain ⟨_, e', -, h⟩ := h.inf_of_ring h'; rw [e, ← e']; exact h.nonempty_grading
  refine le_ciInf fun G => le_of_forall_pos_le_add fun δ pos => ?_
  obtain ⟨ε, pos, one, small⟩ : ∃ ε > 0, ε ≤ 1 ∧ ε ≤ δ / 3 := ⟨min 1 (δ / 3), by positivity, by simp⟩
  obtain ⟨T, sub, t, l'⟩ := l'.exists_countable
  have sub := Set.subset_compl_comm.1 (Set.union_subset s' sub)
  obtain ⟨γ, g, o, b⟩ := h.exists_pow m (M'.countable.union t) (s.trans sub) (l.mono sub) G.n pos
  obtain ⟨U, sub', u, o'⟩ := (lies_prod.2 ⟨o, l.mono sub⟩).exists_countable
  have sub' := Set.union_subset_iff.1 (Set.subset_compl_comm.1 (Set.union_subset (s.trans sub) sub'))
  have l' := l'.mono sub'.2
  obtain ⟨lγ, l⟩ := lies_prod.1 (o'.mono (Set.subset_union_right (s := M.sites)))
  obtain ⟨γ', g', o', b'⟩ := h'.exists_pow m' (M.countable.union u) sub'.1 l' G.n pos
  have mem : γ * γ' ∈ N.ring := e ▸ mul_mem ⟨g, M'.mem_of_lies (o.mono (by simp))⟩ ⟨M.mem_of_lies (o'.mono (by simp)), g'⟩
  have le := G.rk_mul_pow_le (fun _ => G.keeps_step ⟨_, mem, rfl⟩) ⟨_, mul_mem n n', rfl⟩ le_rfl
  have x := (lying _ _).mul_mem lγ l; have x' := (lying _ _).mul_mem o' l'
  have y := (up j).lies_iff.2 (pow_mem x G.n); have y' := (up j).lies_iff.2 (pow_mem x' G.n)
  have p : On (M.sites ∪ U) P := On.mono h.lies Set.subset_union_left
  have p' := On.mono h'.lies sub'.1
  rw [← map_mul, ← map_pow, (Apart.commute ⟨_, l, o'⟩).symm.mul_mul_mul_comm, (Apart.commute ⟨_, x, x'⟩).mul_pow, map_mul, img_mul_inf y y' p p',
    Stable.rk_inf (on_img y p) (on_img y' p')] at le
  have := mul_le_mul b b' (Real.iInf_nonneg fun _ => norm_nonneg _) (add_nonneg (rk_nonneg _) pos.le)
  nlinarith [rk_le_one (img (up j ((γ * f) ^ G.n)) P), rk_le_one (img (up j ((γ' * f') ^ G.n)) P')]

theorem rank_inf (h : M.IsSub j P) (h' : M'.IsSub j P') (e : N.ring = M.ring ⊓ M'.ring) (d : M.sites ⊆ M'.sitesᶜ) (m : f ∈ M.ring)
    (l : Lies M'.sitesᶜ f) : N.rank j (P ⊓ P') f = M.rank j P f * rk P' := by
  simpa [h'.rank_const (one_mem (lying _ _))] using h.rank_mul h' e d (by simp) m (one_mem _) l (one_mem (lying _ _))

end IsSub
end Mod
end FormsAsCovers.Tuples
