import Gln.GaussianModel.RankTwo.SignComparison.Twist.LocalBound.Defs
import Gln.GaussianModel.RankTwo.Foundations.Cuts.Basic
import Gln.GaussianModel.RankTwo.MainComponent.Frames.Pieces
import Gln.GaussianModel.Foundations.Laurent.OperatorCorrespondence.OperatorField

noncomputable section
namespace RankTwoForms.Same.Twist
open GaussianFoundations GaussianFoundations.Galois Maass Points ValuedField Filter Topology Samp
variable {K : Lin} [Tensor K] {P : Type} {v w : Weight P} {V X X' : Samp K P} {A B : P → K.Sub Unit} {N : K.Sub Unit} {t x ε : ℝ}

theorem cuts_near [HasLim A] [HasLim B] {n e Y} (h : Cuts V n e X Y) (size : V.size = 1) (f : sampledSystem₂ N A = X) :
    ∃ C, sampledSystem₂ C A = Y ∧ Cuts V n (fun z => e z + n * dist (A z) (B z)) (sampledSystem₂ N B) (sampledSystem₂ C B) := by
  induction h with
  | zero j d q =>
    subst f
    obtain ⟨J, i, rfl⟩ := isSub_iff.1 j
    exact ⟨J, rfl, by simpa using Cuts.zero (isSub_sampled_of_le i) d q⟩
  | @succ n e₁ e₂ e X Y Z h st d le ind =>
    obtain ⟨C, rfl, ih⟩ := ind f
    obtain ⟨S₁, s₁, c, a⟩ := exists_common_sites C A
    obtain ⟨S₂, s₂, -, b⟩ := exists_common_sites C B
    obtain ⟨M, E, T, t, k, m, o, -, rfl⟩ := V.exists_off (s₁.union s₂)
    have := HasLim.of_on t o
    replace m := On.compl m k; replace o z := On.compl (o z) k
    obtain ⟨J, j, -, small, rfl⟩ := st.exists_off (On.inl c) (fun z => On.inl (a z)) m o Set.countable_empty (by simp) (by simp) (by simp) (by simp)
    refine ⟨J, rfl, ih.succ (step_sampled_excess_sup (On.inl c) (fun z => On.inr (b z)) m o j) (by fun_prop) fun z => ?_⟩
    rw [size] at le ⊢; push_cast
    linarith [le z, small z, excess_triangle₄ J (A z ⊔ E z) (B z ⊔ E z), excess_sup_right_le (A z) (B z) (E z), excess_le_dist₂ (A z) (B z)]

theorem hasCut_close [HasLim A] [HasLim B] (h : (sampledSystem₂ N A).HasCut v V t x ε) (d : (w fun z => dist (A z) (B z)) = 0) (le : v ≤ w) (size : V.size = 1)
    (r : (sampledSystem₂ N B).RankLE v x) : (sampledSystem₂ N B).HasCut v V t x ε := by
  obtain ⟨-, Y, _, ⟨p, o, Q, n, e, sp, q, cuts, rfl, time, err⟩, g⟩ := h
  obtain ⟨N', a, b⟩ : ∃ N', sampledSystem₂ N' A = sampledSystem₂ N A * Q ∧ sampledSystem₂ N' B = sampledSystem₂ N B * Q := by
    obtain ⟨S₁, s₁, c, a⟩ := exists_common_sites N A
    obtain ⟨S₂, s₂, -, b⟩ := exists_common_sites N B
    obtain ⟨M, m, rfl⟩ := sp.exists_off (s₁.union s₂)
    rw [sampledSystem_mul (On.inl c) (fun z => On.inl (a z)) m fun _ => Class.bot _, sampledSystem_mul (On.inl c) (fun z => On.inr (b z)) m fun _ => Class.bot _]
    exact ⟨N ⊓ M, by simp⟩
  replace d : (v fun z => dist (A z) (B z)) = 0 := ((le _ (by fun_prop) fun _ => dist_nonneg).trans d.le).antisymm (v.nonneg fun _ => dist_nonneg)
  obtain ⟨C, rfl, k⟩ := cuts_near (B := B) cuts size a
  have k : (sampledSystem₂ N B).CutsTo v V t _ _ _ := ⟨p, o, Q, n, _, sp, q, b ▸ k, rfl, time, by rwa [v.map_add, v.const_mul, d, mul_zero, add_zero]⟩
  refine ⟨r, _, _, k, (k.isPart.rankLE r).generates (g.le_mean.trans ?_) g.pos g.nonneg⟩
  have := v.mono (f := (sampledSystem₂ C A).rank) (g := fun z => (sampledSystem₂ C B).rank z + dist (A z) (B z)) fun z => by
    simp only [rank_sampledSystem]; linarith [excess_triangle₄ C (B z) (A z), excess_le_dist₂ (B z) (A z), dist_comm (A z) (B z)]
  rwa [v.map_add, d, add_zero] at this

variable {Ω : Lin} [Tensor Ω] [GaussianFoundations.Complete Ω] [ValuedField K] {S : GenericSurface Ω} {f : SitedFieldEmbedding S.const.lin K} {Q : Sample S f} {w g : Weight Q.P}

theorem exists_values_rank (h : Q.IsGeneric w) (h' : Q.IsGeneric g) {A} (a : fnField S f A) (N : K.Sub Unit) :
    ∃ (B : _) (_ : HasLim B), Q.Values w A B ∧ Q.Values g A B ∧ ∀ z, exc N (B z) = exc (Fun.const K N) A := by
  have := h.isMean
  have t : TendsToType (w.ae ⊔ g.ae) (fun _ => (Fun.const K).invOn) Q.value fun m => fnOver S f (S.member m) :=
    fun _ _ p g K c => (h.type p g K c).sup (h'.type p g K c)
  obtain ⟨B, b⟩ := t.exists_values a
  obtain ⟨T, u, o, n⟩ := Site.exists_large ((eventually_on A).and (eventually_on N))
  obtain ⟨v, i, d⟩ := Site.exists_new ℕ u
  replace i : (Set.range v \ T).Infinite := Set.infinite_of_injective_forall_mem i fun n => ⟨⟨n, rfl⟩, d n⟩
  obtain ⟨B, b, oB⟩ := t.exists_values_on b u o
  have c : (Fun.const K).range (Fun.const K N) := ⟨N, trivial, rfl⟩
  have b' := (Tracks.const c).inf b
  obtain ⟨D, d, k⟩ := t.exists_values_rk b' (M := ⊥) (Class.bot _) c bot_le inf_le_left u i (Class.inf _ ((Fun.const K).on n) o) (Class.bot _) ((Fun.const K).on n)
  have key (z) : ∃ E, On (T ∪ .range v) E ∧ N ⊓ E = D z ∧ dist E (B z) ≤ dist (D z) (N ⊓ B z) := by
    obtain ⟨G, x, y⟩ := GaussianFoundations.Laurent.exists_isCompl_of_richOperatorField rich_top (N ⊓ B z)
    obtain ⟨p, fix, into⟩ := exists_perm_into u i G
    replace x := congrArg (fun X : K.Sub Unit => perm p X) x.eq_bot; replace y := congrArg (fun X : K.Sub Unit => perm p X) y.eq_top
    rw [Hom.map_inf, On.fixed (Class.inf _ n (oB z)) fix] at x; rw [Hom.map_sup, On.fixed (Class.inf _ n (oB z)) fix] at y
    replace x : N ⊓ B z ⊓ perm p G = ⊥ := by simpa using x
    refine ⟨D z ⊔ perm p G ⊓ B z, Class.sup _ (k z).1 (Class.inf _ into (On.inl (oB z))), ?_, ?_⟩
    · rw [inf_comm, sup_inf_assoc_of_le _ (by simpa using (k z).2.2.1)]; order
    · have := dist_sup_sup (D z) (perm p G ⊓ B z) (N ⊓ B z) (perm p G ⊓ B z)
      rw [← sup_inf_assoc_of_le (x := N ⊓ B z) _ inf_le_right, y] at this; simpa
  choose E oE eq near using key
  have e := b.of_dist (B := E) (squeeze_zero (fun _ => dist_nonneg) near (by simpa using t.tendsto_dist d b'))
  refine ⟨E, .of_on (u.union (Set.countable_range v)) oE, e.of_le le_sup_left, e.of_le le_sup_right, fun z => ?_⟩
  have := rk_sup_add_inf N (E z)
  rw [eq, (k z).2.2.2] at this
  rw [exc, exc]; linarith [rk_sup_add_inf (Fun.const K N) A, (Fun.const K).rk_eq N]

variable (Q w g) in
def Both (Z : Sys (Fun K)) (M : Samp K Q.P) : Prop :=
  ∃ (N A B : _) (_ : HasLim B), Q.Values w A B ∧ Q.Values g A B ∧ sys (Fun.const K N) A = Z ∧ (sampledSystem₂ N B).Iso M

variable {Z : Sys (Fun K)} {M : Samp K Q.P}

theorem exists_both (h : Q.IsGeneric w) (h' : Q.IsGeneric g) (o : Z.Over (Fun.const K).range (fnField S f)) (l : Q.IsLattice w Z M) :
    ∃ M', Both Q w g Z M' ∧ (∀ z, M'.rank z = Z.rank) ∧
      ∀ {v V t e}, v ≤ w → V.size = 1 → (M.map red).HasCut v V t Z.rank e → (M'.map red).HasCut v V t Z.rank e := by
  obtain ⟨_, ⟨N, A, B, _, b, rfl, rfl⟩, i⟩ := l
  obtain ⟨N', R, r, rfl⟩ := iso_iff.1 i
  obtain ⟨E, _, e, e', k⟩ := exists_values_rank h h' (Sys.over_sys.1 o).2.1 N
  have := h.isMean
  have d := w.eq_of_tendsto (h.type.tendsto_dist b e)
  rw [dist_self, mul_zero] at d
  have rank (z) : (sampledSystem₂ N' fun z => R.relImage (E z)).rank z = (sys (Fun.const K N) A).rank := by rw [← (iso_sampled_relImage r E).rank_eq]; simp [k]
  refine ⟨_, ⟨N, A, E, ‹_›, e, e', rfl, iso_sampled_relImage r E⟩, rank, fun {v _ _ _} le size c => ?_⟩
  have := RankLE.of_forall (w := v) (X := (sampledSystem₂ N' fun z => R.relImage (E z)).map red) fun z => by rw [rank_map]; exact (rank z).le
  rw [map_sampled] at c this ⊢
  refine hasCut_close c (le_antisymm (le_trans (w.mono fun z => ?_) d.le) (w.nonneg fun _ => dist_nonneg)) le size this
  have inf (N A B : K.Sub Unit) : dist (N ⊓ A) (N ⊓ B) ≤ dist A B := by simpa using dist_inf_inf N A N B
  grw [red.dist_le, inf, ← relImage_source_inf r (B z), ← relImage_source_inf r (E z), r.dist_relImage (by simp) (by simp), inf]

theorem Both.mul_plain (h : Both Q w g Z M) (s) : Both Q w g (Z * sysOver S f (S.prod s)) (M * Q.plain s) := by
  induction s using Multiset.induction generalizing Z M with
  | empty => simpa
  | cons m s ih =>
    obtain ⟨N, A, B, _, b, b', rfl, i⟩ := h
    obtain ⟨T, t, n, o⟩ := exists_common_sites N B
    obtain ⟨U, u, a⟩ := Site.exists_large (eventually_on A)
    obtain ⟨p, d⟩ := Site.exists_disjoint S.countable (t.union u)
    have on z := On.image (Q.on_value z m) p
    have := HasLim.of_on (S.countable.image p) on
    have := @ih (sys (Fun.const K N) A * sysOver S f (S.sys m)) (M * Q.member m) ⟨N, _, _, inferInstance, Tracks.sup b ((Tracks.gen m).copy p),
      Tracks.sup b' ((Tracks.gen m).copy p), ?_, ?_⟩
    · simpa [mul_assoc] using this
    · have o : On S.sites (fnOver S f (S.member m)) := (fnEmb S f).on (S.on_member m)
      rw [show sysOver S f (S.sys m) = sys (perm p ⊤) (perm p (fnOver S f (S.member m))) by rw [sys_perm]; simp [Members.sys, fnOver],
        sys_mul_of_disjoint d (On.inl ((Fun.const K).on n)) (On.inr a) (On.image (Class.top _) p) (On.image o p)]
      simp
    · convert i.mul (Iso.refl (Q.member m))
      rw [show Q.member m = sampledSystem₂ ⊤ fun z => perm p (Q.value z m) from sample_eq_iff.2 ⟨p, by simp⟩,
        sampled_mul_of_disjoint d (On.inl n) (fun z => On.inl (o z)) (Class.top _) on, inf_top_eq]

theorem Both.steady [w.IsMean] (h : Both Q w g Z M) (s : Q.Steady w) : M.Steady w := have ⟨_, _, _, _, b, _, _, i⟩ := h; (steady_sampled_of_steadyUnderRelations (s.allSteady b)).iso i

end RankTwoForms.Same.Twist
