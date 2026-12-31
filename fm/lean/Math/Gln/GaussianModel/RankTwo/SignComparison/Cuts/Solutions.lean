import Gln.GaussianModel.RankTwo.Descent.Frames.EmbeddedSubsystems
import Gln.GaussianModel.RankTwo.Descent.DirectImage.Closure.IsomorphismInvariance
import Gln.GaussianModel.MaassForms.Variety.Cut.Systems

noncomputable section
namespace RankTwoForms.Same.Cuts
open GaussianFoundations GaussianFoundations.Galois Maass Lin.Sub Hulls Descent Descent.Image

variable {Ω : Lin} [Tensor Ω] {k F : SubField Ω} {K J N A N' A' Q : Ω.Sub Unit} {C D X Y Z : Sys Ω} {T : Set Site} {e e' s ε δ μ Λ : ℝ}

variable (k) in
def IsSol (K : Ω.Sub Unit) (e : ℝ) (C X : Sys Ω) : Prop :=
  ∃ J N A, Indep N K ∧ Indep A K ∧ k J ∧ J ≤ N ∧ exc J (A ⊔ K) ≤ e * exc N A ∧ sys J A = C ∧ sys N A = X

theorem exists_perm (n : Indep N K) (a : Indep A K) (n' : Indep N' K) (a' : Indep A' K) (e : sys N A = sys N' A') :
    ∃ g, perm g N = N' ∧ perm g A = A' ∧ perm g K = K := by
  let F (N A : Ω.Sub Unit) (o : Bool) := bif o then N.prod A else K.prod ⊤
  have i {N A} (n : Indep N K) (a : Indep A K) : ∀ l m, l ≠ m → Indep (F N A l) (F N A m) := by
    rintro (_ | _) (_ | _) e <;> simp only [F, cond]
    exacts [absurd rfl e, by sites, by sites, absurd rfl e]
  obtain ⟨g, p⟩ := Cut.exists_glue (i n a) (i n' a') <| Bool.rec ⟨1, perm_one _⟩ ((sys_eq_iff.1 e).imp fun g p => by simp [F, p])
  exact ⟨g, by simpa [F] using congr(($(p true)).map .fst), by simpa [F] using congr(($(p true)).map .snd), by simpa [F] using congr(($(p false)).map .fst)⟩

theorem exists_apart (K N A : Ω.Sub Unit) (n : Indep N K) (a : Indep A K) : ∃ T : Set Site, T.Countable ∧ On T K ∧ On Tᶜ N ∧ On Tᶜ A := by
  obtain ⟨T, t, o⟩ := exists_on K
  obtain ⟨S, _, _⟩ := n; obtain ⟨S', _, _⟩ := a
  exact ⟨T ∩ (Sᶜ ∩ S'ᶜ), t.mono Set.inter_subset_left, On.inter o (On.inter ‹_› ‹_›), by sites, by sites⟩

namespace IsSol

theorem exists_off (h : IsSol k K e C (sys N A)) (n : Indep N K) (a : Indep A K) (t : T.Countable) (oN : On Tᶜ N) (oA : On Tᶜ A) (oK : On Tᶜ K) :
    ∃ J, k J ∧ J ≤ N ∧ exc J (A ⊔ K) ≤ e * exc N A ∧ On Tᶜ J ∧ sys J A = C := by
  obtain ⟨J, N', A', n', a', c, l, x, rfl, q⟩ := h
  obtain ⟨g, rfl, rfl, f⟩ := exists_perm n' a' n a q
  obtain ⟨p, u, o⟩ := exists_perm_off_family t (X := ![perm g N', perm g A', K]) (by simp [Fin.forall_fin_succ, *]) fun _ : Unit => perm g J
  obtain ⟨u, v, w⟩ : perm p (perm g N') = perm g N' ∧ perm p (perm g A') = perm g A' ∧ perm p K = K := ⟨u 0, u 1, u 2⟩
  refine ⟨perm p (perm g J), by simpa, by rw [← u]; simpa, ?_, o (), by rw [← v]; simp⟩
  rw [← u, ← v, ← w, ← f]; simpa only [← Hom.map_sup, Emb.excess_hom_eq] using x

theorem exists_on (h : IsSol k K e C (sys N A)) (n : Indep N K) (a : Indep A K) : ∃ J, k J ∧ J ≤ N ∧ exc J (A ⊔ K) ≤ e * exc N A ∧ sys J A = C := by
  simpa [on_univ] using h.exists_off n a Set.countable_empty

theorem mono (h : IsSol k K e C X) (l : e ≤ e') : IsSol k K e' C X :=
  let ⟨J, N, A, n, a, c, le, x, q⟩ := h; ⟨J, N, A, n, a, c, le, x.trans (mul_le_mul_of_nonneg_right l (exc_nonneg ..)), q⟩

theorem isSub (h : IsSol k K e C X) : C.IsSub k X := let ⟨J, N, A, _, _, c, l, _, q⟩ := h; ⟨J, N, A, c, l, q⟩

theorem sup (h : IsSol k K e C X) (h' : IsSol k K e' D X) : ∃ R, IsSol k K (e + e') R X ∧ C.IsSub k R ∧ D.IsSub k R := by
  obtain ⟨J, N, A, n, a, c, l, x, rfl, rfl⟩ := h
  obtain ⟨I, d, m, y, rfl⟩ := h'.exists_on n a
  exact ⟨_, ⟨J ⊔ I, N, A, n, a, Class.sup _ c d, sup_le l m, by linarith [excess_sup_le₂ J I (A ⊔ K)], rfl, rfl⟩,
    Sys.isSub_sys c le_sup_left A, Sys.isSub_sys d le_sup_right A⟩

theorem mul_right (h : IsSol k K e C X) (y : k Y.source) : IsSol k K e (C * Y) (X * Y) := by
  obtain ⟨J, N, A, n, a, c, l, x, rfl, rfl⟩ := h
  obtain ⟨P, B, S, oJ, oN, oA, oK, p, b, rfl⟩ := Y.exists_apart₄ J N A K
  refine ⟨_, _, _, n.inf_left (On.indep_compl oK p).symm, a.sup_left (On.indep_compl oK b).symm, k.inf c (Sys.source_mem_sys.1 y), inf_le_inf_right _ l, ?_,
    (sys_mul oJ oA p b).symm, (sys_mul oN oA p b).symm⟩
  rw [sup_right_comm, excess_inf_sup_of_on_compl₂ oJ (Class.sup _ oA oK) p b, excess_inf_sup_of_on_compl₂ oN oA p b, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right x (exc_nonneg ..)

theorem turns (h : IsSol k K e C X) (t : Sys.Turns k X Y) : ∃ D, IsSol k K e D Y ∧ Sys.Turns k C D := by
  obtain ⟨J, N, A, n, a, c, l, x, rfl, rfl⟩ := h
  obtain ⟨T, s, oK, n, a⟩ := exists_apart K N A n a
  obtain ⟨Θ, m, p, o, rfl⟩ : ∃ Θ, k Θ ∧ IsPacking Θ ∧ On Tᶜ Θ ∧ sys (turn Θ N) (turn Θ A) = Y := by
    obtain ⟨Θ, m, p, rfl⟩ := Sys.turns_sys_iff.1 t
    obtain ⟨g, u, o⟩ := exists_perm_off_family s (X := ![N, A]) (Fin.forall_fin_two.2 ⟨n, a⟩) fun _ : Unit => Θ
    obtain ⟨u, v⟩ : perm g N = N ∧ perm g A = A := ⟨u 0, u 1⟩
    exact ⟨perm g Θ, by simpa, SysEmbedding.packing_perm p g, o (), (sys_eq_iff.2 ⟨g, by simp [u], by simp [v]⟩).symm⟩
  have on {N : Ω.Sub Unit} (n : On Tᶜ N) : Indep (turn Θ N) K := (On.indep_compl oK (Class.pack _ (Class.packAlong _ o) (Class.left _ n))).symm
  refine ⟨_, ⟨turn Θ J, _, _, on n, on a, Class.pack _ (Class.packAlong _ m) (Class.left _ c), by simpa [← turnEmb_apply p], ?_, rfl, rfl⟩, Θ, J, A, m, p, rfl, rfl⟩
  rw [← turnEmb_of_indep p (On.indep_compl oK o)]
  simpa only [← turnEmb_apply p, ← Hom.map_sup, Emb.excess_hom_eq] using x

end IsSol

theorem turns_rank (t : Sys.Turns k X Y) : Y.rank = X.rank := by
  obtain ⟨Θ, N, A, -, p, rfl, rfl⟩ := t
  simp only [Sys.rank_sys, ← turnEmb_apply p, Emb.excess_hom_eq]

variable (k) in
def HasSol (K : Ω.Sub Unit) (s e : ℝ) (X : Sys Ω) : Prop := ∃ C, IsSol k K e C X ∧ s * X.rank ≤ C.rank

theorem incl_off (h : Sys.Incl k ε X Y) (K : Ω.Sub Unit) : ∃ Q N A N' A', k Q ∧ Q ≠ ⊥ ∧ sys N A = X * sys Q ⊥ ∧ sys N' A' = Y ∧ N ≤ N' ∧
    dist (N ⊓ A) (N ⊓ A') ≤ ε * Y.rank ∧ exc N' (N ⊔ A') ≤ ε * Y.rank ∧ Indep N K ∧ Indep A K ∧ Indep N' K ∧ Indep A' K := by
  obtain ⟨Q, N, A, N', A', q, z, e, e', l, d, x⟩ := h
  obtain ⟨T, t, o⟩ := exists_on K
  obtain ⟨S, s, n, a, n', a'⟩ := Site.exists_large ((eventually_on N).and ((eventually_on A).and ((eventually_on N').and (eventually_on A'))))
  obtain ⟨g, dis⟩ := Site.exists_disjoint s t
  have i {N : Ω.Sub Unit} (n : On S N) : Indep (perm g N) K := On.indep (On.image n g) o dis.symm
  exact ⟨Q, perm g N, perm g A, perm g N', perm g A', q, z, by simpa, by simpa, by simpa, by simpa only [← Hom.map_inf, Emb.dist_eq],
    by simpa only [← Hom.map_sup, Emb.excess_hom_eq], i n, i a, i n', i a'⟩

theorem hasSol_move (n : Indep N K) (a : Indep A K) (n' : Indep N' K) (a' : Indep A' K) (c : k J) (l : J ≤ N) (l' : J ≤ N') (d : dist (N ⊓ A) (N ⊓ A') ≤ δ)
    (x : exc J (A ⊔ K) + δ ≤ e * exc N' A') (y : s * exc N' A' + δ ≤ exc J A) : HasSol k K s e (sys N' A') := by
  rw [dist_eq_excess_add_excess, excess_inf_right_of_le₂ inf_le_left, excess_inf_right_of_le₂ inf_le_left] at d
  refine ⟨_, ⟨J, N', A', n', a', c, l', ?_, rfl, rfl⟩, ?_⟩
  · obtain ⟨T, -, o, n, a⟩ := exists_apart K N A n a
    have : J ⊓ (A ⊔ K) ≤ N ⊓ A ⊔ K := by
      have := kernel_inf_sup (M := ⊤) (B := K) n a (Class.top _) (by rwa [compl_compl])
      rw [inf_top_eq, top_inf_eq] at this
      grw [l, this, inf_le_right (b := K), inf_top_eq]
    linarith [excess_le_add_inf₂ J (A' ⊔ K) (A ⊔ K), excess_mono₃ this (le_refl (A' ⊔ K)), excess_sup_right_le (N ⊓ A) A' K, exc_nonneg (N ⊓ A') A]
  · simp only [Sys.rank_sys]
    linarith [excess_le_add_inf₂ J A A', excess_mono₃ (inf_le_inf_right A' l) (le_refl A), exc_nonneg (N ⊓ A) A']

theorem rank_near (l : N ≤ N') (d : dist (N ⊓ A) (N ⊓ A') ≤ δ) (g : exc N' (N ⊔ A') ≤ δ) : exc N A ≤ exc N' A' + δ ∧ exc N' A' ≤ exc N A + 2 * δ := by
  rw [dist_eq_excess_add_excess, excess_inf_right_of_le₂ inf_le_left, excess_inf_right_of_le₂ inf_le_left] at d
  rw [sup_comm, exc_sup_eq_sub_of_le l] at g
  constructor <;> linarith [excess_le_add_inf₂ N A A', excess_le_add_inf₂ N A' A, exc_nonneg (N ⊓ A) A', exc_nonneg (N ⊓ A') A, excess_mono₃ l (le_refl A')]

namespace HasSol

theorem mono {s'} (h : HasSol k K s e X) (a : s' ≤ s) (b : e ≤ e') : HasSol k K s' e' X :=
  h.imp fun _ h => ⟨h.1.mono b, (mul_le_mul_of_nonneg_right a X.rank_nonneg).trans h.2⟩

theorem mul_right (h : HasSol k K s e X) (y : k Y.source) : HasSol k K s e (X * Y) :=
  let ⟨_, c, l⟩ := h; ⟨_, c.mul_right y, by simpa [mul_assoc] using mul_le_mul_of_nonneg_right l Y.rank_nonneg⟩

theorem turns (h : HasSol k K s e X) (t : Sys.Turns k X Y) : HasSol k K s e Y :=
  let ⟨_, c, l⟩ := h; (c.turns t).imp fun _ d => ⟨d.1, by rwa [turns_rank t, turns_rank d.2]⟩

variable [Complete Ω]

theorem of_mul (h : HasSol k K s e (X * sys Q ⊥)) (r : k.Rich) (q : k Q) (z : Q ≠ ⊥) : HasSol k K s e X := by
  obtain ⟨C, h, l⟩ := h
  have o : (sys Q ⊥).Over k k := Sys.over_const q z
  obtain ⟨N, A, rfl, n, a⟩ := Cut.exists_rep X fun _ : Unit => K
  obtain ⟨P, B, S, c, on, p, b, eq⟩ := (sys Q ⊥).exists_apart ![N, A, K]
  obtain rfl : B = ⊥ := by obtain ⟨g, -, rfl⟩ := sys_eq_iff.1 eq.symm; simp
  obtain ⟨oN, oA, oK⟩ : On S N ∧ On S A ∧ On S K := ⟨on 0, on 1, on 2⟩
  rw [← eq] at h l o
  rw [sys_mul oN oA p b, sup_bot_eq] at h
  obtain ⟨kp, -, pos⟩ := Sys.over_sys.1 o
  obtain ⟨J, m, le, x, rfl⟩ := h.exists_on ((n ()).inf_left (On.indep_compl oK p).symm) (a ())
  obtain ⟨I, i, -, same⟩ := exists_spectator r c kp p m
  rw [inf_eq_left.2 (le.trans inf_le_right)] at same
  replace same {Z} (o : On S Z) : exc I Z * rk P = exc J Z := by
    have := same ⊤ (Class.top _)
    simp only [inf_top_eq] at this
    linear_combination this - same Z o + rk P * excess_eq_rank_sub_rank_inf₂ I Z - excess_eq_rank_sub_rank_inf₂ J Z
  simp only [Sys.rank_mul, Sys.rank_sys, show exc P ⊥ = rk P by simp] at pos l
  rw [excess_inf_eq_mul_rk₂ oN oA p, ← same (Class.sup _ oA oK)] at x
  exact ⟨_, ⟨I, N, A, n (), a (), i, excess_eq_zero₂.1 (eq_zero_of_ne_zero_of_mul_right_eq_zero pos.ne' ((same oN).trans (excess_eq_zero₂.2 (le.trans inf_le_left)))),
    le_of_mul_le_mul_right (by linarith) pos, rfl, rfl⟩, le_of_mul_le_mul_right (by simp only [Sys.rank_sys]; linarith [same oA]) pos⟩

theorem incl (h : HasSol k K s e X) (i : Sys.Incl k ε X Y) (s0 : 0 ≤ s) (s1 : s ≤ 1) (e0 : 0 ≤ e) (e1 : e ≤ 1) : HasSol k K (s - 3 * ε) (e + 2 * ε) Y := by
  obtain ⟨Q, N, A, N', A', q, -, eq, rfl, l, d, g, n, a, n', a'⟩ := incl_off i K
  obtain ⟨C, h, le⟩ := eq ▸ h.mul_right (Y := sys Q ⊥) (by simpa)
  obtain ⟨J, c, j, x, rfl⟩ := h.exists_on n a
  simp only [Sys.rank_sys] at d g le
  have ⟨u, v⟩ := rank_near l d g
  have p := dist_nonneg.trans d
  exact hasSol_move n a n' a' c j (j.trans l) d (by linarith [mul_le_mul_of_nonneg_left u e0, mul_le_mul_of_nonneg_right e1 p])
    (by linarith [mul_le_mul_of_nonneg_left v s0, mul_le_mul_of_nonneg_right s1 p])

end HasSol

variable (k) in
def Passes (ε : ℝ) (X Y : Sys Ω) : Prop := ∀ ⦃K s e⦄, HasSol k K s e X → HasSol k K (s - ε) (e + ε) Y

theorem Passes.mono (h : Passes k ε X Y) (l : ε ≤ δ) : Passes k δ X Y := fun _ _ _ x => (h x).mono (by linarith) (by linarith)
theorem Passes.trans (h : Passes k ε X Y) (h' : Passes k δ Y Z) : Passes k (ε + δ) X Z := fun _ _ _ x => (h' (h x)).mono (by linarith) (by linarith)

theorem passes_of (x : 0 < X.rank) (h : ∀ K s e C, IsSol k K e C X → s * X.rank = C.rank → 0 ≤ s → s ≤ 1 → 0 ≤ e → e ≤ 1 → HasSol k K (s - ε) (e + ε) Y) :
    Passes k ε X Y := by
  rintro K s e ⟨_, ⟨J, N, A, n, a, c, l, y, rfl, rfl⟩, le⟩
  simp only [Sys.rank_sys] at x le h
  refine (h K (exc J A / exc N A) (exc J (A ⊔ K) / exc N A) _ ⟨J, N, A, n, a, c, l, by simp [x.ne'], rfl, rfl⟩ (by simp [x.ne']) (div_nonneg (exc_nonneg ..) x.le)
    ((div_le_one x).2 (excess_mono₃ l le_rfl)) (div_nonneg (exc_nonneg ..) x.le) ((div_le_one x).2 (excess_mono₃ l le_sup_left))).mono ?_ ?_
  exacts [by linarith [(le_div_iff₀ x).2 le], by linarith [(div_le_iff₀ x).2 y]]

variable [Complete Ω]

theorem passes_of_embeds (h : Sys.Embeds k ε X Y) (r : k.Rich) (x : 0 < X.rank) (p : 0 ≤ ε) : Passes k (3 * ε) X Y := passes_of x fun _ _ _ C c l s0 s1 e0 e1 =>
  let ⟨_, _, q, z, t, i⟩ := h
  (((HasSol.incl ⟨C, c, l.le⟩ i s0 s1 e0 e1).turns (turns_symm t)).of_mul r q z).mono le_rfl (by linarith)

theorem IsSol.back (h : IsSol k K e C Y) (i : Sys.Embeds k δ X Y) (r : k.Rich) (x : X.Over k F) (y : Y.Over k F) (le : k ≤ F) (μ0 : 0 < μ) (l : μ ≤ Λ)
    (flat : s * μ * Y.rank ≤ C.raw k μ) (few : Y.hull k Λ ≤ ε * Λ) (fills : Y.hull k Λ ≤ X.hull k Λ + ε * μ) (small : δ * Λ ≤ ε * μ) (s0 : 0 ≤ s) (s1 : s ≤ 1)
    (e0 : 0 ≤ e) (e1 : e ≤ 1) (ε1 : ε ≤ 1 / 8) : HasSol k K (s - 8 * ε) (e + 8 * ε) X := by
  have l0 := μ0.trans_le l
  obtain ⟨Q, Z, q, z, t, i⟩ := i
  have o : (sys Q ⊥).Over k k := Sys.over_const q z
  obtain ⟨D, h', u⟩ := (h.mul_right o.source).turns t
  replace flat : s * μ * Z.rank ≤ D.raw k μ := by
    have := (C * sys Q ⊥).rank_nonneg; have := o.pos
    grw [turns_rank t, ← Sys.rank_mul_hull h'.isSub.source μ0.le, turns_rank u, ← (turns_symm u).hull_le μ0.le,
      Sys.rank_mul_hull (Sys.source_mem_mul h.isSub.source o.source) μ0.le, ← Sys.unnormalizedHull_le_mul r h.isSub.source o.source μ0.le, ← flat, Sys.rank_mul, ← mul_assoc]
  have less := (t.hull_le l0.le).trans_eq (Sys.hull_mul_const r y.source o l0.le)
  replace few := less.trans few; replace fills := less.trans fills
  replace y := turns_over t le (y.mul (o.mono le_rfl le))
  clear less u t o h
  obtain ⟨Q, N, A, N', A', q, z, eq, rfl, sub, d, g, n, a, n', a'⟩ := incl_off i K
  have o : (sys Q ⊥).Over k k := Sys.over_const q z
  refine .of_mul (eq ▸ ?_) r q z
  obtain ⟨J, c, j, err, rfl⟩ := h'.exists_on n' a'
  have ⟨kn, _, p⟩ := Sys.over_sys.1 (eq ▸ x.mul (o.mono le_rfl le))
  have ⟨kn', _, p'⟩ := Sys.over_sys.1 y
  rw [← Sys.hull_mul_const r x.source o l0.le, ← eq] at fills
  have top := Sys.hull_le (X := sys N A) (k := k) (by simpa) l0.le
  have low := Sys.hull_nonneg (X := sys N A) (k := k) l0.le
  have raw := Cut.excess_mul_hull_eq_rawHull (A := A) kn l0.le
  rw [Sys.hull_sys N', div_le_iff₀ p'] at few fills
  simp only [Sys.rank_sys, Sys.raw_sys_eq_unnormalisedHull] at d g flat
  have ⟨u, v⟩ := rank_near sub d g
  have d0 : 0 ≤ δ := nonneg_of_mul_nonneg_left (dist_nonneg.trans d) p'
  have de : δ ≤ ε := le_of_mul_le_mul_right (by grw [← small, l]) μ0
  have ε0 := d0.trans de
  obtain ⟨M, m⟩ : ∃ M, IsMinimiser k Λ N' A' M := ⟨_, isMinimiser kn' l0.le _⟩
  have km := m.mem
  have share : exc M A' ≤ ε * exc N' A' := le_of_mul_le_mul_left (by linarith only [m.mul_share_le, few]) l0
  have codim : exc N' (M ⊔ N) ≤ 4 * ε * μ * exc N' A' := by
    rw [exc_sup_eq_sub_of_le sub]
    linear_combination fills - m.eq + rawHull_le (N := N) (A := A') l0.le km + (abs_le.1 (abs_unnormalisedHull_sub_le_inf kn l0.le A A')).2 + Λ * d + raw +
      mul_le_mul_of_nonneg_right v low + 2 * δ * exc N' A' * top + 3 * exc N' A' * small
  have big : (s - 5 * ε) * exc N' A' ≤ exc ((J ⊔ M) ⊓ N) A' := le_of_mul_le_mul_left (by
    have e : exc J (M ⊔ (J ⊔ M) ⊓ N) = exc J (M ⊔ N) := by
      rw [inf_comm, ← sup_inf_assoc_of_le _ le_sup_right, inf_comm, excess_inf_right_of_le₂ le_sup_left]
    linear_combination flat + rawHull_le (N := J) (A := A') (K := M ⊔ (J ⊔ M) ⊓ N) (k := k) μ0.le (by in_class) + e + excess_mono₃ j (le_refl (M ⊔ N)) + codim +
      μ * (excess_sup_le₂ M ((J ⊔ M) ⊓ N) A' + share)) μ0
  have w := mul_le_mul_of_nonneg_right de p'.le
  have w0 := mul_nonneg d0 p'.le
  refine hasSol_move (J := (J ⊔ M) ⊓ N) n a' n a (by in_class) inf_le_right inf_le_right (dist_comm (N ⊓ A) _ ▸ d) ?_ ?_
  · grw [inf_le_left (b := N), excess_sup_le₂, err, ← le_sup_left (a := A') (b := K), share]
    linear_combination (e + 8 * ε) * v + 2 * (δ * exc N' A') * (e1 + 8 * ε1) + 7 * w + 2 * w0
  obtain q | q := le_total 0 (s - 8 * ε)
  · nlinarith only [big, mul_le_mul_of_nonneg_left u q, w, mul_le_mul_of_nonneg_right s1 w0, mul_nonneg ε0 w0, w0]
  · linarith only [big, mul_le_mul_of_nonpos_left v q, w, mul_nonneg s0 w0, mul_le_mul_of_nonneg_right ε1 w0]

end RankTwoForms.Same.Cuts
