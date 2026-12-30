import Gln.GaussianModel.FormsAsCovers.QuantitativeTransport.Matching.KernelBound

noncomputable section
namespace FormsAsCovers.Rate.Match
open GaussianFoundations GaussianFoundations.Laurent GaussianFoundations.Laurent.Converse Lin.Sub Grand.Variety Sections
open GaussianFoundations.TestsBoundedBy (even odd)
open scoped Pointwise

variable {k F K : Type} [OpField k] [OpField F] [OpField K] [Consts k F] {j : k →ₒ K} {S : Sections k F} {M : Action S j} {α : Wild F K} {J R : ℕ}
  {δ δ' ε η ζ : ℝ} {N : Set (F × F)} {θ : F}

theorem exists_step {m : ℕ} {B : ℝ} (f : Fin (2 * R) → ℕ → ℝ) (up : ∀ a, ∀ i < m, f a i ≤ f a (i + 1)) (bound : ∀ a, f a m - f a 0 ≤ B) (m0 : 0 < m)
    (pos : 0 < ζ) (big : 2 * B ≤ m * ζ) : ∃ i < m, ∃ port : Fin R ↪ Fin (2 * R), ∀ a, f (port a) (i + 1) - f (port a) i ≤ ζ := by
  classical
  obtain ⟨i, l, h⟩ := Finset.exists_le_of_sum_le (Finset.nonempty_range_iff.2 m0.ne') (f := fun i => ∑ a, (f a (i + 1) - f a i)) (g := fun _ => R * ζ) (by
    rw [Finset.sum_comm]; simp only [Finset.sum_range_sub]; grw [bound]; simp; nlinarith [R.cast_nonneg (α := ℝ)])
  rw [Finset.mem_range] at l
  have few := ((Finset.card_nsmul_le_sum {a | ¬f a (i + 1) - f a i ≤ ζ} _ ζ fun a m => le_of_not_ge (Finset.mem_filter.1 m).2).trans
    (Finset.sum_le_univ_sum_of_nonneg fun a => sub_nonneg.2 (up a i l))).trans h
  rw [nsmul_eq_mul, mul_le_mul_iff_left₀ pos, Nat.cast_le] at few
  have := Finset.card_filter_add_card_filter_not (s := .univ) fun a => f a (i + 1) - f a i ≤ ζ
  obtain ⟨port, sub⟩ := Function.Embedding.exists_of_card_le_finset (α := Fin R) (s := {a | f a (i + 1) - f a i ≤ ζ})
    (by rw [Finset.card_univ] at this; rw [Fintype.card_fin] at this ⊢; omega)
  exact ⟨i, l, port, fun a => (Finset.mem_filter.1 (sub ⟨a, rfl⟩)).2⟩

theorem exists_gens {V Z : Set F} {μ d d' : ℝ} (cM : M.T.Countable) (steady : M.Steady α J ε) (dif : CompletesSampleToUnit k α ε d) (sep : S.Separates d' δ) (le : d' ≤ d) (d0 : 0 < d) (δ0 : 0 < δ)
    (δδ : 2 * δ' ≤ δ) (mV : S.Movable δ' V) (μ1 : 1 ≤ μ) (rich : 1 - δ' ≤ excess k μ V ∅) (fZ : Z.Finite) (off : V ⊆ far Z) :
    ∃ Γ : Gens M J δ' ε, Prod.fst '' Γ.U = V ∧ (∀ f ∈ Z, Lies Γ.Aᶜ f) ∧ d * (δ * μ * (J + 1)) * ‖Γ.γ‖ ≤ 1 := by
  obtain ⟨U, θ, h, rfl, l⟩ := mV.exists_far fZ off
  have := h.finite.fintype
  obtain ⟨A, cA, new, old⟩ := exists_sites (far_symm (Set.union_subset (Set.image_subset_iff.2 fun _ m => (l m).1) (Set.image_subset_iff.2 fun _ m => (l m).2))) fZ
    ((h.finite.image Prod.fst).union (h.finite.image Prod.snd))
  have big : 1 - δ ≤ excess k μ (Prod.snd '' U) ∅ := by
    obtain ⟨⟨y, small, near⟩, τ, e⟩ := And.intro h.near h.unit.exists_left_inv
    have a := excess_lmul (K := k) (Λ := μ) τ (Prod.snd '' U) ∅
    have b : excess k μ (Prod.fst '' U) ((τ * ·) '' (Prod.snd '' U)) ≤ ‖τ * y‖ := excess_le_norm <| Set.image_subset_iff.2 fun t m =>
      Submodule.mem_sup.2 ⟨_, Submodule.subset_span ⟨_, ⟨t, m, rfl⟩, rfl⟩, _, mul_dvd_mul_left τ (near t m), by simp [mul_sub, ← mul_assoc, e]⟩
    rw [Set.image_empty] at a
    linarith [(excess_triangle ..).trans (add_le_add b a), rank_mul_le_right τ y]
  have Λ0 : 0 < δ * μ * (J + 1) := by positivity
  obtain ⟨γ, c, p, q, small, good⟩ := steady.generates cM (s := fun a : U × Fin (J + 1) => a.1.1.2) (i := (·.2)) (fun a => ⟨h.mem _ a.1.2, a.2.is_le⟩) cA
    (lies_pi.2 fun a => new _ (.inr ⟨_, a.1.2, rfl⟩)) ⌊d * (δ * μ * (J + 1))⌋₊ <| dif _ _ _ _ Λ0 (by
      refine le_trans (by linarith) ((sep _ (h.finite.image _) (Set.image_subset_iff.2 h.mem) μ μ1 big J).trans (excess_mono le_rfl ?_ le_rfl))
      rintro _ ⟨_, ⟨t, m, rfl⟩, _, ⟨i, l, rfl⟩, rfl⟩
      exact ⟨(⟨t, m⟩, ⟨i, Nat.lt_succ_of_le l⟩), rfl⟩) (Nat.floor_le (by positivity))
  exact ⟨⟨U, θ, h, A, fun t m => lies_prod.2 ⟨new _ (.inl ⟨t, m, rfl⟩), new _ (.inr ⟨t, m, rfl⟩)⟩, γ, c, p, q, good⟩, rfl, old,
    (mul_le_mul (Nat.lt_floor_add_one _).le small (norm_nonneg _) (by positivity)).trans mul_inv_le_one⟩

theorem finite_ray {e μ} (r : Ray k F e μ δ) : r.prod.Finite := by
  refine .subset ?_ (r.prod_subset (L := r.trivial.toFinset.toList) (by simp))
  induction r.trivial.toFinset.toList with
  | nil => exact Set.finite_one
  | cons a l h => exact (r.finite a).mul h

theorem exists_family {e m : ℕ} [NeZero m] {V Z : Set F} (one : 1 ∈ V) (sub : V ⊆ Z) (fZ : Z.Finite) (h : ∀ g : Fin m → Laurent.Sym, S.HasRay δ e (⋃ i, (g i • ·) '' V)) :
    ∃ μ ≥ 1, ∃ (r : Ray k F e μ δ) (g : Fin m → Laurent.Sym), (Pairwise fun a b => (g a • ·) '' Z ⊆ far ((g b • ·) '' Z)) ∧ (∀ a, (g a • ·) '' Z ⊆ far r.prod) ∧
      S.Movable δ (⋃ i, (g i • ·) '' V) ∧ S.Movable δ r.prod ∧ excess k (e * μ) ((⋃ i, (g i • ·) '' V) * r.prod) ∅ ≤ δ := by
  have := fZ.to_subtype
  obtain ⟨T, cT, o⟩ := exists_lies (Subtype.val : Z → F)
  obtain ⟨g, -, apart⟩ := exists_copies Set.countable_empty cT (by simp) m
  obtain ⟨⟨_, p⟩, μ, μ1, r, few, _, q⟩ := h g
  obtain ⟨a, ea⟩ := exists_move_on even (Set.countable_iUnion fun i => fZ.countable.image (g i • ·))
  obtain ⟨b, eb⟩ := exists_move_on odd (finite_ray r).countable
  replace ea i z (m : z ∈ Z) : (b⁻¹ * a * g i) • z = b⁻¹ • ev (g i • z) := by rw [mul_smul, mul_smul, ← ea _ (Set.mem_iUnion_of_mem i ⟨z, m, rfl⟩)]; rfl
  replace eb f (m : f ∈ r.prod) : b⁻¹ • od f = f := inv_smul_eq_iff.2 (eb f m)
  refine ⟨μ, μ1, r, (b⁻¹ * a * g ·), fun i i' ne => ?_, ?_, ?_, q.movable (finite_ray r) ⟨[], by simp⟩, ?_⟩
  · rintro _ ⟨x, m, rfl⟩ _ ⟨y, n, rfl⟩
    simpa only [mul_smul, smul_apart_smul] using ((o.apply ⟨x, m⟩).image _).apart ((o.apply ⟨y, n⟩).image _) (apart ne)
  · rintro i _ ⟨x, m, rfl⟩ f n
    simpa only [ea i x m, eb f n] using (evenEmbedding_apart_oddEmbedding (g i • x) f).smul b⁻¹
  · simpa only [Set.image_iUnion, Set.image_image, mul_smul] using
      (p.movable (Set.finite_iUnion fun _ => (fZ.subset sub).image _) (Set.mem_iUnion_of_mem 0 ⟨1, one, smul_one _⟩)).copy (b⁻¹ * a)
  refine le_trans (excess_mono le_rfl ?_ (by simp)) ((excess_copy b⁻¹ ..).trans_le few)
  rintro _ ⟨_, ⟨_, ⟨i, rfl⟩, x, m, rfl⟩, f, n, rfl⟩
  exact ⟨_, mul_mem_tens (Set.mem_iUnion_of_mem i ⟨x, m, rfl⟩) n, by simp only [smul_mul', ea i x (sub m), eb f n]⟩

section
variable {x y : K} {N N' G : Set K} {Λ : Bool → K} {X : (lin K).Sub Bool}

theorem Joins.image {c : K} (h : Joins x y J ((· * c) '' N) G Λ X η ζ) (big : 1 - ε ≤ ‖c‖) (l : ∀ b, Commute c (Λ b * x)) (com : ∀ g ∈ insert y G, Commute c g) :
    Joins x y J N G Λ ((dg fun _ => c).image X) (η + ε) ζ := by
  refine ⟨fun b => ?_, le_trans (rk_mono (times_le.2 ?_)) (h.graph.trans (by have := rank_mul_le_left 1 c; simp only [one_mul, OpField.norm_one] at this; linarith)), fun g m => le_trans (le_of_eq ?_) (((dg fun _ => c).excess_image_le₄ ..).trans (h.keeps g m))⟩
  · rw [show ((dg fun _ => c).image X).map (.pull fun _ : Unit => b) = (dg fun _ => c).image (X.map (.pull fun _ => b)) by ext; simp [Pi.mul_def]]
    have a := (dg fun _ : Unit => c).excess_image_le₄ ⊤ (X.map (.pull fun _ => b))
    have l := (rk_line fun _ => c).ge.trans (rk_mono (line_le.2 (Lin.Map.mem_image.2 ⟨1, trivial, by simp⟩) : _ ≤ (dg fun _ : Unit => c).image ⊤))
    rw [excess_of_ge₂ le_top, rk_top, Nat.card_unique] at a
    push_cast at a; linarith [l.trans (rk_le_rk_add_excess _ ((dg fun _ => c).image (X.map (.pull fun _ => b)))), h.onto b]
  · rintro _ ⟨t, m, rfl⟩ _ n'
    obtain ⟨z, n, rfl⟩ := Lin.Map.mem_image.1 n'
    refine Eq.subst (motive := (· ∈ times _ X)) (funext fun b => ?_) (mem_times ⟨(t.1 * c, t.2), ⟨⟨_, m.1, rfl⟩, m.2⟩, rfl⟩ n)
    simp only [operator_coe_apply_eq, Pi.mul_apply, mul_assoc, ((l b).pow_right _).left_comm, ((com y (.inl rfl)).pow_right _).left_comm]
  congr 1; ext; simp [Pi.mul_def, (com g (.inr m)).left_comm]

theorem Joins.perm (h : Joins x y J N G Λ X η ζ) {g : Laurent.Sym} (fx : g • x = x) (fy : g • y = y) (fix : ∀ z ∈ N ∪ G, g • z = z) :
    Joins x y J N G (g • Λ) (perm g X) η ζ := by
  refine ⟨fun b => by simpa only [← Hom.map_map, Emb.rk_eq] using h.onto b, le_trans (le_of_eq ?_) (((GaussianFoundations.perm g).rk_eq _).trans_le h.graph), fun z m => ?_⟩
  · simp only [times, Grand.Transport.perm_spread, Grand.Transport.spread_image]
    exact congrArg _ (Grand.Transport.spread_congr fun t m b => by simp only [← map_smul, smul_mul', smul_pow', fx, fy, fix _ (.inl m.1), Pi.smul_apply])
  simpa only [dg, Grand.Transport.perm_diag, ← map_smul, fix _ (.inr m)] using ((GaussianFoundations.perm g).excess_hom_eq ..).trans_le (h.keeps z m)

end

theorem Result.matching [Serves k F] {T C : Set Site} {c : F} {G : Set K} {g : Laurent.Sym} (cM : M.T.Countable) (h : S.Moved δ 1 N θ) (oC : Lies C c) (cT : T.Countable)
    (new : ∀ t ∈ (g • ·) '' N, Lies T t.2) (mc : c ∈ S.sec 1) (old : Lies Tᶜ c) (big : 1 - ε ≤ ‖M.π 1 c‖) (ends : ∀ g ∈ G, M.IsEnd g)
    (r : Result K M.x M.y J R ((fun t => M.π 1 t.2 * M.π 1 c) '' ((g • ·) '' N)) G (M.T ∪ even '' C ∪ even '' T) (even '' T) η ζ) :
    Nonempty (M.Matching R J (Prod.snd '' N) G (η + ε) ζ) := by
  obtain ⟨m, X, lies, off, joins⟩ := r
  rw [← Set.image_image (· * M.π 1 c)] at joins
  replace joins := joins.image big (fun b => ((M.lies mc oC).apart (lies b) (Set.disjoint_left.2 fun _ a b => b (.inl a))).commute.mul_right (M.commute_x mc).symm)
    (Set.forall_mem_insert.2 ⟨(M.commute_y mc).symm, fun g m => ((ends g m).π mc).symm⟩)
  replace off : On (even '' T)ᶜ ((dg fun _ => M.π 1 c).image X) := (On _).relImage (Grand.Transport.on_diag fun _ => (toOp K).lies_iff.2 ((M.lies mc old).mono
    (Set.union_subset (M.subset.trans Grand.Transport.odd_subset) (Set.image_compl_subset even.injective)))) off
  generalize (dg fun _ => M.π 1 c).image X = X at off joins
  obtain ⟨⟨A, cA, oA⟩, B, cB, oB⟩ := And.intro (exists_lies m.Λ) (Site.exists_large (eventually_on X))
  obtain ⟨f, fix, sub⟩ := Grand.Transport.exists_perm_into (cM.union (cT.image even)) (cA.union cB) M.large
  have keep {z : K} (l : Lies M.T z) : f • z = z := l.fixed fun s m => fix s (.inl m)
  replace joins := joins.perm (keep M.lies_x) (keep M.lies_y) (by
    rintro _ (⟨t, m, rfl⟩ | m); exacts [(M.lies ((h.copy g).mem t m) (new t m)).fixed fix, keep (ends _ m).lies])
  have oΛ b : Lies M.B ((f • m.Λ) b) := (((oA.apply b).inter (lies b)).image f).mono <|
    ((Set.image_mono (by grind)).trans sub).trans (by grind)
  have oX : On (.range odd) (perm f X) := ((Lies.inter (x := X) oB off).image f).mono <| Set.image_subset_iff.2 fun s m => by
    by_cases t : s ∈ M.T
    exacts [Set.mem_preimage.2 ((fix s (.inl t)).symm ▸ M.subset t), (M.free (sub ⟨s, ⟨.inr m.1, not_or.2 ⟨t, m.2⟩⟩, rfl⟩).1).1]
  refine ⟨⟨f • m.Λ, m.T, m.disjoint, m.subset, fun b => by rw [Pi.smul_apply, Polynomial.aeval_smul, m.root, smul_zero]⟩, _, oΛ, oX, joins.onto, ?_, joins.keeps⟩
  obtain ⟨x, all⟩ := Set.countable_iff_exists_subset_range.1 (h.finite.image Prod.snd).countable
  obtain ⟨_, ⟨τ, rfl⟩, -, swap⟩ := Serves.out (K := k) (F := F) g ∅ x Set.countable_empty (by simp)
  refine le_trans (rk_mono (Grand.Transport.spread_le_iff.2 ?_)) (((dg fun _ => ev (j ↑τ⁻¹)).rk_image_le _).trans joins.graph)
  rintro ⟨_, i⟩ ⟨⟨t, k, rfl⟩, l⟩ z n
  have e : M.π 1 (g • t.2) * ev (j τ) = ev (j τ) * M.π 1 t.2 := by
    obtain ⟨a, e⟩ := all ⟨t, k, rfl⟩
    rw [← M.mul_const (S.copy g (h.mem t k)), ← M.const, ← M.mul (S.const 0 _) (h.mem t k), ← e]; exact congrArg _ (swap a).symm
  have com b : Commute (((f • m.Λ) b * M.x) ^ i * M.y ^ (J - i)) (ev (j τ)) :=
    (((((oΛ b).mono (M.free.trans Set.sdiff_subset)).apart (lies_ev _) disjoint_halves.symm).commute.mul_left (M.commute_ev M.lies_x _)).pow_left _).mul_left
      ((M.commute_ev M.lies_y _).pow_left _)
  refine Lin.Map.mem_image.2 ⟨_, mem_times ⟨(_, i), ⟨⟨_, ⟨t, k, rfl⟩, rfl⟩, l⟩, rfl⟩ (Op.apply_mem (On.indep_compl oX
    (Op.lies_iff.1 ((toOp K).lies_iff.2 ((lies_ev (j τ)).mono disjoint_halves.subset_compl_right)))) n), funext fun b => ?_⟩
  change ev (j ↑τ⁻¹) * (M.π 1 (g • t.2) * (((f • m.Λ) b * M.x) ^ i * M.y ^ (J - i)) * (ev (j τ) * z b)) = M.π 1 t.2 * (((f • m.Λ) b * M.x) ^ i * M.y ^ (J - i)) * z b
  rw [mul_assoc, (com b).left_comm, ← mul_assoc (M.π 1 _), e]
  simp [← mul_assoc, ← map_mul]

end FormsAsCovers.Rate.Match
