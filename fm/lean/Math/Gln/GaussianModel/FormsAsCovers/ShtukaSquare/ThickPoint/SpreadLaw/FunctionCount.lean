import Gln.GaussianModel.FormsAsCovers.ShtukaSquare.GaussPoints.Pencils
import Gln.GaussianModel.FormsAsCovers.ShtukaSquare.GaussPoints.Schwarz

noncomputable section

namespace FormsAsCovers.Blur.Thick.Slides
open Grand GaussianFoundations GaussianFoundations.Galois Maass Finset Filter Lin.Sub FormsAsCovers.Blur.Gauss
open Function (update)
open GaussianFoundations.Motives (Qbar)

variable {σ ι : Type} [Finite ι] {τ : Scale} {L : Lin} [World L] {W : AllFields τ L} {T T' : Set Site} {𝒢 𝒢' : Set (σ → Qbar)} {q D h ε q' D' h' ε' θ : ℝ}
  {Z Z' : (σ → Qbar) → L.Sub Unit}

variable (W) in
structure Thin (T : Set Site) (𝒢 : Set (σ → Qbar)) (q D h ε : ℝ) (Z : (σ → Qbar) → L.Sub Unit) : Prop where
  nonneg : 0 < q ∧ 0 ≤ D ∧ 0 ≤ h ∧ 0 ≤ ε
  on (x) : On T (Z x)
  rank {x} : x ∈ 𝒢 → 1 - rk (Z x) ∈ Set.Icc (q * (1 - ε)) q
  out {x} : x ∈ 𝒢 → ∀ d, ∃ Y : (line W).Ω.Sub Unit, On T Y ∧ Bdl Y ∧ ht Y ≤ q * D ∧ 1 - rk Y ≤ q ∧
    ∀ c : Qbar, x + c • d ∈ 𝒢 → ∀ θ > 0, dist (red (θ • (line W).div c) Y) (red _ ((line W).emb (Z (x + c • d)))) ≤ q * (h * θ + ε)

namespace Thin

theorem bot : Thin W ∅ 𝒢 1 0 0 0 fun _ => (⊥ : L.Sub Unit) :=
  ⟨by simp, fun _ => Class.bot _, by simp, fun _ _ => ⟨⊥, Class.bot _, Class.bot _, by simp, by simp, by simp⟩⟩

theorem mono (a : Thin W T 𝒢 q D h ε Z) (t : T ⊆ T') (g : 𝒢' ⊆ 𝒢) (l : D ≤ D') (k : h ≤ h') (e : ε ≤ ε') : Thin W T' 𝒢' q D' h' ε' Z := by
  have ⟨q0, D0, h0, e0⟩ := a.nonneg
  exact ⟨⟨q0, D0.trans l, h0.trans k, e0.trans e⟩, fun x => On.mono (a.on x) t, fun m => ⟨le_trans (by gcongr) (a.rank (g m)).1, (a.rank (g m)).2⟩, fun m d =>
    (a.out (g m) d).imp fun Y ⟨o, b, s, r, n⟩ => ⟨On.mono o t, b, s.trans (by gcongr), r, fun c m θ p => (n c (g m) θ p).trans (by gcongr)⟩⟩

theorem sup (a : Thin W T 𝒢 q D h ε Z) (b : Thin W T' 𝒢 q' D' h' ε' Z') (apart : Disjoint T T') :
    Thin W (T ∪ T') 𝒢 (q * q') (D + D') (h + h') (ε + ε') fun x => Z x ⊔ Z' x := by
  have ⟨q0, D0, h0, e0⟩ := a.nonneg; have ⟨q1, D1, h1, e1⟩ := b.nonneg
  have indep {K : Lin} [Sited K] {X Y : K.Sub Unit} (x : On T X) (y : On T' Y) : Indep X Y := by
    have := On.mono y apart.subset_compl_left; sites
  have mul {K : Lin} [Tensor K] {X Y : K.Sub Unit} (x : On T X) (y : On T' Y) : 1 - rk (X ⊔ Y) = (1 - rk X) * (1 - rk Y) := by
    simpa [Gauss.corank₃, mul_comm] using corank_sup_pow (indep x y)
  have pos {K : Lin} [Ranked K] (X : K.Sub Unit) : 0 ≤ 1 - rk X := by simpa [Gauss.corank₃] using Gauss.corank_nonneg₃ X
  refine ⟨⟨by positivity, by positivity, by positivity, by positivity⟩, fun x => Class.sup _ (On.inl (a.on x)) (On.inr (b.on x)), fun {x} m => ?_, fun {x} m d => ?_⟩
  · rw [mul (a.on x) (b.on x)]
    have ⟨_, u⟩ := a.rank m; have ⟨_, v⟩ := b.rank m
    exact ⟨by nlinarith [mul_nonneg (sub_nonneg.2 u) (sub_nonneg.2 v)], mul_le_mul u v (pos _) q0.le⟩
  obtain ⟨Y, o, bd, size, r, near⟩ := a.out m d
  obtain ⟨Y', o', bd', size', r', near'⟩ := b.out m d
  refine ⟨Y ⊔ Y', Class.sup _ (On.inl o) (On.inr o'), Class.sup _ bd bd', ?_, (mul o o').trans_le (mul_le_mul r r' (pos _) q0.le), fun c m θ p => ?_⟩
  · have := ht_sup_pow bd bd' (indep o o')
    simp only [pow_unit, Nat.card_unique, Nat.cast_one] at this
    linarith [mul_le_mul r size' (Degrees.ht_nonneg bd') q0.le, mul_le_mul r' size (Degrees.ht_nonneg bd) q1.le]
  have V := (line W).posDiv c p
  have u := dist_red_sup_le V (indep o o') (indep ((line W).emb.on (a.on (x + c • d))) o')
  have v := dist_red_sup_le V (indep ((line W).emb.on (a.on (x + c • d))) o').symm (indep ((line W).emb.on (a.on (x + c • d))) ((line W).emb.on (b.on (x + c • d)))).symm
  simp only [pow_unit, distAt_eq V, sup_comm _ ((line W).emb (Z _))] at u v
  grw [Hom.map_sup, dist_triangle _ (red _ ((line W).emb (Z (x + c • d)) ⊔ Y')), u, v, near c m θ p, near' c m θ p, r', Emb.rk_eq, (a.rank m).2]
  exacts [le_of_eq (by ring), pos _, pos _]

protected theorem perm (a : Thin W T 𝒢 q D h ε Z) (g : Equiv.Perm Site) : Thin W (g '' T) 𝒢 q D h ε fun x => perm g (Z x) := by
  refine ⟨a.nonneg, fun x => On.image (a.on x) g, fun m => by simpa using a.rank m, fun m d => ?_⟩
  obtain ⟨Y, o, bd, size, r, near⟩ := a.out m d
  refine ⟨perm g Y, On.image o g, by simpa, by rwa [Invariant.ht_perm _ bd], by simpa using r, fun c m θ p => le_of_eq_of_le ?_ (near c m θ p)⟩
  rw [← distAt_eq ((line W).posDiv c p), ← distAt_eq ((line W).posDiv c p), SitedFieldEmbedding.map_perm]; simp

theorem image {I : (σ → Qbar) → L.Sub ι} {R : L.Sub (ι ⊕ Unit)} (nonneg : 0 < q ∧ 0 ≤ D ∧ 0 ≤ h ∧ 0 ≤ ε) (r : On T R)
    (member : ∀ x d, ∃ Y, (line W).Member T (q * D) (q * h / 3) (fun c => I (x + c • d)) Y)
    (least : ∀ x ∈ 𝒢, ∀ y, rk (I x ⊓ R.map .fst) ≤ rk (I y ⊓ R.map .fst) + q * ε / 2 ∧ rk (I x ⊓ R.comap .inl) ≤ rk (I y ⊓ R.comap .inl) + q * ε / 2)
    (rank : ∀ x ∈ 𝒢, 1 - rk (R.relImage (I x)) ∈ Set.Icc (q * (1 - ε')) (q * (1 - ε))) (le : ε ≤ ε') : Thin W T 𝒢 q D h ε' fun x => R.relImage (I x) := by
  have ⟨q0, D0, h0, e0⟩ := nonneg
  refine ⟨⟨q0, D0, h0, e0.trans le⟩, fun x => (member x 0).elim fun _ m => by have := m.on_value 0; simp only [smul_zero, add_zero] at this; sites,
    fun m => ⟨(rank _ m).1, by nlinarith [(rank _ m).2]⟩, fun {x} good d => ?_⟩
  obtain ⟨Y, m⟩ := member x d
  have loss (X : L.Sub ι) {c} (l : ∀ c' : Qbar, rk (I (x + c • d) ⊓ X) ≤ rk (I (x + c' • d) ⊓ X) + q * ε / 2) {θ : ℝ} (p : 0 < θ) :
      (red (θ • (line W).div c)).loss Y ((line W).emb X) ≤ q * h / 3 * θ + q * ε / 2 := by
    suffices rk (I (x + c • d) ⊓ X) - q * ε / 2 - rk (Y ⊓ (line W).emb X) ≤ 0 by linarith [le_of_abs_le (m.abs_count_le X c p)]
    by_contra! z
    obtain ⟨k, big⟩ := exists_lt_nsmul (sq_pos_of_pos z) (4 * (q * D) * (q * h / 3))
    obtain ⟨s, rfl⟩ := Infinite.exists_subset_card_eq Qbar k
    exact (m.card_le X z (s := s) fun c _ => by linarith [l c]).not_gt (by simpa using big)
  have near (c : Qbar) (good : x + c • d ∈ 𝒢) (θ : ℝ) (p : 0 < θ) :
      dist (red (θ • (line W).div c) (((line W).emb R).relImage Y)) (red _ ((line W).emb (R.relImage (I (x + c • d))))) ≤ q * (h * θ + ε) := by
    have rel (Y) : dist (red (θ • (line W).div c) (((line W).emb R).relImage Y)) ((red _ ((line W).emb R)).relImage (red _ Y)) ≤
        (red (θ • (line W).div c)).loss Y ((line W).emb (R.map .fst)) + (red (θ • (line W).div c)).loss Y ((line W).emb (R.comap .inl)) := (Spec.relLoss_le ..).trans (by
      simp only [Spec.mapLoss, ← red_map _ ((line W).neutral R), Spec.rk_eq, Hom.map_map, Hom.map_comap]; linarith)
    have e X : (red (θ • (line W).div c)).loss ((line W).emb (I (x + c • d))) ((line W).emb X) = 0 := by
      rw [← Spec.dist_sup_eq_loss, red_sup ((line W).neutral _) ((line W).neutral _), dist_self]
    have zero := rel ((line W).emb (I (x + c • d)))
    rw [e, e, add_zero] at zero
    grw [Hom.map_relImage, dist_le_zero.1 zero, dist_triangle _ ((red _ ((line W).emb R)).relImage (red _ Y)), rel, loss _ (fun _ => (least _ good _).1) p,
      loss _ (fun _ => (least _ good _).2) p, dist_relImage, dist_self, m.dist_le c p]
    linarith
  obtain ⟨bd, size⟩ := hasSize_zero.1 (show HasSize (((line W).emb R).relImage Y) (q * D) 0 by
    simpa using (HasSize.of_neutral ((line W).neutral R)).relImage (.of_height_le₂ m.bdl m.ht_le))
  refine ⟨_, by have := m.on; have := (line W).emb.on r; sites, bd, size, Pencil.Line.le_of_forall_mul (h := q * h) fun θ p => ?_, fun c m θ p => (near c m θ p).trans (by gcongr)⟩
  have := neg_le_of_abs_le ((abs_rk_sub_le ..).trans (near 0 (by simpa) θ p))
  simp only [Spec.rk_eq, Emb.rk_eq, zero_smul, add_zero] at this
  linarith [(rank x good).2]

theorem excess_le_liouville (a : Thin W T 𝒢 q D h ε Z) {x d} (m : x ∈ 𝒢) {s : Finset Qbar} (ne : s.Nonempty) {X} {b : ℝ} (l : ∀ c ∈ s, x + c • d ∈ 𝒢 ∧ exc X (Z (x + c • d)) ≤ b) (p : 0 < θ) :
    exc X (Z x) ≤ b + q * (2 * (h * θ + ε) + D / (θ * #s)) := by
  obtain ⟨Y, -, bd, size, -, near⟩ := a.out m d
  have const (c y) : exc (red (θ • (line W).div c) ((line W).emb X)) (red _ ((line W).emb (Z y))) = exc X (Z y) := by
    rw [exc, ← red_sup ((line W).neutral _) ((line W).neutral _), ← Hom.map_sup]; simp only [Spec.rk_eq, Emb.rk_eq, exc]
  have sum := sum_loss_le (S := s) (fun c _ => ((line W).posDiv c p).nonneg) (((line W).disjoint_smul p.le).set_pairwise _) ((line W).neutral X).1 bd
  simp only [((line W).neutral X).2, zero_add, map_smul, (line W).divisorDegree_div, smul_eq_mul, mul_one] at sum
  grw [← card_nsmul_le_sum _ _ (θ * (exc ((line W).emb X) Y - b - q * (h * θ + ε))) fun c k => ?_, nsmul_eq_mul, size, ← mul_assoc, mul_comm _ θ, ← le_div_iff₀' (by positivity), mul_div_assoc] at sum
  · have := near 0 (by simpa) θ p
    rw [zero_smul, add_zero] at this
    grw [← const 0, excess_triangle₄ _ (red _ Y), Spec.excess_spec_le, excess_le_dist₂ (red _ Y), this]; linarith
  gcongr
  have := excess_triangle₄ (red (θ • (line W).div c) ((line W).emb X)) (red _ ((line W).emb (Z (x + c • d)))) (red _ Y)
  grw [const, (l c k).2, excess_le_dist₂ (red _ ((line W).emb (Z _))), dist_comm, near c (l c k).1 θ p] at this
  simp only [excess_eq_rank_sub_rank_inf₂, Spec.loss, Spec.rk_eq] at this ⊢; linarith

end Thin

def IsAmple (𝒢 : Set (σ → Qbar)) : Prop := ∀ x ∈ 𝒢, ∀ d, ∀ᶠ c : Qbar in cofinite, x + c • d ∈ 𝒢

theorem Thin.exists_grid [Fintype σ] (a : Thin W T 𝒢 q D h ε Z) (ample : IsAmple 𝒢) {G : ℕ} (G0 : 0 < G) (p : 0 < θ) {α : Type} [Finite α] [Nonempty α] (x : α → σ → Qbar) (good : ∀ i, x i ∈ 𝒢) :
    ∃ X, On T X ∧ exc ⊤ X ≤ G ^ Fintype.card σ * q ∧ ∀ i, exc X (Z (x i)) ≤ Fintype.card σ * (q * (2 * (h * θ + ε) + D / (θ * G))) := by
  classical
  have key (J : Finset σ) : ∀ {α : Type} [Finite α] (x : α → σ → Qbar), (∀ i, x i ∈ 𝒢) → ∃ U : Finset (σ → Qbar), #U ≤ G ^ #J ∧ ∀ i, (∀ t ∈ U, J.piecewise t (x i) ∈ 𝒢) ∧
      ∀ X, (∀ t ∈ U, X ≤ Z (J.piecewise t (x i))) → exc X (Z (x i)) ≤ #J * (q * (2 * (h * θ + ε) + D / (θ * G))) := by
    induction J using Finset.induction with
    | empty => exact fun x m => ⟨{0}, by simp, fun i => ⟨by simp [m], fun X l => by simp [excess_eq_zero₂.2 (by simpa using l : X ≤ Z (x i))]⟩⟩
    | insert j J out ih =>
      intro α _ x m
      have move (y : σ → Qbar) (c) : y + (c - y j) • Pi.single j 1 = update y j c := by ext k; by_cases e : k = j <;> simp [e]
      have : ∀ᶠ c in cofinite, ∀ i, update (x i) j c ∈ 𝒢 := eventually_all.2 fun i => by
        simpa only [move] using (sub_left_injective (b := x i j)).tendsto_cofinite.eventually (ample _ (m i) (Pi.single j 1))
      obtain ⟨s, sub, card⟩ := (frequently_cofinite_iff_infinite.1 this.frequently).exists_subset_card_eq G
      obtain ⟨U, few, k⟩ := ih (fun i : α × s => update (x i.1) j i.2) fun i => sub i.2.2 _
      have eq (t y : σ → Qbar) (c) : (insert j J).piecewise (update t j c) y = J.piecewise t (update y j c) := by
        ext k; by_cases e : k = j <;> simp [piecewise, e, out]
      refine ⟨image₂ (update · j) U s, by grw [card_image₂_le, few, card, card_insert_of_notMem out, pow_succ], fun i => ?_⟩
      simp only [forall_mem_image₂, eq]
      refine ⟨fun t u c v => (k (i, ⟨c, v⟩)).1 t u, fun X l => (a.excess_le_liouville (d := Pi.single j 1) (m i) ((card_pos.1 (card ▸ G0)).image (· - x i j))
        (forall_mem_image.2 fun c v => by rw [move]; exact ⟨sub v i, (k (i, ⟨c, v⟩)).2 X fun t u => l t u c v⟩) p).trans_eq ?_⟩
      rw [card_image_of_injective _ sub_left_injective, card, card_insert_of_notMem out]; push_cast; ring
  obtain ⟨U, few, k⟩ := key univ x good
  simp only [piecewise_univ, card_univ] at k few
  refine ⟨U.inf Z, inf_induction (Class.top _) (fun _ x _ => Class.inf _ x) fun t _ => a.on t, ?_, fun i => (k i).2 _ fun _ => inf_le⟩
  have := a.nonneg.1
  grw [excess_finsetInf_le₃, sum_le_card_nsmul _ _ q fun t u => by simpa [exc] using (a.rank ((k (Classical.arbitrary α)).1 t u)).2, nsmul_eq_mul, few, Nat.cast_pow]

theorem Thin.isPencil (a : Thin W T .univ q D h 0 Z) (c : T.Countable) (D0 : 0 < D) {N δ : ℝ} (N0 : 0 < N) (l : D * h ≤ δ ^ 2 * N) (x d) : IsPencil W q D N δ fun c => Z (x + c • d) := by
  obtain ⟨Y, -, bd, size, r, near⟩ := a.out (x := x) trivial d
  have q0 := a.nonneg.1
  have : q ≤ 1 - rk Y := Pencil.Line.le_of_forall_mul (h := q * h) fun θ p => by
    have := le_of_abs_le ((abs_rk_sub_le ..).trans (near 0 trivial θ p))
    simp only [Spec.rk_eq, Emb.rk_eq, zero_smul, add_zero] at this
    linarith [(a.rank (x := x) trivial).1]
  refine ⟨T, Y, ∅, c, fun _ => a.on _, bd, size, by simp [Gauss.corank₃, r.antisymm this]; positivity, by simp [N0.le], fun c _ => ?_⟩
  grw [distAt_eq ((line W).posDiv c (by positivity)), near c trivial _ (by positivity), add_zero, ← mul_div_assoc, mul_comm h, l, mul_div_cancel_right₀ _ N0.ne']

end FormsAsCovers.Blur.Thick.Slides
