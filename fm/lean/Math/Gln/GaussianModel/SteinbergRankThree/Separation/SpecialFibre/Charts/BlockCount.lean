import Gln.GaussianModel.SteinbergRankThree.Separation.SpecialFibre.Charts.Carriers
import Gln.GaussianModel.SteinbergRankThree.Separation.SpecialFibre.Charts.SeparatedSubspaces

namespace SteinbergRankThree.Separation.Coords.BezoutWitnessCost
open GaussianFoundations GaussianFoundations.Galois Maass MeasureTheory Finset Filter Topology

theorem excess_comap_le_mul_rk {L : Lin} [Tensor L] {κ : Type} [Finite κ] {T : Set Site} {R Y : L.Sub κ} {O Z : L.Sub Unit} {f : Mat κ Unit} (o : On T O)
    (z : On T Z) (y : On Tᶜ Y) (h : R ≤ O.comap f) (l : R ≤ Y) : exc R (Z.comap f) ≤ exc O Z * rk Y := calc
  _ ≤ exc ((O ⊓ Y.map f).comap f) ((Z ⊓ Y.map f).comap f) := excess_mono₃ (fun x m => ⟨h m, x, l m, rfl⟩) (Lin.Sub.comap_mono f inf_le_left)
  _ ≤ _ := excess_comap_le₄ ..
  _ = _ := isProduct_inf.excess_tensor_eq (On.indep_compl o ((On _).map y)) (On.indep_compl z ((On _).map y))
  _ ≤ _ := mul_le_mul_of_nonneg_left (rk_map_le f Y) (exc_nonneg ..)

variable [Datum] {K : Lin} [Tensor K] [Complete K] {ι B : Type} [Fintype ι] [Fintype B] {𝒞 : Coords K} {𝒮 : 𝒞.BezoutWitnessCost ι} {P : Val K} {y : ι → CMPoint}
  {c : Set Addr} {n : ℕ} {u : Fin n → ι → Addr} {κ : B → ℝ} {κ₀ : ℝ}

theorem exists_relations {T : B → Set Site} {β : B → ℝ} {O : B → Fin n → K.Sub Unit} {t ε : ℝ} (h : ∀ p, 𝒮.Carries y (T p) c t (κ p) (β p) u (O p))
    (d : Pairwise fun p q => Disjoint (T p) (T q)) (k : ∑ p, κ p ≤ κ₀) (s : c ⊆ unitCell) (o : IsOpen c) (t0 : 0 < t) (e : 0 < ε)
    (big : n * Fintype.card B * ε < n * volume.real c ^ Fintype.card ι / 𝒮.C - (1 + κ₀) ^ (3 * Fintype.card ι)) :
    ∃ R : K.Sub (Fin n × Unit), R ≠ ⊥ ∧ R ≤ .ker (.sumFst _) ∧ ∀ p, R ≤ .pi (O p) ∧ ∃ Y, On (T p)ᶜ Y ∧ R ≤ Y ∧ ε * β p * rk Y ≤ rk R := by
  classical
  choose I fin l X S α η h dis cT cost prod car using h
  let U := ⋃ i : Σ p, I p, S i.1 i.2
  have sub p i := (h p i).2.1
  let O' m := ⨆ Y : {Y // On U Y ∧ ∀ p, Y ≤ O p m}, Y.1
  let J p := (univ : Finset (I p)).map (.sigmaMk p)
  have dep := 𝒮.bezout y (Σ p, I p) (fun i => l i.1 i.2) (fun i => X i.1 i.2) (fun i => S i.1 i.2) (fun i => α i.1 i.2) (fun i => η i.1 i.2)
    (fun ⟨p, i⟩ => let ⟨m, s, a, e, r⟩ := h p i; ⟨m, (cT p).mono s, a, e, fun u => ⟨m.on_sites u, r u⟩⟩)
    (fun ⟨p, i⟩ ⟨q, j⟩ x => by
      obtain rfl | e := eq_or_ne p q
      exacts [dis p (by simpa using x), (d e).mono (sub p i) (sub q j)])
    c s o t t0 n u O' fun m v x => by
      choose w near le using fun p => car p m v x
      refine ⟨fun i => w i.1 i.2, fun i => near i.1 i.2, fun Y k => le_iSup_of_le
        ⟨({J | t ≤ ∑ i ∈ J, Real.exp (l i.1 i.2).scale / 𝒮.k (l i.1 i.2).coord (η i.1 i.2)} : Finset (Finset (Σ p, I p))).inf
          (·.sup fun i => X i.1 i.2 (w i.1 i.2)), ?_, fun p => le p _ fun J j => ?_⟩ (Finset.le_inf fun J j => k J (mem_filter.1 j).2)⟩
      · exact (On U).finsetInf fun _ _ => (On U).finsetSup fun i _ => On.mono ((h i.1 i.2).1.on_sites _) (Set.subset_iUnion_of_subset i le_rfl)
      · exact (inf_le (b := J.map (.sigmaMk p)) (mem_filter.2 ⟨mem_univ _, by rwa [sum_map]⟩)).trans (sup_map ..).le
  obtain ⟨R, le, nz, cr⟩ := dep (univ.image J) ε e (by
    refine lt_of_le_of_lt ?_ (big.trans_le (sub_le_sub_left (pow_le_pow_left₀ (add_nonneg zero_le_one (sum_nonneg fun i _ => ?_)) ?_ _) _))
    · gcongr; exact card_image_le
    · exact (div_pos (mul_pos (𝒮.cell _ _ (h i.1 i.2).2.2.2.1).1 (div_pos (Real.exp_pos _) (modulus_pos _))) t0).le
    · rw [Fintype.sum_sigma, add_le_add_iff_left]; exact (sum_le_sum fun p _ => cost p).trans k)
  obtain ⟨g, A, fix, -, -, off, w⟩ := exists_perm_fresh (S := U) (Set.countable_iUnion fun i => (cT i.1).mono (sub _ _)) (Set.countable_iUnion cT) R
  have e m : perm g (O' m) = O' m := On.fixed (on_iSup fun Y => Y.2.1) fix
  have le := (perm g).mono le
  simp only [Hom.map_inf, Lax.map_pi, e, Hom.map_comap, Lax.map_bot, le_inf_iff] at le
  refine ⟨perm g R, by rwa [Ne, ← rk_eq_zero, Emb.rk_eq, rk_eq_zero], le.2, fun p => ⟨fun x m => Lin.Sub.mem_pi.2 fun i =>
    (iSup_le fun Y => Y.2.2 p : O' i ≤ O p i) (Lin.Sub.mem_pi.1 (le.1 m) i), _, on_perm.2 (On.mono (Hall.crowd_on (on_perm.1 w)) ?_),
      (perm g).mono (cr (J p) (mem_image_of_mem _ (mem_univ p))), ?_⟩⟩
  · rintro x ⟨m | m, no⟩ k
    · have e := g.injective (fix _ m)
      rw [e] at m k
      obtain ⟨⟨q, i⟩, m⟩ := Set.mem_iUnion.1 m
      obtain rfl := d.eq (Set.not_disjoint_iff.2 ⟨x, sub q i m, k⟩)
      exact no (Set.mem_biUnion (x := (⟨q, i⟩ : Σ p, I p)) (by simp [J]) m)
    · exact Set.disjoint_left.1 off (Set.mem_iUnion_of_mem p k) m
  · have := Hall.le_surplus (S := ⋃ i ∈ J p, S i.1 i.2) (Class.bot _) (ε * β p) R
    rw [show ∏ i ∈ J p, α i.1 i.2 = β p from (prod_map ..).trans (prod p), Emb.rk_eq, Emb.rk_eq]
    rw [inf_bot_eq, rk_bot, mul_zero, sub_zero, Hall.surplus, sub_nonneg] at this
    exact this.trans (rk_mono inf_le_left)

theorem count_blocks {a : B → ℝ} {b : ℝ} {G : B → Fin n → Fin n → Prop} (h : ∀ p, 0 ≤ a p ∧ 𝒮.Simple P y c (κ p) (a p) b u (G p)) (k : ∑ p, κ p ≤ κ₀)
    (d : ∑ p, a p ≤ b) (all : ∀ i j, i ≠ j → (∃ p, G p i j) ∨ i < j ∧ ∑ p, a p ≤ 0) (s : c ⊆ unitCell) (o : IsOpen c) :
    n * volume.real c ^ Fintype.card ι ≤ 𝒮.C * (1 + κ₀) ^ (3 * Fintype.card ι) := by
  rw [← div_le_iff₀' 𝒮.pos]
  by_contra! big
  obtain ⟨ε, ε0, big⟩ := exists_pos_mul_lt (sub_pos.2 big) (n * Fintype.card B)
  obtain ⟨e, e0, small⟩ := exists_pos_mul_lt one_pos (Fintype.card B * (n * (n + 1)) : ℝ)
  obtain ⟨t, t0, w⟩ := ((eventually_gt_atTop 0).and (eventually_all.2 fun p => (h p).2 _ (mul_pos e0 ε0))).exists
  choose T β O car part using w
  have a0 p := mul_nonneg (h p).1 t0.le
  obtain ⟨θ, deep : b * t < θ, w⟩ := (eventually_mem_nhdsWithin.and (eventually_all.2 fun p =>
    (part p).eventually (a0 p) (mul_pos (mul_pos e0 ε0) (car p).pos).le)).exists
  replace deep : ∑ p, a p * t < θ := by rw [← sum_mul]; nlinarith
  obtain ⟨S, cS, w⟩ := Site.exists_large (eventually_all.2 fun p => (Site.eventually_subset (car p).countable).and (w p))
  obtain ⟨g, cop, -⟩ := exists_copies B Set.countable_empty cS Set.countable_empty (Set.empty_disjoint S)
  have W p := (w p).2.some.copy (g p)
  choose Z sev near using fun p => (W p).severed
  have ind := (ExactlySeparatedOn.prod sev cop.pairwise a0 ((sum_nonneg fun p _ => a0 p).trans deep.le)).independent deep fun i j x =>
    (all i j x).imp_right (.imp_right fun z => by rw [← sum_mul]; exact mul_nonpos_of_nonpos_of_nonneg z t0.le)
  obtain ⟨R, nz, rel, hull⟩ := exists_relations (fun p => (car p).copy (g p) (Set.image_mono (w p).1) (cS.image _)) cop.pairwise k s o t0 ε0 big
  have loss p i : exc (P.emb R) ((Z p i).comap (.pull (i, ·))) ≤ (n + 1) * e * rk R := by
    obtain ⟨le, Y, off, le', r⟩ := hull p
    refine (excess_comap_le_mul_rk ((W p).on i).2.1 ((sev p).choose_spec.2.2.1 i) (P.emb.on off) (fun x m => ?_) (P.emb.mono le')).trans ?_
    · have := P.emb.mono le m
      rw [Lax.map_pi, Lin.Sub.mem_pi] at this
      simpa using this i
    · grw [near p i, Emb.rk_eq, ← r, Fintype.card_fin]
      exacts [le_of_eq (by ring), rk_nonneg _]
  have dies : P.emb R ⊓ (univ.inf fun p => univ.inf fun i => (Z p i).comap (.pull (i, ·))) = ⊥ := by
    refine le_bot_iff.1 (ind ▸ le_inf (fun x m => ?_) (inf_le_of_left_le (by simpa using P.emb.mono rel)))
    simp only [Lin.Sub.mem_inf, Lin.Sub.mem_finsetInf, Lin.Sub.mem_comap, Mat.pull_app, Lin.Sub.mem_pi] at m ⊢
    exact fun i p k => m.2 p k i (mem_univ i)
  have := excess_univ_inf_le_card_mul fun p => excess_univ_inf_le_card_mul (loss p)
  rw [excess_eq_rank_sub_rank_inf₂, dies, Emb.rk_eq, rk_bot, Fintype.card_fin] at this
  nlinarith [(rk_nonneg R).lt_of_ne' (rk_eq_zero.not.2 nz)]

end SteinbergRankThree.Separation.Coords.BezoutWitnessCost
