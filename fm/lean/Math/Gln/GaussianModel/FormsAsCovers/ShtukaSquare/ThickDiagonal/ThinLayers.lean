import Gln.GaussianModel.FormsAsCovers.ShtukaSquare.ThickDiagonal.Main
import Gln.GaussianModel.FormsAsCovers.ShtukaSquare.ThickDiagonal.Affine
import Gln.GaussianModel.FormsAsCovers.ShtukaSquare.ThickDiagonal.Ranks
import Gln.GaussianModel.FormsAsCovers.ShtukaSquare.Smooth.Defs

noncomputable section
namespace FormsAsCovers.Blur.Diagonal.Fibre
open Grand hiding twist_eq twist_twist
open GaussianFoundations GaussianFoundations.Laurent Filter Topology Square Image
open QuaternionForms hiding red ulim len
open Grand.Variety (ev od)
open scoped ENNReal

variable {L : Lin} [World L] [Arith L] {n : ℕ} [HasField n] [NeZero n] {S : Square L n} {A : Set (Label n)} {θ t₀ t₁ μ ε : ℝ} {D : ℝ × ℝ}

section
variable {K : Fibre S} {X Y : Submodule K.Λ K.Amb}

theorem Agrees.family (h : K.Agrees) (grows : S.Grows) {ι : Type} {f : ι → S.R} {D : ι → ℝ × ℝ} (m : ∀ j, f j ∈ S.sec (D j)) (t : ℝ) :
    Tendsto (fun b => (S.G (⨆ j, S.im (f j) ((t, b) - D j)) ⊥).toReal / b ^ S.d) atTop (𝓝 (K.len (⨆ j, (K.Γ (t - (D j).1)).map (K.act (f j))))) := by
  have row (s : Finset ι) := h t fun j : s => m j
  have sub (b j) : S.im (f j) ((t, b) - D j) ≤ S.Γ (t, b) := by simpa using im_le (m j) ((t, b) - D j)
  have sub' : ⨆ j, (K.Γ (t - (D j).1)).map (K.act (f j)) ≤ K.Γ t := iSup_le fun j => by simpa using K.map_le (m j) (t - (D j).1)
  simp only [iSup_subtype] at row
  refine tendsto_order.2 ⟨fun c l => ?_, fun c l => (eventually_gt_atTop 0).mono fun b p => l.trans_le' ?_⟩
  · obtain ⟨s, small⟩ := K.exists_finset (Y := ⊥) sub' (K.G.eq_zero le_sup_left) (ENNReal.ofReal_pos.2 (sub_pos.2 l))
    replace small := ENNReal.toReal_lt_of_lt_ofReal small
    rw [sup_bot_eq, K.len_sub sub' (K.G.eq_zero (iSup₂_le_iSup ..)), sub_lt_sub_iff_left] at small
    filter_upwards [(row s).eventually_const_lt small, eventually_gt_atTop 0] with b l p
    exact l.trans_le (div_le_div_of_nonneg_right (ENNReal.toReal_mono (Square.ne_top (iSup_le (sub b))) (S.G.mono_left (iSup₂_le_iSup ..))) (by positivity))
  have pos := K.len_nonneg (X := ⨆ j, (K.Γ (t - (D j).1)).map (K.act (f j)))
  have mono : Monotone fun s : Finset ι => ⨆ j ∈ s, S.im (f j) ((t, b) - D j) := fun _ _ l => biSup_mono fun _ m => l m
  refine (div_le_iff₀ (by positivity)).2 (ENNReal.toReal_le_of_le_ofReal (by positivity) ?_)
  nth_rw 1 [iSup_eq_iSup_finset]; rw [S.G.iSup_left mono.directed_le]
  refine iSup_le fun s => (ENNReal.le_ofReal_iff_toReal_le (Square.ne_top (iSup₂_le fun j _ => sub b j)) (by positivity)).2 ((div_le_iff₀ (by positivity)).1 ?_)
  obtain ⟨w, le⟩ := Finite.exists_le fun j : s => (D j).2
  exact (ge_of_tendsto (tendsto_shift (row s) w) ((eventually_gt_atTop 0).mono fun _ q => by simpa only [iSup_subtype] using grows t (fun j : s => m j) le p q)).trans
    (K.len_mono sub' (K.G.eq_zero (iSup₂_le_iSup ..)))

theorem le_of_finite {F B : Set S.R} {c} (h : ∀ F' B' : Finset S.R, ↑F' ⊆ F → ↑B' ⊆ B → K.G (K.mul F' (K.mul B' X)) Y ≤ c) : K.G (K.mul F (K.mul B X)) Y ≤ c := by
  classical
  let Z (s : Finset F × Finset B) := K.mul (s.1.image Subtype.val) (K.mul (s.2.image Subtype.val) X)
  have mono : Monotone Z := fun _ _ l => K.mul_mono (Finset.image_subset_image l.1) (K.mul_mono (Finset.image_subset_image l.2) le_rfl)
  refine (K.G.mono_left ?_).trans ((K.G.iSup_left mono.directed_le Y).trans_le (iSup_le fun s => h _ _ (by simp) (by simp)))
  conv_lhs => simp only [mul, Submodule.map_iSup]
  exact iSup₂_le fun f x => iSup₂_le fun b y => le_iSup_of_le ({⟨f, x⟩}, {⟨b, y⟩}) (by simp only [Z, mul, Finset.image_singleton, Finset.coe_singleton, iSup_singleton, le_refl])

theorem part_ev (swaps : S.HasSwaps) (t) : K.G (K.part A θ D t) (K.mul (ev '' S.eqns A θ D) (K.Γ (t - D.1))) = 0 := by
  have le : K.mul (ev '' S.eqns A θ D) (K.Γ (t - D.1)) ≤ K.part A θ D t := K.mul_mono (Set.image_subset_iff.2 fun _ m => ⟨move_mem m.1 _, m.2.move _⟩) le_rfl
  have one (X) : K.mul {1} X = X := by ext; simp [mul]
  rw [← nonpos_iff_eq_zero, ← ENNReal.add_le_add_iff_right (K.ne_top (Y := ⊥) (le.trans K.part_le)), K.G.add_of_le le bot_le, zero_add, ← one (K.part ..)]
  refine le_of_finite fun _ B l sub => (K.G.mono_left ((K.mul_mono l le_rfl).trans (one _).le)).trans ?_
  obtain ⟨γ, e⟩ := Variety.exists_move_on TestsBoundedBy.even B.countable_toSet
  obtain ⟨c, m, c', -, inv, swap⟩ := swaps γ B
  refine (K.G.mono (iSup₂_le fun f x => ?_) (by simp)).trans (K.G.map_le (K.act c') _ ⊥)
  rintro _ ⟨ξ, y, rfl⟩
  refine ⟨_, K.le_mul (Set.mem_image_of_mem ev (sub x)) ⟨c • ξ, by simpa using K.smul_mem m y, rfl⟩, ?_⟩
  simp only [DistribSMul.toLinearMap_apply, ← mul_smul]
  rw [show ev f = _ from e f x, ← swap f x, ← mul_assoc, mul_eq_one_symm inv, one_mul]

theorem Large.thin (h : K.Large A μ t₀ t₁) (swaps : S.HasSwaps) (p : 0 < ε) : ∃ T ≥ (0 : ℝ), ∀ N : ℕ, ∃ ε' > 0, ∀ δ > (0 : ℝ), ∀ θ ≥ (0 : ℝ), θ + δ ≤ 1 →
    ∀ (D : ℝ × ℝ) (X : Fin N → Set S.R), (∀ i, X i ⊆ S.sec D ∧ (∀ f : S.R, ∀ x ∈ X i, ev f ⫫ x) ∧ S.IsSlight A δ ε' (X i)) → ∀ t ≥ 2 * t₁,
      K.G (K.mul (ev '' S.eqns A θ (θ • (t₁, T))) (K.mul (⋃ i, X i) (K.Γ (t - (θ • (t₁, T) + D).1))))
        (K.mul (ev '' S.eqns A (θ + δ) ((θ + δ) • (t₁, T))) (K.Γ (t - ((θ + δ) • (t₁, T)).1)) ⊔ K.ideal A t) ≤ .ofReal (ε * δ) := by
  have q := h.pos₁
  obtain ⟨T₀, k⟩ := h.reduced swaps
  obtain ⟨T, pT, lT, mixed⟩ := ((eventually_ge_atTop 0).and ((eventually_ge_atTop T₀).and (h.mixed (half_pos p)))).exists
  refine ⟨T, pT, fun N => ?_⟩
  obtain ⟨η, pη, small⟩ := exists_pos_mul_lt (half_pos p) N
  refine (k η pη).imp fun _ k => ⟨k.1, fun δ pδ θ pθ one D X rows t l => ?_⟩
  obtain ⟨a, pa, rfl⟩ : ∃ a ≥ 0, a + 2 * t₁ = t := ⟨_, sub_nonneg.2 l, sub_add_cancel ..⟩
  have le := K.eqns_le (A := A) (θ := θ) (D := θ • (t₁, T)) (t := 2 * t₁) (K.span_le (𝔞 := S.eqns A δ) (fun _ _ => And.left) _)
  replace mixed := le_of_tendsto ((h.tendsto_both pδ (by dsimp; nlinarith)).sub_const _) ((eventually_ge_atTop T).mono (mixed θ pθ δ pδ one))
  rw [← K.len_sub (Z := K.both ..) le (K.G.eq_zero (K.mul_mono le_rfl (le_iSup_of_le _ le_rfl))), ← ENNReal.le_ofReal_iff_toReal_le (K.ne_top le) (by positivity)] at mixed
  refine le_trans ?_ (ENNReal.ofReal_le_ofReal (show N • (η * δ) + ε / 2 * δ ≤ _ by rw [nsmul_eq_mul]; nlinarith))
  rw [ENNReal.ofReal_add (by positivity) (by positivity), ENNReal.ofReal_nsmul]
  refine (K.G.triangle _ ((K.mul (S.eqns A θ (θ • (t₁, T))) (K.span (S.eqns A δ) (2 * t₁ - θ * t₁))).map (K.act (S.theta (a, 0))) ⊔ K.ideal A (a + 2 * t₁)) _).trans
    (add_le_add ?_ ((K.G.sup_sup ..).trans ?_))
  · have e (F Z) : K.mul F (K.mul (⋃ i, X i) Z) = ⨆ i, K.mul F (K.mul (X i) Z) := by simp only [mul, iSup_iUnion, Submodule.map_iSup, iSup_comm (ι' := Fin N)]
    rw [e]
    refine (K.G.iSup_le_sum ..).trans ((Finset.sum_le_card_nsmul _ _ _ fun i _ => le_of_finite fun F B x y => ?_).trans_eq (by rw [Finset.card_fin]))
    obtain ⟨sub, apart, b, poly, near, row⟩ := rows i
    exact k.2 T lT δ pδ θ pθ one D B F (y.trans sub) ⟨b, poly, near, fun z m => row z (y m)⟩ (x.trans (Set.image_subset_iff.2 fun _ m => ⟨move_mem m.1 _, m.2.move _⟩))
      (fun _ m z n => let ⟨f, _, e⟩ := x m; e ▸ apart f z (y n)) a pa
  · rw [K.G.self, add_zero]
    refine (K.G.triangle ..).trans ((add_le_add ((K.G.map_le ..).trans mixed) (K.G.zero_trans (K.G.eq_zero ?_) (part_ev swaps _)).le).trans (add_zero _).le)
    grw [K.both_le_part, ← add_smul, part, K.map_comm fun _ _ => theta_comm .., K.map_le (theta_mem pa), part, add_sub_assoc]

end

variable {roots : S.HasRoots} (K : Fibre (affine roots))

abbrev twisted : Space₂ S.sec where
  Λ := K.Λ
  G := K.G
  Amb := K.Amb
  left := K.left
  comm := K.comm
  Γ D := (K.Γ D.1).map (K.act (S.theta D))
  smul_mem := by
    rintro D E s _ m ⟨ξ, x, rfl⟩
    refine ⟨_, K.smul_mem (s := S.twist (-D) s) (D := D) (by simpa) x, (mul_smul ..).symm.trans (.trans (congrArg (· • ξ) ?_) (mul_smul ..))⟩
    rw [← twist_eq, twist_twist, add_neg_cancel_comm]; exact theta_comm ..
  finite _ := ne_top_of_le_ne_top (K.ne_top le_rfl) ((K.G.anti_right (by simp)).trans (K.G.map_le _ _ ⊥))

def gens (𝔞 : Gens S.R) (t : ℝ) : Submodule K.Λ K.Amb := ⨆ p ∈ 𝔞, (K.Γ (t - p.1.1)).map (K.act (S.twist (-p.1) p.2))

theorem twisted_excess (𝔞 𝔟 D) : K.twisted.excess 𝔞 𝔟 D = K.G (K.gens 𝔞 D.1) (K.gens 𝔟 D.1) := by
  have e (𝔞) : K.twisted.ideal K.twisted.Γ 𝔞 D = (K.gens 𝔞 D.1).map (K.act (S.theta D)) := by
    simp only [gens, Submodule.map_iSup]
    refine biSup_congr fun p _ => (K.map_mul ..).symm.trans (.trans (congrArg (fun f => (K.Γ _).map (K.act f)) ?_) (K.map_mul ..))
    rw [← twist_eq, twist_twist, ← sub_eq_add_neg]; exact (theta_comm (S := S) ..).symm
  rw [Space₂.excess, e, e]
  exact K.G.map_eq (IsUnit.smul_bijective (α := (affine roots).R) (β := K.Amb) (isUnit_iff_rank.2 (by rw [← mul_one (S.theta D), ← twist_eq, norm_twist, norm_one]))).1 ..

variable {K}

theorem Agrees.isGeneric (h : K.Agrees) (grows : S.Grows) : S.IsGeneric K.twisted := fun 𝔞 𝔟 x y D => by
  have mem {𝔞 : Gens S.R} (x : 𝔞 ⊆ .all S.sec) (p : 𝔞) : S.twist (-p.1.1) p.1.2 ∈ (affine roots).sec p.1.1 := by simpa using (x p.2).out
  have lim {𝔞 : Gens S.R} (x : 𝔞 ⊆ .all S.sec) : Tendsto (fun b => (S.G (S.whole.ideal S.Γ 𝔞 (D.1, b)) ⊥).toReal / b ^ S.d) atTop (𝓝 (K.len (K.gens 𝔞 D.1))) := by
    rw [gens, iSup_subtype']
    refine (h.family (Grows.affine roots grows) (mem x) D.1).congr fun b => congrArg (ENNReal.toReal · / _) (.trans ?_ (len_theta (S := S) (-(D.1, b)) ..))
    simp only [affine_im_sub, twist_twist, add_neg_cancel, twist_zero, Space₂.ideal, Submodule.map_iSup, Submodule.map_bot, iSup_subtype]; rfl
  have fin {𝔞 : Gens S.R} (x : 𝔞 ⊆ .all S.sec) (D Z) : S.G (S.whole.ideal S.Γ 𝔞 D) Z ≠ ∞ := Square.ne_top (S.whole.isSub_Γ.ideal_le x)
  have fin' {𝔞 : Gens S.R} (x : 𝔞 ⊆ .all S.sec) (Z) : K.G (K.gens 𝔞 D.1) Z ≠ ∞ :=
    K.ne_top (t := D.1) (iSup₂_le fun p m => by simpa using K.map_le (mem x ⟨p, m⟩) (D.1 - p.1.1))
  simpa only [Space₂.ideal_union, show K.gens (𝔟 ∪ 𝔞) D.1 = K.gens 𝔟 D.1 ⊔ K.gens 𝔞 D.1 from iSup_union, len, Gauge.sup_left, sup_bot_eq, ENNReal.toReal_add (fin y _ _) (fin x _ _),
    ENNReal.toReal_add (fin' y _) (fin' x _), add_div, add_sub_cancel_left, twisted_excess, Space₂.excess.eq_1 S.whole] using (lim (Set.union_subset y x)).sub (lim y)

theorem Large.hasThinLayers (h : K.Large A μ t₀ t₁) (swaps : S.HasSwaps) : S.HasThinLayers K.twisted A := fun ε p => by
  obtain ⟨T, pT, thin⟩ := h.thin (swaps.affine roots) p
  refine ⟨(t₁, T), ⟨h.pos₁.le, pT⟩, fun N => (thin N).imp fun _ k => ⟨k.1, fun δ pδ θ pθ one D X rows => (eventually_ge_atTop (2 * t₁, 0)).mono fun E l => ?_⟩⟩
  refine le_trans ?_ (k.2 δ pδ θ pθ one D (S.twist (-D) '' X ·) (fun i => ⟨Set.image_subset_iff.2 fun _ m => by simpa using (rows i).1 m,
    fun f => Set.forall_mem_image.2 fun _ m => let ⟨x, e⟩ := (rows i).2.1 m
      by simpa only [twist_zero, e] using twist_apart (S := S) (D := 0) (E := -D) (Variety.evenEmbedding_apart_oddEmbedding f x), (rows i).2.2.affine roots⟩) E.1 l.1)
  have comm (D) (f : S.R) : ev (S.twist D f) = S.twist D (ev f) := (map_move _ (S.twist D) (by simp) f).symm
  rw [twisted_excess]
  refine K.G.mono (iSup₂_le ?_) (sup_le (iSup₂_le ?_) (iSup_le fun D => iSup₂_le fun f m => le_iSup₂_of_le (D, _) (.inr ((mem_affine_eqns roots).1 m)) (by simp)))
  · rintro _ ⟨_, ⟨_, ⟨f, x, rfl⟩, rfl⟩, _, ⟨z, y, rfl⟩, rfl⟩
    refine le_trans ?_ ((Submodule.map_mono (K.le_mul (Set.image_iUnion.le (Set.mem_image_of_mem (S.twist (-D)) y)))).trans
      (K.le_mul (Set.mem_image_of_mem ev ((affine_eqns roots).ge ⟨f, x, rfl⟩))))
    rw [← K.map_mul, comm, twist_mul (S := S), mul_twist (S := S), twist_twist, ← neg_add]
  · rintro _ ⟨f, m, rfl⟩
    exact le_iSup₂_of_le _ (.inl ⟨_, ⟨_, (mem_affine_eqns roots).1 m, rfl⟩, rfl⟩) (by simp only [comm, twist_twist, neg_add_cancel, twist_zero, le_refl])

end FormsAsCovers.Blur.Diagonal.Fibre
