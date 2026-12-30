import Gln.Reciprocity.FontaineMazur.JetTransfer.ExactContact.SheetContact
import Gln.Reciprocity.FontaineMazur.Cover.DegreeLowering.Amplification
import Gln.Reciprocity.FontaineMazur.LinearSystem.LocalPermutations

noncomputable section
open MetricLattice
namespace FontaineMazurTheory.Transfer
open Bundle Overlap
open DeRham (jointContact)

variable {Λ : DepthSpace} {A : Bundle Λ} {G : Ground Λ} {W ε : ℝ} {K : Type} [Fintype K] [Nonempty K]

theorem exists_nearEmbedding_of_terms (e : Subquotient A G.toBundle) (bot : e.sub ⊥ = ⊥) (shift : e.shift = 0) (dim : A.dim = 1)
    (hε : 0 < ε) (le : W ≤ 1 / e.ratio) (ge : 1 / e.ratio - ε ≤ W) (Θ : Terms G.toBundle W ε) :
    ∃ n : NearEmbedding A G.toBundle (4 * ε), ∀ X, n.sub X = Θ.sub (e.sub X) := by
  have pos := e.ratio_pos
  have hval (X) : val (e.sub X) = e.ratio * val X := by simpa [bot] using e.val_sub X
  have hdeg (Y : G.Lat) {X : A.Sub} (h : X.FinDeg) : Y.deg (e.sub X) = e.ratio * (e.lat Y).deg X := by
    simpa [bot, shift] using e.lat_deg_sub Y h
  have top : val (e.sub ⊤) = e.ratio := by rw [hval, A.val_top, dim, mul_one]
  rw [le_div_iff₀ pos] at le
  rw [sub_le_iff_le_add, div_le_iff₀ pos] at ge
  have one : e.ratio ≤ 1 := top ▸ (val_mono le_top).trans G.dim_eq.le
  replace ge : 1 - ε ≤ W * e.ratio := by nlinarith
  have up {x} (h : 0 ≤ x) : W * (e.ratio * x) ≤ x := by nlinarith
  have down {x y} (h : 0 ≤ x) (h' : x ≤ y) : x - ε * y ≤ W * (e.ratio * x) := by nlinarith
  have near (X) : |val (Θ.sub (e.sub X)) - val X| ≤ 4 * ε := by
    have h₀ := CompleteMetricLattice.val_nonneg X
    have h₁ : val X ≤ 1 := (val_mono le_top).trans dim.le
    have h₂ := Θ.le_val (e.sub X)
    rw [hval, min_eq_right ((up h₀).trans h₁)] at h₂
    rw [abs_le]; constructor <;> linarith [up h₀, down h₀ h₁, hval X ▸ Θ.val_le (e.sub X)]
  have low {N Δ U} (h : Supported (e.sub ⊤) N Δ U) : -Δ +ᵥ G.o ≤ Θ.lat N U :=
    (Lat.vadd_le_vadd h.neg_le le_rfl).trans base_le_supOver
  refine ⟨⟨fun X => Θ.sub (e.sub X), fun Δ Y Z => ∃ N U, Supported (e.sub ⊤) N Δ U ∧ e.lat U = Y ∧ Θ.lat N U = Z,
    fun _ _ => by rw [map_sup, Θ.sub_sup], near, fun {X} h => ?_, fun {Δ Y} h => ?_, ?_, ?_, ?_, ?_,
    fun {δ} h X => ?_, ?_⟩, fun _ => rfl⟩
  · have fin := e.finDeg_sub.2 h
    have deg : (e.sub X).deg = e.ratio * X.deg := by simpa using hdeg G.o h
    have k := Θ.degGE_sub ⟨fin, deg.ge⟩
    have neg : 0 ≤ -X.deg := by nlinarith [IsNeutral.deg_nonpos fin]
    exact ⟨k.1, by linarith [k.2, up neg]⟩
  · obtain ⟨U, hU, eq⟩ := e.exists_lat_window (Lat.vadd_le_vadd (neg_le_self h.nonneg) (le_refl G.o)) (Y := Y)
      (by simp [h.ge, h.le])
    exact ⟨_, -Δ, U, ⟨h.nonneg, le_rfl, neg_le_self h.nonneg, (Sub.le_cut ..).trans hU.1, hU.2⟩, eq, rfl⟩
  · rintro Δ _ _ ⟨N, U, h, rfl, rfl⟩
    exact ⟨⟨h.nonneg, by simpa using e.lat_mono h.boundedBy.ge, by simpa using e.lat_mono h.boundedBy.le⟩,
      h.nonneg, low h, Θ.lat_le h.ge h.boundedBy.le⟩
  · rintro Δ _ _ Δ' _ _ ⟨N, U, h, rfl, rfl⟩ ⟨N', U', k, rfl, rfl⟩
    exact ⟨_, _, h.sup k, h.lat_sup k, Θ.lat_sup h.ge k.ge⟩
  · rintro Δ _ _ ⟨N, U, h, rfl, rfl⟩ δ
    exact ⟨_, _, h.vadd δ, e.lat_vadd δ U, Θ.lat_vadd δ N U⟩
  · rintro Δ _ _ ⟨N, U, h, rfl, rfl⟩
    have eq := h.val_eq bot
    have k := h.val_amplify Θ G.dim_eq (by rwa [top])
    rw [dim, G.dim_eq, mul_one] at eq
    rw [eq] at k
    have h₀ : 0 ≤ val (e.lat U) - size N := by simpa [dim] using val_mono (e.lat_mono h.ge)
    have h₁ : val (e.lat U) - size N ≤ size Δ - size N := by simpa [dim] using val_mono (e.lat_mono h.boundedBy.le)
    have h₂ := mul_le_mul_of_nonneg_left (size_mono h.neg_le) hε.le
    rw [size_neg] at h₂
    rw [abs_le]; constructor <;> linarith [k.1, k.2, up h₀, down h₀ h₁]
  · exact ⟨_, ⟨-δ, (e.sub X).red δ, ⟨h, le_rfl, neg_le_self h, Sub.le_red ..,
      Sub.cut_mono (e.sub_le_sub.2 le_top) (Lat.le_vadd h _) le_rfl⟩, e.lat_red δ X, Θ.lat_red h _⟩, Overlap.redSum_le ..⟩
  rintro Δ _ _ ⟨N, U, h, rfl, rfl⟩ X hX
  have fin := e.finDeg_sub.2 .top
  have finF := (Θ.degGE_sub ⟨fin, le_rfl⟩).1
  obtain ⟨X₀, h₀⟩ : ∃ X₀, e.sub X₀ = harderNarasimhanStep U.deg ⊥ (e.sub ⊤) 0 := ⟨_, e.sub_res_of_mem (bot.le.trans bot_le) harderNarasimhanStep_le⟩
  have fin₀ : X₀.FinDeg := e.finDeg_sub.1 (h₀ ▸ finDeg_harderNarasimhanStep)
  have deficit : slopeDeficit U.deg ⊥ (e.sub ⊤) 0 = e.ratio * ((e.lat U).deg X₀ - (e.lat U).deg ⊤) := by
    rw [slopeDeficit_eq_harderNarasimhanStep _ (.bot fin), ← h₀, hdeg U fin₀, hdeg U .top]; ring
  have h₁ := (le_slopeDeficit _ 0 (hX.inf finF) bot_le inf_le_right).trans (Θ.slopeDeficit_le fin h.ge 0)
  have h₂ := up (nonneg_of_mul_nonneg_right (slopeDeficit_nonneg.trans deficit.le) pos)
  have h₃ := (Θ.lat N U).deg_supermodular hX finF
  have h₄ := Lat.le_vol_sub_of_vadd_le (low h) (le_top (a := X ⊔ Θ.sub (e.sub ⊤)))
  have h₅ : 1 - val (X ⊔ Θ.sub (e.sub ⊤)) ≤ 4 * ε := by
    linarith [(abs_le.1 (near ⊤)).1, A.val_top, val_mono (le_sup_right (a := X) (b := Θ.sub (e.sub ⊤)))]
  refine ⟨X₀, fin₀, ?_⟩
  rw [deficit] at h₁
  simp only [Lat.deg, IsNeutral.deg_top, size_neg, val_top, G.dim_eq] at h₁ h₂ h₃ h₄ ⊢
  linarith [IsNeutral.deg_nonpos (hX.sup finF), mul_le_mul_of_nonneg_left h₅ (size_nonneg h.nonneg)]

structure OnLeft (Θ : Terms G.toBundle W ε) (Θ' : Terms G.toBundle W 1) : Prop where
  s_eq : Θ'.s = Θ.s
  term_eq : ∀ X Y j, Θ'.term (G.tensor.left X ⊓ G.tensor.right Y) j = G.tensor.left (Θ.term X j) ⊓ G.tensor.right Y

variable (G) in
theorem exists_onLeft {a : ℝ} (ha : 0 ≤ a) (hε : 0 < ε) :
    ∃ W, W ≤ a ∧ a - ε ≤ W ∧ ∃ (Θ : Terms G.toBundle W ε) (Θ' : Terms G.toBundle W 1), OnLeft Θ Θ' := by
  obtain ⟨k, w, C, le, ge, small, deg, one, hC⟩ := G.exists_lines_weight ha hε
  have apart (j m n : ℕ) : Move.both (IndexRelabelling.factor (some j)) (.refl ℕ) m ≠ (IndexRelabelling.factor (none : Option ℕ)).trans IndexRelabelling.even n := by
    change (if m % 2 = 0 then 2 * IndexRelabelling.factor (some j) (m / 2) else 2 * (m / 2) + 1) ≠ 2 * IndexRelabelling.factor (none : Option ℕ) n
    split_ifs
    · simp
    · omega
  refine ⟨w * k, le, ge, ⟨.range k, fun j => G.tensor.map (G.copy₂ (Option.some_ne_none j)), C, deg,
    by simp [one, mul_comm], fun S δ hδ => ?_⟩,
    ⟨.range k, fun j => G.tensorOn _ _ (apart j), C, deg, by simp [one, mul_comm], fun S δ hδ => ?_⟩, rfl, fun X Y j => ?_⟩
  · have := G.le_spanMod (fun j : ℕ => {some j}) (R := fun j => (G.copy (some j)).sub S)
      (C := (G.copy (none : Option ℕ)).sub ∘ C) (w := w) (fun j => G.on_copy_self S)
      (fun i j h => G.on_copy (by simpa) S) (fun i j => G.on_copy (by simp) _)
      (fun i => Embedding.degGE_sub _ (deg i)) (fun u => by rw [← map_finset_sup, Embedding.val_sub, hC])
      (.range k) hδ hε (by
        simp only [Embedding.val_sub, Finset.sum_const, Finset.card_range, nsmul_eq_mul, ← mul_assoc]
        exact (mul_le_of_le_one_right (by positivity) ((val_mono le_top).trans G.dim_eq.le)).trans small)
    simpa [mul_assoc] using this
  · refine (mul_nonpos_of_nonneg_of_nonpos (size_nonneg hδ) (sub_nonpos.2 (min_le_left ..))).trans ?_
    exact le_of_eq_of_le (by simp) (add_le_add_left (val_mono (base_le_supOver (N := -δ +ᵥ G.o))) _)
  simp only [Terms.term, Ground.tensorOn_left, Ground.tensorOn_right, Tensor.map_left, Tensor.map_right, BoundedLatticeHom.comp_apply,
    Ground.copy₂_left, Ground.copy₂_right]
  simp only [G.left_eq, G.right_eq, Ground.copy, map_inf, G.rename_rename_sub, Move.even_trans_both, Move.odd_trans_both]
  exact inf_right_comm ..

theorem abs_val_inf'_sub_le {L : Type} [Lattice L] [ValuedLattice L] {f : L → L} {a b : L} {c : ℝ} {X Y : K → L}
    (sup : ∀ U ∈ Set.Icc a b, ∀ U' ∈ Set.Icc a b, f (U ⊔ U') = f U ⊔ f U')
    (lower : ∀ U ∈ Set.Icc a b, W * val U + c - ε ≤ val (f U)) (mem : ∀ κ, X κ ∈ Set.Icc a b) (le : ∀ κ, f (X κ) ≤ Y κ)
    (upper : ∀ κ, val (Y κ) ≤ W * val (X κ) + c) (hε : 0 ≤ ε) :
    |val (Finset.univ.inf' Finset.univ_nonempty Y) - (W * val (Finset.univ.inf' Finset.univ_nonempty X) + c)| ≤ Fintype.card K * ε := by
  have inside (s : Finset K) (hs : s.Nonempty) : s.inf' hs X ∈ Set.Icc a b :=
    ⟨Finset.le_inf' _ _ fun κ _ => (mem κ).1, hs.elim fun κ h => (Finset.inf'_le _ h).trans (mem κ).2⟩
  have below (s : Finset K) (hs : s.Nonempty) : f (s.inf' hs X) ≤ s.inf' hs Y := Finset.le_inf' _ _ fun κ h => le_trans
    (by rw [← sup_eq_right, ← sup _ (inside s hs) _ (mem κ), sup_of_le_right (Finset.inf'_le _ h)]) (le κ)
  have key (s : Finset K) (hs : s.Nonempty) : val (s.inf' hs Y) ≤ W * val (s.inf' hs X) + c + s.card * ε := by
    induction hs using Finset.Nonempty.cons_induction with
    | singleton κ => simpa using (upper κ).trans (le_add_of_nonneg_right hε)
    | cons κ s _ hs ih =>
      rw [Finset.inf'_cons hs, Finset.inf'_cons hs, Finset.card_cons, Nat.cast_succ]
      have := (lower _ ⟨le_sup_of_le_left (mem κ).1, sup_le (mem κ).2 (inside s hs).2⟩).trans
        (val_mono ((sup _ (mem κ) _ (inside s hs)).trans_le (sup_le_sup (le κ) (below s hs))))
      linear_combination this + ih + upper κ + val_sup_add_val_inf (Y κ) (s.inf' hs Y) - W * val_sup_add_val_inf (X κ) (s.inf' hs X)
  have h1 := (lower _ (inside _ Finset.univ_nonempty)).trans (val_mono (below _ _))
  have h2 := key _ Finset.univ_nonempty
  have h3 := le_mul_of_one_le_left hε (Nat.one_le_cast.2 (Fintype.card_pos (α := K)))
  rw [Finset.card_univ] at h2
  exact abs_le.2 ⟨by linarith, by linarith⟩

namespace OnLeft
variable {Θ : Terms G.toBundle W ε} {Θ' : Terms G.toBundle W 1} (h : OnLeft Θ Θ')
include h

theorem sub_eq (X Y : G.Sub) : Θ'.sub (G.tensor.left X ⊓ G.tensor.right Y) = G.tensor.left (Θ.sub X) ⊓ G.tensor.right Y := by
  rw [Terms.sub, Terms.sub, Tensor.left_finsetSup_inf_right, h.s_eq, funext (h.term_eq X Y)]

theorem abs_joint_sub_le {R : G.Sub} {U : K → G.Sub} {δ : Λ} (hδ : 0 ≤ δ) (hε : 0 ≤ ε) (small : W * val R ≤ 1)
    (le : ∀ κ, U κ ≤ G.tensor.left R) :
    |jointContact δ (fun κ => Θ'.sub (U κ)) - W * jointContact δ U| ≤ 2 * Fintype.card K * ε * size δ := by
  have h1 := abs_val_inf'_sub_le (f := Θ'.sub) (W := W) (a := ⊥) (b := G.tensor.left R) (c := 0) (X := U) (Y := fun κ => Θ'.sub (U κ))
    (fun _ _ _ _ => Θ'.sub_sup ..) (fun X mem => by
      have top : Θ'.sub (G.tensor.left R) = G.tensor.left (Θ.sub R) := by simpa using h.sub_eq R ⊤
      have drop := (sub_le_sub_left (val_mono inf_le_right) _).trans (Θ'.relVal_le (G.tensor.left R) X)
      simp only [relVal_of_ge mem.2, top, Tensor.val_left, G.dim_eq] at drop
      linarith [min_eq_right small ▸ Θ.le_val R])
    (fun κ => ⟨bot_le, le κ⟩) (fun _ => le_rfl) (fun κ => by simpa using Θ'.val_le (U κ)) hε
  have h2 := abs_val_inf'_sub_le (f := Θ'.lat (-δ)) (W := W) (a := -δ +ᵥ G.o) (b := (G.tensor.left R).red δ) (c := (W - 1) * size δ)
    (ε := size δ * ε) (X := fun κ => (U κ).red δ) (Y := fun κ => (Θ'.sub (U κ)).red δ)
    (fun _ hY _ hZ => by simpa using Θ'.lat_sup hY.1 hZ.1) (fun Y mem => by
      have term (j) : Θ'.term (G.tensor.left R) j = (G.rename IndexRelabelling.even).sub (Θ.term R j) := by
        simpa [G.left_eq] using h.term_eq R ⊤ j
      have top : Θ'.lat (-δ) ((G.tensor.left R).red δ) = (G.rename IndexRelabelling.even).lat (redSum δ Θ.s (Θ.term R)) := by
        rw [Θ'.lat_red hδ, h.s_eq, redSum, redSum, supOver, supOver, ← Finset.fold_hom (op' := (· ⊔ ·)) (map_sup (G.rename IndexRelabelling.even).lat)]
        simp [term, Embedding.red_sub]
      have drop := Θ'.val_lat_sub_le mem.1 mem.2
      have spans : _ ≤ val (redSum δ Θ.s (Θ.term R)) + size δ * G.dim := Θ.spans R hδ
      simp only [top, Embedding.val_lat, Sub.val_red hδ, Tensor.val_left, G.dim_eq, min_eq_right small] at drop spans
      linarith)
    (fun κ => ⟨Sub.le_red .., Sub.red_mono (le κ) δ⟩) (fun κ => (Θ'.lat_red hδ _).trans_le (redSum_le ..))
    (fun κ => by
      simp only [Sub.val_red hδ, G.dim_eq]
      linarith [mul_le_mul_of_nonneg_left (Θ'.val_le (U κ)) (size_nonneg hδ)]) (mul_nonneg (size_nonneg hδ) hε)
  simp only [Finset.inf'_eq_inf, abs_le] at h1 h2
  simp only [jointContact, Sub.val_red hδ, G.dim_eq, abs_le]
  constructor <;> linarith [mul_le_mul_of_nonneg_left h1.1 (size_nonneg hδ), mul_le_mul_of_nonneg_left h1.2 (size_nonneg hδ)]

end OnLeft

def sumOfProducts {σ : Type} (s : Finset σ) (X Y : σ → G.Sub) : G.Sub := s.sup fun k => G.tensor.left (X k) ⊓ G.tensor.right (Y k)

open Filter Topology Cover.Lowering Scales.BundleLimit in
variable (K) in
theorem exists_amplified {ι : Type} {c : Scales ι} (one : ∀ i, c.factor i = 1) {Λ' : DepthSpace} {D : c.DepthLimit (fun _ => Λ) Λ'}
    {A : ι → Bundle Λ} {A' : Bundle Λ'} {G' : Ground Λ'} (e : ∀ i, Subquotient (A i) G.toBundle) (bot : ∀ i, (e i).sub ⊥ = ⊥)
    [∀ i, (A i).IsNeutral] (dim : ∀ i, (A i).dim = 1) (small : Tendsto (fun i => (e i).shift) c.filter (𝓝 0))
    (M : c.BundleLimit D A A') (L : c.GroundLimit D (fun _ => G) G') : ∃ m : Embedding A' G'.toBundle,
    ∀ {σ : Type} (s : Finset σ) {X : K → σ → ∀ i, (A i).Sub} {X' : K → σ → A'.Sub} {Y : K → σ → ι → G.Sub} {Y' : K → σ → G'.Sub} {δ δ'},
      (∀ κ k, M.SubLim (X κ k) (X' κ k)) → (∀ κ k, L.SubLim (Y κ k) (Y' κ k)) → D.Lim δ δ' → (∀ i, 0 ≤ δ i) →
      Tendsto (fun i => jointContact (δ i) (fun κ => sumOfProducts s (fun k => (e i).sub (X κ k i)) (Y κ · i)) / (e i).ratio) c.filter
        (𝓝 (jointContact δ' fun κ => sumOfProducts s (fun k => m.sub (X' κ k)) (Y' κ))) := by
  obtain ⟨ε, pos, vanish, -⟩ := c.exists_diagonal_pos (p := fun _ _ => True) (by simp)
  replace small : Tendsto (fun i => (e i).shift / c.factor i) c.filter (𝓝 0) := by simpa only [one, div_one]
  choose W le ge Θ Θ' onLeft using fun i => exists_onLeft G (one_div_pos.2 (e i).ratio_pos).le (pos i)
  choose n hn using fun i => exists_nearEmbedding_of_terms (untwist (e i)) (bot i) rfl (dim i) (pos i) (le i) (ge i) (Θ i)
  obtain ⟨m, hm⟩ := NearEmbedding.exists_embedding (A' := A') n
    { M with
      exists_of_degGE := fun h => degGE_of_tilt M dim small (h.mono fun _ h => ⟨h.1, h.2⟩)
      lat_exists_lim := fun l h => M.lat_exists_lim l (h.mono fun _ h => ⟨h.1, h.2, h.3⟩)
      exists_best := best_of_tilt M small } L.toBundleLimit (by simpa using vanish.const_mul 4) dim (fun _ => G.dim_eq)
    (small.congr fun i => by
      change _ = ((⊤ : (A i).Sub).deg + (e i).shift * (A i).dim - _) / _
      simp [dim])
  refine ⟨m, fun s X X' Y Y' δ δ' hX hY depth hδ => ?_⟩
  let U (i κ) := sumOfProducts s (fun k => (e i).sub (X κ k i)) (Y κ · i)
  have each (κ) : L.SubLim (fun i => (Θ' i).sub (U i κ)) (sumOfProducts s (fun k => m.sub (X' κ k)) (Y' κ)) := by
    refine (SubLim.finset_sup s fun k _ => (L.tensor.left (hm (hX κ k))).inf (L.tensor.right (hY κ k))).congr (.of_forall fun i => ?_)
    refine ((Finset.apply_sup_eq_sup_comp _ (Θ' i).sub_sup (Θ' i).sub_bot).trans (Finset.sup_congr rfl fun k _ => ?_)).symm
    exact ((onLeft i).sub_eq _ _).trans (congrArg (G.tensor.left · ⊓ _) (hn i (X κ k i)).symm)
  have lim := (LatLim.finset_inf' Finset.univ_nonempty fun κ _ => (each κ).red depth).tendsto_val.sub
    ((SubLim.finset_inf .univ fun κ _ => each κ).red depth).tendsto_val
  have error := (vanish.const_mul (2 * Fintype.card K + 1 : ℝ)).mul depth.tendsto_size
  simp only [one, div_one, mul_zero, zero_mul] at lim error
  refine lim.congr_dist (squeeze_zero (fun _ => dist_nonneg) (fun i => ?_) error)
  have near := (onLeft i).abs_joint_sub_le (R := (e i).sub ⊤) (U := U i) (hδ i) (pos i).le
    (by simpa [(e i).val_sub ⊤, bot, dim] using (le_div_iff₀ (e i).ratio_pos).1 (le i))
    fun κ => Finset.sup_le fun k _ => inf_le_of_left_le (G.tensor.left_mono (OrderHomClass.mono (e i).sub le_top))
  have h0 : 0 ≤ jointContact (δ i) (U i) := joint_nonneg
  have h1 : jointContact (δ i) (U i) ≤ size (δ i) := by simpa using joint_le (U := U i) (hδ i) fun _ => bot_le
  change |jointContact (δ i) (fun κ => (Θ' i).sub (U i κ)) - jointContact (δ i) (U i) / (e i).ratio| ≤ _
  rw [abs_le] at near ⊢
  rw [div_eq_mul_one_div]
  constructor <;> nlinarith [le i, ge i, pos i]

end FontaineMazurTheory.Transfer
