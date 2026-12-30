import Gln.GaussianModel.SteinbergForms.Canonical.GaussPointTypes.Remez
import Gln.GaussianModel.SteinbergForms.Canonical.GaussPointTypes.LinesOverPosition
import Gln.GaussianModel.SteinbergForms.FilledFibre.FibreMap.Defs
import Gln.GaussianModel.RankTwo.Foundations.Weights.RieszExtension

noncomputable section
namespace SteinbergForms.Canonical.Types
open GaussianFoundations GaussianFoundations.Galois Maass RankTwoForms ValuedField Filter Topology SteinbergForms.Filling SteinbergForms.Cover.Flags
open SteinbergRankThree (Bop)
open SteinbergRankThree.Bop (Deep toMap)

variable [SteinbergRankThree.Datum] {n : ℕ} [n.AtLeastTwo] {G : Type} [Group G] {w u ε : ℝ}

theorem exists_single {K : Lin} [Tensor K] [ValuedField K] {Y : Fibre n K} {T : Y.Toric G} {A : Y.Pt → K.Sub Unit} (h : T.Spanned w ε A) (e : 0 < ε) (l : w ≤ u) :
    ∃ a ∈ Y.forms (weight n u), ∀ g b r, (translate T g b r fun y => dist (a y).val.range (A y)) ≤ 2 * ε := by
  obtain ⟨κ, _, f, ⟨a, m, ef⟩, h⟩ := h
  obtain rfl := funext ef
  obtain ⟨c, big⟩ := Y.gauss.exists_column (a := a) (b := (0 : Matrix Unit Unit _)) (fun i j => ⟨_, m i j⟩) (fun _ _ => zero_mem _) e
  obtain ⟨x, mem, eq⟩ : ∃ x ∈ Y.forms (w • .std n 1), ∀ y, toMap (a.map (· y) * c) = (x y).val :=
    ⟨∑ j, a () j * fun _ => c j (), sum_mem fun _ _ => Y.mul_mem' (m ..) (Y.const_mem _), by simp [Matrix.mul_apply]⟩
  have le (y) : (x y).val.range ≤ (toMap (a.map (· y))).range := by rw [← eq, Bop.toMap_mul]; simpa using Lin.Map.image_mono _ le_top
  have same {κ : Type} [Fintype κ] {a : Matrix Unit κ (Y.Pt → Bop K)} (m : ∀ i j, a i j ∈ Y.forms (w • .std n 1)) (g b r) :
      translate T g b r (fun y => rk (toMap (a.map (· y))).range) = Y.gauss.mean fun y => rk (toMap (a.map (· y))).range :=
    ((T.vertex 1 r).mean_rk_eq Y.gauss (a := a.map (· ∘ T.move (g, b⁻¹))) fun i j => ⟨_, T.move_mem _ (m i j)⟩).trans (T.mean_rk_move (fun i j => ⟨_, m i j⟩) _)
  refine ⟨x, Y.forms_mono (sub_nonneg.1 (by rw [← map_smul, ← map_sub]; exact Divisor.std_nonneg fun _ => by simpa)) mem, fun g b r => ?_⟩
  have one (X : K.Sub Unit) : min 1 (rk X) = rk X := min_eq_right (by simpa using rk_le_card X)
  have k := (translate T g b r).mono (f := fun y => dist (x y).val.range (A y))
    (g := fun y => rk (toMap (a.map (· y))).range - rk (x y).val.range + dist (toMap (a.map (· y))).range (A y)) fun y =>
      (dist_triangle _ (toMap (a.map (· y))).range _).trans (by simp only [dist_eq_excess_add_excess (x y).val.range, exc, sup_of_le_left (le y), sup_of_le_right (le y)]; linarith)
  have k₁ := same (a := .of fun _ (_ : Unit) => x) (fun _ _ => mem) g b r
  have k₂ : (translate T g b r fun y => dist (toMap (a.map (· y))).range (A y)) ≤ ε := h 1 r _
  simp only [eq] at big
  simp [one, same m] at big k k₁; linarith

variable {E F : Lin} [Tensor E] [Tensor F] {Z I Λ Q P : Type} [TopologicalSpace Z] [TopologicalSpace Q] {Ω : I → Lin} [∀ i, Tensor (Ω i)] [∀ i, ValuedField (Ω i)]
  {c : SitedFieldEmbedding E F} {coord : Λ → F.Sub Unit} {emb : ∀ i, SitedFieldEmbedding E (Ω i)} {M : I → ℝ} {𝒰 : Ultrafilter I}

variable (n G Q c emb 𝒰) in
structure Fibres where
  Y (i : I) : Fibre n (Ω i)
  T (i : I) : (Y i).Toric G
  ergodic (i : I) : (T i).Ergodic
  size_le : ∃ S, ∀ᶠ i in 𝒰, (T i).size 0 + (T i).size 1 ≤ S
  φ (i : I) : (Y i).Pt → SitedFieldEmbedding F (Ω i)
  φ_const (i : I) (y) : (φ i y).comp c = emb i
  chow (X : F.Sub Unit) : ∀ ε > 0, ∃ w > 0, ∀ᶠ i in 𝒰, (T i).Spanned w ε (φ i · X)
  pos (i : I) : (Y i).Pt → Q

namespace Fibres
variable (𝒴 : Fibres n G Q c emb 𝒰)

def Bump (q : Q) (R : ∀ i, ℝ → SitedFieldEmbedding F (Ω i) → Prop) : Prop := ∃ A ∈ 𝓝 q, ∃ w ≥ 0, ∃ b₀ ∈ near n 1, ∃ U ∈ 𝓝 1, ∀ C, ∀ᶠ i in 𝒰, ∃ e,
  (𝒴.Y i).gauss.Integral (weight n w) e ∧ (∀ᶠ y in (𝒴.Y i).gauss.mean.ae, 𝒴.pos i y ∈ A → (e y).lattice = ball 0) ∧
    ∀ b ∈ U, ∀ θ > 0, ∀ η > 0, ∃ g r, Toward r ∧ (translate (𝒴.T i) g (b₀ * b) r).prob {y | ¬Deep C (e y) ∧ ¬R i θ (𝒴.φ i y)} ≤ η

variable {𝒴} in
theorem Bump.remez {q} {X : F.Sub Unit} {W : ∀ i, Set ((Ω i).Sub Unit)} {R} (h : 𝒴.Bump q R) (k : ∀ i, ∀ θ > 0, ∀ ψ, ψ.comp c = emb i → R i θ ψ → ∃ B ∈ W i, distMod θ (ψ X) B ≤ ε)
    (e : 0 < ε) : ∃ A ∈ 𝓝 q, ∀ δ > 0, ∃ C, ∀ᶠ i in 𝒰, ∀ θ ≥ C, ∀ p N,
      (𝒴.Y i).gauss.mean.prob {y | 𝒴.pos i y ∈ A ∧ ∃ s ≥ 0, (∀ B ∈ W i, side p θ B N ≤ s) ∧ s + 9 * ε < side p θ (𝒴.φ i y X) N} ≤ 5 * δ := by
  obtain ⟨A, mA, u, u0, b₀, mb, U, mU, h⟩ := h
  obtain ⟨L, sub⟩ := exists_near_subset mU
  refine ⟨A, mA, fun δ d => ?_⟩
  obtain ⟨η, η0, remez⟩ := exists_remez n e d
  obtain ⟨ρ, ρ0, small⟩ := exists_between (lt_min (half_pos η0) d)
  rw [lt_min_iff] at small
  obtain ⟨w, w0, chow⟩ := 𝒴.chow X (ρ * ε / 2) (by positivity)
  obtain ⟨S, size⟩ := 𝒴.size_le
  obtain ⟨C, remez⟩ := remez (u + w) (by positivity) (L + 1) (by simp) S
  refine ⟨max 1 C, ?_⟩
  filter_upwards [chow, size, h C] with i chow size ⟨f, int, unit, deep⟩ θ big p N
  have θ0 := one_pos.trans_le (le_of_max_le_left big)
  obtain ⟨a, ma, close⟩ := exists_single chow (by positivity) (le_add_of_nonneg_left u0)
  have far (g b r) : (translate (𝒴.T i) g b r).prob {y | ε ≤ dist (a y).val.range (𝒴.φ i y X)} ≤ ρ :=
    ((translate (𝒴.T i) g b r).mono (f := Set.indicator _ fun _ => 1) (g := fun y => dist (a y).val.range (𝒴.φ i y X) / ε) fun _ =>
      Set.indicator_apply_le' (one_le_div e).2 fun _ => by positivity).trans (by rw [Weight.div_const, div_le_iff₀ e]; linarith [close g b r])
  let H := {s : ℝ | s ≥ 0 ∧ ∀ B ∈ W i, side p θ B N ≤ s}
  have ne : H.Nonempty := ⟨_, Nat.cast_nonneg _, fun B _ => (side_mem p B N θ0).2⟩
  have key := remez (𝒴.ergodic i) size ma (e := f) (by rw [← mul_one f]; exact int.mul ((𝒴.Y i).gauss.integral_iff.2 (height_gauss (𝒴.T i) w ▸
      (𝒴.Y i).gauss.vanishes_one (Divisor.std_nonneg fun _ => w0.le))) (weight_add ..).symm) mb θ (le_of_max_le_right big) (sInf H + 4 * ε)
    (add_nonneg (le_csInf ne fun _ h => h.1) (by positivity)) p N
    fun b m => (deep b (sub (near_anti L.le_succ m)) θ θ0 _ (half_pos η0)).imp fun g => .imp fun r h => ⟨h.1, by
      refine (Weight.prob_mono _ ?_).trans ((Weight.prob_union_le ..).trans ((add_le_add h.2 (far ..)).trans (by linarith)))
      rintro y ⟨d, l⟩
      refine or_iff_not_imp_right.2 fun near => ⟨d, fun r => near ?_⟩
      obtain ⟨B, m, k⟩ := k i θ θ0 _ (𝒴.φ_const i y) r
      show ε ≤ _
      linarith [le_csInf ne fun _ h => h.2 B m, side_le p (𝒴.φ i y X) B N θ0, side_le p (a y).val.range (𝒴.φ i y X) N θ0, distMod_le_dist (a y).val.range (𝒴.φ i y X) θ0]⟩
  replace far := far 1 1 0
  rw [translate, inv_one, Prod.mk_one_one, (𝒴.T i).move_one, (𝒴.T i).vertex_zero] at far
  refine (Weight.prob_mono_ae _ ?_).trans ((Weight.prob_union_le ..).trans ((add_le_add key far).trans (by linarith)))
  filter_upwards [unit] with y unit ⟨m, s, s0, le, lt⟩
  refine or_iff_not_imp_right.2 fun near => ⟨unit m, ?_⟩
  linarith [csInf_le (s := H) ⟨0, fun _ h => h.1⟩ ⟨s0, le⟩, side_le p (𝒴.φ i y X) (a y).val.range N θ0, distMod_le_dist (𝒴.φ i y X) (a y).val.range θ0,
    not_le.1 (show ¬ε ≤ _ from near), dist_comm (𝒴.φ i y X) (a y).val.range]

variable [Countable I] [CompactSpace Q] (V : ValuedProd 𝒰 Ω M)

structure Tends (𝒢 : Gauss V.K Q P c) where
  pt : P → ∀ i, (𝒴.Y i).Pt
  mean : 𝒢.mean.map pt = .ulim 𝒰 fun i => (𝒴.Y i).gauss.mean
  pos (y : P) : Tendsto (fun i => 𝒴.pos i (pt y i)) 𝒰 (𝓝 (𝒢.pos y))
  emb {ι : Type} [Finite ι] (X : E.Sub ι) : 𝒢.emb X = V.lim (emb · X)
  val (y : P) {ι : Type} [Finite ι] (X : F.Sub ι) : 𝒢.val y X = V.lim fun i => 𝒴.φ i (pt y i) X

theorem exists_gauss {e : SitedFieldEmbedding E V.K} (h : ∀ {ι : Type} [Finite ι] (X : E.Sub ι), e X = V.lim (emb · X)) {m : Weight P} {pt : P → ∀ i, (𝒴.Y i).Pt}
    (mean : m.map pt = .ulim 𝒰 fun i => (𝒴.Y i).gauss.mean) : ∃ (𝒢 : Gauss V.K Q P c) (t : 𝒴.Tends V 𝒢), 𝒢.emb = e ∧ 𝒢.mean = m ∧ t.pt = pt :=
  ⟨⟨e, m, fun y => (𝒰.map fun i => 𝒴.pos i (pt y i)).lim, fun y => V.point.comp (SitedFieldEmbedding.ulim 𝒰 fun i => 𝒴.φ i (pt y i)).toPoint, fun y _ _ X => by
    simp [h, ValuedLimit.lim, ← 𝒴.φ_const _ (pt y _)]⟩, ⟨pt, mean, fun _ => Ultrafilter.le_nhds_lim (𝒰.map _), h, by simp [ValuedLimit.lim]⟩, rfl, rfl, rfl⟩

omit [CompactSpace Q] in
variable {𝒴 V} in
theorem Tends.remez {𝒢 : Gauss V.K Q P c} (t : 𝒴.Tends V 𝒢) (L : Lines Z c coord emb M) (big : Tendsto M 𝒰 atTop) {q O}
    (h : ∀ {α : Type} [Fintype α] (l : α → Λ), ∀ z ∈ O, ∀ U ∈ 𝓝 z, ∀ ε > 0,
      𝒴.Bump q fun i θ ψ => ∃ z ∈ U ∩ L.good, distMod θ (ψ (.pi (coord <| l ·))) (L.tuple l z i) ≤ ε) : L.HasRemezBoundOnLines V 𝒢 q O := fun {α} _ _ l => by
  refine ⟨_, fun y => t.val y _, fun z o U u ε e => ?_⟩
  have n0 : (0 : ℝ) < Nat.card (α × Unit) := mod_cast Nat.card_pos
  obtain ⟨η, η0, eη⟩ : ∃ η > 0, ε / Nat.card (α × Unit) = 10 * η := ⟨ε / Nat.card (α × Unit) / 10, by positivity, by ring⟩
  obtain ⟨T, cT, oT⟩ := exists_on (Lin.Sub.pi (coord <| l ·))
  have on {z} (g : z ∈ L.good) (i) : On T (L.tuple l z i) ∧ rk (L.tuple l z i) = rk (Lin.Sub.pi (coord <| l ·)) := by
    obtain ⟨ψ, -, e⟩ := L.generic z g i
    rw [show L.tuple l z i = ψ (.pi (coord <| l ·)) by simp [e]]; exact ⟨ψ.on oT, ψ.rk_eq _⟩
  obtain ⟨Ψ, oΨ, iso⟩ : ∃ Ψ : E.Sub (α × Unit ⊕ Unit), On Tᶜ Ψ ∧ ∀ i, Isometric (emb i Ψ) := by
    obtain ⟨Ψ, -, k⟩ := L.settles.choose_spec.2.2.2 (α × Unit)
    obtain ⟨g, o⟩ := exists_on_compl cT Ψ
    exact ⟨_, o, fun i => by simpa using (k i).perm g⟩
  obtain ⟨A, a, key⟩ := (h l z o U u η η0).remez (X := pack (c Ψ) (.pi (coord <| l ·))) (W := fun i => (fun z => pack (emb i Ψ) (L.tuple l z i)) '' (U ∩ L.good))
    (fun i θ p ψ k ⟨z, m, d⟩ => ⟨_, ⟨z, m, rfl⟩, by
      rw [Hom.map_pack, ← SitedFieldEmbedding.comp_apply ψ, k]
      exact ((iso i).distMod_le ((emb i).on oΨ) ((compl_compl T).symm ▸ ψ.on oT) ((compl_compl T).symm ▸ (on m.2 i).1) p).trans d⟩) η0
  refine ⟨_, eventually_mem_nhds_iff.2 a, fun θ p Y => ?_⟩
  choose N eq using fun i => (iso i).exists_mark cT ((emb i).on oΨ) (Y i)
  replace eq (i b θ) {X} (o : On T X) : side b θ (pack (emb i Ψ) X) (N i) = side b θ X (Y i) / Nat.card (α × Unit) := by
    rw [side, side, eq i θ X o, (iso i).rk_pack (On.indep_compl o ((emb i).on oΨ)), ite_div, sub_div]
  obtain ⟨z₀, g₀, m₀⟩ := L.dense.inter_nhds_nonempty u
  have one (b) := (Weight.ae_ulim_iff_tendsto_prob_zero (𝒰 := 𝒰) (fun i => (𝒴.Y i).gauss.mean) (p := fun i y => 𝒴.pos i y ∈ A →
    ∃ z ∈ U ∩ L.good, side b (θ * M i) (𝒴.φ i y (.pi (coord <| l ·))) (Y i) ≤ side b (θ * M i) (L.tuple l z i) (Y i) + ε)).2 <| tendsto_order.2
      ⟨fun _ h => .of_forall fun _ => h.trans_le (Weight.prob_nonneg ..), fun δ d => by
    obtain ⟨C, key⟩ := key (δ / 6) (by positivity)
    filter_upwards [key, (big.const_mul_atTop p).eventually_ge_atTop C] with i key le
    refine (Weight.prob_mono _ fun y h => ?_).trans_lt ((key _ le b (N i)).trans_lt (by linarith))
    rw [Set.mem_ofPred] at h ⊢
    push Not at h
    rw [Hom.map_pack, ← SitedFieldEmbedding.comp_apply (𝒴.φ i y), 𝒴.φ_const, eq _ _ _ ((𝒴.φ i y).on oT)]
    have k (z) (m : z ∈ U ∩ L.good) := (eq i b _ (on m.2 i).1).trans_le (div_le_div_of_nonneg_right (le_sub_iff_add_le.2 (h.2 z m).le) n0.le)
    exact ⟨h.1, _, (side_mem _ _ _ (mul_pos p (L.pos i))).1.trans (k z₀ ⟨m₀, g₀⟩), Set.forall_mem_image.2 k, by rw [sub_div]; linarith⟩⟩
  simp only [← t.mean, Weight.ae_map, eventually_map] at one
  filter_upwards [one true, one false] with y a b m
  filter_upwards [a, b, t.pos y m] with i a b m
  refine ⟨(b m).imp fun z h => ⟨h.1, ?_⟩, (a m).imp fun z h => ⟨h.1, sub_le_iff_le_add.2 h.2⟩⟩
  simp only [side, Bool.false_eq_true, ↓reduceIte, (on h.1.2 i).2, Emb.rk_eq] at h
  linarith

end Fibres
end SteinbergForms.Canonical.Types
