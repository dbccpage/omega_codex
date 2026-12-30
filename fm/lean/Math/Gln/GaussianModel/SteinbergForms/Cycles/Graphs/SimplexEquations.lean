import Gln.GaussianModel.SteinbergForms.Cycles.Graphs.RegularSequences
import Gln.GaussianModel.SteinbergForms.Cycles.Graphs.SimplexLevels

namespace SteinbergForms.Scalar.Equations
open GaussianFoundations Maass RankTwoForms SteinbergRankThree.Half SteinbergRankThree.Lam SteinbergForms.Lam Filter Topology Function Finset
open SteinbergRankThree (AdicField Bop)
open Graphs (edges back total)

noncomputable section

variable [SteinbergForms.Datum] {σ : Scale} {K : Lin} [Tensor K] [ValuedField K] [AdicField σ K] {V E ι : Type} [Fintype V] [DecidableEq V] [Fintype E] [Fintype ι]
  {S : Variety K 𝔾 Lam.Point} (R : Minors.Roots K V) (g : V → 𝔾) {F : Forest 𝔾 V E} {w : V → Width} {τ : Width} {φ : Profile 𝔾} {a b : V}

abbrev edge (a b : V) (ψ : Cell 𝔾) : R.pi.Sub := Edge.ker ⟨.inl a, b⟩ R.pi.toCuts (SetLike.coe (back g a b ψ))

variable (S F τ w) in
def Spare (t : ℝ) : Prop := ∀ z j, S.bound * (F.load z j + t * τ j) ≤ w z j

theorem Spare.dom {t} (k : Spare S F w τ t) (p : τ.Pos) (o : 0 < t) : w ∈ (mod S R g F).dom := fun z => by
  have b := S.one_le_bound
  exact ⟨fun j => (mul_pos (by linarith) (add_pos_of_nonneg_of_pos (F.load_nonneg z j) (mul_pos o (p j)))).trans_le (k z j),
    fun j => by dsimp; nlinarith [k z j, mul_pos o (p j)]⟩

theorem small_of_subset {ψ : Cell 𝔾} (l : ψ.supp ⊆ S.nhd) : S.Small ψ := ⟨1, 1, .inl fun u m => by rw [one_mul, mul_one]; exact l m⟩

variable (h : IsLam S)
include h

theorem size_le (small : ∀ k, S.Small (F.cell k)) {thin : Finset E} (leaf : ∀ k ∈ thin, (∀ k', F.src k' ≠ F.tip k) ∧ (F.cell k).supp ⊆ S.nhd) (m : w ∈ (mod S R g F).dom)
    {t} (l : ∀ z, w z ≤ t) {n : ℕ} (card : Fintype.card V ≤ n) :
    (mod S R g F).size w ≤ (∏ z, cellUnit (R.label z).toCuts) * (∏ k ∈ thin, (F.cell k).area) * 𝔾.vol ((2 * n + 1 : ℝ) • t) ^ #(thin.image F.tip)ᶜ := by
  obtain ⟨T, wide, rfl, eq⟩ := h.exists_size small m
  have p : 0 < ∏ a, (T a).unit := prod_pos fun a _ => (T a).unit_pos
  have q : 0 < ∏ z, cellUnit (R.label z).toCuts := prod_pos fun _ _ => cellUnit_pos _
  rw [eq]
  refine (mul_le_mul_of_nonneg_left ((excess_mono₃ le_rfl (sup_mono thin.subset_univ)).trans
    (wide.excess_forestDiagonalSum fun k m => ⟨(leaf k m).2, by simpa [eq_comm] using fun k' m => (leaf k' m).1 k⟩).2) (div_pos q p).le).trans ?_
  simp only [← mul_assoc, div_mul_cancel₀ _ p.ne', ← prod_const]
  have pos (z) : 0 ≤ F.total (T · |>.width) thin S.bound z := add_nonneg (T z).width_pos.le (sum_nonneg fun k _ =>
    add_nonneg (T _).width_pos.le (smul_nonneg (zero_le_one.trans S.one_le_bound) (Cell.peak_nonneg _)))
  refine mul_le_mul_of_nonneg_left (Finset.prod_le_prod₀ (fun z _ => 𝔾.vol_nonneg (pos z)) fun z _ => 𝔾.vol_mono (pos z) ?_)
    (mul_nonneg q.le (prod_nonneg fun _ _ => Cell.area_nonneg _))
  have o := (T z).width_pos.le.trans (l z)
  exact (add_le_add (l z) ((sum_le_card_nsmul _ _ _ fun k _ => add_le_add (l _) ((wide.peak_le k).1.trans (l _))).trans (nsmul_le_nsmul_left (add_nonneg o o)
    ((card_le_univ _).trans ((Fintype.card_le_of_injective _ F.injective).trans card))))).trans_eq (by module)

theorem size_le_unit (small : ∀ k, S.Small (F.cell k)) {thin : Finset E} (leaf : ∀ k ∈ thin, (∀ k', F.src k' ≠ F.tip k) ∧ (F.cell k).supp ⊆ S.nhd) (dom : w ∈ (mod S R g F).dom)
    (p : τ.Pos) {B : ℝ} (o : 1 ≤ B) (l : ∀ z, w z ≤ B • τ) {n : ℕ} (card : Fintype.card V ≤ n) :
    (mod S R g F).size w ≤ (((2 * n + 1) * B) ^ (2 * m)) ^ n * ((∏ z, cellUnit (R.label z).toCuts * 𝔾.vol τ) * ∏ k ∈ thin, (F.cell k).area / 𝔾.vol τ) := by
  have v := 𝔾.vol_pos p
  have q : 0 < ∏ z, cellUnit (R.label z).toCuts := prod_pos fun _ _ => cellUnit_pos _
  have r : 0 ≤ ∏ k ∈ thin, (F.cell k).area := prod_nonneg fun _ _ => Cell.area_nonneg _
  grw [size_le R g h small leaf dom l card, prod_mul_distrib, prod_div_distrib, prod_const, prod_const, card_univ,
    ← pow_le_pow_right₀ (one_le_pow₀ (one_le_mul_of_one_le_of_one_le (by simp) o)) ((card_le_univ (thin.image F.tip)ᶜ).trans card) (a := ((2 * n + 1) * B) ^ (2 * m))]
  rw [← card_add_card_compl (thin.image F.tip), card_image_of_injective _ F.injective, smul_smul, 𝔾.vol_smul, mul_pow _ (𝔾.vol τ), pow_add]
  exact le_of_eq (by field_simp)

theorem le_of_thin (ne : a ≠ b) (p : τ.Pos) (sub : tsupport φ ⊆ S.nhd) (one : ∀ u, φ u ≤ 1) (pos : ∀ z, (w z).Pos) {Z N d} (full : SteinbergRankThree.Lam.Full N) (le : Z ≤ coxTopSubspace R w)
    (k : ∀ᶠ t in 𝓝[>] 0, Z ⊓ edge R g a b (simplexLevelCell τ φ t d) ≤ N) : Z ≤ N := by
  let C := (∏ z, cellUnit (R.label z).toCuts) * 𝔾.vol ((2 * Fintype.card V + 1 : ℝ) • ∑ z, w z) ^ #({b} : Finset V)ᶜ
  have lim : Tendsto (fun t => ENNReal.ofReal (C * (simplexLevelCell τ φ t d).area)) (𝓝 0) (𝓝 0) := by
    simp only [Cell.area_scale p, Cell.area_smul]
    exact Continuous.tendsto' (ENNReal.continuous_ofReal.comp (by fun_prop)) _ _ (by simp [NeZero.ne m])
  refine full (nonpos_iff_eq_zero.1 (ge_of_tendsto (x := 𝓝[>] 0) (lim.mono_left nhdsWithin_le_nhds) ?_))
  filter_upwards [k, self_mem_nhdsWithin, nhdsWithin_le_nhds (eventually_all.2 fun z => eventually_all.2 fun j =>
    (Continuous.tendsto' (f := fun t => S.bound * (t * τ j)) (by fun_prop) 0 0 (by simp)).eventually_le_const (pos z j))] with t k (o : 0 < t) small
  let F : Forest 𝔾 V Unit := ⟨fun _ => a, fun _ => b, fun _ => simplexLevelCell τ φ t d, fun _ _ _ => rfl, fun v => if v = b then 1 else 0, by simp [ne]⟩
  have dom : w ∈ (mod S R g F).dom := fun z => ⟨pos z, fun j => le_trans (mul_le_mul_of_nonneg_left
    (((sum_le_univ_sum_of_nonneg fun _ => Cell.peak_nonneg _).trans ((Fintype.sum_unique _).trans_le (peak_slab_le_smul p o.le one)) : F.load z ≤ _) j)
      (zero_le_one.trans S.one_le_bound)) (small z j)⟩
  have near : (simplexLevelCell τ φ t d).supp ⊆ S.nhd := supp_slab_subset_tsupport.trans sub
  have size : (mod S R g F).size w ≤ C * (simplexLevelCell τ φ t d).area := (size_le (F := F) R g h (thin := univ) (fun _ => small_of_subset near) (fun _ _ => ⟨fun _ => ne, near⟩) dom
    (t := ∑ z, w z) (fun z => single_le_sum (fun z _ => (pos z).le) (mem_univ z)) le_rfl).trans_eq (by
      simp only [C, F, univ_unique, Finset.prod_singleton, image_singleton]; exact mul_right_comm ..)
  refine (quot_le_of_inf k).trans (le_trans ?_ (ENNReal.ofReal_le_ofReal size))
  rw [isMod.ofReal_size]
  refine quot_mono le fun s (m : s ∈ null R (edges F) (cells g F)) => ?_
  exact Edge.mem_ker.2 fun δ t Z z k => by simpa using Graphs.mem_jointKer.1 m (fun _ => δ) (fun _ => t) Z z fun g m _ => k g m

omit h in
variable (S F τ φ a b) in
structure AreEquations (I : ℝ → R.pi.Sub) {l} (q : Fin l → functions σ V) (v : V → Width) (x d δ : ℝ) : Prop where
  le {y t} : 0 ≤ y → y ≤ t → 0 < t → I t ≤ edge R g a b (simplexLevelCell τ φ y d)
  ge {t} (w) : 0 < t → coxTopSubspace R w ⊓ edge R g a b (simplexLevelCell τ φ t (d - 8 * δ)) ≤ I t
  width (c) : HasWidth v (q c).1
  first (c) {w s} : s ∈ coxTopSubspace R w → R.pi.times (q c).1 s ∈ I x
  next (c) {t s} : 0 ≤ t → s ∈ I t → R.pi.times (q c).1 s ∈ I (t + x)
  eq_zero (c) {w s} : s ∈ coxTopSubspace R w → (∀ z, (w z).Pos) → R.pi.times (q c).1 s = 0 → s = 0
  inj (c) {w t s} : 0 < t → Spare S F w τ t → s ∈ coxTopSubspace R w → R.pi.times (q c).1 s ∈ null R (edges F) (cells g F) → s ∈ null R (edges F) (cells g F)
  exact {w t} : 0 < t → Spare S F w τ t → ∀ k < (l : ℤ),
    cubeCohomologyDim (fun c => R.pi.times (q c).1) (fun s => coxTopSubspace R (w + #s • v) ⊓ I (t + #s * x)) (fun _ => null R (edges F) (cells g F)) k = 0

set_option maxHeartbeats 500000 in
theorem exists_areEquations (k : Parts S F a b) (ne : a ≠ b) (p : τ.Pos) (sub : tsupport φ ⊆ S.nhd) (one : ∀ u, φ u ≤ 1) {e : ι → V} (range : {a, b} ⊆ Set.range e)
    {N : ℕ} {x d : ℝ} (N₀ : 0 < N) (x₀ : 0 < x) (big : 8 * (N : ℝ)⁻¹ ≤ d) {u u'} (hu : (S.bound * x / 2) • τ ≤ u) (hu' : (S.bound * x / 2) • τ ≤ u') (l) :
    ∃ (I : _) (q : Fin l → _), (∀ c, q c ∈ within σ e) ∧ AreEquations S R g F τ φ a b I q (Pi.single a u + Pi.single b u') x d (N : ℝ)⁻¹ := by
  have d₀ : 0 < d := big.trans_lt' (by positivity)
  let β (u : 𝔾) := φ ((g b)⁻¹ * u * g a) - 2 * d
  have cont : Continuous β := (φ.continuous.comp ((continuous_const.mul continuous_id).mul continuous_const)).sub continuous_const
  have supp : {u | 0 ≤ β u} ⊆ (back g a b ((Cell.simplex φ).lower 0)).supp := fun u (m : 0 ≤ φ ((g b)⁻¹ * u * g a) - 2 * d) =>
    Cell.mem_supp (Graphs.mem_back.2 ((mem_level (a := fun _ => d / 2) le_rfl).2 ⟨fun _ => half_pos d₀, by linarith⟩))
  obtain ⟨n, r, μ, P, c, c₀, cost, spec⟩ := Graphs.exists_powers R.pi ne cont ((Cell.isCompact_supp _).of_isClosed_subset (isClosed_le continuous_const cont) supp)
    ((h.sparse (small_of_subset (supp_level.trans sub)) g a b).mono le_sup_right supp) (fun u => (sub_le_self _ (by positivity)).trans (one _)) N₀ p
  have b₀ := one_pos.trans_le S.one_le_bound
  have cheap (z j) : c * price n z j < S.bound * τ j / 2 := by
    have r := Lam.rate_pos; have := p j
    have b := (mul_le_mul_of_nonneg_left (Nat.cast_le.2 le_sup_right) r.le).trans_lt h.bound
    have := (cost z j).trans (mul_le_of_le_one_left (by positivity) (Nat.cast_le_one.2 (by simp only [Edge.deg, Sum.elim_inl]; grind)))
    simp only [Lam.unitThicknessEdgeWidthCost, Nat.cast_mul, Nat.cast_ofNat] at b
    simp only [price, Pi.smul_apply, smul_eq_mul]; nlinarith [mul_lt_mul_of_pos_right b (p j), mul_pos b₀ (p j)]
  let F₀ : Forest 𝔾 V Empty := ⟨nofun, nofun, nofun, nofun, 0, nofun⟩
  have pos {u} (l : (S.bound * x / 2) • τ ≤ u) (z) : (u - (x * c) • price n z).Pos := fun j => by have := l j; dsimp at *; nlinarith [cheap z j]
  obtain ⟨q, deg, ex, ex₀⟩ := exists_exact R g P h (F' := F₀) (v := Pi.single a u + Pi.single b u') k ⟨nofun, fun _ _ => ⟨0, nofun⟩⟩ range (mul_pos x₀ c₀) (pos hu a) (pos hu' b) (by
    ext z j; by_cases! o : z = a ∨ z = b
    · obtain rfl | rfl := o <;> simp [ne, ne.symm]
    · have : n z j = 0 := Nat.le_zero.1 (mod_cast nonpos_of_mul_nonpos_left (a := (n z j : ℝ)) (by simpa [Edge.deg, o.1.symm, o.2.symm] using cost z j) c₀)
      simp [o, price, this]) l
  have dom {E : Type} [Fintype E] {F : Forest 𝔾 V E} {w t y} (k : Spare S F w τ t) (o : y ∈ Set.Ioo 0 t) : w - (y * c) • price n ∈ (mod S R g F).dom ∧
      w - (t * c) • price n ∈ (mod S R g F).dom := by
    constructor <;> refine Spare.dom R g (fun z j => ?_) p (half_pos (o.1.trans o.2)) <;> dsimp <;> nlinarith [k z j, cheap z j, o.1, o.2, mul_pos b₀ (p j)]
  have ge {t} (w) (o : 0 < t) : coxTopSubspace R w ⊓ edge R g a b (simplexLevelCell τ φ t (d - 8 * (N : ℝ)⁻¹)) ≤ power R r (t * c) := (inf_le_inf_right _ (scalarSections_le_sec_smul w)).trans <|
    (spec t o _).2 (fun u y q _ l => Graphs.mem_back.2 ((mem_simplexLevelCell p o.le (sub_nonneg.2 big)).2 ⟨q, l.trans_lt (mul_lt_mul_of_pos_left (by
      have : (0 : ℝ) < (N : ℝ)⁻¹ := by positivity
      simp only [β, div_eq_mul_inv]; linarith) o)⟩)) _
  have inj {E : Type} [Fintype E] {F : Forest 𝔾 V E} (ex : Exact S R g F n r q (Pi.single a u + Pi.single b u') (x * c)) (i) {w t} (o : 0 < t) (k : Spare S F w τ t) :
      coxTopSubspace R w ⊓ (null R (edges F) (cells g F)).comap (R.pi.times (q i).1) ≤ null R (edges F) (cells g F) :=
    le_of_thin R g h ne p sub one (k.dom R g p o · |>.1) ((Graphs.isForest_edges F).full_jointKer _ _) inf_le_left <| eventually_of_mem (Ioo_mem_nhdsGT o) fun y o s m =>
      (ex w _ (mul_pos o.1 c₀) (dom k o).1).1 i s ⟨m.1.1, ge w o.1 ⟨m.1.1, m.2⟩⟩ m.1.2
  refine ⟨fun t => power R r (t * c), q, (deg · |>.1), fun {y t} y₀ l o => (spec t o _).1 fun u z m => ?_, ge, (deg · |>.2.1), fun i w s m => ?_,
    fun i t s o m => add_mul t x c ▸ (deg i).2.2 _ (by positivity) s m, fun i w s m pos z => ?_, fun i w t s o k m z => inj ex i o k ⟨m, z⟩, fun {w t} o k => ?_⟩
  · obtain ⟨q, lt : _ < y * β u⟩ := (mem_simplexLevelCell p y₀ d₀.le).1 (Graphs.mem_back.1 m)
    exact lt.trans_le (mul_le_mul_of_nonneg_right l (pos_of_mul_pos_right ((Graphs.total_pos p q).trans lt) y₀).le)
  · simpa using (deg i).2.2 0 le_rfl s (by simpa [power] using Cuts.mem_vanish_one.2 (Label.mem_sections.1 (scalarSections_le_sec_smul w m)).1)
  · obtain ⟨t, o, l⟩ := (eventually_all.2 fun z => eventually_all.2 fun j =>
      (Continuous.tendsto' (f := fun t => S.bound * (F₀.load z j + t * τ j)) (by fun_prop) 0 0 (by simp [Forest.load])).eventually_le_const (pos z j)).exists_gt
    simpa [(Label.mem_sections.1 (scalarSections_le_sec_smul w m)).1] using Graphs.mem_jointKer.1 (inj ex₀ i o l ⟨m, by simp [z]⟩) nofun nofun _ .univ (by simp)
  · simpa only [add_mul, mul_assoc] using (ex w _ (mul_pos o c₀) (dom k ⟨half_pos o, half_lt_self o⟩).2).2

end

end SteinbergForms.Scalar.Equations
