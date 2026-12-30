import Gln.GaussianModel.SteinbergForms.Local.RationalLines.ZeroEstimate
import Gln.GaussianModel.SteinbergForms.Local.MatrixTests.LimitConfigurations
import Gln.GaussianModel.SteinbergForms.Sheets.ZeroEstimates.Main
import Gln.GaussianModel.SteinbergForms.Sheets.Lines.GenericProblemType

noncomputable section
namespace SteinbergForms.Sheets.Zeros
open GaussianFoundations GaussianFoundations.Galois Maass RankTwoForms ValuedField Filter Topology SteinbergRankThree SteinbergRankThree.Bop Lin.Sub
open SteinbergRankThree.Half (Cl)
open SteinbergRankThree.Datum (ℓ)
open SteinbergForms.Leaf (Roots)
open SteinbergForms.Local (opLength IsLine limTest)
open SteinbergForms.Local.Lengths (tuple)
open SteinbergForms.Sheets.Lines (evalAt)

variable [SteinbergRankThree.Datum] {σ : Scale} {K : Lin} [Tensor K] [ValuedField K] {J : Type} [Fintype J] {θ : ℝ}

section
variable {α β : Type} [Fintype α] [Fintype β]

structure IsImage (H : Matrix (Unit ⊕ α) (Unit ⊕ β) (Bop K)) (b : K.Map β Unit) (g : K.Map β α) : Prop where
  left : toMap H.toCols₁ = both 1 0
  right : toMap H.toCols₂ = both b g

theorem exists_isImage {I : Type*} {Ω : I → Lin} [∀ j, Tensor (Ω j)] [∀ j, ValuedField (Ω j)] {R : Type} [Ring R] {φ : ∀ j, R →+* Bop (Ω j)}
    {b : ∀ j, (Ω j).Map β Unit} {g : ∀ j, (Ω j).Map β α} (h : IsMatrix φ b) (k : IsMatrix φ g) :
    ∃ H : Matrix _ _ R, ∀ j, IsImage (H.map (φ j)) (b j) (g j) := by
  obtain ⟨⟨A, x⟩, B, y⟩ := And.intro (IsMatrix.ofMat (φ := φ) (.pair 1 0 : Mat Unit (Unit ⊕ α))) (h.both k)
  exact ⟨A.fromCols B, fun j => ⟨(x j).trans (by ext; simp), y j⟩⟩

theorem IsImage.markSub_eq {H b} {g : K.Map β α} (h : IsImage H b g) : markSub H = b.image g.ker := by
  ext; simp [markSub, h.1, h.2, Sum.elim_eq_iff, and_comm]
end

theorem tendsto_opLength {s : J → Bop K} (n : ∀ j, ‖s j‖ ≤ 1) (Y) :
    Tendsto (fun θ => opLength s Y θ / θ) atTop (𝓝 (1 - rk (inter fun j => (s j).val.preimage (Y j)))) := by
  have := within_ball (Local.Lengths.act_tuple_le n) 0
  convert ((tendsto_len_div_atTop ((tuple s).act (ball 0) ⊔ lat (.pi Y))).sub_const (rk (.pi Y))).congr'
    ((eventually_gt_atTop 0).mono fun _ p => (Local.Lengths.opLength_div n p).symm) using 2
  rw [show (inter fun j => (s j).val.preimage (Y j)) = (tuple s).preimage (.pi Y) by ext; simp, Lin.Map.rk_preimage]; simp [exc]

theorem opLength_le_add {s : J → Bop K} (n : ∀ j, ‖s j‖ ≤ 1) (Y Y') (p : 0 < θ) : opLength s Y θ / θ ≤ opLength s Y' θ / θ + ∑ j, excMod θ (Y' j) (Y j) := by
  have := within_ball (Local.Lengths.act_tuple_le n) 0
  have e (Y) : opLength s Y θ = len ((tuple s).act (ball 0)) (sub (.pi Y) ⊔ ball θ) := by
    rw [opLength, Local.Lengths.opSol_eq, len_act_eq _ _ _ (by within)]
  simp only [excMod, ← Finset.sum_div, ← add_div]
  grw [e, len_triangle _ (lat (.pi Y') ⊔ ball θ) _, ← Local.Lengths.opLength_eq n p.le, len_sup_of_le le_sup_right, ← len_pi _ _ fun _ => by within]
  apply le_of_eq; congr 3
  · simp
  · rw [pi_sup]; congr 1 <;> ext <;> simp [ball, Unique.forall_iff]

variable [AdicField σ K] {𝒦 : Ultrafilter ℕ} {P P' : Power K 𝒦} {R : ℝ} {i : ℕ} {a : ℕ → ℝ → Local.Problem σ J (Roots Cl)}
  {f : ℚ_[ℓ] → ℝ → Local.Problem σ J Unit}

variable (a) in
abbrev along (D : ℕ → ℝ) (F : Fibre P) (m : ℕ × P.J) := (a m.1 (D m.1)).mat (F.pt m)

theorem half_lt : half < (ℓ : ℝ) ^ (-4⁻¹ : ℝ) := Real.rpow_lt_rpow_of_exponent_lt Bop.one_lt (by norm_num)
theorem half_subset {k z} (h : z ∈ discOf half k) : z ∈ disc k := by
  rw [disc, Set.mem_ofPred, show 4 * ℓ ^ k = 2 * ℓ ^ k * 2 by ring, pow_mul]
  grw [mem_half.1 h]; exact pow_le_of_le_one (by simp) (Nat.cast_inv_le_one _) two_ne_zero

variable (L : IsLine K R i a f) (wide : R ∈ Set.Ico ((ℓ : ℝ) ^ (-4⁻¹ : ℝ)) 1)
include L wide

theorem exists_tests_limTest_le_iff (D : ℕ → ℝ) {α β : J → Type} [∀ j, Fintype (α j)] [∀ j, Fintype (β j)] (H : ∀ j, Matrix (α j) (Unit ⊕ β j) (Form K)) {S : Set Site}
    (cS : S.Countable) : ∃ T : ℕ → ℝ → Cl → ℝ, (∀ k, ∀ z ∈ discOf half k, ∀ θ > 0, ∀ Θ ≥ θ, T k θ z ≤ T k Θ z) ∧
      (∀ᶠ k in atTop, (∀ Θ ≤ D k, HarnackProperty (4⁻¹ / ℓ ^ k) (discOf half k) Θ (T k)) ∧ ∀ y, ‖y‖ ≤ half → ∀ Y, (∀ j, On S (Y j)) → ∀ θ > 0,
        T k θ (level k y) ≤ Local.test ((a k (D k)).mat y) Y θ + ∑ j, markLen ((H j).map (evalAt k (level k y))) (Y j) θ / θ) ∧
      ∀ {P : Power K 𝒦} (F : Fibre P) (Y : _ → J → _), (∀ m j, On S (Y m j)) → (∀ j, P.V.lim (Y · j) = markSub ((H j).map F.value)) → ∀ ρ,
        ∑ j, rk (toMap ((H j).map F.value).toCols₂).range + limTest (uiter 𝒦 P.inner) (along a D F) Y ≤ ρ ↔
          ∀ θ > 0, ∀ s > ρ, ∀ᶠ m in uiter 𝒦 P.inner, T m.1 θ (level m.1 (F.pt m)) ≤ s := by
  classical
  have pR := (pos_half.trans half_lt).trans_le wide.1
  have E : ∀ᶠ k in atTop, ∃ s : J → terms Cl K, (∀ Θ ≤ D k, HarnackProperty (4⁻¹ / ℓ ^ k) (discOf half k) Θ fun θ z =>
      matLen (big (fun j => (H j).map (evalAt k z)) (s · |>.1 z)) θ / θ) ∧
      ∀ y, ‖y‖ ≤ half → ∀ Y, (∀ j, On S (Y j)) → ∀ θ, Local.length ((a k (D k)).mat y) Y θ = opLength (s · |>.1 (level k y)) Y θ := by
    filter_upwards [L.slow, eventually_level_mem pos_half] with k ⟨c, n, h⟩ mem
    choose m slow eq using h (D k)
    obtain ⟨π, nz, lπ, nπ, hπ⟩ := exists_param k
    obtain ⟨U, B, cU, lifts⟩ := exists_lifts_family hπ nz fun x : Σ j, α j × (Unit ⊕ β j) => H x.1 x.2.1 x.2.2 k
    obtain ⟨C, full, d⟩ := Local.exists_fits (a k (D k)).Col (fun _ : Unit => (⊥ : K.Sub Unit)) (cS.union cU)
    rw [Set.disjoint_union_left] at d
    have one {x y : Cl} (h : ‖x‖ ^ ℓ ^ k ≤ ‖y‖ ^ ℓ ^ k) : ‖x / y‖ ≤ 1 :=
      norm_div x y ▸ div_le_one_of_le₀ (le_of_pow_le_pow_left₀ (NeZero.ne _) (norm_nonneg _) h) (norm_nonneg _)
    obtain ⟨s, row, len⟩ := exists_ops (a := fun w j => m j (π / c * w)) (fun j => (slow j).comp_mul (one (by rw [n, nπ]; exact wide.1))) full
    refine ⟨fun j => ⟨fun z => s j ((z - 1) / π), fun _ => norm_le_one_iff.1 ((row j).1 _), _, C.sites.countable_toSet, fun _ => (row j).2 _⟩,
      fun Θ l => ?_, fun y l Y o θ => ?_⟩
    · refine IsTame.harnackProperty_level (K := K) (L := fun θ z => matLen (big (fun j => (H j).map (evalAt k z)) (s · ((z - 1) / π))) θ) (by simp) nz lπ
        (by rw [nπ, half_eq]) ?_
      simp only [add_sub_cancel_left, mul_div_cancel_left₀ _ nz]
      exact (isTame_big (H := fun w j => (H j).map (evalAt k (1 + π * w))) row (cU.union C.sites.countable_toSet) d.2.symm fun j u v => lifts ⟨j, u, v⟩).mono l
    · refine .trans ?_ (len _ (one (nπ ▸ le_trans ((mem y).2 l) half_lt.le)) Y θ ⟨full.one, fun j => On.mono (o j) d.1.subset_compl_right⟩)
      rw [funext (eq · y), mul_comm, div_mul_div_cancel₀ nz]; rfl
  obtain ⟨s, E⟩ := Filter.skolem.1 E
  refine ⟨fun k θ z => matLen (big (fun j => (H j).map (evalAt k z)) (s k · |>.1 z)) θ / θ, fun k z m θ p _ => matLen_div_mono (fun u v => ?_) p, ?_,
    fun {P} F Y o e ρ => ?_⟩
  · obtain e | ⟨w, e | e⟩ := big_entry u v <;> rw [e]
    exacts [by simp, Lines.norm_evalAt (half_subset m) _, mul_le (Lines.norm_evalAt (half_subset m) _) (norm_term_le ..)]
  · filter_upwards [E, eventually_level_mem pos_half] with k E mem
    refine ⟨E.1, fun y l Y o θ p => ?_⟩
    grw [matLen_big_le (H := fun j => (H j).map (evalAt k _)) (fun _ _ _ => Lines.norm_evalAt (half_subset ((mem y).2 l)) _) (fun _ => norm_term_le ..) Y p.le,
      Local.test, E.2 y l Y o, add_div, Finset.sum_div]
  let t (j) : terms (ℕ × P.J) K := ⟨fun m => (s m.1 j).1 (level m.1 (F.pt m)), fun m => (s m.1 j).2.1 _, by
    choose S c o using fun k => (s k j).2.2
    exact ⟨_, Set.countable_iUnion c, fun m => (o m.1 _).mono (Set.subset_iUnion S _)⟩⟩
  let M := big (fun j => (H j).map F.sample) t
  have lim {θ} (p : 0 < θ) := tendsto_matLen_limOp P.V M p
  have pt (m) := map_big ((Pi.evalRingHom _ m).comp (terms _ K).subtype) (fun j => (H j).map F.sample) t
  replace lim {θ} (p : 0 < θ) := (lim p).congr fun m => congr(matLen $(pt m) θ / θ)
  have (j : J) := HasLim.of_on (K := fun _ => K) cS (o · j)
  choose U cU oU using fun j => (t j).2.2
  have len {θ} (p : 0 < θ) : Tendsto (fun m => Local.test (along a D F m) (Y m) θ) (uiter 𝒦 P.inner) _ :=
    ((Local.Lengths.tendsto_opLength_lim (s := fun m j => (t j).1 m) (Set.countable_iUnion cU) (fun m j => (oU j m).mono (Set.subset_iUnion U j))
      (fun _ _ => norm_term_le ..) (norm_limOp_le P.V <| t ·) (graph_limOp P.V <| t ·) Y p).div_const θ).congr' (eventually_uiter.2
      ((E.filter_mono P.free).mono fun k E => .of_forall fun j =>
        congrArg (· / θ) (E.2 _ ((le_half (norm_nonneg _)).2 (F.small (k, j))) _ (o (k, j)) θ).symm))
  have top := tendsto_opLength (norm_limOp_le P.V <| t ·) fun j => P.V.lim (Y · j)
  have r : limTest (uiter 𝒦 P.inner) (along a D F) Y = _ := le_antisymm
    (Local.limTest_le_iff.2 fun θ p _ l => (len p).eventually_le_const (lt_of_le_of_lt (ge_of_tendsto top ((eventually_ge_atTop θ).mono fun _ =>
      Local.Lengths.opLength_div_mono (norm_limOp_le P.V <| t ·) p)) l))
    (le_of_tendsto top ((eventually_gt_atTop 0).mono fun θ p => (len p).limUnder_eq ▸ Local.limUnder_le_limTest p))
  simp only [r, e]
  rw [← rank_big (fun j => (H j).map F.value), ← show M.map (limOp P.V) = big (fun j => (H j).map F.value) _ from map_big ..]
  exact ⟨fun h θ p s l => (lim p).eventually_le_const ((matLen_div_le (fun _ _ => norm_limOp_le ..) p).trans_lt (h.trans_lt l)), fun h =>
    le_of_tendsto (tendsto_matLen _) ((eventually_gt_atTop 0).mono fun θ p => le_of_forall_gt_imp_ge_of_dense fun s l => le_of_tendsto (lim p) (h θ p s l))⟩

omit L wide in
theorem exists_lim_family (P : Power K 𝒦) (Z : J → P.V.K.Sub Unit) : ∃ (Y : ℕ × P.J → J → K.Sub Unit) (S : Set Site), S.Countable ∧ (∀ m j, On S (Y m j)) ∧
    (∀ j, P.V.lim (Y · j) = Z j) ∧ ∀ {D} {F : Fibre P} {C}, Local.IsLimit P.V (along a D F) C → limTest (uiter 𝒦 P.inner) (along a D F) Y = 1 - C.count Z := by
  choose Y h e using fun j => P.V.exists_lim (Z j)
  choose S c o using fun j => HasLim.exists_on (K := fun _ => K) (Y j)
  refine ⟨fun m j => Y j m, _, Set.countable_iUnion c, fun m j => On.mono (o j m) (Set.subset_iUnion S j), e, fun {D F C} l => ?_⟩
  have : C.count _ = _ := l id fun m j => Y j m
  simp only [e] at this; rw [this, sub_sub_cancel]; rfl

theorem count_le_transport {D : ℕ → ℝ} (deep : Tendsto D atTop atTop) {F : Fibre P} {F' : Fibre P'} {C C' τ} (c : Local.IsLimit P.V (along a D F) C)
    (c' : Local.IsLimit P'.V (along a D F') C') (t : F.IsTransport F' τ) {Z : J → P.V.K.Sub Unit} (z : ∀ j, F.field (Z j)) :
    C.count Z ≤ C'.count fun j => τ (Z j) := le_of_forall_pos_le_add fun ε p => by
  obtain ⟨δ, q, small⟩ := exists_pos_mul_lt p (2 * Fintype.card J)
  choose E h d d' using fun j => F.exists_expr (z j) q
  have M (j) : ∃ (α β : Type) (_ : Fintype α) (_ : Fintype β) (H : Matrix α (Unit ⊕ β) (Form K)), ∀ G, markSub (H.map G.2.value) = E j G := by
    obtain ⟨α, β, _, _, g, b, m, e⟩ := h j
    obtain ⟨H, k⟩ := exists_isImage (.ofMat b) m
    exact ⟨_, _, inferInstance, inferInstance, H, fun G => (k G).markSub_eq.trans (by simp [e])⟩
  choose α β _ _ H e using M
  obtain ⟨Y, S, s, o, l, x⟩ := exists_lim_family (a := a) P (E · ⟨P, F⟩)
  obtain ⟨Y', S', s', o', l', x'⟩ := exists_lim_family (a := a) P' (E · ⟨P', F'⟩)
  obtain ⟨T, -, har, iff⟩ := exists_tests_limTest_le_iff (𝒦 := 𝒦) L wide D H (s.union s')
  have le := (iff F' Y' (fun m j => On.mono (o' m j) Set.subset_union_right) (fun j => (l' j).trans (e j ⟨P', F'⟩).symm) _).2 fun θ p s k => eventually_uiter.2 <|
    ((F.everywhere (T := T) (fun Θ => P.free ((har.and (deep.eventually_ge_atTop Θ)).mono fun _ h => h.1.1 Θ h.2))
      ((iff F Y (fun m j => On.mono (o m j) Set.subset_union_left) (fun j => (l j).trans (e j ⟨P, F⟩).symm) _).1 le_rfl) p k).and F'.eventually_half).mono
      fun k h => .of_forall fun j => h.1 _ (by simpa using h.2 _ 1 norm_one)
  rw [x c, x' c', Finset.sum_congr rfl fun j _ => show rk (toMap ((H j).map F'.value).toCols₂).range = rk (toMap ((H j).map F.value).toCols₂).range from
    F'.rank_eq F (H j).toCols₂] at le
  have u := (C.dist_count_le Z (E · ⟨P, F⟩)).trans (Finset.sum_le_card_nsmul _ _ _ fun j _ => (d j).le)
  have v := (C'.dist_count_le (τ <| Z ·) (E · ⟨P', F'⟩)).trans (Finset.sum_le_card_nsmul _ _ _ fun j _ => (d' j t).le)
  rw [Real.dist_eq, abs_le, nsmul_eq_mul, Finset.card_univ] at u v
  linarith

end SteinbergForms.Sheets.Zeros
