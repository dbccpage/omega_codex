import Gln.GaussianModel.SteinbergForms.Frames.Wronskians.ExpansionOperator
import Gln.GaussianModel.SteinbergForms.Lamination.Lists.UpperBounds.RankBounds

noncomputable section
namespace SteinbergForms.Lam.Wronskian
open GaussianFoundations Maass RankTwoForms SteinbergRankThree.Half SteinbergRankThree.Lam SteinbergRankThree.Lam.Cuts Function Filter Topology MeasureTheory SteinbergForms.Lam.Lists
open SteinbergRankThree (AdicField Bop Jet monomialAt)
open SteinbergRankThree.Lam.Wronskian (Fills decays_only)
open MvPowerSeries (coeff)
open scoped NNReal
open Finset
variable [Datum] {σ : Scale} {K : Lin} [Tensor K] [ValuedField K] [AdicField σ K] {J : Type} [Fintype J] {t t' q : Width} {h : ℝ} {Δ : Set D'ˣ}
  {w W : Option J → Width}

theorem canon_le_spread (y z : Hs m) : canon z ≤ canon y * spread y z ^ (m + 1) := by
  simpa [Casimir.rowSize] using Casimir.rowSize_le y z (Pi.single (.last m) 1)

theorem term_le {z : Option J → Hs m} {B : ℝ≥0} (o : 1 ≤ B) (l : ∀ a : J, spread (z none) (z a) ≤ B) {W k q : ℕ} {w : Option J → ℕ}
    (e : W + peakDeg m * 2 * q = ∑ a, w a + ∑ _ : J, k) :
    ‖standardVertexPeak (z none)‖₊ ^ (2 * q) * canon (z none) ^ W * growth k q (z none) (fun a : J => z a) * height (z none) ^ q ≤
      (B ^ (m + 1)) ^ (∑ a, w a + 2 * Fintype.card J * k) * ∏ a, canon (z a) ^ w a := by
  have s := (div_le_one (by simp)).1 ((div_mul_eq_mul_div ..).ge.trans (spike_mul_height (z none)))
  have L : ∀ a, spread (z none) (z a) ≤ B := Option.rec (by simpa) l
  have c (a) : canon (z none) ≤ B ^ (m + 1) * canon (z a) := by grw [canon_le_spread (z a) (z none), spread_comm, L, mul_comm]
  calc _ = (‖standardVertexPeak (z none)‖₊ * height (z none)) ^ (2 * q) * canon (z none) ^ W * ∏ a : J, (spread (z none) (z a) ^ (m + 1) / canon (z a)) ^ k := by rw [growth]; ring
    _ ≤ (∏ a, canon (z none) ^ w a) * ∏ a : J, (canon (z none) * (B ^ (m + 1) / canon (z a))) ^ k := by
      grw [s, ← pow_mul, ← pow_add, add_comm _ W, ← mul_assoc _ 2, e, pow_add, mul_assoc]
      simp only [mul_pow, prod_mul_distrib, prod_pow_eq_pow_sum]; gcongr with a; exact l a
    _ ≤ (∏ a, (B ^ (m + 1) * canon (z a)) ^ w a) * ∏ _ : J, ((B ^ (m + 1)) ^ 2) ^ k := by
      gcongr with a _ a; exact c a
      grw [c a, mul_assoc, mul_div_cancel₀ _ (by simp), sq]
    _ = _ := by simp only [mul_pow, prod_mul_distrib, prod_const, prod_pow_eq_pow_sum, card_univ]; ring

def rootPeak (q : Width) (i : σ) (z : Option J → Hs₂) : Cl := ∏ j, standardVertexPeak (z none j) ^ (2 * expo (q j) i)

theorem isMult_damper (q) : IsMult (rootPeak (σ := σ) (J := J) q) :=
  .prod fun j _ => (isFn_spike.comp (isFn_slot (𝕜 := ⊥) none j)).isMult_pow ((IsCount.expo _).const_mul 2)

theorem isMult_inv_damper (q) : IsMult fun (i : σ) z => (rootPeak (J := J) q i z)⁻¹ := by
  simp only [rootPeak, ← prod_inv_distrib, ← inv_pow]
  exact .prod fun j _ => (isInv_spike.isFn.comp (isFn_slot (𝕜 := ⊥) none j)).isMult_pow ((IsCount.expo _).const_mul 2)

theorem ray_le {L : Cuts K (Option J → Hs₂) (Option J → LeafGroup)} {δ : J → D'ˣ} {y : Option J → Hs₂} {τ : Option J → Width} (p : t.Pos)
    (e : ∀ a : J, unitMat (δ a) • y none = y a) (l : ∀ (a : J) j, τ none j + τ a j < t j) : (ideal L ray δ fun _ => t) ≤ pointsIdeal L y τ := by
  have k : pointsIdeal L y τ = ideal L (cells fun a => (1, y a)) 1 τ := by simp [ideal_cells]
  rw [k]
  refine iSup_le fun a => (Diag.boxIdeal_le_sup (e := cells (fun a => (1, y a)) none) (e' := cells (fun a => (1, y a)) (some a)) (δ := 1) (δ' := 1)
    (t := τ none) (u := τ a) (fun j z => ?_) p (l a)).trans (sup_le (le_iSup_of_le none le_rfl) (le_iSup_of_le (some a) le_rfl))
  · simpa [Edge.dist, Edge.base, ray, cells, ← e a, gap_comm (z none j)] using gap_triangle (unitMat (δ a) j • z none j) (y a j) (z a j)

structure Lifts (L : Cuts K (Option J → Hs₂) (Option J → LeafGroup)) (Δ : Set D'ˣ) (t : Width) (s F : L.Fun) : Prop where
  same {τ} (y) : (∀ a, τ a ≤ t) → F - s ∈ pointsIdeal L (fun _ => y) τ
  other {τ} (δ : Option J → D'ˣ) (y : Hs₂) : (∀ a, τ a ≤ t) → (δ ≠ fun _ => δ none) → (∀ a, δ a / δ none ∈ Δ) → F ∈ pointsIdeal L (fun a => unitMat (δ a) • y) τ

theorem Lifts.smul {L : Cuts K (Option J → Hs₂) (Option J → LeafGroup)} {s F} (l : Lifts L Δ t s F) (a : (Bop K)ᵐᵒᵖ) : Lifts L Δ t (a • s) (a • F) :=
  ⟨fun y k => smul_sub a F s ▸ Submodule.smul_mem _ a (l.same y k), fun δ y k n d => Submodule.smul_mem _ a (l.other δ y k n d)⟩

variable [DecidableEq J] {L : Label K (Option J → Hs₂) (Option J → Γ) (Option J → LeafGroup)} {s F : L.Fun}

theorem Slow.le_term (S : Slow σ J t q h) (k : s ∈ L.sections (bundle W)) : ∃ C,
    letI ρ (i : σ) (_ : Option J → LeafGroup) (z : Option J → Hs₂) := size C i * (‖rootPeak q i z‖₊ * ∏ j, canon (z none j) ^ expo (W none j) i) * grow t q i z
    IsWeight ρ ∧ L.Le (L.app S.op (L.mul (rootPeak q) s)) ρ := by
  have M := IsMetric.pi fun a => isMetric_metric (σ := σ) (W a)
  have d := isMult_damper (σ := σ) (J := J) q
  have o : IsOper fun i f => rootPeak (σ := σ) (J := J) q i * f := by ordinary
  refine (L.exists_le_of_mem k M (.pi fun a => keeps_metric (W a))).imp fun C l => ⟨((IsMetric.size C).1.mul (.mul (by ordinary)
    (.prod fun j _ => ((nef_canon ⊥).comp (isFn_slot none j)).isNef.1.power (.expo _)))).mul (isWeight_grow _ t q), ?_⟩
  rw [Jets.mul, ← Module.End.mul_apply, ← L.app_comp S.isOper o]
  refine l.app ((IsMetric.size C).1.mul M.1) (S.isOper.comp o) (.of_forall fun 𝕜 R ε p => ⟨R, S.op_le.mono fun i o g _ f F z r => ?_⟩)
  refine le_mul_of_one_le_of_le (one_le_size.2 p.le) (o z (.mul (.prod fun j _ => (isFn_spike.comp (isFn_slot none j)).pow _) F.1) fun x v => ?_)
  grw [Pi.mul_apply, nnnorm_mul, F.2 _ (Slow.elim_mem r v)]
  simp only [piWeight, Fintype.prod_option, metric, Option.elim', fun a j => canon_of_mem_region (mem_region_pi.1 (mem_region_pi.1 v a) j), one_pow,
    prod_const_one, rootPeak]
  exact le_of_eq (by ring)

variable (J) in
theorem exists_term {r : ℝ} (z : 0 < r) : ∃ B, ∀ {σ : Scale} {K : Lin} [Tensor K] [ValuedField K] [AdicField σ K]
    {t t' q h} (S : Slow σ J t q h) {Δ} {w W : Option J → Width}
    {L : Label K (Option J → Hs₂) (Option J → Γ) (Option J → LeafGroup)} {s}, Distant B Δ → 1 ∈ Δ → Width.Pos t' → q.Pos → (W none).Pos → (∀ a, r • t' ≤ w a) →
    (∀ j, W none j + (peakDeg m * 2 : ℕ) * q j = ∑ a, w a j + ∑ _ : J, t j / (m + 1)) → s ∈ L.sections (bundle W) →
      ∃ F, L.Decays (bundle w) F ∧ Lifts L.toCuts Δ t' (L.app S.op (L.mul (rootPeak q) s)) F := by
  refine (exists_lift (Option J) J (div_pos z three_pos)).imp fun B H σ K _ _ _ t t' q h S Δ w W L s d o p Q pos wide E k => ?_
  obtain ⟨C, ρ, l⟩ := S.le_term k
  have n (a j) : 0 ≤ w a j := (((p.smul z).mono (wide a)) j).le
  have n' (j) : 0 ≤ t j / (m + 1) := div_nonneg (S.pos j).le (by positivity)
  have thick {τ : Option J → Width} (l : ∀ a, τ a ≤ t') (a : J) (j) : τ none j + τ a j < 3 * t' j := by linarith [l none j, l a j, p j]
  refine (H ray (δ := 1) (w := w) (fun _ => d) (fun _ => o) (p.smul three_pos) (by simpa [smul_smul]) l ρ ⟨_, Q.least, ?_⟩).imp fun F ⟨a, b, c⟩ =>
    ⟨a, fun y l => sub_mem_comm_iff.1 (ray_le (p.smul three_pos) (by simp) (thick l) b), fun δ y l n k => 
      ray_le (p.smul three_pos) (fun a => by simp [← mul_smul]) (thick l)
      (c (fun a => δ a / δ none) (fun e => n (funext (Option.rec rfl fun a => div_eq_one.1 (congrFun e a)))) fun a => k a)⟩
  choose D b using fun j => ((IsCount.expo (σ := σ) (∑ a, w a j)).add ((IsCount.expo (t j / (m + 1))).const_mul (2 * Fintype.card J))).pow_le_size ((1 ⊔ B) ^ (m + 1))
  have key (j) : ∀ᶠ i : σ in σ.𝒰, ∀ z ∈ tube (ray (ι := J)) B 1, ‖standardVertexPeak (z none j)‖₊ ^ (2 * expo (q j) i) * canon (z none j) ^ expo (W none j) i *
      growth (expo (t j / (m + 1)) i) (expo (q j) i) (z none j) (fun a : J => z a j) * height (z none j) ^ expo q.least i ≤
        size (D j) i * ∏ a, canon (z a j) ^ expo (w a j) i := by
    filter_upwards [b j, scaledExponent_mono (q.least_le j), scaledExponent_sum (S := univ) fun a _ => n a j, scaledExponent_sum (S := univ) fun (_ : J) _ => n' j,
      scaledExponent_add (sum_nonneg (s := univ) fun a _ => n a j) (sum_nonneg (s := univ) fun (_ : J) _ => n' j), eventually_exponent_nat_mul (peakDeg m * 2) (q j),
      scaledExponent_add (pos j).le (mul_nonneg (peakDeg m * 2).cast_nonneg (Q j).le)] with i b l e₁ e₂ e₃ e₄ e₅ z u
    grw [pow_le_pow_right' (one_le_height _) l, ← b, e₁]
    exact term_le (z := (z · j)) le_sup_left (fun a => le_sup_of_le_right (by simpa [ray, Edge.base] using u a j)) (by rw [← e₁, ← e₂, ← e₃, ← e₄, ← e₅, E])
  obtain ⟨A, a⟩ := (IsCount.expo (σ := σ) q.least).pow_le_size (1 ⊔ B)
  refine ⟨C + A + ∑ j, D j, ?_⟩
  filter_upwards [eventually_all.2 key, a] with i key a z u
  have o : 1 ≤ (1 ⊔ B) * ∏ j, height (z none j) := one_le_mul le_sup_left (one_le_prod fun _ _ => one_le_height _)
  have l : height z ≤ _ := height_pi_le.2 ⟨o, fun a => height_pi_le.2 ⟨o, fun j => (height_le_spread (z none j) _).trans (mul_le_mul'
    (a.rec (by simp) fun a => le_sup_of_le_right (by simpa [ray, Edge.base] using u a j))
    (single_le_prod (f := fun j => height (z none j)) (fun _ _ => one_le_height _) (mem_univ j) :))⟩⟩
  simp only [wt, widthExponents]
  grw [l, size_add, size_add, ← a, size_sum, Finset.prod_comm, mul_assoc _ (∏ j, size _ _), ← prod_mul_distrib, ← prod_le_prod fun j _ => key j z u]
  apply le_of_eq; simp only [rootPeak, grow, Fin.prod_univ_two, nnnorm_mul, nnnorm_pow]; ring

theorem Slow.only_mem (S : Slow σ J t q h) (l : Lifts L.toCuts Δ t' (L.app S.op (L.mul (rootPeak q) s)) F) {x A Z}
    (k : s ∈ cellsKer L.toCuts (Option.elim' x fun _ => (1, S.y)) A) (b : ∀ a, (A a).peak ≤ t') (z : MeasurableSet Z)
    (p : ∀ g ∈ Z, ∀ a : J, (onLeaf 1 (g (some a)), t) ∈ A a)
    (far : ∀ g ∈ Z, ∀ u : Option J → Gd, (∀ a, u a ∈ (A a).supp) → ∀ a δ, toTranslationGroup δ = LeafGroup.toTranslationGroup (g a) * u a / (LeafGroup.toTranslationGroup (g none) * u none) → δ ∈ Δ) :
    L.only Z F ∈ cellsKer L.toCuts (fun _ => x) A := mem_cellsKer.2 fun δ τ Y y c => by
  rw [L.only_only y z]
  obtain e | ⟨g, u, v⟩ := (Y ∩ Z).eq_empty_or_nonempty
  · simp [e]
  have le (a) := (Cell.le_peak (c g u a)).trans (b a)
  by_cases e : δ = fun _ => δ none
  swap
  · exact Wronskian.only_mem (y.inter z) (l.other δ _ le e fun a => far g v _ (fun a => Cell.mem_supp (c g u a)) a _ (by simp [shift, mul_assoc, div_eq_mul_inv]))
  rw [e, ← sub_add_cancel F (L.app S.op (L.mul (rootPeak q) s)), map_add, L.only_app _ S.isOper, L.only_mul _ (isMult_damper q)]
  refine add_mem (Wronskian.only_mem (y.inter z) (l.same _ le)) (S.op_mem (mul_mem (isMult_damper q) ?_))
  convert mem_cellsKer.1 k (Option.elim' (δ none) 1) (Option.elim' (τ none) fun _ => t) _ (y.inter z) fun g u =>
    Option.rec (c g u.1 none) fun a => by simpa [shift, onLeaf] using p g u.2 a using 2
  ext1 a; cases a <;> simp

end SteinbergForms.Lam.Wronskian
