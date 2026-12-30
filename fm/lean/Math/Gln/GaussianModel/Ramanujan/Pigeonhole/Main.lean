import Gln.GaussianModel.Ramanujan.Pigeonhole.Cells
import Gln.GaussianModel.Ramanujan.LengthCategory.Ultraproduct

namespace RamanujanBound
open CategoryTheory Filter Topology Pigeon

namespace Pigeon.Means
variable {p : ℕ} {F : Fld p} {K : Type} [Field K] {A I : Type} [Fintype A] {C : LenCat K}

theorem exists_means (P : Means F A C 1) : ∃ (M N : Mean A C P.D) (m : ∀ {Y}, ((P.Φ true).obj Y ⟶ (P.Φ false).obj Y) → (M.obj Y ⟶ N.obj Y)),
    M.Disjoint N ∧ (∀ Y φ, isoError (@m Y φ) = isoError φ) ∧
      ∀ (Y Z : A → C) (f : ∀ a, Y a ⟶ Z a) φ ψ, rank (M.map f ≫ m ψ - m φ ≫ N.map f) = rank (defect P.Φ f φ ψ) := by
  choose T e using P.exists_mean
  replace e (b) := (e b).some
  refine ⟨⟨_, P.nonneg _, P.sum_eq _, T true⟩, ⟨_, P.nonneg _, P.sum_eq _, T false⟩, fun φ => (e true).inv.app _ ≫ φ ≫ (e false).hom.app _,
    P.disjoint, fun Y φ => ?_, fun Y Z (f : Y ⟶ Z) φ ψ => ?_⟩
  · have l (b) := len_congr ((e b).app Y)
    change isoError ((e true).inv.app Y ≫ φ ≫ (e false).hom.app Y) = _
    rw [isoError_eq, isoError_eq, rank_epi_comp, rank_comp_mono, l, l]
  · refine (rank_congr (g := defect (fun b => sumFunctor (T b)) f _ _) ((e true).app Y) ((e false).app Z) ?_).symm
    have n (b) := (e b).hom.naturality f
    simp only [defect, Iso.app_hom, Preadditive.comp_sub, Preadditive.sub_comp, Category.assoc] at n ⊢
    rw [← reassoc_of% n, n]; simp only [Iso.hom_inv_id_app_assoc]

theorem exists_limit (𝒰 : Ultrafilter I) (P : I → Means F A C 1) :
    ∃ (Q : Means F A C 1) (m : ∀ {Y}, (∀ n, ((P n).Φ true).obj Y ⟶ ((P n).Φ false).obj Y) → ((Q.Φ true).obj Y ⟶ (Q.Φ false).obj Y)),
      (∀ Y φ, Tendsto (fun n => isoError (φ n)) 𝒰 (𝓝 (isoError (@m Y φ)))) ∧
        ∀ (Y Z) (f : Y ⟶ Z) (φ : ∀ n, _) (ψ : ∀ n, _), Tendsto (fun n => rank (defect (P n).Φ f (φ n) (ψ n))) 𝒰 (𝓝 (rank (defect Q.Φ f (m φ) (m ψ)))) := by
  have lim (b a) : ∃ w ∈ Set.Icc (0 : ℝ) 1, Tendsto (fun n => (P n).w b a) 𝒰 (𝓝 w) :=
    isCompact_Icc.ultrafilter_le_nhds' (𝒰.map _) (mem_map.2 (univ_mem' fun n =>
      ⟨(P n).nonneg b a, (Finset.single_le_sum (fun a _ => (P n).nonneg b a) (Finset.mem_univ a)).trans_eq ((P n).sum_eq b)⟩))
  choose w mem t using lim
  have bdd (b) (Y : A → C) : isBdd 𝒰 (fun n => (P n).D) fun n => ((P n).Φ b).obj Y :=
    isBdd_of_le fun n => (P n).len_le b fun a => Finset.single_le_sum (fun a _ => len_nonneg (Y a)) (Finset.mem_univ a)
  refine ⟨⟨.ultra 𝒰 fun n => (P n).D, fun b => Ultra.lim 𝒰 _ (bdd b), w, .ultra 𝒰 fun n => (P n).isOver, fun b a => (mem b a).1,
    fun b => tendsto_nhds_unique (tendsto_finsetSum _ fun a _ => t b a) (by simp [Means.sum_eq]),
    fun a => mul_eq_zero.1 (tendsto_nhds_unique ((t true a).mul (t false a)) (by simp [fun n => mul_eq_zero.2 ((P n).disjoint a)])),
    fun b _ _ f => tendsto_nhds_unique (Ultra.rank_lim 𝒰 _ (bdd b) f) (by simpa only [Means.rank_eq] using tendsto_finsetSum _ fun a _ => (t b a).mul_const _),
    inferInstance, inferInstance⟩, fun φ => (NullSerreQuotient.Q _).map (BddFamily.homMk φ), fun Y φ => ?_, fun Y Z f φ ψ => ?_⟩
  · exact Ultra.tendsto_isoError (X := ⟨_, bdd true Y⟩) (Y := ⟨_, bdd false Y⟩) (BddFamily.homMk φ)
  · have := BddFamily.tendsto_rank (defect (fun b => BddFamily.lift 𝒰 _ (bdd b)) f (BddFamily.homMk φ) (BddFamily.homMk ψ))
    rwa [← one_mul (rank (defect ..)), ← rank_defect_comp _ (NullSerreQuotient.Q _)] at this

end Pigeon.Means

theorem theorem_H (k : ℝ) (d : ℕ) (c : ℝ) {η : ℝ} (pos : 0 < η) : ∃ R : ℕ, ∀ {p : ℕ} {F : Fld p}, HardWith F.L k →
    ∀ {K : Type} [Field K] {C : LenCat K}, C.Over F → ∀ {A V X : Type} [Fintype A] [Fintype V] [Fintype X], R ≤ Fintype.card A →
    ∀ s t : X → V, (∀ v, Nat.card {x // s x = v ∨ t x = v} ≤ d) → ∀ (E : V → A → C) (f : ∀ x a, E (s x) a ⟶ E (t x) a) (m : V → ℝ),
    (∀ v a, len (E v a) ≤ m v) → ∑ v, m v ≤ c →
    ∃ (D : LenCat K) (M N : Mean A C D) (φ : _), D.Over F ∧ M.Disjoint N ∧ M.error N s t E f φ ≤ η := by
  obtain ⟨R, h⟩ := related k d c pos
  refine ⟨R, fun hard K _ C o A V X _ _ _ big s t deg E f m le sum => ?_⟩
  have degree (u : X → V) (e : ∀ x, s x = u x ∨ t x = u x) : Degree u d := .of_card fun v =>
    (Finite.card_le_of_embedding (Subtype.impEmbedding _ _ fun x q => q ▸ e x)).trans (deg v)
  obtain ⟨P, φ, l⟩ := h hard o big (degree s (by simp)) (degree t (by simp)) E f m le sum
  obtain ⟨M, N, m, dis, iso, comm⟩ := P.exists_means
  exact ⟨P.D, M, N, fun v => m (φ v), P.isOver, dis, by simp only [Mean.error, iso, comm]; exact l⟩

theorem pigeonhole {p : ℕ} (F : Fld p) [IsHard F.L] {Ω : Type} [MeasurableSpace Ω] (𝒞 : Colours Ω) {Γ : Type*} [Group Γ] [MulAction Γ Ω]
    [𝒞.Invariant Γ] [𝒞.FiniteEntropy Γ] {V X : Type} [Fintype V] [Fintype X] (s t : X → V) (γ : X → Γ) (c : ℝ) {η : ℝ} (pos : 0 < η) :
    ∃ R : ℕ, ∀ {K : Type} [Field K] {C : LenCat K}, C.Over F → ∀ {A : Type} [Fintype A], R ≤ Fintype.card A →
    ∀ (E : V → A → Coloured 𝒞 C) (f : ∀ x a, (E (s x) a).obj ⟶ (E (t x) a).obj), (∀ v a B, rank ((E v a).e B) ≤ c * 𝒞.mass B) →
    (∀ x a, (E (s x) a).IsMap (γ x) (E (t x) a) (f x a)) →
    ∃ (D : LenCat K) (M N : Mean A C D) (φ : _), D.Over F ∧ M.Disjoint N ∧ M.error N s t (fun v a => (E v a).obj) f φ ≤ η ∧
      ∀ v B, (M.map fun a => (E v a).e B) ≫ φ v = φ v ≫ N.map fun a => (E v a).e B := by
  classical
  obtain ⟨k, hard⟩ := IsHard.out (L := F.L)
  obtain ⟨ε, ε0, small⟩ := exists_pos_mul_lt (half_pos pos) ((2 * Fintype.card V + 4 * Fintype.card X) * |c|)
  obtain ⟨d, cells⟩ := Colours.FiniteEntropy.out (𝒞 := 𝒞) (Finset.univ.image γ ∪ Finset.univ.image fun x => (γ x)⁻¹) ε ε0
  obtain ⟨R, h⟩ := related k (Fintype.card X * d) (∑ _ : V, |c|) (half_pos pos)
  refine ⟨R, fun {K _ C} o A _ big E f dense maps => ?_⟩
  replace dense (v a B) : rank ((E v a).e B) ≤ |c| * 𝒞.mass B := (dense v a B).trans (mul_le_mul_of_nonneg_right (le_abs_self c) (by simp))
  let e (v B) : (fun a => (E v a).obj) ⟶ fun a => (E v a).obj := fun a => (E v a).e B
  have rules (v) : SetRules (e v) := ⟨funext fun a => (E v a).rules.top, fun _ _ => funext fun a => (E v a).rules.inf .., fun d => funext fun a => (E v a).rules.sup d⟩
  have stage (n : Finset 𝒞 × ℕ) : ∃ (P : Means F A C 1) (φ : _), err P.Φ s t (fun v a => (E v a).obj) f φ ≤ η ∧
      ∀ v, ∀ B ∈ n.1, rank (defect P.Φ (e v B) (φ v) (φ v)) ≤ 2 * (|c| * (1 / (n.2 + 1))) := by
    obtain ⟨ι, _, cell, is⟩ := cells n.1 (1 / (n.2 + 1)) (by positivity)
    have q (v) := ((rules v).pieces is.disjoint).some
    obtain ⟨ds, dt⟩ := degree_blocks (s := s) (t := t) (γ := γ) is (by simp)
    refine (of_cells is (f := f) rules (abs_nonneg c) dense (fun x B => funext (maps x · B)) q (h hard o big ds dt _ _ (fun v => |c| * 𝒞.mass (cell v.2))
      (fun ⟨v, j⟩ a => le_of_eq_of_le ?_ (dense v a _)) ?_)).imp fun P => .imp fun φ => .imp_left fun l => by linarith
    · have := epi_of_epi_fac (congrFun ((q v).ir j) a); have := mono_of_mono_fac (congrFun ((q v).ir j) a)
      exact (rank_eq_len ((q v).r j a) ((q v).i j a) (congrFun ((q v).ri j) a)).symm
    · simp only [Fintype.sum_prod_type]; gcongr
      rw [← Finset.mul_sum, ← Colours.mass_sum (is.disjoint.set_pairwise _)]; exact mul_le_of_le_one_right (abs_nonneg c) (by simp)
  choose P φ l near using stage
  obtain ⟨Q, lim, iso, comm⟩ := Means.exists_limit (.of (atTop ×ˢ atTop)) P
  obtain ⟨M, N, m, dis, iso', comm'⟩ := Q.exists_means
  refine ⟨Q.D, M, N, fun v => m (lim (φ · v)), Q.isOver, dis, ?_, fun v B => ?_⟩
  · simp only [Mean.error, iso', comm']
    exact le_of_tendsto' ((tendsto_finsetSum _ fun v _ => iso ..).add (tendsto_finsetSum _ fun x _ => comm ..)) l
  · rw [← sub_eq_zero, ← rank_eq_zero_iff, comm']
    refine tendsto_nhds_unique (comm ..) (.mono_left (squeeze_zero' (by simp) ((tendsto_fst.eventually (eventually_ge_atTop {B})).mono
      fun n l => near n v B (l (by simp))) ?_) (Ultrafilter.of_le _))
    simpa using ((tendsto_one_div_add_atTop_nhds_zero_nat.comp tendsto_snd).const_mul |c|).const_mul 2

end RamanujanBound
