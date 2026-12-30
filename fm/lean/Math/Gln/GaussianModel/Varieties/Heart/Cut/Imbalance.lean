import Gln.GaussianModel.Varieties.Heart.Cut.TranslatedCut

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace GaussianVarieties.Heart
open CategoryTheory Limits Real RamanujanBound GaussianCohomology Jets GaussianFoundations.Laurent Submodule Marked
open Fintype (card)
open FormsAsCovers.Hall.Angles (RankFn)
variable {X : Variety Qbar} {S : Blocks} [e : Embedded X S] {R M M' N : Type} [OpField R] [Algebra Qbar R] [Fintype N] {n m l k : ℕ} [NeZero n] {s : Scale S.width}
  {θ δ : ℝ} {a c : ℤ} {A E Y : FiniteComplexes X R} {L : Layers X} [AddCommGroup M] [Module R M] [AddCommGroup M'] [Module R M']

section
variable (U V P : Submodule R M) (U' V' P' : Submodule R M') (g : Fin 2 → M →ₗ[R] M')

def cokernel := exc U' (V' ⊔ ⨆ k, U.map (g k))

def kernel := exc (U ⊓ ⨅ k, V'.comap (g k)) V

variable [FinDim R U] [FinDim R V] [FinDim R P] [FinDim R U'] [FinDim R V'] [FinDim R P']

theorem cokernel_rows : cokernel (rows N U) (rows N U') (rows N V') (g · |>.compLeft N) ≤ card N * cokernel U U' V' g := by
  rw [cokernel, cokernel, ← excess_pi₂]
  refine excess_mono₄ le_rfl fun v m => ?_
  choose w mem e using fun i => mem_sup.1 (m i trivial)
  choose u k e using e
  choose y f using fun i => (mem_iSup_finset_iff_exists_sum (s := .univ) (U.map <| g ·) _).1 (by simpa using k i)
  convert add_mem_sup (S := rows N V') (fun i _ => mem i) (Submodule.sum_mem_iSup (p := fun k => (rows N U).map ((g k).compLeft N)) fun k => (map_rows ..).ge fun i _ => (y i k).2)
  ext i; simp only [Pi.add_apply, Finset.sum_apply, f, e]

theorem kernel_rows : kernel (rows N U) (rows N V) (rows N V') (g · |>.compLeft N) = card N * kernel U V V' g := by
  rw [kernel, kernel, ← excess_pi₂]; congr 1; ext; simp [forall_and]

theorem quot_le : exc U' V' - exc P' V' ≤ 2 * (exc U V - exc P V + exc P U) + cokernel U U' V' g + ∑ k, (exc (V.map (g k)) V' + exc (P.map (g k)) P') := by
  have each (k) : exc (U.map (g k)) (V' ⊔ P') ≤ exc U (V ⊔ P) + (exc (V.map (g k)) V' + exc (P.map (g k)) P') := by
    grw [excess_triangle₅ ((V ⊔ P).map (g k)), excess_map_le₄, Submodule.map_sup, exc_sup_le₂, excess_mono₄ (A := V.map _) le_rfl le_sup_left, excess_mono₄ (A := P.map _) le_rfl le_sup_right]
  have y : exc U' (V' ⊔ P') ≤ cokernel U U' V' g + _ := excess_triangle₅ _
  grw [exc_sup_le₂, excess_eq_zero_of_le₂ (A := V') le_sup_left, exc_iSup_le₂, each, Finset.sum_add_distrib, Fin.sum_univ_two] at y
  have p := exc_eq_exc_add_exc_sup (A := U' ⊔ P') (B := V') le_sup_right; have q := exc_eq_exc_add_exc_sup (A := U ⊔ P) (B := V) le_sup_right
  linarith [show exc U' V' ≤ exc (U' ⊔ P') V' from excess_mono₄ le_sup_left le_rfl, exc_sup_le₂ (A := U') (A' := P') (B := V' ⊔ P'), excess_eq_zero_of_le₂ (le_sup_right : P' ≤ V' ⊔ P'),
    show exc U (V ⊔ P) ≤ exc (U ⊔ P) (V ⊔ P) from excess_mono₄ le_sup_left le_rfl, excess_triangle₅ (A := U ⊔ P) (D := V) U, exc_sup_le₂ (A := U) (A' := P) (B := U), excess_eq_zero_of_le₂ (le_refl U)]

theorem sub_le : exc U V - exc U P ≤ 2 * (exc U' V' - exc U' P' + exc V' P') + kernel U V V' g + ∑ k, (exc (U.map (g k)) U' + exc (P.map (g k)) P') := by
  have each (k) : exc (U ⊓ P) (V'.comap (g k)) ≤ exc (U.map (g k)) U' + exc (P.map (g k)) P' + exc (U' ⊓ P') V' := excess_map_eq_excess_comap.ge.trans <| (excess_triangle₅ _).trans <|
    add_le_add_left (excess_inf_le₃.trans (add_le_add (excess_mono₄ (map_mono inf_le_left) le_rfl) (excess_mono₄ (map_mono inf_le_right) le_rfl))) _
  have x : exc (U ⊓ P) V ≤ _ + kernel U V V' g := excess_triangle₅ _
  grw [excess_anti_of_mem (B := V'.comap (g 0) ⊓ V'.comap (g 1)) (B' := U ⊓ _) (by simp +contextual), excess_inf_le₃, each, each] at x
  rw [Fin.sum_univ_two]
  linarith [excess_triangle₅ (A := U) (D := V) (U ⊓ P), show exc U (U ⊓ P) = exc U P by rw [exc, inf_left_idem]; rfl, excess_triangle₅ (A := U' ⊓ V') (D := P') V',
    excess_eq_zero_of_le₂ (inf_le_right : U' ⊓ V' ≤ V'), excess_inf₃.symm.trans ((congrArg (exc U') (inf_comm P' V')).trans excess_inf₃)]

end

def Rig.rank (G : Rig R s θ l) (z : Place X R n) (L : Layers X) (k : ℕ) (a : ℤ) : RankFn (FiniteComplexes X R) := (G.view z L k).rank a

structure Sees {j} (σ : Spread R L k j) (G : Rig R s θ l) (z : Place X R n) (a : ℤ) (δ : ℝ) (f : E ⟶ sheaf R Unit (c • (polar X n).deg))
    (A : Submodule R (L.N → Unit → G.K.cx.V 1 × z.μ → Forms X R)) : Prop where
  fin : FinDim R A
  near : ∃ B, (G.view z L k).Yields a f B ∧ Close δ (A.map (σ.all Unit _)) B

theorem Sees.exc {j} {σ : Spread R L k j} {G : Rig R s θ l} {z : Place X R n} {f : E ⟶ sheaf R Unit (c • (polar X n).deg)} {g : A ⟶ _} {U V} {u : _ ⟶ Y}
    (p : Sees σ G z a δ f U) (q : Sees (c := c) σ G z a δ g V) (t : IsTri g u) : |Marked.exc U V - (G.rank z L k a).r (f ≫ u)| ≤ 2 * δ := by
  obtain ⟨_, U', y, p⟩ := p
  obtain ⟨_, V', y', q⟩ := q
  have := y.finite; have := y'.finite
  rw [Rig.rank, y.exc y' (RankFn.isExact _ t), ← excess_map_of_injective₂ (σ.all_inj _)]
  exact abs_sub_le_iff.2 ⟨sub_le_iff_le_add'.2 (p.excess_le_of_close₂ q), sub_le_iff_le_add'.2 (p.symm.excess_le_of_close₂ q.symm)⟩

theorem ThreeBundles.exists_cuts (P : ThreeBundles R m s l) (Z : Setup X R n m s) {O : FiniteComplexes X R} (f : E ⟶ O) (u : O ⟶ Y) (low : Z.σ.below π Y ∧ Z.σ.below (3 * π) O) :
    ∃ (C : Core Z.σ (f ≫ u)) (A B D : Bool → _) (p : ∀ i, A i ⟶ E) (q : ∀ i, B i ⟶ O) (v : ∀ i, Y ⟶ D i), (∀ i, IsTri (q i) (u ≫ v i)) ∧
      (∀ i, Z.σ.below (3 * π) (A i) ∧ Z.σ.below (3 * π) (B i) ∧ Z.σ.mass (A i) ≤ 3 * Z.σ.mass E ∧ Z.σ.mass (B i) ≤ 3 * Z.σ.mass Y + Z.σ.mass O) ∧
      ∀ (z : Place X R n) (L : Layers X) (k a), (∀ i, k + L.ht i ≤ n) → 0 ≤ a ∧ a + l ≤ (s.v : ℤ) →
        letI x := P.src.rank z L k a
        letI y := P.tgt.rank z L k a
        letI quot i := y.r (f ≫ u) - y.r ((p i ≫ f) ≫ u) - 2 * (x.r (f ≫ u) - x.r ((p i ≫ f) ≫ u))
        letI sub i := x.r (f ≫ u) - x.r (f ≫ u ≫ v i) - 2 * (y.r (f ≫ u) - y.r (f ≫ u ≫ v i))
        ∑ i : Fin (l + 1), C.error (P.mid.rank z L k (a + i.1)) ≤
          ∑ i : Fin (l + 1), (P.mid.rank z L k (a + i.1)).r (f ≫ u) - y.r (f ≫ u) - x.r (f ≫ u) + quot false + sub false + (quot true + sub true) / 10 := by
  have := pi_gt_three
  obtain ⟨C, A, D, p, v, below, mass, h⟩ := exists_core (σ := Z.σ) (τ := s.lines R) (f ≫ u)
  choose B q t using fun i => IsTri.cocone (u ≫ v i)
  refine ⟨C, A, B, D, p, q, v, t, fun i => ⟨(below i).1.mono, (t i).isExt.below₁ low.2 ((below i).2 low.1), (mass i).1, ?_⟩, fun z L k a near _ => ?_⟩
  · grw [Z.σ.isNorm.le_add (t i).isExt.inv, Z.σ.mass_shift, (mass i).2]
  obtain ⟨F, w⟩ : ∃ F : _ → _ → _, ∀ θ a, ((s.lines R).rankFn θ).comap (z.lines L k a) = F θ a := ⟨_, fun _ _ => rfl⟩
  replace h (i : Fin (l + 1)) := h (z.lines L k (a + i.1)) (Z.turns z near (abs_le.2 (by omega)))
  have eq {θ l} (G : Rig R s θ l) (a) {A B} (f : A ⟶ B) : (G.rank z L k a).r f = ∑ i : Fin (l + 1), 2 * (F θ (a + i.1)).r f := by simp only [← w]; exact G.rank_eq ..
  simp only [w] at h
  simp only [← RankFn.r_id, Category.assoc] at h
  simp only [Core.error, ← RankFn.r_id, eq, Fin.sum_univ_succ (n := 0), Fin.sum_univ_zero, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib, Finset.mul_sum, Finset.sum_div,
    Category.assoc]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [show a + i.1 + (0 : Fin 1).1 = a + i.1 by simp]; linarith [h i]

theorem kosHom_rows {σ : Type} [Fintype σ] [LinearOrder σ] (x : σ → Module.End R M) (U V : ℤ → Submodule R M) [∀ a, FinDim R (U a)] :
    kosHom (x · |>.compLeft N) (rows N <| U ·) (rows N <| V ·) a = card N * kosHom x U V a := by
  have flip (A : Submodule R M) : rows (Finset σ) (rows N A) = (rows N (rows _ A)).map (flipRows R M N _).toLinearMap := by ext; simpa using forall_comm
  have rank (a) : kosRank (x · |>.compLeft N) (rows N <| U ·) (rows N <| V ·) a = card N * kosRank x U V a := by
    rw [kosRank, kosRank, ← excess_pi₂, flip, flip, ← excess_map_of_injective₂ (f := (flipRows R M N _).toLinearMap) (flipRows ..).injective, ← rows, ← map_rows, ← map_comp, ← map_comp]
    congr 2; exact LinearMap.ext fun _ => funext₂ (by simp [kos_apply])
  simp only [kosHom, rank, excess_pi₂]; ring

section
variable {j : S.ι → ℕ} (σ : Spread R L k j) (G : Rig R s θ l) (z : Place X R n) (a c δ)

def Faithful (t : Finset S.Spot) (b : ℕ) : Prop := ∀ T : Marked.Formula S.Spot R Unit, Bounded T t b →
  Close δ ((rows L.N ((G.marked z (a + c)).val T)).map (σ.all _ _)) (((z.kernel G.K).markedOn L (S.units n) ((a + c) • (polar X n).deg + k • e.step)).val T)

variable {σ G z a c δ} {t : Finset S.Spot} {b : ℕ} {f : E ⟶ sheaf R Unit (c • (polar X n).deg)}

theorem Faithful.sees (h : Faithful δ a c σ G z t b) {T} (k : Bounded T t b) (d : Defines s f T) (le : 2 * S.width + 5 ≤ a := by omega) :
    Sees σ G z a δ f (rows L.N ((G.marked z (a + c)).val T)) := ⟨inferInstance, _, d G z _ _ a le, h T k⟩

theorem Faithful.cut (h : Faithful δ a c σ G z t (b + 1)) {B} (y : (G.view z L k).Yields a f B) :
    Sees σ G z a δ f (rows L.N (rows Unit (G.marked z (a + c)).top) ⊓ B.comap (σ.all _ _)) := by
  have := y.finite
  have le := (h (whole Set.finite_empty) ⟨⟨Set.finite_empty, nofun⟩, by simp [whole]⟩).2
  simp only [val_whole, sol, Set.mem_empty_iff_false, not_false_eq_true, iInf_neg, iInf_top, inf_top_eq] at le
  refine ⟨inferInstance, B, y, ?_⟩
  rw [← map_inf_eq_map_inf_comap]
  refine ⟨(excess_eq_zero_of_le₂ inf_le_right).trans_le (excess_nonneg₅.trans le), excess_inf_le₃.trans ?_⟩
  rw [excess_eq_zero_of_le₂ le_rfl, add_zero]
  exact (excess_mono₄ (y.le.trans (by rw [View.degree, add_right_comm, ← add_smul]; rfl)) le_rfl).trans le

end

section
variable {j : S.ι → ℕ} {σ : Spread R L k j} {θ' : ℝ} {G : Rig R s θ l} {G' : Rig R s θ' l} {z : Place X R n} {E' D : FiniteComplexes X R} {f : E ⟶ sheaf R Unit (c • (polar X n).deg)}
  {f' : E' ⟶ sheaf R Unit (c • (polar X n).deg)} {u : sheaf R Unit (c • (polar X n).deg) ⟶ Y} (t : IsTri f' u)
  {U V P : Submodule R (L.N → Unit → G.K.cx.V 1 × z.μ → Forms X R)} {U' V' P' : Submodule R (L.N → Unit → G'.K.cx.V 1 × z.μ → Forms X R)}
  (hU : Sees σ G z a δ f U) (hV : Sees σ G z a δ f' V) (hU' : Sees σ G' z a δ f U') (hV' : Sees σ G' z a δ f' V')
include t hU hV hU' hV'

theorem Sees.quot_le {p : A ⟶ E} (hP : Sees σ G z a δ (p ≫ f) P) (hP' : Sees σ G' z a δ (p ≫ f) P') (g) {η} (h : ∀ i, Marked.exc (V.map (g i)) V' + Marked.exc (P.map (g i)) P' ≤ η) :
    (G'.rank z L k a).r (f ≫ u) - (G'.rank z L k a).r ((p ≫ f) ≫ u) - 2 * ((G.rank z L k a).r (f ≫ u) - (G.rank z L k a).r ((p ≫ f) ≫ u)) ≤ cokernel U U' V' g + 2 * η + 16 * δ := by
  have := hU.1; have := hV.1; have := hP.1; have := hU'.1; have := hV'.1; have := hP'.1
  obtain ⟨_, v, t'⟩ := IsTri.cone f
  have z := hP.exc hU t'
  rw [Category.assoc, t'.zero, comp_zero, RankFn.zero] at z
  linarith [Fin.sum_univ_two (M := ℝ) _ ▸ Heart.quot_le U V P U' V' P' g, h 0, h 1, abs_le.1 z, abs_le.1 (hU.exc hV t), abs_le.1 (hP.exc hV t), abs_le.1 (hU'.exc hV' t), abs_le.1 (hP'.exc hV' t)]

theorem Sees.sub_le {q : A ⟶ _} {v : Y ⟶ D} (t' : IsTri q (u ≫ v)) (hP : Sees σ G z a δ q P) (hP' : Sees σ G' z a δ q P') (g) {η}
    (h : ∀ i, Marked.exc (U.map (g i)) U' + Marked.exc (P.map (g i)) P' ≤ η) :
    (G.rank z L k a).r (f ≫ u) - (G.rank z L k a).r (f ≫ u ≫ v) - 2 * ((G'.rank z L k a).r (f ≫ u) - (G'.rank z L k a).r (f ≫ u ≫ v)) ≤ kernel U V V' g + 2 * η + 16 * δ := by
  have := hU.1; have := hV.1; have := hP.1; have := hU'.1; have := hV'.1; have := hP'.1
  have z := hV'.exc hP' t'
  rw [t.zero_assoc, zero_comp, RankFn.zero] at z
  linarith [Fin.sum_univ_two (M := ℝ) _ ▸ Heart.sub_le U V P U' V' P' g, h 0, h 1, abs_le.1 z, abs_le.1 (hU.exc hV t), abs_le.1 (hU.exc hP t'), abs_le.1 (hU'.exc hV' t), abs_le.1 (hU'.exc hP' t')]

end

end GaussianVarieties.Heart
