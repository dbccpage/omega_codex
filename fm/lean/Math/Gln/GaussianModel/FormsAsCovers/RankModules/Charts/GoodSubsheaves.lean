import Gln.GaussianModel.FormsAsCovers.RankModules.Charts.Defs
import Gln.GaussianModel.FormsAsCovers.RankModules.Charts.DefinableApproximation
import Gln.GaussianModel.FormsAsCovers.RankModules.Heart.InvariantPairs
import Gln.GaussianModel.FormsAsCovers.RankModules.Heart.OuterRows

noncomputable section
namespace FormsAsCovers.Labels
open CategoryTheory Limits RamanujanBound GaussianFoundations GaussianFoundations.Laurent FormsAsCovers.Tuples FormsAsCovers.Hall.Angles Filter Topology Chart
open FormsAsCovers.Tuples.Stable (exc_img_eq_exc_pre exc_img_img_le)

variable {D : Type*} [Category D] [Preadditive D] [HasZeroObject D] [HasShift D ℤ] [∀ n : ℤ, (shiftFunctor D n).Additive] [Pretriangulated D]
  [IsTriangulated D] {σ : Stability D} {J : Type} [Fintype J] {β l c : ℝ} {size : ℝ → ℕ} {L : Lin} [Ranked L]
  {W : Twists σ J β size} {A B M : D} {a b : J} {I : Type} {𝒱 : Filter I}

theorem mass_biproduct_le (X : J → D) : σ.mass (⨁ X) ≤ ∑ a, σ.mass (X a) := by
  have h := MeasureTheory.integral_mono (σ.integrable_rk (⨁ X)) (MeasureTheory.integrable_finsetSum .univ fun a _ => σ.integrable_rk (X a))
    fun θ => by simpa using (σ.rankFn θ).dim_biproduct_le X
  rw [MeasureTheory.integral_finsetSum _ fun a _ => σ.integrable_rk (X a)] at h
  simpa [σ.integral_rk, ← Finset.mul_sum] using h

namespace Twists
set_option linter.unusedSectionVars false

theorem rows_comp (f : A ⟶ B) (g : B ⟶ M) : W.rows (f ≫ g) = W.rows f ≫ W.rows g := biproduct.hom_ext _ _ (by simp [rows])

theorem rows_act (f : A ⟶ M) (s : W.T a ⟶ W.T b) : W.rows f ≫ W.act M s = W.act A s ≫ W.rows f := by simp [rows, act]

theorem pi_map_comm {X Y : J → D} (f : ∀ a, X a ⟶ Y a) :
    Limits.Pi.map f ≫ (biproduct.isoProduct Y).inv = (biproduct.isoProduct X).inv ≫ biproduct.map f := biproduct.hom_ext _ _ (by simp)

theorem isTri_rows {f : A ⟶ M} {g : M ⟶ B} (t : IsTri f g) : IsTri (W.rows f) (W.rows g) := by
  choose h m using fun a => t.map (W.T a)
  refine (isTri_of_mem (Pretriangulated.productTriangle_distinguished _ m)).of_iso (biproduct.isoProduct fun a => (W.T a).obj A).symm
    (biproduct.isoProduct fun a => (W.T a).obj M).symm (biproduct.isoProduct fun a => (W.T a).obj B).symm 
    (pi_map_comm fun a => (W.T a).map f) (pi_map_comm fun a => (W.T a).map g)

theorem mass_total_le (M : D) : σ.mass (W.total M) ≤ ∑ a, σ.mass ((W.T a).obj M) := mass_biproduct_le _

theorem bdd_total (reg : W.Regular M) (C : I → W.Good M) : Bdd σ fun i => W.total (C i).obj := by
  have p := W.small.1
  refine ⟨∑ _ : J, (3 * Shear.rank σ M + Shear.rank σ ((W.T W.last).obj M)) / β ^ 3 / β, fun i =>
    (mass_total_le _).trans (Finset.sum_le_sum fun a _ => (le_div_iff₀' p).2 ((W.mass_twist ..).trans ((le_div_iff₀' (by positivity)).2 ?_)))⟩
  exact le_trans (by gcongr; simp) ((C i).mass_le reg)

theorem r_comp_ι {X : J → D} (F : RankFn D) (f : A ⟶ X a) : F.r (f ≫ biproduct.ι X a) = F.r f :=
  (F.left ..).antisymm (by simpa using F.left (f ≫ biproduct.ι X a) (biproduct.π X a))

theorem r_π_comp {X : J → D} (F : RankFn D) (f : X a ⟶ A) : F.r (biproduct.π X a ≫ f) = F.r f :=
  (F.right ..).antisymm (by simpa using F.right (biproduct.ι X a) (biproduct.π X a ≫ f))

theorem rank_first (M : D) : Shear.rank σ ((W.T W.first).obj M) = Shear.rank σ M := (Shear.rank_additive σ).iso (W.unit.app M)

theorem rank_le_total (reg : W.Regular M) : Shear.rank σ M ≤ σ.rk 0 (W.total M) := by
  rw [← rank_first (W := W), ← dim_of_heart (reg.twist _), ← dim_rankFn]
  exact (r_comp_ι (X := fun a => (W.T a).obj M) _ (𝟙 _)).ge.trans (RankFn.le_tgt ..)

variable {S S' : Subring (End (W.total M))} {G G' : Set (W.Good M)}

theorem Made.mono {f : A ⟶ W.total M} (h : W.Made S G f) (s : S ≤ S') (g : G ⊆ G') : W.Made S' G' f := by
  induction h with
  | id => exact .id
  | given m => exact .given (g m)
  | comp _ m x => exact x.comp (s m)
  | sum _ _ x y => exact x.sum y
  | pull _ _ m t k x y => exact x.pull y (s m) t k
  | closure _ l h x => exact x.closure l h

theorem rows_id : W.rows (𝟙 M) = 𝟙 _ := biproduct.hom_ext _ _ (by simp [rows])

theorem whole_made (reg : W.Regular M) : .whole reg ∈ W.made S G := show W.Made S G (W.rows (𝟙 M)) from rows_id (W := W) ▸ .id

theorem zero_made (reg : W.Regular M) : .zero reg ∈ W.made S G :=
  (Made.id.comp (u := 0) S.zero_mem).closure (sub_one_lt _) (by simp [Good.zero_le])

variable (W S G) in
def formulas : Formulas (W.total M) := ⟨W.Made S G, S, .id, .comp, .sum, .pull⟩

variable {𝔽 : Formulas (W.total M)}

variable (𝔽) in
def IsClosure (C : W.Good M) : Prop := ∃ (A : D) (f : A ⟶ _), 𝔽.Mem f ∧ ∃ θ < Real.pi / 2,
  ∀ C' : W.Good M, C ≤ C' ↔ σ.loι θ A ≫ f ≫ biproduct.π _ W.first ≫ (W.T W.first).map C'.p = 0

theorem IsClosure.made {C : W.Good M} : IsClosure (W.formulas S G) C → C ∈ W.made S G := fun ⟨_, _, m, _, l, h⟩ => Made.closure m l h

theorem exists_made_round (first : End.of (W.act M (𝟙 (W.T W.first))) ∈ 𝔽.ring) (sec : ∀ s ∈ W.sec W.first W.last, End.of (W.act M s) ∈ 𝔽.ring)
    {f : A ⟶ W.total M} {h : _ ⟶ B} (m : 𝔽.Mem f) (t : IsTri f h) {C : W.Good M} (n : 𝔽.Mem (W.rows C.ι)) {ε : ℝ} (pos : 0 < ε) :
    ∃ x ∈ W.sec W.first W.last, ∃ B, IsClosure 𝔽 B ∧ B ≤ C ∧
      (σ.rankFn 0).r (f ≫ W.act M (𝟙 (W.T W.first)) ≫ W.rows B.p) ≤
        (σ.rankFn 0).r (f ≫ W.act M (𝟙 (W.T W.first)) ≫ W.rows C.p) + ((σ.rankFn 0).r (f ≫ W.act M x ≫ h) + ε) ∧
      (σ.rankFn 0).r (W.rows B.ι ≫ W.act M (𝟙 (W.T W.last)) ≫ h) ≤ (σ.rankFn 0).r (f ≫ W.act M x ≫ h) + ε := by
  let φ (s : W.sec W.first W.last) := (σ.rankFn 0).r (f ≫ W.act M s.1 ≫ h)
  obtain ⟨x, best⟩ := exists_lt_of_lt_ciSup (sub_lt_self (⨆ s, φ s) pos)
  obtain ⟨K, k, o⟩ := IsTri.cocone (f ≫ W.act M (𝟙 (W.T W.first)) ≫ W.rows C.p)
  obtain ⟨B, ⟨y, s, P, p, o', θ, lt, le⟩, u, v⟩ := W.exists_built_round (k ≫ f ≫ biproduct.π _ W.first)
    (biproduct.ι (fun a => (W.T a).obj M) W.last ≫ h) (ρ := ⨆ s, φ s)
    (fun s m => le_ciSup_of_le (f := φ) ⟨_, Set.forall_mem_range.2 fun _ => (σ.rankFn 0).le_src _⟩ ⟨s, m⟩
      (by simpa [φ, act] using (σ.rankFn 0).right k _)) (lt_add_of_sub_right_lt best)
  refine ⟨x, x.2, B, ?_, (le C).2 ?_, ?_, ?_⟩
  · exact ⟨_, _, 𝔽.pull (p := p) (𝔽.pull m n first (isTri_rows C.tri) o) m (sec y s) t (by simpa [act] using o'), θ, lt, by simpa using le⟩
  · have : k ≫ f ≫ biproduct.π _ W.first ≫ (W.T W.first).map C.p = 0 := by simpa [act, rows] using o.zero =≫ biproduct.π _ W.first
    simp [this]
  · refine (r_le_left _ o _).trans ((add_comm ..).trans_le (add_le_add le_rfl (le_trans (le_of_eq ?_) u)))
    exact Eq.trans (by simp [act, rows]) (r_comp_ι (X := fun a => (W.T a).obj B.quot) ..)
  · simp only [rows, act, Category.assoc, biproduct.map_π_assoc]
    exact (RankFn.right ..).trans (by simpa [φ, act] using v)

variable {Φ : LimChart (W.total M) L σ 𝒱} {Y : L.Sub Unit}

variable (Φ) in
def space (C : I → W.Good M) : L.Sub Unit := Φ.sub fun i => W.rows (C i).ι

variable (Φ) in
abbrev oper (s : I → (W.T a ⟶ W.T b)) : Op L := Φ.op fun i => W.act M (s i)

theorem space_mono : Monotone (space Φ) := fun _ _ h => Φ.sub_le fun i => (h i).elim fun f e => ⟨W.rows f, by rw [← rows_comp, e]⟩

theorem space_mem (reg : W.Regular M) {C : I → W.Good M} (m : ∀ i, 𝔽.Mem (W.rows (C i).ι)) : space Φ C ∈ images Φ 𝔽 :=
  ⟨_, fun i => W.rows (C i).ι, bdd_total reg C, m, rfl⟩

theorem keeps_space (s : I → (W.T a ⟶ W.T b)) (C) : Keeps (oper Φ s) (space Φ C) :=
  (Φ.img_sub ..).trans_le (Φ.sub_le fun _ => ⟨_, (rows_act ..).symm⟩)

theorem sub_rows_zero (φ : Chart (W.total M) L) (reg : W.Regular M) : φ.sub (W.rows (Good.zero reg).ι) = ⊥ := by
  have z (A : D) : W.rows (0 : A ⟶ M) = 0 := biproduct.hom_ext _ _ (by simp [rows])
  exact (congrArg φ.sub (z _)).trans φ.sub_zero

theorem sub_rows_whole (φ : Chart (W.total M) L) (reg : W.Regular M) : φ.sub (W.rows (Good.whole reg).ι) = ⊤ :=
  (congrArg φ.sub rows_id).trans φ.sub_id

theorem oper_mul {c : J} (s : I → (W.T a ⟶ W.T b)) (t : I → (W.T b ⟶ W.T c)) : oper Φ t * oper Φ s = oper Φ fun i => s i ≫ t i := by
  rw [oper, oper, Φ.op_mul]; exact congrArg Φ.op (funext (by simp [act]))

variable [𝒱.NeBot] (Φ) (reg : W.Regular M)
include reg

theorem tendsto_row (a : J) (C : I → W.Good M) : Tendsto (fun i => Shear.rank σ ((W.T a).obj (C i).obj) / σ.rk 0 (W.total M)) 𝒱
    (𝓝 (rk (img (oper Φ fun _ => 𝟙 (W.T a)) (space Φ C)))) := by
  rw [space, Φ.img_sub]
  refine (Φ.tendsto (bdd_total reg C) _).congr fun i => ?_
  rw [← dim_of_heart (((C i).regular reg).twist a), ← rank_of_above ((C i).tri.map (W.T a)) (((C i).regular_quot reg).twist a).1]
  simp only [rows, act, biproduct.map_π_assoc, NatTrans.id_app, Category.id_comp]
  rw [r_π_comp (X := fun a => (W.T a).obj (C i).obj), r_comp_ι (X := fun a => (W.T a).obj M)]

theorem tendsto_excess₂ {B : I → D} (b : Bdd σ B) (f : ∀ i, B i ⟶ W.total M) (C : I → W.Good M) :
    Tendsto (fun i => (σ.rankFn 0).r (f i ≫ W.rows (C i).p) / σ.rk 0 (W.total M)) 𝒱 (𝓝 (exc (Φ.sub f) (space Φ C))) :=
  (lim_pullback Φ b (bdd_total reg C) f fun i => isTri_rows (C i).tri).2

theorem round_image (first : End.of (W.act M (𝟙 (W.T W.first))) ∈ 𝔽.ring) (sec : ∀ s ∈ W.sec W.first W.last, End.of (W.act M s) ∈ 𝔽.ring)
    (y : Y ∈ images Φ 𝔽) {C : I → W.Good M} (n : ∀ i, 𝔽.Mem (W.rows (C i).ι)) {ε : ℝ} (pos : 0 < ε) :
    ∃ x : I → (W.T W.first ⟶ W.T W.last), (∀ i, x i ∈ W.sec _ _) ∧ ∃ B ≤ C, (∀ i, IsClosure 𝔽 (B i)) ∧
      exc (img (oper Φ fun _ => 𝟙 (W.T W.first)) Y) (space Φ B) ≤
        exc (img (oper Φ fun _ => 𝟙 (W.T W.first)) Y) (space Φ C) + (exc (img (oper Φ x) Y) Y + ε) ∧
      exc (img (oper Φ fun _ => 𝟙 (W.T W.last)) (space Φ B)) Y ≤ exc (img (oper Φ x) Y) Y + ε := by
  obtain ⟨A, f, b, m, rfl⟩ := y
  obtain ⟨e, p, lt⟩ := exists_pos_mul_lt pos (σ.rk 0 (W.total M))⁻¹
  rw [inv_mul_eq_div] at lt
  choose Q h t using fun i => IsTri.cone (f i)
  choose x s B made le u v using fun i => exists_made_round first sec (m i) (t i) (n i) p
  have X := (lim_pullback Φ b b (fun i => f i ≫ W.act M (x i)) t).2.add_const (e / σ.rk 0 (W.total M))
  refine ⟨x, s, B, le, made, ?_, ?_⟩ <;> grw [← lt]
  · rw [Φ.img_sub, Φ.img_sub]
    refine le_of_tendsto_of_tendsto' (tendsto_excess₂ Φ reg b _ B) ((tendsto_excess₂ Φ reg b _ C).add X) fun i => ?_
    simp only [← add_div, Category.assoc]; exact div_le_div_of_nonneg_right (u i) (by simp)
  · rw [space, Φ.img_sub, Φ.img_sub]
    refine le_of_tendsto_of_tendsto' (lim_pullback Φ (bdd_total reg B) b _ t).2 X fun i => ?_
    simp only [← add_div, Category.assoc]; exact div_le_div_of_nonneg_right (v i) (by simp)

theorem round_closure (first : End.of (W.act M (𝟙 (W.T W.first))) ∈ 𝔽.ring) (sec : ∀ s ∈ W.sec W.first W.last, End.of (W.act M s) ∈ 𝔽.ring)
    {X} (m : X ∈ closure (images Φ 𝔽)) {ρ ρ' : ℝ} (h : ∀ x, (∀ i, x i ∈ W.sec W.first W.last) → exc (img (oper Φ x) X) X ≤ ρ) (lt : ρ < ρ')
    {C : I → W.Good M} (n : ∀ i, 𝔽.Mem (W.rows (C i).ι)) : ∃ B, (∀ i, IsClosure 𝔽 (B i)) ∧ B ≤ C ∧
      exc (img (oper Φ fun _ => 𝟙 (W.T W.first)) X) (img (oper Φ fun _ => 𝟙 (W.T W.first)) (space Φ B)) ≤
        exc (img (oper Φ fun _ => 𝟙 (W.T W.first)) X) (img (oper Φ fun _ => 𝟙 (W.T W.first)) (space Φ C)) + ρ' ∧
      exc (img (oper Φ fun _ => 𝟙 (W.T W.last)) (space Φ B)) (img (oper Φ fun _ => 𝟙 (W.T W.last)) X) ≤ ρ' := by
  have p : 0 < (ρ' - ρ) / 5 := by linarith
  obtain ⟨Y, y, d⟩ := Metric.mem_closure_iff.1 m _ p
  obtain ⟨x, s, B, le, made, u, v⟩ := round_image Φ reg first sec y n p
  have h := h x s
  rw [dist_eq_excess_add_excess] at d
  have idem a (Y Z) := exc_img_img_le (oper Φ fun _ => 𝟙 (W.T a)) (img (oper Φ fun _ => 𝟙 (W.T a)) Y) Z
  simp only [← img_mul, oper_mul, Category.comp_id] at idem
  have a := excess_triangle₄ (img (oper Φ x) Y) (img (oper Φ x) X) Y
  grw [exc_img_img_le, excess_triangle₄ (img _ X) X Y, h] at a
  refine ⟨B, made, le, ?_, ?_⟩
  · have b := excess_mono₃ (le_refl (img (oper Φ fun _ => 𝟙 (W.T W.first)) Y)) (keeps_space (Φ := Φ) (fun _ => 𝟙 (W.T W.first)) C)
    have c := idem W.first Y (space Φ B)
    generalize (oper Φ fun _ => 𝟙 (W.T W.first)) = P at *
    linarith [excess_triangle₄ (img P X) (img P Y) (img P (space Φ B)), excess_triangle₄ (img P Y) (img P X) (img P (space Φ C)),
      exc_img_img_le P X Y, exc_img_img_le P Y X]
  · grw [idem, excess_triangle₄ _ Y X, v]; linarith [exc_nonneg X Y]

def growth (l : ℝ) (Y : L.Sub Unit) : ℝ :=
  rk (img (oper Φ fun _ => 𝟙 (W.T W.last)) Y) - l * rk (img (oper Φ fun _ => 𝟙 (W.T W.first)) Y)

theorem tendsto_growth (l : ℝ) (C : I → W.Good M) :
    Tendsto (fun i => W.tilt l (C i).obj / σ.rk 0 (W.total M)) 𝒱 (𝓝 (growth Φ l (space Φ C))) :=
  ((tendsto_row Φ reg W.last C).sub ((tendsto_row Φ reg W.first C).const_mul l)).congr fun i => by rw [tilt, rank_first]; ring

theorem growth_const (l : ℝ) (C : W.Good M) : growth Φ l (space Φ fun _ => C) = W.tilt l C.obj / σ.rk 0 (W.total M) :=
  tendsto_nhds_unique (tendsto_growth Φ reg l _) tendsto_const_nhds

theorem gen_space : ∃ s : ∀ a, Fin (size (margin β)) → (W.T W.first ⟶ W.T a), (∀ a n, s a n ∈ W.sec _ _) ∧
    ∀ l ≤ 4, ∀ c, (∀ C : W.Good M, c ≤ W.tilt l C.obj / σ.rk 0 (W.total M)) → ∀ C, ∀ {𝔽}, ∀ Y ∈ images Φ 𝔽,
      exc (space Φ C) Y ≤ ∑ a, (∑ n, exc (img (oper Φ fun _ => s a n) (space Φ C)) Y + (growth Φ l (space Φ C) - c) / margin β) := by
  choose s m H using W.exists_gen
  refine ⟨s, m, fun l hl c low C _ _ ⟨A, f, b, _, e⟩ => ?_⟩
  subst e
  choose Q h t using fun i => IsTri.cone (f i)
  have X g := (lim_pullback Φ (bdd_total reg C) b g t).2
  have G := ((tendsto_growth Φ reg l C).sub_const c).div_const (margin β)
  simp only [space, Φ.img_sub] at G ⊢
  refine le_of_tendsto_of_tendsto' (X _) (tendsto_finsetSum _ fun a _ => (tendsto_finsetSum _ fun n _ => X _).add G) fun i => ?_
  have split := (σ.rankFn 0).sum_le .univ fun a => (biproduct.π _ a ≫ biproduct.ι _ a) ≫ W.rows (C i).ι ≫ h i
  rw [← Preadditive.sum_comp, biproduct.total, Category.id_comp] at split
  refine (div_le_div_of_nonneg_right split (by simp)).trans ((Finset.sum_div ..).trans_le (Finset.sum_le_sum fun a _ => ?_))
  obtain ⟨C', k⟩ := H a (C i)
  have p := W.margin_mem.1; have d := σ.rk_nonneg 0 (W.total M)
  have k := (le_div_iff₀' p).2 (k l hl (biproduct.ι (fun a => (W.T a).obj (C i).obj) a ≫ W.rows (C i).ι ≫ h i))
  grw [low C', Category.assoc, RankFn.right, sub_le_iff_le_add'.1 k, add_div, Finset.sum_div]
  refine add_le_add (Finset.sum_le_sum fun n _ => div_le_div_of_nonneg_right ?_ d) (le_of_eq (by ring))
  rw [rows_act]; simp only [act, Category.assoc]; exact (r_π_comp (X := fun a => (W.T a).obj (C i).obj) ..).ge

theorem cogen_space : ∃ s : ∀ a, Fin (size (margin β)) → (W.T a ⟶ W.T W.last), (∀ a n, s a n ∈ W.sec _ _) ∧
    ∀ l ≥ 1 / 4, ∀ c, (∀ C : W.Good M, c ≤ W.tilt l C.obj / σ.rk 0 (W.total M)) → ∀ C, ∀ {𝔽}, ∀ Y ∈ images Φ 𝔽,
      exc Y (space Φ C) ≤ ∑ a, (∑ n, exc (img (oper Φ fun _ => s a n) Y) (space Φ C) + (growth Φ l (space Φ C) - c) / margin β) := by
  choose s m H using W.exists_cogen
  refine ⟨s, m, fun l hl c low C _ _ ⟨A, f, b, _, e⟩ => ?_⟩
  subst e
  have X g := tendsto_excess₂ Φ reg b g C
  have G := ((tendsto_growth Φ reg l C).sub_const c).div_const (margin β)
  simp only [Φ.img_sub]
  refine le_of_tendsto_of_tendsto' (X _) (tendsto_finsetSum _ fun a _ => (tendsto_finsetSum _ fun n _ => X _).add G) fun i => ?_
  have split := (σ.rankFn 0).sum_le .univ fun a => (f i ≫ W.rows (C i).p) ≫ biproduct.π _ a ≫ biproduct.ι (fun a => (W.T a).obj (C i).quot) a
  rw [← Preadditive.comp_sum, biproduct.total, Category.comp_id] at split
  refine (div_le_div_of_nonneg_right split (by simp)).trans ((Finset.sum_div ..).trans_le (Finset.sum_le_sum fun a _ => ?_))
  obtain ⟨C', k⟩ := H a (C i)
  have p := W.margin_mem.1; have d := σ.rk_nonneg 0 (W.total M)
  have k := (le_div_iff₀' p).2 (k l hl ((f i ≫ W.rows (C i).p) ≫ biproduct.π _ a))
  grw [low C', ← Category.assoc, RankFn.left, sub_le_iff_le_add'.1 k, add_div, Finset.sum_div]
  refine add_le_add (Finset.sum_le_sum fun n _ => div_le_div_of_nonneg_right ?_ d) (le_of_eq (by ring))
  refine (r_comp_ι (X := fun a => (W.T a).obj (C i).quot) ..).ge.trans_eq ?_
  simp only [Category.assoc, ← rows_act]; rfl

end Twists
end FormsAsCovers.Labels
