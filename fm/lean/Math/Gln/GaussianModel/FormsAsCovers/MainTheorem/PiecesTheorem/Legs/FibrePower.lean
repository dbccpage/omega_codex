import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.Legs.Defs
import Gln.GaussianModel.FormsAsCovers.Cover.ClassField.Main
import Gln.GaussianModel.FormsAsCovers.FibrePowers.Canonical.Shtukas
import Gln.GaussianModel.FormsAsCovers.ShtukaSquare.Density.Square
import Gln.GaussianModel.RankTwo.HybridCorrelationCriterion.ProductOfSurfaces.FlatSystems.Flat

set_option backward.isDefEq.respectTransparency false

namespace FormsAsCovers.Summit.LegFunctions
open GaussianFoundations GaussianFoundations.Galois Maass Grand Grand.Far Grand.𝔸 Filter Topology Powers Powers.Points Powers.Shtuka Powers.Joint Powers.Canonical Cover.ClassField
open Blur.Dense (legFunctions SameFibre)
open FormsAsCovers.Graph (base)
open RamanujanBound.Cusp (GA global)

variable {L : Lin} [World L] [Arith L] {n u : ℕ} [HasField n] {ι : Type} [Finite ι] {X : (Sht (matrices L) n).Sub ι} {F : CoverField L} {G : Ground L n} {Λ : ℝ}

theorem act_global (γ) (Y : (RankOneShtuka L n).Sub ι) : Sht.act _ (detGL n (global γ)) Y = Y := by
  suffices detGL n (global γ) = multGL (base n) γ.det from this ▸ Sht.act_multGL ..
  rw [← ideleGL_diag, ideleGL_eq, detGL_eq]
  exact congrArg _ (congrArg (Matrix.GeneralLinearGroup.scalar (Fin 1)) (Matrix.GeneralLinearGroup.map_det _ γ))

variable [NeZero n] {p : Dense L n}

theorem rk_global (c : IsCanonical p) (γ) (X : Lin.Sub _ ι) (Y) :
    rk (p.emb (Sht.act _ (resGL n (global γ)) X) ⊓ udiag p.𝒲 _ Y) = rk (p.emb X ⊓ udiag p.𝒲 _ Y) := by simpa only [act_global] using c.keeps (global γ) X Y

variable [Subsingleton (NumberField.InfinitePlace (Fld n))]

theorem exists_copy_eq (P : G.Power u) (j) :
    ∃ c : normOne n, ∀ ⦃ι : Type⦄ [Finite ι] ⦃X : Lin.Sub _ ι⦄, legFunctions _ n X → (P.copy j).emb X = P.emb (G.one (shift L n c (toOne L n X))) := by
  simpa only [P.one] using exists_shift_eq (P.copy j).emb P.top.one fun _ _ _ => (P.copy j).legs

theorem copy_mem (P : G.Power u) (j) (m : legFunctions _ n X) : P.emb.range ((P.copy j).emb X) :=
  let ⟨_, e⟩ := exists_copy_eq P j; ⟨_, trivial, (e m).symm⟩

theorem copy_mem_square (h : Receives n F) (P : h.ground.Power u) (j) (m : legFunctions _ n X) : ∃ A : F.Sq.Sub ι, P.emb A = (P.copy j).emb X :=
  (SitedFieldEmbedding.range_apply _).1 (copy_mem P j m)

theorem exists_dense_eq (p : Dense L n) (m : legFunctions _ n X) : ∃ Y, p.emb X = udiag p.𝒲 _ Y :=
  let ⟨_, e⟩ := exists_shift_eq p.emb (udiag p.𝒲 _) fun _ _ _ => p.legs; ⟨_, e m⟩

omit [Subsingleton (NumberField.InfinitePlace (Fld n))] in
theorem tower_eq {Y} (e : p.emb X = udiag p.𝒲 _ Y) : ∀ u j, ((G.tower p u).copy j).emb X = (G.tower p u).top.one Y
  | 0 => (·.elim0)
  | u + 1 => Fin.cases (show (G.tower p u).top.one.upow p.𝒲 (p.emb X) = udiag _ _ ((G.tower p u).top.one Y) by simp [e])
      fun j => congrArg (udiag p.𝒲 _ ·) (tower_eq e u j)

variable {P : G.Power u} (c : IsCanonical p)
include c

omit [Subsingleton (NumberField.InfinitePlace (Fld n))] in
theorem copy_eq (h : IsPower p P) (j) {Y} (e : p.emb X = udiag p.𝒲 _ Y) : (P.copy j).emb X = P.top.one Y := by
  have rank : rk X = rk Y := by simpa using congrArg rk e
  suffices rk Y ≤ rk ((P.copy j).emb X ⊓ P.top.one Y) from dist_le_zero.1 (by simp only [dist_eq_two_mul_excess, excess_eq_rank_sub_rank_inf₂, Emb.rk_eq]; linarith)
  have same := IsFree.rk_eq (c.isPower G u) h (fun _ => X) Y
  rw [Canonical.meet, inf_of_le_right (Finset.le_inf fun j _ => (tower_eq e u j).ge), Emb.rk_eq] at same
  exact same.trans_le (rk_mono (inf_le_inf_right _ (Finset.inf_le (Finset.mem_univ j))))

theorem sameFibre (h : IsPower p P) (i j) : SameFibre (P.copy i).emb (P.copy j).emb := fun _ _ _ m =>
  let ⟨_, e⟩ := exists_dense_eq p m; (copy_eq c h i e).trans (copy_eq c h j e).symm

theorem isSquare (h : IsPower p P) {i j} (ne : i ≠ j) : Blur.Dense.IsSquare (P.copy i).emb (P.copy j).emb := by
  refine ⟨sameFibre c h i j, fun C A γ => ?_⟩
  simp only [excess_eq_rank_sub_rank_inf₂, Emb.rk_eq]
  refine sub_le_sub_left (le_of_forall_pos_le_add fun ε pos => ?_) _
  obtain ⟨δ, d, small⟩ := exists_pos_mul_lt pos u
  obtain ⟨⟨Y, y, a⟩, Z, z, b⟩ := And.intro (c.uniform C) (c.uniform (Sht.act _ (resGL n (global γ)) A))
  rw [← p.emb.rk_eq (C ⊓ _), Hom.map_inf, ← y, ← z, ← ultralimit_inf]
  refine ge_of_tendsto ((tendsto_rk_ultralimit ..).add_const ε) ?_
  filter_upwards [a δ d, b δ d] with ω a b
  simp only [IsValue, rk_global c] at b
  refine (rk_mono ?_).trans ((IsFree.le h (ε := δ) (X := fun k => if k = j then C else if k = i then A else ⊤)
    (Y := fun k => if k = j then Y ω else if k = i then Z ω else ⊤) (fun k => ?_) ⊤).trans (add_le_add (rk_mono ?_) (by simpa using small.le)))
  · refine le_inf (Finset.le_inf fun k _ => ?_) (by simp)
    beta_reduce; split_ifs <;> subst_vars <;> simp
  · beta_reduce; split_ifs; exacts [a, b, fun _ => by simpa using d.le]
  · exact inf_le_of_left_le (le_inf ((Finset.inf_le (Finset.mem_univ j)).trans (by simp)) ((Finset.inf_le (Finset.mem_univ i)).trans (by simp [ne])))

omit [Subsingleton (NumberField.InfinitePlace (Fld n))] in
theorem le_rawHull_dense (l : 0 ≤ Λ) {N : Lin.Sub _ Unit} (m : legFunctions _ n N) {N'} (e : p.emb N = udiag p.𝒲 _ N') (A) :
    rawHull (legFunctions _ n) Λ N A ≤ rawHull (udiag p.𝒲 (RankOneShtuka L n)).range Λ (udiag p.𝒲 _ N') (p.emb A) := le_rawHull fun _ k => by
  obtain ⟨K, rfl⟩ := (SitedFieldEmbedding.range_apply _).1 k
  obtain ⟨S, few, o, x, y⟩ := Site.exists_large ((eventually_on (udiag p.𝒲 _ K)).and ((eventually_on N).and (eventually_on A)))
  obtain ⟨Z, -, dom⟩ := Tuples.exists_dominates (W := Sᶜ) ((Sht.packings _ _).mono le_top) p.emb o few
    (fun f => Set.not_countable_univ (Set.union_compl_self S ▸ few.union f.countable)) disjoint_compl_right
  have le {C} (o : On S C) := dom.le (C := C) (by rwa [compl_compl])
  refine (Blur.Dense.Action.rawHull_le _ m l (Z := Z) (b := exc (udiag p.𝒲 _ K) (p.emb A)) fun γ => ?_).trans (add_le_add ?_ le_rfl)
  · rw [excess_eq_rank_sub_rank_inf₂, excess_eq_rank_sub_rank_inf₂, dom.rk_eq, inf_comm _ (p.emb A), ← rk_global c γ, inf_comm (p.emb _)]
    exact sub_le_sub_left (le (SitedFieldEmbedding.on _ y)) _
  · rw [← e, excess_eq_rank_sub_rank_inf₂, excess_eq_rank_sub_rank_inf₂, Emb.rk_eq, inf_comm N, inf_comm (p.emb N)]
    exact sub_le_sub_left (le x) _

theorem rawHull_tower (l : 0 ≤ Λ) {N : Lin.Sub _ Unit} (m : legFunctions _ n N) (A u j) : letI P := G.tower p u
    rawHull P.emb.range Λ ((P.copy j).emb N) ((P.copy j).emb A) = rawHull (legFunctions _ n) Λ N A := by
  refine le_antisymm (le_rawHull fun K k => (rawHull_le l (copy_mem _ j k)).trans (by simp)) (le_rawHull fun _ k => ?_)
  obtain ⟨K, rfl⟩ := (SitedFieldEmbedding.range_apply _).1 k
  obtain ⟨N', e⟩ := exists_dense_eq p m
  clear k
  induction u with
  | zero => exact j.elim0
  | succ u ih =>
    rw [Ground.tower]
    generalize G.tower p u = P at ih
    cases j using Fin.cases with
    | succ j => simpa [Ground.Copy.lift] using ih j
    | zero =>
      refine (le_rawHull_dense c l m e A).trans ?_
      rw [← RankTwoForms.Hybrid.MultiSurfaceFunctions.rawHull_map P.top.one _ _ l]
      exact (rawHull_le l (SitedFieldEmbedding.range_self _ (P.emb K))).trans (by simp [Ground.generic, e])

end FormsAsCovers.Summit.LegFunctions
