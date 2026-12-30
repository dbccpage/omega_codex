import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.Ranks.ClosureProperties

set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false

noncomputable section
namespace FormsAsCovers.Summit.Robustness.Ranks
open CategoryTheory Limits RamanujanBound RamanujanBound.Axes RamanujanBound.Axes.Large FormsAsCovers.Language Transport Filter Topology Finset GenericFibreTheory.Rational
open FormsAsCovers.Shear (tw sec)
open Language.Thick (coh len_coh)
open Transport.Frame (irreg IsSharp)
open RamanujanBound.Descent (cone toCone tri_cone ext_cone ext_comp)
open Rate (Moves)
open Rate.Roof (Rows Row toRows isIso_toRows serreQuotientRank serreQuotientRank_map serreQuotientRank_comp_mono serreQuotientRank_epi_comp)
open Real

section
variable {D : Type*} [Category D] [Preadditive D] [HasZeroObject D] [HasShift D ℤ] [∀ n : ℤ, (shiftFunctor D n).Additive] [Pretriangulated D] [IsTriangulated D]
  {σ : Stability D} {X Y : D} {θ : ℝ}

theorem isZero_of_rk {a b : ℝ} {T : Set ℝ} (x : σ.Between a b X) (z : ∀ θ ∈ T, σ.rk θ X ≤ 0)
    (dense : ∀ s t, a ≤ s → s ≤ t → t ≤ b → t ≤ s + 1 → ∃ θ ∈ T, θ - π / 2 ≤ s ∧ t < θ + π / 2) : IsZero X := by
  obtain l | l := le_total b a
  · exact x.isZero l
  refine x.induction (P := fun X => (∀ θ ∈ T, σ.rk θ X ≤ 0) → IsZero X) one_pos l (fun s t E p q u v e z => by_contra fun n => ?_) (fun _ A _ B c p q z => c.1.isZero
    (p fun θ m => by linarith [z θ m, σ.rk_cuts (θ := θ) c, σ.rk_nonneg θ B]) (q fun θ m => by linarith [z θ m, σ.rk_cuts (θ := θ) c, σ.rk_nonneg θ A])) z
  obtain ⟨θ, m, _, l⟩ := dense s t p q u v
  exact (z θ m).not_gt (σ.rk_eq_proj (θ := θ) e.mono ▸ σ.proj_pos e.mono n l)

theorem turns_of_rk {F : D → D} (e : ∀ θ X, σ.rk θ (F X) = σ.rk θ X) : σ.Turns σ.toSlicing F (1 / 20) := by
  have := pi_gt_three
  constructor <;> intro θ X x <;> obtain ⟨_, -, b⟩ := σ.exists_between (F X)
  · exact Slicing.isZero_hi.1 (isZero_of_rk (T := .Ici (θ + π / 2)) (b.2.between_hi _) (fun t m => (σ.rk_hi_le ..).trans_eq ((e ..).trans (σ.rk_of_below x m)))
      fun s t _ _ _ _ => ⟨s + π / 2, Set.mem_Ici.2 <| by linarith, by linarith, by linarith⟩)
  · exact Slicing.isZero_lo.1 (isZero_of_rk (T := {t | t + π / 2 ≤ θ}) (b.1.between_lo _) (fun t m => (σ.rk_lo_le ..).trans_eq ((e ..).trans (σ.rk_of_above x m)))
      fun s t _ _ _ _ => ⟨t + 1 / 20 - π / 2, by dsimp; linarith, by linarith, by linarith⟩)

end

theorem exists_step {d : ℕ → ℝ} {δ m : ℝ} (pos : 0 < δ) (le : δ ≤ 1) (l : ∀ k : ℕ, k * δ ≤ 1 → d k ∈ Set.Icc 0 m) : ∃ k : ℕ, (k + 1 : ℕ) * δ ≤ 1 ∧ d k - d (k + 1) ≤ 2 * δ * m := by
  have n := Nat.floor_pos.2 ((one_le_div pos).2 le)
  have up {k} (l : k ≤ ⌊1 / δ⌋₊) : k * δ ≤ 1 := (le_div_iff₀ pos).1 ((Nat.le_floor_iff (by positivity)).1 l)
  obtain ⟨k, u, v⟩ := exists_le_of_sum_le (nonempty_range_iff.2 n.ne') (f := fun k => d k - d (k + 1)) (g := fun _ => 2 * δ * m) <| by
    have a := l 0 (by simp); have b := (div_lt_iff₀ pos).1 (Nat.lt_floor_add_one (1 / δ))
    rw [sum_range_sub', sum_const, card_range, nsmul_eq_mul]
    linarith [a.2, (l _ (up le_rfl)).1, mul_le_mul_of_nonneg_right b.le (a.1.trans a.2), mul_le_mul_of_nonneg_right (Nat.one_le_cast (α := ℝ).2 n) (mul_nonneg pos.le (a.1.trans a.2))]
  exact ⟨k, up (mem_range.1 u), v⟩

variable {G B S : Type} [AddCommGroup G] [DecidableEq G] [Ring B] [SetLike S B] [AddSubgroupClass S B] {𝒜 : G → S} [GradedRing 𝒜] {r : ℕ}
  {𝔸 : Axes 𝒜 r} {R : Type} [Ring R] [BigLength R] {X Y Q : 𝔸.Mod R} (M : Moves 𝒜 .univ)

theorem exists_fresh (g : G) (s : B) : ∃ t : {s : B // ∀ x, Commute s (M.map x)}, ∀ {K N : GrMod 𝒜 (Spaces R)} (f : K ⟶ N) a,
    rank (f.app a ≫ N.act a (a + g) t) = rank (f.app a ≫ N.act a (a + g) s) := by
  obtain ⟨θ, p, θ', q, e, e', h⟩ := M.fresh trivial (DirectSum.decompose 𝒜 s g).2
  refine ⟨⟨_, h⟩, fun {K N} f a => ?_⟩
  have iso {θ θ'} (p : θ ∈ 𝒜 0) (q : θ' ∈ 𝒜 0) (e : θ * θ' = 1) (e' : θ' * θ = 1) (N : GrMod 𝒜 (Spaces R)) a : IsIso (N.act a a θ) :=
    ⟨N.act a a θ', by rw [N.act_comp (by simpa), e', N.act_one], by rw [N.act_comp (by simpa), e, N.act_one]⟩
  have := iso p q e e' N (a + g); have := iso q p e' e K a
  rw [← N.act_comp (b := a) (by simpa), ← N.act_comp (b := a + g) (by simp), ← reassoc_of% f.comm, rank_epi_comp, ← Category.assoc, rank_comp_mono]
  congr 2; clear h
  induction s using DirectSum.Decomposition.inductionOn 𝒜 with
  | zero => simp
  | add _ _ a b => simp [a, b]
  | @homogeneous i x =>
    obtain rfl | n := eq_or_ne i g
    exacts [by simp, by rw [DirectSum.decompose_of_mem_ne 𝒜 x.2 n, map_zero, N.act_of_ne x.2 (by grind)]]

theorem loss_congr {h g : G} {s t : B} (e : ∀ {K N : GrMod 𝒜 (Spaces R)} (f : K ⟶ N) a, rank (f.app a ≫ N.act a (a + g) t) = rank (f.app a ≫ N.act a (a + g) s)) :
    loss h g s X = loss h g t X := by
  replace e (N : GrMod 𝒜 (Spaces R)) a := e (𝟙 N) a
  simp only [GrMod.id_app, Category.id_comp] at e
  simp only [loss, isoError_eq, e]

theorem rank_tw (f : X ⟶ Y) (g a) : rank ((cohMap ((tw 𝔸 R g).map f)).app a) = rank ((cohMap f).app (a + g)) := by
  rw [← ENNReal.ofReal_eq_ofReal_iff (rank_nonneg _) (rank_nonneg _), ← hrank_eq, ← hrank_eq]; exact hrank_twist ..

theorem rank_on (f : X ⟶ Y) (g a) : rank ((cohMap ((M.on g).map f)).app a) = rank ((cohMap f).app (a + g)) := by
  rw [← ENNReal.ofReal_eq_ofReal_iff (rank_nonneg _) (rank_nonneg _), ← hrank_eq, ← hrank_eq]
  exact (hrank_congr ((M.resIso g).app X.obj) ((M.resIso g).app Y.obj) ((M.resIso g).hom.naturality f.hom) a 0).symm.trans (by simp)

theorem rank_on_mul (f : X ⟶ Y) (g s a) : rank ((cohMap ((M.on 0).map f ≫ M.mul g s Y)).app a) = rank ((cohMap f).app a ≫ (coh 0 Y).act a (a + g) s) := by
  suffices _ = rank ((cohMap f).app (a + 0) ≫ (coh 0 Y).act (a + 0) (a + g) s) by rwa [add_zero] at this
  rw [← ENNReal.ofReal_eq_ofReal_iff (rank_nonneg _) (rank_nonneg _), ← hrank_eq, Rate.Roof.ofReal_rank]
  obtain ⟨⟨K, k, ⟨i⟩⟩, _, -, ⟨j⟩⟩ := And.intro X.obj.exists_saturated Y.obj.exists_saturated
  obtain ⟨L, u, l, j, e⟩ : ∃ (L : _) (u : K ⟶ L) (_ : ∀ a, 𝔸.Saturated L a) (j : Y.obj ≅ _), f.hom ≫ j.hom = i.hom ≫ (𝔸.Q R).map u :=
    let ⟨L, u, v, _, e, l⟩ := exists_left_fraction (i.inv ≫ f.hom ≫ j.hom); ⟨L, u, l, j ≪≫ asIso ((𝔸.Q R).map v), by rw [← e]; simp⟩
  have sat {K} (k : ∀ a, 𝔸.Saturated K a) b : 𝔸.Saturated (((M.res 𝔸 R b).mapHomologicalComplex _).obj K) a :=
    ((M.hom 𝔸).saturated_res_iff (K := (twistComplex 𝒜 R b).obj K)).2 (saturated_twist.2 (k _))
  let m b := model 𝔸 𝔸 (M.res 𝔸 R b)
  let τ := (M.act 𝔸 R g s).mapHomologicalComplex (.up ℤ)
  have e₁ : (derive 𝔸 𝔸 (M.res 𝔸 R 0)).map f.hom ≫ ((m 0).on j).hom = ((m 0).on i).hom ≫ (𝔸.Q R).map (((M.res 𝔸 R 0).mapHomologicalComplex _).map u) := by
    simp only [Model.on, Iso.trans_hom, Functor.mapIso_hom, Category.assoc]
    rw [← Functor.map_comp_assoc, e, Functor.map_comp_assoc]; exact _ ≫= (m 0).iso.hom.naturality u
  have e₂ : (M.mul g s Y).hom ≫ ((m g).on j).hom = ((m 0).on j).hom ≫ (𝔸.Q R).map (τ.app L) := (m 0).strict (m g) τ j
  refine (hrank_congr (g := (𝔸.Q R).map (((M.res 𝔸 R 0).mapHomologicalComplex _).map u ≫ τ.app L)) ((m 0).on i) ((m g).on j)
    ((CommSq.horiz_comp ⟨e₁⟩ ⟨e₂⟩).w.trans (_ ≫= (Functor.map_comp ..).symm)) a 0).trans ((hrank_Q _ (sat k 0) (sat l g) 0).trans ?_)
  trans erank ((HomologicalComplex.homologyMap u 0).app (a + 0) ≫ (L.homology 0).act (a + 0) (a + g) s)
  · have x := ShortComplex.mapHomologyIso_inv_naturality ((HomologicalComplex.shortComplexFunctor _ _ 0).map u) (GrMod.eval 𝒜 (ModuleCat.{0} R) (a + 0))
    refine .trans ?_ (congrArg erank ((_ ≫= NatTrans.app_homology (Thick.actNat 𝒜 R (a + 0) (a + g) s) (L.sc 0)).trans ((reassoc_of% x) _))).symm
    rw [imageLength_epi_comp, ← Category.assoc, imageLength_comp_mono, Functor.map_comp]; rfl
  have := isIso_toRows (k (a + 0)) 0; have := isIso_toRows (l (a + g)) 0
  have move {K L K' L' : GrMod 𝒜 (Serre.Quot (BigLength.null R))} {u : K ⟶ L} {v : K' ⟶ L'} {i j} (e : u ≫ j = i ≫ v) (_ : IsIso (i.app (a + 0))) (_ : IsIso (j.app (a + g))) :
      serreQuotientRank (u.app (a + 0) ≫ L.act _ (a + g) s) = serreQuotientRank (v.app (a + 0) ≫ L'.act _ (a + g) s) := by
    rw [← serreQuotientRank_comp_mono _ (j.app _), Category.assoc, j.comm, ← Category.assoc, ← GrMod.comp_app, e, GrMod.comp_app, Category.assoc, serreQuotientRank_epi_comp]
  rw [← serreQuotientRank_map, Functor.map_comp]
  exact (move ((toRows 𝔸 R 0).naturality u) ‹_› ‹_›).trans
    (move ((Rows 𝔸 R 0).map_commSq ⟨e⟩).w ((Row 𝔸 R _ 0).map_isIso i.hom) ((Row 𝔸 R _ 0).map_isIso j.hom)).symm

theorem len_cone_mul (g s a j) : len ((coh j (cone (M.mul g s X))).obj a) =
    len (cokernel ((coh j X).act a (a + g) s)) + len (kernel ((coh (j + 1) X).act a (a + g) s)) := (len_coh ..).trans (M.homologyLength_cone_eq_coker_add_ker ..)

theorem loss_le_cone (h g s) : loss h g s.1 X ≤ 2 * size h (cone (M.mul g s X)) := by
  rw [loss_eq_sum, size_eq_sum, mul_sum]
  refine sum_le_sum fun n _ => le_of_le_of_eq (hasSum_le (fun j => ?_) (hasSum_lossAt ..)
    ((((Equiv.addRight (-1)).hasSum_iff).2 (hasSum_row (cone (M.mul g s X)) (n • h))).add (hasSum_row (cone (M.mul g s X)) (n • h)))) (two_mul _).symm
  simp only [Function.comp, Equiv.coe_addRight, len_cone_mul]; rw [neg_add_cancel_right]
  exact add_le_add (le_add_of_nonneg_left (len_nonneg _)) (le_add_of_nonneg_right (len_nonneg _))

structure Steady (σ : Stability (𝔸.Mod R)) : Prop where
  rk (θ : ℝ) (X : 𝔸.Mod R) : σ.rk θ ((M.on 0).obj X) = σ.rk θ X
  proj (θ : ℝ) (X : 𝔸.Mod R) : σ.proj θ ((M.on 0).obj X) = σ.proj θ X

variable [Algebra ℚ R] [Module ℝ G] {A : Rich 𝔸} {h g : G} {a b N : ℕ} {C δ η m : ℝ} {σ : Stability (𝔸.Mod R)}

theorem steady {z} (f : IsSharp A h C z σ) (g) : Steady M (σ.comap (tw 𝔸 R g)) :=
  ⟨fun θ X => by rw [Frame.rk_comap, Frame.rk_comap, σ.rk_iso ((M.commutes_on 0).tw g X).some, f.rk_on],
    fun θ X => ((σ.proj_additive θ).iso (((M.commutes_on 0).tw g X).some ≪≫ M.onTw g X)).trans (f.proj_on M θ g X)⟩

namespace IsWindow
variable {M} (w : IsWindow A h a b N C σ)
include w

theorem above_of (z : ∀ n ∈ Icc 1 N, ∀ j < 0, X.obj.hl (n • h) j = 0) : σ.above (-(1 / 5)) X :=
  σ.mass_lo_eq_zero.1 ((σ.mass_nonneg _).antisymm' ((w.lo_le fun n m => (side_eq_zero (z n m)).le).trans_eq (mul_zero _)))

theorem rk_le (f : Q ⟶ X) (q : σ.above (-2) Q) (low : σ.below (-(7 / 4)) (cone f)) (reg : ∀ n ∈ Icc 1 N, irreg Q (n • h) ≤ η) (l : rank ((cohMap f).app (a • h)) ≤ η) :
    σ.rk (-(1 / 10)) X ≤ C * η := by
  have := pi_lt_d2; have := pi_gt_three
  obtain ⟨O, j, z, low', small⟩ := w.factor (f ≫ σ.hiπ (-(7 / 4)) X) q (σ.above_hi ..).mono reg (by grw [cohMap_comp, GrMod.comp_app, rank_comp_le_left, l])
  obtain ⟨v, k⟩ := (tri_cone j).desc _ z
  have x := (ext_comp k).below₃ (a := 1) (θ := -(7 / 4)) (low'.shift 1 |>.of_iso (tri_cone j).coneIso'.symm)
    ((ext_comp rfl).below₂ low (((σ.below_lo ..).shift 1).of_iso (σ.isTri ..).coneIso'.symm))
  grw [← σ.rk_hi (a := -(7 / 4)), σ.rk_le₂ (ext_cone v), σ.rk_of_below x, σ.rk_le_mass, small, add_zero]

theorem loss_of_narrow {D : ℝ} {s} (D0 : 0 ≤ D) (η0 : 0 ≤ η) (m0 : 0 ≤ m) (small : size h Q ≤ D * m) (l : ∀ x > 0, δ ≤ x → C * x ≤ 1 / 10 → Dom A (x • h) g → loss h g s Q ≤ D * (η + x * m))
    (pos : 0 ≤ δ) (le : δ ≤ 1) (d : Dom A (δ • h) g) : loss h g s Q ≤ D * (1 + 10 * C * (1 + cost r 1)) * (η + δ * m) := by
  have := w.one_le; have := cost_twist_constant_pos r 1
  obtain k | k := lt_or_ge (C * δ) (1 / 10)
  · refine le_trans (b := D * (η + δ * m)) (ge_of_tendsto (x := 𝓝[>] δ) (f := fun δ => D * (η + δ * m)) (tendsto_nhdsWithin_of_tendsto_nhds (Continuous.tendsto (by fun_prop) _)) ?_)
      (mul_le_mul_of_nonneg_right (le_mul_of_one_le_right D0 (le_add_of_nonneg_right (by positivity))) (by positivity))
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds ((tendsto_id.const_mul C).eventually_le_const k)] with x (u : δ < x) v
    exact l x (pos.trans_lt u) u.le v (d.of_le w.ample.nef u.le)
  grw [loss_le_size w.ample.nef (d.of_le w.ample.nef le), small, ← η0]
  linarith only [mul_le_mul_of_nonneg_left k (show 0 ≤ (1 + cost r 1) * (D * m) by positivity), show 0 ≤ D * δ * m by positivity]

variable (st : Steady M σ) (pos : 0 ≤ δ) (le : C * δ ≤ 1 / 10) (d : Dom A (δ • h) g)
include st pos le d

theorem turns_on : σ.Turns σ.toSlicing (M.on g).obj (3 / 20) := (((w.turns pos d).comp (turns_of_rk st.rk)).of_iso (M.onTw g)).mono

theorem loss_le_off (s) (θ) (Q : 𝔸.Mod R) : loss h g s.1 Q ≤ 2 * C * (50 * (C * Frame.slope r * (δ * size h Q)) +
    51 * (σ.mass (σ.lo (θ - 7 / 5) (cone (M.mul g s Q))) + σ.mass (σ.hi (θ + 7 / 5) (cone (M.mul g s Q))))) := by
  have one := w.one_le
  grw [loss_le_cone, w.le_mass, ← mul_assoc, (mass_le_mid σ θ (cone (M.mul g s Q))).2, eq_sub_of_add_eq' (σ.proj_additive θ (ext_cone _)).symm,
    ← (σ.proj_additive θ).iso (M.onTw g Q), st.proj, st.proj, le_abs_self (σ.proj θ _ - _), Frame.abs_tw_le (c := C) w.ample (σ.proj_additive θ) (by positivity)
      (fun X => (σ.abs_proj_le ..).trans ((σ.norm_Z_le X).trans (w.mass_le X))) pos (by nlinarith) d]

end IsWindow

end FormsAsCovers.Summit.Robustness.Ranks
