import Gln.GaussianModel.FormsAsCovers.MainTheorem.Transport.StabilityConditions.FunctorImage

set_option backward.isDefEq.respectTransparency false

noncomputable section
namespace FormsAsCovers.Summit.Transport.Frame
open CategoryTheory Limits RamanujanBound RamanujanBound.Axes RamanujanBound.Slicing FormsAsCovers.Language Real GenericFibreTheory.Rational
open FormsAsCovers.Shear (tw twAdd twZero sec)
open RamanujanBound.Descent (cone toCone tri_cone coneObj coneCongr)
open FormsAsCovers.Language.Thick (coh len_coh)
open Grand.ParametrisedFamilies (gauge)
open scoped ENNReal

variable {G B S : Type} [AddCommGroup G] [DecidableEq G] [Ring B] [SetLike S B] [AddSubgroupClass S B] {𝒜 : G → S} [GradedRing 𝒜] {r : ℕ}
  {𝔸 : Axes 𝒜 r} {R : Type} [Ring R] [BigLength R] {σ : Stability (𝔸.Mod R)} {a g h k : G} {θ ε κ C : ℝ} {X : 𝔸.Mod R} {x : Subring.center B}

def offSupport (g : G) (s : B) (M : GrMod 𝒜 (ModuleCat.{0} R)) (a : G) : ℝ≥0∞ := erank (M.act a (a + g) s)

theorem isDefect_support {T : Set G} (m : g ∈ T) (s : B) : IsDefect T (offSupport (𝒜 := 𝒜) (R := R) g s) where
  le _ _ := imageLength_le_src _
  pull {M N} f a x l := by
    have e := (ShortComplex.exact_kernel (f.app (a + g))).moduleCat_range_eq_ker
    grw [offSupport, offSupport, ← l g m, ← imageLength_comp_le_right (f.app a) (N.act a (a + g) s), ← f.comm, ← imageLength_of_mono (kernel.ι _), erank_eq, erank_eq, erank_eq,
      ← (gauge R).map_add_ker (f.app (a + g)).hom, ModuleCat.hom_comp, LinearMap.range_comp]
    exact add_le_add le_rfl ((gauge R).mono_left (inf_le_right.trans e.ge))
  push {M N} f a := by
    have e := (ShortComplex.exact_cokernel (f.app a)).moduleCat_range_eq_ker
    grw [offSupport, offSupport, ← imageLength_comp_le_left (M.act a (a + g) s) (f.app _), f.comm, ← imageLength_of_epi (cokernel.π _), erank_eq, erank_eq, erank_eq, add_comm (gauge R _ _),
      ModuleCat.hom_comp, LinearMap.range_comp, (gauge R).range_left (cokernel.π (f.app a)).hom, ← Submodule.map_top]
    exact ((gauge R).triangle ..).trans (add_le_add (((gauge R).map_le ..).trans ((gauge R).anti_right e.ge)) le_rfl)
  sum M N a := by
    have e : (M ⊞ N).act a (a + g) s = ((biprod.fst : M ⊞ N ⟶ _).app a ≫ M.act a _ s) ≫ (biprod.inl : _ ⟶ M ⊞ N).app _ +
        ((biprod.snd : M ⊞ N ⟶ _).app a ≫ N.act a _ s) ≫ (biprod.inr : _ ⟶ M ⊞ N).app _ := by
      rw [← GrMod.Hom.comm, ← GrMod.Hom.comm, Category.assoc, Category.assoc, ← Preadditive.comp_add]
      exact (_ ≫= GrMod.congr_app (biprod.total (X := M) (Y := N)) _).symm
    rw [offSupport, e, erank_eq]
    refine ((gauge R).mono_left (LinearMap.range_add_le ..)).trans (((gauge R).sup_le_add ..).trans (add_le_add ?_ ?_)) <;>
      exact (erank_eq _).ge.trans ((imageLength_comp_le_left ..).trans (imageLength_comp_le_right ..))
  twist M b a := congrArg (fun c => erank (M.act (a + b) c s)) (add_right_comm ..)

theorem stray_support (s) (N : GrMod 𝒜 (Spaces R)) : stray (offSupport g s) N a = rank (N.act a (a + g) s) := by
  rw [stray, offSupport, erank_gradedPoints_act, ENNReal.toReal_ofReal (rank_nonneg _)]

open FormsAsCovers.Rate in
theorem commutes_sec (x : Subring.center B) (g : G) : Commutes fun X : 𝔸.Mod R => cone (sec x g X) := by
  let e (a : G) : Swap (toTwistF 𝒜 (ModuleCat.{0} R) x g) (GrMod.twistF 𝒜 _ a) :=
    ⟨.refl _, NatIso.ofComponents (fun N => Hom.isoMk' (fun c => castIso N (add_right_comm c a g)) fun c d _ _ =>
      Hom.cast_comm N (add_right_comm c a g) (add_right_comm d a g) rfl rfl rfl) fun f => GrMod.hom_ext fun _ => (f.comm ..).symm,
      fun N => GrMod.hom_ext fun c => (Hom.cast_comm N (rfl : c + a = _) (add_right_comm c a g) rfl rfl rfl).trans (N.act_one _ =≫ _)⟩
  exact .of (naturalConeFunctor (toTwistF 𝒜 _ x g)) (fun i => (coneObj _).symm ≪≫ (coneCongr _ _ (Strict.toTwist i)).symm ≪≫ (𝔸.isTri_cone _).coneIso)
    (fun f => isTri_operation (.cone 𝔸 _) (𝔸.isTri_cone f)) (fun K a => (e a).iso K) fun K a b y _ => Swap.natural _ _ _ (fun _ => rfl)
      (fun N => GrMod.hom_ext fun c => Hom.cast_comm N (add_right_comm c a g) (add_right_comm c b g) rfl rfl rfl) K

theorem rk_retract {X Y : 𝔸.Mod R} (i : X ⟶ Y) (p : Y ⟶ X) (e : i ≫ p = 𝟙 X) : σ.rk θ X ≤ σ.rk θ Y := by
  have := ((σ.rankFn θ).right i p).trans ((σ.rankFn θ).le_src p)
  simpa [e] using this

variable [Module ℝ G] {A : Rich 𝔸} {z : Fin (r + 1) → ℂ}

theorem Lens.abs_rank_le (L : Lens A σ θ ε k) (b : σ.Between (θ - π / 2) (θ + π / 2) ((tw 𝔸 R a).obj X)) :
    |L.w * stray (offSupport g x.1) (L.rows.obj X) a - (σ.rk θ ((tw 𝔸 R (a + g)).obj X) - σ.rk θ ((tw 𝔸 R a).obj (cone (sec x g X))))| ≤
      ε * (σ.mass ((tw 𝔸 R a).obj X) + σ.mass ((tw 𝔸 R (a + g)).obj X) + σ.mass ((tw 𝔸 R a).obj (cone (sec x g X)))) := by
  have rk (Y : 𝔸.Mod R) j : (Large.hrank (sec x g Y).hom a j).toReal = rank ((coh j Y).act a (a + g) x) :=
    let ⟨_, ⟨i⟩, s⟩ := Rate.Fast.exists_models Y; (congrArg _ (Large.hrank_times s i x g a j)).trans (Thick.rank_model i (s _) (s _) ..).symm
  have p := L.abs_le X (a + g) 0; have q := L.abs_le (cone (sec x g X)) a 0
  have s := (mul_le_mul_of_nonneg_left (len_le_irreg one_ne_zero) L.pos.le).trans (L.irreg_le b)
  simp only [len_coh, Lens.on, homologyLength_shift, Int.cast_zero, zero_mul, add_zero, zero_add] at p q s
  rw [show (L.V.apply _).obj.hl a L.j = _ from Large.cohomologyLength_congr₂ ((isFin _).ι.mapIso ((commutes_sec x g).apply L.V X).some) a L.j] at q
  erw [Thick.homologyLength_cone_eq_sub_hrank, rk, rk, cohomologyLength_twist₂, add_comm L.j] at q
  rw [← (isDefect_support (Set.mem_univ g) _).stray_iso (coh_apply ..).some, stray_support]
  have u := mul_le_mul_of_nonneg_left ((rank_le_src ((coh (1 + L.j) (L.V.apply X)).act a (a + g) x)).trans (len_coh ..).le) L.pos.le
  have v := mul_nonneg L.pos.le (rank_nonneg ((coh (1 + L.j) (L.V.apply X)).act a (a + g) x))
  simp only [ObjectProperty.ι_obj] at q
  rw [_root_.abs_le] at p q ⊢; constructor <;> linarith

variable (f : IsSharp A h C z σ) (κ0 : 0 < κ) (l : C * κ ≤ 1 / 12) (d : Dom A (κ • h) g) (b : σ.Between (-(2 * π / 3)) (π / 6) X)
include f κ0 l d b

theorem seen_of_sec (e : sec x g X = 0) : Seen A σ {offSupport g x.1} k ((2 * κ) • h) X := by
  have := pi_gt_three
  refine ⟨C * cost r (2 * κ) * size h X + C * cost r (3 * κ) * size h X + C * cost r (2 * κ) * size h (cone (sec x g X)), ?_⟩
  rintro ε p L _ rfl a m
  obtain ⟨u, i⟩ := (tri_cone (sec x g X)).desc (𝟙 _) (by rw [e, zero_comp])
  have k := le_of_abs_le (L.abs_rank_le (g := g) (x := x) (((f.turns (by positivity) m).between b).mono (by linarith) (by linarith)))
  grw [f.mass_tw m, f.mass_tw m, f.mass_tw (K := 3 * κ) ((m.add d).congr (by module) rfl), ← σ.rk_iso (twAdd (add_comm g a) X)] at k
  linarith [rk_retract (σ := σ) (θ := -(π / 4)) ((tw 𝔸 R a).map (toCone (sec x g X))) ((tw 𝔸 R a).map u) (by rw [← Functor.map_comp, i, CategoryTheory.Functor.map_id])]

theorem Seen.sec {𝒟} (s : Seen A σ 𝒟 (κ • h) ((2 * κ) • h) X) (m : offSupport g x.1 ∈ 𝒟) : sec x g X = 0 := by
  have := pi_gt_three
  obtain ⟨c, s⟩ := s
  have t := (f.turns κ0.le d).between b
  refine Hall.Angles.eq_zero_of_rank (θ := -(π / 4)) b.2 (t.1.mono (by linarith)) (by linarith) (by linarith) (le_of_forall_pos_le_add fun ε p => ?_)
  obtain ⟨δ, δ0, small⟩ := exists_pos_mul_lt p (c + (σ.mass ((tw 𝔸 R 0).obj X) + σ.mass ((tw 𝔸 R g).obj X) + σ.mass ((tw 𝔸 R 0).obj (cone (Shear.sec x g X)))))
  obtain ⟨L⟩ := f.lens (θ := -(π / 4)) (by simp) δ0 κ0
  have k := neg_le_of_abs_le (L.abs_rank_le (g := g) (x := x) (a := 0) (X := X) (b.of_iso (twZero rfl X).symm).mono)
  rw [zero_add, σ.rk_iso (twZero rfl _)] at k
  have e := (σ.rankFn (-(π / 4))).exact (tri_cone (Shear.sec x g X))
  rw [(σ.rankFn _).onto' (tri_cone _) (by simpa using σ.rk_of_below (θ := -(π / 4)) (b.2.shift (θ := π / 6 - π) 1) (by linarith))] at e
  have := s δ δ0 L _ m 0 (.zero (A.nef.smul_mem (by positivity) f.ample.nef))
  simp at e; linarith

end FormsAsCovers.Summit.Transport.Frame
