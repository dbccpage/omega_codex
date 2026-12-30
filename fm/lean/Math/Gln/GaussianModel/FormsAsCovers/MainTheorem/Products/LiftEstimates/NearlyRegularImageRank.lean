import Gln.GaussianModel.FormsAsCovers.MainTheorem.Products.LiftEstimates.Defs
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Products.NearlyRegular.DirectSumPolynomials
import Gln.GaussianModel.FormsAsCovers.MainTheorem.NearSheaf.SecondLift.RegularKernel

set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false

noncomputable section

namespace FormsAsCovers.Summit.Products.Rough

open CategoryTheory Limits GaussianFoundations.Laurent QuaternionForms RamanujanBound RamanujanBound.Axes Finset Filter Topology FormsAsCovers.Summit.Transport
open Transport.Frame (rowsOf irreg IsSharp)
open FormsAsCovers.Shear (tw)
open Grand (PolyFun)
open Grand.Limit (Divisors IsConvex)
open Near.Second (IsHeart isThick_sheaf_cx)

section

variable {G B S K : Type} [AddCommGroup G] [DecidableEq G] [Module ℝ G] [Ring B] [SetLike S B] [AddSubgroupClass S B] {𝒜 : G → S} [GradedRing 𝒜] [OpField K] [Algebra ℚ Kᵐᵒᵖ] {r : ℕ}
  {𝔹 : Axes 𝒜 r} {A : Language.Rich 𝔹} {σ : Stability (𝔹.Mod Kᵐᵒᵖ)} {E F : 𝔹.Mod Kᵐᵒᵖ}

theorem ex_le_map {V W : Type} [AddCommGroup V] [Module Kᵐᵒᵖ V] [AddCommGroup W] [Module Kᵐᵒᵖ W] [Finite' K V] (f : V →ₗ[Kᵐᵒᵖ] W) (U U') :
    ex U U' ≤ ex (Submodule.map f U) (Submodule.map f U') + dm f.ker := by
  rw [ex_map, Submodule.comap_map_eq]
  exact (ex_triangle U (U' ⊔ f.ker) U').trans (add_le_add le_rfl (by rw [ex_of_le le_sup_left, sup_comm, ← ex_eq']; exact ex_mono le_rfl bot_le))

theorem Spanned.exists_factor {h a b N C} (w : Robustness.Ranks.IsWindow A h a b N C σ) {Z : GradedSubmodules (rowsOf F)} (z : Spanned σ (a • h) Z) (f : E ⟶ F) (high : σ.above (-2) E)
    (reg : ∀ n : ℕ, irreg E (n • h) = 0) (into : ex (((rows K 𝔹).map f).app (a • h)).hom.range (Z.1 _) ≤ 0) :
    ∃ v, v ≫ z.T.i = f ∧ ∀ {c δ}, z.Near c δ → Z.1 c ≤ (((rows K 𝔹).map f).app c).hom.range → cokerLen ((rows K 𝔹).map v) c ≤ 2 * δ := by
  obtain ⟨O, j, e, -, small⟩ := w.factor (η := 0) (f ≫ z.T.q) high z.T.above.mono (fun n _ => (reg n).le) <| by
    refine (length_range_rowModule_map ..).ge.trans (le_trans (le_of_eq ?_) ((ex_triangle ..).trans (add_nonpos into z.escape_self.le)))
    change dm (((rows K 𝔹).map (f ≫ z.T.q)).app _).hom.range = _
    rw [Functor.map_comp]; exact (congrArg dm (LinearMap.range_comp ..)).trans (ex_map ..)
  obtain ⟨k, e⟩ := (Descent.tri_cone j).desc _ e
  obtain ⟨v, rfl⟩ := z.T.tri.lift f (by rw [← e, (σ.isZero_of_mass (small.trans (by simp))).eq_of_src k 0, comp_zero])
  refine ⟨v, rfl, fun {c δ} near le => ?_⟩
  obtain ⟨zero, ker, -⟩ := rows_tri z.T.tri c
  rw [Functor.map_comp] at le
  refine (ex_le_map (((rows K 𝔹).map z.T.i).app c).hom ..).trans ((add_le_add ((ex_mono ?_ (le.trans (LinearMap.range_comp ..).le)).trans near.fill) (ker.trans near.quot)).trans (two_mul _).ge)
  rintro _ ⟨x, -, rfl⟩; exact zero x

theorem excess_inducedComplexMap {M N : GrMod 𝒜 (ModuleCat.{0} Kᵐᵒᵖ)} [HasLengths M] (m n) (u : M ⟶ N) (a) : letI R := (((rows K 𝔹).map (homToComplexHom m n u)).app a).hom.range
    letI Z := (GradedSubmodules.map (toRowsOf n) (GradedSubmodules.map u ⊤)).1 a; ex R Z ≤ cokerLen (toRowsOf (𝔸 := 𝔹) m) a ∧ Z ≤ R := by
  rw [← map_inducedComplexMap_map_toRowsOf (m := m)]; simp only [map_apply, GradedSubmodules.top_apply, Submodule.map_top]
  exact ⟨Submodule.map_top (((rows K 𝔹).map (homToComplexHom m n u)).app a).hom ▸ ex_map_le .., LinearMap.map_le_range⟩

end

variable {P : Type} [Divisors P] {d C : ℕ} [NeZero d] {X : Summit.Model P d} {Y : X.Over} {H : (convex P).Convex} {M : Y.Mod H} {a c g h s : Deg H} {δ x : ℝ} {E F Q : Y.Cx H}
  {ν : PolyFun (Deg H) →ₗ[ℝ] ℝ} {ρ : Hall.Angles.RankFn (Y.Cx H)}

theorem exists_extension (ν : PolyFun (Deg H) →ₗ[ℝ] ℝ) : ∃ t : Test H, ∀ p : PolyFun (Deg H), t p = ν p := by
  obtain ⟨g, e⟩ := LinearMap.exists_leftInverse_of_injective (⟨⟨(⇑), fun _ _ => rfl⟩, fun _ _ => rfl⟩ : PolyFun (Deg H) →ₗ[ℝ] Deg H → ℝ) (LinearMap.ker_eq_bot.2 DFunLike.coe_injective)
  exact ⟨ν ∘ₗ g, fun p => congr(ν ($e p))⟩

@[irreducible] def extend (ν : PolyFun (Deg H) →ₗ[ℝ] ℝ) : Test H := (exists_extension ν).choose

theorem extend_chi (E : Y.Cx H) : extend ν E.obj.chi = ν (Grand.GradedComplexes.hilbert E) := by unfold extend; exact (exists_extension ν).choose_spec (Grand.GradedComplexes.hilbert E)

theorem lifted_eq (E : Y.Cx H) (a) : First.lifted ν E a = extend ν (shift a E.obj.chi) := by unfold extend; exact ((exists_extension ν).choose_spec _).symm

theorem isThick_of_below {C} (am : IsAmple (Y.all.rich H) h) (b : Transport.Frame.Below (Y.all.rich H) h C 1 E F) (t : IsThick F) : IsThick E := by
  have := b.nonneg; have := size_nonneg h F
  refine (isThick_iff am).2 (squeeze_zero' (.of_forall fun _ => thin_nonneg ..) (g := fun δ => C * (thinAt h δ F + δ * size h F)) ?_
    (by simpa using ((t.tendsto am.nef).add ((tendsto_id'.2 nhdsWithin_le_nhds).mul_const (size h F))).const_mul C))
  filter_upwards [Ioo_mem_nhdsGT one_pos] with δ i
  exact thin_le_of (mul_nonneg b.nonneg (gauge_nonneg i.1.le)) fun s u m => by
    grw [(one_mul _).ge.trans (b.loss s i.1.le i.2.le (.refl (convex_smul am.cv i.1.le))), loss_le_thin u m]

theorem convex_wide {n J : ℕ} (nef : IsConvex s.1) (wide : IsConvex (h - J • s).1) (l : n ≤ J := by omega) : IsConvex (h - n • s).1 := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le l; exact convex_add wide (convex_nsmul nef k)

theorem dom_wide (nef : IsConvex s.1) (wide : IsConvex (h - s).1) : Dom (Y.all.rich H) h s := ⟨convex_add (g := h + s) wide (convex_nsmul nef 2), wide⟩

section

variable (k : IsHeart C s ν ρ) (nef : IsConvex s.1)
include k nef

theorem heart_outside (t : IsThick E) (l : ∀ n < C, irreg E ((n + 1) • s) ≤ δ) {J : Finset ℤ} (z : 0 ∉ J) : ∑ j ∈ J, ρ.dim (E⟦j⟧) ≤ C * (C * δ) := by
  refine (sum_congr rfl fun j _ => ρ.dim_iso ((shiftFunctor _ j).mapIso (Shear.twZero rfl E))).ge.trans ((k.outside t (.zero nef) J z).trans ?_)
  gcongr
  exact (sum_le_card_nsmul _ _ δ fun n m => ((hasSum_irreg E _).unique (Robustness.Ranks.hasSum_side ..)).ge.trans (l n (mem_range.1 m))).trans (by simp)

theorem heart_near (t : IsThick E) (l : ∀ n < C, irreg E ((n + 1) • s) ≤ δ) : |ν (Grand.GradedComplexes.hilbert E) - ρ.dim E| ≤ C * (C * δ) := by
  refine le_of_tendsto (Tendsto.sub_const (k.euler t) _).abs ((eventually_ge_atTop {0}).mono fun J m => ?_)
  rw [← add_sum_erase J _ (singleton_subset_iff.1 m), ρ.dim_iso (shiftZero ℤ E)]
  simp only [Int.negOnePow_zero, Units.val_one, Int.cast_one, one_mul, add_sub_cancel_left]
  exact (abs_sum_le_sum_abs ..).trans ((sum_le_sum fun j _ => by simp [abs_of_nonneg]).trans (heart_outside k nef t l (J.notMem_erase 0)))

theorem heart_le (t : IsThick E) (l : ∀ n < C + d + 1, Tests.Mods.row E ((n + 1) • s) ≤ x) : |ν (Grand.GradedComplexes.hilbert E)| ≤ C * (C + d + 1) * x := by
  have a := abs_le.1 (heart_near k nef t fun n _ => (Robustness.Ranks.irreg_le_row ..).trans (l n (by omega)))
  have b := (ρ.dim_iso (Shear.twZero rfl E)).ge.trans ((k.size t (.zero nef)).trans
    (mul_le_mul_of_nonneg_left (sum_le_card_nsmul _ _ x fun n m => (congrArg ENNReal.toReal (ite_eq_left (Large.exists_degrees E.2 _))).ge.trans (l n (by rw [mem_range] at m; omega))) C.cast_nonneg))
  simp only [card_range, nsmul_eq_mul, Nat.cast_add_one] at b
  rw [abs_le]; constructor <;> linarith only [a, b, ρ.dim_nonneg E]

theorem heart_rank {O : Y.Cx H} {i : E ⟶ F} {q : F ⟶ Q} (t : IsTri i q) (v : O ⟶ E) (o : IsThick O) (e : IsThick E) (f : IsThick F)
    (l : ∀ n < C, letI a := (n + 1) • s; irreg O a = 0 ∧ irreg E a ≤ δ ∧ irreg Q a ≤ δ ∧ cokerLen ((rows _ _).map v) a ≤ 2 * δ) :
    |ρ.r (v ≫ i) - ν (Grand.GradedComplexes.hilbert E)| ≤ 5 * (C * (C * δ)) := by
  have a := abs_le.1 (heart_near k nef e (l · · |>.2.1))
  have b := heart_outside k nef (.ext₃ t.isExt e f) (l · · |>.2.2.1) (J := {-1}) (by simp)
  have c := heart_outside k nef ((IsThick.ext₃ (Descent.ext_cone v) o e).shift (-1)) (δ := 3 * δ)
    (fun n m => (irreg_cone (Descent.tri_cone v) _).2.trans (by linarith only [l n m])) (J := {1}) (by simp)
  rw [sum_singleton] at b c; rw [ρ.dim_iso (shiftNegShift _ (1 : ℤ))] at c
  obtain ⟨j, u⟩ := t.inv
  rw [abs_le]; constructor <;>
    linarith only [a, b, c, ρ.exact u, ρ.le_src j, ρ.exact (Descent.tri_cone v), ρ.le_tgt (Descent.toCone v), ρ.sylvester v i, ρ.left v i, ρ.le_tgt v]

end

theorem isTest_extend (k : ∀ Y : X.Over, ∃ ρ : Hall.Angles.RankFn (Y.Cx H), IsHeart C s ν ρ) (nef : IsConvex s.1) (wide : IsConvex (h - (C + d + 1) • s).1) {K : ℝ}
    (dom : Dom (Y.all.rich H) (K • h) g) (κ) : IsTest X (extend ν ∘ₗ shift g) h (C * (C + d + 1) * cost d (1 + K)) 0 κ := by
  refine ⟨⟨by have := cost_twist_constant_pos d (1 + K); positivity, le_rfl⟩, fun Y E _ f _ => ?_⟩
  have cv : IsConvex h.1 := convex_add wide (convex_nsmul nef (C + d + 1))
  rw [value, LinearMap.comp_apply, ← chi_twist, extend_chi, zero_mul, add_zero, mul_assoc _ (cost ..)]
  exact heart_le (k Y).choose_spec nef (f.thick.twist g) fun n _ => (Tests.Mods.row_tw ..).trans_le (row_le (A := Y.all.rich H) cv
    (dom_trans cv ((dom_wide (convex_nsmul nef _) (convex_wide nef wide)).congr (one_smul ℝ h).symm rfl) dom le_rfl rfl) E)

theorem isThick_span (am : IsAmple (Y.all.rich H) h) (E : Y.Sheaf H) (Z) : IsThick (span am E Z).T.A :=
  isThick_of_below am (((constants d).window (isSharp_sharp am)).cut (span am E Z).T.tri.isExt (span am E Z).T.below.mono (span am E Z).T.above) (isThick_sheaf_cx E)

variable (d) in
theorem exists_near_span : ∃ q : ℕ, ∃ Γ ≥ (1 : ℝ), ∀ {P : Type} [Divisors P] {X : Summit.Model P d} {Y : X.Over} {H} (𝔸) [Same (Y.all.axes H) 𝔸] (am : IsAmple (Y.all.rich H) 𝔸.h)
    (E : Y.Sheaf H) {Z : GradedSubmodules E.M} {δ}, (∀ a : Deg H, IsConvex a.1 → IsConvex (q • 𝔸.h - a).1 → submoduleKoszulLength 𝔸.cen 𝔸.h Z a ≤ δ) →
    ∀ a : Deg H, IsConvex a.1 → IsConvex (𝔸.h - a).1 → (span am E Z).Near a (Γ * δ) := by
  obtain ⟨q, D, D0, near⟩ := (exists_near d (d + 2)).choose_spec.2 (constants d).b (constants d).N _ (constants d).one.2
  refine ⟨q + 1, D + 1, by linarith, fun {P _ X Y H} 𝔸 _ am E Z δ reg a p l => ?_⟩
  have le {a : Deg H} (p : IsConvex a.1) (l : IsConvex (𝔸.h - a).1) (j) (k : j ≤ q) : submoduleKoszulLength 𝔸.cen 𝔸.h (GradedSubmodules.map (unit E) Z) (a + j • 𝔸.h) ≤ δ :=
    have p := convex_add p (convex_nsmul am.cv j) rfl
    (koszulDefect_map_le_of_kerLen_eq_zero 𝔸 (fun n => (lens_unit E (convex_add p (convex_nsmul am.cv n) rfl)).1) Z).trans
      (reg _ p (convex_add l (convex_smul am.cv (t := q - j) (by simpa))))
  have zero := le (a := 0) (convex P).Convex.zero_mem (convex_of am.cv)
  have k := (near 𝔸 (span am E Z) ((constants d).window (isSharp_sharp am)) (fun _ => irregularity_sheafComplex_eq_zero E) (by simpa only [zero_add] using zero)).2.2 a p
    (convex_add (g := (d + 2) • 𝔸.h - a) l (convex_nsmul am.cv (d + 1))) (le p l)
  have more : D * δ ≤ (D + 1) * δ := by linarith only [(submoduleKoszulLength_nonneg 𝔸.mem ..).trans (zero 0 q.zero_le)]
  exact ⟨k.1, k.2.trans more, k.3.trans more, k.4.trans more, k.5.trans more⟩

def expectedLiftLength (ν : PolyFun (Deg H) →ₗ[ℝ] ℝ) (h : Deg H) (Z : GradedSubmodules M) (a : Deg H) : ℝ := extend ν (shift a (hilbert h (a + h) Z))

theorem shift_hilbert (am : IsAmple (Y.all.rich H) h) (k : IsSheaf M) (p : IsConvex a.1) (Z : GradedSubmodules M) :
    shift a (hilbert h (a + h) Z) = (span am (k.toSheaf.twist a p) (twist Z a)).T.A.obj.chi := by
  obtain ⟨c, rfl⟩ : ∃ c, c - h = a := ⟨_, add_sub_cancel_right ..⟩
  have (f : Deg H → ℝ) : shift (c - h) (shift (h - c) f) = f := funext fun _ => congrArg f (by module)
  rw [sub_add_cancel, hilbert_eq am k p, this]

set_option maxHeartbeats 800000 in
variable (d C) in
theorem exists_rank : ∃ q : ℕ, ∃ Γ ≥ (0 : ℝ), ∀ {P : Type} [Divisors P] {X : Summit.Model P d} {Y : X.Over} {H} (𝔸) [Same (Y.all.axes H) 𝔸] (am : IsAmple (Y.all.rich H) 𝔸.h)
    (A E : Y.Sheaf H) (u : A.M ⟶ E.M) {Z s δ ν} {ρ : Hall.Angles.RankFn (Y.Cx H)}, IsHeart C s ν ρ → IsConvex s.1 → IsConvex (𝔸.h - C • s).1 → GradedSubmodules.map u ⊤ = Z →
    (∀ a : Deg H, IsConvex a.1 → IsConvex (q • 𝔸.h - a).1 → submoduleKoszulLength 𝔸.cen 𝔸.h Z a ≤ δ) → |ρ.r (homToComplexHom A.cx.2 E.cx.2 u) - extend ν (span am E Z).T.A.obj.chi| ≤ Γ * δ := by
  obtain ⟨q, Γ, one, near⟩ := exists_near_span d
  refine ⟨q, 5 * C * C * Γ, by positivity, fun {P _ X Y H} 𝔸 _ am A E u Z s δ ν ρ k nef wide e reg => ?_⟩
  replace near := near 𝔸 am E reg
  have thick := isThick_span am E Z
  generalize span am E Z = z at near thick ⊢
  subst e
  obtain ⟨v, e, small⟩ := z.exists_factor ((constants d).window (isSharp_sharp am)) (homToComplexHom A.cx.2 E.cx.2 u)
    (Slicing.above.mono (σ := (sharp am).toSlicing) ((isSharp_sharp am).narrow (isFine_twist_of_two_le am (D := ∅) A nofun (constants d).two).1).1)
    (fun n => irregularity_sheafComplex_eq_zero A (convex_nsmul am.cv n)) ((excess_inducedComplexMap ..).1.trans (lens_unit A (convex_nsmul am.cv _)).2.le)
  rw [← e, extend_chi]
  refine (heart_rank k nef z.T.tri v (isThick_sheaf_cx A) thick (isThick_sheaf_cx E) (δ := Γ * δ) fun n l => ?_).trans (by linarith only)
  have n' := near _ (convex_nsmul nef (n + 1)) (convex_wide nef wide)
  exact ⟨irregularity_sheafComplex_eq_zero A (convex_nsmul nef _), n'.sub, n'.quot, small n' (excess_inducedComplexMap ..).2⟩

end FormsAsCovers.Summit.Products.Rough
