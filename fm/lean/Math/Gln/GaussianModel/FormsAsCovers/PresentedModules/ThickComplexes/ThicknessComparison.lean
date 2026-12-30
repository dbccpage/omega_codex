import Gln.GaussianModel.FormsAsCovers.PresentedModules.ThickComplexes.ThickPartAlongDivisor
import Gln.GaussianModel.FormsAsCovers.PresentedModules.ThickComplexes.NarrowSections

set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
noncomputable section
namespace FormsAsCovers.Language.Thick
open CategoryTheory Limits RamanujanBound RamanujanBound.Axes RamanujanBound.Axes.Large Filter Topology Grand.GradedComplexes FormsAsCovers.Tests FormsAsCovers.Tests.Mods Finset FormsAsCovers.Infinity
open RamanujanBound.Descent (cone)

section
variable {G B S : Type} [AddCommGroup G] [Module ℝ G] [DecidableEq G] [Ring B] [SetLike S B] [AddSubgroupClass S B] {𝒜 : G → S} [GradedRing 𝒜] {r : ℕ}
  {𝔸 : Axes 𝒜 r} {R : Type} [Ring R] [BigLength R] {ξ : ℝ → Form 𝒜} {γ : G} (X : 𝔸.Mod R) {N : Narrow 𝒜 𝔸.h}

theorem Narrow.IsThick.sheaf {C : Type*} [Category C] [Abelian C] [SemiLength C] {M : GrMod 𝒜 C} (k : N.IsThick M) (A : Ample 𝔸) {U : C ⥤ ModuleCat.{0} R}
    [U.Additive] [PreservesFiniteLimits U] [PreservesFiniteColimits U] (hU : ∀ X, elen (U.obj X) = .ofReal (len X)) (i : X.obj ≅ (𝔸.of R).obj (M.map U))
    (good : ∀ g ∈ A.nef, 𝔸.Good (M.map U) g) : N.IsThickComplex X := N.of_small A fun g m _ j => (k g).mono fun t k p => by
  replace m := add_mem m (A.nef.smul_mem p.1.le A.mem)
  generalize g + t • 𝔸.h = a at *
  refine sub_eq_zero.2 ((N.injectiveAt_iff ..).1 fun ε p => ?_).symm
  filter_upwards [k.1 ε p, self_mem_nhdsWithin] with δ k d s n
  rw [len_coh, cohomologyLength_congr₂ i, cohomologyLength_of_good₂ (good a m)]
  split_ifs with e
  · have q {V W : C} (f : V ⟶ W) : erank (U.map f) = .ofReal (rank f) :=
      (objectLength_congr ((ModuleCat.imageIsoRange _).symm ≪≫ PreservesImage.iso U f)).trans (hU _)
    rw [e, rank_model i (good a m) (good _ (add_mem m (A.nef.smul_mem (le_of_lt d) A.mem))),
      erank_act (HomologicalComplex.singleObjHomologySelfIso (.up ℤ) 0 (M.map U)), GrMod.map_act, q, hU, ENNReal.toReal_ofReal (len_nonneg _),
      ENNReal.toReal_ofReal (rank_nonneg _)]
    exact k s n
  · exact add_nonneg (rank_nonneg _) p.le

theorem norm_cone_mul (y : Form 𝒜) {a b} (e : a + y.g = b) : ‖cone (mul a b y.x X)‖ = ‖(tw a).obj (res y X)‖ :=
  (exists_support _).choose_spec.2.unique <| (hasSum_tw (res y X) a).congr_fun fun j => sum_congr rfl fun n _ => by
    have i : X.obj ≅ (𝔸.Q R).obj ((𝔸.cech R).obj X.obj.cx) := X.obj.complexIso ≪≫ asIso ((𝔸.Q R).map ((𝔸.toCech R).app _))
    have s := 𝔸.saturated_cech X.obj.cx
    have k (j) : (hrank (mul a b y.x X).hom (n : ℤ) j).toReal = timesRank X y (n • 𝔸.h + a) j :=
      congrArg _ ((hrank_model i (by simp) (by simp [← e, add_assoc]) (s _) (s _) ..).trans (hrank_times s i y.cen ..).symm)
    rw [homologyLength_cone_eq_sub_hrank, homologyLength_restriction, show n • (space r).h = n from nsmul_one n, k, k, hl_down_obj_eq, hl_down_obj_eq, natCast_zsmul, ← e, add_assoc _ a]

theorem norm_res_le (y z : Form 𝒜) : ‖res y X‖ ≤ ‖res (y * z) X‖ + ‖(tw (-z.g)).obj (res (y * z) X)‖ := by
  refine hasSum_le (fun j => ?_) (exists_support _).choose_spec.2 ((exists_support _).choose_spec.2.add (hasSum_tw ..))
  refine (sum_le_sum fun n _ => ?_).trans_eq sum_add_distrib
  generalize n • 𝔸.h = a
  have d : a + -z.g + (y * z).g = a + y.g := show _ + (y.g + z.g) = _ by abel
  have le (j) : timesRank X (y * z) a j ≤ timesRank X y a j ∧ timesRank X (y * z) (a + -z.g) j ≤ timesRank X y a j := by
    obtain ⟨M, -, e⟩ := exists_module X.obj j
    constructor <;> refine ENNReal.toReal_mono (ne_top_of_le_ne_top (cohomologyLength_ne_top₂ X.2 a j) (hrank_le_src ..)) ?_ <;> rw [e, e]
    · exact (congrArg erank ((M.act_comp (a := a) (b := a + y.g) (by simpa using y.mem) _ z.x).trans (congrArg _ (z.central y.x)))).ge.trans
        (imageLength_comp_le_left ..)
    rw [d]
    exact (congrArg erank (M.act_comp (a := a + -z.g) (b := a) (by simpa using z.mem) _ y.x)).ge.trans (imageLength_comp_le_right ..)
  have := (timesRank_le X (y * z) a j).2
  rw [homologyLength_restriction, homologyLength_restriction, homologyLength_restriction, d]
  linarith [(le j).2, (le (j + 1)).1, (timesRank_le X (y * z) (a + -z.g) (j + 1)).1]

variable {X} in
theorem Narrow.IsThickComplex.thick [NeZero r] (k : N.IsThickComplex X) (A : Ample 𝔸) (h : IsPowers ξ γ) {c : ℝ} (pos : 0 < c)
    (div : ∀ δ > 0, ∃ z : Form 𝒜, z.g = δ • (𝔸.h - c • γ) ∧ (ξ (c * δ) * z).x ∈ N.sec δ) : Thickness.Thick ξ X := h.thick_of_frequently X A fun _ p => by
  obtain ⟨ε, p, l⟩ := exists_pos_mul_lt p (3 * (1 + 2 ^ twistCostConstant r))
  obtain ⟨t, b, f⟩ := (((eventually_tw R 𝔸.h A).eventually_nhds.filter_mono ((inf_le_left : generic ≤ _).trans nhdsWithin_le_nhds)).and
    ((k.small 0 p).filter_mono inf_le_right)).exists
  refine (TendstoNhdsWithinIoi.const_mul pos (tendsto_id (x := 𝓝[>] (0 : ℝ))) |>.mono_right (by rw [mul_zero])).frequently ?_
  refine (((nhdsGT_basis 0).frequently_iff.2 f).and_eventually (eventually_mem_nhdsWithin.and (nhdsWithin_le_nhds
    ((((continuous_sub_left t).tendsto' 0 t (sub_zero t)).eventually b).and (eventually_tw R (-(𝔸.h - c • γ)) A))))).mono fun δ ⟨f, d, b, b'⟩ => ?_
  obtain ⟨z, e, m⟩ := div δ d
  have u := norm_res_le X (ξ (c * δ)) z
  have v := (norm_cone_mul X (ξ (c * δ) * z) (show _ + ((ξ _).g + z.g) = _ by rw [h.deg, e]; module)).ge.trans (f _ m)
  rw [e, ← smul_neg] at u
  rw [zero_add] at v
  change ‖res (ξ (c * δ)) X‖ ≤ _
  generalize res (ξ (c * δ) * z) X = Y at u v
  linear_combination u + (b' Y).1 + (1 + 2 ^ twistCostConstant r) * ((b Y).2 + 2 ^ twistCostConstant r * v) + 2 ^ twistCostConstant r * l
end

open GaussianFoundations GaussianFoundations.Laurent FormsAsCovers.Labels.Koszul
variable {P K : Type} {d : ℕ}

theorem thick_along [NeZero d] {A R : Type} [Ring A] [MulSemiringAction Laurent.Sym A] [Nominal A] [Ring R] [BigLength R] {Y : Tests.Space P}
    {F : Filtration Y d A} {H : Y.Convex} {swaps : HasSwaps F} {comm : ∀ {S} {a b : A}, Lies S a → Lies Sᶜ b → Commute a b} {unit} {X : (F.axes H).Mod R}
    (k : (narrow H swaps comm unit).IsThickComplex X) (scalar : ∀ U ∈ Y.Convex, ∃ s : Subring.center A, s.1 ∈ F.sec U ∧ IsUnit s.1) {γ : Y.under H} (p : 0 ≤ γ.1) :
    Thickness.Thick (fun δ => (F.cox H).form (δ • γ)) X := by
  obtain ⟨n, pos, nef⟩ := (F.cox H).toAmple.exists_small γ
  refine k.thick (F.cox H).toAmple (isPowers_form _ p) (c := (n : ℝ)⁻¹) (by positivity) fun δ q => ?_
  obtain ⟨s, m, u⟩ := scalar _ ((F.cox H).nef.smul_mem q.le nef)
  have e : 0 ≤ (F.cox H).ord (((n : ℝ)⁻¹ * δ) • γ) := smul_nonneg (by positivity) p
  have sum : ((n : ℝ)⁻¹ * δ) • γ + δ • (Y.polar H - (n : ℝ)⁻¹ • γ) = δ • Y.polar H := by module
  refine ⟨.of (F.cen (δ • (Y.polar H - (n : ℝ)⁻¹ • γ)) s) (Filtration.of_mem ..), rfl, 1 * s, ⟨sum ▸ F.mul (F.one e) m, by simpa⟩, ?_⟩
  exact (Filtration.of_mul (F.one e) m sum).trans (congrArg (· * _) (ite_eq_left e).symm)

variable [OpField K] (T : Tower K d P)

theorem exists_scalar : ∀ U ∈ T.space.Convex, ∃ s : Subring.center T.Ring, s.1 ∈ T.sec U ∧ IsUnit s.1 := fun _ ⟨Q, q⟩ => by
  have k (n : ℕ) : ∃ φ, ∀ v : Grand.Val (T.E n), v φ ≤ Q n v := let ⟨_, ⟨φ, m⟩, e⟩ := T.polytope q n; ⟨φ, fun v => e ▸ Finset.le_sup' v m⟩
  choose φ l using k
  exact ⟨Tower.scalar fun n => Sec.cenUnit _ (φ n), (Tower.mem_sec q).2 (.of_mem fun n => (T.X n).unit_mem (l n)),
    Pi.isUnit_iff.2 fun n => (T.X n).unit.val_isUnit (φ n)⟩

variable {T} [Algebra ℚ K] [NeZero d] {R : Type} [Ring R] [BigLength R]

theorem along_tower {H} {X : (T.whole.axes H).Mod R} (k : (ofTower T H).IsThickComplex X) {γ : Space.under H} (p : 0 ≤ γ.1) :
    Thickness.Thick (fun δ => (T.whole.cox H).form (δ • γ)) X := thick_along k (exists_scalar T) p

theorem along_large {H} {X : ((large ℕ T).axes H).Mod R} (k : (ofLarge T H).IsThickComplex X) {γ : Space.under H} (p : 0 ≤ γ.1) :
    Thickness.Thick (fun δ => ((large ℕ T).cox H).form (δ • γ)) X := thick_along k (fun _ m => by
  choose s m u using fun i => exists_scalar T _ (m i)
  exact ⟨⟨(s ·), Subring.mem_center_iff.2 fun x => funext fun i => Subring.mem_center_iff.1 (s i).2 (x i)⟩, fun i _ => m i, Pi.isUnit_iff.2 u⟩) p

end FormsAsCovers.Language.Thick
