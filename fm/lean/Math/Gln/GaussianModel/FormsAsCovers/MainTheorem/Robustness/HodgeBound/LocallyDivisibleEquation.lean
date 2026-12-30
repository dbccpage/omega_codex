import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.Hodge.Main
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Boundary.NarrowDenominators.DenominatorBound

set_option backward.isDefEq.respectTransparency false

noncomputable section

namespace FormsAsCovers.Summit.Robustness.Hodge
open CategoryTheory Limits Real RamanujanBound RamanujanBound.Axes RamanujanBound.Axes.Large RamanujanBound.Slicing Grand.GradedComplexes FormsAsCovers.Bound.Layers Finset FormsAsCovers.Language Transport
open FormsAsCovers.Boundary.Hodge (mulBy rank_slice)
open FormsAsCovers.Tests.Mods (row)
open FormsAsCovers.Shear (tw)
open scoped ENNReal

variable {G B S : Type} [AddCommGroup G] [DecidableEq G] [Ring B] [SetLike S B] [AddSubgroupClass S B] {𝒜 : G → S} [GradedRing 𝒜] {r : ℕ}
  {𝔸 : Axes 𝒜 r} {R : Type} [Ring R] [BigLength R]

open Language.Thick (coh actNat rank_model) in
theorem rank_le_of_charts {n : ℕ} {β : Fin (r + 1) → B} {a b : G} {y ρ : B} (cross : ∀ i j, 𝔸.x i ^ n * β j = 𝔸.x j ^ n * β i) (m : y ∈ 𝒜 (b - a))
    (cen : ∀ s, Commute y s) (eq : ∀ i, β i * y = 𝔸.x i ^ n * ρ) (a' j) (X : 𝔸.Mod R) : rank ((coh j X).act a' b ρ) ≤ len ((coh j X).obj a) := by
  obtain ⟨J, ⟨iso⟩⟩ : ∃ J, Nonempty (X.obj ≅ (𝔸.Q R).obj ((𝔸.cech R).obj J)) := ⟨_, ⟨X.obj.complexIso ≪≫ asIso ((𝔸.Q R).map ((𝔸.toCech R).app _))⟩⟩
  choose f e using exists_cech_quotient cross J
  have model a b := rank_model (a := a) (b := b) iso (𝔸.saturated_cech _ _) (𝔸.saturated_cech _ _)
  let K := (𝔸.cech R).obj J
  let act (a b x) := ((actNat 𝒜 R a b x).mapHomologicalComplex _).app K
  let φ (a b) : (part 𝒜 R a).obj K ⟶ (part 𝒜 R b).obj K := ⟨f a b, fun j k _ => cech_ext n fun i => by
    change (_ ≫ (K.d j k).app b) ≫ _ = ((K.d j k).app a ≫ _) ≫ _
    rw [Category.assoc, Category.assoc, e, ← (K.d j k).comm, ← (K.d j k).comm]; exact (reassoc_of% (e a b j i)) _⟩
  have right : φ a' a ≫ act a b y = act a' b ρ := HomologicalComplex.hom_ext _ _ fun j => cech_ext n fun i => by
    change (f a' a j ≫ (K.X j).act a b y) ≫ _ = (K.X j).act a' b ρ ≫ _
    rw [Category.assoc, GrMod.act_comp _ m, ← (cen _).eq, ← GrMod.act_comp _ (pow_mem_step i a), reassoc_of% (e a' a j i), GrMod.act_comp' _ (by simpa using m),
      GrMod.act_comp' _ (pow_mem_step i _), (cen _).eq, eq]
  have same (a b x) : erank ((K.homology j).act a b x) = erank (HomologicalComplex.homologyMap (act a b x) j) :=
    (congrArg erank (NatTrans.app_homology (actNat 𝒜 R a b x) (K.sc j))).trans (by rw [imageLength_epi_comp, imageLength_comp_mono]; rfl)
  have fin : erank ((K.homology j).act a b y) ≠ ⊤ := ne_top_of_le_ne_top (Large.cohomologyLength_ne_top₂ X.2 a j)
    ((imageLength_le_src _).trans ((Large.cohomologyLength_congr₂ iso a j).trans ((Large.cohomologyLength_of_saturated₂ (𝔸.saturated_cech _ _) j).trans (objectLength_congr ((K.sc j).mapHomologyIso (GrMod.eval 𝒜 _ a))))).ge)
  have q : rank ((coh j X).act a' b ρ) ≤ rank ((coh j X).act a b y) := by
    rw [model, model]; exact ENNReal.toReal_mono fin (by rw [same, same, ← right, HomologicalComplex.homologyMap_comp]; exact imageLength_comp_le_right ..)
  exact q.trans (rank_le_src _)

open Language.Thick (coh rank_model) in
theorem hrank_eq (y : Form 𝒜) (M : 𝔸.Mod R) (a j) : hrank (M.obj.times y.cen y.g) a j = .ofReal (rank ((coh j M).act a (a + y.g) y.x)) := by
  obtain ⟨K, s, ⟨i⟩⟩ := M.obj.exists_saturated
  refine (ENNReal.ofReal_toReal (ne_top_of_le_ne_top (Large.cohomologyLength_ne_top₂ M.2 a j) (hrank_le_src ..))).symm.trans ?_
  rw [rank_model i (s _) (s _), hrank_times s i]

variable [NeZero r] {y : Form 𝒜}

section
open RamanujanBound.Lines FormsAsCovers.Boundary.Hodge
variable (𝔸' : Axes 𝒜 r) [Same 𝔸 𝔸']

theorem sum_ranks_le_of {m : NNReal} (J : Finset ℤ) (M : 𝔸.Mod R)
    (bound : ∀ k ∈ range (factors r), ∀ n ∈ range (reach r + 1), ∑' j, hrank (M.obj.times y.cen y.g) (n • 𝔸'.h + k • y.g) j ≤ .ofReal m) :
    ∑ j ∈ J, rankAt ((scale r).lines R) (j * (π / 4) - 3 * π / 8) ((sight 𝔸').map (mulBy (y ^ factors r) M)) ≤
      ghostCostConstant r * ∑ k ∈ range (factors r), ∑ n ∈ range (reach r + 1), (m : ℝ) := by
  have zero : (scale r).b₀ = 0 := rfl
  let c := #(box r 0) * (exists_hrank_up_le r).choose
  have each (j : ℤ) := (FormsAsCovers.Boundary.Hodge.exists_ghost (scale r) rfl).choose_spec.choose_spec (fun k => (sight 𝔸').map (mulBy (y ^ k) M))
    (fun k j => c * ∑ n ∈ range (reach r + 1), hrank (M.obj.times y.cen y.g) (n • 𝔸'.h + k • y.g) j) (fun k => by
      obtain ⟨e, h⟩ := exists_times_mul (y ^ k) y M.obj
      rw [pow_succ]
      refine ⟨(sight 𝔸').map (ObjectProperty.homMk ((𝔸.twist R _).map (M.obj.times y.cen y.g) ≫ e.hom)), ?_, fun j => ?_⟩
      · rw [← Functor.map_comp]; exact congrArg _ (ObjectProperty.hom_ext _ (h.trans (Category.assoc ..)).symm)
      rw [Nat.cast_mul, mul_assoc, ← nsmul_eq_mul]
      refine sum_le_card_nsmul _ _ _ fun a m => (hrank_U_le (𝔸 := 𝔸') (scale r) _ (.inl zero.symm) m j).trans (mul_le_mul_right ?_ _)
      rw [Int.Icc_eq_finset_map, sum_map]
      refine (sum_le_sum fun n m => ?_).trans (sum_le_sum_of_subset (range_mono (by unfold reach; omega)))
      refine (Same.hrank_large (𝔸 := 𝔸) ..).trans_le <| ((hrank_comp_le_left ..).trans_eq (hrank_twist ..)).trans_eq ?_
      simp [zero]) (j * (π / 4) - 3 * π / 8) (j / 4) <| by
      have a : (4 * (j / 4 : ℤ) : ℝ) ≤ j := mod_cast (by omega)
      have b : (j : ℝ) ≤ 4 * (j / 4 : ℤ) + 3 := mod_cast (by omega)
      rw [abs_le]; constructor <;> nlinarith [pi_pos]
  have z : 0 ≤ ∑ k ∈ range (factors r), ∑ n ∈ range (reach r + 1), (m : ℝ) := sum_nonneg fun _ _ => sum_nonneg fun _ _ => m.coe_nonneg
  rw [← ENNReal.ofReal_le_ofReal_iff (by positivity), ENNReal.ofReal_sum_of_nonneg fun _ _ => rankAt_nonneg .., ENNReal.ofReal_mul (by positivity),
    ENNReal.ofReal_natCast, ENNReal.ofReal_sum_of_nonneg fun _ _ => sum_nonneg fun _ _ => m.coe_nonneg]
  refine (sum_le_sum fun j _ => each j).trans ?_
  rw [ghostCostConstant, Nat.cast_mul (_ * c), Nat.cast_mul _ c]
  simp only [← mul_sum, mul_assoc]
  rw [sum_comm, mul_sum _ _ ((4 : ℕ) : ℝ≥0∞)]
  refine mul_le_mul_right (mul_le_mul_right (sum_le_sum fun k hk => ?_) _) _
  rw [sum_comm, ENNReal.ofReal_sum_of_nonneg fun _ _ => m.coe_nonneg, mul_sum]
  refine sum_le_sum fun n hn => le_trans (le_of_eq (sum_congr rfl fun j _ => congrArg _ (by unfold factors; ring))) ((sum_quarter _ J (factors r - k - 2)).trans ?_)
  exact mul_le_mul_right (bound k hk n hn) _

end

variable [Module ℝ G] {A : Rich 𝔸} {h : G} [Algebra ℚ R]

theorem exists_split_of {m : NNReal} (am : IsAmple A h) (small : Dom A h (factors r • y.g)) (E : 𝔸.Mod R)
    (bound : ∀ k ∈ range (factors r), ∀ n ∈ range (reach r + 1), ∑' j, hrank (E.obj.times y.cen y.g) (n • h + k • y.g) j ≤ .ofReal m) :
    ∃ I N, IsSplit A h h ((1 + imageCostMassFactor r) * sliceCostConst r) (y ^ factors r) E I N ∧
      size h I ≤ (scale r).C * (6 * (ghostCostConstant r * ∑ k ∈ range (factors r), ∑ n ∈ range (reach r + 1), (m : ℝ))) := by
  obtain ⟨σ, f⟩ := exists_plain (𝔸' := am.axes) R am
  obtain ⟨J, quarters⟩ := exists_quarterKernelsImages σ E
  have mass := quarters σ.mass (fun _ => σ.mass_zero) (fun _ => σ.mass_iso) fun _ => σ.mass_cuts
  choose I N ext i n kills under le using fun k : ℤ => f.exists_kernel (y := y ^ factors r) small (σ.between_slice (k * (π / 4)) _ E)
  replace i k := (i k).trans (f.like_slice ..)
  replace n k := (n k).trans (f.like_slice ..)
  obtain ⟨I', li, -, si, ti⟩ := exists_sum J i
  obtain ⟨N', ln, k, sn, tn⟩ := exists_sum J n
  have := (under 0).1; have := (f.under_slice 0 E).1; have := (scale r).one_le_C
  have key {X : ℤ → 𝔸.Mod R} {Y} (s : ∀ μ, Rate.Fast.IsSemi μ → μ Y ≤ ∑ i ∈ J, μ (X i)) (l : ∀ μ, Rate.Fast.IsSemi μ → ∀ k, μ (X k) ≤ μ (quarter σ k E) + μ (I k)) :
      Under A h ((1 + imageCostMassFactor r) * sliceCostConst r) Y E := ⟨by positivity, fun μ m => by
    grw [mul_assoc, ← f.sum_le m mass, s μ m.semi, mul_sum]
    exact sum_le_sum fun k _ => by grw [l μ m.semi, (under k).2 m, one_add_mul]⟩
  refine ⟨I', N', ⟨li, ln, key si fun _ m _ => le_add_of_nonneg_left (m.nonneg _), key sn fun _ m k => m.le₁ (ext k), k _ kills, fun t a => ?_⟩, ?_⟩
  · rw [quarters t (fun _ => a.zero) (fun _ => a.iso) fun _ c => a c.1 (f.like_lo ..) (f.like_lo ..) (f.like_slice ..), ti t a, tn t a, add_comm, ← sum_add_distrib]
    exact sum_congr rfl fun k _ => a (ext k) (n k) (f.like_slice ..) (i k)
  have low : σ.Lowers σ.toSlicing (tw 𝔸 R (y ^ factors r).g).obj (π / 8) := ((f.turns small).mono (by linarith [two_le_pi])).above
  have ranks := sum_ranks_le_of am.axes J E bound
  rw [IsAmple.axes_h] at le
  grw [si _ (isSize_size h).1, ← ranks, mul_sum, mul_sum]
  exact sum_le_sum fun k _ => by grw [le, rank_slice f.sees low (y := mulBy (y ^ factors r)) fun _ => ObjectProperty.hom_ext _ (comp_times _)]

end FormsAsCovers.Summit.Robustness.Hodge
