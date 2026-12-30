import Gln.GaussianModel.FormsAsCovers.MainTheorem.Products.Slices.Rounding.QuotientResolution
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Products.Slices.Rounding.ChainSpans

noncomputable section
set_option linter.unusedSectionVars false
namespace FormsAsCovers.Summit.Products.Second
open CategoryTheory GaussianFoundations.Laurent QuaternionForms Grand Grand.Limit RamanujanBound Filter Topology Finset Products.Lat Products.Lat.Stage First
open Order.Ideal (principal)

variable {P ι κ : Type} [Divisors P] [Fintype κ] {d : ℕ} [NeZero d] {X : Summit.Model P d} {H : (convex P).Convex} {F : Frame ι X H} {E : Stage F} {g h e : Point} {γ : ℝ}
  {m m' : Mult ι} {K : Rounding F.first} {K' : Rounding F.second} {b : Bounds d} {φ : κ → F.Monomial (Dir.two.by 1)}

def Generating (φ : κ → F.Monomial (Dir.two.by 1)) : Prop := ∀ n Y, Divides Y (fun j => Lat.unit Y ((φ j).1 n)) (F.deg (Dir.two.by 1) n) (F.deg (Dir.two.by 1) n)

variable (F) in
theorem exists_generating : ∃ (κ : Type) (_ : Fintype κ) (φ : κ → F.Monomial (Dir.two.by 1)), Generating φ := by
  obtain ⟨m, q, l⟩ : ∃ m : ℕ, m ≠ 0 ∧ (d + 1 : ℝ) ^ Fintype.card (Fin (F.r₂ + 1)) = m := ⟨(d + 1) ^ Fintype.card (Fin (F.r₂ + 1)), by positivity, by push_cast; rfl⟩
  have := (F.kept (Dir.two.by 1)).nsmul_mem (x := Dir.two.by (m : ℚ≥0)⁻¹) ⟨_, inferInstance, _, fun n j p => (F.second.greatest _ n p).2 ⟨j, rfl⟩,
    fun n Y => (divides_units Y (F.second.greatest _ n)).mono (conv (convex P).Convex.zero_mem (by rw [l]; simp [F.deg_by, smul_smul, q]))⟩ m
  rw [show m • Dir.two.by (m : ℚ≥0)⁻¹ = Dir.two.by 1 by simp [← Pi.single_smul, q, ← Nat.cast_smul_eq_nsmul ℚ≥0, -nsmul_eq_mul]] at this
  obtain ⟨κ, i, φ, a, k⟩ := this
  exact ⟨κ, i, fun j => ⟨(φ · j), (a · j)⟩, k⟩

theorem sits_joint {I J : E.Part} (φ : κ → F.Monomial e) (s : Sits (g + e) I J) : Sits g (joint φ I) (joint φ J) := by
  unfold joint
  induction (univ : Finset κ) using Finset.cons_induction with
  | empty => exact .of_le le_rfl
  | cons p _ _ k => simp only [inf_cons]; exact (s.comap _).inf k

theorem joint_principal (φ : κ → F.Monomial e) (A : E.Sub) : joint φ (principal A) = principal (univ.inf fun j => (E.monomial (some (φ j))).endo.pull A) := by
  rw [apply_inf_eq_inf_comp (fun N : E.Sub => Order.Ideal.principal N) principal_inf Order.Ideal.principal_top]; exact inf_congr rfl fun _ _ => Endo.comap_principal ..

def almostExactnessConstant (d : ℕ) : ℝ := (d + 2) * (d + 1) ^ (d + 2)

theorem almostExactnessConstant_pos : 0 < almostExactnessConstant d := by unfold almostExactnessConstant; positivity

set_option maxHeartbeats 800000 in
set_option backward.isDefEq.respectTransparency false in
theorem outer_le (good : K'.IsGood b) (gen : Generating φ) (high : (d + 1) * K'.ℓ + 2 ≤ h .two) (low : K'.ℓ ≤ g .two) {x : Coordinates E h} {B : E.Sub}
    (calm : ∀ i ≤ d + 2, x.HasSmallPowerHomology (g + i • Dir.two.by K'.e) B γ) : letI r := g + (d + 2) • Dir.two.by K'.e; letI I := principal (K'.rel E ⊔ B.pow _)
    exc r (principal (B.pow _ ⊓ K'.rel E)) (principal (univ.sup fun l => (K'.endo E l).push (B.pow _))) ≤ almostExactnessConstant d * γ ∧ exc r (joint φ I) I ≤ almostExactnessConstant d * γ := by
  obtain ⟨R⟩ := good.resolves B
  have above {t} {r : Point} (l : t ≤ r .two) n : IsConvex (F.deg r n - F.deg (Dir.two.by t) n).1 :=
    conv (F.convex_sub (g := Dir.two.by t) (e := r) (s := 1) (t := 1) (fun i => by cases i <;> simp [l] <;> positivity) n)
  let C n := torsion (R.R n) (F.convex_deg _ n) (conv (above (le_self_add.trans high) n) (by simp only [F.deg_by]; push_cast; module)) (x.mem n)
  have key η (p : 0 < η) : ∀ᶠ n in F.𝒰, ∀ j ≤ d + 1, d ≤ j → ∀ m ≤ 1, ∀ i ≤ d + 1, letI e := F.deg (Dir.two.by K'.e) n
      Rough.submoduleKoszulLength (x.z n ^ (d + 2)) ((d + 2) • F.deg h n) (⊤ : GradedSubmodules (power (GradedSubmodules.quot (B n)) ((R.R n).κ (m + i)))) (F.deg (g + j • Dir.two.by K'.e) n + e - i • e) ≤
        ((d + 1) ^ (d + 2) * K'.q n : ℕ) * ((γ + η) * E.unit n) :=
    ((Set.finite_Iic (d + 2)).eventually_all.2 fun i l => calm i l η p).mono fun n k j a b m c i l => by
      obtain ⟨t, eq⟩ : ∃ t, i + t = j + 1 := ⟨j + 1 - i, by omega⟩
      refine koszulDefect_resolution_term_le (R.R n) (x.pow_mem n) (le_of_eq_of_le (.trans (congrArg _ ?_) (x.koszulLength_top_quotient_eq ..)) (k t (Set.mem_Iic.2 (by omega)))) (by omega)
      simp only [F.deg_add, F.deg_nsmul]; rw [add_assoc, ← succ_nsmul, ← eq]; module
  have unit η n : ((d + 1 : ℕ) + 1) * (((d + 1) ^ (d + 2) * K'.q n : ℕ) * ((γ + η) * E.unit n)) = almostExactnessConstant d * (γ + η) * (K'.on E).unit n := by
    simp only [almostExactnessConstant, good.ν_eq]; push_cast; ring
  refine ⟨Frame.le_of_mul_eta (almostExactnessConstant d + 1) fun η p => le_of_tendsto (tendsto_excess₂ ..) ?_, Frame.le_of_mul_eta (almostExactnessConstant d) fun η p => ?_⟩
  · filter_upwards [key η p, R.kernel (g + d • Dir.two.by K'.e) η p] with n k l
    have : (R.R n).tor (F.deg (g + d • Dir.two.by K'.e) n) ≤ _ := le_of_eq_of_le (congrArg (Rough.ex _) (Submodule.map_top _).symm)
      (((C n).homology_le (m := 0) (k d d.le_succ le_rfl 1 le_rfl)).trans_eq (unit η n))
    rw [succ_nsmul, succ_nsmul, ← add_assoc, ← add_assoc]
    exact l.trans (by linarith [(div_le_iff₀ ((K'.on E).pos n)).2 this])
  have null o : Sits (g + o) (principal R.Z) (principal (K'.rel E ⊔ B.pow _)) :=
    (tendsto_nhds_unique (tendsto_excess₂ ..) (R.null (F.near_deg _) (.of_forall (above (r := g + o) (low.trans le_self_add))))).le
  refine (((sits_joint φ (.of_le (Order.Ideal.principal_le_iff.2 R.le : _ ≤ principal R.Z))).mono le_rfl (inf_comap_le _ R.Z)).excess_le_excess₂ (null _)).trans
    (le_of_tendsto (tendsto_excess₂ ..) ((key η p).mono fun n k => ?_))
  rw [term_eq, div_le_iff₀ ((K'.on E).pos n), ← mul_add, ← unit, succ_nsmul _ (d + 1), ← add_assoc, F.deg_add _ (Dir.two.by K'.e)]
  refine .trans ?_ ((C n).socle_le (m := 0) (k (d + 1) le_rfl d.le_succ 0 zero_le_one))
  generalize F.deg (g + (d + 1) • Dir.two.by K'.e) n = a
  have := ((K'.on E).isTame.plain n).space
  have : Rough.HasLengths (power (GradedSubmodules.quot (B n)) ((R.R n).κ 0)) := inferInstance
  unfold Rough.socle
  refine .trans ?_ (Rough.ex_comap_le ((R.φ n).app (a + F.deg (Dir.two.by K'.e) n)).hom ..)
  refine relLength_mono₂ (fun v m => Submodule.mem_comap.2 ((Submodule.mem_iInf _).2 fun i => ?_)) (le_of_le_of_eq ?_ (R.eq n a).symm)
  · have := act_of_divides (M := (K'.on E).M n) (gen n _) (conv (above (le_add_self.trans high) n) (by simp only [F.deg_by]; push_cast; module)) (x.mem n i) (R.Z n) (w := v)
      fun j => iInf_le (fun j => ((K'.on E).monomial (some (φ j))).endo.pull R.Z) j n _ m
    rw [add_right_comm] at this
    exact ((R.eq n _).le this).imp fun _ e => ⟨trivial, e.trans (Rough.hom_act (R.φ n) _ v)⟩
  · exact Submodule.comap_mono LinearMap.map_le_range

def flipMap (R V α β : Type) [Ring R] [AddCommGroup V] [Module R V] : (α → β → V) →ₗ[R] β → α → V := ⟨⟨fun v i j => v j i, fun _ _ => rfl⟩, fun _ _ => rfl⟩

def turn (A : ((E.pow m).pow m').Sub) : ((E.pow m').pow m).Sub := fun n =>
  ⟨fun a => Submodule.comap (flipMap (E.Y n).Cᵐᵒᵖ ((E.M n).obj a) (Fin (m.q n)) (Fin (m'.q n))) ((A n).1 a), fun _ b x v h => GradedSubmodules.act_mem (A n) h b x⟩

theorem turn_mono : Monotone (turn (E := E) (m := m) (m' := m')) := fun _ _ l n a => Submodule.comap_mono (l n a)

variable (E m m') in
def swap : ((E.pow m).pow m').Sub ≃o ((E.pow m').pow m).Sub := Equiv.toOrderIso ⟨turn, turn, fun _ => rfl, fun _ => rfl⟩ turn_mono turn_mono

theorem excess_principal_swap (g A B) : exc g (principal (swap E m m' A)) (principal (swap E m m' B)) = exc g (principal A) (principal B) := by
  refine tendsto_nhds_unique ((tendsto_excess₂ g (turn A) (turn B)).congr fun n => ?_) (tendsto_excess₂ g A B)
  have := congrArg ENNReal.toReal (Rk.comap_eq (f := flipMap (E.Y n).Cᵐᵒᵖ ((E.M n).obj (F.deg g n)) (Fin (m.q n)) (Fin (m'.q n)))
    (fun v => ⟨fun i j => v j i, rfl⟩) ((A n).1 (F.deg g n)) ((B n).1 (F.deg g n)))
  exact congrArg₂ (· / ·) this (mul_left_comm (m.ν n) (m'.ν n) (E.unit n))

theorem swap_pow (N : (E.pow m).Sub) : swap E m m' (N.pow m') = N.inner m' := funext fun n => GradedSubmodules.ext fun a => Submodule.ext fun v =>
  (Sub.mem_pow m' (N := N) (n := n) (a := a) (v := fun i j => v j i)).trans (Sub.mem_inner (N := N)).symm

theorem swap_push (l A) : swap E m K'.toMult ((K'.endo (E.pow m) l).push A) = ((K'.endo E l).pow m).push (swap E m K'.toMult A) := by
  have k (E : Stage F) n a b v i : ((K'.endo E l).u n).app a b v i = _ := Shifted.matrix_apply (M := E.M n) (a := a) (b := b) _ v i
  have e n a b v i j : ((K'.endo (E.pow m) l).u n).app a b v i j = ((K'.endo E l).u n).app a b (v · j) i :=
    ((congrFun (k (E.pow m) n a b v i) j).trans (Finset.sum_apply ..)).trans (k E n a b (v · j) i).symm
  exact le_antisymm (fun n a _ ⟨v, h, x⟩ => ⟨fun j i => v i j, h, funext₂ fun j i => (e n _ a v i j).symm.trans (congrFun₂ x i j)⟩)
    fun n a _ ⟨v, h, x⟩ => ⟨fun i j => v j i, h, funext₂ fun i j => (e n _ a _ i j).trans (congrFun₂ x j i)⟩

theorem sits_modular {I J : E.Part} (l : J ≤ I) (g R) : Sits g (I ⊓ (J ⊔ R)) (I ⊓ R ⊔ J) := by
  have a := size_mod g I (J ⊔ R); have b := size_mod g (I ⊓ R) J
  rw [← sup_assoc, sup_of_le_left l] at a
  rw [inf_right_comm, inf_of_le_right l] at b
  rw [Sits, excess_eq_size_sub_size_of_le (sup_le (inf_le_inf_left _ le_sup_right) (le_inf l le_sup_left))]; linarith [size_mod g I R, size_mod g J R]

theorem leak_kernel_and_socle_le (good : K'.IsGood b) (gen : Generating φ) (high : (d + 1) * K'.ℓ + 2 ≤ h .two) (low : K'.ℓ ≤ g .two) {x : Coordinates (K.on E) h} {N} (le : K.rel E ≤ N)
    (calm : ∀ i ≤ d + 2, x.HasSmallPowerHomology (g + i • Dir.two.by K'.e) N γ) : letI r := g + (d + 2) • Dir.two.by K'.e; letI I := principal (N.inner K'.toMult) ⊔ (K.both K' E).bot
    imageKernelExcessLeak K' r N ≤ almostExactnessConstant d * γ ∧ exc r (joint φ I) I ≤ almostExactnessConstant d * γ := by
  obtain ⟨u, v⟩ := outer_le good gen high low calm
  have rel : swap E K.toMult K'.toMult (K'.rel (K.on E)) = (K'.rel E).pow _ := by
    rw [Rounding.pow_rel, Rounding.rel, map_finset_sup]; exact sup_congr rfl fun l _ => (swap_push ..).trans (congrArg _ (OrderIso.map_top _))
  have bot : K.rel (K'.on E) ≤ N.inner K'.toMult := (K.inner_rel _).ge.trans (Sub.inner_mono _ _ le)
  rw [joint_principal] at v
  rw [← excess_principal_swap] at u v
  constructor
  · rw [OrderIso.map_inf, swap_pow, rel, principal_inf, map_finset_sup, 
      apply_sup_eq_sup_comp (fun N : (K.on (K'.on E)).Sub => Order.Ideal.principal N) principal_sup Order.Ideal.principal_bot] at u
    simp only [Function.comp_def, swap_push, swap_pow, ← Endo.map_principal] at u
    rw [imageKernelExcessLeak, show (K.both K' E).bot = _ from principal_sup ..]
    exact ((sits_modular (Order.Ideal.principal_le_iff.2 bot) ..).excess_le_excess₂ (.of_le le_rfl)).trans ((excess_sup_sup_le₂ ..).trans (add_le_of_le_of_nonpos u (excess_self₂ ..).le))
  have eq : principal (N.inner K'.toMult) ⊔ (K.both K' E).bot = principal (swap E K.toMult K'.toMult (K'.rel (K.on E) ⊔ N.pow _)) := by
    rw [OrderIso.map_sup, swap_pow, rel]
    exact (principal_sup ..).symm.trans (congrArg _ ((sup_assoc ..).symm.trans (by rw [sup_of_le_left bot, sup_comm])))
  rw [map_finset_inf] at v
  rw [eq, joint_principal]; exact v

end FormsAsCovers.Summit.Products.Second
