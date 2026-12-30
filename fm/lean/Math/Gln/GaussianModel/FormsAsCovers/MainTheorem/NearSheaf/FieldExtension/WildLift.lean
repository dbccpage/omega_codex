import Gln.GaussianModel.FormsAsCovers.MainTheorem.NearSheaf.FieldExtension.NearlyExactLift
import Gln.GaussianModel.FormsAsCovers.MainTheorem.NearSheaf.FieldExtension.HallQuotient

set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false

noncomputable section

namespace FormsAsCovers.Summit.Near.Copy

open CategoryTheory Limits RamanujanBound RamanujanBound.Axes Real FormsAsCovers.Hall
open Grand (FineAxes)
open Grand.Lift (Values)
open FormsAsCovers.Near.Lift (Frame DeformedStability)
open scoped ModuleCat.Algebra

variable {G B S R A : Type} [AddCommGroup G] [DecidableEq G] [Ring B] [SetLike S B] [AddSubgroupClass S B] {𝒜 : G → S} [GradedRing 𝒜] {r : ℕ} [NeZero r] {𝔸 : Axes 𝒜 r}
  [FineAxes 𝔸] [Ring R] [Algebra ℚ R] [BigLength R] [Ring A] {𝔽 : Frame A 𝔸} {s : Scale r} {ν} (D : DeformedStability 𝔽 R s ν)

def IsNice : ObjectProperty (GrMod 𝒜 (ModuleCat.{0} R)) := fun M => (∀ n : ℕ, 𝔸.Good M (n • 𝔸.h)) ∧ ∃ fin, D.Q ⟨(𝔸.of R).obj M, fin⟩

abbrev Nice := (IsNice D).FullSubcategory

attribute [local instance] Abelian.hasFiniteBiproducts

abbrev niceToComplex : Nice D ⥤ D.Q.FullSubcategory := D.Q.lift ((isFin _).lift ((IsNice D).ι ⋙ 𝔸.of R) (·.2.2.1)) (·.2.2.2)

instance : HasFiniteBiproducts (Nice D) := ⟨fun _ => ⟨fun M => by
  let e := (D.Q.ι ⋙ (isFin _).ι).mapBiproduct ((niceToComplex D).obj ∘ M) ≪≫ ((𝔸.of R).mapBiproduct (M · |>.obj)).symm
  let N : Nice D := ⟨⨁ (M · |>.obj), fun n => 𝔸.good_biproduct (M · |>.2.1 n), (⨁ (niceToComplex D).obj ∘ M).1.2.of_iso e,
    D.Q.prop_of_iso ((isFin _).isoMk e) (⨁ (niceToComplex D).obj ∘ M).2⟩
  exact hasBiproduct_of_total ⟨N, fun i => ObjectProperty.homMk (biproduct.π _ i), fun i => ObjectProperty.homMk (biproduct.ι (M · |>.obj) i), fun i j =>
    ObjectProperty.hom_ext _ (by obtain rfl | z := eq_or_ne i j <;> simp [*])⟩ ((IsNice D).ι.map_injective (((IsNice D).ι.map_sum ..).trans biproduct.total))⟩⟩

instance : HasBinaryBiproducts (Nice D) := hasBinaryBiproducts_of_finite_biproducts _

abbrev heart := niceToComplex D ⋙ about D.τ 0

variable {D} {M N Q N' Q' : Nice D}

abbrev hrk (f : M ⟶ N) : ℝ := rank ((heart D).map f)

theorem homologyLength_niceToComplex (M : Nice D) (n : ℕ) (j) : ((niceToComplex D).obj M).obj.obj.hl (n • 𝔸.h) j = if j = 0 then elen (M.obj.obj (n • 𝔸.h)) else 0 := Large.cohomologyLength_of_good₂ (M.2.1 n) j

theorem hrank_eq (f : M ⟶ N) (n : ℕ) : Large.hrank ((niceToComplex D).map f).hom.hom (n • 𝔸.h) 0 = erank (f.hom.app (n • 𝔸.h)) :=
  have := (𝔸.good_iff.1 (M.2.1 n)).1; have := (𝔸.good_iff.1 (N.2.1 n)).1; Large.hrank_of_map_eq_imageLength f.hom _

theorem between (M : Nice D) : D.τ.Between (0 - π / 2) (0 + π / 2) ((niceToComplex D).obj M) := D.between fun n _ j z => (homologyLength_niceToComplex M n j).trans (ite_eq_right z)

theorem len_heart (M : Nice D) : len ((heart D).obj M) = D.τ.proj 0 ((niceToComplex D).obj M) := (len_about ..).trans (D.τ.rk_eq_proj (between M))

theorem rank_eq_len_of_injective (f : M ⟶ N) (h : ∀ a, Function.Injective (f.hom.app a)) : hrk f = len ((heart D).obj M) := by
  obtain ⟨C, g, t⟩ := IsTri.cone ((niceToComplex D).map f)
  obtain ⟨e, k⟩ := t.inv
  obtain ⟨_, l⟩ := k.inv
  have b := D.between (X := C) fun n _ j z => by
    have x := Large.cohomologyLength_eq_hrank_add (FinPart.isTri_iff.1 (k.map D.Q.ι)) (n • 𝔸.h) (j + 1)
    have y := Large.cohomologyLength_eq_hrank_add (FinPart.isTri_iff.1 (l.map D.Q.ι)) (n • 𝔸.h) (j + 1)
    have shift (X : D.Q.FullSubcategory) : (D.Q.ι.obj (X⟦(-1 : ℤ)⟧)).obj.hl (n • 𝔸.h) (j + 1) = X.obj.obj.hl (n • 𝔸.h) j :=
      (Large.cohomologyLength_congr₂ (((D.Q.ι ⋙ (isFin _).ι).commShiftIso (-1 : ℤ)).app X) ..).trans (by simp)
    refine le_zero_iff.1 (((shift C).symm.trans y).trans_le ?_)
    grw [Large.hrank_le_src, shift, homologyLength_niceToComplex, ite_eq_right z, zero_add]
    by_cases o : j + 1 = 0
    · have := (ModuleCat.mono_iff_injective _).2 (h (n • 𝔸.h))
      rw [o] at x ⊢
      exact (ENNReal.add_le_add_iff_right (hrank_ne_top (D.Q.ι.map ((niceToComplex D).map f)) (n • 𝔸.h) 0)).1 (x.symm.trans ((homologyLength_niceToComplex M n 0).trans
        (((zero_add _).trans ((hrank_eq f n).trans (imageLength_of_mono _))).symm))).le
    exact le_self_add.trans (x.symm.trans ((homologyLength_niceToComplex ..).trans (ite_eq_right o))).le
  have x := len_of_isTri (about D.τ 0) k
  have y := rank_le_src ((about D.τ 0).map e)
  rw [len_about, D.τ.rk_of_above (b.above.shift (θ := π / 2) (-1))] at y
  exact (rank_le_src _).antisymm (x.le.trans (add_le_of_nonpos_left y))

theorem rank_biprod_desc₂ {i : M ⟶ N} {q : N ⟶ Q} (inj : ∀ a, Function.Injective (i.hom.app a)) (z : i ≫ q = 0) (sum : len ((heart D).obj N) = len ((heart D).obj M) + hrk q)
    (f : N' ⟶ N) : hrk (biprod.desc f i) = len ((heart D).obj M) + hrk (f ≫ q) := by
  have a := rank_frobenius ((heart D).map biprod.inr) ((heart D).map (biprod.desc f i)) ((heart D).map q)
  have b := rank_sylvester ((heart D).map (biprod.desc f i)) ((heart D).map q)
  have e : hrk (biprod.desc f i ≫ q) = hrk (f ≫ q) := by rw [show biprod.desc f i ≫ q = biprod.fst ≫ f ≫ q from biprod.hom_ext' _ _ (by simp) (by simp [z]), hrk, Functor.map_comp, rank_epi_comp]
  simp only [← Functor.map_comp, biprod.inr_desc, biprod.inr_desc_assoc, z, Functor.map_zero, rank_zero] at a b
  linarith [rank_eq_len_of_injective i inj]

variable (s) in
abbrev Window := Fin (s.b₁.toNat + 1)

theorem erank_rows (f : M ⟶ N) : moduleLength R (LinearMap.piMap fun n : Window s => (f.hom.app (n.1 • 𝔸.h)).hom).range =
    ∑ n : Window s, Large.hrank ((niceToComplex D).map f).hom.hom (n.1 • 𝔸.h) 0 := by
  rw [show LinearMap.range _ = .pi .univ fun n : Window s => (f.hom.app (n.1 • 𝔸.h)).hom.range from SetLike.ext' (Set.range_piMap _),
    FormsAsCovers.Near.Lift.mlen_pi_eq_sum .univ _ (by simp)]
  exact Finset.sum_congr rfl fun n _ => (hrank_eq f n).symm

variable (D) in
abbrev rows : Nice D ⥤ (BigLength.finite R).FullSubcategory where
  obj M := ⟨.of R (∀ n : Window s, M.obj.obj (n.1 • 𝔸.h)), (imageLength_id _).symm.trans_lt ((erank_rows (𝟙 M)).trans_lt (ENNReal.sum_lt_top.2 fun _ _ => (hrank_ne_top _ _ _).lt_top))⟩
  map f := ObjectProperty.homMk (ModuleCat.ofHom (.piMap fun n : Window s => (f.hom.app (n.1 • 𝔸.h)).hom))

instance : (rows D).Additive := ⟨rfl⟩

theorem sum_window {α} [AddCommMonoid α] (b : s.b₀ = 0) (f : G → α) : ∑ n ∈ .Icc s.b₀ s.b₁, f (n • 𝔸.h) = ∑ n : Window s, f (n.1 • 𝔸.h) := by
  have : 0 ≤ s.b₁ := by rw [Scale.b₁, b]; positivity
  rw [Fin.sum_univ_eq_sum_range fun n => f (n • 𝔸.h)]
  exact (Finset.sum_bij (fun (n : ℕ) _ => (n : ℤ)) (by grind) (by simp) (fun n _ => ⟨n.toNat, by grind, by grind⟩) (by simp)).symm

theorem rank_rows (f : M ⟶ N) : rank ((rows D).map f) = rowRank s ((niceToComplex D).map f).hom :=
  (BigLength.rank_eq _).trans ((congrArg _ (erank_rows f)).trans ((ENNReal.toReal_sum fun _ _ => hrank_ne_top _ _ _).trans
    (sum_window D.b₀ fun a => (Large.hrank ((niceToComplex D).map f).hom.hom a 0).toReal).symm))

variable (s) in
def share : ℝ := (2 * cost s + 1)⁻¹

theorem share_pos : 0 < share s := by have := cost_lift_constant_nonneg s; unfold share; positivity

theorem hall (a : M ⟶ N) (b : M ⟶ Q) : share s * len (cokernel (subformula (heart D) a b)) ≤ len (cokernel (subformula (rows D) a b)) := by
  have := formula_le D (V := (niceToComplex D).obj N) (by
    rw [Large.hsum, sum_window D.b₀ fun a => ∑' j : Set.Ioi (0 : ℤ), ((niceToComplex D).obj N).obj.obj.hl a j]
    exact Finset.sum_eq_zero fun n _ => ENNReal.tsum_eq_zero.2 fun j => (homologyLength_niceToComplex ..).trans (ite_eq_right j.2.ne')) ((niceToComplex D).map a) ((niceToComplex D).map b)
    ((niceToComplex D).map (biprod.inl : _ ⟶ N ⊞ Q)) ((niceToComplex D).map biprod.inr)
  have e : (niceToComplex D).map (biprod.lift a b) = (niceToComplex D).map a ≫ (niceToComplex D).map biprod.inl + (niceToComplex D).map b ≫ (niceToComplex D).map biprod.inr := by
    rw [biprod.lift_eq, (niceToComplex D).map_add, (niceToComplex D).map_comp, (niceToComplex D).map_comp]
  have x := rank_rows (biprod.lift a b)
  have y := rank_rows (𝟙 N)
  rw [e] at x; rw [(niceToComplex D).map_id, (rows D).map_id, rank_id] at y
  have k := len_nonneg (cokernel (subformula (rows D) a b))
  rw [share, inv_mul_le_iff₀ (by linarith [cost_lift_constant_nonneg s])]
  refine le_trans this (le_trans (le_of_eq (congrArg _ ?_)) (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) k))
  rw [len_cokernel, rank_subformula, x, y, rank_rows b, sub_sub_eq_add_sub]; rfl

theorem rank_eq_len_of_surjective (f : M ⟶ N) (h : ∀ a, Function.Surjective (f.hom.app a)) : hrk f = len ((heart D).obj N) := by
  have : Epi ((rows D).map f) := (BigLength.finite R).ι.epi_of_epi_map ((ModuleCat.epi_iff_surjective _).2 (.piMap fun _ => h _))
  have : IsIso (kernel.ι ((rows D).map (0 : M ⟶ M))) := kernel.ι_of_zero ((rows D).map_zero ..)
  have := hall f (0 : M ⟶ M)
  rw [len_cokernel, len_cokernel, rank_of_epi (subformula (rows D) f _), sub_self] at this
  exact (rank_le_tgt _).antisymm ((sub_nonpos.1 (nonpos_of_mul_nonpos_right this share_pos)).trans (rank_comp_le_right ..))

theorem exists_wild {W : Values} {D : DeformedStability 𝔽 W.R s ν} {I : Type} (M : I → Nice D) (p : ∀ i, ((rows D).obj (M i)).obj →ₗ[W.R] W.V) :
    ∃ (g : Grows W) (Z : I → g.next.Sub), (∀ i, Z i ≤ g.sub (p i).range) ∧ ∀ i j (f : M i ⟶ M j),
      (∀ y : W.End, y ∘ₗ p i = p j ∘ₗ ((rows D).map f).hom.hom → (Z i).map (g.op y) ≤ Z j) ∧ (Function.Injective (p j) →
        (moduleLength g.next.R ↥(Z j ⊔ g.sub (p j ∘ₗ ((rows D).map f).hom.hom).range)).toReal = len ((rows D).obj (M j)) - share s * len ((heart D).obj (M j)) + share s * hrk f) :=
  have h := @hall G B S W.R A _ _ _ _ _ 𝒜 _ r _ 𝔸 _ _ _ _ _ 𝔽 s ν D
  letI : SemiLength (D.τ.Heart (0 - π / 2)) := ⟨(share s * len ·), fun _ => mul_nonneg share_pos.le (len_nonneg _), isAdditive_len.const_mul _⟩
  exists_kernels (rows D) (heart D) h M p

end FormsAsCovers.Summit.Near.Copy
