import Gln.GaussianModel.FormsAsCovers.MainTheorem.Transport.Modules.TwistBounds
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Transport.Modules.AmpleDegreeAxes
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Transport.Modules.MappingCone

noncomputable section
namespace FormsAsCovers.Summit.Transport
open CategoryTheory Limits RamanujanBound RamanujanBound.Axes RamanujanBound.Axes.Large FormsAsCovers.Language Finset
open RamanujanBound.Descent (cone coneObj coneCongr)
open GenericFibreTheory.Rational (exists_splits)
open FormsAsCovers.Shear (tw twAdd twZero)
open FormsAsCovers.Rate.Fast (IsSemi)
open FormsAsCovers.Tests.Mods (row row_tw row_ext row_shift row_zero row_nonneg)
open Language.Thick (coh len_coh)

variable {G B S : Type} [AddCommGroup G] [DecidableEq G] [Ring B] [SetLike S B] [AddSubgroupClass S B] {𝒜 : G → S} [GradedRing 𝒜] {r : ℕ}
  {𝔸 : Axes 𝒜 r} {R : Type} [Ring R] [BigLength R] {g g' h h' a b : G} {K c : ℝ} {s : B} {U : Set B} {X Y Z : 𝔸.Mod R}

theorem ofReal_row (X : 𝔸.Mod R) (a) : .ofReal (row X a) = ∑' j, X.obj.hl a j :=
  (ENNReal.ofReal_toReal (esum_cohomologyLength_lt_top X.2 a).ne).trans (ite_eq_left (exists_degrees X.2 a))

theorem hasSum_row (X : 𝔸.Mod R) (a) : HasSum (fun j => len ((coh j X).obj a)) (row X a) := by
  simp only [len_coh]
  rw [← ENNReal.toReal_ofReal (row_nonneg (M := X) (a := a)), ofReal_row, ENNReal.tsum_toReal_eq (cohomologyLength_ne_top₂ X.2 a)]
  exact ENNReal.hasSum_toReal (ofReal_row X a ▸ ENNReal.ofReal_ne_top)

theorem isSize_row (a : G) : IsSize fun X : 𝔸.Mod R => row X a :=
  ⟨⟨(row_ext · a), fun t => by simpa [add_comm] using row_ext t.inv a, fun t => by simpa [add_comm] using row_ext t.rot a, row_zero (isZero_zero _)⟩,
    fun e => hasSum_le (fun j => len_le_of_mono (e.map (GenericFibreTheory.Rational.Ordinary.spaces 𝔸 R [] j ⋙ GrMod.eval 𝒜 _ a)).i) (hasSum_row ..) (hasSum_row ..)⟩

def lossAt (a b : G) (s : B) (X : 𝔸.Mod R) : ℝ := row (cone (Thick.mul a b s X)) 0

theorem hasSum_lossAt (a b s) (X : 𝔸.Mod R) : HasSum (fun j => isoError ((coh j X).act a b s)) (lossAt a b s X) := by
  obtain ⟨k, h⟩ := (hasSum_row X a).summable.of_nonneg_of_le (fun j => sub_nonneg.2 (rank_le_src ((coh j X).act a b s))) fun _ => sub_le_self _ (rank_nonneg _)
  have e (a : G) : (0 : ℤ) • 𝔸.h + a = a := by simp
  convert ((hasSum_row (cone (Thick.mul a b s X)) 0).add h).sub ((Equiv.addRight (1 : ℤ)).hasSum_iff.2 h) using 1
  · ext j
    rw [len_coh, Thick.homologyLength_cone_eq_sub_hrank, Thick.hrank_mul, Thick.hrank_mul, Thick.hl_down_obj_eq, Thick.hl_down_obj_eq, e, e]
    change _ = _ - (len ((coh (j + 1) X).obj a) - rank ((coh (j + 1) X).act a b s))
    simp only [isoError_eq, len_coh]; ring
  · exact (add_sub_cancel_right ..).symm

theorem lossAt_tw (a b g s) (X : 𝔸.Mod R) : lossAt a b s ((tw 𝔸 R g).obj X) = lossAt (a + g) (b + g) s X := (hasSum_lossAt ..).unique <| by
  convert hasSum_lossAt (a + g) (b + g) s X using 2
  simp only [isoError_eq, Thick.rank_tw, len_coh]; erw [cohomologyLength_twist₂, cohomologyLength_twist₂]; rfl

theorem lossAt_le : lossAt a b s X ≤ row X a + row X b :=
  hasSum_le (fun _ => by simp [isoError_eq]) (hasSum_lossAt ..) ((hasSum_row ..).add (hasSum_row ..))

theorem lossAt_shift (n : ℤ) : lossAt a b s (X⟦n⟧) = lossAt a b s X := (hasSum_lossAt ..).unique <| by
  convert (Equiv.addRight n).hasSum_iff.2 (hasSum_lossAt a b s X) using 2 with j
  change _ = isoError ((coh (j + n) X).act a b s)
  simp only [isoError_eq, Thick.rank_shift, len_coh, cohomologyLength_congr₂ (FinPart.shiftIso X n), cohomologyLength_shift₂]

theorem lossAt_ext : IsExt X Y Z → lossAt a b s Y ≤ lossAt a b s X + lossAt a b s Z := by
  rintro ⟨_, _, t⟩
  obtain ⟨T, p, ⟨e⟩⟩ := exists_splits (FinPart.isTri_iff.1 t)
  have m {X : 𝔸.Mod R} {K} (e : X.obj ≅ (𝔸.Q R).obj K) : ((space r).Q R).obj ((Across.mappingConeFunctor (Thick.twistRestrictMul 𝔸 R a b s)).obj K) ≅ (cone (Thick.mul a b s X)).obj :=
    ((space r).isTri_cone _).coneIso.symm ≪≫ coneCongr _ _ ((model 𝔸 (space r) (Thick.twistRestrictFunctor₂ 𝔸 R a)).strict (model 𝔸 (space r) (Thick.twistRestrictFunctor₂ 𝔸 R b))
      ((Thick.twistRestrictMul 𝔸 R a b s).mapHomologicalComplex _) e) ≪≫ coneObj (Thick.mul a b s X)
  exact row_ext (FinPart.isExt_iff.2 (((Across.splits (Thick.twistRestrictMul 𝔸 R a b s) p).isTri (𝔸 := space r)).isExt.of_iso (m (ShortComplex.π₁.mapIso e))
    (m (ShortComplex.π₂.mapIso e)) (m (ShortComplex.π₃.mapIso e)))) 0

theorem isSize_lossAt (a b s) : IsSize (lossAt (𝔸 := 𝔸) (R := R) a b s) := by
  refine ⟨⟨lossAt_ext, fun t => (lossAt_ext t.inv).trans (by rw [lossAt_shift, add_comm]), fun t => (lossAt_ext t.rot).trans (by rw [lossAt_shift, add_comm]),
    (lossAt_le.trans (by simp [row_zero (isZero_zero _)])).antisymm row_nonneg⟩, fun {X Y} e => hasSum_le (fun j => ?_) (hasSum_lossAt ..) (hasSum_lossAt ..)⟩
  obtain ⟨i, p, e⟩ : Retract (coh j X) (coh j Y) := e.map _
  have k a : i.app a ≫ p.app a = 𝟙 _ := GrMod.congr_app e a
  have := mono_of_mono_fac (k a); have := epi_of_epi_fac (k b)
  have x := rank_sylvester (i.app a) ((coh j Y).act a b s)
  have y := rank_sylvester ((coh j Y).act a b s) (p.app b)
  grw [← i.comm, rank_comp_le_left, rank_of_mono (i.app a)] at x
  grw [p.comm, rank_comp_le_right, rank_of_epi (p.app b)] at y
  rw [isoError_eq, isoError_eq]; linarith

theorem size_eq_sum (h) (X : 𝔸.Mod R) : size h X = ∑ n ∈ range (r + 1), row X (n • h) := sum_congr rfl fun _ _ => (hasSum_row ..).tsum_eq

theorem size_eq (h : G) : size h = total (fun X : 𝔸.Mod R => row X 0) h := funext fun X => (size_eq_sum h X).trans (sum_congr rfl fun _ _ => by
  dsimp only; erw [row_tw, zero_add])

theorem loss_eq_sum (h g s) (X : 𝔸.Mod R) : loss h g s X = ∑ n ∈ range (r + 1), lossAt (n • h) (n • h + g) s X := sum_congr rfl fun _ _ => (hasSum_lossAt ..).tsum_eq

theorem loss_eq (h g s) : loss (𝔸 := 𝔸) (R := R) h g s = total (lossAt 0 g s) h :=
  funext fun X => (loss_eq_sum h g s X).trans (sum_congr rfl fun _ _ => by rw [lossAt_tw, zero_add, add_comm])

theorem isSize_size (h : G) : IsSize (size (𝔸 := 𝔸) (R := R) h) := by rw [size_eq]; exact (isSize_row 0).total h

theorem isSize_loss (h g s) : IsSize (loss (𝔸 := 𝔸) (R := R) h g s) := by rw [loss_eq]; exact (isSize_lossAt ..).total h

theorem size_nonneg (h) (X : 𝔸.Mod R) : 0 ≤ size h X := (isSize_size h).nonneg X

theorem loss_nonneg (h g s) (X : 𝔸.Mod R) : 0 ≤ loss h g s X := (isSize_loss h g s).nonneg X

theorem size_polar (X : 𝔸.Mod R) : size 𝔸.h X = ‖X‖ :=
  (size_eq_sum ..).trans ((hasSum_sum fun _ _ => hasSum_row X _).unique (by simpa only [len_coh] using (Thick.exists_support X).choose_spec.2))

theorem loss_polar (g s) (X : 𝔸.Mod R) : loss 𝔸.h g s X = ‖cone (Thick.mul 0 g s X)‖ := by
  rw [← size_polar, size_eq_sum, loss_eq_sum]
  refine sum_congr rfl fun n _ => (hasSum_row ..).unique ?_
  convert hasSum_row (cone (Thick.mul 0 g s X)) (n • (space r).h) using 2
  have e (a : G) : (0 : ℤ) • 𝔸.h + a = a := by simp
  simp only [len_coh, Thick.homologyLength_cone_eq_sub_hrank, Thick.hrank_mul, Thick.hl_down_obj_eq]
  rw [e, e, show (n • (space r).h) • 𝔸.h = n • 𝔸.h by simp, add_zero]

theorem row_le_size (h) (X : 𝔸.Mod R) : row X 0 ≤ size h X := by rw [size_eq]; exact (isSize_row 0).le_total h X

theorem lossAt_le_loss (h g s) (X : 𝔸.Mod R) : lossAt 0 g s X ≤ loss h g s X := by rw [loss_eq]; exact (isSize_lossAt ..).le_total h X

theorem len_le_row (j a) (X : 𝔸.Mod R) : len ((coh j X).obj a) ≤ row X a := le_hasSum (hasSum_row X a) j fun _ _ => len_nonneg _

theorem isoError_le_lossAt (j a b s) (X : 𝔸.Mod R) : isoError ((coh j X).act a b s) ≤ lossAt a b s X := le_hasSum (hasSum_lossAt ..) j fun _ _ => isoError_nonneg _

theorem loss_le_add : loss h g s X ≤ size h X + size h ((tw 𝔸 R g).obj X) := by
  rw [loss_eq_sum, size_eq_sum, size_eq_sum, ← sum_add_distrib]; exact sum_le_sum fun _ _ => lossAt_le.trans (by erw [row_tw])

theorem loss_le_thin (u : s ∈ U) (m : s ∈ 𝒜 g) : loss h g s X ≤ thin U h g X :=
  le_ciSup (f := fun s : {s // s ∈ U ∧ s ∈ 𝒜 g} => loss h g s.1 X) ⟨_, Set.forall_mem_range.2 fun _ => loss_le_add⟩ ⟨s, u, m⟩

theorem thin_le_of (p : 0 ≤ c) (l : ∀ s ∈ U, s ∈ 𝒜 g → loss h g s X ≤ c) : thin U h g X ≤ c := Real.iSup_le (fun s => l s s.2.1 s.2.2) p

theorem thin_nonneg (U h g) (X : 𝔸.Mod R) : 0 ≤ thin U h g X := Real.iSup_nonneg fun _ => loss_nonneg ..

theorem isSize_thin (U h g) : IsSize (thin (𝔸 := 𝔸) (R := R) U h g) :=
  have k {X Y Z : 𝔸.Mod R} (l : ∀ s, loss h g s X ≤ loss h g s Y + loss h g s Z) : thin U h g X ≤ thin U h g Y + thin U h g Z :=
    thin_le_of (add_nonneg (thin_nonneg ..) (thin_nonneg ..)) fun s u m => (l s).trans (add_le_add (loss_le_thin u m) (loss_le_thin u m))
  ⟨⟨fun t => k fun _ => (isSize_loss ..).le_add t, fun t => k fun _ => (isSize_loss ..).le₁ t, fun t => k fun _ => (isSize_loss ..).le₃ t,
    (thin_le_of le_rfl fun _ _ _ => (isSize_loss ..).zero.le).antisymm (thin_nonneg ..)⟩,
    fun e => thin_le_of (thin_nonneg ..) fun _ u m => ((isSize_loss ..).retract e).trans (loss_le_thin u m)⟩

theorem lossAt_mul (m : s ∈ 𝒜 (b - a)) (c t) : lossAt a c (t * s) X ≤ lossAt a b s X + lossAt b c t X :=
  hasSum_le (fun j => (coh j X).act_comp m c t ▸ isoError_comp_le ..) (hasSum_lossAt ..) ((hasSum_lossAt ..).add (hasSum_lossAt ..))

theorem lossAt_factor {t a' b'} (m : s ∈ 𝒜 (b - a)) (n : t ∈ 𝒜 (a - a')) : lossAt a b s X ≤ lossAt a b' (t * s) X + lossAt a' b (s * t) X := by
  refine hasSum_le (fun j => ?_) (hasSum_lossAt ..) ((hasSum_lossAt ..).add (hasSum_lossAt ..))
  generalize coh j X = M
  simp only [isoError_eq, ← M.act_comp m, ← M.act_comp n]
  linarith [rank_comp_le_left (M.act a b s) (M.act b b' t), rank_le_tgt (M.act a b s ≫ M.act b b' t), rank_comp_le_right (M.act a' a t) (M.act a b s),
    rank_le_src (M.act a' a t ≫ M.act a b s)]

variable [Module ℝ G] {A : Rich 𝔸} (nef : h ∈ A.nef) (d : Dom A (K • h) a)
include nef d

theorem size_tw (X : 𝔸.Mod R) : size h ((tw 𝔸 R a).obj X) ≤ cost r K * size h X := by rw [size_eq]; exact (isSize_row 0).total_tw nef d X

theorem size_le (X : 𝔸.Mod R) : size a X ≤ cost r K * size h X := by rw [size_eq, size_eq]; exact (isSize_row 0).total_le nef d X

theorem loss_tw (g s) (X : 𝔸.Mod R) : loss h g s ((tw 𝔸 R a).obj X) ≤ cost r K * loss h g s X := by rw [loss_eq]; exact (isSize_lossAt ..).total_tw nef d X

theorem loss_le (g s) (X : 𝔸.Mod R) : loss a g s X ≤ cost r K * loss h g s X := by rw [loss_eq, loss_eq]; exact (isSize_lossAt ..).total_le nef d X

theorem thin_tw (U g) (X : 𝔸.Mod R) : thin U h g ((tw 𝔸 R a).obj X) ≤ cost r K * thin U h g X := have := cost_twist_constant_pos r K
  thin_le_of (mul_nonneg this.le (thin_nonneg ..)) fun _ u m => by grw [loss_tw nef d, loss_le_thin u m]

theorem thin_le (U g) (X : 𝔸.Mod R) : thin U a g X ≤ cost r K * thin U h g X := have := cost_twist_constant_pos r K
  thin_le_of (mul_nonneg this.le (thin_nonneg ..)) fun _ u m => by grw [loss_le nef d, loss_le_thin u m]

theorem row_le (X : 𝔸.Mod R) : row X a ≤ cost r K * size h X := le_trans (by erw [row_tw, zero_add]) ((row_le_size h _).trans (size_tw nef d X))

theorem cost_lossAt_le_const_mul_loss (g s) (X : 𝔸.Mod R) : lossAt a (a + g) s X ≤ cost r K * loss h g s X :=
  le_trans (by rw [lossAt_tw, zero_add, add_comm]) ((lossAt_le_loss h g s _).trans (loss_tw nef d g s X))

theorem loss_le_size (s) (X : 𝔸.Mod R) : loss h a s X ≤ (1 + cost r K) * size h X := by grw [loss_le_add, size_tw nef d, one_add_mul]

theorem thin_le_size (U) (X : 𝔸.Mod R) : thin U h a X ≤ (1 + cost r K) * size h X :=
  thin_le_of (mul_nonneg (by linarith [cost_twist_constant_pos r K]) (size_nonneg ..)) fun s _ _ => loss_le_size nef d s X

theorem thin_mono {t} (m : t ∈ 𝒜 a) (mul : ∀ s ∈ U, t * s ∈ U ∧ s * t ∈ U) (e : g + a = g') (X : 𝔸.Mod R) : thin U h g X ≤ (1 + cost r K) * thin U h g' X := by
  subst e
  refine thin_le_of (mul_nonneg (by linarith [cost_twist_constant_pos r K]) (thin_nonneg ..)) fun s u n => ?_
  grw [one_add_mul, ← thin_tw nef d.neg]
  refine le_trans ?_ (add_le_add (loss_le_thin (mul s u).1 (add_comm a g ▸ SetLike.mul_mem_graded m n)) (loss_le_thin (mul s u).2 (SetLike.mul_mem_graded n m)))
  simp only [loss_eq_sum, ← sum_add_distrib, lossAt_tw, ← add_assoc, add_neg_cancel_right]
  exact sum_le_sum fun _ _ => lossAt_factor (by simpa) (by simpa)

end FormsAsCovers.Summit.Transport
