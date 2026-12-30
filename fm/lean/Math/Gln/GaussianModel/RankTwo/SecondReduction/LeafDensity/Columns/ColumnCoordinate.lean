import Gln.GaussianModel.RankTwo.SecondReduction.LeafDensity.Columns.Defs
import Gln.GaussianModel.RankTwo.SecondReduction.LeafDensity.Columns.Residue
import Gln.GaussianModel.RankTwo.SecondReduction.LeafDensity.Rows.BezoutForProducts
import Gln.GaussianModel.RankTwo.Points.RandomPoints.Laws

noncomputable section
namespace RankTwoForms.Integers.Dense.Columns
open GaussianFoundations GaussianFoundations.Galois Maass Lattices Planes Points Filter Finset
open ValuedField hiding move
open scoped MatrixGroups Topology Classical

variable {τ : Scale} {L : Lin} [World L] [Sheaves L] [Places L] {W : AllFields τ L} {F : Far W} [F.Principal] {Λ : Levels W} {A : F.Pt → F.K.Sub Unit} {σ Θ v : ℝ} {M n r : ℕ}

theorem res_mul {a b : FldInt} (h : b ≠ 0) : ∀ᶠ i in F.𝒰, (Slope.ofRat (F := F) (a / b)).res i * (F.p i).residue b = (F.p i).residue a :=
  (eventually_residue_ne F h).mono fun _ n => (eq_div_iff n).1 (hasResidue_div a n).eq

theorem exists_shuffle {k : Type} [Field k] [Finite k] {a b c d : k} (h : a * d - b * c ≠ 0) :
    ∃ π : k → k, π.Bijective ∧ (d ≠ 0 → ∀ y, y * d ≠ b → a + b * π y = y * (c + d * π y)) := by
  by_cases n : d = 0
  · exact ⟨id, Function.bijective_id, by simp [n]⟩
  refine ⟨fun y => ((a * d - b * c) * (y * d - b)⁻¹ - c) / d, Finite.injective_iff_bijective.1 fun _ _ => by simp [n, h], fun _ y e => ?_⟩
  have := sub_ne_zero.2 e
  grind

theorem residue_det (p : RayPrime) (γ : IntMat) : p.residue (γ 0 0 * (auxMu * γ 1 1) - auxMu * γ 0 1 * γ 1 0) ≠ 0 := by
  rw [mul_left_comm, mul_assoc, ← mul_sub, γ.det_eq, map_mul]
  exact mul_ne_zero (IntMat.residue_ne p dvd_rfl) (IntMat.residue_ne p γ.det_dvd)

variable (h : IsPlain Λ.sites A σ) (p : 0 < Θ)
include h p

theorem mean_shuffle {π : ∀ i, ZMod (F.p i) → ZMod (F.p i)} (b : ∀ i, (π i).Bijective) (l B K) :
    (F.slope.pow r fun y => total Λ l n Θ v (onColumn A B) ((lifted fun j i => π i (y j i)) ∪ firsts F K)) =
      F.slope.pow r fun y => total Λ l n Θ v (onColumn A B) (points K y) := by
  obtain ⟨f, t⟩ : ∃ f : F.I → (Fin r → FldInt) → ℝ, ∀ y : F.I → _,
      Tendsto (fun i => f i (y i)) F.𝒰 (𝓝 (total Λ l n Θ v (onColumn A B) ((univ.image fun j => whole (y · j)) ∪ firsts F K))) := by
    obtain ⟨f, g, e⟩ := exists_length_eq_sub_tests Unit (Fin r ⊕ Fin K)
    obtain ⟨X, T, c, d, x, -, -, rfl⟩ := h.formula
    have (B : F.I → G) : HasLim fun i => X i (B i) 0 := .of_on c fun _ => x ..
    let Z (i) (y : Fin r → FldInt) := (Lin.Sub.sigma fun j : Fin r ⊕ Fin K => (Lin.Sub.sigma fun _ : Unit =>
      X i (B * slide (toAdele (j.elim y (·.1))) * dil (F.p i).leg⁻¹) 0).prod ((Λ.frame (l i)).kernel Unit 1 (intEmb (j.elim y (·.1))) (n : ℝ)⁻¹)).prod
        ((Λ.frame (l i)).polys Unit v)
    refine ⟨fun i y => Θ * (testAt (power W (F.p i) 1) (F.v i) Θ f (Z i y) - testAt (power W (F.p i) 1) (F.v i) Θ g (Z i y)), fun y => ?_⟩
    have t := ((F.limit.tendsto_test f (fun i => Z i (y i)) p).sub (F.limit.tendsto_test g (fun i => Z i (y i)) p)).const_mul Θ
    simp only [Z, ValuedLimit.point_ultralimit₂, ValuedLimit.lim_prod, ValuedLimit.lim_sigma] at t
    refine t.mono_right (congrArg 𝓝 ((e _ _ _ p (fun j => ?_) fun _ => Subsingleton.pairwise).symm.trans ?_)).le
    · exact On.indep (Grid.on_zeros F Λ l _ n) (Class.finsetSup _ fun _ _ => F.limit.on_lim (.of_forall fun _ => x ..)) d
    simp only [firsts, sampled, image_union_image, total_image]
    refine congrArg (Grid.lenAt _ _ _) (funext fun j => ?_)
    cases j <;> simp [onColumn, Far.valueOf_eq, Grid.zeros]
  have k (u : ∀ i, ZMod (F.p i) → FldInt) := ((Weight.isLimit_ultralimit F.𝒰 fun i => slopes (F.p i)).pow r).tendsto (f := fun i y => f i fun j => u i (y j))
    (fun y => t fun i j => u i (y i j)) (bdd_total p ..)
  refine tendsto_nhds_unique (k fun i y => short _ (π i y)) ((k fun _ => short _).congr fun i => ?_)
  have : (slopes (F.p i)).map (fun y => short (F.p i) y) = (slopes (F.p i)).map fun y => short _ (π i y) := Weight.ext fun g =>
    (slopes_residue (g <| short _ ·)).trans ((slopes_residue fun y => g (short _ (π i y))).trans (uniform_bijective (b i) (g <| short _ ·))).symm
  simpa only [Weight.map_pow, Weight.map_apply] using congr(($this).pow r (f i))

variable (m : 0 < M) (o : 0 < n) (hv : v ∈ Set.Icc 0 1) {γ : IntMat} (ne : γ 1 1 ≠ 0)
include m o hv ne

theorem total_cross {β : Type} [Fintype β] {y : β → Slope F} {k : β → F.I → FldInt} (d : ∀ j, (Slope.ofRat (γ 0 1 / γ 1 1)).Apart (y j))
    (e : ∀ j, ∀ᶠ i in F.𝒰, (F.p i).residue (γ 0 0 + auxMu * γ 0 1 * k j i) = (y j).res i * (F.p i).residue (γ 1 0 + auxMu * γ 1 1 * k j i)) (b) :
    total Λ (high F M) n Θ v (fun y => A (cross b y (.ofRat (γ 0 1 / γ 1 1)))) (univ.image y) =
      total Λ (high F M) n Θ v (onColumn A (b * ofInt γ)) (univ.image fun j => whole (k j)) := by
  have a (j) : onColumn A (b * ofInt γ) (whole (k j)) = A (cross b (y j) _) := h.eq_cross (d j) <| (e j).mono fun i e =>
    ⟨γ * .slide (k j i), 0, by simp [mul_assoc], by simpa [Matrix.mul_apply, mul_assoc, mul_left_comm] using e, by simp [Matrix.mul_apply, emb_coe, mul_div_cancel₀, intEmb_ne ne]⟩
  have u (j) : ∀ᶠ i in F.𝒰, (F.p i).residue (γ 1 0 + auxMu * γ 1 1 * k j i) ≠ 0 := (e j).mono fun i e => by
    have := IntMat.residue_ne (F.p i) γ.det_dvd
    simp only [← γ.det_eq, map_add, map_sub, map_mul] at e this ⊢; grind
  let z (j) : Slope F := ⟨_, (u j).mono fun i u => ⟨_, hasResidue_div (γ 0 0 + auxMu * γ 0 1 * k j i) u⟩⟩
  simp only [total_image, ← a]
  refine .trans ?_ (lenAt_moebius (y := z) (fun _ => !![auxMu * γ 0 1, γ 0 0; auxMu * γ 1 1, γ 1 0])
    (.of_forall fun i => by rw [Matrix.det_fin_two_of, ← neg_sub, map_neg]; exact neg_ne_zero.2 (residue_det _ _))
    (fun j _ => (u j).mono fun i u => ?_) p.le hv fun _ => h.off _).symm
  · have i (c z) := redMod_sup p (ValuedField.red.map_sup_of_indep ⟨_, Grid.on_zeros F Λ (high F M) c n, h.off z⟩)
    have s (j) : ∀ᶠ i in F.𝒰, (z j).res i = (y j).res i := by
      filter_upwards [u j, e j] with i u e using (hasResidue_div _ u).eq.trans ((div_eq_iff u).2 e)
    simp only [lenAt_eq_mul_excess p, onColumn, i, fun j => redMod_slope Λ m o p (s j)]
  have := intEmb_ne (ne_zero_of_map u)
  simp only [z, map_div₀, emb_coe, ← mul_div_assoc, div_eq_iff this]
  simp; ring

theorem mean_cross (ne' : γ 1 0 ≠ 0) {K} (l : K ≤ 1) (b) : (F.slope.pow r fun y => total Λ (high F M) n Θ v (fun y => A (cross b y (.ofRat (γ 0 1 / γ 1 1))))
    (sampled y ∪ univ.image fun _ : Fin K => .ofRat (γ 0 0 / γ 1 0))) = F.slope.pow r fun y => total Λ (high F M) n Θ v (onColumn A (b * ofInt γ)) (points K y) := by
  choose π a e using fun i => exists_shuffle (k := ZMod (F.p i)) (h := by simpa using residue_det (F.p i) γ)
    (a := (F.p i).residue (γ 0 0)) (b := (F.p i).residue (auxMu * γ 0 1)) (c := (F.p i).residue (γ 1 0)) (d := (F.p i).residue (auxMu * γ 1 1))
  refine .trans (Weight.congr_ae _ ((ae_spread {.ofRat (γ 0 1 / γ 1 1)} r).mono fun y s => ?_) (bdd_total p ..) (bdd_total p ..)) (mean_shuffle h p a ..)
  replace s (j) := s.apart j _ (mem_singleton_self _)
  simp only [firsts, lifted, sampled, image_union_image]
  refine (total_cross h p m o hv ne (k := Sum.elim (fun j i => short _ (π i (y j i))) fun j _ => j.1) ?_ ?_ b).trans
    (by congr 2; funext j; cases j <;> simp [ofNat_eq]) <;> rintro (j | j)
  · exact (s j).symm
  · exact Slope.apart_ofRat (by
      rw [Ne, div_eq_div_iff (by simpa) (by simpa), ← map_mul, ← map_mul, (IsFractionRing.injective ..).eq_iff]; grind [γ.det_eq, γ.det_ne_zero])
  · filter_upwards [s j, eventually_residue_ne F ne, res_mul (F := F) (a := γ 0 1) ne] with i s n r
    have u := IntMat.residue_ne (F.p i) dvd_rfl
    simpa using e i (by simp [n, u]) (y j i) (by simpa [← r, n, u, mul_left_comm _ ((F.p i).residue auxMu)] using s)
  · exact (res_mul (F := F) (a := γ 0 0) ne').mono fun i r => by simp [show j.1 = 0 by omega, r]

end RankTwoForms.Integers.Dense.Columns
