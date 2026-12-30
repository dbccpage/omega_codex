import Gln.GaussianModel.RankTwo.Points.FixedPoints.EqualMeans
import Gln.GaussianModel.RankTwo.Points.Rows.LengthLimits
import Gln.GaussianModel.RankTwo.Points.Rows.Discs
import Gln.GaussianModel.RankTwo.Points.Levels.Rescaling

noncomputable section
namespace RankTwoForms.Points.Fixed
open GaussianFoundations GaussianFoundations.Galois Maass Planes Filter Topology Lin.Sub ValuedField Finset
open GaussianFoundations.Motives (Qbar)
open _root_.RankTwoForms.Points.Rows (IntegralAtPrime)
variable {β : Type} [Fintype β] {θ v M : ℝ} {n : ℕ}

def num (k : ℕ) (a : Bool × Fin n) : ℕ := (bif a.1 then k else 0) + a.2

theorem len_le_generators {K : Lin} [Tensor K] [ValuedField K] {S} {T : K.Map Unit Unit} {P} {Z E A : β → K.Sub Unit} (o : On S T.graph) (p : 0 ≤ θ)
    (m : twist v (lat P) ≤ (sub.onMap T).image (ball 0)) (int : (sub.onMap T).image (ball 0) ≤ ball 0) (k : ∀ a, T.image (Z a) ≤ E a) (off : ∀ a, On Sᶜ (A a)) :
    len (lat P) (van θ fun a => E a ⊔ A a) ≤ len (ball 0) (ball θ ⊔ van (v + θ) fun a => Z a ⊔ A a) := by
  obtain ⟨U, e⟩ : ∃ U, U = (sub.onMap T).preimage (van (v + θ) fun a => E a ⊔ A a) := ⟨_, rfl⟩
  have g : (sub.onMap T).graph = sub T.graph := by simp
  have le : (van (v + θ) fun a => Z a ⊔ A a) ≤ U := e ▸ Lin.Map.image_le_iff.1 (Finset.le_inf fun a m => by
    grw [van, inf_le m, Lin.Map.image_sup]
    refine sup_le_sup (by simpa only [Lin.Map.image, g, Hom.map_relImage, twist_sub, twist_ball, add_zero] using twist_le_twist (le_refl (v + θ)) int) ?_
    simpa [Lin.Map.image] using sub_le_sub_iff_le.2 ((T.image_sup _ _).trans_le (sup_le_sup (k a) (Levels.image_le_of_on o (off a)))))
  have low := ball_le_van (θ := v + θ) fun a => Z a ⊔ A a
  have w : ball 0 ⊓ twist (-θ) U ≲ U := by within
  have a := len_eq_of_le_right (ball 0) (le_twist U (neg_nonpos.2 p))
  have b := len_eq_of_le_left (ball_le_ball p) U
  rw [len_twist_right (-θ) (ball 0) U, neg_neg, twist_ball, add_zero] at a
  rw [← len_twist v _ _ (within_van (lat_le_ball P) _)]
  refine ((len_mono (Y := (sub.onMap T).image _) (Z := (sub.onMap T).image _) ?_ ?_ (Within.rfl.relImage w)).trans (len_relImage_le _ _ _ w)).trans ?_
  · rw [show twist (-θ) U = (sub.onMap T).preimage (van v fun a => E a ⊔ A a) by
      simp only [e, Lin.Map.preimage, g, Hom.map_relPreimage, twist_sub]; simp [van], Lin.Map.image_inf_preimage]
    exact le_inf m (by grw [twist_lat, inf_le_right, ← ball_le_van])
  · exact Lin.Map.image_le_iff.2 (le_of_eq (by simp [e, van]))
  · linarith [len_mono_right (ball 0) (sup_le_sup_left le (ball θ))]

variable {τ : Scale} {L : Lin} [World L] [Sheaves L] [Places L] {W : AllFields τ L} (F : Far W) (Λ : Planes.Levels W) (l : F.I → ℝ)
  {c : Bool × Fin n → F.I → Qbar} {A B : Bool × Fin n → F.K.Sub Unit}

def excess (θ : ℝ) (c : Bool × Fin n → F.I → Qbar) (A : Bool × Fin n → F.K.Sub Unit) : ℝ :=
  rankOn θ (Grid.polys F Λ l (1 / 2)) (fun a => Grid.zeros F Λ l (c a) (2 * n)) A - 1 / 4

@[fun_prop] theorem bdd_excess {Ω : Type} (c : Ω → Bool × Fin n → F.I → Qbar) (A : Ω → _) : Bdd fun ω => excess F Λ l θ (c ω) (A ω) :=
  (Bdd.exc ..).sub (.const _)

instance hasLim_polys {I : Type} {l : I → ℝ} : HasLim fun i => (Λ.frame (l i)).polys Unit v := .of_on Λ.finite.countable fun i => Λ.sites_frame (l i) ▸ Frame.on_polys _

instance hasLim_kernel {I : Type} {l : I → ℝ} {c : I → Qbar} {ε} : HasLim fun i => (Λ.frame (l i)).kernel Unit v (c i) ε := .of_on Λ.finite.countable fun _ => Λ.on_kernel

theorem on_zeros (c n) : On Λ.sites (Grid.zeros F Λ l c n) := F.limit.on_lim (.of_forall fun _ => Λ.on_kernel)

theorem rk_zeros (c n) : rk (Grid.zeros F Λ l c n) = 1 - (n : ℝ)⁻¹ :=
  F.limit.rk_lim_eq (tendsto_const_nhds.congr fun _ => (Acts.rk_kernel _ (.adm _) (by positivity) n.cast_inv_le_one (by simp)).symm)

theorem nodes (p : 0 < θ) (h : ∀ᶠ i in F.𝒰, (∀ a, Powers (IntegralAtPrime W (F.p i)) (c a i)) ∧
    ∀ b, Pairwise fun a a' => Distinct (IntegralAtPrime W (F.p i)) (c (b, a) i) (c (b, a') i)) :
    Nodes Λ.sites θ (Grid.polys F Λ l (1 / 2)) fun a => Grid.zeros F Λ l (c a) (2 * n) where
  on_P := F.limit.on_lim (.of_forall fun i => Λ.sites_frame (l i) ▸ Frame.on_polys _)
  on_E _ := on_zeros ..
  rk_P := F.limit.rk_lim_eq (tendsto_const_nhds.congr fun _ => (Acts.rk_polys _ (by norm_num) (by norm_num)).symm)
  rk_E _ := by simp [rk_zeros]
  excessInfEq b s := by
    obtain ⟨T⟩ := F.nonempty_atDepth p
    have := hasLim_polys Λ (l := l) (v := 1 / 2)
    refine tendsto_nhds_unique_of_eventuallyEq ((T.tends_red fun i => (Λ.frame (l i)).polys Unit (1 / 2)).exc (.finsetInf s fun a =>
      T.tends_red fun i => (Λ.frame (l i)).kernel Unit 1 (c (b, a) i) ((2 * n : ℕ) : ℝ)⁻¹)) tendsto_const_nhds ?_
    filter_upwards [h, T.eq] with i h e
    rw [← e.1] at h
    have key := Rows.Depth.excess_hermite (Φ := Λ.frame (l i)) (κ := Unit) (s := s) (ε := ((2 * n : ℕ) : ℝ)⁻¹) (v := 1 / 2) (fun a _ => h.1 (b, a))
      ((h.2 b).set_pairwise _) (by positivity) (by grw [s.card_le_univ]; by_cases n = 0 <;> simp [*]) (by norm_num) (Class.top _) fun _ => Class.bot _
    have ker (a) := (Λ.frame (l i)).redAt_ker_jet (κ := Unit) (ε := ((2 * n : ℕ) : ℝ)⁻¹) Rows.power_one_nonneg (T.D i).lies (mul_pos (T.D i).lies (T.D i).pos)
      (h.1 a) (by positivity) ((Nat.cast_inv_le_one _).trans (by simp))
    simp only [Acts.kernel, Acts.polys_eq_top _ (show (Nat.card Unit : ℝ) ≤ 1 by simp), top_inf_eq, ker, (T.D i).red_polys _ one_half_pos.le]
    simpa [Rows.zeros, div_eq_inv_mul, Lin.Map.ker, Rows.Depth.acts] using key

theorem excess_le_add {δ} (z : 0 ≤ δ) (a : ∀ a, On Λ.sitesᶜ (A a)) (b : ∀ a, On Λ.sitesᶜ (B a)) (h : ∀ a, dist (A a) (B a) ≤ δ) :
    excess F Λ l θ c B ≤ excess F Λ l θ c A + δ := by
  grw [excess, excess, rankOn_le (fun _ => on_zeros F Λ ..) a b, sum_le_card_nsmul _ _ (δ / (2 * n)) fun a _ => by
    rw [rk_zeros, sub_sub_cancel]; grw [excess_le_dist₂, h]; simp [div_eq_inv_mul]]
  by_cases n = 0 <;> simp [*, mul_div_cancel₀, add_sub_right_comm]

theorem excess_le_len (m : 0 < M) (p : 0 < θ) (off : ∀ a, On Λ.sitesᶜ (A a)) : θ * (excess F Λ (fun _ => M) θ c A + 1 / 4) ≤
    len (ball 0) (ball θ ⊔ van (M / 2 + 1 + θ) fun a => Grid.zeros F Λ (fun _ => M) (fun i => intEmb (F.p i).gen * c a i) (2 * n) ⊔ A a) := by
  obtain ⟨T, o, int, k, l⟩ := Levels.exists_rescale F Λ m
  rw [excess, sub_add_cancel, rankOn_eq p, mul_div_cancel₀ _ p.ne']
  exact len_le_generators o p.le (l _ one_half_pos.le _ (by linarith)) int (fun _ => k ..) off

end RankTwoForms.Points.Fixed
