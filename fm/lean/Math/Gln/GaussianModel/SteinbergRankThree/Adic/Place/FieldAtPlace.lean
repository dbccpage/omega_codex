import Gln.GaussianModel.SteinbergRankThree.Adic.Place.NumberFieldApproximation
import Gln.GaussianModel.SteinbergRankThree.Adic.Place.DeepPoint
import Gln.GaussianModel.SteinbergRankThree.Adic.OperatorNorm
import Gln.GaussianModel.RankTwo.Foundations.ValuedLimits.Main
import Gln.GaussianModel.RankTwo.Foundations.ValuedLimits.Constants
import Gln.GaussianModel.RankTwo.Foundations.ValuedLimits.LiouvilleInequality

noncomputable section

namespace SteinbergRankThree
open GaussianFoundations.Galois Maass Maass.Adic RankTwoForms ValuedField Half Filter Topology MeasureTheory Place GaussianFoundations.Lin.Sub
open GaussianFoundations hiding Admissible SizeLe
open Maass.Reduction.ValuationRanks.Valuations (ord)

variable [Datum] {τ : Scale} {L : Lin} [World L] {W : AllFields τ L} {𝒱 : Ultrafilter ℕ} {s t : ℝ}

theorem Deep.divisible {K : Lin} [Tensor K] [ValuedField K] [AdicAction (τ.outer 𝒱) K] (D : Deep W 𝒱 K)
    (sized : ∀ {f g} t, (∀ᶠ m in 𝒱, HasSize W.rat ellSpot (f m) (Real.log ℓ * -t)) → Reduces D.hat f g → Divisible t g)
    {ι : τ.outer 𝒱 → Type} (R : Chart ι) {a} (h : Ordinary a) (l : BoundedBy a (Real.log ℓ * -t)) : Divisible t (ordMap K R a) := .of_forall_lt fun s p => by
  obtain ⟨J, _, c, b, adm, le, e⟩ := h.exists_rational D.free D.num
  obtain ⟨F, _, _, j, x, lies⟩ := exists_field c
  rw [e]
  refine Finset.sum_induction _ _ (fun _ _ => .add) .zero fun n _ => ?_
  replace le := le n _ l (Real.log ℓ * -s) (mul_lt_mul_of_pos_left (neg_lt_neg p) log_pos)
  have o : Ordinary fun i => ((b n i).map (algebraMap ℚ ℚ_[ℓ])).map (algebraMap ℚ_[ℓ] Cl) := by simpa only [one_smul] using ordinary_pure ⟨_, le⟩ 1
  rw [ordMap_eq R (ordinary_pure ⟨_, le⟩ _), AdicAction.matrices.act_scalar_smul R (Ordinary.const _) o, ← ordMap_eq R o, ← ordMap_eq _ (.const _), ← zero_add s, ← lies]
  refine .mul (sized 0 (.of_forall fun _ => by simpa using hasSize_const W j (x n)) (f := fun _ => Scalars.val ((W.wide j).scalars Admissible.const (x n))) ?_)
    (sized s ((Scale.eventually_outer.1 le).mono fun m => hasSize_act W.rat (R.slice m) (adm n m)) ?_) <;> rw [Reduces, ← ultralimit_graph]
  · exact D.hat_act j (.unit _) (asMatrix fun _ => x n) (fun _ => .const _) (bounded_scalar (D.num (j (x n))))
  · have (i : τ.outer 𝒱) : ((b n i).map (algebraMap ℚ ℚ_[ℓ])).map (algebraMap ℚ_[ℓ] Cl) = (b n i).map (D.num.comp (Rat.castHom _)) := by ext; simp
    simp only [this] at o ⊢; exact D.hat_act _ R _ (adm n) o.bounded

variable [Sheaves L] [Places L] {v : L.Place}

namespace Place
variable (A : ValuedLimit 𝒱 (fun _ => L) fun _ => testAt (ellDiv W) v) (o : 0 < ord (ellDiv W) v)
include o

theorem rkAt_of_size {f : L.Map Unit Unit} (h : HasSize W.rat ellSpot f (Real.log ℓ * -t)) (p : 0 ≤ s) :
    (-t ≤ s → 1 ≤ Remote.rkAt v (ord (ellDiv W) v * s) .fst f.graph) ∧ (s < t → Remote.rkAt v (ord (ellDiv W) v * s) .snd f.graph ≤ 0) := by
  have l := log_pos
  rw [ellDiv, ord_place_smul v (W.rat.div_nonneg _) l.le] at o ⊢
  replace o := (mul_pos_iff_of_pos_left l).1 o
  rw [mul_right_comm]
  exact (h.rkAt (hasOrder_ord (W.rat.div_nonneg _) o) o (mul_nonneg l.le p)).imp (fun k _ => k (by gcongr)) fun k _ => k (by nlinarith)

variable {f : ℕ → L.Map Unit Unit} (h : ∀ᶠ m in 𝒱, HasSize W.rat ellSpot (f m) (Real.log ℓ * -t))
include h

theorem ball_le_of_size (p : 0 < s) (l : -t < s) : ball s ≤ (lat (A.lim fun m => (f m).graph)).map .fst := by
  obtain ⟨r, a, b⟩ := exists_between (max_lt p l)
  obtain ⟨q, a⟩ := max_lt_iff.1 a
  have := ge_of_tendsto (((A.tendsto_test_lim .fst (f · |>.graph) p).const_mul s).sub ((A.tendsto_test_lim .fst (f · |>.graph) q).const_mul r)) (b := (s - r) * 1) <|
    h.mono fun m h => le_trans (by gcongr; exact (rkAt_of_size o h q.le).1 a.le) (mul_testAt_sub_mem _ _ _ _ b.le).1
  rw [test, test, mul_div_cancel₀ _ p.ne', mul_div_cancel₀ _ q.ne', ← le_div_iff₀' (sub_pos.2 b)] at this
  exact lead_eq_top.1 (eq_of_le_of_rk_le le_top (by simpa using this.trans (slope_len_ball _ b).2))

theorem le_ball_of_size (l : 0 < s → s < t) : (lat (A.lim fun m => (f m).graph)).map .snd ≤ ball s := by
  obtain p | p := le_or_gt s 0
  · exact (Lin.Sub.map_mono _ inf_le_right).trans ((map_ball_le ..).trans (by gcongr))
  have := A.test_lim_le (f := .snd) (X := (f · |>.graph)) (c := 0) (θ := s) <| h.mono fun m h => testAt_le_of fun u k => by
    rw [mul_left_comm]; exact (rkAt_of_size o h (mul_nonneg k.1 p.le)).2 (by nlinarith [l p, k.2])
  exact le_of_len (by within) (by simpa [test, div_le_iff₀ p] using this)

theorem exists_of_size : ∃ g, Reduces A.point f g ∧ Divisible t g := by
  obtain ⟨g, r⟩ : ∃ g, Reduces A.point f g := by
    have := span.mono (ball_le_of_size A o h (s := |t| + 1) (by positivity) (by linarith [neg_le_abs t]))
    replace : (A.point (ultralimitMap 𝒱 f).graph).map .fst = ⊤ := by simpa [ValuedLimit.lim] using this
    have z : A.point (ultralimitMap 𝒱 f).graph ⊓ .ker .fst = ⊥ := by simpa [this] using rk_exact .fst (A.point (ultralimitMap 𝒱 f).graph)
    exact A.point.exists_map (le_bot_iff.1 fun x m => by simpa [funext_iff] using z.le (mem_inf.2 ⟨mem_comap.1 m, by simp [funext_iff]⟩))
  refine ⟨g, r, .of_forall_lt fun s l => ?_⟩
  obtain ⟨u, p, a, b⟩ : ∃ u > 0, -t < u ∧ (0 < u + s → u + s < t) := by
    obtain n | n := lt_or_ge s 0
    exacts [⟨-s, by grind⟩, ⟨(t - s) / 2, by grind⟩]
  have x := ball_le_of_size A o h p a
  have y := le_ball_of_size A o h b
  rw [ValuedLimit.lim, ultralimit_graph, r] at x y
  suffices g.act (ball u) ≤ ball (u + s) by simpa [Divisible, ← act_twist] using (twist (-u)).mono this
  refine act_le_iff.2 fun _ n => (mem_preact _).2 ?_
  obtain ⟨z, m, rfl⟩ := Lin.Sub.mem_map.1 (x n)
  exact y (Lin.Sub.mem_map.2 ⟨z, m, .symm (by simpa [Lin.Map.mem_graph, Hom.map_graph] using m.1)⟩)

end Place

variable (W)

theorem nonempty_fieldAt [HasCopies L] (free : (𝒱 : Filter ℕ) ≤ atTop) (dvd : ∀ n : ℕ+, ∀ᶠ i in τ.𝒰, (n : ℕ) ∣ τ.N i) (o : 0 < ord (ellDiv W) v) :
    Nonempty (FieldAt W 𝒱 v) := by
  have : Unbounded (𝒱 : Filter ℕ) := ⟨id, free⟩
  obtain ⟨A⟩ : Nonempty (ValuedLimit 𝒱 (fun _ => L) fun _ => testAt (ellDiv W) v) := by
    simpa using (ValuedLimit.exists_of_places 𝒱 (fun _ => L) (θ := fun _ => 1) (fun _ => ellNumbers W) (fun _ => v) (by simpa)).nonempty
  have bounded {f C} (h : ∀ᶠ m in 𝒱, HasSize W.rat ellSpot (f m) C) : ∃ g, Reduces A.point f g :=
    (exists_of_size A o (t := -(C / Real.log ℓ)) (by rwa [neg_neg, mul_div_cancel₀ _ log_pos.ne'])).imp fun _ => And.left
  have sized {f g} (t : ℝ) (h : ∀ᶠ m in 𝒱, HasSize W.rat ellSpot (f m) (Real.log ℓ * -t)) (r : Reduces A.point f g) : Divisible t g :=
    let ⟨_, r', d⟩ := exists_of_size A o h; r'.unique r ▸ d
  have deep : Place.IsDeep W.rat A.point := ⟨free, bounded, fun h => let ⟨_, r⟩ := bounded (h 0); Divisible.eq_zero (fun t => sized t (h _) r) ▸ r⟩
  obtain ⟨_, D, e⟩ := deep.exists_deep fun {_ _ X Y} x y => by
    have : (testAt (ellDiv W) v).TrivialOn Neutral := fun _ _ _ _ _ _ _ _ => testAt_neutral _ _ _ _
    simpa only [ValuedLimit.lim, ulim_const_eq_ultrapowerDiagonal] using A.lim_sup (X := fun _ => X) (Y := fun _ => Y) fun ε p => ⟨1, one_pos, by simp [this.exc_eq_of_trivialOn x y one_pos, p.le]⟩
  refine ⟨@FieldAt.mk _ _ _ _ _ _ _ _ _ A { dvd n := Scale.eventually_outer.2 (.of_forall fun _ => dvd n), act_le R a t h l := ?_ } D e⟩
  rw [← ordMap_eq R h]
  exact D.divisible (fun t h r => sized t h (e ▸ r)) R h (by simpa only [BoundedBy, mul_assoc, Real.rpow_def_of_pos (show (0 : ℝ) < ℓ from mod_cast ell_pos)] using l)

theorem ae_rk_map_hat {α β : Type} [Finite α] [Finite β] (f : Mat α β) (X : L.Sub α) :
    ∀ᵐ v ∂placesOf (ellDiv W), ∀ A : FieldAt W 𝒱 v, rk ((A.deep.hat (udiag 𝒱 L X)).map f) = rk (X.map f) := by
  filter_upwards [(placeLaw_ellDiv W).ae_tendsto_atTop f X] with v h A
  rw [A.hat_eq, ← ulim_const_eq_ultrapowerDiagonal]
  refine (A.rk_map_lim_le (by simp)).antisymm (A.le_rk_map_iff.2 fun ε p => ?_)
  exact ((eventually_gt_atTop 0).and (h.eventually_const_le (sub_lt_self _ p))).exists.imp fun θ l => ⟨l.1, by simpa using l.2⟩

end SteinbergRankThree
