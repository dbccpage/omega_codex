import Gln.GaussianModel.SteinbergRankThree.LineBundles.Isogeny.FlatSheaves.Ulrich.TwistSum
import Gln.GaussianModel.SteinbergRankThree.LineBundles.Isogeny.FlatSheaves.Ulrich.IsogenyCopies
import Gln.GaussianModel.SteinbergRankThree.LineBundles.Isogeny.FlatSheaves.Ulrich.LimitRelations
import Mathlib.Order.Filter.Curry
noncomputable section
namespace SteinbergRankThree.Isogeny.Layers.Ulrich
open GaussianFoundations GaussianFoundations.Laurent Lin.Sub Filter Topology
variable {K : Lin} [Ranked K] {S ι I : Type} [Ring S] [Algebra ℂ S] [HasDim S] [Fintype ι] [DecidableEq ι] {t : ℂ} {l : Filter I}

theorem tendsto_mean {F : (ι →₀ ℕ) → I → ℝ} {κ : I → ℝ} {r} (k) (h : ∀ e, Tendsto (fun n => F e n / κ n) l (𝓝 r)) :
    Tendsto (fun n : ℕ × I => (∑ e : box ι (n.1 + k), F e n.2) / ((box ι n.1).card * κ n.2)) (atTop.curry l) (𝓝 r) := by
  have a : Tendsto (fun N : ℕ => (∑ _ : box ι (N + k), r) / (box ι N).card) atTop (𝓝 r) := by
    convert ((((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul (k : ℝ)).const_add 1).pow (Fintype.card ι)).mul_const r using 2
    · simp [card_box]; rw [mul_div_right_comm, ← div_pow]; congr 2; field_simp; ring
    · simp
  refine tendsto_nhds.2 fun o p m => (a.eventually_mem (p.mem_nhds m)).mono fun N m => ?_
  filter_upwards [((tendsto_finsetSum _ fun (e : box ι (N + k)) _ => h e).div_const _).eventually_mem (p.mem_nhds m)] with n m
  rwa [← Finset.sum_div, div_div, mul_comm] at m

theorem Counts.exists_copies [l.NeBot] {s : I → Stage S ι t} (c : Counts l s) (h : RealisesAll K S) :
    ∃ (L : Lin) (_ : Ranked L) (_ : Complete L) (_ : Scalars L), HasCompl L ∧ Derived K L ∧
      ∃ u : ι → Coeffs (Op L), AreCopies (scalar t) (scalar .I) u := by
  have : ((atTop : Filter ℕ).curry l).NeBot := (frequently_true_iff_neBot _).1 ((frequently_curry_iff _).2 (by simpa))
  obtain ⟨𝒰, le⟩ := Ultrafilter.exists_le ((atTop : Filter ℕ).curry l)
  have : Unbounded (𝒰 : Filter (ℕ × I)) :=
    ⟨Prod.fst, (tendsto_atTop.2 fun N => eventually_curry_iff.2 (by simpa using eventually_ge_atTop N)).mono_left le⟩
  have pos (n : ℕ × I) : 0 ≤ (box ι n.1).card * (s n.2).κ := mul_nonneg (by simp) (s _).κ_pos.le
  have mean (k a) := (tendsto_mean k fun e => c.tendsto' (γ := twist e a) (a · + 1) (by simp [twist])).mono_left le
  have one : Tendsto (fun n : ℕ × I => realDim (⊤ : Submodule S ((s n.2).U n.1)) / ((box ι n.1).card * (s n.2).κ)) 𝒰 (𝓝 1) := by
    convert mean 0 0 using 3
    · rw [← Submodule.pi_top .univ, realDim_pi]; simp only [realDim_top]; rfl
    · simp
  obtain ⟨L, _, _, _, hc, d, Z, lim⟩ := exists_relations h (U := fun n : ℕ × I => (s n.2).U n.1) (fun n => (s n.2).sum n.1) one
  have lim' {α : Type} [Fintype α] (g : α → _) := lim fun _ : Unit => g
  have e {α : Type} [Finite α] (X : L.Sub α) : (inter fun _ : Unit => X) = X := by ext; simp
  simp only [e, iInf_const] at lim'
  refine ⟨L, _, ‹_›, _, hc, d, Z.exists_copies (P := fun f j => piPt fun n => piPt ((s n.2).Q f j)) (fun f j => ?_) (fun f => Z.isFree fun a => ?_)
    (fun f f' j k r co => ?_) fun p a => ?_⟩
  · exact funext₂ fun n y => ((s n.2).lies f j y.1).scale _
  · refine rk_eq_zero.1 ((rk_nonneg _).antisymm' (le_of_tendsto_of_tendsto' (lim' _)
      ((tendsto_mean 0 fun e => c.tendsto_ker f a (γ := twist e 0) (by simp [twist])).mono_left le) fun n => div_le_div_of_nonneg_right ?_ (pos n)))
    refine le_of_eq_of_le ?_ ((s n.2).free n.1 f a); congr! 4; ext; simp
  · refine le_of_tendsto_of_tendsto' (((one.const_mul (Fintype.card (Unit ⊕ Fin (k + 1)) : ℝ)).sub (mean k (.single j k))).trans_eq ?_) (lim' _) fun n => ?_
    · rw [Fintype.prod_eq_single j] <;> simp +contextual
    simp only [← mul_div_assoc, ← sub_div]
    refine div_le_div_of_nonneg_right ((s n.2).le_realDim_ker_comb n.1 ?_ (by grind)) (pos n)
    rintro (_ | i)
    · exact ⟨f', .coord (by cases co; exacts [.x₀, .x₁, .η])⟩
    · use f; convert Stage.HasDeg.mono (s := s n.2) (f := f) (Finsupp.single_mono (i := j) i.is_le); simp
  · have (e : ι →₀ ℕ) : Tendsto (fun n => max (realDim ((Submodule.pi .univ fun _ => (s n).W (twist e a)).map ((s n).segre p))) (hilbert p a * (s n).κ) / (s n).κ)
        l (𝓝 (hilbert p a)) := by
      simp only [← max_div_div_right (s _).κ_pos.le, mul_div_cancel_right₀ _ (s _).κ_pos.ne']
      exact tendsto_order.2 ⟨fun _ h => by simp [h], fun r h => (c.segre_le p (by simp [twist]) r h).mono fun _ k => max_lt k h⟩
    refine sub_le_comm.1 (le_of_tendsto_of_tendsto' (((one.const_mul _).sub ((tendsto_mean 0 this).mono_left le)).trans_eq (by rw [mul_one])) (lim _) fun n => ?_)
    simp only [← mul_div_assoc, ← sub_div]
    refine div_le_div_of_nonneg_right (le_trans ?_ (((s n.2).le_realDim_iInf_ker n.1 p a).trans_eq ?_)) (pos n)
    · exact sub_le_sub_left (Finset.sum_le_sum fun _ _ => le_max_left ..) _
    · congr! 6; ext; simp
