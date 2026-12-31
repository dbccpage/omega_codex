import Gln.GaussianModel.SteinbergRankThree.Picard.Nets.Stars.Exactness.ProductKoszulComplex
import Gln.GaussianModel.SteinbergRankThree.Picard.Nets.Stars.Factors.Basic

noncomputable section

namespace SteinbergRankThree.Picard

open GaussianFoundations Maass RankTwoForms Half Lam Filter Finset Stars

variable [Datum] {σ : Scale} {K : Lin} [Tensor K] [ValuedField K] [AdicField σ K]

theorem FrameChainWithNet.same (B : FrameChainWithNet K) {v w} (h : 0 ≤ v) (e : w = v + B.w) :
    (Cocycle.pi fun _ : Unit => canonical (σ := σ) w).Same ((Cocycle.pi fun _ => canonical v) * (Line.canon ()).cocycle B.w) := fun _ =>
  (scaledExponent_add h B.pos.le).mono fun i s => by ext; simp [canonical, e, s, mul_add, pow_add, pow_mul]; exact mul_comm ..

theorem FrameChainWithNet.w_succ (B : FrameChainWithNet K) {a} (l : a < B.length) : (B.A (a + 1)).w () = (B.A a).w () + B.w := by rw [B.w_eq l, B.w_eq l.le]; push_cast; ring

theorem FrameChainWithNet.spans (B : FrameChainWithNet K) {a} (l : a < B.length) (wide : netSize σ * B.w ≤ (B.A a).w ()) :
    (B.frame (a + 1)).space ≤ univ.sup fun c => (B.op a c).image (B.frame a).space := by
  have p := B.pos
  have step := B.w_succ l
  obtain ⟨u, o, e⟩ : ∃ u > 0, u + u + netSize σ * B.w = (B.A (a + 1)).w () := ⟨((B.A (a + 1)).w () - netSize σ * B.w) / 2, by linarith, by ring⟩
  let j (w : ℝ) : Cocycle σ (Unit → Hs) (Unit → Γ) := .pi fun _ => canonical w
  have T (w) : B.R.pi.T (j w) (spare fun _ => w) = B.R.pi.sections (j w) := Label.T_eq_sections (isMetric_spare _) (.pi fun _ => keeps_metric _)
  have space (a) : (B.frame a).space = (B.A a).source.sub (B.R.pi.sections (B.A a).cocycle) := by
    rw [← inf_top_eq (Label.sections ..), Label.Source.sub_sections_inf, Label.Source.sub_top]; exact ((Label.Source.space_pi ..).trans (iInf_unique _)).symm
  have maps (c) : (B.A a).Maps (B.A (a + 1)) (B.net c) := .of_isSect (B.isNet.power c).1
    (.trans (fun _ => .of_forall fun _ => by ext; simp) (B.same ((B.A a).pos ()).le step))
  simp only [space, op, l, ite_true, (maps _).image_sub le_rfl, sup_univ_eq_iSup]
  rw [← Label.Source.sub_iSup _ fun c => Submodule.map_le_iff_le_comap.2 fun _ => (maps c).mem]
  refine Label.Source.sub_mono _ fun s m => ?_
  obtain ⟨x, n, k⟩ := B.isNet.koszul_of_eq p o B.R.pi (.pi fun _ => isWide_metric o) (j := fun k => j (u + u + k * B.w)) (f := Pi.single univ s)
    (τ := fun k => spare fun _ => u + u + k * B.w) (fun k => B.same (by positivity) (by push_cast; ring))
    (funext fun S => sum_eq_zero fun c _ => by rw [Pi.single_eq_of_ne (ne_of_mem_of_not_mem' (mem_univ c) (notMem_erase c S)).symm]; simp)
    (fun k => by
      filter_upwards [scaledExponent_add o.le o.le, scaledExponent_add (add_pos o o).le (mul_nonneg k.cast_nonneg p.le), eventually_exponent_nat_mul k B.w] with i a b c g z
      simp [piWeight, metric, a, b, c, pow_add, mul_assoc]) (fun _ => .pi fun _ => keeps_metric _)
    fun S => by rw [T, Pi.single_apply]; split_ifs with h; exacts [by rwa [h, card_fin, e], zero_mem _]
  rw [show s = _ by simpa using (congrFun k univ).symm]
  refine kos_mem fun c i => Submodule.mem_iSup_of_mem c (Submodule.mem_map_of_mem ?_)
  have := n (univ.erase c)
  rwa [T, cast_card_erase_of_mem i, card_fin, show u + u + (netSize σ - 1) * B.w = (B.A a).w () by linarith] at this

end SteinbergRankThree.Picard
