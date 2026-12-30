import Gln.GaussianModel.Foundations.Motives.Reductions.Stalks.Completion
import Gln.GaussianModel.Foundations.Motives.Reductions.Stalks.GrowingFamilies

noncomputable section
namespace GaussianFoundations.Motives.Local.Build
open Lin.Sub Places Growing MeasureTheory Set
open Sheaf hiding len
variable {L : Lin} [World L] [Sheaves L] {ι : Type} [Finite ι] {a : ℝ}

def jump (t : ℝ) (F : L.Sheaf ι) : (Growing (0 : L.Div)).Sub ι := Growing.mk (fun N => if t ≤ N then F else ⊥)
  ⟨fun N s p => if l : t ≤ N then by simp [l, l.trans (le_add_of_nonneg_right p)] else by simp [l],
    (exists_lies F).imp fun _ m => ⟨m.1, fun N => by by_cases l : t ≤ N <;> simp [l, m.2]⟩⟩

@[simp] theorem member_jump (t) (F : L.Sheaf ι) (N) : member N (jump t F) = if t ≤ N then F else ⊥ := member_mk ..

theorem integrable_member (F : (Growing (0 : L.Div)).Sub ι) (a b) : IntervalIntegrable (fun N => rk (sat (member N F))) volume a b :=
  Monotone.intervalIntegrable fun N M l => rk_mono (sat.mono (by simpa using (grows F).1 N (M - N) (sub_nonneg.2 l)))

theorem integral_congr_below {f g : ℝ → ℝ} (p : 0 ≤ a) (h : ∀ s, 0 ≤ s → ¬a ≤ s → f s = g s) : ∫ s in (0 : ℝ)..a, f s = ∫ s in (0 : ℝ)..a, g s := by
  simp only [intervalIntegral.integral_of_le p, integral_Ioc_eq_integral_Ioo]
  exact setIntegral_congr_fun measurableSet_Ioo fun s m => h s m.1.le m.2.not_ge

variable (L) in
def trivialStalk : Stalk L where
  lin := Growing (0 : L.Div)
  sites := sites
  O t := jump t ⊤
  tw := shift
  len F a := ∫ N in (0 : ℝ)..a, rk (sat (member N F))
  gen X := const (sheaf X)
  loc := jump 0
  antitone s t l := le_iff.2 fun N => if k : t ≤ N then by simp [l.trans k] else by simp [k]
  tw_O _ _ := Growing.ext (by simp)
  tw_tw s t F := Growing.ext fun N => by simp only [member_shift]; ring_nf
  tw_gen _ _ := Growing.ext (by simp)
  act_O _ t := Growing.ext fun N => by by_cases l : t ≤ N <;> simp [l]
  act_tw _ _ _ := Growing.ext (by simp)
  act_loc _ _ := Growing.ext fun N => by by_cases l : 0 ≤ N <;> simp [l]
  loc_top := Growing.ext fun N => by by_cases l : 0 ≤ N <;> simp [l]
  loc_mono h := le_iff.2 fun N => by by_cases l : 0 ≤ N <;> simp [l, h]
  loc_map _ _ := Growing.ext fun N => by by_cases l : 0 ≤ N <;> simp [l]
  loc_sheaf _ := Growing.ext fun N => by by_cases l : 0 ≤ N <;> simp [l]
  len_mono p l := intervalIntegral.integral_mono p (integrable_member ..) (integrable_member ..) fun N => rk_mono (sat.mono (le_iff.1 l N))
  len_tw F s a _ _ := by
    simp only [member_shift]
    rw [intervalIntegral.integral_interval_sub_left (integrable_member ..) (integrable_member ..),
      intervalIntegral.integral_comp_add_right fun N => rk (sat (member N F)), zero_add, add_comm]
  len_gen _ b := by simp [b]
  len_cut F a p := integral_congr_below p fun s q l => by simp [q, l]
  len_exact f F a p _ := by
    rw [← intervalIntegral.integral_add (integrable_member ..) (integrable_member ..)]
    exact integral_congr_below p fun s _ l => by simp [l, rk_exact]
  len_act := by simp
  len_tens {_ _ _ _ S F Y a} p c f y b := by
    rw [← intervalIntegral.integral_mul_const]
    exact integral_congr_below p fun N _ _ => by simpa [tens, b] using Tensor.rk_tens (Lies.on_sat (lies c f N)) y

theorem trivialStalk_isAt [Places L] {v : L.Place} (n : ¬RegularPlace v) : (trivialStalk L).IsAt v where
  tw_zero (F : (Growing _).Sub _) := show shift 0 F = F from Growing.ext (by simp)
  len_loc _ r := (n r).elim
  loc_smul _ _ _ r := (n r).elim
  len_box {ι _ a} t X _ p b := integral_congr_below p.le fun s _ l => by
    change rk (sat (member s (const (sheaf X) ⊓ (box (fun i => jump (t i) ⊤) ⊔ (jump a ⊤).pow ι)))) = _
    simp [l, b, apply_ite (sat (L := L)).toFun]

end GaussianFoundations.Motives.Local.Build
