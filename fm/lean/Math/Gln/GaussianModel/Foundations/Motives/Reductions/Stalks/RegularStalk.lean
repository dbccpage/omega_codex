import Gln.GaussianModel.Foundations.Motives.Reductions.Stalks.Completion
import Gln.GaussianModel.Foundations.Motives.Reductions.Stalks.GrowingFamilies
import Gln.GaussianModel.Foundations.Motives.Reductions.Order

noncomputable section
namespace GaussianFoundations.Motives.Local.Build
open Lin.Sub Filter Topology Places Growing MeasureTheory Set
open Sheaf hiding len
variable {L : Lin} [World L] [Sheaves L] {ι κ : Type} [Finite ι] [Finite κ] {V : L.Div} {a s t N : ℝ}

def power (V : L.Div) (t : ℝ) : L.Sheaf Unit := ideal (max t 0 • V)

theorem power_eq (p : 0 ≤ t) : power V t = ideal (t • V) := by rw [power, max_eq_left p]

theorem power_anti (h : 0 ≤ V) (l : s ≤ t) : power V t ≤ power V s := ideal_anti fun x => mul_le_mul_of_nonneg_right (max_le_max_right 0 l) (h x)

theorem mul_power_le (h : 0 ≤ V) (p : 0 ≤ t) (s) : ideal (t • V) * power V s ≤ power V (s + t) := by
  rw [power, ← ideal_add (smul_div_nonneg p h) (smul_div_nonneg (le_max_right ..) h), ← add_smul, ← power_eq (by positivity)]
  exact power_anti h (by linarith [le_max_left s 0])

def twists (h : 0 ≤ V) (F : L.Sheaf ι) : (Growing V).Sub ι := Growing.mk (fun N => power V N • F)
  ⟨fun N _ p => (mul_smul ..).ge.trans (smul_le_smul_left .ideal_left (mul_power_le h p N)),
    (exists_lies F).imp fun _ m => ⟨m.1, fun _ => Lies.smul (lies_ideal _) m.2⟩⟩

@[simp] theorem member_twists (h : 0 ≤ V) (F : L.Sheaf ι) (N) : member N (twists h F) = power V N • F := member_mk ..
@[simp] theorem move_power (g) : move g (power V t) = power V t := move_ideal ..

variable [Places L] {v : L.Place} {F G : L.Sheaf ι}

theorem lenTo_of_le (h : HasOrder v V t) (l : F ≤ (ideal V).pow ι) : lenTo F v t = 0 :=
  ((lenTo_mono l v le_rfl).trans (by rw [← Sheaf.smul_top, h.lenTo_smul]; simp)).antisymm (lenTo_nonneg ..)

theorem lenTo_map_of_ker (f : Mat ι κ) (l : ker f ≤ F) (p : 0 ≤ a) : lenTo (F.map f) v a = lenTo F v a - rk (ker f : L.Sub ι) * a := by
  have r := rk_exact f (sat F); rw [inf_eq_right.2 (by simpa using sat.mono l)] at r
  have e x : Nat.card κ - tail (F.map f) v x = Nat.card ι - tail F v x - rk (ker f : L.Sub ι) := by
    have := tail_map_of_neutral (F := F) f Neutral.top (by simp) (by simpa) v x
    simp only [sheafCorank, Hom.map_map] at this; linarith
  simp only [lenTo, e]; rw [integral_sub (integrableOn_sub_tail ..) (integrable_const _)]; simp [p, mul_comm]

theorem lenTo_exact (h : HasOrder v V t) (f : Mat ι κ) (F : L.Sheaf ι) :
    lenTo (F ⊓ ((ideal V).pow κ).comap f) v t + lenTo (F.map f) v t = lenTo F v t := by
  have m := h.lenTo_sup_add_inf (F := F) (pow_le_comap _ f)
  have z := lenTo_of_le h ((gc f).l_u_le ((ideal V).pow κ))
  have k : ker f ≤ ((ideal V).pow κ).comap f := Lin.Sub.comap_mono f bot_le
  generalize ((ideal V).pow κ).comap f = G at *
  have := lenTo_map_of_ker (v := v) f (k.trans (le_sup_right (a := F))) h.nonneg; rw [Lin.Sub.map_sup] at this
  linarith [lenTo_map_of_ker (v := v) f k h.nonneg, lenTo_sup_add_inf (F.map f) (G.map f) v t, lenTo_nonneg (F.map f ⊓ G.map f) v t,
    lenTo_mono (le_sup_left (a := F.map f) (b := G.map f)) v (le_refl t)]

variable (v) in
def lenFrom (F : (Growing V).Sub ι) (a N : ℝ) : ℝ := lenTo (member N F) v (N + a) - lenTo (member N F) v N

theorem lenTo_sub_mono (l : F ≤ G) (p : 0 ≤ s) (q : s ≤ t) : lenTo F v t - lenTo F v s ≤ lenTo G v t - lenTo G v s := by
  rw [lenTo_sub _ _ p q, lenTo_sub _ _ p q]
  exact integral_mono (integrableOn_sub_tail ..) (integrableOn_sub_tail ..) fun x => sub_le_sub_left (tail_anti l v x) _

variable (v) in
def farLen (F : (Growing V).Sub ι) (a : ℝ) : ℝ := limUnder atTop (lenFrom v F a)

variable (o : HasOrder v V 1)
include o

theorem order_smul_one (p : 0 ≤ t) : HasOrder v (t • V) t := by simpa using o.smul p

theorem tendsto_lenFrom (F : (Growing V).Sub ι) (p : 0 ≤ a) : Tendsto (lenFrom v F a) atTop (𝓝 (farLen v F a)) := by
  have m {N M} (q : 0 ≤ N) (l : N ≤ M) : lenFrom v F a N ≤ lenFrom v F a M := by
    obtain ⟨t, r, rfl⟩ := exists_nonneg_add_of_le l
    refine le_trans ?_ (lenTo_sub_mono ((grows F).1 N t r) (by positivity) (by linarith))
    simp [(order_smul_one o r).lenTo_smul, lenFrom, add_right_comm N t a]
  refine tendsto_nhds_limUnder ⟨_, (tendsto_atTop_ciSup (f := fun N => lenFrom v F a (max N 0))
    (fun _ _ l => m (le_max_right ..) (max_le_max_right 0 l)) ⟨Nat.card ι * a, ?_⟩).congr' ((eventually_ge_atTop 0).mono fun N q => by simp [q])⟩
  rintro _ ⟨N, rfl⟩
  exact (lenTo_sub_le_rk _ v (by linarith)).trans (by rw [add_sub_cancel_left]; gcongr; exact rk_le_card _)

theorem farLen_eq {F : (Growing V).Sub ι} (p : 0 ≤ a) {f : ℝ → ℝ} {c} (l : Tendsto f atTop (𝓝 c)) (e : ∀ N ≥ 0, lenFrom v F a N = f N) : farLen v F a = c :=
  tendsto_nhds_unique_of_eventuallyEq (tendsto_lenFrom o F p) l ((eventually_ge_atTop 0).mono e)

def regularStalk : Stalk L where
  lin := Growing V
  sites := sites
  O t := shift t (twists o.effective ⊤)
  tw s := shift (-s)
  len := farLen v
  gen X := const (sheaf X)
  loc := twists o.effective
  antitone s t l := le_iff.2 fun N => by simpa [← mul_def] using power_anti o.effective (by linarith : N + s ≤ N + t)
  tw_O s t := Growing.ext fun N => by simp only [member_shift]; ring_nf
  tw_tw s t F := Growing.ext fun N => by simp only [member_shift]; ring_nf
  tw_gen _ _ := Growing.ext (by simp)
  act_O _ _ := Growing.ext (by simp)
  act_tw _ _ _ := Growing.ext (by simp)
  act_loc _ _ := Growing.ext (by simp)
  loc_top := Growing.ext (by simp)
  loc_mono l := le_iff.2 fun N => by simpa [power] using smul_le_smul_right .ideal_left l
  loc_map f F := Growing.ext fun N => by simpa [power] using smul_map f .ideal_left
  loc_sheaf X := Growing.ext fun N => by simpa [power] using smul_sheaf .ideal_left
  len_mono p l := le_of_tendsto_of_tendsto (tendsto_lenFrom o _ p) (tendsto_lenFrom o _ p) <|
    (eventually_ge_atTop 0).mono fun N q => lenTo_sub_mono (le_iff.1 l N) q (by linarith)
  len_tw F s a q p := farLen_eq o p (((tendsto_lenFrom o F (add_nonneg q p)).sub (tendsto_lenFrom o F q)).comp
    (tendsto_atTop_add_const_right _ (-s) tendsto_id)) fun N _ => by simp [lenFrom, ← add_assoc]
  len_gen p b := farLen_eq o p tendsto_const_nhds fun N q => by
    rw [lenFrom, member_const, lenTo_sheaf b v q, lenTo_sheaf b v (add_nonneg q p)]; ring
  len_cut F a p := farLen_eq o p (tendsto_lenFrom o F p) fun N q => by
    simp only [lenFrom, lenTo_sub _ v q (le_add_of_nonneg_right p), integral_Ioc_eq_integral_Ioo]
    refine setIntegral_congr_fun measurableSet_Ioo fun x m => ?_
    have r := add_nonneg q p
    simp [power_eq q, power_eq r, tail_sup_pow, tail_inf_pow, (order_smul_one o q).tail_ideal (le_trans q m.1.le),
      (order_smul_one o r).tail_ideal (le_trans q m.1.le), m.2, m.1.not_gt]
  len_exact {ι κ _ _} f F a p l := eq_sub_iff_add_eq.1 <| farLen_eq o p ((tendsto_lenFrom o F p).sub (tendsto_lenFrom o (F.map f) p)) fun N q => by
    have r := add_nonneg q p
    have l : member N F ≤ (ideal (N • V)).pow ι := by simpa [power_eq q] using le_iff.1 l N
    have h := order_smul_one o q
    simpa [lenFrom, power_eq r, lenTo_of_le h l, lenTo_of_le h (inf_le_of_left_le l), lenTo_of_le h (Lin.Sub.map_le_iff.2 (l.trans (pow_le_comap _ f))),
      eq_sub_iff_add_eq] using lenTo_exact (order_smul_one o r) f (member N F)
  len_act g F a := congrArg (limUnder atTop) (funext fun N => by simp [lenFrom])
  len_tens {_ _ _ _ S F Y a} p c f y b := farLen_eq o p ((tendsto_lenFrom o F p).mul_const _) fun N _ => by
    have k : Sheaf.Apart (sheaf Y) (member N F) := (Lies.apart_compl (lies c f N) (lies_sheaf y)).symm
    have e : member N (F.tens (const (sheaf Y))) = (member N F).tens (sheaf Y) := by simp [tens]
    rw [lenFrom, e, ← tens_comm, lenTo_reindex, ← sheaf_product k, lenTo_sheaf_product b k, lenTo_sheaf_product b k, lenFrom]; ring

theorem regularStalk_isAt : (regularStalk o).IsAt v where
  tw_zero (F : (Growing V).Sub _) := show shift (-0) F = F from Growing.ext (by simp)
  len_loc F _ p := farLen_eq o p.le (F := twists o.effective F) tendsto_const_nhds fun N q => by simp [lenFrom, power_eq q, (order_smul_one o q).lenTo_smul]
  len_box _ _ n := (n ⟨V, o⟩).elim
  loc_smul {ι _ U t} a s F _ h := by
    let A := shift (-s) (twists o.effective (ideal U • F))
    let B := shift (-(s - t)) (twists o.effective F)
    have key : ∀ᶠ N in atTop, lenFrom v A (depth a) N = lenFrom v (A ⊔ B) (depth a) N ∧ lenFrom v B (depth a) N = lenFrom v (A ⊔ B) (depth a) N := by
      filter_upwards [eventually_ge_atTop s] with N l
      have q : 0 ≤ N + -s := by linarith
      have x := (order_smul_one o q).add h
      have y := order_smul_one o x.nonneg
      have eA : member N A = ideal ((N + -s) • V + U) • F := by
        rw [member_shift, member_twists, power_eq q, ideal_add (order_smul_one o q).effective h.effective, mul_smul]
      have eB : member N B = ideal ((N + -s + t) • V) • F := by rw [member_shift, member_twists, ← power_eq x.nonneg]; ring_nf
      simp only [lenFrom, Hom.map_sup, eA, eB]
      rw [← Apart.sup_smul .ideal_left .ideal_left, ← ideal_inf x.effective y.effective]
      simp only [x.lenTo_smul, y.lenTo_smul, (x.inf y).lenTo_smul, min_self, and_self]
    have e {A B : (Growing V).Sub ι} := tendsto_nhds_unique_of_eventuallyEq (tendsto_lenFrom o A (depth_pos a).le) (tendsto_lenFrom o B (depth_pos a).le)
    exact ((regularStalk o).cut_eq (F := A) (G := A ⊔ B) le_sup_left (e (key.mono fun _ => And.left))).trans
      ((regularStalk o).cut_eq (F := B) (G := A ⊔ B) le_sup_right (e (key.mono fun _ => And.right))).symm

end GaussianFoundations.Motives.Local.Build
