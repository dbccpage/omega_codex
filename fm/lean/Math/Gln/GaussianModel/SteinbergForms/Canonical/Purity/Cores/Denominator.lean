import Gln.GaussianModel.SteinbergForms.Canonical.Purity.Cores.InitialGerms
import Gln.GaussianModel.SteinbergForms.Canonical.CoveringMap.AlgebraicReading
import Gln.GaussianModel.SteinbergForms.Canonical.Descent.Trivialisation

namespace SteinbergForms.Canonical.Folding.Cores
open GaussianFoundations GaussianFoundations.Galois Maass RankTwoForms ValuedField Lin.Sub Filling Filter Topology PairedFactors
open SteinbergRankThree (Bop)
open Cover.Lengths (sections Reads value)
open Filling.Divisor (std deg volume)
open SteinbergForms.Atom (rg range_mul_eq_image)
open Lin.Map (mem_image mem_preimage image_le_iff image_mono image_comp)
open Finset (univ mem_univ)
variable [SteinbergRankThree.Datum] {n : ℕ} [n.AtLeastTwo] {K : Lin} [Tensor K] [ValuedField K] {Y : Fibre n K}
open Map (tail Flat)
variable {u v w : Fin 2 → ℝ} {e t θ : ℝ} {a : Y.Pt → Bop K}

omit [SteinbergRankThree.Datum] in
theorem gens_le_window {ι : Type} [Finite ι] (X : K.Mod ι) (w : X ≲ ball 0) (p : 0 ≤ θ) : θ * gens X (ball t) ≤ len (X ⊓ ball t) (ball (t + θ)) := by
  refine le_trans ?_ (mul_rk_lead_le X (le_add_of_nonneg_right p))
  rw [add_sub_cancel_left]; gcongr
  refine le_of_tendsto (tendsto_gens ..) (eventually_nhdsWithin_of_forall fun s (p : 0 < s) => (div_le_iff₀ p).2 ?_)
  have a := len_twist s X (ball (t - s))
  simp only [twist_ball, add_sub_cancel] at a
  linarith [len_eq_of_le_left (twist_le X p.le) (ball t), congrArg (len X) (sup_comm (twist s X) (ball t)), len_eq_of_le_right X (ball_le_ball (sub_le_self t p.le)),
    le_mul_rk_lead X (sub_le_self t p.le)]

theorem exists_trim (m : a ∈ Y.forms (std n w)) (u t) (p : 0 < θ) : ∃ c, Y.gauss.Integral (std n u) c ∧ Y.gauss.Vanishes (std n (u + w)) (-t - θ) (a * c) ∧
    θ * (vol Y u - vol Y (u + w) * Y.gauss.mean fun y => tail t (Bop.val (a y))) ≤ vol Y u * Y.gauss.length 0 θ c := by
  wlog o : Off Y.sites a generalizing a with H
  · obtain ⟨g, o⟩ := Y.exists_off Y.countable m
    have e (c : Bop K) : tail t (Bop.val (g • c)) = tail t (Bop.val c) := .trans (congrArg₂ gens (Bop.lattice_perm ..) (by simp)) (gens_move g _ (ball (-t)))
    obtain ⟨c, i, k, l⟩ := H (Y.perm_mem g m) o
    exact ⟨g⁻¹ • c, i.perm _, by simpa [smul_mul'] using k.perm g⁻¹, by simpa only [Pi.smul_apply, e, Frames.List.length_perm] using l⟩
  have act : Y.Acts (std n u) (std n (u + w)) a := acts m o
  let B := (Y.act (std n u) (std n (u + w)) a).submodulePreimage (twist (-t - θ) (Y.gauss.lattice _))
  obtain ⟨c, int, -, -, long, zero⟩ := Y.gauss.exists_form (inf_le_left (a := Y.gauss.lattice _) (b := B))
  refine ⟨c, int, zero act (act_le_iff.2 inf_le_right), ?_⟩
  have bdd := Y.gauss.bounded (std n u)
  have window (c : Bop K) : lenIn (-t - θ) (-t - θ + θ / 2) c ≤ θ / 2 * tail t (Bop.val c) := (le_mul_rk_lead _ (by linarith)).trans <| by
    rw [add_sub_cancel_left]; gcongr
    simpa [lead_eq_bot (le_refl (ball (-t) : K.Mod Unit)) (show -t - θ + θ / 2 < -t by linarith)] using!
      excess_lead_le_gens (-t - θ + θ / 2) c.lattice (ball (-t)) (c.lattice_within.trans_le le_sup_right)
  have few : gens (Y.gauss.lattice _) B ≤ vol Y (u + w) * Y.gauss.mean fun y => tail t (Bop.val (a y)) := by
    refine le_of_mul_le_mul_left ?_ (half_pos p)
    rw [mul_left_comm, ← Weight.const_mul]
    refine le_trans ?_ ((Y.gauss.len_jets (std n (u + w)) _ _ m o).trans_le (mul_le_mul_of_nonneg_left (Y.gauss.mean.mono fun y => window (a y)) (rk_nonneg _)))
    have le : (Y.gauss.jet _ (std n (u + w))).act ((Y.act (std n u) (std n (u + w)) a).act (Y.gauss.lattice _)) ≤ (Y.gauss.onJets _ a).act (lat (Y.gauss.jets _)) := by
      rw [Y.gauss.act_jet act]; exact act_mono _ (by simpa using Y.gauss.jet_le (std n u) (std n (u + w)))
    have k := FilledFibreForms.diag_within (t := 0) (M := lat (Y.gauss.jets (std n (u + w)))) (Y.gauss.value a)
    refine le_trans (mul_le_mul_of_nonneg_left (le_trans ?_ (gens_mono le le_rfl (k.trans_le le_sup_right))) (half_pos p).le) (gens_le_window _ k (half_pos p).le)
    rw [← Map.gens_act, ← gens_inf, Map.gens_act (Y.gauss.jet ..), ← gens_inf _ (Lin.Map.submodulePreimage ..)]
    exact gens_anti _ (le_inf inf_le_left ((Y.gauss.le_twist_iff (inf_le_left.trans (act.act_le_sub _))).2 (by simpa only [Generate.height_std, sub_zero] using act_le_iff.2 inf_le_right)))
  have x := len_sup_twist_le (Y.gauss.lattice _) (Y.gauss.lattice _ ⊓ B) p.le
  have e := len_eq_of_le_left (inf_le_left (a := Y.gauss.lattice _) (b := B)) (twist θ (Y.gauss.lattice _))
  specialize long θ
  rw [gens_inf] at x; rw [len_twist_self _ p.le, Y.gauss.span_lattice] at e
  simp only [Frames.List.depth, Generate.height_std, neg_zero, sub_zero, vol] at long few ⊢
  linear_combination x + e + long + θ * few

variable (Y) in
theorem exists_trimmed (w) (p : 0 < e) : ∃ δ > 0, ∀ {d : ℝ} {c f : Y.Pt → Bop K} {x : Y.Pt → K.Map Unit Unit}, Y.Narrow δ c → f ∈ Y.forms (std n w + δ • std n 1) →
    (Y.gauss.mean fun y => rk (x y * Bop.val (c y) - Bop.val (f y)).range) ≤ δ → (Y.gauss.mean fun y => Map.tail d (x y)) ≤ δ →
      ∃ r ∈ Y.forms ((e - δ) • std n 1), Map.Flat Y e e (c * r) ∧ Y.gauss.Vanishes (std n w + e • std n 1) (-d - e) (f * r) := by
  let u : Fin 2 → ℝ := fun _ => e / 3
  have pu (k) : 0 < u k := by positivity
  have pv := vol_pos (Y := Y) pu
  have cont := continuous_vol (Y := Y)
  obtain ⟨δ, pδ, thin, first, second⟩ : ∃ δ > 0, δ < e / 3 ∧ vol Y ((fun _ => δ) + u) * (1 - e / 2) < vol Y u * (1 - δ - δ) ∧
      vol Y (u + (w + (fun _ => δ) + u)) * (δ + δ) < vol Y u * (e / 2) := Eventually.exists_gt <| (gt_mem_nhds (by positivity)).and <|
    (ContinuousAt.eventually_lt (by fun_prop) (by fun_prop) (by simp [← Pi.zero_def]; nlinarith)).and (ContinuousAt.eventually_lt (by fun_prop) (by fun_prop) (by simp [p, pv]))
  refine ⟨δ, pδ, fun {d c f x} narrow mem near tails => ?_⟩
  obtain ⟨r, mr, int, long⟩ := Y.exists_saturated (E := std n u) narrow.mem (by simpa [Filling.Divisor.Ample] using pu) pδ
  replace mem := Y.mul_mem mem mr
  specialize long e p.le
  simp only [smul_std, ← map_add, Frames.List.depth, Generate.height_std, neg_zero, sub_zero] at mem int long ⊢
  obtain ⟨s, is, zero, full⟩ := exists_trim mem u d p
  have small : (Y.gauss.mean fun y => tail d (Bop.val ((f * r) y))) ≤ δ + δ := by
    refine le_trans ?_ (add_le_add near tails); rw [← Weight.map_add]
    refine Y.gauss.mean.mono_ae ((Map.deep_of_integral int (Generate.height_std _)).mono fun y i => ?_)
    have k := Map.tail_mul (x y) (Bop.val ((c * r) y)) d 0
    rw [add_zero, show tail 0 (Bop.val ((c * r) y)) = 0 from gens_of_le (by rwa [neg_zero]), zero_add] at k
    change tail d _ ≤ rk _ + _
    grw [show Bop.val ((f * r) y) = x y * Bop.val ((c * r) y) + (x y * Bop.val (c y) - Bop.val (f y)) * -Bop.val (r y) by simp only [Pi.mul_apply, map_mul]; noncomm_ring,
      Map.tail_add, k, Map.tail_le (_ * _), (Map.rk_mul_le ..).1]
  have total := int.mul is (map_add ..).symm
  refine ⟨r * s, forms_mono (Y.mul_mem' mr is.1 (map_add ..).symm) fun _ => by dsimp [u]; linarith, ⟨?_, ?_⟩, ?_⟩ <;> rw [← mul_assoc]
  · rw [smul_std]; exact Generate.widen total (Generate.std_mono fun _ => by dsimp [u]; linarith)
  · have mul := Y.gauss.mean.mono_ae (f := fun y => lenIn 0 e ((c * r) y) + lenIn 0 e (s y)) (g := fun y => lenIn 0 e ((c * r * s) y) + e) <| by
      filter_upwards [Map.deep_of_integral int (Generate.height_std _), Map.deep_of_integral is (Generate.height_std _), Map.deep_of_integral total (Generate.height_std _)] with y a b k
      rw [FilledFibreForms.lenIn_eq a, FilledFibreForms.lenIn_eq b, FilledFibreForms.lenIn_eq k, add_comm, Pi.mul_apply _ s, Generate.lattice_mul]; exact (le_len_comp _ a b p).trans_eq (by simp only [Nat.card_unique, Nat.cast_one, mul_one])
    rw [Weight.map_add, Weight.map_add, Map.mean_const] at mul
    have a : e * (1 - e / 2) ≤ Y.gauss.length 0 e (c * r) := le_of_mul_le_mul_left (a := vol Y ((fun _ => δ) + u)) (by
      have := Y.unit_pos; have := (std n u).volume_nonneg
      simp only [vol, Y.rk_frame] at first ⊢; linear_combination e * first + Y.unit * long + e * Y.unit * (std n u).volume * narrow.rank) (vol_pos fun k => add_pos pδ (pu k))
    have b : e * (1 - e / 2) ≤ Y.gauss.length 0 e s := le_of_mul_le_mul_left (by
      linear_combination full + e * second + e * mul_le_mul_of_nonneg_left small (vol_nonneg (Y := Y) (u + (w + (fun _ => δ) + u)))) pv
    simp only [smul_std, Frames.List.depth, Generate.height_std, neg_zero, sub_zero, Frames.List.length] at a b ⊢; linarith
  exact zero.change (forms_mono zero.mem fun _ => by dsimp [u]; linarith) (by simp)

end SteinbergForms.Canonical.Folding.Cores
