import Gln.GaussianModel.SteinbergForms.Canonical.LimitFibre.Graph.TorsionPointBall
import Gln.GaussianModel.SteinbergForms.Local.PointTubes
import Gln.GaussianModel.SteinbergForms.Leaf.Weight.LinearForms

namespace SteinbergForms.Canonical.Graph
open SteinbergRankThree.Datum (ℓ)
open SteinbergRankThree.Half (Cl)
open Leaf Leaf.Roots Leaf.Curve Filter Topology
open scoped NNReal

variable [SteinbergRankThree.Datum] {α ι R S : Type} [CommRing R] [CommRing S] {l : Filter α} {v : α → Valuation R ℝ≥0} {w : α → Valuation S ℝ≥0} {s t : ℝ}

def Faint (l : Filter α) (v : α → Valuation R ℝ≥0) (t : ℝ) (f : α → R) : Prop := ∀ s < t, ∀ᶠ i in l, v i (f i) ≤ pw s

abbrev Wee (l : Filter α) (t : ℝ) (a : α → ℂ_[ℓ]) : Prop := Faint l (fun _ => NormedField.valuation) t a

theorem one_lt_power_of_neg (h : s < 0) : 1 < pw s := by simpa using powNeg_lt_powNeg_iff.2 h

namespace Faint
variable {f g : α → R} {a : α → S}

theorem of_le (h : ∀ᶠ i in l, v i (f i) ≤ pw t) : Faint l v t f := fun _ o => h.mono fun _ h => h.trans (negPower_anti o.le)
theorem mono (h : Faint l v t f) (o : s ≤ t := by first | norm_num | linarith) : Faint l v s f := fun _ k => h _ (k.trans_le o)
theorem le (h : Faint l w t a) (o : ∀ᶠ i in l, v i (f i) ≤ w i (a i)) : Faint l v t f := fun s k => (h s k).mp (o.mono fun _ => le_trans)
theorem congr (h : Faint l v t g) (e : ∀ i, f i = g i := by intro; beta_reduce; ring) : Faint l v t f := funext e ▸ h
theorem zero : Faint l v t fun _ => 0 := of_le (by simp)
theorem one : Faint l v 0 fun _ => 1 := of_le (by simp)
theorem add (h : Faint l v t f) (k : Faint l v t g) : Faint l v t fun i => f i + g i := fun s o => (k s o).mp ((h s o).mono fun _ => Valuation.map_add_le _)
theorem sub (h : Faint l v t f) (k : Faint l v t g) : Faint l v t fun i => f i - g i := fun s o => (k s o).mp ((h s o).mono fun _ => Valuation.map_sub_le _)

theorem sum [Fintype ι] {f : ι → α → R} (h : ∀ j, Faint l v t (f j)) : Faint l v t fun i => ∑ j, f j i :=
  fun s o => (eventually_all.2 (h · s o)).mono fun _ h => Valuation.map_sum_le _ fun j _ => h j

theorem mul (h : Faint l v s f) (k : Faint l v t g) : Faint l v (s + t) fun i => f i * g i := fun r o => by
  filter_upwards [h ((r + s - t) / 2) (by linarith), k ((r + t - s) / 2) (by linarith)] with i h k
  grw [map_mul, h, k, ← pw_add]; exact negPower_anti (by linarith)

theorem times (h : Faint l v 0 f) (k : Faint l v t g) : Faint l v t fun i => f i * g i := zero_add t ▸ h.mul k

theorem of_unit (h : Tendsto (fun i => v i (f i)) l (𝓝 1)) : Faint l v 0 f := fun _ o => h.eventually_le_const (one_lt_power_of_neg o)

theorem cancel (h : Tendsto (fun i => v i (f i)) l (𝓝 1)) (k : Faint l v t fun i => f i * g i) : Faint l v t g := fun s o => by
  filter_upwards [k ((t - s) / 2 + s) (by linarith), h.eventually_const_le (powNeg_lt_one_iff.2 (half_pos (sub_pos.2 o)))] with i k h
  rw [map_mul, pw_add] at k
  exact le_of_mul_le_mul_left ((mul_le_mul' h le_rfl).trans k) (negPower_pos _)

theorem unit (k : Faint l v t fun i => f i - g i) (p : 0 < t := by norm_num) : Tendsto (fun i => v i (f i)) l (𝓝 1) ↔ Tendsto (fun i => v i (g i)) l (𝓝 1) := by
  have o := powNeg_lt_one_iff.2 (half_pos p)
  constructor <;> refine fun h => h.congr' ?_ <;> filter_upwards [k _ (half_lt_self p), h.eventually_const_lt o] with i k h
  exacts [(Valuation.map_eq_of_sub_lt _ ((Valuation.map_sub_swap ..).trans_lt (k.trans_lt h))).symm, (Valuation.map_eq_of_sub_lt _ (k.trans_lt h)).symm]

end Faint

noncomputable def flat : ℂ_[ℓ] → Tilted := Function.surjInv untilt_surjective
@[simp] theorem untilt_flat (c) : untilt (flat c) = c := Function.surjInv_eq ..
@[simp] theorem nnnorm_flat (c) : ‖flat c‖₊ = ‖c‖₊ := by simpa [-untilt_flat] using congrArg nnnorm (untilt_flat c)

theorem size_of_le {b : Roots ℂ_[ℓ]} (h : (b - unity).height ≤ pw 4) : b.size = 1 := size_of_near (h.trans_lt ((powNeg_lt_powNeg_iff.2 (by norm_num)).trans_le base_mem.1))

theorem leg_xi_le {b : Roots ℂ_[ℓ]} (h : (b - unity).height ≤ pw 4) : b.leg (xi unity) ≤ pw 2 := by
  have one := size_of_le h
  have U := (isLeg (ne_of_one one)).toUnder
  have e : ‖(unity : Roots ℂ_[ℓ])‖₊ = ‖b‖₊ := by rw [nnnorm_eq (ne_of_one one), nnnorm_eq unity_ne_zero, one, size_unity]
  have k := U.fn_eq e.le
  rw [← xi_mul, map_mul, ← elementT, leg_eq_nnnorm_log one] at k
  have big : pw 2 ≤ b.leg (ex ((ℓ : ℚ_[ℓ])⁻¹ • unity) - 1) := le_of_not_gt fun lt => lt.not_ge <| base_mem.1.trans <| by
    rw [← height_eq one, height_of_size one, show pw (1 * ℓ / (ℓ - 1)) = ‖b‖₊ by rw [nnnorm_eq (ne_of_one one), one], ← U.ex_root e]
    exact pow_le_of_le_one zero_le (lt.le.trans (negPower_le_one.2 (by simp))) (NeZero.ne _)
  refine le_of_mul_le_mul_right ((mul_le_mul' le_rfl big).trans (k.ge.trans ?_)) (negPower_pos 2)
  grw [log_le_height, h, ← pw_add]; norm_num

theorem exists_teich (g : Curve) : ∃ w, ∀ b : Roots ℂ_[ℓ], (b - unity).height ≤ pw 4 → b.leg (g - teich w) ≤ pw 1 * gauss 1 g := by
  obtain rfl | ne := eq_or_ne g 0; · exact ⟨0, by simp⟩
  obtain ⟨w, -, H⟩ := (base_point (y := unity) (r := 1) (r' := 1) (by simp [size_unity])).reduce (p := one_pos) (f := fun _ => g) (Subalgebra.algebraMap_mem _ g)
    (mul_pos (negPower_pos 1) (pos_iff_ne_zero.2 (mt (gauss_eq_zero one_pos).1 ne)))
  obtain ⟨h, H⟩ := H ()
  have k := le_gauss_sub unity_ne_zero (w ()) (-h)
  simp only [size_unity] at H k
  have small : pw 1 * gauss 1 g ≤ gauss 1 g := mul_le_of_le_one_left' (negPower_le_one.2 zero_le_one)
  replace k : ‖w ()‖₊ ≤ gauss 1 g := le_of_le_max_negPower_mul one_pos <| k.trans <| by
    rw [show xi unity * -h - teich (w ()) = g - xi unity * h - teich (w ()) - g by ring]
    exact Valuation.map_sub_le _ (H.trans (max_le_max le_rfl small)) le_sup_right
  grw [k, max_self] at H
  have l : gauss 1 (xi unity * h) ≤ gauss 1 g := by
    rw [show xi unity * h = g - teich (w ()) - (g - xi unity * h - teich (w ())) by ring]
    exact Valuation.map_sub_le _ (Valuation.map_sub_le _ le_rfl (by simpa using k)) (H.trans small)
  rw [map_mul, gauss_xi unity_ne_zero one_pos, size_unity, max_self] at l
  refine ⟨w (), fun b o => ?_⟩
  rw [show g - teich (w ()) = xi unity * h + (g - xi unity * h - teich (w ())) by ring]
  refine Valuation.map_add_le _ ?_ ((leg_le_one (size_of_le o) _).trans H)
  grw [map_mul, leg_xi_le o, leg_le_one (size_of_le o), ← l, ← mul_assoc, ← pw_add]; norm_num

variable {b : α → Roots ℂ_[ℓ]} {f g : α → Curve} {a c : α → ℂ_[ℓ]}

structure Agree (l : Filter α) (b : α → Roots ℂ_[ℓ]) (f : α → Curve) (a : α → ℂ_[ℓ]) : Prop where
  near : ∀ᶠ i in l, (b i - unity).height ≤ pw 4
  out : ∃ g, Faint l (fun _ => gauss 1) 0 g ∧ Faint l (b · |>.leg) 1 (fun i => f i - g i) ∧ Wee l 1 fun i => a i - (g i).theta

namespace Agree

theorem exists_lead : Agree l b f a → ∃ w : α → Tilted, Faint l (b · |>.leg) 1 (fun i => f i - teich (w i)) ∧ Wee l 1 fun i => a i - untilt (w i) := by
  rintro ⟨near, g, bd, x, y⟩
  choose w H using fun i => exists_teich (g i)
  have k {b : α → Roots ℂ_[ℓ]} (h : ∀ᶠ i in l, (b i - unity).height ≤ pw 4) : Faint l (b · |>.leg) 1 fun i => g i - teich (w i) := fun s o => by
    filter_upwards [h, bd _ (sub_neg.2 o)] with i h bd
    grw [H i _ h, bd, ← pw_add, add_sub_cancel]
  exact ⟨w, (x.add (k near)).congr, (y.add ((k (b := fun _ => unity) (by simp)).le (f := fun i => (g i).theta - untilt (w i)) (by simp [leg_unity_eq]))).congr⟩

theorem faint (h : Agree l b f a) (o : t ≤ 1 := by norm_num) : Faint l (b · |>.leg) t f ↔ Wee l t a :=
  have ⟨w, x, y⟩ := h.exists_lead
  ⟨fun h => ((y.mono o).add ((h.sub (x.mono o)).le (f := (untilt <| w ·)) (by simp))).congr,
    fun h => ((x.mono o).add ((h.sub (y.mono o)).le (f := (teich <| w ·)) (by simp))).congr⟩

theorem unit (h : Agree l b f a) : Tendsto (fun i => (b i).leg (f i)) l (𝓝 1) ↔ Tendsto (‖a ·‖₊) l (𝓝 1) :=
  have ⟨w, x, y⟩ := h.exists_lead
  x.unit.trans (.trans (by simp) y.unit.symm)

theorem left : Agree l b f a → Faint l (b · |>.leg) 0 f
  | ⟨near, _, bd, x, _⟩ => ((x.mono zero_le_one).add (bd.le (near.mono fun _ h => leg_le_one (size_of_le h) _))).congr

theorem right (h : Agree l b f a) : Wee l 0 a := h.faint.1 h.left

theorem move (h : Agree l b f a) (x : Faint l (b · |>.leg) 1 fun i => g i - f i) (y : Wee l 1 fun i => c i - a i) : Agree l b g c :=
  ⟨h.1, h.2.imp fun _ h => ⟨h.1, (x.add h.2.1).congr, (y.add h.2.2).congr⟩⟩

theorem congr (h : Agree l b f a) (x : ∀ i, g i = f i) (y : ∀ i, c i = a i) : Agree l b g c := funext x ▸ funext y ▸ h

theorem of_gauss (near : ∀ᶠ i in l, (b i - unity).height ≤ pw 4) (h : Faint l (fun _ => gauss 1) 0 f) (e : ∀ i, a i = (f i).theta := by simp) : Agree l b f a :=
  ⟨near, f, h, .of_le (by simp), .of_le (by simp [e])⟩

theorem sub : Agree l b f a → Agree l b g c → Agree l b (fun i => f i - g i) fun i => a i - c i
  | ⟨n, _, h, x, y⟩, ⟨_, _, k, z, w⟩ => ⟨n, _, h.sub k, (x.sub z).congr, (y.sub w).congr fun _ => by rw [map_sub]; ring⟩

theorem mul (A : Agree l b f a) (B : Agree l b g c) : Agree l b (fun i => f i * g i) fun i => a i * c i :=
  have ⟨n, _, h, x, y⟩ := A; have ⟨_, _, k, z, w⟩ := B
  ⟨n, _, h.times k, (((A.left.times z).add (B.left.times x)).sub (x.mul z).mono).congr,
    (((A.right.times w).add (B.right.times y)).sub (y.mul w).mono).congr fun _ => by rw [map_mul]; ring⟩

variable (near : ∀ᶠ i in l, (b i - unity).height ≤ pw 4)

def ring : Subring (α → Curve × ℂ_[ℓ]) :=
  have z : Agree l b (fun _ => 0) fun _ => 0 := of_gauss near .zero
  { carrier := {p | Agree l b (p · |>.1) (p · |>.2)}
    zero_mem' := z
    one_mem' := of_gauss near .one
    neg_mem' h := (z.sub h).congr (by simp) (by simp)
    add_mem' h k := (Agree.sub h (z.sub k)).congr (by simp) (by simp)
    mul_mem' := mul }

include near

theorem sum [Fintype ι] {f : ι → α → Curve} {a : ι → α → ℂ_[ℓ]} (h : ∀ j, Agree l b (f j) (a j)) : Agree l b (fun i => ∑ j, f j i) fun i => ∑ j, a j i :=
  Agree.congr (Subring.sum_mem (ring near) (t := .univ) (f := fun j i => (f j i, a j i)) fun j _ => h j) (by simp [Prod.fst_sum]) (by simp [Prod.snd_sum])

theorem matrix {n} {F : α → Matrix (Fin n) (Fin n) Curve} {A : α → Matrix (Fin n) (Fin n) ℂ_[ℓ]} (h : ∀ j k, Agree l b (F · j k) (A · j k)) :
    Agree l b (F · |>.det) (A · |>.det) ∧ ∀ j k, Agree l b (fun i => (F i).adjugate j k) fun i => (A i).adjugate j k :=
  let M (i) : Matrix _ _ _ := .of fun j k => (F i j k, A i j k)
  ⟨Agree.congr (Local.det_mem (ring near) (M := M) h) (fun i => ((RingHom.fst Curve ℂ_[ℓ]).map_det (M i)).symm) fun i => ((RingHom.snd Curve ℂ_[ℓ]).map_det (M i)).symm,
    fun j k => Agree.congr (Local.adjugate_mem (ring near) (M := M) h j k) (fun i => congr($((RingHom.fst ..).map_adjugate (M i)) j k).symm)
      fun i => congr($((RingHom.snd ..).map_adjugate (M i)) j k).symm⟩

theorem of_fn {x : α → Roots ℂ_[ℓ]} (h : ∀ᶠ i in l, (x i).height ≤ pw 3) (k : Wee l 0 fun i => c i * log (x i)) (o : Wee l 0 fun i => c i * log (b i)) :
    Agree l b (fun i => teich (flat (c i)) * fn (x i)) fun i => c i * log (x i) := by
  choose a e le using fun i => exists_dist size_unity (x i)
  refine ⟨near, fun i => teich (flat (c i)) * fn (x i - a i • unity), k.le (.of_forall fun i => ?_), fun s lt => ?_, .of_le (by simp [-map_sub, theta_fn]; simp)⟩
  · rw [map_mul, ← height, e, leg_unity]; simp
  filter_upwards [near, h, o _ (sub_neg.2 lt)] with i near h o
  have : ‖a i‖₊ ≤ pw 1 := le_of_mul_le_mul_right (((mul_le_mul' le_rfl base_mem.1).trans ((le i).trans h)).trans (by rw [← pw_add]; norm_num)) (negPower_pos 2)
  rw [← mul_sub, ← map_sub, sub_sub_cancel, map_smul, map_mul, leg_smul (size_of_le near), ← elementT, leg_eq_nnnorm_log (size_of_le near), mul_left_comm]
  exact (mul_le_mul' this (by simpa using o)).trans (by rw [← pw_add (1 : ℝ) (s - 1), add_sub_cancel])

end Agree
end SteinbergForms.Canonical.Graph
