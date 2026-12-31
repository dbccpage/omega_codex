import Gln.GaussianModel.Foundations.Moduli.PrimeMultiplicityOne.Point

noncomputable section
namespace GaussianFoundations.Moduli.Once
open Lin.Sub Filter Topology Sheaf Places MeasureTheory Set GaussianFoundations.Flow SmoothCurve
variable {L : Lin} [World L] [Sheaves L] [Places L] {c : SmoothCurve L} {v : L.Place} {J : L.Place → ℝ} {φ ψ : line → ℝ} {a b s t ℓ : ℝ}

def strip (a s t : ℝ) : line → ℝ := onLine ((Ico s t).indicator fun _ => a)

theorem strip_apply (z) : strip a s t z = if s ≤ line.pos z ∧ line.pos z < t then a else 0 := by simp [strip, indicator]

theorem profile_strip (n : 0 ≤ a) : IsProfile (strip a s t) := isProfile_onLine.2 ⟨indicator_nonneg fun _ _ => n,
  (integrableOn_const (by simp)).integrable_indicator measurableSet_Ico, .intro isCompact_Icc fun _ h => indicator_of_notMem (mt (Ico_subset_Icc_self ·) h) _⟩

theorem integral_strip (l : s ≤ t) : ∫ z, strip a s t z = a * (t - s) := mass_onLine.trans (by simp [l, mul_comm])

theorem excess_kernel_le_integral_sub (p : IsProfile φ) (q : IsProfile ψ) (l : φ ≤ ψ) (k) : exc (c.K k φ) (c.K k ψ) ≤ (∫ z, ψ z) - ∫ z, φ z := by
  have := integral_mono p.2 q.2 l
  rw [excess_of_ge₂ (c.K_anti p q l k), c.rk_K p, c.rk_K q]; grind

variable (c J t) in
def Turned : Prop := ∀ ⦃γ γ'⦄, c.Tame γ → c.Tame γ' → (∀ ξ ∈ tsupport γ, γ ξ / Real.exp t + 1 < γ' (ξ + t)) →
  ∀ᶠ k in atTop, sheaf (c.kernel k γ') ≤ sheaf (c.kernel k γ) ⊔ sheaf (c.σ.van k J)

variable [Regularity c] (h : line.HasLength (c.stab v) ℓ)
include h

theorem val_strip (n : 0 ≤ a) (s k) : val v (c.K k (strip a s (s + ℓ))) = val v (c.K k (strip a 0 ℓ)) := by
  have p {s t} : IsProfile (strip a s t) := profile_strip n
  have split {s m} (l : s ≤ m) (l' : m ≤ s + ℓ) : val v (c.K k (strip a s (s + ℓ))) = val v (c.K k (strip a s m)) ⊓ val v (c.K k (strip a m (s + ℓ))) := by
    rw [show strip a s (s + ℓ) = strip a s m ⊔ strip a m (s + ℓ) by funext z; simp only [Pi.sup_apply, strip_apply]; grind]
    refine (c.isRegular_place v).map_K_sup p p (fun z z' x y u => ?_) k
    obtain ⟨i, e⟩ := h.dvd _ u
    rw [line.pos_mul, line.pos_inv] at e; simp only [strip_apply] at x y
    have lo : (0 : ℝ) < i := pos_of_mul_pos_left (b := ℓ) (by rw [← e]; clear e; grind) h.pos.le
    have hi : (i : ℝ) < 1 := (mul_lt_iff_lt_one_left h.pos).1 (by rw [← e]; clear e; grind)
    norm_cast at lo hi; omega
  have step {s m} (l : s ≤ m) (l' : m ≤ s + ℓ) : val v (c.K k (strip a s (s + ℓ))) = val v (c.K k (strip a m (m + ℓ))) := by
    obtain ⟨u, mem, e⟩ := h.mem
    rw [split l l', split l' (by simpa), show strip a (s + ℓ) (m + ℓ) = line.shift u (strip a s m) by
      funext z; simp only [Flow.shift, strip_apply, line.pos_mul, line.pos_inv, e]; grind, c.K_shift p, c.mem_stab.1 mem _ (c.alg_K _ _), inf_comm]
  refine (IsLocallyConstant.apply_eq_of_preconnectedSpace (f := fun s => val v (c.K k (strip a s (s + ℓ)))) ?_ s 0).trans (by simp)
  refine (IsLocallyConstant.iff_eventually_eq _).2 fun s => ?_
  filter_upwards [Icc_mem_nhds (sub_lt_self s h.pos) (lt_add_of_pos_right s h.pos)] with m i
  exact (le_total s m).elim (fun l => (step l i.2).symm) fun l => step l (by linarith [i.1])

theorem part_strip (n : 0 ≤ a) (s) : part c v J (strip a s (s + ℓ)) = part c v J (strip a 0 ℓ) := funext fun k => by rw [part, val_strip h n, part]

theorem Turned.step (T : Turned c J t) (n : 0 ≤ a) (l : a / Real.exp t + 1 < b) : Nearly (part c v J (strip b 0 ℓ)) (part c v J (strip a 0 ℓ)) := by
  obtain ⟨m, l, l'⟩ := exists_between l
  obtain ⟨a', lo, hi⟩ := exists_between ((div_lt_iff₀ (Real.exp_pos t)).1 (lt_sub_iff_add_lt.2 l))
  have m0 : 0 ≤ m := le_trans (by positivity) l.le
  have b0 := m0.trans l'.le
  rw [← part_strip h b0 t]
  refine .sup (tendsto_of_le (by simp) (4 * b) fun ε p => ?_) (.of_le (.of_forall fun _ => le_sup_right))
  obtain ⟨γ, g, le, ge, s⟩ := exists_plateau c n lo p 0 ℓ
  obtain ⟨γ', g', le', ge', s'⟩ := exists_plateau c m0 l' p (t - ε) (t + ℓ + ε)
  refine (T g g' fun ξ i => ?_).mono fun k T => ?_
  · have i := closure_minimal (s.trans Ioo_subset_Icc_self) isClosed_Icc i
    linarith [ge' (ξ + t) ⟨by linarith [i.1], by linarith [i.2]⟩, (div_lt_iff₀ (Real.exp_pos t)).2 ((le ξ).trans_lt hi)]
  replace T := (Places.image v).mono T
  rw [image_sup, image_sheaf v (g.bdl k), image_sheaf v (g'.bdl k), image_sheaf v (c.finiteHeight_of_const (c.σ.vanLaws.const ..))] at T
  have wide : val v (c.K k (strip b (t - ε - ε) (t + ℓ + ε + ε))) ≤ part c v J (strip a 0 ℓ) k := by
    refine ((val v).mono (c.K_anti g'.profile (profile_strip b0) (fun z => ?_) k)).trans
      (T.trans (sup_le_sup_right ((val v).mono (c.K_anti (profile_strip n) g.profile (fun z => ?_) k)) _)) <;> rw [strip_apply] <;> split_ifs with i
    exacts [le' _, (not_not.1 fun z => i (Ioo_subset_Ico_self (s' z))).le, ge _ ⟨i.1, i.2.le⟩, g.nonneg _]
  have := h.pos
  grw [← wide, Spec.excess_spec_le, excess_kernel_le_integral_sub (profile_strip b0) (profile_strip b0) fun z => by simp only [strip_apply]; grind,
    integral_strip (by linarith), integral_strip (by linarith)]
  linarith

theorem Turned.stable (T : Turned c J t) (p : 0 < t) (n : 0 ≤ a) (l : a / Real.exp t + 1 < a) (n' : 0 ≤ b) :
    Nearly (part c v J (strip a 0 ℓ)) (part c v J (strip b 0 ℓ)) := by
  obtain ⟨η, pos, e⟩ := exists_pos_add_of_lt' l
  have key (i : ℕ) : Nearly (part c v J (strip a 0 ℓ)) (part c v J (strip (a + i * η) 0 ℓ)) := by
    induction i with
    | zero => exact .of_le (by simp)
    | succ i ih =>
      refine ih.trans (T.step h (by positivity) ?_)
      rw [add_div]; push_cast; linarith [div_lt_self (a := (i + 1) * η) (by positivity) (Real.one_lt_exp_iff.2 p)]
  obtain ⟨i, big⟩ := exists_nat_gt (b / η)
  rw [div_lt_iff₀ pos] at big
  exact (key i).mono (fun _ => le_rfl) fun k => sup_le_sup_right ((val v).mono
    (c.K_anti (profile_strip n') (profile_strip (by positivity)) (fun z => by simp only [strip_apply]; split <;> linarith) k)) _

end GaussianFoundations.Moduli.Once
