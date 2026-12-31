import Gln.GaussianModel.AllRanks.ModeratePlaces.LatticeLimit

noncomputable section
namespace FormsAsCovers.Blur.Skoda
open GaussianFoundations.Laurent QuaternionForms Grand.Place Filter Topology Finset
open scoped ENNReal

section
variable {K E : Type} [OpField K] [VField E] {e : ℕ → K} {t a a' : ℕ} {m m' : K}

def Shifts (e : ℕ → K) (a : ℕ) (m : K) : Prop := ∀ s, e (s + a) ∣ m * e s

theorem Shifts.mul (h : Shifts e a m) (k : Shifts e a' m') : Shifts e (a' + a) (m * m') := fun s => by
  rw [← add_assoc, mul_assoc]; exact (h _).trans (mul_dvd_mul_left m (k s))

theorem Shifts.pow (h : Shifts e a m) (k : ℕ) : Shifts e (k * a) (m ^ k) := by
  induction k with
  | zero => simp [Shifts]
  | succ k ih => rw [pow_succ', Nat.succ_mul]; exact h.mul ih

theorem poleAt_eq {P : Series K E} {w : E} (b : P.IsBasis t e w) (h : Grand.Place.IsChain t e) (i : ∀ s, e s * e s = e s) (m : K) (l : ℕ) :
    poleAt (-l) (Ring.inverse w * P.const m * w) = .ofReal (∑ s ∈ range (t - l), ‖(1 - e (s + l)) * (m * e s)‖) := by
  obtain ⟨f, f₀, f₁⟩ : ∃ f : ℕ → K, (∀ s < l, f s = 0) ∧ ∀ s, f (s + l) = m * e s :=
    ⟨fun s => if s < l then 0 else m * e (s - l), fun _ k => by simp [k], by simp⟩
  have cases (s : ℕ) : f s = 0 ∨ ∃ r, s = r + l := (lt_or_ge s l).imp (f₀ s) fun _ => ⟨s - l, by omega⟩
  choose p pe pm span r using fun s => exists_sum_image (i s) (f s)
  have step (s) : f (s + 1) ∣ f s := by
    obtain z | ⟨s, rfl⟩ := cases s
    · simp [z]
    · rw [add_right_comm, f₁, f₁]; exact mul_dvd_mul_left m (h.step s)
  have c : Grand.Place.IsChain t p := ⟨fun s => by
    obtain ⟨x, y, q⟩ := span s
    exact q ▸ dvd_add (((pe _).trans (h.step s)).mul_right x) (((pm _).trans (step s)).mul_right y),
    let ⟨y, q⟩ := pe t; isUnit_of_mul_isUnit_left (q ▸ h.top)⟩
  obtain ⟨w', b', -⟩ := P.exists_basis c
  have d {s x} (k : p s ∣ x) : w' ∣ᵥ P.var ^ s * P.const x := by
    obtain ⟨y, rfl⟩ := k; simpa [mul_assoc] using (b'.divides s).mul_right (P.int y)
  have comm (s) : P.var ^ l * P.const m * (P.var ^ s * P.const (e s)) = P.var ^ (s + l) * P.const (f (s + l)) := by
    rw [f₁, map_mul, add_comm, pow_add, ((P.central _).pow_left s).symm.mul_mul_mul_comm]
  obtain ⟨u, row⟩ := exists_isRow w (P.var ^ l * P.const m * w)
  have d₁ : w' ∣ᵥ u := row.divides (by simpa using b.least (m := 1) fun s => by simpa using d (pe s)) (b.least fun s => comm s ▸ d (pm _))
  have d₂ : u ∣ᵥ w' := one_mul w' ▸ b'.least fun s => by
    obtain ⟨x, y, q⟩ := span s
    have k : u ∣ᵥ P.var ^ s * P.const (f s) := by
      obtain z | ⟨s, rfl⟩ := cases s
      · exact ⟨0, by simp, by simp [z]⟩
      · exact comm s ▸ row.right.trans ((b.divides s).mul_left _)
    convert ((row.left.trans (b.divides s)).mul_right (P.int x)).add (k.mul_right (P.int y)) using 1
    rw [q]; simp [mul_add, mul_assoc]
  have vu := b'.int.trans d₁.v_le
  have lu := (d₂.len_le.antisymm d₁.len_le).trans b'.len
  have row' := row.mul_left (Ring.inverse w)
  rw [Ring.inverse_mul_cancel _ b.isUnit, mul_assoc, ← ((P.central _).pow_left l).left_comm, ← mul_assoc _ _ w] at row'
  obtain ⟨un, int, -, n⟩ := row'.of_one
  have q : u * Ring.inverse (Ring.inverse w * u) = w :=
    (isUnit_ringInverse.2 b.isUnit).mul_left_cancel (by rw [← mul_assoc, Ring.mul_inverse_cancel _ un, Ring.inverse_mul_cancel _ b.isUnit])
  have k := len_mul vu int
  rw [q, n, lu, b.len, add_comm, pole_eq_poleAt, (P.within.pow l).poleAt_mul_left, mul_one, zero_sub] at k
  rw [ENNReal.eq_sub_of_add_eq ENNReal.ofReal_ne_top k.symm, ← ENNReal.ofReal_sub _ (sum_nonneg (by simp [GaussianFoundations.Laurent.rank_le_one])), ← sum_sub_distrib]
  simp only [r, sub_sub_sub_cancel_left, add_sub_cancel_left, ← f₁]
  refine congrArg _ (sum_of_injOn (· + l) (by simp [Set.InjOn]) (fun s => by simp; omega) (fun s k n => ?_) fun _ _ => rfl).symm
  obtain z | ⟨s, rfl⟩ := cases s
  · simp [z]
  · simp at k n; omega

end

structure Limit {K : ℕ → Type} [∀ n, OpField (K n)] (t : ℕ → ℕ) (e : ∀ n, ℕ → K n) where
  E : Type
  [field : VField E]
  frame : Frame
  map : (∀ n, K n) → E
  smul {g : 𝔖} : g • frame = frame → ∀ m, map (g • m) = g • map m
  one : map 1 = 1
  add {a a' : ℕ} {m m' : ∀ n, K n} : (∀ n, Shifts (e n) a (m n)) → (∀ n, Shifts (e n) a' (m' n)) → map (m + m') = map m + map m'
  mul {a a' : ℕ} {m m' : ∀ n, K n} : (∀ n, Shifts (e n) a (m n)) → (∀ n, Shifts (e n) a' (m' n)) → map (m * m') = map m * map m'
  le_v {a : ℕ} {m : ∀ n, K n} : (∀ n, Shifts (e n) a (m n)) → (-a : ℝ) ≤ v (map m)
  rank_le {r : ℝ} {m : ∀ n, K n} : (∀ᶠ n in atTop, ‖m n‖ ≤ r) → ‖map m‖ ≤ r
  near {a : ℕ} {m m' : ∀ n, K n} : (∀ n, Shifts (e n) a (m n)) → Tendsto (fun n => ‖m n - m' n‖) atTop (𝓝 0) → map m' = map m
  len_le {a : ℕ} {m : ∀ n, K n} : (∀ n, Shifts (e n) a (m n)) → (∀ n, IsUnit (m n)) → len (map m) ≤ pole (map m)
  le_poleAt {a l : ℕ} {r : ℝ} {m : ∀ n, K n} : (∀ n, Shifts (e n) a (m n)) →
    (∀ᶠ n in atTop, r ≤ ∑ s ∈ range (t n - l), ‖(1 - e n (s + l)) * (m n * e n s)‖) → .ofReal r ≤ poleAt (-l) (map m)

attribute [instance] Limit.field

theorem nonempty_limit {K : ℕ → Type} [∀ n, OpField (K n)] {t : ℕ → ℕ} {e : ∀ n, ℕ → K n} (chain : ∀ n, Grand.Place.IsChain (t n) (e n))
    (idem : ∀ n s, e n s * e n s = e n s) : Nonempty (Limit t e) := by
  choose E _ P using fun n => exists_series (K n)
  replace P := fun n => (P n).some
  choose w hw _ using fun n => (P n).exists_basis (chain n)
  obtain ⟨c, hc⟩ : ∃ c : (∀ n, K n) → ∀ n, E n, ∀ m n, c m n = Ring.inverse (w n) * (P n).const (m n) * w n := ⟨_, fun _ _ => rfl⟩
  have low {a} {m : ∀ n, K n} (r : ∀ n, Shifts (e n) a (m n)) (n) : (-a : ℝ) ≤ v (c m n) := hc m n ▸ (hw n).le_v (r n)
  have tight {a} {m : ∀ n, K n} (r : ∀ n, Shifts (e n) a (m n)) : Tight (hyperfilter ℕ) (c m) := .of_v (low r)
  obtain ⟨f, lies⟩ := exists_frame w
  refine ⟨_, f, fun m => ulim (hyperfilter ℕ) (c m), fun {g} i m => ?_, ?_, fun r r' => ?_, fun r r' => ?_, fun r => Lim.le_v _ (.of_forall (low r)),
    fun h => Lim.rank_le _ (Nat.hyperfilter_le_atTop (h.mono fun n l => ?_)), fun r h => (Ultra.of_near (tight r) (Nominal.lies _) ?_).2, fun {a m} r u => ?_,
    fun {a l s m} r h => ?_⟩
  · have k : g • w = w := lies.fixed (Set.forall_mem_range.2 fun s => congrArg (·.toFun s) i)
    rw [← Lim.map_smul]
    exact congrArg _ (funext fun n => by simp [hc, show g • w n = w n from congrFun k n])
  · rw [← Lim.map_one (ulim _)]
    exact congrArg _ (funext fun n => by simp [hc, Ring.inverse_mul_cancel _ (hw n).isUnit])
  · rw [← Lim.map_add _ (tight r) (tight r')]
    exact congrArg _ (funext fun n => by simp [hc, mul_add, add_mul])
  · rw [← Lim.map_mul _ (tight r) (tight r')]
    exact congrArg _ (funext fun n => by simp [hc, mul_assoc, Ring.mul_inverse_cancel_left _ _ (hw n).isUnit])
  · grw [hc, rank_mul_le_mid, NHom.rank_map, l]
  · refine squeeze_zero (by simp) (fun n => ?_) (h.mono_left Nat.hyperfilter_le_atTop)
    grw [hc, hc, ← sub_mul, ← mul_sub, ← map_sub, rank_mul_le_mid, NHom.rank_map]
  · have k := (ulim _).lawTo (tight r)
    rw [← (k.tendsto_pole (.of_forall (low r))).liminf_eq]
    exact k.len_le_liminf.trans (by simp only [hc, (hw _).len_eq (u _), le_rfl])
  · have p (n) := ((P n).within.pow l).le
    have q (n) := le_v_mul (p n) (low r n)
    have k := ((ulim (hyperfilter ℕ)).lawTo (.of_v q)).tendsto_pole (.of_forall q)
    rw [Lim.map_mul _ (.of_v p) (tight r)] at k
    refine (ge_of_tendsto k (Nat.hyperfilter_le_atTop (h.mono fun n h => ?_))).trans ?_
    · rw [pole_eq_poleAt, ((P n).within.pow l).poleAt_mul_left, mul_one, zero_sub, hc, poleAt_eq (hw n) (chain n) (idem n)]
      exact ENNReal.ofReal_le_ofReal h
    · simpa [pole_eq_poleAt] using poleAt_mul_le_of_left (Lim.le_v (ulim (hyperfilter ℕ)) (.of_forall p)) 0 _

end FormsAsCovers.Blur.Skoda
