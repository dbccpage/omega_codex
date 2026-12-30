import Gln.GaussianModel.SteinbergForms.Canonical.Atoms.Tubes.Regions

noncomputable section
namespace SteinbergForms.Canonical.Graph
open SteinbergRankThree.Datum (ℓ)
open Leaf Leaf.Roots Filter Topology Set
open Leaf.Potential (Modulus lg log_negPower log_le_log₂ log_mul₂)
open SteinbergForms.Atom (SubIn)
open Filling (Wall)
open scoped NNReal Matrix

variable [SteinbergRankThree.Datum] {m r q : ℕ} {I O : Type} {𝒰 : Ultrafilter I} {out : I → O} {c : ℝ≥0} {D : I → Set (Roots ℂ_[ℓ])} {𝒜 : Set (Set (Pt (m + 1)))}
  {u : I → ℂ_[ℓ]} {y z : I → Pt (m + 1)} {t : ℝ}

def coord (u : ℂ_[ℓ]) (j : Fin 2 × Fin m) (z : Pt (m + 1)) : ℂ_[ℓ] := if j.1 = 0 then idem u z 0 j.2.succ / idem u z 0 0 else idem u z j.2.succ 0

theorem idem_eq {u} {z : Pt (m + 1)} (h : idem u z 0 0 ≠ 0) (j k) : idem u z j (.succ k) = idem u z j 0 * coord u (0, k) z := by
  simp only [coord, ↓reduceIte]; rw [← mul_div_assoc, eq_div_iff h, idem_minor]

theorem corner_eq {u} {z : Pt (m + 1)} (h : idem u z 0 0 ≠ 0) : idem u z 0 0 = (idem u z).trace - ∑ j, coord u (1, j) z * coord u (0, j) z := by
  simp only [Matrix.trace, Matrix.diag_apply, Fin.sum_univ_succ, idem_eq h]; simp [coord]

theorem Central.coord_le (h : Central 𝒰 u z) (j) : Wee 𝒰 0 fun i => Graph.coord (u i) j (z i) := by
  unfold Graph.coord; split; swap; · exact h.le _ _
  exact .cancel h.unit ((h.le 0 j.2.succ).le ((h.unit.eventually_ne one_ne_zero).mono fun _ o => by rw [mul_div_cancel₀ _ (by simpa using o)]))

theorem small_idem_of_small_coord (o : ∀ᶠ i in 𝒰, idem (u i) (z i) 0 0 ≠ 0) (tr : Wee 𝒰 0 fun i => (idem (u i) (z i)).trace) (h : ∀ j, Wee 𝒰 t fun i => coord (u i) j (z i)) (l : t ≤ 0) (j k) :
    Wee 𝒰 (t + t + t) fun i => idem (u i) (z i) j k := by
  have : Wee 𝒰 (t + t) fun i => idem (u i) (z i) j 0 :=
    j.cases (((tr.mono (by linarith)).sub (.sum fun j => (h (1, j)).mul (h (0, j)))).le (o.mono fun _ o => by rw [← corner_eq o])) fun j => (h (1, j)).mono (by linarith)
  exact k.cases (this.mono (by linarith)) fun k => (this.mul (h (0, k))).le (o.mono fun _ o => by rw [idem_eq o])

theorem Central.of_coords (h : Central 𝒰 u y) (g : LogBaseAsymptotic 𝒰 u z) (o : ∀ᶠ i in 𝒰, idem (u i) (z i) 0 0 ≠ 0)
    (e : ∀ j, Wee 𝒰 1 fun i => Graph.coord (u i) j (z i) - Graph.coord (u i) j (y i)) : Like 𝒰 u 1 y z := by
  replace o := o.and ((h.unit.eventually_ne one_ne_zero).mono fun _ => nnnorm_ne_zero_iff.1)
  have one (j : Fin m) (u) (z : Pt (m + 1)) : Graph.coord u (1, j) z = idem u z j.succ 0 := ite_eq_right one_ne_zero
  have this (j : Fin (m + 1)) : Wee 𝒰 1 fun i => idem (u i) (z i) j 0 - idem (u i) (y i) j 0 := by
    refine j.cases ?_ fun j => (e (1, j)).congr fun _ => by rw [one, one]
    refine ((h.trace.sub g.trace).sub (.sum fun j : Fin m => ((g.le j.succ 0).times (e (0, j))).add ((h.coord_le (0, j)).times (e (1, j))))).le
      (o.mono fun i o => le_of_eq (congrArg _ ?_))
    have a := corner_eq o.1; have b := corner_eq o.2
    simp only [one, mul_sub, sub_mul, Finset.sum_add_distrib, Finset.sum_sub_distrib, mul_comm (Graph.coord ..)] at a b ⊢
    linear_combination a - b
  intro j k
  cases k using Fin.cases with | zero => exact this j | succ k =>
  exact (((g.le j 0).times (e (0, k))).add ((h.coord_le (0, k)).times (this j))).le
    (o.mono fun i o => le_of_eq (congrArg _ (by linear_combination idem_eq o.1 j k - idem_eq o.2 j k)))

theorem Global.pow {ρ : Pt (m + 1) → ℝ≥0} (h : Global ρ) (k : ℕ) : Global (ρ · ^ k) := fun _ b => by
  induction k with | zero => exact ⟨1, .const 1, by simp⟩ | succ k ih => exact ih.mul (h b)

namespace Centre
variable (C : Centre m r 𝒰 out c D)

def sheet (i : I) : Set (Pt (m + 1)) := {z | Close r (C.A • z) ∧ z.base ∈ D i}

def slide (i : I) (j : Fin 2 × Fin m) (z : Pt (m + 1)) : ℝ≥0 := ‖coord (C.u i) j (C.A • z) - coord (C.u i) j (C.y i)‖₊

def chart (i : I) (t : ℝ) : Set (Pt (m + 1)) := {z ∈ C.sheet i | idem (C.u i) (C.A • z) 0 0 ≠ 0 ∧ ∀ j, C.slide i j z ≤ pw t}

theorem modulus_slide {i W} (b : Leaf.Bounded W) (h : Above W fun z => ‖idem (C.u i) (C.A • z) 0 0‖₊) (j) : Modulus W (C.slide i j) := by
  unfold slide coord; split; swap; · exact C.global_dist i (_, _) b
  refine (((global_log (C.u i)⁻¹ 1 ((C.y i).log 0 j.2.succ / (C.y i).log 0 0) 0 0 j.2.succ).smul C.det b).div
    (by simpa [idem] using (global_log (C.u i)⁻¹ 1 0 0 0 0).smul C.det b) h).imp fun _ => .imp_right fun e z k => (e z k).trans ?_
  have o := nnnorm_pos.1 (h.pos k)
  simp only [Pi.div_apply, ← nnnorm_div, div_sub' o]
  refine congrArg (‖· / _‖₊) ?_
  simp only [idem, Matrix.of_apply, mul_div_mul_left _ _ (left_ne_zero_of_mul o), map_sub, map_mul, map_div₀, map_one, map_zero]; ring

theorem small_idem_of_mem_chart {s} (h : ∀ᶠ i in 𝒰, z i ∈ C.chart i s) (l : t ≤ s) (o : t ≤ 0) : ∀ j k, Wee 𝒰 (t + t + t) fun i => idem (C.u i) (C.A • z i) j k := by
  obtain ⟨_, -, F⟩ := C.fit
  refine small_idem_of_small_coord (h.mono fun _ h => h.2.1) (.of_le ?_) (fun j => (((Faint.of_le (v := fun _ => NormedField.valuation)
    (f := fun i => coord (C.u i) j (C.A • z i) - coord (C.u i) j (C.y i)) (h.mono fun _ h => h.2.2 j)).mono l).add ((C.central.coord_le j).mono o)).congr) o
  filter_upwards [h, F, C.norm_log] with i h F e
  simp only [Matrix.trace, idem, Matrix.diag_apply, Matrix.of_apply, ← Finset.mul_sum, ← map_sum, NormedField.valuation_apply, nnnorm_mul, nnnorm_toC, F.trace h.1.1 (e _ h.1.2)]
  simpa using inv_mul_le_one

theorem chart_core : ∀ᶠ i in 𝒰, ∀ z ∈ C.chart i 1, z ∈ C.ball i (7 / 10) := uniformly fun _ h =>
  have k := h.mono fun _ h => And.intro (h.1.1.isNearStandardTorsion_of_close C.big) h.1.2
  C.mem_ball k (C.central.of_coords (C.logNearIdempotent_of_snug k (by simpa using C.small_idem_of_mem_chart h zero_le_one le_rfl)) (h.mono fun _ h => h.2.1) fun j => .of_le (h.mono fun _ h => h.2.2 j))

variable (q) in
def fence (i : I) (l : Wall (m + 1)) (z : Pt (m + 1)) : ℝ≥0 :=
  (pw (3 * m + 4 : ℚ) * ((C.A • z).side l.side).leg (algebraMap _ _ ∘ l.form ⬝ᵥ scaled (C.u i) l.side (C.A • z) 0)) ^ if l.side = 0 then 1 else q

theorem global_fence (i l) : Global (C.fence q i l) := .pow (fun _ b => (Modulus.pw _).mul ((global_dot _ _ _).smul C.det b)) _

theorem fence_coord (i z) : C.fence q i (.coord 0 0) z ≤ ‖idem (C.u i) (C.A • z) 0 0‖₊ := by
  refine (pow_one _).trans_le (mul_le_of_le_one_of_le (negPower_le_one.2 (by positivity)) ?_)
  simp [dotProduct, Fin.sum_univ_succ, scaled, scale, Shtuka.side, Shtuka.column, Shtuka.mat_apply, leg_unity, idem, Shtuka.log]

variable [NeZero q] (det : ‖C.A.det‖ = q)
include det

theorem fence_eq {z : Pt (m + 1)} (o : log (C.A • z).base ≠ 0) (i l) : letI e := if l.side = 0 then 1 else q
    Wall.abs l z = (C.A • z).wall l.side l.form ^ e ∧
      C.fence q i l z = l.abs z * (pw (3 * m + 4) * (((C.A • z).side l.side).leg (scale m (C.u i) l.side) * (C.A • z).factor l.side 0)) ^ e := by
  have := coords_smul (z := z) det (fun e => o (by simp [log_base_smul, e])) l.form
  refine (and_iff_left_of_imp fun e => ?_).2 (by unfold Wall.abs Shtuka.wall; split <;> simp [this])
  rw [e, fence, dot_scaled, map_mul, Shtuka.leg_column o, Shtuka.wall_eq o, ← mul_pow]; push_cast; congr 1; ring

theorem fence_le (l) : ∀ᶠ i in 𝒰, ∀ z ∈ C.chart i (-1), C.fence q i l z ≤ l.abs z ∧ l.abs z ≤ ‖l.form‖₊ ^ if l.side = 0 then 1 else q := uniformly fun z h => by
  have p : Wee 𝒰 3 fun _ : I => (ℓ : ℂ_[ℓ]) ^ 3 := .of_le (.of_forall fun _ => by simpa using ((nnnorm_toC _).trans (ell 3)).le)
  have k := C.near.mp (h.mono fun _ h k => k _ h.1.2)
  simp only [← Shtuka.base_smul] at k
  have b : Wee 𝒰 1 fun i => (C.u i)⁻¹ * log (C.A • z i).base - 1 := .of_le (k.mono fun _ => And.right)
  have B : Bound 𝒰 (C.u · * ((ℓ : ℂ_[ℓ]) ^ 3)⁻¹) (C.A • z ·) := ⟨h.mono fun _ h => h.1.1.isNearStandardTorsion_of_close C.big, k.mono fun _ => And.left,
    fun j k => ((p.mul (C.small_idem_of_mem_chart h le_rfl (by simp) j k)).congr (by simp [idem, mul_assoc])).mono,
    ((p.mul ((b.mono zero_le_one).add .one)).congr (by simp [mul_assoc])).mono⟩
  filter_upwards [h, k, C.norm_log, C.off, B.factor_le l.side neg_one_lt_zero] with i h k e o le
  replace o := nnnorm_pos.1 (C.pos.trans_le (o.trans (e _ h.1.2).ge))
  obtain ⟨a, b⟩ := C.fence_eq det o i l
  refine ⟨b.trans_le (mul_le_of_le_one_right' (pow_le_one' ?_ _)), a.trans_le (pow_le_pow_left' ?_ _)⟩; swap
  · unfold Shtuka.wall; split; exacts [Shtuka.first_le _, by simpa [size_of_le k.1] using Shtuka.second_le o l.form]
  rw [leg_scale, nnnorm_mul, nnnorm_inv, mul_inv_rev, inv_inv, mul_pow, mul_assoc, show ‖(ℓ : ℂ_[ℓ]) ^ 3‖₊ = pw 3 by simpa using (nnnorm_toC _).trans (ell 3), negPower_pow] at le
  refine le_of_mul_le_mul_left (le_trans ?_ (le.trans (mul_one _).ge)) (negPower_pos (-1))
  rw [leg_scale, ← mul_assoc, ← pw_add]
  exact mul_le_mul' (negPower_anti (by split <;> push_cast <;> linarith [m.cast_nonneg (α := ℝ)])) le_rfl

theorem le_fence (h : Central 𝒰 C.u (C.A • z ·)) (l : Wall (m + 1)) : ∀ᶠ i in 𝒰, l.abs (z i) * pw ((3 * m + 5) * q) ≤ C.fence q i l (z i) := by
  filter_upwards [h.off, (h.factor l.side).eventually_const_le (powNeg_lt_one_iff.2 one_pos)] with i o k
  grw [(C.fence_eq det o i l).2, ← k, ← pw_add, negPower_pow]
  exact mul_le_mul' le_rfl (negPower_anti (mul_le_mul (by linarith) (by split <;> simp [NeZero.one_le]) (by positivity) (by positivity)))

theorem harnack (charts : ∀ B, Leaf.Bounded B → 𝒜 ∈ Potential.fine B) {W : Finset (Wall (m + 1))} (zero : .coord 0 0 ∈ W) {E : _ → ℝ} (E0 : 0 ≤ E) {f : I → Pt (m + 1) → ℝ} {L ε : ℝ}
    (t0 : 0 ≤ t) (e : 0 < ε) (sub : ∀ d > 0, ∀ ε > 0, ∀ᶠ i in 𝒰, SubIn 𝒜 {z ∈ C.sheet i | ∀ l ∈ W, d ≤ l.abs z} ε (-f i ·))
    (low : ∀ d > 0, ∀ᶠ i in 𝒰, ∀ z ∈ {z ∈ C.sheet i | ∀ l ∈ W, d ≤ l.abs z}, L + ∑ l ∈ W, E l * lg (l.abs z) ≤ f i z)
    (high : ∀ᶠ i in 𝒰, ∀ z ∈ C.ball i (7 / 10), Close r (C.A • z) → t + L + ∑ l ∈ W, E l * lg (l.abs z) ≤ f i z)
    (h : Central 𝒰 C.u (C.A • z ·)) (mem : ∀ᶠ i in 𝒰, z i ∈ C.sheet i) (far : ∀ l ∈ W, ∃ d > 0, ∀ᶠ i in 𝒰, d ≤ l.abs (z i)) :
    ∀ᶠ i in 𝒰, t / 4 + L + ∑ l ∈ W, E l * (lg (l.abs (z i)) - (3 * m + 5) * q) ≤ f i (z i) + ε := by
  obtain ⟨B, bd, inB⟩ := C.bounded
  obtain ⟨M, M0, two⟩ := Atom.exists_two (charts B bd)
  choose! δ δ0 far using far
  have lower := C.le_fence det h
  generalize (3 * m + 5 : ℝ) * q = Λ at *
  let T (l : Wall (m + 1)) := lg (‖l.form‖₊ ^ if l.side = 0 then 1 else q)
  obtain ⟨η, η0, lt⟩ := exists_pos_mul_lt e (M + ∑ l ∈ W, (T l + Λ - lg (δ l)))
  obtain ⟨d, big⟩ := (tendsto_natCast_atTop_atTop.eventually (W.eventually_all.2 fun l _ => (eventually_ge_atTop (t / η - T l)).and (eventually_ge_atTop (Λ - lg (δ l))))).exists
  filter_upwards [inB, sub _ (negPower_pos d) η η0, low _ (negPower_pos d), high, mem, W.eventually_all.2 far, W.eventually_all.2 fun l _ => lower l,
    W.eventually_all.2 fun l _ => C.fence_le det l, C.chart_core, C.log_lt,
    uniformly (p := fun i => (· ∈ C.chart i (-1))) (q := fun i z => ∀ j k, ‖idem (C.u i) (C.A • z) j k‖₊ ≤ pw (-4)) fun z h =>
      eventually_all.2 fun j => eventually_all.2 fun k => C.small_idem_of_mem_chart h le_rfl (by simp) j k _ (by norm_num),
    eventually_all.2 fun j => (h.coord_le j).sub (C.central.coord_le j) (-2⁻¹) (by simp)] with i inB sub low high mem far lower upper core small bound mid
  let P := {z ∈ C.sheet i | (∀ l : W, pw d ≤ C.fence q i l z) ∧ ∀ j, C.slide i j z ≤ pw (-1)}
  have chart {z} (h : z ∈ P) : z ∈ C.chart i (-1) := ⟨h.1, nnnorm_pos.1 ((negPower_pos _).trans_le ((h.2.1 ⟨_, zero⟩).trans (C.fence_coord ..))), h.2.2⟩
  have inside : P ⊆ B := fun z h => inB z (h.1.1.isNearStandardTorsion_of_close C.big) h.1.2
  have off : P ⊆ {z ∈ C.sheet i | ∀ l ∈ W, pw d ≤ l.abs z} := fun z h => ⟨h.1, fun l k => (h.2.1 ⟨l, k⟩).trans (upper l k z (chart h)).1⟩
  have R := region (A := C.A) (r := r) (g := C.slide i) (φ := Empty.elim) (h := fun l : W => C.fence q i l) (s := -1) (t := 0) (d := d) (C.disc i) nofun (C.global_fence i ·)
    (fun _ b h => C.modulus_slide b ((h ⟨_, zero⟩).mono fun _ _ => C.fence_coord ..)) (bd.subset inside)
    (fun z => by push_cast; exact ⟨fun h => ⟨h.1.1, nofun, h.2.1, h.1.2, h.2.2⟩, fun ⟨a, _, b, c, d⟩ => ⟨⟨a, c⟩, b, d⟩⟩)
    fun z h => ⟨fun j k => small _ j k (bound z (chart h) j k), nofun⟩
  replace lower (l k) := And.intro (lower l k) ((δ0 l k).trans_le (far l k))
  have hz : z i ∈ P := ⟨mem, fun ⟨l, k⟩ => by
    grw [← (lower l k).1, ← far l k, ← Potential.powNeg_neg_log (δ0 l k).ne', ← pw_add]; exact negPower_anti (by linarith [(big l k).2]), fun j => (mid j).trans (negPower_anti (by norm_num))⟩
  have le {z} (h : z ∈ P) (l k) := have p := (negPower_pos _).trans_le (h.2.1 ⟨l, k⟩); have u := upper l k z (chart h)
    And.intro (log_le_log₂ p u.1) (sub_nonneg.2 (show _ ≤ T l from log_le_log₂ p (u.1.trans u.2)))
  have pole {z} (h : z ∈ P) : ∑ l ∈ W, E l * lg (C.fence q i l z) ≤ ∑ l ∈ W, E l * lg (l.abs z) :=
    Finset.sum_le_sum fun l k => mul_le_mul_of_nonneg_left (le h l k).1 (E0 l)
  have extra {z} (h : z ∈ P) : 0 ≤ η * ∑ l ∈ W, (T l - lg (C.fence q i l z)) := mul_nonneg η0.le (Finset.sum_nonneg (le h · · |>.2))
  have := two (f := fun z => -f i z + 1 * (∑ l ∈ W, E l * lg (C.fence q i l z) - η * ∑ l ∈ W, (T l - lg (C.fence q i l z)))) (t := 1) (L := -L - t) (c := t / 2) R inside hz mid
    (by simp) (by norm_num) η0 (by positivity) ((sub.subset off).add_logs (fun V o => ?_) 1) (fun z h => by push_cast; linarith [low z (off h), pole h, extra h]) ?_
  · replace lower (l k) := log_le_log₂ (mul_pos (lower l k).2 (negPower_pos _)) (lower l k).1 |> (log_mul₂ (lower l k).2.ne' (pw_ne_zero _)).ge.trans
    simp only [log_negPower, ← sub_eq_add_neg] at lower
    have a := Finset.sum_le_sum fun l k => mul_le_mul_of_nonneg_left (lower l k) (E0 l)
    have b : ∑ l ∈ W, (T l - lg (C.fence q i l (z i))) ≤ ∑ l ∈ W, (T l + Λ - lg (δ l)) := Finset.sum_le_sum fun l k => by linarith [lower l k, log_le_log₂ (δ0 l k) (far l k)]
    push_cast at this; linarith [mul_le_mul_of_nonneg_left b η0.le]
  · have this (l) (k : l ∈ W) := Filling.Schwarz.mem_logs (C.global_fence (q := q) i l (bd.subset (o.trans inside))) ⟨_, negPower_pos d, fun _ h => (o h).2.1 ⟨l, k⟩⟩
    simpa only [Finset.sum_fn] using! sub_mem (sum_mem fun l k => Submodule.smul_mem _ (E l) (this l k))
      (Submodule.smul_mem _ η (sum_mem fun l k => sub_mem (Filling.Schwarz.const_mem_logs (T l)) (this l k)))
  rintro z h (⟨⟨l, k⟩, e⟩ | l); swap; · linarith [high z (core z ⟨h.1, (chart h).2.1, by simpa using l⟩) h.1.1, pole h, extra h]
  have a := Finset.single_le_sum (f := fun l => T l - lg (C.fence q i l z)) (le h · · |>.2) k
  rw [e, log_negPower, Rat.cast_natCast] at a
  linarith [low z (off h), pole h, (div_le_iff₀' η0).1 (a.trans' (by linarith [(big l k).1] : t / η ≤ _))]

end Centre
end SteinbergForms.Canonical.Graph
