import Gln.GaussianModel.Foundations.Cube.Centre.ConstantLengths
import Gln.GaussianModel.MaassForms.HardSubspace.NeutralFlag.Length

noncomputable section
namespace Maass.HardSubspace₂.View
open Filter Topology Matrix GaussianFoundations.Cost GaussianFoundations.Cube.CubeVolumes GaussianFoundations.Cube.Space Maass.HardSubspace₂.View.Lat Maass.HardSubspace₂.View.Model
open GaussianFoundations.Cube (RealShiftAlgebra sh ConstFun IsLength Lengths)

variable {K A s P : Type} [Field K] [Ring A] [Fintype s] [DecidableEq s] [Fintype P] {Φ : Coeffs K A} {T : Letters s} {v : P → AbsoluteValue K ℝ} {D : ℝ}
  {ι ι' κ : Type} [Fintype ι] [Fintype ι'] [Fintype κ] {G : Given Φ T v D}

variable (s) in
def order (Φ : Coeffs K A) (w : AbsoluteValue K ℝ) : Subring (RealShiftAlgebra (Matrix s s A)) :=
  Subring.closure {x | ∃ a e, (∀ i j, Φ.Small w (a i j) e) ∧ x = AddMonoidAlgebra.single e a}

def θ : Matrix s s A →+* Entry A s := MonoidAlgebra.singleOneRingHom

theorem θ_apply (a : Matrix s s A) : θ a = term a 1 0 := rfl

def Θ (ε : ℝ) : RealShiftAlgebra (Matrix s s A) →+* Entry A s :=
  AddMonoidAlgebra.liftNCRingHom θ ⟨⟨fun e => pi A s (ε * e.toAdd), by simp⟩, by simp [mul_add, shift_add]⟩ fun _ _ => shift_comm ..

@[simp] theorem Θ_single (ε e : ℝ) (x : Matrix s s A) : Θ ε (AddMonoidAlgebra.single e x) = pi A s (ε * e) * θ x := by
  rw [← shift_comm]; exact AddMonoidAlgebra.liftNC_single _ _ _ _

@[simp] theorem Θ_sh (ε e : ℝ) : Θ ε (sh (Matrix s s A) e) = pi A s (ε * e) := by simp [sh]

theorem map_single (ε e : ℝ) (f : Matrix ι κ (Matrix s s A)) : (f.map (AddMonoidAlgebra.single e)).map (Θ ε) = pi A s (ε * e) • f.map θ :=
  Matrix.ext (by simp)

theorem eventually_order {w : AbsoluteValue K ℝ} (hw : Φ.Bounded w) (x : RealShiftAlgebra (Matrix s s A)) : ∀ᶠ e in atTop, sh _ e * x ∈ order s Φ w := by
  induction x using AddMonoidAlgebra.induction_linear with
  | zero => simp
  | add x y h h' => filter_upwards [h, h'] with e h h' using mul_add (sh _ e) x y ▸ add_mem h h'
  | single e a =>
    choose b h using hw
    filter_upwards [eventually_all.2 fun i => eventually_all.2 fun j => eventually_ge_atTop (b (a i j) - e)] with c l
    exact Subring.subset_closure ⟨a, c + e, fun i j => small_mono (h _) (by linarith [l i j]), by simp [sh]⟩

variable (G) in
structure Centre where
  M : Lim (Lat G)
  fixed (n) : Fixed (M.1 n)
  covers : Φ.Covers v

namespace Centre
variable (c : Centre G) (p : Option P)

abbrev J := {X : Lim (Lat G) // X ≤ c.M}

include c in
theorem bounded : Φ.Bounded (p.elim (zero K) v) := p.rec (bounded_zero Φ) c.covers.bounded

theorem smul_mem (k n : ℕ) {r : RealShiftAlgebra (Matrix s s A)} (h : r ∈ order s Φ (p.elim (zero K) v)) :
    ∀ x ∈ (c.M.1 n).on (place G c.covers p k).spot, Θ (eps k) r • x ∈ (c.M.1 n).on (place G c.covers p k).spot := by
  induction h using Subring.closure_induction with
  | mem r h =>
    obtain ⟨a, e, h, rfl⟩ := h
    rw [Θ_single, θ_apply, shift_mul_term]; refine fun x => (c.fixed n).smul_mem fun i j => ?_
    replace h := h i j
    obtain _ | p := p
    · simpa [place, base] using small_zero_mul h (eps_pos k).le
    · simpa [place, (eps_pos k).ne'] using h
  | zero => simp
  | one => simp
  | add _ _ _ _ h h' => exact fun x hx => by simpa [add_smul] using add_mem (h x hx) (h' x hx)
  | neg _ _ h => simpa using h
  | mul _ _ _ _ h h' => exact fun x hx => by simpa [mul_smul] using h _ (h' x hx)

def approx (m : Matrix ι κ (RealShiftAlgebra (Matrix s s A))) (X : κ → c.J) (k n : ℕ) : ℝ :=
  (place G c.covers p k).len (m.map (Θ (eps k))) (fun j => (X j).1.1 n) (c.M.1 n)

theorem approx_left (a : Matrix ι' ι (RealShiftAlgebra (Matrix s s A))) (m : Matrix ι κ (RealShiftAlgebra (Matrix s s A))) (X : κ → c.J)
    (h : ∀ i j, a i j ∈ order s Φ (p.elim (zero K) v)) (k n : ℕ) : c.approx p (a * m) X k n ≤ c.approx p m X k n := by
  refine len_mono _ _ _ fun x => ?_
  simp only [mem_kept, Matrix.map_mul, act_mul]
  exact .imp_right fun hx i => sum_mem fun j _ => c.smul_mem p k n (h i j) _ (hx j)

def ℓ : ConstFun c.J (RealShiftAlgebra (Matrix s s A)) := fun _ _ _ _ m X =>
  limUnder 𝒩 fun k => (place G c.covers p k).Len (m.map (Θ (eps k))) (fun j => X j) c.M / eps k

theorem tendsto_ℓ (m : Matrix ι κ (RealShiftAlgebra (Matrix s s A))) (X : κ → c.J) :
    Tendsto (fun k => (place G c.covers p k).Len (m.map (Θ (eps k))) (fun j => X j) c.M / eps k) 𝒩 (𝓝 (c.ℓ p m X)) := by
  classical
  obtain ⟨e, h0, h⟩ := ((eventually_ge_atTop 0).and
    (eventually_all.2 fun i => eventually_all.2 fun j => eventually_order (c.bounded p) (m i j))).exists
  refine tendsto_ultra 0 (Fintype.card κ * e) (.of_forall fun k => ?_)
  refine isClosed_Icc.mem_of_tendsto ((tendsto_len _ ..).div_const _) (.of_forall fun n => ⟨div_nonneg (len_nonneg _) (eps_pos k).le, ?_⟩)
  have := c.approx_left p (sh (Matrix s s A) e • m) (sh (Matrix s s A) (-e) • (1 : Matrix κ κ (RealShiftAlgebra (Matrix s s A)))) X h k n
  have e1 {ι : Type} (e : ℝ) (m : Matrix ι κ (RealShiftAlgebra (Matrix s s A))) : (sh (Matrix s s A) e • m).map (Θ (eps k)) = pi A s (eps k * e) • m.map (Θ (eps k)) :=
    Matrix.ext (by simp)
  have e2 (e : ℝ) (m : Matrix ι κ (Entry A s)) : pi A s e • m * pi A s (-e) • (1 : Matrix κ κ (Entry A s)) = m :=
    Matrix.ext fun i j => by simp [mul_apply, one_apply, ← shift_comm e (m i _), mul_assoc, ← shift_add, -Matrix.smul_mul]
  rw [approx, approx, Matrix.map_mul, e1, e1, Matrix.map_one _ (map_zero _) (map_one _), mul_neg, e2] at this
  rw [div_le_iff₀ (eps_pos k)]
  exact this.trans ((len_shift_le _ (fun j => (X j).2 n) (mul_nonneg (eps_pos k).le h0)).trans_eq (by ring))

theorem tendsto_approx (m : Matrix ι κ (RealShiftAlgebra (Matrix s s A))) (X : κ → c.J) :
    Tendsto (fun i : ℕ × ℕ => c.approx p m X i.1 i.2 / eps i.1) 𝒩₂ (𝓝 (c.ℓ p m X)) :=
  tendsto_twice (f := fun k n => c.approx p m X k n / eps k) (fun _ => (tendsto_len _ ..).div_const _) (c.tendsto_ℓ p m X)

theorem defect (m : Matrix ι κ (RealShiftAlgebra (Matrix s s A))) (X : κ → c.J) : ∑ p, (c.ℓ none m X - c.ℓ (some p) m X) ≤ 0 := by
  refine le_of_tendsto' (tendsto_finsetSum _ fun p _ => (c.tendsto_approx none m X).sub (c.tendsto_approx (some p) m X)) fun i => ?_
  simp only [← sub_div, ← Finset.sum_div]
  exact div_nonpos_of_nonpos_of_nonneg (len_defect c.covers ..) (eps_pos _).le

def ρ : ConstFun c.J (Matrix s s A) := fun _ _ _ _ f X => c.ℓ none (f.map (AddMonoidAlgebra.single (-1))) X

variable (f : Matrix ι κ (Matrix s s A)) (X : κ → c.J)

theorem θ_mem (n : ℕ) (r : Matrix s s A) {x} (h : x ∈ (c.M.1 n).on (base G).spot) : θ r • x ∈ (c.M.1 n).on (base G).spot :=
  (c.fixed n).smul_mem (e := 0) (fun _ _ => small_zero _ (by simp)) h

theorem Len_zero : (base G).Len (f.map θ) (fun j => X j) c.M = 0 := by
  refine tendsto_nhds_unique (tendsto_len _ (f.map θ) ..) (tendsto_const_nhds.congr fun n => ?_)
  rw [len_eq _ (f.map θ), kept, inf_eq_left.2, sub_self]
  exact fun x hx => mem_box.2 fun i => sum_mem fun j _ => c.θ_mem n _ ((X j).2 n _ (mem_box.1 hx j))

theorem tendsto_ρ : Tendsto (fun b => (base G).Len (pi A s (-b) • f.map θ) (fun j => X j) c.M / b) (𝓝[>] 0) (𝓝 (c.ρ f X)) := by
  have t := c.tendsto_ℓ none (f.map (AddMonoidAlgebra.single (-1))) X
  simp only [map_single] at t
  simpa [Len_zero] using tendsto_slope ((base G).convex_Len (f.map θ) (fun j => X j) c.M) (r := c.ρ f X) (by simpa [Len_zero, place, ρ] using t)

theorem linear {b : ℝ} (hb : 0 ≤ b) : c.ℓ none (f.map (AddMonoidAlgebra.single (-b))) X = b * c.ρ f X := by
  refine tendsto_nhds_unique (c.tendsto_ℓ ..) ?_
  simp only [map_single, place]
  obtain rfl | hb := hb.eq_or_lt; · simp [Len_zero]
  refine (((c.tendsto_ρ f X).comp (tendsto_eps hb)).const_mul b).congr fun k => ?_
  simp only [Function.comp, mul_neg]; field_simp

theorem slope_le {b : ℝ} (hb : 0 < b) :
    c.ℓ p (f.map (AddMonoidAlgebra.single (-b))) X - c.ℓ p (f.map (AddMonoidAlgebra.single 0)) X ≤ b * c.ρ f X := by
  refine ge_of_tendsto ((c.tendsto_ρ f X).const_mul b) (eventually_nhdsWithin_of_forall fun δ (hδ : 0 < δ) => ?_)
  have t := (((tendsto_Len c.covers p (pi A s (-δ) • f.map θ) (fun j => X j) c.M).sub
    (tendsto_Len c.covers p (f.map θ) (fun j => X j) c.M)).div_const δ).const_mul b
  rw [Len_zero, sub_zero] at t
  refine le_of_tendsto_of_tendsto ((c.tendsto_ℓ ..).sub (c.tendsto_ℓ ..)) t ?_
  filter_upwards [tendsto_eps hb (Ioo_mem_nhdsGT hδ)] with k (hk : 0 < eps k * b ∧ eps k * b < δ)
  have := mul_le_mul_of_nonneg_left (((place G c.covers p k).convex_Len (f.map θ) (fun j => X j) c.M).secant_mono (a := 0)
    trivial trivial trivial hk.1.ne' hδ.ne' hk.2.le) hb.le
  simp only [map_single, mul_neg, mul_zero, neg_zero, shift_zero, one_smul, sub_zero] at this ⊢
  refine le_of_eq_of_le ?_ this; field_simp

theorem ℓ_nonneg (m : Matrix ι κ (RealShiftAlgebra (Matrix s s A))) : 0 ≤ c.ℓ p m X :=
  ge_of_tendsto' (c.tendsto_approx ..) fun _ => div_nonneg (len_nonneg _) (eps_pos _).le

theorem slope_bound {b : ℝ} (hb : 0 < b) :
    |c.ℓ p (f.map (AddMonoidAlgebra.single (-b))) X - b * c.ρ f X| ≤ ∑ q, c.ℓ (some q) (f.map (AddMonoidAlgebra.single 0)) X := by
  obtain _ | p := p
  · rw [c.linear f X hb.le]; simpa using Finset.sum_nonneg fun _ _ => c.ℓ_nonneg ..
  have d := c.defect (f.map (AddMonoidAlgebra.single (-b))) X
  rw [c.linear f X hb.le] at d
  have h1 := Finset.single_le_sum (fun q _ => sub_nonneg.2 (c.slope_le (some q) f X hb)) (Finset.mem_univ p)
  have h2 := Finset.single_le_sum (fun q _ => c.ℓ_nonneg (some q) X (f.map (AddMonoidAlgebra.single 0))) (Finset.mem_univ p)
  simp only [Finset.sum_sub_distrib] at d h1
  rw [abs_le]; constructor <;> linarith [c.slope_le (some p) f X hb, c.ℓ_nonneg (some p) X (f.map (AddMonoidAlgebra.single 0))]

theorem ℓ_one [DecidableEq κ] : c.ℓ p ((1 : Matrix κ κ (Matrix s s A)).map (AddMonoidAlgebra.single 0)) X = 0 := by
  refine le_antisymm (le_of_tendsto' (c.tendsto_approx ..) fun i => div_nonpos_of_nonpos_of_nonneg ?_ (eps_pos _).le) (c.ℓ_nonneg ..)
  rw [approx, map_single]; simpa using len_shift_le (place G c.covers p i.1) (fun j => (X j).2 i.2) le_rfl

theorem isLength : IsLength (order s Φ (p.elim (zero K) v)) c.ρ (c.ℓ p) where
  sh_mem e h := Subring.subset_closure ⟨1, e, fun i j => by rw [one_apply]; split; exacts [small_one h, Volume.small_nil], rfl⟩
  bounded x := (eventually_order (c.bounded p) x).exists
  nonneg m X := c.ℓ_nonneg p X m
  left a m X h := le_of_tendsto_of_tendsto' (c.tendsto_approx ..) (c.tendsto_approx ..) fun _ =>
    div_le_div_of_nonneg_right (c.approx_left p a m X h ..) (eps_pos _).le
  submod m m' n X := by
    refine le_of_tendsto_of_tendsto' ((c.tendsto_approx ..).add (c.tendsto_approx ..)) ((c.tendsto_approx ..).add (c.tendsto_approx ..)) fun i => ?_
    simp only [← add_div, approx, fromRows_map]
    exact div_le_div_of_nonneg_right (len_submod _ _ _ _) (eps_pos _).le
  right m n a X X' h := by
    refine le_of_tendsto_of_tendsto' ((c.tendsto_approx ..).sub (c.tendsto_approx ..)) ((c.tendsto_approx ..).sub (c.tendsto_approx ..)) fun i => ?_
    simp only [← sub_div]
    refine div_le_div_of_nonneg_right (len_sub_le _ _ _ _ _ (a.map (Θ (eps i.1)))
      (fun x => by simp +contextual [fromRows_map]) fun x hx => ?_) (eps_pos _).le
    simp only [mem_kept, fromRows_map, Matrix.map_mul, act_mul, act_fromRows] at hx ⊢
    refine ⟨⟨fun k => sum_mem fun k' _ => ?_, hx.2⟩, fun g => ⟨hx.1, g.2⟩⟩
    obtain h | ⟨g, e, l, h⟩ := h k k'; · simp [h]
    rw [map_apply, h, Θ_sh, g]; exact shift_mem (a := 0) (by simpa using hx.1 k') (mul_nonneg (eps_pos _).le l)
  steep {κ} _ _ X b hb := by
    rw [show sh (Matrix s s A) (-b) • (1 : Matrix κ κ (RealShiftAlgebra (Matrix s s A))) = (1 : Matrix κ κ (Matrix s s A)).map (AddMonoidAlgebra.single (-b)) from
      Matrix.ext fun i j => by by_cases h : i = j <;> simp [h, sh]]
    obtain rfl | hb := hb.eq_or_lt
    · rw [neg_zero, ℓ_one, zero_mul]
    have := c.slope_bound p (1 : Matrix κ κ (Matrix s s A)) X hb
    simp only [ℓ_one, Finset.sum_const_zero, abs_nonpos_iff, sub_eq_zero] at this; exact this
  slope f X := by
    refine tendsto_sub_nhds_zero_iff.1 (squeeze_zero_norm' ?_ (tendsto_id.const_div_atTop (∑ q, c.ℓ (some q) (f.map (AddMonoidAlgebra.single 0)) X)))
    filter_upwards [eventually_gt_atTop 0] with b hb
    rw [div_sub' hb.ne', norm_div, Real.norm_of_nonneg hb.le]
    exact div_le_div_of_nonneg_right (c.slope_bound p f X hb) hb.le

def lengths : Lengths (fun p : Option P => order s Φ (p.elim (zero K) v)) c.ρ :=
  ⟨c.ℓ, c.isLength, fun f X _ => c.linear f X, c.defect⟩

end Centre
end Maass.HardSubspace₂.View
