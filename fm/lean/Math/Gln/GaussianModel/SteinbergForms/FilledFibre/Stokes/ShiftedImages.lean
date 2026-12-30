import Gln.GaussianModel.SteinbergForms.FilledFibre.Stokes.ReadingsTheorem
import Gln.GaussianModel.SteinbergForms.FilledFibre.Stokes.MatrixPairs

noncomputable section
namespace SteinbergForms.Filling.Stokes
open GaussianFoundations Maass RankTwoForms ValuedField Finset Matrix
variable [SteinbergRankThree.Datum] {n : ℕ} {K : Fin 2 → Lin} [∀ i, Tensor (K i)] [∀ i, ValuedField (K i)] {Y : ∀ i, Fibre n (K i)} {A : Annulus Y}
  {H G : Matrix (Fin 2) (Fin 2) ℝ} {w κ C θ Θ τ ε v ρ : ℝ} {X : AnnulusSectionReading A.toRing H w} {s : Set A.Matrix} {E : ℝ → ℝ} {a : A.Matrix} {L : ℕ}

structure AnnulusSectionReading.Uniform (X : AnnulusSectionReading A.toRing H w) (s : Set A.Matrix) (κ C : ℝ) (E : ℝ → ℝ) : Prop where
  pos : 0 < κ
  nonneg : 0 ≤ C ∧ 0 ≤ E
  side (i) : Side A.toRing X.value (⋃ a ∈ s, a.divisors) (κ * C) (fun β : BaseWeightSlopes w => β.lo i) (·.hi i) (X.read i)
  cut_eq {β γ : BaseWeightSlopes w} {t} : 0 ≤ t → H *ᵥ γ.hi = H *ᵥ β.hi + t → γ.lo = β.lo - t → X.cut β t = X.T γ
  fibre {β : BaseWeightSlopes w} {i} {t θ ε : ℝ} : β.lo i = 0 → 0 ≤ t → 0 < θ → 0 < ε → ∀ a ∈ s,
    |len (a.image X.value (X.read i β)) (ball (t + θ)) - len (a.image X.value (X.read i β)) (ball t) - κ * β.hi i * (A.len a i (t + θ) - A.len a i t)| ≤
      κ * θ * a.size * (ε * β.hi i + E ε * (t + θ))

theorem AnnulusSectionReading.Uniform.good (g : X.Uniform s κ C E) (p : 0 < v) : X.Good s κ C fun a ε => max a.size v * E (ε / max a.size v) :=
  ⟨g.pos, g.side, fun a b c _ _ _ _ => by rw [g.cut_eq a b c], fun {β i θ ε} z q e a m => by
    have h := g.fibre (ε := ε / max a.size v) z le_rfl q (by positivity) a m
    rw [len_of_le ((g.side i).image_le_ball a β), A.len_zero, zero_add, sub_zero, sub_zero] at h
    have := g.pos; have : 0 ≤ E _ := g.nonneg.2 (ε / max a.size v); have := z ▸ (β.mem i).2.1
    exact h.trans (by nth_grw 1 [le_max_left a.size v]; field_simp; rfl)⟩

def depths (Θ : ℝ) (p : Fin 2) (τ : ℝ) (c : Bool) : Fin 2 → ℝ := Pi.single p τ + cond c (Pi.single (1 - p) Θ) 0

omit [SteinbergRankThree.Datum] in
theorem depths_mem (h : τ ∈ Set.Icc 0 Θ) (p c i) : depths Θ p τ c i ∈ Set.Icc 0 Θ := by
  fin_cases p <;> fin_cases i <;> cases c <;> simp [depths, h.1, h.2, h.1.trans h.2]

omit [SteinbergRankThree.Datum] in
@[simp] theorem depths_same (p c) : depths Θ p τ c p = τ := by fin_cases p <;> cases c <;> simp [depths]

omit [SteinbergRankThree.Datum] in
theorem step_mem {k} (p : 0 < θ) (e : L * θ = Θ) (m : k ∈ range L) : k * θ ∈ Set.Icc 0 Θ := ⟨by positivity, by grw [← e, (mem_range.1 m).le]⟩

variable (G w Θ) in
structure Shift where
  top : BaseWeightSlopes w
  win : Fin 2 → ℝ → Bool → BaseWeightSlopes w
  lo {τ : ℝ} (p c) : τ ∈ Set.Icc 0 Θ → (win p τ c).lo = top.lo - depths Θ p τ c
  hi {τ : ℝ} (p c) : τ ∈ Set.Icc 0 Θ → (win p τ c).hi = top.hi + G *ᵥ depths Θ p τ c

namespace Shift
variable (S : Shift G w Θ) (g : X.Uniform s κ C E) (inv : H * G = 1) (p : Fin 2)

variable (X) in
def total (a : A.Matrix) (c : Bool) : ℝ := len (a.image X.value (X.cut S.top (depths Θ p 0 c))) (a.goal (X.cut S.top (Pi.single p Θ)))

variable (X) in
def layer (a : A.Matrix) (τ : ℝ) (c : Bool) := X.view S.top a p τ (a.image X.value (X.cut S.top (depths Θ p 0 c)) ⊓ a.goal (X.cut S.top (Pi.single p τ)))

def mass (τ : ℝ) (c : Bool) : ℝ := (S.win p τ c).hi p - (S.win p τ c).lo p

omit [SteinbergRankThree.Datum] in
theorem sum_mass (pos : 0 < θ) (e : L * θ = Θ) (c) : (∑ k ∈ range L, S.mass p (k * θ) c) * θ = Θ * (S.mass p 0 c + (G p p + 1) * (Θ - θ) / 2) := by
  have z : (0 : ℝ) ∈ Set.Icc 0 Θ := ⟨le_rfl, by rw [← e]; positivity⟩
  rw [sum_congr rfl (g := fun k : ℕ => S.mass p 0 c + (G p p + 1) * (k * θ)) fun k m => by
    simp only [mass, S.lo p c (step_mem pos e m), S.hi p c (step_mem pos e m), S.lo p c z, S.hi p c z, depths, mulVec_add, mulVec_single]
    generalize G *ᵥ _ = x; simp; ring]
  generalize S.mass p 0 c = x; rw [← e]; clear e
  induction L with | zero => simp | succ L h => rw [sum_range_succ, add_mul, h]; push_cast; ring

include g

theorem total_eq (pos : 0 < θ) (e : L * θ = Θ) (a c) : S.total X p a c = ∑ k ∈ range L, len (S.layer X p a (k * θ) c) (ball θ) := by
  have le := a.image_le_goal _ (X.keeps_cut S.top (g.side 0).integral (depths Θ p 0 c))
  subst e
  rw [total, len_eq_sum (F := fun k => a.goal (X.cut S.top (Pi.single p (k * θ)))) _ (fun _ _ _ => a.goal_mono fun _ _ => X.cut_anti _ (Pi.single_le_single.2 (by gcongr)) _)
    (le.trans (a.goal_mono fun _ _ => X.cut_anti _ (fun i => by simpa using (depths_mem (Θ := L * θ) ⟨le_rfl, by positivity⟩ p c i).1) _)) fun _ => le.trans_within (X.cut_within ..)]
  exact sum_congr rfl fun k _ => by simpa [layer, add_mul, Pi.single_add] using X.len_layer (θ := θ) (s := Pi.single p (k * θ)) S.top a inf_le_right p

include inv

theorem lowers (m : a ∈ s) (h : τ ∈ Set.Icc 0 Θ) (c) : X.Lowers S.top a (depths Θ p τ c) (S.win p τ c) :=
  have e : H *ᵥ (S.win p τ c).hi = H *ᵥ S.top.hi + depths Θ p τ c := by rw [S.hi p c h, mulVec_add, mulVec_mulVec, inv, one_mulVec]
  ⟨e, fun _ _ => by rw [g.cut_eq (fun _ => (depths_mem h ..).1) e (S.lo p c h)]⟩

theorem sum_le_total (m : a ∈ s) (pos : 0 < θ) (e : L * θ = Θ) (c) : ∑ k ∈ range L, len (a.image X.value (X.read p (S.win p (k * θ) c))) (ball θ) ≤ S.total X p a c := by
  rw [S.total_eq g p pos e]
  refine sum_le_sum fun k i => len_mono_left ?_ _ ((X.view_bounded _ a inf_le_right ..).trans (by simp))
  have h := step_mem pos e i
  rw [(S.lowers g inv p m h c).image, depths_same]
  exact X.view_mono _ a _ _ (le_inf (a.image_mono _ fun _ _ => X.cut_anti _ (by simpa [depths] using h.1) _)
    ((a.image_le_goal _ (X.keeps_cut _ (g.side 0).integral _)).trans (a.goal_mono fun _ _ => X.cut_anti _ (by cases c <;> simp [depths, h.1.trans h.2]) _)))

section
variable (m : a ∈ s) (v0 : 0 < v) (size : a.size ≤ v) (pos : 0 < θ) (e : L * θ = Θ) (ε0 : 0 < ε) (small : ε * w + (E ε + C) * θ ≤ ρ)
include m v0 size pos ε0 small

omit inv m in
theorem error_le : κ * θ * (ε * v * w + (|max a.size v * E (ε * v / max a.size v)| + C * a.size) * θ) ≤ κ * θ * (v * ρ) := by
  have := g.pos; have := g.nonneg.1
  rw [max_eq_right size, mul_div_cancel_right₀ _ v0.ne', abs_of_nonneg (mul_nonneg v0.le (g.nonneg.2 ε))]; grw [size, ← small]; linarith

omit inv in
theorem near (β : BaseWeightSlopes w) : |len (a.image X.value (X.read p β)) (ball θ) - κ * (β.hi p - β.lo p) * A.len a p θ| ≤ 2 * (κ * θ * (v * ρ)) :=
  ((g.good v0).near m pos (mul_pos ε0 v0) β p).trans (by linarith [error_le g v0 size pos ε0 small])

include e

omit inv in
theorem sum_near (c) : |∑ k ∈ range L, len (a.image X.value (X.read p (S.win p (k * θ) c))) (ball θ) - κ * (∑ k ∈ range L, S.mass p (k * θ) c) * A.len a p θ| ≤
    2 * (κ * Θ * (v * ρ)) := by
  rw [mul_sum, sum_mul, ← sum_sub_distrib]
  exact (abs_sum_le_sum_abs ..).trans ((sum_le_sum fun _ _ => near g p m v0 size pos ε0 small _).trans (by simp [← e]; linarith))

variable (sym : G 1 0 = G 0 1)
include sym

theorem near_step {k} (i : k ∈ range L) : let x := (X.module S.top (g.side 0).integral L pos.le).len a p k (k + 1)
    |x - κ * (|G 0 1| * Θ) * A.len a p θ| ≤ 4 * (κ * θ * (v * ρ)) ∧ len (a.image X.value (X.read p (S.win p (k * θ) false))) (ball θ) ≤
      len (a.image X.value (X.read p (S.win p (k * θ) true))) (ball θ) + x + 8 * (κ * θ * (v * ρ)) := by
  have h := step_mem pos e i
  have base : (S.win p (k * θ) false).lo p = (S.win p (k * θ) true).lo p := by simp [S.lo _ _ h]
  have mass : |(S.win p (k * θ) false).hi p - (S.win p (k * θ) true).hi p| = |G 0 1| * Θ := by
    simp only [S.hi _ _ h, Pi.add_apply, mulVec, dotProduct]; fin_cases p <;> simp [depths, sym, h.1.trans h.2]
  have low := S.lowers g inv p m h
  have q := (g.good v0).near_quotient m pos (mul_pos ε0 v0) base (by
    rw [(low _).image, (low _).image, depths_same, depths_same]
    exact X.view_mono _ _ _ _ (a.image_mono _ fun _ _ => X.cut_anti _ (by simp [depths, h.1.trans h.2]) _))
  rw [mass, ← X.len_step (β := S.top) (L := L) (k := k) (g.side 0).integral pos.le (by simpa [depths] using low false) (by simpa [depths, e] using low true)] at q
  replace q := q.trans (show _ ≤ 4 * (κ * θ * (v * ρ)) by linarith [error_le g v0 size pos ε0 small])
  have f (c) := abs_le.1 (near g p m v0 size pos ε0 small (S.win p (k * θ) c))
  exact ⟨q, by linarith [base ▸ f false, f true, abs_le.1 q, mul_le_mul_of_nonneg_right ((le_abs_self _).trans mass.le) (mul_nonneg g.pos.le (le_len A a p θ))]⟩

end

theorem compare {a : A.Pair} (thin : a.thin ∈ s) (pos : 0 < θ) (e : L * θ = Θ) {N : ℕ → X.K.Mod a.thin.ι} {y}
    (big : ∀ k ∈ range L, twist (-(k * θ)) (a.deep.image X.value (X.read p S.top)) ⊔ a.thin.image X.value (X.read p (S.win p (k * θ) false)) ≤ N k)
    (long : ∀ c, ∑ k ∈ range L, len (a.thin.image X.value (X.read p (S.win p (k * θ) c))) (ball θ) ≤ S.total X p a.deep c + y) :
    let Q := X.module S.top (g.side 0).integral L pos.le
    let x := ∑ k ∈ range L, excess θ X.value (X.read p) a.thin (N k) (S.win p (k * θ) false)
    let z c := ∑ k ∈ range L, len (a.thin.image X.value (X.read p (S.win p (k * θ) c))) (ball θ)
    Q.len a.deep p 0 L ≤ z false - z true + (x + y) ∧
      ∑ k ∈ range L, len (a.thin.image Q.value (Q.step p k)) (a.deep.image Q.value (Q.step p 0) ⊔ a.thin.goal (Q.step p (k + 1))) ≤ x + y := by
  intro Q x z
  have keeps (a : A.Matrix) (t) := a.image_le_goal _ (X.keeps_cut S.top (g.side 0).integral t)
  have within (a : A.Matrix) (t u) := (keeps a t).trans_within (X.cut_within S.top a t u)
  have this (k) (i : k ∈ range L) : len (a.thin.image Q.value (Q.step p k)) (a.deep.image Q.value (Q.step p 0) ⊔ a.thin.goal (Q.step p (k + 1))) +
      len (S.layer X p a.deep (k * θ) false) (ball θ) ≤ excess θ X.value (X.read p) a.thin (N k) (S.win p (k * θ) false) +
        len (a.thin.image X.value (X.read p (S.win p (k * θ) false))) (ball θ) := by
    have low : X.Lowers S.top a.thin (Pi.single p (k * θ)) (S.win p (k * θ) false) := by simpa [depths] using S.lowers g inv p thin (step_mem pos e i) false
    have u := X.len_layer_sup (θ := θ) S.top a.thin (keeps _ (Pi.single p (k * θ))) (inf_le_right (a := a.deep.image X.value (X.cut S.top (depths Θ p 0 false)))) p
    have b : S.layer X p a.deep (k * θ) false ≲ ball 0 := X.view_bounded _ _ inf_le_right ..
    have := (g.side p).image_le_ball a.thin (S.win p (k * θ) false)
    rw [← low.image, Pi.single_eq_same] at u
    rw [excess, sub_add_cancel]
    refine le_trans ?_ (len_mono_left (sup_le (le_inf (le_sup_right.trans (big k i)) ((g.side p).image_le ..)) (le_inf (c := S.layer X p a.deep (k * θ) false) ?_ ?_)) _
      (within_ball (inf_le_right.trans ((g.side p).goal_le a.thin (S.win p (k * θ) false))) _))
    · rw [len_sup_eq (a.thin.image X.value (X.read p (S.win p (k * θ) false))) (S.layer X p a.deep (k * θ) false) (ball θ)]
      refine add_le_add_left (le_of_le_of_eq ?_ u) _
      change len (a.thin.image X.value (_ ⊔ _)) (_ ⊔ a.thin.goal (_ ⊔ _)) ≤ _
      rw [a.thin.image_sup, a.thin.goal_sup]
      refine (len_sup_of_le (le_sup_of_le_right (le_sup_of_le_right (keeps a.thin _)))).trans_le ?_
      exact len_mono_right _ (sup_le_sup (inf_le_left.trans (a.deep.image_mono _ fun _ _ => le_sup_of_le_left (by simp [depths])))
        (le_sup_of_le_left (by simp [add_mul, Pi.single_add]))) ((within ..).trans_le le_sup_right)
    · refine le_trans ?_ (le_sup_left.trans (big k i))
      rw [X.image_read, twist_twist, ← neg_add_rev]; exact X.view_mono _ _ _ _ (inf_le_left.trans (a.deep.image_mono _ fun _ _ => X.cut_le ..))
    · rw [low.goal, Pi.single_eq_same]; exact X.view_mono _ a.deep _ _ inf_le_right
  replace this := sum_le_sum this
  rw [sum_add_distrib, sum_add_distrib, ← S.total_eq g p pos e] at this
  refine ⟨?_, by linarith [long false]⟩
  suffices Q.len a.deep p 0 L + S.total X p a.deep true ≤ S.total X p a.deep false by
    linarith [long true, sum_nonneg (s := range L) fun k _ => len_nonneg (a.thin.image Q.value (Q.step p k)) (a.deep.image Q.value (Q.step p 0) ⊔ a.thin.goal (Q.step p (k + 1)))]
  simp only [Q, X.len_module, total, depths, cond, Nat.cast_zero, zero_mul, Pi.single_zero, zero_add, e]
  rw [len_eq_of_le_left (a.deep.image_mono X.value fun D _ => X.cut_anti S.top (Pi.single_nonneg (i := 1 - p) |>.2 (show 0 ≤ Θ by rw [← e]; positivity)) D)
    (a.deep.goal (X.cut S.top (Pi.single p Θ))) (within ..)]
  exact add_le_add_left (len_mono_right _ (sup_le_sup_right (keeps ..) _) ((within a.deep ..).trans_le le_sup_right)) _

end Shift
end SteinbergForms.Filling.Stokes
