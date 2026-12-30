import Gln.GaussianModel.MaassForms.Line.Frames.JetEstimates
import Gln.GaussianModel.MaassForms.Line.ReducedFrames
import Gln.GaussianModel.MaassForms.AdicConstants.Tensor

noncomputable section
set_option linter.unusedSectionVars false
namespace Maass.Line
open GaussianFoundations Adic Filter Topology Polynomial Matrix Module
variable {ℓ : ℕ} [Fact ℓ.Prime] {σ : Scale} {E : Type} [NontriviallyNormedField E] [IsUltrametricDist E] [CharZero E] (F : Quadratic ℓ E)
  {k : Lin} [Tensor k] [Complete k] (𝒜 : Adic σ E k) {r : σ → ℤ} {w W : ℝ} {ι : σ → Type} [∀ i, Fintype (ι i)] {d : σ → ℕ}

namespace Fractions
variable {Y : ∀ i, Submodule E (ι i → E)}

theorem rk_pos {X : k.Sub Unit} (n : X ≠ ⊥) : 0 < rk X := (rk_nonneg X).lt_of_ne' (by simpa)

def Near (Y : ∀ i, Submodule E (ι i → E)) : Cond E ι := fun x => ∃ y : ∀ i, ι i → E, (∀ i, y i ∈ Y i) ∧ Null fun i => x i - y i

theorem near_iff [∀ i, DecidableEq (ι i)] {p : ∀ i, Matrix (ι i) (ι i) E} (h : ∀ i, IsProj (Y i) (p i)) : Near Y = Kills fun i => 1 - p i := by
  ext x; refine ⟨fun ⟨y, m, n⟩ => ?_, fun n => ⟨_, fun i => (h i).mem (x i), by simpa [Kills, sub_mulVec] using n⟩⟩
  exact ((Bounded.one.sub (bounded_proj h)).null n).congr (.of_forall fun i => by simp [mulVec_sub, sub_mulVec, (h i).fix _ (m i)])

theorem isCond_near (Y : ∀ i, Submodule E (ι i → E)) : IsCond (Near Y) := by
  classical
  obtain ⟨p, h⟩ := exists_isProj Y
  exact near_iff h ▸ isCond_kills (Bounded.one.sub (bounded_proj h))

theorem ker_near (R : Chart ι) (Y) : 𝒜.ker R (Near Y) = 𝒜.sub R Y := by
  classical
  obtain ⟨p, h⟩ := exists_isProj Y
  refine le_antisymm ?_ (𝒜.sub_le_ker R fun x _ m => ⟨x, m, by simp⟩)
  rw [near_iff h, 𝒜.ker_kills R (Bounded.one.sub (bounded_proj h)), 𝒜.sub_eq R h, 𝒜.op_sub R .one (bounded_proj h)]
  intro x m
  obtain ⟨a, b⟩ : x ∈ 𝒜.top R ∧ 𝒜.op R (fun _ => 1) x = 𝒜.op R p x := by simpa [sub_eq_zero] using m
  rw [← 𝒜.op_one R a, b]; simp

theorem near_of_forall {x : ∀ i, ι i → E} {t : σ → ℝ} (h : ∀ᶠ i in σ.𝒰, ∃ y ∈ Y i, ‖x i - y‖ ≤ t i) (n : ∀ C : ℝ, ∀ᶠ i in σ.𝒰, t i ≤ Real.exp (C * σ.N i)) :
    Near Y x := by
  obtain ⟨y, h⟩ := Filter.skolem.1 (h.mono fun i ⟨y, m, l⟩ => (⟨⟨y, m⟩, l⟩ : ∃ y : Y i, ‖x i - y‖ ≤ t i))
  exact ⟨fun i => y i, fun i => (y i).2, null_iff.2 fun C => EventuallyLE.trans h (n C)⟩

variable (ℓ r) in
abbrev Density (d : σ → ℕ) (w : ℝ) : Prop := Tendsto (fun i => d i / ((ℓ : ℝ) ^ (2 * r i) * σ.N i)) σ.𝒰 (𝓝 w)

theorem size_pos (j : ℤ) (i) : 0 < (ℓ : ℝ) ^ j * σ.N i := mul_pos (radius_pos j) (Nat.cast_pos.2 (σ.N_pos i))

theorem Density.nonneg (h : Density ℓ r d w) : 0 ≤ w := ge_of_tendsto' h fun _ => by positivity

theorem Density.tsub {e} (h : Density ℓ r d w) (h' : Density ℓ r e W) : Density ℓ r (fun i => d i - e i) (max (w - W) 0) :=
  ((Tendsto.sub h h').max tendsto_const_nhds).congr fun i => by
    obtain l | l := le_total (d i) (e i)
    · rw [max_eq_right (sub_nonpos.2 (by gcongr))]; simp [l]
    · rw [max_eq_left (sub_nonneg.2 (by gcongr))]; simp [l, sub_div]

theorem Density.le {e} (h : Density ℓ r d w) (h' : Density ℓ r e W) (l : w < W) : ∀ᶠ i in σ.𝒰, d i ≤ e i :=
  (h.eventually_lt h' l).mono fun i l => Nat.cast_le.1 ((div_le_div_iff_of_pos_right (size_pos _ i)).1 l.le)

theorem finrank_multiples {H : E[X]} (z : H ≠ 0) (d : ℕ) : finrank E (multiples H d) = d - H.natDegree := by
  have q (g : E[X]) : (H * g).degree < d ↔ g ∈ degreeLT E (d - H.natDegree) := by
    obtain rfl | n := eq_or_ne g 0
    · simp
    rw [mem_degreeLT, ← natDegree_lt_iff_degree_lt n, ← natDegree_lt_iff_degree_lt (mul_ne_zero z n), natDegree_mul z n]; omega
  have : multiples H d = (degreeLT E (d - H.natDegree)).map (.mulLeft E H) := by
    ext h; rw [mem_multiples]
    exact ⟨by rintro ⟨l, g, rfl⟩; exact ⟨g, (q g).1 l, rfl⟩, by rintro ⟨g, l, rfl⟩; exact ⟨(q g).2 l, g, rfl⟩⟩
  rw [this, ← (Submodule.equivMapOfInjective _ (mul_right_injective₀ z) _).finrank_eq, (degreeLTEquiv E _).finrank_eq, finrank_fin_fun]

theorem red_mono (B : Coords σ E) {H H' : σ → E[X]} {e : σ → ℕ} (h : ∀ i, H' i ∣ H i) (l : ∀ᶠ i in σ.𝒰, d i ≤ e i := by simp) :
    (B.red 𝒜 fun i => multiples (H i) (d i)) ≤ B.red 𝒜 fun i => multiples (H' i) (e i) :=
  𝒜.sub_mono _ (l.mono fun i l _ m => mem_multiples.2 ((mem_multiples.1 m).imp (·.trans_le (Nat.cast_le.2 l)) (h i).trans))

end Fractions

namespace Poles
open Fractions
variable (P : Poles ℓ r W ι) (R : Chart ι) {g : σ → Shift ℓ} {D D' : Div ℓ} {x : ∀ i, ι i → E}

abbrev coords : Coords σ E := ⟨ι, R, P.numerator F, P.numerator_injective F⟩

def Vanishes (g : σ → Shift ℓ) (D : Div ℓ) : Cond E ι := fun x =>
  ∀ C : ℝ, ∀ᶠ i in σ.𝒰, F.Small (P.order i) (orders (r i) (σ.N i) (g i • D)) (Real.exp (C * σ.N i)) (P.numerator F i (x i))

abbrev exact (g : σ → Shift ℓ) (d : σ → ℕ) (D : Div ℓ) (i) := (multiples (F.zeros (orders (r i) (σ.N i) (g i • D))) (d i)).comap (P.numerator F i)

def Narrow (g : σ → Shift ℓ) (d : σ → ℕ) (w : ℝ) : Prop :=
  ∀ D : Div ℓ, w < D.mass → ∀ x : ∀ i, ι i → E, (∀ i, (P.numerator F i (x i)).degree < d i) → P.Vanishes F g D x → Null x

variable {F P} in
theorem Vanishes.sup (h : P.Vanishes F g D x) (h' : P.Vanishes F g D' x) : P.Vanishes F g (D ⊔ D') x := fun C => by
  filter_upwards [h C, h' C] with i h h' b s l
  rw [show g i • (D ⊔ D') = g i • D ⊔ g i • D' from rfl, orders_sup] at l
  exact (lt_max_iff.1 l).elim (h b s) (h' b s)

theorem vanishes_of_near : Near (P.exact F g d D) x → P.Vanishes F g D x
  | ⟨y, m, n⟩, C => (null_iff.1 n C).mono fun i n b s l => by
    grw [← n, ← P.gauss_numerator_le, ← F.coeff_le_gauss _ _ s]
    simp [pow_dvd_iff_taylor.1 (F.zeros_dvd_iff.1 (mem_multiples.1 (m i)).2 b) s l]

theorem null_of_vanishes {κ} (Q : Poles ℓ r w κ) (h : Tendsto r σ.𝒰 atTop) (l : w < D.mass) (v : P.Vanishes F g D x)
    (deg : ∀ᶠ i in σ.𝒰, (P.numerator F i (x i)).degree < ((Q.order i).degree : ℕ))
    (e : ∀ i, ∃ c ≥ 0, ∀ b ∈ disc ℓ (r i), F.gauss b 0 (F.zeros (P.order i)) = c * F.gauss b 0 (F.zeros (Q.order i))) : Null x := by
  obtain ⟨A, a⟩ := Q.exists_determines F h bot_le (.inl rfl) l
  obtain ⟨B, b⟩ := P.norm_le F
  refine null_iff.2 fun C => ?_
  filter_upwards [a, b, v (C - B - A), deg] with i a b v deg
  obtain ⟨c, p, e⟩ := e i
  obtain ⟨z, -, le, -, a⟩ := a (g i)
  refine (b _ (Real.exp (A * σ.N i) * Real.exp ((C - B - A) * σ.N i)) (by positivity) fun b m => ?_).trans_eq (by simp only [← Real.exp_add]; ring_nf)
  refine (a _ deg (Real.exp ((C - B - A) * σ.N i) * c) (by positivity) (.mono (fun b s l => ?_) le) b m).trans_eq (by rw [e b m]; ring)
  rw [mul_assoc, ← e b (of_orders_ne_zero (Nat.ne_zero_of_lt l)).1]; exact v b s l

theorem narrow (h : Tendsto r σ.𝒰 atTop) (g) : P.Narrow F g (fun i => (P.order i).degree) W :=
  fun _ l _ d v => P.null_of_vanishes F P h l v (.of_forall d) fun _ => ⟨1, by simp⟩

variable (h : IsLevel ℓ σ r) (p : 0 < W) (n : 𝒜.top R ≠ ⊥)
include h p n

theorem density_red {Y : σ → Submodule E E[X]} (l : ∀ᶠ i in σ.𝒰, Y i ≤ degreeLT E (P.order i).degree) :
    Density ℓ r (fun i => finrank E (Y i)) (rk ((P.coords F R).red 𝒜 Y) / (rk (𝒜.top R) / W)) := by
  rw [div_div_eq_mul_div]
  refine (((𝒜.tendsto_sub R _).mul (P.tendsto_card h.tendsto)).div_const _).congr' ?_
  filter_upwards [l, (P.tendsto_card h.tendsto).eventually_ne p.ne'] with i l z
  rw [(Submodule.equivMapOfInjective _ (P.numerator_injective F i) _).finrank_eq, Submodule.map_comap_eq_self (P.range_numerator F i ▸ l)]
  have := (div_ne_zero_iff.1 z).1; have := (rk_pos n).ne'
  field_simp

variable (t : Density ℓ r d w) (l : ∀ᶠ i in σ.𝒰, degreeLT E (d i) ≤ degreeLT E (P.order i).degree)
include t l

theorem rk_exact (g D) : rk (𝒜.sub R (P.exact F g d D)) = rk (𝒜.top R) / W * max (w - D.mass) 0 := by
  have := P.density_red F 𝒜 R h p n (Y := fun i => multiples (F.zeros (orders (r i) (σ.N i) (g i • D))) (d i)) (l.mono fun _ => inf_le_of_left_le)
  simp only [Fractions.finrank_multiples (F.zeros_ne_zero _), F.natDegree_zeros] at this
  rw [← tendsto_nhds_unique this (t.tsub (tendsto_degree_orders_smul h.tendsto g D)), mul_div_cancel₀ _ (div_pos (rk_pos n) p).ne']; rfl

theorem eq_exact (s : P.Narrow F g d w) {Q : Cond E ι} (c : IsCond Q) (v : ∀ x, Q x → P.Vanishes F g D x) (le : 𝒜.sub R (P.exact F g d D) ≤ 𝒜.ker R Q) :
    𝒜.sub R (P.exact F g d D) = 𝒜.sub R (P.exact F g d 0) ⊓ 𝒜.ker R Q := by
  have m (D) : 𝒜.sub R (P.exact F g d D) ≤ 𝒜.sub R (P.exact F g d 0) := red_mono 𝒜 (P.coords F R) (by simp)
  have u := div_pos (rk_pos n) p
  have q := P.rk_exact F 𝒜 R h p n t l g
  generalize rk (𝒜.top R) / W = U at u q
  refine eq_of_le_of_rk_le (le_inf (m D) le) (le_of_forall_pos_le_add fun ε e => ?_)
  obtain ⟨ψ, a, b⟩ := D.exists_disjoint 0 (m := max (w - D.mass) 0 + ε / U) (by positivity)
  obtain ⟨Z, lz, wz, ez⟩ := 𝒜.exists_sub_eq R c (P.exact F g d (ψ.about 0))
  have z : 𝒜.sub R Z ≤ ⊥ := (𝒜.sub_le_ker R (P := Null) fun x mod m => s (ψ.about 0 ⊔ D)
    (by rw [Divisor.sup_eq_add b, Divisor.mass_add, Divisor.mass_about]; linarith [le_max_left (w - D.mass) 0, div_pos e u]) x
    (fun i => (mem_multiples.1 (lz i (m i))).1) ((P.vanishes_of_near F ⟨x, fun i => lz i (m i), by simp⟩).sup (v x (wz x mod m)))).trans_eq
    (𝒜.ker_eq_bot R fun _ _ => id)
  have x := rk_sup_add_inf (𝒜.sub R (P.exact F g d (ψ.about 0))) (𝒜.sub R (P.exact F g d 0) ⊓ 𝒜.ker R Q)
  have y := rk_mono (sup_le (m (ψ.about 0)) (inf_le_left (b := 𝒜.ker R Q)))
  rw [inf_left_comm, ← ez, le_bot_iff.1 z, inf_bot_eq, rk_bot, q, Divisor.mass_about, a] at x
  rw [q, Divisor.mass_zero, sub_zero, max_eq_left t.nonneg] at y
  rw [q]; nlinarith [le_max_left (w - (max (w - D.mass) 0 + ε / U)) 0, mul_div_cancel₀ ε u.ne']

theorem exists_reduces (s : P.Narrow F g d w) : ∃ T, Reduces F 𝒜 (P.coords F R) r g d T ∧ T.width = w ∧ T.unit = rk (𝒜.top R) / W := by
  have m {D D'} (l : D ≤ D') : 𝒜.sub R (P.exact F g d D') ≤ 𝒜.sub R (P.exact F g d D) :=
    red_mono 𝒜 (P.coords F R) fun i => F.zeros_dvd_zeros.2 (orders_mono le_rfl fun _ => l _)
  refine ⟨⟨fun D => 𝒜.sub R (P.exact F g d D), w, _, R.sites, div_pos (rk_pos n) p, R.sites.countable_toSet, fun _ => 𝒜.on_sub R _,
    P.rk_exact F 𝒜 R h p n t l g, fun D D' => ?_⟩, ⟨by simpa only [range_numerator] using l, t, rfl, fun _ => rfl⟩, rfl, rfl⟩
  have := P.eq_exact F 𝒜 R h p n t l s ((isCond_near (P.exact F g d D)).and (isCond_near (P.exact F g d D')))
    fun x h => (P.vanishes_of_near F h.1).sup (P.vanishes_of_near F h.2)
  rw [𝒜.ker_and R (isCond_near _) (isCond_near _), ker_near, ker_near] at this
  exact (this (le_inf (m le_sup_left) (m le_sup_right))).trans (inf_eq_right.2 (inf_le_of_left_le (m bot_le)))

end Poles

namespace Poles
variable (P : Poles ℓ r w ι)

theorem vanishes_of_kills {D x} (n : Kills (P.jets F D) x) : P.Vanishes F 1 D x :=
  fun C => (n C).mono fun i n => by rw [Pi.one_apply, one_smul]; exact P.small_of_laurent F n

theorem null_of_jets (h : IsLevel ℓ σ r) {D : Div ℓ} (l : w < D.mass) {x} (n : Kills (P.jets F D) x) : Null x :=
  P.narrow F h.tendsto 1 D l x (fun i => P.degree_numerator F i _) (P.vanishes_of_kills F n)

theorem exists_frame (h : IsLevel ℓ σ r) (p : 0 < w) (R : Chart ι) (n : 𝒜.top R ≠ ⊥) :
    ∃ T, Reduces F 𝒜 (P.coords F R) r 1 (fun i => (P.order i).degree) T ∧ T.width = w ∧ ∀ D, T.K D = 𝒜.ker R (Kills (P.jets F D)) := by
  obtain ⟨T, a, b, -⟩ := P.exists_reduces F 𝒜 R h p n (P.tendsto_degree h.tendsto) (by simp) (P.narrow F h.tendsto 1)
  refine ⟨T, a, b, fun D => (a.K_eq D).trans ((P.eq_exact F 𝒜 R h p n (P.tendsto_degree h.tendsto) (by simp) (P.narrow F h.tendsto 1)
    (isCond_kills (P.bounded_jets F D)) (fun _ => P.vanishes_of_kills F) (𝒜.sub_le_ker R fun x _ m => ?_)).trans (inf_eq_right.2 ?_))⟩
  · exact Null.zero.congr (.of_forall fun i => ((P.jets_eq_zero F).2 (by simpa using (mem_multiples.1 (m i)).2)).symm)
  · exact (𝒜.ker_le_iff R).2 fun Y _ => 𝒜.sub_mono R (.of_forall fun i x _ => mem_multiples.2 ⟨P.degree_numerator F i x, by simp⟩)

end Poles
end Maass.Line
