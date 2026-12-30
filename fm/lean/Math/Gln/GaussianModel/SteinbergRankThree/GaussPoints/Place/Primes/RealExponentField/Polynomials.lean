import Gln.GaussianModel.SteinbergRankThree.GaussPoints.Place.Primes.Defs

noncomputable section
namespace SteinbergRankThree.Gauss.Primes.Numbers
open GaussianFoundations GaussianFoundations.Galois Lin.Sub Maass Filter Topology Function
open Maass.Adic (Scalars)
open Maass.Reduction.ValuationRanks.Valuations (diag diag_apply diag_mem indep_scalar)
open Fintype (card)
open scoped Pointwise

variable {K F : Lin} {ι κ α β : Type} [Finite ι] [Finite κ] [Fintype α] [Fintype β]

scoped instance instModuleMapUnitM : Module (K.Map Unit Unit) K.M where
  smul c m := c (fun _ => m) ()
  one_smul _ := rfl
  mul_smul _ _ _ := rfl
  smul_zero c := congrFun (map_zero c) ()
  smul_add c a b := congrFun (map_add c (fun _ => a) fun _ => b) ()
  add_smul _ _ _ := rfl
  zero_smul _ := rfl

theorem diag_eq_smul (c : K.Map Unit Unit) (u : ι → K.M) : diag ι c u = c • u := diag_apply u

def weigh (c : ι → K.Map Unit Unit) : K.Map ι ι := (Lin.Map.ofMat (.pull (·, ()))).comp ((Lin.Map.pi c).comp (.ofMat (.pull Prod.fst)))

@[simp] theorem weigh_apply (c : ι → K.Map Unit Unit) (u) : weigh c u = fun i => c i • u i := by simp [weigh]; rfl

@[simp] theorem onMap_weigh (φ : Hom K F) (c : ι → K.Map Unit Unit) : φ.onMap (weigh c) = weigh fun i => φ.onMap (c i) := by simp [weigh]

open scoped Classical in
def total (p : α → Prop) : Mat (α × ι) ι := .of (fun y i => ∑ a with p a, y (a, i)) (by intros; simp)

def push (h : α → β) : Mat (α × ι) (β × ι) := .of (fun y p => (total (h · = p.1)).app y p.2) (by intros; apply Mat.app_natural)

def each (f : Mat ι κ) : Mat (α × ι) (α × κ) := .of (fun y p => f.app (fun i => y (p.1, i)) p.2) (by intros; apply Mat.app_natural)

open scoped Classical in
def apart : Mat ι (ι × ι) := .of (fun y p => if p.1 = p.2 then y p.2 else 0) (by intros; split_ifs <;> simp)

section
variable {M : Type} [AddCommGroup M] (y : α × ι → M)
omit [Finite ι] [Finite κ] [Fintype β]

theorem total_app (p : α → Prop) [DecidablePred p] : (total p).app y = fun i => ∑ a with p a, y (a, i) := by
  simp only [total, Mat.of_app]; congr!

theorem push_app [DecidableEq β] (h : α → β) : (push h).app y = fun p => ∑ a with h a = p.1, y (a, p.2) := by simp [push, total_app]

omit [Fintype α] in
@[simp] theorem each_app (f : Mat ι κ) : (each f).app y = fun p => f.app (fun i => y (p.1, i)) p.2 := by simp [each]

@[simp] theorem apart_app [DecidableEq ι] (y : ι → M) : apart.app y = fun p => if p.1 = p.2 then y p.2 else 0 := by
  simp only [apart, Mat.of_app]; congr!

end

structure Window (e : α → ℝ) where
  (γ β : Type)
  [shifts : Fintype γ]
  [terms : Fintype β]
  r : γ → ℝ
  d : β → ℝ
  r_inj : Injective r
  d_inj : Injective d
  base : γ → β
  d_base (g) : d (base g) = r g
  shift : γ → α → β
  d_shift (g a) : d (shift g a) = r g + e a

attribute [instance] Window.shifts Window.terms

def Window.span {e : α → ℝ} (w : Window e) (Y : K.Sub (α × ι)) : K.Sub (w.β × ι) := Finset.univ.sup fun g => Y.map (push (w.shift g))

theorem exists_folner (e : α → ℝ) {q : ℝ} (l : 1 < q) : ∃ s t : Finset ℝ, s.Nonempty ∧ s ⊆ t ∧ (∀ r ∈ s, ∀ a, r + e a ∈ t) ∧ t.card ≤ q * s.card := by
  classical
  let S (n : ℕ) := (Fintype.piFinset fun _ : α => Finset.Iic n).image fun m => ∑ a, m a * e a
  have ne (n) : (S n).Nonempty := by simp [S]
  by_contra! h
  have grows (n) : q ^ n ≤ (S n).card := by
    induction n with
    | zero => simpa using ne 0
    | succ n k =>
      refine le_trans (by rw [pow_succ']; gcongr) (h (S n) _ (ne n) (Finset.image_subset_image (Fintype.piFinset_subset _ _ (by simp))) fun r o a => ?_).le
      obtain ⟨m, b, rfl⟩ := Finset.mem_image.1 o
      refine Finset.mem_image.2 ⟨fun i => m i + if i = a then 1 else 0, ?_, by simp [add_mul, Finset.sum_add_distrib]⟩
      simp only [Fintype.mem_piFinset, Finset.mem_Iic] at b ⊢; grind
  obtain ⟨n, k⟩ := (((tendsto_pow_const_div_const_pow_of_one_lt (card α) l).comp (tendsto_add_atTop_nat 1)).eventually_lt_const
    (show 0 < 1 / q by positivity)).exists
  have b : ((S n).card : ℝ) ≤ (n + 1 : ℕ) ^ card α := mod_cast Finset.card_image_le.trans (by simp)
  rw [comp_apply, div_lt_div_iff₀ (by positivity) (by positivity), pow_succ] at k
  nlinarith [grows n]

theorem le_of_windows (e : α → ℝ) {a b : ℝ} (p : 0 ≤ b) (h : ∀ w : Window e, card w.γ * a ≤ card w.β * b) : a ≤ b := by
  refine (le_iff_forall_one_lt_le_mul₀ p).2 fun q l => ?_
  obtain ⟨s, t, n, i, m, c⟩ := exists_folner e l
  have := h ⟨s, t, (↑), (↑), Subtype.val_injective, Subtype.val_injective, fun g => ⟨_, i g.2⟩, fun _ => rfl, fun g a => ⟨_, m _ g.2 a⟩, fun _ _ => rfl⟩
  simp only [Fintype.card_coe] at this
  have : (0 : ℝ) < s.card := by simpa
  nlinarith

variable [Tensor K] [Tensor F]

scoped instance instModuleScalarsM : Module (Scalars K) K.M := .compHom _ Scalars.val

@[simp] theorem val_smul (c : Scalars K) (m : K.M) : Scalars.val c • m = c • m := rfl

theorem smul_mem {X : K.Sub ι} {u} (c : Scalars K) (m : u ∈ X) : c • u ∈ X := by
  have := diag_mem (indep_scalar c X) m; rwa [diag_eq_smul] at this

def ev (c : α → Scalars K) : K.Map (α × ι) ι := (Lin.Map.ofMat (total fun _ => True)).comp (weigh fun p => Scalars.val (c p.1))

theorem ev_apply (c : α → Scalars K) (y : α × ι → K.M) : ev c y = fun i => ∑ a, c a • y (a, i) := by simp [ev, total_app]

theorem ev_push (c : β → Scalars K) (h : α → β) (y : α × ι → K.M) : ev c ((push h).app y) = ev (fun a => c (h a)) y := by
  classical
  simp only [ev_apply, push_app, Finset.sum_filter, Finset.smul_sum]; ext; rw [Finset.sum_comm]; simp

theorem ev_each (c : α → Scalars K) (f : Mat ι κ) (y) : ev c ((each f).app y) = f.app (ev c y) := by
  rw [show ev c y = ∑ a, fun i => c a • y (a, i) by ext; simp [ev_apply], map_sum, ev_apply]; ext k
  rw [Finset.sum_apply, each_app]; exact Finset.sum_congr rfl fun a _ => (f.app_natural (DistribSMul.toAddMonoidHom K.M (c a)) _ k).symm

theorem ev_mul (z : Scalars K) (c : α → Scalars K) (y : α × ι → K.M) : ev (fun a => z * c a) y = z • ev c y := by
  ext; simp [ev_apply, Finset.smul_sum, mul_smul]

theorem ev_smul (z : Scalars K) (c : α → Scalars K) (y : α × ι → K.M) : ev c (z • y) = z • ev c y := by
  ext; simp [ev_apply, Finset.smul_sum, smul_comm z]

variable (j : SitedFieldEmbedding K F) (t : AddChar ℝ (Scalars F)) (e : α → ℝ) (Y Y' : K.Sub (α × ι))

def value : F.Sub ι := (ev fun a => t (e a)).image (j Y)

@[gcongr] theorem value_mono {Y Y' : K.Sub (α × ι)} (h : Y ≤ Y') : value j t e Y ≤ value j t e Y' := Lin.Map.image_mono _ (j.mono h)

theorem value_sup : value j t e (Y ⊔ Y') = value j t e Y ⊔ value j t e Y' := by simp [value, Lin.Map.image_sup]

theorem value_push (d : β → ℝ) (h : α → β) : value j t d (Y.map (push h)) = value j t (fun a => d (h a)) Y := by
  ext; simp [value, ev_push]

theorem value_each (f : Mat ι κ) : value j t e (Y.map (each f)) = (value j t e Y).map f := by
  ext; simp [value, ev_each, -each_app]

theorem value_shift (r : ℝ) : value j t (fun a => r + e a) Y ≤ value j t e Y := Lin.Map.image_le_iff.2 fun y m => by
  simp only [Lin.Map.mem_preimage, t.map_add_eq_mul, ev_mul]; exact smul_mem _ (Lin.Map.mem_image.2 ⟨y, m, rfl⟩)

theorem value_apart (X : K.Sub α) : value j t e (X.map apart) = (weigh fun a => Scalars.val (t (e a))).image (j X) := by
  classical
  ext; simp [value, ev_apply]

theorem value_span {e : α → ℝ} (w : Window e) : value j t w.d (w.span Y) ≤ value j t e Y :=
  Finset.sup_induction (p := fun X => value j t w.d X ≤ value j t e Y) (by simp [value]) (fun _ a _ b => by rw [value_sup]; exact sup_le a b)
    fun g _ => by simp only [value_push, w.d_shift, value_shift]

structure Generic : Prop where
  rk_le {ι α : Type} [Finite ι] [Fintype α] {e : α → ℝ} (Y : K.Sub (α × ι)) : Injective e → rk Y ≤ card α * rk (value j t e Y)
  le_rk {ι α : Type} [Finite ι] [Fintype α] {e : α → ℝ} (Y : K.Sub (α × ι)) (w : Window e) : card w.γ * rk (value j t e Y) ≤ rk (w.span Y)

namespace Generic
variable {j t} (h : Generic j t)
include h

theorem rk_span {e : α → ℝ} (w : Window e) : rk (w.span Y) ≤ card w.β * rk (value j t e Y) :=
  (h.rk_le _ w.d_inj).trans (by gcongr; apply value_span)

theorem rk_eq {j' : SitedFieldEmbedding K F} {t'} (h' : Generic j' t') : rk (value j t e Y) = rk (value j' t' e Y) :=
  (le_of_windows e (rk_nonneg _) fun w => (h.le_rk Y w).trans (h'.rk_span Y w)).antisymm
    (le_of_windows e (rk_nonneg _) fun w => (h'.le_rk Y w).trans (h.rk_span Y w))

theorem dilate (σ : SitedFieldEmbedding K K) {c : ℝ} (n : c ≠ 0) : Generic (j.comp σ) (t.mulShift c) where
  rk_le Y i := (σ.rk_eq Y).ge.trans (h.rk_le (σ Y) ((mul_right_injective₀ n).comp i))
  le_rk {_ _ _ _ e} Y w := (h.le_rk (e := (c * e ·)) (σ Y) ⟨w.γ, w.β, _, _, (mul_right_injective₀ n).comp w.r_inj, (mul_right_injective₀ n).comp w.d_inj,
    w.base, by simp [w.d_base], w.shift, by simp [w.d_shift, mul_add]⟩).trans_eq (by rw [← σ.rk_eq (w.span Y)]; simp [Window.span])

theorem exists_ker (f : Mat ι κ) {ε : ℝ} (p : 0 < ε) : ∃ (w : Window e) (X : _), dist (value j t e Y ⊓ ker f) (value j t w.d X) < ε := by
  by_contra! far
  have (w : Window e) : card w.γ * rk (value j t e Y) ≤ card w.β * (rk (value j t e Y) - ε) := by
    have l : value j t w.d (w.span Y ⊓ ker (each f)) ≤ value j t e Y ⊓ ker f := le_inf ((value_mono _ _ _ inf_le_left).trans (value_span ..))
      (map_le_iff.1 (by rw [← value_each, map_inf_comap]; simp [value]))
    have a := far w (w.span Y ⊓ ker (each f)); rw [dist_comm, dist_of_le l] at a
    have b : rk ((w.span Y).map (each f)) ≤ card w.β * rk ((value j t e Y).map f) :=
      (h.rk_le _ w.d_inj).trans (by rw [value_each]; gcongr; apply value_span)
    nlinarith [h.le_rk Y w, h.rk_le (w.span Y ⊓ ker (each f)) w.d_inj, rk_exact (each f) (w.span Y), rk_exact f (value j t e Y),
      (card w.β).cast_nonneg (α := ℝ)]
  obtain ⟨s, u, n, i, m, -⟩ := exists_folner e one_lt_two
  have z := this ⟨s, u, (↑), (↑), Subtype.val_injective, Subtype.val_injective, fun g => ⟨_, i g.2⟩, fun _ => rfl, fun g a => ⟨_, m _ g.2 a⟩, fun _ _ => rfl⟩
  linarith [le_of_windows e (nonneg_of_mul_nonneg_right (z.trans' (mul_nonneg (by positivity) (rk_nonneg _))) (by simpa using n.mono i)) this]

end Generic
end SteinbergRankThree.Gauss.Primes.Numbers
