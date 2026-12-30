import Gln.GaussianModel.RankTwo.Foundations.SampledSystems.Product

noncomputable section
namespace RankTwoForms.Samp
open GaussianFoundations GaussianFoundations.Galois Maass Filter Topology

variable {K K' : Lin} [Tensor K] [Tensor K'] {P : Type} {α : Type*} (X Y Z : Samp K P) (w : Weight P) (x y : ℝ) {Λ : ℝ}

def surplus : ℝ := w fun z => (X.rank z - x)⁺

def shortfall : ℝ := w fun z => (x - X.rank z)⁺

def RankLE : Prop := X.surplus w x = 0

def RankGE : Prop := X.shortfall w x = 0

structure HasRank : Prop where
  le : X.RankLE w x
  ge : X.RankGE w x

@[simp] theorem surplus_nonneg : 0 ≤ X.surplus w x := w.nonneg fun _ => posPart_nonneg _
@[simp] theorem shortfall_nonneg : 0 ≤ X.shortfall w x := w.nonneg fun _ => posPart_nonneg _
@[simp] theorem surplus_map (σ : Galois.Point K K') : (X.map σ).surplus w x = X.surplus w x := by simp [surplus]
@[simp] theorem shortfall_map (σ : Galois.Point K K') : (X.map σ).shortfall w x = X.shortfall w x := by simp [shortfall]

theorem surplus_sub_shortfall : X.surplus w x - X.shortfall w x = w X.rank - w.mass * x := by
  rw [surplus, shortfall, ← w.map_sub, ← w.const, ← w.map_sub]; exact w.congr fun z => by rw [← neg_sub _ x, posPart_neg, posPart_sub_negPart]

theorem surplus_add_shortfall : X.surplus w x + X.shortfall w x = w fun z => |X.rank z - x| := by
  rw [surplus, shortfall, ← w.map_add]; exact w.congr fun z => by rw [← neg_sub _ x, posPart_neg, posPart_add_negPart]

theorem surplus_mul_le (p : 0 ≤ x := by positivity) : (X * Y).surplus w (x * y) ≤ X.surplus w x * Y.size + x * Y.surplus w y := by
  simp only [surplus, ← w.mul_const, ← w.const_mul, ← w.map_add, rank_mul]
  refine w.mono fun z => sup_le ?_ (by have := Y.size_nonneg; positivity)
  nlinarith [mul_le_mul (le_posPart (X.rank z - x)) (Y.rank_le_size z) (Y.rank_nonneg z) (posPart_nonneg _), le_posPart (Y.rank z - y)]

theorem shortfall_mul_le (p : 0 ≤ x := by positivity) (q : 0 ≤ y := by positivity) : (X * Y).shortfall w (x * y) ≤ X.shortfall w x * y + x * Y.shortfall w y := by
  simp only [shortfall, ← w.mul_const, ← w.const_mul, ← w.map_add, rank_mul]
  refine w.mono fun z => sup_le ?_ (by positivity)
  have a : x - (x - X.rank z)⁺ ≤ X.rank z := sub_le_comm.1 (le_posPart _)
  have b : y - (y - Y.rank z)⁺ ≤ Y.rank z := sub_le_comm.1 (le_posPart _)
  linarith [mul_le_mul a b (sub_nonneg.2 (sup_le (sub_le_self _ (Y.rank_nonneg z)) q)) (X.rank_nonneg z),
    mul_nonneg (posPart_nonneg (x - X.rank z)) (posPart_nonneg (y - Y.rank z))]

variable {X Y w x y}

theorem rankLE_iff : X.RankLE w x ↔ ∀ ε > 0, ∀ᶠ z in w.ae, X.rank z ≤ x + ε :=
  (w.eq_zero_iff fun _ => posPart_nonneg _).trans (forall₂_congr fun ε e => by simp [posPart_def, e.le, add_comm])

theorem rankGE_iff : X.RankGE w x ↔ ∀ ε > 0, ∀ᶠ z in w.ae, x ≤ X.rank z + ε :=
  (w.eq_zero_iff fun _ => posPart_nonneg _).trans (forall₂_congr fun ε e => by simp [posPart_def, e.le, add_comm])

theorem hasRank_iff : X.HasRank w x ↔ (w fun z => |X.rank z - x|) = 0 := by
  rw [← surplus_add_shortfall, add_eq_zero_iff_of_nonneg (by simp) (by simp)]; exact ⟨fun h => ⟨h.1, h.2⟩, fun h => ⟨h.1, h.2⟩⟩

theorem hasRank_iff_tendsto : X.HasRank w x ↔ Tendsto X.rank w.ae (𝓝 x) :=
  hasRank_iff.trans ((w.eq_zero_iff fun _ => abs_nonneg _).trans ((Metric.nhds_basis_closedBall (x := x)).tendsto_right_iff (f := X.rank)).symm)

theorem RankLE.of_forall (h : ∀ z, X.rank z ≤ x) : X.RankLE w x := by simp [RankLE, surplus, posPart_eq_zero.2 (sub_nonpos.2 (h _))]
theorem RankGE.of_forall (h : ∀ z, x ≤ X.rank z) : X.RankGE w x := by simp [RankGE, shortfall, posPart_eq_zero.2 (sub_nonpos.2 (h _))]
theorem HasRank.of_forall (h : ∀ z, X.rank z = x) : X.HasRank w x := ⟨.of_forall (h · |>.le), .of_forall (h · |>.ge)⟩

theorem RankLE.mean_le (h : X.RankLE w x) : w X.rank ≤ w.mass * x := by linarith [X.surplus_sub_shortfall w x, X.shortfall_nonneg w x, Eq.le h]
theorem RankGE.le_mean (h : X.RankGE w x) : w.mass * x ≤ w X.rank := by linarith [X.surplus_sub_shortfall w x, X.surplus_nonneg w x, Eq.le h]
theorem HasRank.mean_eq (h : X.HasRank w x) : w X.rank = w.mass * x := h.le.mean_le.antisymm h.ge.le_mean
theorem RankLE.shortfall_eq (h : X.RankLE w x) : X.shortfall w x = w.mass * x - w X.rank := by linarith [X.surplus_sub_shortfall w x, Eq.le h, Eq.ge h]
theorem RankGE.surplus_eq (h : X.RankGE w x) : X.surplus w x = w X.rank - w.mass * x := by linarith [X.surplus_sub_shortfall w x, Eq.le h, Eq.ge h]
theorem RankLE.hasRank (h : X.RankLE w x) (m : w.mass * x ≤ w X.rank) : X.HasRank w x := ⟨h, h.shortfall_eq.trans (by linarith [h.mean_le])⟩
theorem RankGE.hasRank (h : X.RankGE w x) (m : w X.rank ≤ w.mass * x) : X.HasRank w x := ⟨h.surplus_eq.trans (by linarith [h.le_mean]), h⟩

theorem RankLE.of_le {Y : Samp K' P} {v : Weight P} (h : X.RankLE w x) (r : ∀ z, Y.rank z ≤ X.rank z) (p : x ≤ y := by rfl) (a : v.ae ≤ w.ae := by rfl) : Y.RankLE v y :=
  rankLE_iff.2 fun ε e => ((rankLE_iff.1 h ε e).filter_mono a).mono fun z _ => by linarith [r z]

theorem RankGE.of_le {Y : Samp K' P} {v : Weight P} (h : X.RankGE w x) (r : ∀ z, X.rank z ≤ Y.rank z) (p : y ≤ x := by rfl) (a : v.ae ≤ w.ae := by rfl) : Y.RankGE v y :=
  rankGE_iff.2 fun ε e => ((rankGE_iff.1 h ε e).filter_mono a).mono fun z _ => by linarith [r z]

theorem HasRank.congr {Y : Samp K' P} (h : X.HasRank w x) (r : Y.rank = X.rank) : Y.HasRank w x := by rwa [hasRank_iff, r, ← hasRank_iff]

theorem RankLE.sub (h : X.RankLE w x) (s : Y.IsSub X) : Y.RankLE w x := h.of_le (s.rank_le ·)
theorem RankLE.map (h : X.RankLE w x) (σ : Galois.Point K K') : (X.map σ).RankLE w x := (surplus_map ..).trans h
theorem RankGE.map (h : X.RankGE w x) (σ : Galois.Point K K') : (X.map σ).RankGE w x := (shortfall_map ..).trans h
theorem HasRank.map (h : X.HasRank w x) (σ : Galois.Point K K') : (X.map σ).HasRank w x := ⟨h.le.map σ, h.ge.map σ⟩

theorem RankLE.restrict (h : X.RankLE w x) (s : Set P) : X.RankLE (w.restrict s) x :=
  h.of_le (fun _ => le_rfl) le_rfl fun _ m => w.ae_restrict_iff.2 (Eventually.mono m fun _ a _ => a)

theorem RankGE.restrict (h : X.RankGE w x) (s : Set P) : X.RankGE (w.restrict s) x :=
  h.of_le (fun _ => le_rfl) le_rfl fun _ m => w.ae_restrict_iff.2 (Eventually.mono m fun _ a _ => a)

theorem HasRank.restrict (h : X.HasRank w x) (s : Set P) : X.HasRank (w.restrict s) x := ⟨h.le.restrict s, h.ge.restrict s⟩

@[simp] theorem HasRank.one : (1 : Samp K P).HasRank w 1 := .of_forall rank_one

theorem RankLE.mul (h : X.RankLE w x) (k : Y.RankLE w y) : (X * Y).RankLE w (x * y) := rankLE_iff.2 fun ε e => by
  obtain ⟨δ, d, l⟩ := (((show Continuous fun δ : ℝ => (x + δ) * (y + δ) by fun_prop).tendsto' 0 (x * y) (by simp)).eventually_le_const (lt_add_of_pos_right _ e)).exists_gt
  filter_upwards [rankLE_iff.1 h δ d, rankLE_iff.1 k δ d] with z a b using rank_mul X Y z ▸ (mul_le_mul a b (by simp) ((X.rank_nonneg z).trans a)).trans l

theorem RankGE.mul (h : X.RankGE w x) (k : Y.RankGE w y) (p : 0 ≤ x := by positivity) (q : 0 ≤ y := by positivity) : (X * Y).RankGE w (x * y) :=
  (shortfall_nonneg ..).antisymm' ((X.shortfall_mul_le Y w x y).trans (by rw [h, k]; simp))

theorem HasRank.mul (h : X.HasRank w x) (k : Y.HasRank w y) : (X * Y).HasRank w (x * y) := by
  rw [hasRank_iff_tendsto] at *; rw [rank_mul']; exact h.mul k

section
variable {s : Finset α} {X : α → Samp K P} {x : α → ℝ}

theorem RankLE.prod (h : ∀ a ∈ s, (X a).RankLE w (x a)) : (∏ a ∈ s, X a).RankLE w (∏ a ∈ s, x a) := by
  induction s using Finset.cons_induction with
  | empty => exact HasRank.one.le
  | cons a s _ e => rw [Finset.forall_mem_cons] at h; simpa only [Finset.prod_cons] using h.1.mul (e h.2)

theorem RankGE.prod (h : ∀ a ∈ s, (X a).RankGE w (x a)) (p : ∀ a ∈ s, 0 ≤ x a) : (∏ a ∈ s, X a).RankGE w (∏ a ∈ s, x a) := by
  induction s using Finset.cons_induction with
  | empty => exact HasRank.one.ge
  | cons a s _ e => rw [Finset.forall_mem_cons] at h p; simpa only [Finset.prod_cons] using h.1.mul (e h.2 p.2) p.1 (Finset.prod_nonneg p.2)

theorem HasRank.prod (h : ∀ a ∈ s, (X a).HasRank w (x a)) : (∏ a ∈ s, X a).HasRank w (∏ a ∈ s, x a) :=
  hasRank_iff_tendsto.2 ((tendsto_finsetProd s fun a m => hasRank_iff_tendsto.1 (h a m)).congr (by simp))

end

theorem RankLE.pow (h : X.RankLE w x) (m : ℕ) : (X ^ m).RankLE w (x ^ m) := by simpa using RankLE.prod (s := .range m) fun _ _ => h
theorem HasRank.pow (h : X.HasRank w x) (m : ℕ) : (X ^ m).HasRank w (x ^ m) := by simpa using HasRank.prod (s := .range m) fun _ _ => h

theorem RankGE.pow (h : X.RankGE w x) (m : ℕ) (p : 0 ≤ x := by positivity) : (X ^ m).RankGE w (x ^ m) := by
  simpa using RankGE.prod (s := .range m) (fun _ _ => h) fun _ _ => p

variable [Complete K] [IsRich K]

variable (Y w y) in
theorem mul_hull_le_shortfall (l : 0 ≤ Λ := by positivity) : y * Z.hull w Λ ≤ (Y * Z).hull w Λ + Λ * (Y.shortfall w y * Z.size) := by
  grw [mul_hull_le Y Z w y, shortfall, ← w.mul_const]; gcongr; exact Z.rank_le_size _

variable (Y w y) in
theorem deficit_mul_le_surplus (l : 0 ≤ Λ := by positivity) : (Y * Z).deficit w Λ ≤ y * Z.deficit w Λ + Λ * (Y.surplus w y * Z.size) := by
  grw [deficit_mul_le Y Z w y, surplus, ← w.mul_const]; gcongr; exact Z.rank_le_size _

theorem RankGE.mul_hull_le (h : Y.RankGE w y) (Z : Samp K P) (l : 0 ≤ Λ := by positivity) : y * Z.hull w Λ ≤ (Y * Z).hull w Λ :=
  (mul_hull_le_shortfall Y Z w y).trans (by rw [h]; simp)

theorem RankLE.deficit_mul_le (h : Y.RankLE w y) (Z : Samp K P) (l : 0 ≤ Λ := by positivity) : (Y * Z).deficit w Λ ≤ y * Z.deficit w Λ :=
  (deficit_mul_le_surplus Y Z w y).trans (by rw [h]; simp)

end RankTwoForms.Samp
