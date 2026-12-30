import Gln.GaussianModel.SteinbergRankThree.Frames.ThickPoints.AbsorbingSystems.Tower.WideFrame
import Gln.GaussianModel.SteinbergRankThree.Frames.ThickPoints.AbsorbingSystems.RationalFieldWeights
import Gln.GaussianModel.SteinbergRankThree.Frames.Degrees.Basic

noncomputable section

namespace SteinbergRankThree.Pads
open GaussianFoundations GaussianFoundations.Galois Lin.Sub Maass Filter Topology Real Finset Surface

variable {Ω : Lin} [Tensor Ω] [Complete Ω] [IsRich Ω] {G : HaarGroup} {P : Type} [MulAction G P] {S : Surface Ω G P} {v : S.Var}
  {Φ : Type} [Group Φ] [TopologicalSpace Φ] (R : v.Setting Φ) {A : Ω.Sub Unit} {ε w d d' : ℝ} {s : Finset Φ} {α : Profile G}

def conj (φ : Φ) : fullSystems R.field →* fullSystems R.field where
  toFun X := ⟨R.conj φ X, conj_full R X.2 φ⟩
  map_one' := Subtype.ext (R.conj_one φ)
  map_mul' X Y := Subtype.ext (R.conj_mul φ (over_of_full X.2 _) (over_of_full Y.2 _))

def level (X : fullSystems R.field) (w : ℝ) : fullSystems R.field := conj R (R.Fr (log w)) X

variable {R} {X Y : fullSystems R.field}

theorem conj_conj (φ χ) : conj R χ (conj R φ X) = conj R (φ * χ) X := Subtype.ext (R.mul_conj φ χ (over_of_full X.2 _)).symm

@[simp] theorem level_one : level R X 1 = X := Subtype.ext (by simpa [level, conj] using R.one_conj (over_of_full X.2 _))

theorem coe_over (X : fullSystems R.field) : X.1.Over v.const v.field := R.over (over_of_full X.2 _)

theorem coe_conj (a : R.field A) (e : sys ⊤ A = X) (φ) : conj R φ X = sys ⊤ (R.act φ A) := by
  simpa [conj, e] using R.conj_sys φ R.const.top a

variable [v.Pointed]

variable (R) in
def tame : Submonoid (fullSystems R.field) where
  carrier := {X | (∃ c, ∀ (W : Weight R.const R.field) φ, Mild (W.ent ·.1) c (conj R φ X)) ∧
    ∀ φ, ∃ d, ∀ x, v.DegLe (conj R (φ * R.Fr x) X) (d * exp x)}
  one_mem' := ⟨⟨0, by simp [Mild]⟩, fun _ => ⟨0, by simpa using Var.DegLe.one (v := v)⟩⟩
  mul_mem' := fun ⟨⟨_, a⟩, x⟩ ⟨⟨_, b⟩, y⟩ => ⟨⟨_, fun W φ => map_mul (conj R φ) .. ▸ (a W φ).mul (b W φ)⟩, fun φ =>
    let ⟨d, x⟩ := x φ; let ⟨d', y⟩ := y φ; ⟨d + d', fun s => by simpa [add_mul] using (x s).mul (y s)⟩⟩

theorem conj_tame (x : X ∈ tame R) (φ) : conj R φ X ∈ tame R :=
  ⟨x.1.imp fun _ h W χ => by simpa only [conj_conj] using h W _, fun χ => by simpa only [conj_conj, mul_assoc] using x.2 (φ * χ)⟩

theorem exists_tame_near (g : R.HasGrowth) (a : R.field A) (p : 0 < exc ⊤ A) (e : 0 < ε) :
    ∃ B, R.field B ∧ 0 < exc ⊤ B ∧ dist A B ≤ ε * exc ⊤ A ∧ ∃ X ∈ tame R, sys ⊤ B = X := by
  obtain ⟨B, b, near, -, poly⟩ := g a _ (lt_min (mul_pos e p) (half_pos p))
  rw [le_min_iff] at near
  have q : 0 < exc ⊤ B := by linarith [excess_triangle₄ ⊤ B A, excess_le_dist₂ B A, dist_comm A B]
  let X : fullSystems R.field := ⟨_, B, b.mem, q, rfl⟩
  obtain ⟨C, -, h⟩ := exists_ent_pow_le R X.2 poly
  refine ⟨B, b.mem, q, near.1, X, ⟨⟨⌈C⌉₊, fun W φ m Y => (h W φ m _ Y.2).trans (by grw [← Nat.le_ceil])⟩, fun φ => ?_⟩, rfl⟩
  obtain ⟨K, -, k⟩ := v.exists_degLe_of_deficit
  obtain ⟨C, l⟩ := b.deficit φ
  refine ⟨K * C / exc ⊤ B, fun x => ?_⟩
  have r := excess_top_act R b.mem (φ * R.Fr x)
  rw [coe_conj b.mem rfl]
  refine (k (R.field_le (R.act.mem _ b.mem)) (fun e => by simp [← r, e] at q) fun T m o => l x T m ?_).mono (le_of_eq (by rw [r]; ring))
  simpa only [R.act.inv_apply_apply _ b.mem] using (R.act (φ * R.Fr x)⁻¹).on (R.act.mem _ b.mem) o

theorem exists_tame_has (f : R.HasFractions) (g : R.HasGrowth) (c : ∀ φ ∈ s, S.IsCell ((R.scaling φ).app α)) (l : S.bound * α.peak ≤ w) (e : 0 < ε) :
    ∃ X ∈ tame R, ∀ φ ∈ s, ∀ u > 0, v.Has ε (u * ((R.scaling φ).scale * w)) (u • (R.scaling φ).app α) (conj R φ (level R X u)) := by
  have (φ : s) : ∃ X ∈ tame R, ∀ u > 0, v.Has ε (u * ((R.scaling φ).scale * w)) (u • (R.scaling φ).app α) (conj R φ (level R X u)) := by
    obtain ⟨A, ⟨a, -⟩, h⟩ := f (w := (R.scaling φ).scale * w) (c φ φ.2).ne_zero (c φ φ.2).small
      (by rw [Scaling.peak_app, mul_left_comm]; exact mul_le_mul_of_nonneg_left l (R.scale_pos φ).le) _ (half_pos e)
    obtain ⟨B, b, p, near, X, x, k⟩ := exists_tame_near g a (excess_top_act R a _ ▸ (Sys.over_sys.1 (h 0).over).2.2) (div_pos e four_pos)
    refine ⟨_, conj_tame x φ.1⁻¹, fun u q => ?_⟩
    rw [level, conj_conj, conj_conj, R.Fr_comm, inv_mul_cancel_left, coe_conj b k]
    have := (h (log u)).move (δ := ε / 4) (R.field_le (R.act.mem (R.Fr (log u)) b)) (by rwa [excess_top_act R b])
      (by rwa [top_inf_eq, top_inf_eq, excess_top_act R a, (R.act _).dist_eq a b])
    simpa only [exp_log q] using this.mono (by linarith)
  choose X x h using this
  refine ⟨∏ φ, X φ, prod_mem fun φ _ => x φ, fun φ m u p => ?_⟩
  obtain ⟨Y, k⟩ := dvd_prod_of_mem X (mem_univ ⟨φ, m⟩)
  simpa only [k, level, map_mul, Submonoid.coe_mul] using (h ⟨φ, m⟩ u p).mul_right (coe_over (conj R φ (level R Y u)))

theorem exists_wide (f : R.HasFractions) (k : v.Corrects) (g : R.HasGrowth) (s : Finset Φ) : ∃ N ∈ tame R, ∃ K : ℕ, ∀ ε > 0, ∃ r ≥ 1,
    ∀ᶠ β in thin G, ∃ F ∈ tame R, ∀ J, ∀ φ ∈ s, v.Has ε ((R.scaling φ).scale * (2 ^ J * (r : ℕ) / 2)) ((R.scaling φ).app β)
      (conj R φ (tower (level R N) (2 ^ J) (range (J + 1)) (K • (.C r + .X)) * F)) := by
  obtain ⟨ε₀, p, K, k⟩ := k.has_tower
  have turn φ : Tendsto (fun α => (R.scaling φ).scale⁻¹ • (R.scaling φ).app α) (thin G) (thin G) :=
    .comp (Level.thin_bot (G := G) ▸ Level.tendsto_smul ⊥ (inv_pos.2 (R.scale_pos φ))) (R.scaling φ).tendsto_app_thin
  have back {u : ℝ} (q : 0 < u) φ (α : Profile G) : (u * (R.scaling φ).scale) • (R.scaling φ).scale⁻¹ • α = u • α := by
    have p := R.scale_pos φ
    ext; simp [p.le, q.le, (mul_pos q p).le]; field_simp
  have fits := (R.thin_all (t := s) fun _ _ => S.thin_isCell).and ((tendsto_peak_thin.const_mul S.bound).eventually_le_const (show S.bound * 0 < 1 by simp))
  obtain ⟨γ, k, c, l⟩ := (((eventually_all_finset s).2 fun φ _ => (turn φ).eventually k).and fits).exists
  obtain ⟨N, n, h⟩ := exists_tame_has f g c l p
  refine ⟨N, n, K, fun ε e => ?_⟩
  obtain ⟨r, k, big⟩ := (((eventually_all_finset s).2 fun φ m => k φ m ε e).and (eventually_ge_atTop 1)).exists
  use r, big
  filter_upwards [(eventually_all_finset s).2 fun φ m => (turn φ).eventually (k φ m), fits] with β k ⟨c, l⟩
  obtain ⟨F, x, h'⟩ := exists_tame_has f g c (l.trans (Nat.one_le_cast.2 big)) (div_pos e four_pos)
  refine ⟨F, x, fun J φ m => ?_⟩
  have := k φ m (Z := fun u => conj R φ (level R N u)) (Y := conj R φ F) (R.scale_pos φ) fun u q => by simpa [back q] using h φ m u q
  rw [show (R.scaling φ).scale • _ = (R.scaling φ).app β by simpa using back one_pos φ ((R.scaling φ).app β)] at this
  simpa [tower] using this (by simpa using h' φ m 1 one_pos) J

variable (R) in
def Deg (s : Finset Φ) (X : fullSystems R.field) (d : ℝ) : Prop := ∀ φ ∈ s, v.DegLe (conj R φ X) (d * (R.scaling φ).scale)

theorem Deg.mono (x : Deg R s X d) (k : Y ∣ X) (l : d ≤ d') : Deg R s Y d' := fun φ m => by
  obtain ⟨Z, rfl⟩ := k
  exact ((x φ m).mono (mul_le_mul_of_nonneg_right l (R.scale_pos φ).le)).of_covers (coe_over _)
    (map_mul (conj R φ) .. ▸ Sys.covers_mul v.rich (coe_over _) (coe_over _))

theorem Deg.mul (x : Deg R s X d) (y : Deg R s Y d') : Deg R s (X * Y) (d + d') := fun φ m => by simpa [add_mul] using (x φ m).mul (y φ m)

theorem Deg.pow (x : Deg R s X d) (n : ℕ) : Deg R s (X ^ n) (n * d) := fun φ m => by simpa [mul_assoc] using (x φ m).pow n

theorem Deg.tower {Z : ℝ → fullSystems R.field} (z : ∀ w > 0, Deg R s (Z w) (w * d)) (p : 0 < w) (I f) : Deg R s (tower Z w I f) (bulk I f * (w * d)) := by
  intro φ m
  convert Var.DegLe.prod (s := I) fun i _ => (z (w / 2 ^ i) (by positivity)).pow (f.eval i) φ m using 1
  · simp [Pads.tower]
  · simp only [bulk, sum_mul]; exact sum_congr rfl fun _ _ => by ring

theorem exists_deg (x : X ∈ tame R) (s) : ∃ d > 0, ∀ w > 0, Deg R s (level R X w) (w * d) := by
  choose D h using x.2
  obtain ⟨d, p, l⟩ := ((eventually_gt_atTop 0).and ((eventually_all_finset s).2 fun φ _ =>
    (tendsto_id.atTop_mul_const (R.scale_pos φ)).eventually_ge_atTop (D φ))).exists
  refine ⟨d, p, fun w q φ m => ?_⟩
  rw [level, conj_conj, R.Fr_comm]
  exact (h φ _).mono (by grw [l φ m, exp_log q]; exact le_of_eq (by simp only [id]; ring))

end SteinbergRankThree.Pads
