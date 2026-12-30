import Gln.GaussianModel.SteinbergRankThree.Lamination.Ordinary.TaylorPolynomials
import Gln.GaussianModel.SteinbergRankThree.Lamination.Ordinary.Factors

noncomputable section

namespace SteinbergRankThree.Lam

open Maass Half Filter Topology Set Function
open scoped NNReal

variable [Datum] {σ : Scale} {ι : Type} [Fintype ι] [DecidableEq ι] {P : ι → Type} [∀ a, Leaf (P a)] {𝕜 : Coef} {a : ι} {φ : (∀ a, P a) → P a}
  {f f' : (∀ a, P a) → Cl} {Q S : Type} [Leaf Q] [Leaf S]

theorem isFn_coeff_taylor {F : S → Q → Cl} {x : S → Q} (h : IsFn 𝕜 fun p : S × Q => F p.1 p.2) (k : IsFn 𝕜 x) (d) :
    IsFn 𝕜 fun s => (taylor (x s) (F s)).coeff d := by
  classical
  have slice {f : S × Q → Cl} (h : IsFn 𝕜 f) (s) : HasTaylor (x s) (fun y => f (s, y)) (taylor (x s) fun y => f (s, y)) :=
    let ⟨_, l, k⟩ := ((eventually_ge_atTop 𝕜).and (Coef.eventually_has s)).exists; ((h.mono l).comp ((isFn_point k).prodMk isFn_id)).hasTaylor _
  have left {u : S → Cl} (h : IsFn 𝕜 u) (d) : IsFn 𝕜 fun s => (taylor (x s) fun _ => u s).coeff d := by
    simp only [taylor_const, MvPowerSeries.coeff_C]; split_ifs; exacts [h, isFn_zero]
  suffices ∀ f : S × Q → Cl, IsFn 𝕜 f → ∀ d, IsFn 𝕜 fun s => (taylor (x s) fun y => f (s, y)).coeff d from this _ h d
  intro f h
  induction h using IsFn.induction with
  | const c m => exact left (isFn_const m)
  | coord v => cases v; exacts [left (isFn_coord _), fun d => ((isFn_coord _).coeff_taylor d).comp k]
  | wall w m =>
    obtain ⟨w, m, rfl⟩ | ⟨w, m, rfl⟩ := m
    exacts [left (isFn_wall_inv m), fun d => ((isFn_wall_inv m).coeff_taylor d).comp k]
  | add f g a b u v => intro d; simp only [((slice a _).add (slice b _)).eq, map_add]; exact (u d).add (v d)
  | mul f g a b u v => intro d; simp only [((slice a _).mul (slice b _)).eq, MvPowerSeries.coeff_mul]; exact .sum fun _ _ => (u _).mul (v _)

def taylorAlong (n : ℕ) (a : ι) (φ : (∀ a, P a) → P a) (f : (∀ a, P a) → Cl) (z : ∀ a, P a) : Cl := taylorPoly n (φ z) (fun y => f (update z a y)) (z a)

theorem taylorAlong_const (n) (x : P a) : taylorAlong n a (fun _ => x) = onFactor a (taylorPoly n x) := rfl

theorem isLinear_taylorAlong (h : IsFn 𝕜 φ) (n) : IsLinear 𝕜 (taylorAlong n a φ) where
  isFn {f} k := .sum fun d _ => (isFn_coeff_taylor (F := fun z y => f (update z a y)) (k.comp (isFn_update isFn_fst isFn_snd)) h d.1).mul
    (.prod fun v _ => (((isFn_coord v).comp (isFn_apply a)).sub ((isFn_coord v).comp h)).pow _)
  add u v := funext fun z =>
    let ⟨_, l, u, v⟩ := ((Coef.eventually_has (φ z)).and ((u.eventually_slice z a).and (v.eventually_slice z a))).exists
    congrFun ((isLinear_taylorPoly l n).add u v) _
  smul {c _} _ u := funext fun z =>
    let ⟨_, l, m, u⟩ := ((Coef.eventually_has (φ z)).and ((Coef.eventually_mem c).and (u.eventually_slice z a))).exists
    congrFun ((isLinear_taylorPoly l n).smul m u) _

theorem isOper_taylorAlong {n : σ → ℕ} (c : IsCount n) (h : IsFn 𝕜 φ) : IsOper fun i => taylorAlong (n i) a φ := by
  refine ⟨⟨𝕜, .of_forall fun _ _ l => isLinear_taylorAlong (h.mono l) _⟩, fun R => ?_⟩
  obtain ⟨S, l⟩ := h.exists_mapsTo R
  refine ⟨R ⊔ S, (c.pow_le_size (ℓ ^ (2 * (R ⊔ S) + 1))).imp fun t h => h.mono fun i h 𝕜 f k z m => ?_⟩
  obtain ⟨F, u⟩ := (k.1.eventually_slice z a).exists
  have q := region_mono (le_sup_left (b := S)) m
  exact (taylorPoly_le (B := 1) ⟨u, fun y l => k.2 _ (update_mem_region q l)⟩ (region_mono le_sup_right (l m)) (mem_region_pi.1 q a) _).trans (by simpa)

theorem taylorAlong_taylorAlong (e : ∀ z y, φ (update z a y) = φ z) (m n f) : taylorAlong m a φ (taylorAlong n a φ f) = taylorAlong (m ⊓ n) a φ f := by
  ext; simp [taylorAlong, e]

theorem taylorAlong_mul (e : ∀ z y, φ (update z a y) = φ z) (h : IsFn 𝕜 f) (k : IsFn 𝕜 f') (n) :
    taylorAlong n a φ (f * taylorAlong n a φ f') = taylorAlong n a φ (f * f') := by
  ext z
  obtain ⟨_, u, v⟩ := ((h.eventually_slice z a).and (k.eventually_slice z a)).exists
  simpa [taylorAlong, e, Pi.mul_def] using congrFun (taylorPoly_mul u v n (φ z)) (z a)

theorem taylorAlong_eq_zero (e : ∀ z y, φ (update z a y) = φ z) {n} : taylorAlong n a φ f = 0 ↔ ∀ z, taylorPoly n (φ z) (fun y => f (update z a y)) = 0 :=
  ⟨fun h z => funext fun y => by simpa [taylorAlong, e] using congrFun h (update z a y), fun h => funext fun z => congrFun (h z) _⟩

theorem sub_taylorAlong_le {R B z} (m : f ∈ Sec 𝕜 (region _ R) fun _ => B) (h : φ z ∈ region _ R) (k : z ∈ region _ R) (n) :
    ‖f z - taylorAlong n a φ f z‖₊ ≤ B * ((ℓ : ℝ≥0) ^ (R + 1) * ‖coord (z a) - coord (φ z)‖₊) ^ n := by
  obtain ⟨F, u⟩ := (m.1.eventually_slice z a).exists
  simpa [taylorAlong] using sub_taylorPoly_le (B := B) ⟨u, fun y l => m.2 _ (update_mem_region k l)⟩ h (mem_region_pi.1 k a) n

macro_rules | `(tactic| ordinary) => `(tactic| first
  | (with_reducible refine isOper_taylorAlong ?_ (by assumption)); ordinary
  | (with_reducible apply isOper_taylorAlong (𝕜 := ⊥)) <;> [ordinary; is_fn])

end SteinbergRankThree.Lam
