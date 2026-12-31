import Gln.GaussianModel.SteinbergRankThree.LineBundles.Isogeny.LimitSheaf.BellInequality.Defs
import Gln.GaussianModel.SteinbergRankThree.LineBundles.Isogeny.LimitSheaf.BellInequality.Mixture.DirectSums
import Gln.GaussianModel.SteinbergRankThree.LineBundles.Isogeny.LimitSheaf.BellInequality.Mixture.GridLineBundle
noncomputable section
namespace SteinbergRankThree.Isogeny.Limit.Bell
open Matrix Module Function
open scoped UpperHalfPlane
variable {R H : Type} [Ring R] [Algebra ℂ R] [HasDim R] [AddCommGroup H] [Module R H] [Module ℂ H] [IsScalarTower ℂ R H] {τ : Bool → ℍ}
  {ι Pt : Type} [Fintype ι] [Fintype Pt] {N : Numbers ι} {Q : Submodule ℚ ℂ} (S : Stage R H τ N Q) {x : Bool → ι → ℂ}

theorem dim_last (hx : Over Q x) (f s d c) : dim ((S.U (.last _)).Γ f x s d c) =
    (∑ a, finrank ℂ (Sec (τ f) (s ⬝ᵥ (S.L a).M f *ᵥ s + d) (lineTwist ((S.L a).M f) ((S.L a).c f) (x f) s + c)) : ℕ) := by
  rw [S.last f s d c hx]
  exact dim_mix (θ := fun a y => (S.L a).θ (x + along f s y)) (fun a _ => (S.L a).ne_zero _) S.dim_eq

theorem finDim_last (hx : Over Q x) (f s d c) : FinDim ((S.U (.last _)).Γ f x s d c) := ⟨dim_last S hx f s d c ▸ ENNReal.natCast_ne_top _⟩

theorem le_realDim_sections_last (hx : Over Q x) (f s d c) : ∑ a, ((s ⬝ᵥ N.M a f *ᵥ s + d : ℤ) : ℝ) ≤ realDim ((S.U (.last _)).Γ f x s d c) := by
  rw [realDim, dim_last S hx, ENNReal.toReal_natCast, Nat.cast_sum]
  refine Finset.sum_le_sum fun a _ => ?_
  rw [← Int.cast_natCast, Int.cast_le, finrank_sec_eq, S.M_eq]
  split_ifs <;> omega

variable [DecidableEq ι] (e : Bool ↪ ι)

def planarMatrix (T : Probe) (L : Bundle τ ι) (f : Bool) : Matrix Bool Bool ℤ := fun i k =>
  L.M f (e i) (e k) + if i = k then if i = f then T.a f else T.c f else 2 * T.b f

def planarAxis (T : Probe) (x : Bool → ι → ℂ) (L : Bundle τ ι) (f : Bool) :=
  planar (τ f) (planarMatrix e T L f) (fun k => lineTwist (L.M f) (L.c f) (x f) (Pi.single (e k) 1)) (T.grid f)

def bundleAxis (T : Probe) (x : Bool → ι → ℂ) (L : Bundle τ ι) (f i : Bool) : Submodule ℂ ((Bool × Bool → T.Pt) → ℂ) :=
  rows (fun z t => uncurry (pair f z t)) fun _ => planarAxis e T x L f i

theorem exists_axis_last (T : Probe) (hy : ∀ f j, T.grid f j ∈ Q) (hx : Over Q x) :
    ∃ θ, (∀ a p, θ a p ≠ 0) ∧ ∀ f i, (S.U (.last _)).axis e T x f i = mix R H θ fun a => bundleAxis e T x (S.L a) f i := by
  let θ (a) (p : Bool × Bool → T.Pt) := (S.L a).θ (x + ∑ q, along q.1 (Pi.single (e q.2) 1) (T.grid q.1 (p q)))
  have n (a p) : θ a p ≠ 0 := (S.L a).ne_zero _
  refine ⟨θ, n, fun f i => ?_⟩
  let z (p : Bool × Bool → T.Pt) := x + ∑ q ∈ {(f, i)}ᶜ, along q.1 (Pi.single (e q.2) 1) (T.grid q.1 (p q))
  have o (p) : Over Q (z p) := fun g k => by
    simp only [z, Pi.add_apply, Finset.sum_apply]
    refine add_mem (hx g k) (sum_mem fun q _ => ?_)
    by_cases a : g = q.1 <;> by_cases b : k = e q.2 <;> simp [along, a, b, hy]
  have u (p a t) : (S.L a).θ (z p + along f (Pi.single (e i) 1) (T.grid f t)) = θ a (update p (f, i) t) := by
    simp only [θ, z]
    rw [Fintype.sum_eq_sum_compl_add (f, i), update_self, add_assoc]
    congr! 4 with q m
    rw [update_of_ne (by simpa using m)]
  have v (p) : z p f = x f + fun k => (Pi.single (e !i) 1 : ι → ℤ) k * T.grid f (p (f, !i)) := by
    simp only [z, Pi.add_apply, Finset.sum_apply]
    rw [Finset.sum_eq_single_of_mem (f, !i) (by simp)]
    · simp [along]
    · cases f <;> cases i <;> simp [along]
  have k (p : Bool × Bool → T.Pt) (w) : LinearMap.funLeft R (N.Idx → H) (update p (f, i)) w ∈ ((S.U (.last _)).Γ f (z p) (Pi.single (e i) 1) (if i = f then T.a f else T.c f)
      (2 * T.b f * T.grid f (p (f, !i)))).map (.funLeft R _ (T.grid f)) ↔ ∀ a (l : Dual ℂ H),
        (fun t => θ a (update p (f, i) t) * l (w (update p (f, i) t) a)) ∈ (Sec (τ f) (planarMatrix e T (S.L a) f i i)
          (planarMatrix e T (S.L a) f i (!i) * T.grid f (p (f, !i)) + lineTwist ((S.L a).M f) ((S.L a).c f) (x f) (Pi.single (e i) 1))).map
            (.funLeft ℂ ℂ (T.grid f)) := by
    rw [S.last _ _ _ _ (o p)]
    erw [map_mix (θ := fun a y => (S.L a).θ (z p + along f (Pi.single (e i) 1) y)), mem_mix fun a _ => (S.L a).ne_zero _]
    simp only [u, v, lineTwist_shift, LinearMap.funLeft_apply]
    refine forall₂_congr fun a l => ?_
    congr! 3 <;> simp [planarMatrix]
    ring
  have j (p : Bool × Bool → T.Pt) (t) : update p (f, i) t = uncurry (pair f (fun k => p (!f, k)) (pair i (p (f, !i)) t)) := by
    ext ⟨_ | _, _ | _⟩ <;> cases f <;> cases i <;> rfl
  ext w
  refine (Submodule.mem_iInf _).trans ((forall_congr' (k · w)).trans ?_)
  simp only [mem_mix n, bundleAxis, planarAxis, planar, mem_rows, j]
  refine ⟨fun h a l p t => ?_, fun h p a l => h a l _ _⟩
  cases f
  exacts [h (uncurry (pair false p fun _ => t)) a l, h (uncurry (pair true p fun _ => t)) a l]

theorem bundle_value_le (L : Bundle τ ι) {T : ℕ} {y : Bool → Pt → ℂ} (hT : 0 < T) (card : Fintype.card Pt = 8 * T) (ap : ∀ f, Apart (τ f) (y f)) :
    let A := bundleAxis e (base T y) x L
    complexValue (A true false) (A false true) (A true true) (A false false) ≤ guess e T fun f => (L.M f).map (↑) := by
  classical
  intro A
  rw [guess]
  split_ifs with h
  swap
  · refine (sub_le_self _ (Nat.cast_nonneg _)).trans ((Nat.cast_le.2 (Submodule.finrank_le _)).trans ?_)
    simp [card]
  have small (f j k) : 100 * |L.M f j k| ≤ T := by
    have : |(L.M f j k : ℝ)| ≤ size fun f => (L.M f).map (↑) := by
      simp only [size, ← Fintype.sum_prod_type']
      exact Finset.single_le_sum (f := fun q : Bool × ι × ι => |(L.M q.1 q.2.1 q.2.2 : ℝ)|) (by simp) (Finset.mem_univ (f, j, k))
    exact_mod_cast (by linarith : 100 * |(L.M f j k : ℝ)| ≤ T)
  let D := planarMatrix e (base T y) L
  let B := planarAxis e (base T y) x L
  have d (f i) : 0 < D f i i ∧ D f i i < Fintype.card Pt := by
    have := small f (e i) (e i)
    simp only [D, planarMatrix, ite_true, abs_eq_max_neg] at this ⊢
    split_ifs <;> omega
  have r (f i) : (finrank ℂ (B f i) : ℝ) = _ := finrank_planar (ap f) (d f i).1 (d f i).2
  have k (f) : _ ≤ (finrank ℂ ↥(B f f ⊓ B f !f) : ℝ) :=
    det_le_planar (M := D f) (ap f) (by simp [D, planarMatrix, (L.symm f).apply]) (d f _).1 (fun i => (d f i).2) f !f
  have s (i) : A true i = rows (Function.swap fun z t => uncurry (pair false z t)) fun _ => B true i :=
    congrArg (rows · _) (by ext z t ⟨_ | _, k⟩ <;> rfl)
  rw [s, s]
  refine (complexValue_le (j := fun z t => uncurry (pair false z t)) ((Equiv.curry _ _ _).symm.bijective.comp (pair_bijective false))
    (B true false) (B true true) (B false true) (B false false) (k true) (k false)).trans_eq ?_
  simp [r, D, planarMatrix, poly, card]
  ring

theorem value_last_le {T : ℕ} {y : Bool → Pt → ℂ} (hT : 0 < T) (card : Fintype.card Pt = 8 * T)
    (hy : ∀ f j, y f j ∈ Q) (ap : ∀ f, Apart (τ f) (y f)) (hx : Over Q x) : (S.U (.last _)).value e (base T y) x ≤ N.before (guess e T) := by
  obtain ⟨θ, n, h⟩ := exists_axis_last S e (base T y) hy hx
  have : FinMod R H := ⟨⟨by simp [S.dim_eq]⟩⟩
  refine le_trans ?_ (Finset.sum_le_sum fun a _ => S.M_eq a ▸ bundle_value_le (x := x) e (S.L a) hT card ap)
  simp only [Presheaf.value, h, complexValue]
  rw [Finset.sum_sub_distrib, ← realDim_mix n S.dim_eq, ← realDim_mix n S.dim_eq, ← excess_of_ge (mix_mono fun _ => inf_le_left)]
  exact excess_mono (sup_le (mix_mono fun _ => le_sup_left) (mix_mono fun _ => le_sup_right))
    (le_inf (mix_mono fun _ => inf_le_of_right_le inf_le_left) (mix_mono fun _ => inf_le_of_right_le inf_le_right))
