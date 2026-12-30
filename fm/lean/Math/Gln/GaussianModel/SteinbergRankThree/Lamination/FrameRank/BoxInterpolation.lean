import Gln.GaussianModel.SteinbergRankThree.Lamination.Ordinary.Factors
import Gln.GaussianModel.SteinbergRankThree.Lamination.Ordinary.TaylorPolynomials
import Gln.GaussianModel.SteinbergRankThree.Labels.Jets.Pullback
import Gln.GaussianModel.SteinbergRankThree.PadicHalfSpace.Analytic.TaylorSeries
import Mathlib.RingTheory.MvPowerSeries.Rename
import Mathlib.RingTheory.MvPowerSeries.Order

noncomputable section

namespace SteinbergRankThree.Lam.Lists

open Half Function MvPowerSeries Filter Topology Finset Maass
open scoped NNReal

variable [Datum] {P I : Type} [Leaf P] [Fintype I] {𝕜 : Coef} {a : I → ℕ} {x : I → P} {f g : (I → P) → Cl}

theorem coeff_outer {f : I → P → Cl} (h : ∀ b, IsFn 𝕜 (f b)) (x : I → P) (d) :
    coeff d (taylor x (outer f)) = ∏ b, coeff (d.split b) (taylor (x b) (f b)) := by
  classical
  let e (b : I) : Var P ↪ Var (I → P) := .sigmaMk (β := fun _ => Var P) b
  have r (b) : taylor x (fun z => f b (z b)) = rename (e b) (taylor (x b) (f b)) :=
    Jet.taylor_comp (isFn_apply b) (h b) _ fun j => by
      rw [rename_X, eq_sub_iff_add_eq']; exact (taylor_coord x (e b j)).symm
  have s (u : I → Var P →₀ ℕ) (b j) : (∑ c, (u c).embDomain (e c)) ⟨b, j⟩ = u b j := by
    rw [Finsupp.finsetSum_apply, Fintype.sum_eq_single b fun c n => Finsupp.embDomain_of_notMem_range _ _ _ (by simp [e, n])]
    exact Finsupp.embDomain_apply_self (e b) ..
  unfold outer
  rw [IsFn.taylor_prod fun b _ => (h b).comp (isFn_apply b), coeff_prod,
    sum_eq_single_of_mem (Finsupp.equivFunOnFinite.symm fun b => (d.split b).embDomain (e b))]
  · simp [r]
  · simp only [mem_finsuppAntidiag, subset_univ, and_true]; ext ⟨b, j⟩; exact (s _ b j).trans (d.split_apply b j)
  · intro l m n
    by_contra z
    have U (b : I) : ∃ u, Finsupp.embDomain (e b) u = l b := by_contra fun k => z <| prod_eq_zero (mem_univ b) <| by
      rw [r]; exact coeff_rename_eq_zero _ _ (by simpa [Finsupp.embDomain_eq_mapDomain] using k)
    choose u k using U
    refine n (Finsupp.ext fun b => (k b).symm.trans (congrArg _ (Finsupp.ext fun j => ?_)))
    rw [← s, Finsupp.split_apply, ← (mem_finsuppAntidiag.1 m).1]; simp only [k]

theorem coeff_int {f : P → Cl} (h : f ∈ Integral 𝕜 (region P 0)) {z} (m : z ∈ region P 0) (k : 𝕜.Has z) (d) : coeff d (taylor z f) ∈ 𝕜.int := by
  have : (𝓝[<] (1 : ℝ≥0)).NeBot := nhdsLT_neBot_of_exists_lt ⟨0, one_pos⟩
  refine ⟨h.1.coeff_mem k d, le_of_tendsto (x := 𝓝[<] 1) (f := fun r => ‖coeff d (taylor z f)‖₊ * r ^ d.degree)
    (tendsto_nhdsWithin_of_tendsto_nhds (Continuous.tendsto' (by fun_prop) _ _ (by simp))) (eventually_nhdsWithin_of_forall fun r l => ?_)⟩
  have l := mul_height_lt (r := r) m (by simpa)
  exact (h.1.cauchy l).1 (fun y i => h.2 y (disc_subset_region m l i)) d

variable (𝕜 a x f) in
structure Flat : Prop where
  isFn : IsFn 𝕜 f
  out (d : Var (I → P) →₀ ℕ) : (∀ b, (d.split b).degree < a b) → coeff d (taylor x f) = 0

theorem sum_split (d : Var (I → P) →₀ ℕ) (w : I → ℕ) : Finsupp.weight (fun v => w v.1) d = ∑ b, (d.split b).degree * w b := by
  simp [Finsupp.weight_eq_sum, Finsupp.degree_eq_sum, Fintype.sum_sigma, Finsupp.split_apply, sum_mul]

namespace Flat

theorem zero : Flat 𝕜 a x 0 := ⟨isFn_zero, by simp⟩

theorem mono (h : Flat 𝕜 a x f) {a'} (l : a' ≤ a) : Flat 𝕜 a' x f := ⟨h.1, fun d k => h.2 d fun b => (k b).trans_le (l b)⟩

theorem add (h : Flat 𝕜 a x f) (k : Flat 𝕜 a x g) : Flat 𝕜 a x (f + g) :=
  ⟨h.1.add k.1, fun d l => by simp [h.1.taylor_add k.1, h.2 d l, k.2 d l]⟩

theorem neg (h : Flat 𝕜 a x f) : Flat 𝕜 a x (-f) := ⟨h.1.neg, fun d l => by simp [h.1.taylor_neg, h.2 d l]⟩

theorem sum {α : Type} {s : Finset α} {f : α → (I → P) → Cl} (h : ∀ v, Flat 𝕜 a x (f v)) : Flat 𝕜 a x (∑ v ∈ s, f v) :=
  sum_induction _ _ (fun _ _ => add) zero fun v _ => h v

theorem mul (h : Flat 𝕜 a x f) (k : IsFn 𝕜 g) : Flat 𝕜 a x (f * g) := by
  classical
  refine ⟨h.1.mul k, fun d l => ?_⟩
  rw [h.1.taylor_mul k, coeff_mul]
  refine sum_eq_zero fun e m => mul_eq_zero_of_left (h.2 _ fun b => (Finsupp.degree_mono fun j => ?_).trans_lt (l b)) _
  simp [Finsupp.split_apply, ← mem_antidiagonal.1 m]

theorem eval {f : P → Cl} (h : IsFn 𝕜 f) {b} (e : taylorPoly (a b) (x b) f = 0) : Flat 𝕜 a x fun z => f (z b) := by
  classical
  refine ⟨h.comp (isFn_apply b), fun d l => ?_⟩
  rw [show (fun z : I → P => f (z b)) = outer fun c z => if c = b then f z else 1 by ext; simp [outer],
    coeff_outer (𝕜 := 𝕜) fun c => by split_ifs <;> is_fn]
  exact prod_eq_zero (mem_univ b) (by simpa using taylorPoly_eq_zero.1 e _ (l b))

end Flat

section

variable [DecidableEq I] {σ : Scale} {a : I → σ → ℕ} (c : ∀ b, IsCount (a b)) (x : I → P)
include c

theorem onFactors_taylorPoly : ∀ᶠ i in σ.𝒰, ∀ 𝕜 f, IsFn 𝕜 f → onFactors (fun b => taylorPoly (a b i) (x b)) f = ∑ d : ∀ b, Jet P (a b i),
    coeff (Finsupp.equivFunOnFinite.symm fun v : Var (I → P) => (d v.1).1 v.2) (taylor x f) • outer fun b => monomialAt (x b) (d b).1 := by
  have o (b) := isOper_taylorPoly (c b) (x b)
  obtain ⟨𝕜₀, l⟩ := (IsOper.onFactors o).linear
  filter_upwards [l, IsOper.onFactors_outer o] with i l e 𝕜 f h
  have s (d : ∀ b, Jet P (a b i)) (b) : (Finsupp.equivFunOnFinite.symm fun v : Var (I → P) => (d v.1).1 v.2).split b = (d b).1 := by
    ext; simp [Finsupp.split_apply]
  replace l := l (𝕜 ⊔ 𝕜₀) le_sup_right
  replace h := h.mono (le_sup_left (b := 𝕜₀))
  refine outer_induction (P := fun _ : I => P) (f := f) h (fun c m f k => ?_) fun f g h k u v => ?_
  · rw [l.smul m ((isFn_outer k).mono bot_le), e _ _ k, (isFn_outer k).taylor_smul]; ext z
    simp [coeff_outer k, s, outer, taylorPoly, prod_univ_sum, prod_mul_distrib, jetOf, mul_sum, mul_assoc]
  · simp [l.add h k, u, v, h.taylor_add k, add_smul, sum_add_distrib]

theorem Flat.onFactors : ∀ᶠ i in σ.𝒰, ∀ 𝕜 f g, IsFn 𝕜 g →
    Flat 𝕜 (a · i) x (f - g) → onFactors (fun b => taylorPoly (a b i) (x b)) f = onFactors (fun b => taylorPoly (a b i) (x b)) g := by
  filter_upwards [onFactors_taylorPoly c x] with i e 𝕜 f g k h
  rw [e _ _ k, ← sub_add_cancel f g, e _ (f - g + g) (h.1.add k), h.1.taylor_add k]
  refine sum_congr rfl fun d _ => ?_
  rw [map_add, h.2 _ fun b => lt_of_eq_of_lt (by congr; ext; simp [Finsupp.split_apply]) (d b).2, zero_add]

theorem onFactors_le (m : x ∈ region _ 0) (k : 𝕜.Has x) (R) : ∃ t, ∀ᶠ i in σ.𝒰, ∀ f ∈ Integral 𝕜 (region _ 0), ∀ z ∈ region _ R,
    ‖onFactors (fun b => taylorPoly (a b i) (x b)) f z‖₊ ≤ size t i := by
  obtain ⟨t, l⟩ := (IsMult.prod (s := univ) fun b _ => (IsMult.const (P := I → P) ((ℓ : Cl)⁻¹ ^ R)).power (c b)).le R
  refine ⟨t, ?_⟩
  filter_upwards [onFactors_taylorPoly c x, l] with i e l f h z r
  rw [e _ _ h.1, Finset.sum_apply]
  refine (IsUltrametricDist.nnnorm_sum_le_of_forall_le fun d _ => ?_).trans (l z r)
  simp only [Pi.smul_apply, nnnorm_smul, outer, monomialAt, nnnorm_prod, nnnorm_pow, nnnorm_inv, nnnorm_ell, inv_inv]
  refine mul_le_of_le_one_of_le (coeff_int h m k _).2 (prod_le_prod fun b _ => le_trans ?_ (pow_le_pow_right₀ (one_le_pow₀ one_lt_ell.le) (d b).2.le))
  rw [Finsupp.degree_eq_sum, ← prod_pow_eq_pow_sum]
  refine prod_le_prod fun j _ => pow_le_pow_left' ?_ _
  rw [sub_eq_add_neg]
  exact (IsUltrametricDist.nnnorm_add_le_max ..).trans (max_le (r.1 ⟨b, j⟩) ((nnnorm_neg _).trans_le ((region_mono R.zero_le m).1 ⟨b, j⟩)))

end

def offset (o : I) (v : Var (I → P)) (z : I → P) : Cl := coord (z v.1) v.2 - coord (z o) v.2

theorem isFn_offset (o : I) (v) : IsFn 𝕜 (offset (P := P) o v) := (isFn_coord v).sub ((isFn_coord (P := P) v.2).comp (isFn_apply o))

theorem exists_offset (o : I) (h : f ∈ Integral 𝕜 (region _ 0)) {p : P} (m : p ∈ region P 0) (k : 𝕜.Has p)
    (e : taylorPoly (a o) p (fun z => f fun _ => z) = 0) :
    ∃ g : Var (I → P) → Integral 𝕜 (region (I → P) 0), Flat 𝕜 a (fun _ => p) (f - ∑ v, offset o v * g v) := by
  let x : I → P := fun _ => p
  have k' : 𝕜.Has x := fun v => k v.2
  let n := ∑ b, a b + 1
  let q := taylorPoly n x f
  have c : IsFn 𝕜 q := (isLinear_taylorPoly k' n).isFn h.1
  have δ : IsFn 𝕜 fun (z : P) (_ : I) => z := by is_fn
  let u (v : Var (I → P)) : Integral 𝕜 (region (I → P) 0) :=
    ⟨(coord · v), isFn_coord v, fun z m => by simpa using m.1 v⟩ - algebraMap 𝕜.int _ ⟨coord p v.2, k _, by simpa using m.1 v.2⟩
  let Q (φ : Var (I → P) → _) := ∑ d : Jet (I → P) n, algebraMap 𝕜.int _ ⟨_, coeff_int h (mem_region_pi.2 fun _ => m) k' d.1⟩ * ∏ v, u (φ v) ^ d.1 v
  obtain ⟨g, r⟩ := Ideal.mem_span_range_iff_exists_fun.1 (show Q id - Q (⟨o, ·.2⟩) ∈ Ideal.span (.range fun v => u v - u ⟨o, v.2⟩) by
    simp only [← Ideal.Quotient.eq, Q, map_sum, map_mul, map_prod, map_pow]; congr! 4 with d _ v
    exact Ideal.Quotient.eq.2 (Ideal.subset_span ⟨v, rfl⟩))
  have A : Flat 𝕜 a x (f - q) := ⟨h.1.sub c, fun d l => by
    have : d.degree < n := Nat.lt_succ_of_le <| by
      rw [Finsupp.degree_eq_weight_one, sum_split d fun _ => 1]; exact sum_le_sum fun b _ => by simpa using (l b).le
    rw [h.1.taylor_sub c, map_sub, coeff_taylorPoly, ite_eq_left this, sub_self]⟩
  have B : Flat 𝕜 a x fun z => q fun _ => z o := .eval (c.comp δ) <| by
    refine (taylorPoly_comp c δ _ _).symm.trans (.trans ?_ ((taylorPoly_comp h.1 δ _ _).trans e))
    rw [taylorPoly_taylorPoly, min_eq_left (Nat.le_succ_of_le (single_le_sum (by simp) (mem_univ o)))]
  refine ⟨g, ?_⟩
  convert A.add B using 1; ext z
  have : (∑ v, offset o v * g v) z = q z - q fun _ => z o := by
    let E : Integral 𝕜 (region (I → P) 0) →+* Cl := (Pi.evalRingHom (fun _ => Cl) z).comp (Integral 𝕜 (region (I → P) 0)).val.toRingHom
    have U (v) : E (u v) = coord (z v.1) v.2 - coord p v.2 := rfl
    have := congrArg E r
    simp only [Q, map_sum, map_mul, map_sub, map_prod, map_pow, U, sub_sub_sub_cancel_right, mul_comm (E (g _))] at this
    rw [Finset.sum_apply]; exact this
  rw [Pi.sub_apply, this, Pi.add_apply, Pi.sub_apply, sub_add]

theorem exists_extension (τ : I → P → ℝ≥0) (s : Finset I) {f : P → Cl} (h : f ∈ ∏ b ∈ s, Sec 𝕜 .univ (τ b)) :
    ∃ F ∈ Sec 𝕜 .univ fun z : I → P => ∏ b ∈ s, τ b (z b), (fun z => F fun _ => z) = f := by
  induction s using Finset.cons_induction generalizing f with
  | empty => obtain ⟨c, rfl⟩ := Submodule.mem_one.1 h; exact ⟨fun _ => c, ⟨isFn_int c, fun _ _ => c.2.2⟩, rfl⟩
  | cons b s n k =>
    simp only [prod_cons] at h ⊢
    refine Submodule.mul_induction_on h (fun f h g i => ?_) ?_
    · obtain ⟨F, m, rfl⟩ := k i
      exact ⟨_, mul_mem_Sec (f := fun z : I → P => f (z b)) ⟨h.1.comp (isFn_apply b), fun z _ => h.2 _ trivial⟩ m, rfl⟩
    · rintro _ _ ⟨F, h, rfl⟩ ⟨G, k, rfl⟩; exact ⟨_, add_mem h k, rfl⟩

theorem exists_flat (o : I) {Z : Set P} (z : ∀ p ∈ Z, p ∈ region P 0 ∧ 𝕜.Has p) {τ : I → P → ℝ≥0} (t : ∀ b, ∀ p ∈ region P 0, τ b p ≤ 1)
    (s : ∀ A : P → (Var P →₀ ℕ) → 𝕜.int, ∃ f ∈ ∏ b, Sec 𝕜 .univ (τ b), ∀ p ∈ Z, ∀ d : Var P →₀ ℕ, d.degree < a o → coeff d (taylor p f) = A p d)
    (h : P → Integral 𝕜 (region (I → P) 0)) :
    ∃ f ∈ Sec 𝕜 .univ fun z : I → P => (∏ b, τ b (z b)) * ∏ b, (1 ⊔ ‖coord (z b) - coord (z o)‖₊) ^ (a b + a o),
      ∀ p ∈ Z, Flat 𝕜 a (fun _ => p) (f - h p) := by
  classical
  let H (e : I → ℕ) (z : I → P) := ∏ b, (1 ⊔ ‖coord (z b) - coord (z o)‖₊) ^ e b
  let w (b c : I) : ℕ := (if c = b then 1 else 0) + if c = o then 1 else 0
  suffices ∀ (n : ℕ) (e : I → ℕ), ∑ b, (a b + a o) < ∑ b, e b + n → ∀ m ∈ Sec 𝕜 .univ (H e),
      (∀ p b, e b ≤ weightedOrder (fun v : Var (I → P) => w b v.1) (taylor (fun _ => p) m)) → ∀ h : P → Integral 𝕜 (region (I → P) 0),
      ∃ f ∈ Sec 𝕜 .univ fun z : I → P => (∏ b, τ b (z b)) * H (a · + a o) z, ∀ p ∈ Z, Flat 𝕜 a (fun _ => p) (f - m * h p) by
    simpa using this (∑ b, (a b + a o) + 1) 0 (by simp) 1 ⟨isFn_one, by simp [H]⟩ (by simp) h
  intro n
  induction n using Nat.strong_induction_on with | _ n k
  intro e l m i r h
  by_cases! c : ∃ b, a b + a o ≤ e b
  · obtain ⟨b, c⟩ := c
    refine ⟨0, zero_mem _, fun p _ => ?_⟩
    rw [zero_sub]; refine .neg (.mul ⟨i.1, fun d l => coeff_eq_zero_of_lt_weightedOrder _ (lt_of_lt_of_le ?_ (r p b))⟩ (h p).2.1)
    rw [sum_split, Nat.cast_lt]; simpa [w, mul_add, sum_add_distrib] using (add_lt_add (l b) (l o)).trans_le c
  have δ (p) : (fun y => (h p).1 fun _ => y) ∈ Integral 𝕜 (region P 0) :=
    ⟨(h p).2.1.comp (by is_fn), fun y m => (h p).2.2 _ (mem_region_pi.2 fun _ => m)⟩
  obtain ⟨_, u', j⟩ := s fun p d => if m : p ∈ Z then ⟨_, coeff_int (δ p) (z p m).1 (z p m).2 d⟩ else 0
  obtain ⟨F, u, rfl⟩ := exists_extension τ _ u'
  choose! g y using fun p (m : p ∈ Z) => exists_offset (a := a) (f := F - (h p).1) o
    (sub_mem ⟨u.1, fun y m => (u.2 y trivial).trans (prod_le_one fun b _ => t b _ (mem_region_pi.1 m b))⟩ (h p).2) (z p m).1 (z p m).2 <|
      taylorPoly_eq_zero.2 fun d l => by
        simp only [Pi.sub_apply]
        rw [IsFn.taylor_fun_sub (u.1.comp (by is_fn)) (δ p).1, map_sub, j p m d l, dite_eq_left m, sub_self]
  have := sum_le_sum fun b (_ : b ∈ univ) => (c b).le
  choose f A B using fun v : Var (I → P) => k (n - 1) (by omega) (e + Pi.single v.1 1)
    (by simp only [Pi.add_apply, sum_add_distrib (f := e), Fintype.sum_pi_single']; omega) (m * offset o v)
    ⟨i.1.mul (isFn_offset o v), fun y _ => by
      simp only [H, Pi.add_apply, pow_add, prod_mul_distrib]
      simpa [Pi.single_apply, offset] using mul_le_mul' (i.2 y trivial)
        (le_max_of_le_right (b := 1) (nnnorm_le_pi_nnnorm (coord (y v.1) - coord (y o)) v.2))⟩
    (fun p b => by
      rw [i.1.taylor_mul (isFn_offset o v), Pi.add_apply, Nat.cast_add]
      refine (add_le_add (r p b) (nat_le_weightedOrder _ fun d l => ?_)).trans (le_weightedOrder_mul _)
      obtain rfl : b = v.1 := by_contra fun n => by simp [n] at l
      rw [show offset o v = (coord · v) - (fun z : I → P => coord z (⟨o, v.2⟩ : Σ _ : I, Var P)) from rfl, (isFn_coord (𝕜 := ⊥) _).taylor_sub (isFn_coord _),
        taylor_coord, taylor_coord, coord_pi, coord_pi, add_sub_add_left_eq_sub,
        map_sub, coeff_X, coeff_X, ite_eq_right, ite_eq_right, sub_self] <;> rintro rfl <;> simp [Finsupp.weight_single, w] at l) (g · v)
  refine ⟨F * m - ∑ v, f v, sub_mem (mul_mem_Sec u (Sec_mono le_rfl (fun y _ => ?_) i)) (sum_mem fun v _ => A v), fun p q => ?_⟩
  · exact prod_le_prod fun b _ => pow_le_pow_right₀ le_sup_left (c b).le
  · convert ((y p q).mul i.1).add (Flat.sum (s := univ) fun v => B v p q).neg using 1
    simp only [sum_sub_distrib, mul_assoc, ← mul_sum]; ring

end SteinbergRankThree.Lam.Lists
